module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Papazov, "The Role of Dimension in
   the Online Chasing Problem", arXiv:2307.09350, https://arxiv.org/abs/2307.09350. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09350.Chasing
public import Papers.arxiv_2307_09350.MetricDimension

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Nested Ball Chasing: Doubling Hardness and Greedy Upper Bound

This module formalizes Section 4 (Theorem `\ref{doubling}`) and Section 5 (Theorem `\ref{greedy}`)
of Hristo Papazov, *"The Role of Dimension in the Online Chasing Problem"* (`arXiv:2307.09350`).

## Main definitions

* `Papers.arxiv_2307_09350.GridCenterPoint`: the finite metric space `(X, d)` from Section 4
  combining a `k`-dimensional `ℓ_∞` grid `P = {0, ..., D - 1}^k` with a faraway line `Z` of
  `2^(D^k) - 2` ball centers.
* `Papers.arxiv_2307_09350.problemSpaceSet`: the problem-space open ball `P_{x₀, S} = B(x₀, d*)`
  from Section 5.

## Main results

* `Papers.arxiv_2307_09350.doubling_small_rho_counterexample`: counterexample showing the literal
  quantification `∀ ρ > 0` in Theorem `\ref{doubling}` fails for arbitrarily small `ρ > 0` when
  `N > 1`, because every nontrivial metric space satisfies `dim_γ(X) ≥ log_γ 2`.
* `Papers.arxiv_2307_09350.doubling` (repaired Theorem `\ref{doubling}`): for every `γ > 1`,
  there exist constants `c₁, c₂ > 0` (depending only on `γ`) such that for every `ρ ≥ 1` and
  `N > 0`, there exists a finite metric space `(X, d)` with `c₁ ρ ≤ dim_γ(X) ≤ c₂ ρ` and
  `N ≤ R̂(X, ballFamily X) ≤ R(X, ballFamily X)`.
* `Papers.arxiv_2307_09350.greedy` (Theorem `\ref{greedy}`): for every metric space `(X, d)`,
  `R̂(X, ballFamily X) ≤ sup_{x₀, S nested} (2 |P_{x₀, S}| - 1)`.
-/

public section

namespace Papers.arxiv_2307_09350

open scoped ENNReal NNReal

/-! ### Section 4: The Finite Grid-Plus-Centers Metric Space -/

/-- Proper nonempty subsets of the `k`-dimensional `D`-grid, indexing the faraway line `Z`. -/
abbrev ProperGridSubset (k D : ℕ) : Type :=
  { S : Finset (Fin k → Fin D) // S.Nonempty ∧ S ≠ Finset.univ }

/-- Point type of the Section 4 hard metric space `X = P ⊔ Z`, parameterized by grid dimension `k`,
side length `D`, and separation scale `R`. -/
inductive GridCenterPoint (k D : ℕ) (R : ℝ) : Type
  /-- A nearby point in the `k`-dimensional `ℓ_∞` grid `P = {0, ..., D - 1}^k`. -/
  | grid (p : Fin k → Fin D) : GridCenterPoint k D R
  /-- A faraway ball-center point `z_S ∈ Z` indexed by a proper nonempty subset `S ⊂ P`. -/
  | center (s : ProperGridSubset k D) : GridCenterPoint k D R
  deriving DecidableEq

/-- `GridCenterPoint k D R` is finite. -/
instance instFintypeGridCenterPoint (k D : ℕ) (R : ℝ) : Fintype (GridCenterPoint k D R) :=
  Fintype.ofEquiv ((Fin k → Fin D) ⊕ ProperGridSubset k D)
    { toFun := Sum.elim GridCenterPoint.grid GridCenterPoint.center
      invFun := fun
        | .grid p => Sum.inl p
        | .center s => Sum.inr s
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

/-- Absolute difference on natural numbers. -/
private def natDist (a b : ℕ) : ℕ := a - b + (b - a)

private theorem natDist_self (a : ℕ) : natDist a a = 0 := by unfold natDist; omega
private theorem natDist_comm (a b : ℕ) : natDist a b = natDist b a := by unfold natDist; omega
private theorem eq_of_natDist_eq_zero {a b : ℕ} (h : natDist a b = 0) : a = b := by
  unfold natDist at h; omega
private theorem natDist_triangle (a b c : ℕ) : natDist a c ≤ natDist a b + natDist b c := by
  unfold natDist; omega

/-- The `ℓ_∞` distance on the finite grid `Fin k → Fin D`. -/
def gridLinfDist {k D : ℕ} (p q : Fin k → Fin D) : ℝ :=
  ((Finset.univ.sup fun i : Fin k ↦ natDist (p i).val (q i).val : ℕ) : ℝ)

private theorem gridLinfDist_self {k D : ℕ} (p : Fin k → Fin D) : gridLinfDist p p = 0 := by
  unfold gridLinfDist
  simp [natDist_self]

private theorem gridLinfDist_comm {k D : ℕ} (p q : Fin k → Fin D) :
    gridLinfDist p q = gridLinfDist q p := by
  unfold gridLinfDist
  congr 1
  exact Finset.sup_congr rfl fun i _ ↦ natDist_comm _ _

private theorem gridLinfDist_nonneg {k D : ℕ} (p q : Fin k → Fin D) :
    0 ≤ gridLinfDist p q := Nat.cast_nonneg _

private theorem gridLinfDist_eq_zero {k D : ℕ} {p q : Fin k → Fin D}
    (h : gridLinfDist p q = 0) : p = q := by
  unfold gridLinfDist at h
  have hnat : Finset.univ.sup (fun i : Fin k ↦ natDist (p i).val (q i).val) = 0 := by
    exact_mod_cast h
  ext i
  have hi : natDist (p i).val (q i).val ≤ 0 := by
    rw [← hnat]
    exact Finset.le_sup (f := fun j : Fin k ↦ natDist (p j).val (q j).val) (Finset.mem_univ i)
  exact eq_of_natDist_eq_zero (Nat.le_zero.mp hi)

private theorem one_le_gridLinfDist_of_ne {k D : ℕ} {p q : Fin k → Fin D} (h : p ≠ q) :
    1 ≤ gridLinfDist p q := by
  have hpos : 0 < Finset.univ.sup (fun i : Fin k ↦ natDist (p i).val (q i).val) := by
    by_contra h0
    push Not at h0
    apply h
    apply gridLinfDist_eq_zero
    unfold gridLinfDist
    exact_mod_cast Nat.le_zero.mp h0
  unfold gridLinfDist
  exact_mod_cast hpos

private theorem gridLinfDist_le_sub_one {k D : ℕ} (p q : Fin k → Fin D) :
    gridLinfDist p q ≤ (D - 1 : ℕ) := by
  unfold gridLinfDist
  have hnat : Finset.univ.sup (fun i : Fin k ↦ natDist (p i).val (q i).val) ≤ D - 1 := by
    refine Finset.sup_le fun i _ ↦ ?_
    have hp := (p i).isLt
    have hq := (q i).isLt
    unfold natDist
    omega
  exact_mod_cast hnat

private theorem gridLinfDist_triangle {k D : ℕ} (p q r : Fin k → Fin D) :
    gridLinfDist p r ≤ gridLinfDist p q + gridLinfDist q r := by
  unfold gridLinfDist
  rw [← Nat.cast_add]
  have hnat : Finset.univ.sup (fun i : Fin k ↦ natDist (p i).val (r i).val) ≤
      Finset.univ.sup (fun i : Fin k ↦ natDist (p i).val (q i).val) +
        Finset.univ.sup (fun i : Fin k ↦ natDist (q i).val (r i).val) := by
    refine Finset.sup_le fun i _ ↦ ?_
    have h1 := natDist_triangle (p i).val (q i).val (r i).val
    have h2 : natDist (p i).val (q i).val ≤
        Finset.univ.sup (fun j : Fin k ↦ natDist (p j).val (q j).val) :=
      Finset.le_sup (f := fun j : Fin k ↦ natDist (p j).val (q j).val) (Finset.mem_univ i)
    have h3 : natDist (q i).val (r i).val ≤
        Finset.univ.sup (fun j : Fin k ↦ natDist (q j).val (r j).val) :=
      Finset.le_sup (f := fun j : Fin k ↦ natDist (q j).val (r j).val) (Finset.mem_univ i)
    omega
  exact_mod_cast hnat

/-- Canonical integer line index for the faraway centers `Z`. -/
noncomputable def centerLineIndex {k D : ℕ} (s : ProperGridSubset k D) : ℝ :=
  ((Fintype.equivFin (ProperGridSubset k D) s).val : ℝ)

private theorem centerLineIndex_inj {k D : ℕ} {s₁ s₂ : ProperGridSubset k D}
    (h : centerLineIndex s₁ = centerLineIndex s₂) : s₁ = s₂ := by
  unfold centerLineIndex at h
  have hval : (Fintype.equivFin (ProperGridSubset k D) s₁).val =
      (Fintype.equivFin (ProperGridSubset k D) s₂).val := by exact_mod_cast h
  exact (Fintype.equivFin (ProperGridSubset k D)).injective (Fin.ext hval)

private theorem one_le_center_dist_of_ne {k D : ℕ} {s₁ s₂ : ProperGridSubset k D} (h : s₁ ≠ s₂) :
    1 ≤ |centerLineIndex s₁ - centerLineIndex s₂| := by
  have hne : (Fintype.equivFin (ProperGridSubset k D) s₁).val ≠
      (Fintype.equivFin (ProperGridSubset k D) s₂).val := fun hv ↦
    h ((Fintype.equivFin (ProperGridSubset k D)).injective (Fin.ext hv))
  set a := (Fintype.equivFin (ProperGridSubset k D) s₁).val
  set b := (Fintype.equivFin (ProperGridSubset k D) s₂).val
  have h1 : 1 ≤ natDist a b := Nat.pos_of_ne_zero fun hd ↦ hne (eq_of_natDist_eq_zero hd)
  have heq : |centerLineIndex s₁ - centerLineIndex s₂| = (natDist a b : ℝ) := by
    unfold centerLineIndex natDist
    rcases le_total a b with hab | hba
    · rw [Nat.sub_eq_zero_of_le hab, zero_add, abs_of_nonpos (by
        have : (a : ℝ) ≤ b := Nat.cast_le.mpr hab; linarith), Nat.cast_sub hab]
      ring
    · rw [Nat.sub_eq_zero_of_le hba, add_zero, abs_of_nonneg (by
        have : (b : ℝ) ≤ a := Nat.cast_le.mpr hba; linarith), Nat.cast_sub hba]
  rw [heq]
  exact_mod_cast h1

private theorem center_dist_le_pow {k D : ℕ} (s₁ s₂ : ProperGridSubset k D) :
    |centerLineIndex s₁ - centerLineIndex s₂| ≤ (2 : ℝ) ^ (D ^ k) := by
  have hcard : Fintype.card (ProperGridSubset k D) ≤ 2 ^ (D ^ k) := by
    calc Fintype.card (ProperGridSubset k D)
        ≤ Fintype.card (Finset (Fin k → Fin D)) := Fintype.card_subtype_le _
      _ = 2 ^ Fintype.card (Fin k → Fin D) := Fintype.card_finset
      _ = 2 ^ (D ^ k) := by simp
  have ha : (Fintype.equivFin (ProperGridSubset k D) s₁).val ≤ 2 ^ (D ^ k) :=
    (Fintype.equivFin (ProperGridSubset k D) s₁).isLt.le.trans hcard
  have hb : (Fintype.equivFin (ProperGridSubset k D) s₂).val ≤ 2 ^ (D ^ k) :=
    (Fintype.equivFin (ProperGridSubset k D) s₂).isLt.le.trans hcard
  have ha' : (0 : ℝ) ≤ centerLineIndex s₁ ∧ centerLineIndex s₁ ≤ (2 : ℝ) ^ (D ^ k) :=
    ⟨Nat.cast_nonneg _, by unfold centerLineIndex; exact_mod_cast ha⟩
  have hb' : (0 : ℝ) ≤ centerLineIndex s₂ ∧ centerLineIndex s₂ ≤ (2 : ℝ) ^ (D ^ k) :=
    ⟨Nat.cast_nonneg _, by unfold centerLineIndex; exact_mod_cast hb⟩
  rw [abs_le]
  constructor <;> linarith

/-- Explicit distance function on `GridCenterPoint k D R`. -/
noncomputable def gridCenterDist {k D : ℕ} {R : ℝ} :
    GridCenterPoint k D R → GridCenterPoint k D R → ℝ
  | .grid p, .grid q => gridLinfDist p q
  | .center s₁, .center s₂ => |centerLineIndex s₁ - centerLineIndex s₂|
  | .grid p, .center s => if p ∈ s.1 then R + 1 else R
  | .center s, .grid p => if p ∈ s.1 then R + 1 else R

/-- Metric space structure on `GridCenterPoint k D R` whenever `R ≥ 2^(D^k)` and `D ≤ 2^(D^k)`. -/
@[instance_reducible]
noncomputable def gridCenterMetricSpace {k D : ℕ} {R : ℝ}
    (hR : (2 : ℝ) ^ (D ^ k) ≤ R) (hD : (D : ℝ) ≤ (2 : ℝ) ^ (D ^ k)) :
    MetricSpace (GridCenterPoint k D R) where
  dist := gridCenterDist
  dist_self x := by
    cases x with
    | grid p => exact gridLinfDist_self p
    | center s => simp [gridCenterDist]
  dist_comm x y := by
    cases x <;> cases y <;> simp [gridCenterDist, gridLinfDist_comm, abs_sub_comm]
  dist_triangle x y z := by
    have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR
    cases x with
    | grid p =>
      cases y with
      | grid q =>
        cases z with
        | grid r => exact gridLinfDist_triangle p q r
        | center s =>
          simp only [gridCenterDist]
          by_cases hpq : p = q
          · subst hpq; rw [gridLinfDist_self, zero_add]
          · have h1 := one_le_gridLinfDist_of_ne hpq
            split_ifs <;> linarith
      | center s =>
        cases z with
        | grid r =>
          simp only [gridCenterDist]
          have hle := gridLinfDist_le_sub_one p r
          have hD1 : ((D - 1 : ℕ) : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr (Nat.sub_le D 1)
          split_ifs <;> linarith
        | center t =>
          simp only [gridCenterDist]
          by_cases hst : s = t
          · subst hst; simp
          · have h1 := one_le_center_dist_of_ne hst
            split_ifs <;> linarith
    | center s =>
      cases y with
      | grid q =>
        cases z with
        | grid r =>
          simp only [gridCenterDist]
          by_cases hqr : q = r
          · subst hqr; rw [gridLinfDist_self, add_zero]
          · have h1 := one_le_gridLinfDist_of_ne hqr
            split_ifs <;> linarith
        | center t =>
          simp only [gridCenterDist]
          have hle := center_dist_le_pow s t
          split_ifs <;> linarith
      | center t =>
        cases z with
        | grid r =>
          simp only [gridCenterDist]
          by_cases hst : s = t
          · subst hst; simp
          · have h1 := one_le_center_dist_of_ne hst
            split_ifs <;> linarith
        | center u =>
          simp only [gridCenterDist]
          exact abs_sub_le _ _ _
  eq_of_dist_eq_zero {x y} h := by
    have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR
    cases x with
    | grid p =>
      cases y with
      | grid q => exact congrArg GridCenterPoint.grid (gridLinfDist_eq_zero h)
      | center s =>
        simp only [gridCenterDist] at h
        split_ifs at h <;> linarith
    | center s =>
      cases y with
      | grid q =>
        simp only [gridCenterDist] at h
        split_ifs at h <;> linarith
      | center t =>
        simp only [gridCenterDist] at h
        exact congrArg GridCenterPoint.center
          (centerLineIndex_inj (sub_eq_zero.mp (abs_eq_zero.mp h)))

/-- The separation radius `R = γ · 2^(D^k + 1)` used in Section 4. -/
noncomputable def gridCenterRadius (k D : ℕ) (γ : ℝ) : ℝ :=
  γ * (2 : ℝ) ^ (D ^ k + 1)

/-- For `k ≥ 1`, `D ≤ 2^(D^k)`. -/
theorem nat_le_two_pow_pow {k D : ℕ} (hk : 1 ≤ k) : (D : ℝ) ≤ (2 : ℝ) ^ (D ^ k) := by
  have h1 : D ≤ D ^ k := Nat.le_self_pow (by omega) D
  have h2 : D ^ k < 2 ^ (D ^ k) := Nat.lt_two_pow_self
  have h3 : D ≤ 2 ^ (D ^ k) := h1.trans h2.le
  exact_mod_cast h3

/-- For `γ > 1`, `2^(D^k) ≤ gridCenterRadius k D γ`. -/
theorem two_pow_le_gridCenterRadius {k D : ℕ} {γ : ℝ} (hγ : 1 < γ) :
    (2 : ℝ) ^ (D ^ k) ≤ gridCenterRadius k D γ := by
  unfold gridCenterRadius
  rw [pow_succ]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (D ^ k) := by positivity
  nlinarith

/-- The Section 4 metric space `GridSpace k D γ`. -/
abbrev GridSpace (k D : ℕ) (γ : ℝ) : Type :=
  GridCenterPoint k D (gridCenterRadius k D γ)

/-- Canonical `MetricSpace` instance on `GridSpace k D γ` for `k ≥ 1`, `γ > 1`. -/
@[instance_reducible]
noncomputable def gridSpaceMetricSpace {k D : ℕ} {γ : ℝ} (hk : 1 ≤ k) (hγ : 1 < γ) :
    MetricSpace (GridSpace k D γ) :=
  gridCenterMetricSpace (two_pow_le_gridCenterRadius hγ) (nat_le_two_pow_pow hk)

/-- Every pair of points in `GridSpace k D γ` is at distance at most
`gridCenterRadius k D γ + 1`. -/
theorem gridSpace_dist_le {k D : ℕ} {γ : ℝ} (hk : 1 ≤ k) (hγ : 1 < γ)
    (x y : GridSpace k D γ) :
    @dist (GridSpace k D γ) (gridSpaceMetricSpace hk hγ).toDist x y ≤
      gridCenterRadius k D γ + 1 := by
  have hR := two_pow_le_gridCenterRadius (k := k) (D := D) hγ
  have hD := nat_le_two_pow_pow (D := D) hk
  cases x with
  | grid p =>
    cases y with
    | grid q =>
      change gridLinfDist p q ≤ gridCenterRadius k D γ + 1
      have h1 := gridLinfDist_le_sub_one p q
      have h2 : ((D - 1 : ℕ) : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr (Nat.sub_le D 1)
      linarith
    | center s =>
      change (if p ∈ s.1 then gridCenterRadius k D γ + 1 else gridCenterRadius k D γ) ≤ _
      split_ifs <;> linarith
  | center s =>
    cases y with
    | grid q =>
      change (if q ∈ s.1 then gridCenterRadius k D γ + 1 else gridCenterRadius k D γ) ≤ _
      split_ifs <;> linarith
    | center t =>
      change |centerLineIndex s - centerLineIndex t| ≤ gridCenterRadius k D γ + 1
      linarith [center_dist_le_pow s t]

/-- Closed ball around a center `z_S` of radius `R` contains all of `Z` and exactly those grid
points `p ∉ S` (Section 4, Eq. `B(z_S, R) = Z ∪ {p_j : j ∉ S}`). -/
theorem gridCenter_closedBall_eq {k D : ℕ} {γ : ℝ} (hk : 1 ≤ k) (hγ : 1 < γ)
    (s : ProperGridSubset k D) :
    @Metric.closedBall (GridSpace k D γ) (gridSpaceMetricSpace hk hγ).toPseudoMetricSpace
        (GridCenterPoint.center s) (gridCenterRadius k D γ) =
      { x | match x with | .grid p => p ∉ s.1 | .center _ => True } := by
  let _ : MetricSpace (GridSpace k D γ) := gridSpaceMetricSpace hk hγ
  ext x
  rw [Metric.mem_closedBall]
  cases x with
  | grid p =>
    change gridCenterDist (.grid p) (.center s) ≤ gridCenterRadius k D γ ↔ p ∉ s.1
    simp only [gridCenterDist]
    split_ifs with hp
    · simp only [add_le_iff_nonpos_right, hp, not_true_eq_false, iff_false]
      norm_num
    · simp [hp]
  | center t =>
    change gridCenterDist (.center t) (.center s) ≤ gridCenterRadius k D γ ↔ True
    simp only [gridCenterDist, iff_true]
    exact (center_dist_le_pow t s).trans (two_pow_le_gridCenterRadius hγ)

/-- Lower bound on `nestedChasingRatio` for `GridSpace k D γ` (Section 4):
`(D^k - 1) / (D - 1) ≤ R̂(GridSpace k D γ, ballFamily _)`. -/
theorem gridSpace_nestedChasingRatio_ge {k D : ℕ} {γ : ℝ}
    (hk : 1 ≤ k) (hD : 3 ≤ D) (hγ : 1 < γ) :
    ENNReal.ofReal (((D ^ k - 1 : ℕ) : ℝ) / ((D - 1 : ℕ) : ℝ)) ≤
      @nestedChasingRatio (GridSpace k D γ) (gridSpaceMetricSpace hk hγ).toPseudoMetricSpace
        (@ballFamily (GridSpace k D γ) (gridSpaceMetricSpace hk hγ).toPseudoMetricSpace) := by
  let _ : MetricSpace (GridSpace k D γ) := gridSpaceMetricSpace hk hγ
  set R := gridCenterRadius k D γ
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (two_pow_le_gridCenterRadius hγ)
  set n := D ^ k
  have hn_ge3 : 3 ≤ n := by
    calc 3 ≤ D := hD
      _ ≤ D ^ k := Nat.le_self_pow (by omega) D
  have hcard_grid : Fintype.card (Fin k → Fin D) = n := by simp [n]
  let p₀ : Fin k → Fin D := fun _ ↦ ⟨0, by omega⟩
  let x₀ : GridSpace k D γ := .grid p₀
  -- Ratio target `b = (n - 1) / (D - 1)`.
  have hD1_pos : (0 : ℝ) < ((D - 1 : ℕ) : ℝ) := by
    have : 0 < D - 1 := by omega
    exact_mod_cast this
  set b_real : ℝ := ((n - 1 : ℕ) : ℝ) / ((D - 1 : ℕ) : ℝ)
  have hb_nn : 0 ≤ b_real := by positivity
  let b : ℝ≥0 := ⟨b_real, hb_nn⟩
  have hR_ge_b : b_real * ((D - 1 : ℕ) : ℝ) ≤ R := by
    dsimp only [b_real]
    rw [div_mul_cancel₀ _ hD1_pos.ne']
    have h1 : ((n - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
      have : n - 1 ≤ 2 ^ n := (Nat.sub_le n 1).trans Nat.lt_two_pow_self.le
      exact_mod_cast this
    exact h1.trans (two_pow_le_gridCenterRadius hγ)
  -- For any nested chasing algorithm `alg`, inductively build the adversary's nested ball sequence.
  refine le_nestedChasingRatio fun alg ↦ ?_
  -- Either `alg` jumps to `Z` early (inflicting cost ≥ R) or stays in `P` for `t` steps (cost ≥ t).
  have hadv : ∀ t (ht : 1 ≤ t) (htn : t ≤ n - 1),
      (∃ (ks : List (Set (GridSpace k D γ))) (hC : ∀ K ∈ ks, K ∈ ballFamily _) (hN : IsNested ks),
        0 < optCost x₀ ks ∧
        (b : ℝ) * optCost x₀ ks ≤ pathCost (alg.trajectory x₀ ks hC hN)) ∨
      (∃ (S : Finset (Fin k → Fin D)) (hSne : S.Nonempty) (hSprop : S ≠ Finset.univ)
         (ks : List (Set (GridSpace k D γ))) (hC : ∀ K ∈ ks, K ∈ ballFamily _) (hN : IsNested ks)
         (hne : ks ≠ []),
        S.card = t ∧ p₀ ∈ S ∧
        ks.getLast hne = Metric.closedBall (.center ⟨S, hSne, hSprop⟩) R ∧
        (∃ p_last : Fin k → Fin D, p_last ∉ S ∧
          alg.trajectory x₀ ks hC hN (Fin.last ks.length) = .grid p_last) ∧
        (t : ℝ) ≤ pathCost (alg.trajectory x₀ ks hC hN)) := by
    intro t ht
    induction t with
    | zero => omega
    | succ m ih =>
      intro hmn
      rcases eq_or_ne m 0 with rfl | hm0
      · -- Base step `t = 1`: request `B₁ = closedBall z_{p₀} R`.
        let S₁ : Finset (Fin k → Fin D) := {p₀}
        have hS₁_ne : S₁.Nonempty := Finset.singleton_nonempty p₀
        have hS₁_prop : S₁ ≠ Finset.univ := by
          intro h
          have hc := congrArg Finset.card h
          simp [S₁, hcard_grid] at hc
          omega
        let s₁ : ProperGridSubset k D := ⟨S₁, hS₁_ne, hS₁_prop⟩
        let B₁ : Set (GridSpace k D γ) := Metric.closedBall (.center s₁) R
        let ks₁ : List (Set (GridSpace k D γ)) := [B₁]
        have hC₁ : ∀ K ∈ ks₁, K ∈ ballFamily _ := by
          intro K hK
          simp only [ks₁, List.mem_singleton] at hK
          exact mem_ballFamily_iff.mpr ⟨.center s₁, R, hR_pos.le, hK⟩
        have hN₁ : IsNested ks₁ := IsNested.singleton B₁
        have hB₁_eq := gridCenter_closedBall_eq hk hγ s₁
        -- Obtain a point `p_wit ∉ S₁` for upper bounding `optCost`.
        have hex_wit : ∃ p_wit : Fin k → Fin D, p_wit ∉ S₁ := by
          by_contra hall
          push Not at hall
          apply hS₁_prop
          ext q; simp [hall q]
        obtain ⟨p_wit, hp_wit⟩ := hex_wit
        have hopt_le : optCost x₀ ks₁ ≤ ((D - 1 : ℕ) : ℝ) := by
          have hmem : (.grid p_wit : GridSpace k D γ) ∈ ks₁.getLast (by simp [ks₁]) := by
            simp only [ks₁, List.getLast_singleton, B₁, R, hB₁_eq, Set.mem_ofPred_eq]
            exact hp_wit
          calc optCost x₀ ks₁ ≤ dist x₀ (.grid p_wit) :=
                optCost_le_dist_of_mem_getLast (by simp [ks₁]) hN₁ hmem
            _ = gridLinfDist p₀ p_wit := rfl
            _ ≤ ((D - 1 : ℕ) : ℝ) := gridLinfDist_le_sub_one p₀ p_wit
        have hopt_pos : 0 < optCost x₀ ks₁ := by
          have hlast_ne : (ks₁.getLast (by simp [ks₁])).Nonempty :=
            ⟨.grid p_wit, by simp only [ks₁, List.getLast_singleton, B₁, R, hB₁_eq]; exact hp_wit⟩
          rw [optCost_eq_infDist_getLast x₀ (by simp [ks₁]) hN₁ hlast_ne, Metric.infDist_eq_iInf]
          have : Nonempty (ks₁.getLast (by simp [ks₁])) := hlast_ne.to_subtype
          have hge1 : (1 : ℝ) ≤ ⨅ z : ks₁.getLast (by simp [ks₁]), dist x₀ z.1 := by
            refine le_ciInf fun z ↦ ?_
            have hz : z.1 ∈ B₁ := by simpa [ks₁] using z.2
            dsimp only [B₁, R] at hz
            rw [hB₁_eq] at hz
            cases hz1 : z.1 with
            | grid q =>
              rw [hz1] at hz
              have hne : p₀ ≠ q := fun heq ↦ hz (by simp [S₁, s₁, heq])
              exact one_le_gridLinfDist_of_ne hne
            | center t =>
              change gridCenterDist (.grid p₀) (.center t) ≥ 1
              simp only [gridCenterDist]
              have h2 : (2 : ℝ) ≤ R := by
                have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
                  have : 2 ≤ 2 ^ n := by
                    calc 2 = 2 ^ 1 := by norm_num
                      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
                  exact_mod_cast this
                exact h1.trans (two_pow_le_gridCenterRadius hγ)
              split_ifs <;> linarith
          linarith
        let x₁ := alg.trajectory x₀ ks₁ hC₁ hN₁ (Fin.last ks₁.length)
        have hx₁_mem : x₁ ∈ B₁ := by
          have hv := (alg.trajectory_valid x₀ ks₁ hC₁ hN₁).mem_getElem ⟨0, by simp [ks₁]⟩
          simpa [x₁, ks₁] using hv
        dsimp only [B₁, R] at hx₁_mem
        rw [hB₁_eq] at hx₁_mem
        have hcost_eq : pathCost (alg.trajectory x₀ ks₁ hC₁ hN₁) = dist x₀ x₁ := by
          rw [pathCost_eq_sum]
          have h0 : alg.trajectory x₀ ks₁ hC₁ hN₁ 0 = x₀ :=
            alg.trajectory_zero x₀ ks₁ hC₁ hN₁ rfl
          have h1 : (∑ i : Fin ks₁.length,
              dist (alg.trajectory x₀ ks₁ hC₁ hN₁ i.castSucc)
                (alg.trajectory x₀ ks₁ hC₁ hN₁ i.succ)) =
              dist (alg.trajectory x₀ ks₁ hC₁ hN₁ 0)
                (alg.trajectory x₀ ks₁ hC₁ hN₁ (Fin.last ks₁.length)) := by
            simp [ks₁]
          rw [h1, h0]
        cases hx₁ : x₁ with
        | center t =>
          left
          refine ⟨ks₁, hC₁, hN₁, hopt_pos, ?_⟩
          rw [hcost_eq, hx₁]
          have hdist_ge : R ≤ dist x₀ (.center t) := by
            change R ≤ gridCenterDist (.grid p₀) (.center t)
            simp only [gridCenterDist]
            split_ifs <;> linarith
          calc (b : ℝ) * optCost x₀ ks₁ ≤ b_real * ((D - 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hopt_le hb_nn
            _ ≤ R := hR_ge_b
            _ ≤ dist x₀ (.center t) := hdist_ge
        | grid q =>
          right
          rw [hx₁] at hx₁_mem
          have hq_ne : p₀ ≠ q := fun heq ↦ hx₁_mem (by simp [S₁, s₁, heq])
          refine ⟨S₁, hS₁_ne, hS₁_prop, ks₁, hC₁, hN₁, by simp [ks₁], by simp [S₁],
            by simp [S₁], by simp [ks₁, B₁, s₁], ⟨q, hx₁_mem, hx₁⟩, ?_⟩
          rw [hcost_eq, hx₁]
          simp only [zero_add, Nat.cast_one]
          exact one_le_gridLinfDist_of_ne hq_ne
      · -- Inductive step `m ≥ 1 → m + 1 ≤ n - 1`: evict `p_last`!
        have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        rcases ih hm1 (Nat.le_of_succ_le hmn) with hwin | hcont
        · exact Or.inl hwin
        · obtain ⟨S, hSne, hSprop, ks, hC, hN, hne, hScard, hp₀S, hlast, ⟨p_last, hp_last, hxlast⟩,
            hcost⟩ := hcont
          let S' : Finset (Fin k → Fin D) := insert p_last S
          have hS'_card : S'.card = m + 1 := by
            rw [Finset.card_insert_of_notMem hp_last, hScard]
          have hS'_ne : S'.Nonempty := ⟨p_last, Finset.mem_insert_self _ _⟩
          have hS'_prop : S' ≠ Finset.univ := by
            intro h
            have hc := congrArg Finset.card h
            rw [hS'_card, Finset.card_univ, hcard_grid] at hc
            omega
          let s' : ProperGridSubset k D := ⟨S', hS'_ne, hS'_prop⟩
          let B' : Set (GridSpace k D γ) := Metric.closedBall (.center s') R
          have hB'_eq := gridCenter_closedBall_eq hk hγ s'
          have hB_eq := gridCenter_closedBall_eq hk hγ ⟨S, hSne, hSprop⟩
          have hB'_sub_last : B' ⊆ ks.getLast hne := by
            rw [hlast]
            dsimp only [B', R]
            rw [hB'_eq, hB_eq]
            intro z hz
            cases z with
            | grid q => exact fun hqS ↦ hz (Finset.mem_insert_of_mem hqS)
            | center _ => trivial
          let ks' : List (Set (GridSpace k D γ)) := ks ++ [B']
          have hC' : ∀ K ∈ ks', K ∈ ballFamily _ := by
            intro K hK
            rw [List.mem_append, List.mem_singleton] at hK
            rcases hK with hK | rfl
            · exact hC K hK
            · exact mem_ballFamily_iff.mpr ⟨.center s', R, hR_pos.le, rfl⟩
          have hN' : IsNested ks' :=
            hN.append_singleton B' fun K hK ↦ hB'_sub_last.trans (hN.getLast_subset hne hK)
          have hne' : ks' ≠ [] := by simp [ks']
          have hlen' : ks'.length = ks.length + 1 := by simp [ks']
          let y := alg.trajectory x₀ ks' hC' hN'
          let prevIdx : Fin (ks'.length + 1) :=
            Fin.cast (by rw [hlen']) (Fin.last ks.length).castSucc
          have hprefix : ∀ i : Fin (ks.length + 1),
              y (Fin.cast (by rw [hlen']) i.castSucc) = alg.trajectory x₀ ks hC hN i := by
            intro i
            dsimp only [y]
            by_cases hi : i.val = 0
            · rw [alg.trajectory_zero x₀ ks' hC' hN' (by simpa using hi),
                alg.trajectory_zero x₀ ks hC hN hi]
            · have htake : ks'.take i.val = ks.take i.val := by
                dsimp only [ks']
                rw [List.take_append_of_le_length (Nat.le_of_lt_succ i.isLt)]
              have hne_take : ks.take i.val ≠ [] := by
                intro hnil
                have hlen := congrArg List.length hnil
                simp only [List.length_take, List.length_nil] at hlen
                omega
              rw [alg.trajectory_of_ne_zero x₀ ks' hC' hN' (by simpa using hi)
                  (by simpa [htake] using hne_take),
                alg.trajectory_of_ne_zero x₀ ks hC hN hi hne_take]
              simp only [Fin.val_cast, Fin.val_castSucc]
              congr 1
          have hsum_eq : pathCost y =
              pathCost (alg.trajectory x₀ ks hC hN) +
                dist (y prevIdx) (y (Fin.last ks'.length)) := by
            rw [pathCost_eq_sum, pathCost_eq_sum]
            have hcast :
                ∑ i : Fin ks'.length, dist (y i.castSucc) (y i.succ) =
                  ∑ i : Fin (ks.length + 1),
                    dist (y (i.cast hlen'.symm).castSucc) (y (i.cast hlen'.symm).succ) := by
              refine Fintype.sum_equiv (finCongr hlen') _ _ fun i ↦ ?_
              simp [finCongr]
            rw [hcast, Fin.sum_univ_castSucc]
            congr 1
            · apply Finset.sum_congr rfl
              intro i _
              have h1 : (i.castSucc.cast hlen'.symm).castSucc =
                  Fin.cast (by rw [hlen']) i.castSucc.castSucc := by ext; simp
              have h2 : (i.castSucc.cast hlen'.symm).succ =
                  Fin.cast (by rw [hlen']) i.succ.castSucc := by ext; simp
              rw [h1, h2, hprefix i.castSucc, hprefix i.succ]
            · have h1 : ((Fin.last ks.length).cast hlen'.symm).castSucc = prevIdx := by
                ext; simp [prevIdx]
              have h2 : ((Fin.last ks.length).cast hlen'.symm).succ = Fin.last ks'.length := by
                ext; simp [hlen']
              rw [h1, h2]
          have hprev_eq : y prevIdx = .grid p_last := by
            rw [hprefix (Fin.last ks.length), hxlast]
          have hnext_mem : y (Fin.last ks'.length) ∈ B' := by
            let lastI : Fin ks'.length := ⟨ks.length, by simp [ks']⟩
            have hv := (alg.trajectory_valid x₀ ks' hC' hN').mem_getElem lastI
            have hlast_eq : Fin.last ks'.length = lastI.succ := by ext; simp [lastI, ks']
            rw [hlast_eq]
            simpa [ks', lastI] using hv
          dsimp only [B', R] at hnext_mem
          rw [hB'_eq] at hnext_mem
          -- Witness `p_wit ∉ S'` for `optCost`.
          have hex_wit : ∃ p_wit : Fin k → Fin D, p_wit ∉ S' := by
            by_contra hall
            push Not at hall
            apply hS'_prop
            ext q; simp [hall q]
          obtain ⟨p_wit, hp_wit⟩ := hex_wit
          have hopt_le : optCost x₀ ks' ≤ ((D - 1 : ℕ) : ℝ) := by
            have hmem : (.grid p_wit : GridSpace k D γ) ∈ ks'.getLast hne' := by
              simp only [ks', List.getLast_append_singleton, B', R, hB'_eq, Set.mem_ofPred_eq]
              exact hp_wit
            calc optCost x₀ ks' ≤ dist x₀ (.grid p_wit) :=
                  optCost_le_dist_of_mem_getLast hne' hN' hmem
              _ = gridLinfDist p₀ p_wit := rfl
              _ ≤ ((D - 1 : ℕ) : ℝ) := gridLinfDist_le_sub_one p₀ p_wit
          have hopt_pos : 0 < optCost x₀ ks' := by
            have hlast_ne : (ks'.getLast hne').Nonempty :=
              ⟨.grid p_wit, by
                simp only [ks', List.getLast_append_singleton, B', R, hB'_eq]; exact hp_wit⟩
            rw [optCost_eq_infDist_getLast x₀ hne' hN' hlast_ne, Metric.infDist_eq_iInf]
            have : Nonempty (ks'.getLast hne') := hlast_ne.to_subtype
            have hge1 : (1 : ℝ) ≤ ⨅ z : ks'.getLast hne', dist x₀ z.1 := by
              refine le_ciInf fun z ↦ ?_
              have hz : z.1 ∈ B' := by simpa [ks'] using z.2
              dsimp only [B', R] at hz
              rw [hB'_eq] at hz
              cases hz1 : z.1 with
              | grid q =>
                rw [hz1] at hz
                have hne : p₀ ≠ q := fun heq ↦ hz (Finset.mem_insert_of_mem (heq ▸ hp₀S))
                exact one_le_gridLinfDist_of_ne hne
              | center t =>
                change 1 ≤ gridCenterDist (.grid p₀) (.center t)
                simp only [gridCenterDist]
                have h2 : (2 : ℝ) ≤ R := by
                  have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
                    have : 2 ≤ 2 ^ n := by
                      calc 2 = 2 ^ 1 := by norm_num
                        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
                    exact_mod_cast this
                  exact h1.trans (two_pow_le_gridCenterRadius hγ)
                split_ifs <;> linarith
            linarith
          cases hnext : y (Fin.last ks'.length) with
          | center t =>
            left
            refine ⟨ks', hC', hN', hopt_pos, ?_⟩
            rw [hsum_eq, hprev_eq, hnext]
            have hdist_ge : R ≤ dist (.grid p_last : GridSpace k D γ) (.center t) := by
              change R ≤ gridCenterDist (.grid p_last) (.center t)
              simp only [gridCenterDist]
              split_ifs <;> linarith
            have hcost_nn : 0 ≤ pathCost (alg.trajectory x₀ ks hC hN) := pathCost_nonneg _
            calc (b : ℝ) * optCost x₀ ks' ≤ b_real * ((D - 1 : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_left hopt_le hb_nn
              _ ≤ R := hR_ge_b
              _ ≤ pathCost (alg.trajectory x₀ ks hC hN) +
                    dist (.grid p_last : GridSpace k D γ) (.center t) := by linarith
          | grid q =>
            right
            rw [hnext] at hnext_mem
            have hne_pq : p_last ≠ q := fun heq ↦ hnext_mem (heq ▸ Finset.mem_insert_self _ _)
            refine ⟨S', hS'_ne, hS'_prop, ks', hC', hN', hne', hS'_card,
              Finset.mem_insert_of_mem hp₀S, by simp [ks', B', s'], ⟨q, hnext_mem, hnext⟩, ?_⟩
            rw [hsum_eq, hprev_eq, hnext]
            have h1 : 1 ≤ dist (.grid p_last : GridSpace k D γ) (.grid q) :=
              one_le_gridLinfDist_of_ne hne_pq
            push_cast
            linarith
  have hn1_ge1 : 1 ≤ n - 1 := by omega
  rcases hadv (n - 1) hn1_ge1 le_rfl with ⟨ks, hC, hN, hopt_pos, hcost⟩ |
      ⟨S, hSne, hSprop, ks, hC, hN, hne, hScard, hp₀S, hlast, ⟨p_last, hp_last, _⟩, hcost⟩
  · have hcoe : ENNReal.ofReal b_real = (b : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hb_nn
    rw [hcoe]
    exact le_nestedCompetitiveRatio_of_instance alg x₀ ks hC hN hopt_pos hcost
  · have hB_eq := gridCenter_closedBall_eq hk hγ ⟨S, hSne, hSprop⟩
    have hopt_le : optCost x₀ ks ≤ ((D - 1 : ℕ) : ℝ) := by
      have hmem : (.grid p_last : GridSpace k D γ) ∈ ks.getLast hne := by
        rw [hlast]
        dsimp only [R]
        rw [hB_eq]
        exact hp_last
      calc optCost x₀ ks ≤ dist x₀ (.grid p_last) := optCost_le_dist_of_mem_getLast hne hN hmem
        _ = gridLinfDist p₀ p_last := rfl
        _ ≤ ((D - 1 : ℕ) : ℝ) := gridLinfDist_le_sub_one p₀ p_last
    have hopt_pos : 0 < optCost x₀ ks := by
      have hlast_ne : (ks.getLast hne).Nonempty :=
        ⟨.grid p_last, by rw [hlast]; dsimp only [R]; rw [hB_eq]; exact hp_last⟩
      rw [optCost_eq_infDist_getLast x₀ hne hN hlast_ne, Metric.infDist_eq_iInf]
      have : Nonempty (ks.getLast hne) := hlast_ne.to_subtype
      have hge1 : (1 : ℝ) ≤ ⨅ z : ks.getLast hne, dist x₀ z.1 := by
        refine le_ciInf fun z ↦ ?_
        have hz : z.1 ∈ Metric.closedBall (.center ⟨S, hSne, hSprop⟩) R := by
          rw [← hlast]; exact z.2
        dsimp only [R] at hz
        rw [hB_eq] at hz
        cases hz1 : z.1 with
        | grid q =>
          rw [hz1] at hz
          have hne_q : p₀ ≠ q := fun heq ↦ hz (heq ▸ hp₀S)
          exact one_le_gridLinfDist_of_ne hne_q
        | center t =>
          change 1 ≤ gridCenterDist (.grid p₀) (.center t)
          simp only [gridCenterDist]
          have h2 : (2 : ℝ) ≤ R := by
            have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
              have : 2 ≤ 2 ^ n := by
                calc 2 = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
              exact_mod_cast this
            exact h1.trans (two_pow_le_gridCenterRadius hγ)
          split_ifs <;> linarith
      linarith
    have hmul : (b : ℝ) * optCost x₀ ks ≤ pathCost (alg.trajectory x₀ ks hC hN) := by
      calc (b : ℝ) * optCost x₀ ks ≤ b_real * ((D - 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hopt_le hb_nn
        _ = ((n - 1 : ℕ) : ℝ) := div_mul_cancel₀ _ hD1_pos.ne'
        _ ≤ pathCost (alg.trajectory x₀ ks hC hN) := hcost
    have hcoe : ENNReal.ofReal b_real = (b : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hb_nn
    rw [hcoe]
    exact le_nestedCompetitiveRatio_of_instance alg x₀ ks hC hN hopt_pos hmul

/-- Bounds on `gammaCoverDim` of `GridSpace k D γ`:
`k log_γ 3 ≤ dim_γ(GridSpace k D γ) ≤ (2 + log_γ 2) · (k · log_γ (1 + 2γ))`. -/
theorem gridSpace_gammaCoverDim_bounds {k D : ℕ} {γ : ℝ}
    (hk : 1 ≤ k) (hD : 3 ≤ D) (hγ : 1 < γ) :
    ENNReal.ofReal ((k : ℝ) * Real.logb γ 3) ≤
      @gammaCoverDim (GridSpace k D γ) (gridSpaceMetricSpace hk hγ).toPseudoMetricSpace γ ∧
    @gammaCoverDim (GridSpace k D γ) (gridSpaceMetricSpace hk hγ).toPseudoMetricSpace γ ≤
      ENNReal.ofReal ((2 + Real.logb γ 2) * ((k : ℝ) * Real.logb γ (1 + 2 * γ))) := by
  let _ : MetricSpace (GridSpace k D γ) := gridSpaceMetricSpace hk hγ
  have hγ_pos : 0 < γ := by linarith
  let P : Set (GridSpace k D γ) := Set.range GridCenterPoint.grid
  let Z : Set (GridSpace k D γ) := Set.range GridCenterPoint.center
  have hPZ : P ∪ Z = Set.univ := by
    ext x
    cases x with
    | grid p => simp [P]
    | center s => simp [Z]
  let p₀ : Fin k → Fin D := fun _ ↦ ⟨0, by omega⟩
  let p₁ : Fin k → Fin D := fun _ ↦ ⟨1, by omega⟩
  have hp01 : p₀ ≠ p₁ := by
    intro h
    have h0 := congrFun h ⟨0, hk⟩
    simp [p₀, p₁] at h0
  have hPne : P.Nonempty := ⟨.grid p₀, p₀, rfl⟩
  have hPnontriv : Nontrivial P :=
    ⟨⟨⟨.grid p₀, p₀, rfl⟩, ⟨.grid p₁, p₁, rfl⟩, fun h ↦
      hp01 (GridCenterPoint.grid.inj (congrArg Subtype.val h))⟩⟩
  have hZne : Z.Nonempty := by
    let S₁ : Finset (Fin k → Fin D) := {p₀}
    have hS₁_prop : S₁ ≠ Finset.univ := by
      intro h
      have hp1_mem : p₁ ∈ S₁ := by rw [h]; exact Finset.mem_univ p₁
      exact hp01 (Finset.mem_singleton.mp hp1_mem).symm
    exact ⟨.center ⟨S₁, Finset.singleton_nonempty p₀, hS₁_prop⟩, _, rfl⟩
  have hPbdd : Bornology.IsBounded P := Set.Finite.isBounded (Set.toFinite P)
  have hZbdd : Bornology.IsBounded Z := Set.Finite.isBounded (Set.toFinite Z)
  have hPdiam : Metric.diam P ≤ (2 : ℝ) ^ (D ^ k) := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    have h1 := gridLinfDist_le_sub_one p q
    have h2 : ((D - 1 : ℕ) : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr (Nat.sub_le D 1)
    exact h1.trans (h2.trans (nat_le_two_pow_pow hk))
  have hZdiam : Metric.diam Z ≤ (2 : ℝ) ^ (D ^ k) := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩
    exact center_dist_le_pow s₁ s₂
  have hsep : ∀ x ∈ P, ∀ y ∈ Z, gridCenterRadius k D γ ≤ dist x y := by
    rintro _ ⟨p, rfl⟩ _ ⟨s, rfl⟩
    change gridCenterRadius k D γ ≤ gridCenterDist (.grid p) (.center s)
    simp only [gridCenterDist]
    split_ifs <;> linarith
  have hdiam_le : 2 * γ * max (Metric.diam P) (Metric.diam Z) ≤ gridCenterRadius k D γ := by
    unfold gridCenterRadius
    rw [pow_succ]
    have hmax : max (Metric.diam P) (Metric.diam Z) ≤ (2 : ℝ) ^ (D ^ k) := max_le hPdiam hZdiam
    nlinarith
  have hunion : gammaCoverDim (GridSpace k D γ) γ = max (gammaCoverDim P γ) (gammaCoverDim Z γ) :=
    doubling_union P Z hPZ hPne hZne hPbdd hZbdd (Or.inl hPnontriv) hγ
      (lt_of_lt_of_le (by positivity) (two_pow_le_gridCenterRadius hγ)) hsep hdiam_le
  -- Lower bound on `dim_γ(P)`: interior point `p₁ = (1, ..., 1)` with radius `(2γ - 1) / γ`.
  have hP_low : ENNReal.ofReal ((k : ℝ) * Real.logb γ 3) ≤ gammaCoverDim P γ := by
    set r₁ : ℝ := (2 * γ - 1) / γ
    have hr₁_pos : 0 < r₁ := div_pos (by linarith) hγ_pos
    have hr₁_gt1 : 1 < r₁ := (one_lt_div hγ_pos).mpr (by linarith)
    have hr₂_lt1 : r₁ / γ < 1 := by
      dsimp only [r₁]
      rw [div_div, div_lt_one (by positivity)]
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hγ.ne')]
    let S3 : Finset P :=
      Finset.univ.image fun q : Fin k → Fin 3 ↦
        (⟨.grid (fun i ↦ ⟨(q i).val, by have := (q i).isLt; omega⟩), _, rfl⟩ : P)
    have hS3_card : S3.card = 3 ^ k := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro q₁ q₂ h
        ext i
        have h1 : (fun j : Fin k ↦ (⟨(q₁ j).val, by have := (q₁ j).isLt; omega⟩ : Fin D)) =
            (fun j : Fin k ↦ (⟨(q₂ j).val, by have := (q₂ j).isLt; omega⟩ : Fin D)) :=
          GridCenterPoint.grid.inj (congrArg Subtype.val h)
        have h2 := congrFun h1 i
        simpa using congrArg Fin.val h2
    have hS3_sub : (S3 : Set P) ⊆ Metric.ball (⟨.grid p₁, p₁, rfl⟩ : P) r₁ := by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, S3] at hx
      obtain ⟨q, rfl⟩ := hx
      rw [Metric.mem_ball]
      change gridLinfDist (fun i ↦ ⟨(q i).val, by have := (q i).isLt; omega⟩) p₁ < r₁
      have hle1 : gridLinfDist (fun i ↦ ⟨(q i).val, by have := (q i).isLt; omega⟩) p₁ ≤ 1 := by
        unfold gridLinfDist
        have hnat : Finset.univ.sup (fun i : Fin k ↦ natDist (q i).val (p₁ i).val) ≤ 1 := by
          refine Finset.sup_le fun i _ ↦ ?_
          have hqi := (q i).isLt
          simp only [p₁, natDist]
          omega
        exact_mod_cast hnat
      exact lt_of_le_of_lt hle1 hr₁_gt1
    have hcov_ge : (3 ^ k : ℕ∞) ≤ openCoveringNumber (r₁ / γ)
        (Metric.ball (⟨.grid p₁, p₁, rfl⟩ : P) r₁) := by
      refine le_openCoveringNumber fun C hC ↦ ?_
      have hS3_sub_C : (S3 : Set P) ⊆ C := by
        intro x hx
        obtain ⟨y, hyC, hxy⟩ := Set.mem_iUnion₂.mp (hC (hS3_sub hx))
        have hxy_eq : x = y := by
          by_contra hne
          obtain ⟨px, hpx⟩ := x.2
          obtain ⟨py, hpy⟩ := y.2
          have hne_p : px ≠ py := fun heq ↦ hne (Subtype.ext (by rw [← hpx, ← hpy, heq]))
          have h1 : 1 ≤ dist x y := by
            change 1 ≤ dist x.1 y.1
            rw [← hpx, ← hpy]
            exact one_le_gridLinfDist_of_ne hne_p
          have h2 : dist x y < r₁ / γ := hxy
          linarith
        rwa [hxy_eq]
      calc (3 ^ k : ℕ∞) = (S3.card : ℕ∞) := by rw [hS3_card, Nat.cast_pow, Nat.cast_ofNat]
        _ = (S3 : Set P).encard := (Set.encard_coe_eq_coe_finsetCard S3).symm
        _ ≤ C.encard := Set.encard_le_encard hS3_sub_C
    have hconst_ge : (3 ^ k : ℕ∞) ≤ gammaCoverConst P γ :=
      hcov_ge.trans (openCoveringNumber_ball_le_gammaCoverConst _ hr₁_pos)
    by_cases htop : gammaCoverConst P γ = ⊤
    · rw [(gammaCoverDim_eq_top_iff P γ).mpr htop]; exact le_top
    · lift gammaCoverConst P γ to ℕ using htop with m hm
      rw [gammaCoverDim_of_const_eq_coe hm.symm]
      have hm_ge : (3 : ℝ) ^ k ≤ (m : ℝ) := by exact_mod_cast hconst_ge
      refine ENNReal.ofReal_le_ofReal ?_
      have hlog := Real.logb_le_logb_of_le hγ (by positivity) hm_ge
      rwa [Real.logb_pow] at hlog
  -- Upper bound on `dim_γ(P)` via isometric embedding into `PiLp ⊤ (Fin k → ℝ)`.
  have hP_up : gammaCoverDim P γ ≤
      ENNReal.ofReal ((2 + Real.logb γ 2) * ((k : ℝ) * Real.logb γ (1 + 2 * γ))) := by
    let fP : P → PiLp ⊤ (fun _ : Fin k ↦ ℝ) := fun x ↦
      WithLp.toLp ⊤ (fun i ↦ ((x.2.choose i).val : ℝ))
    have hfP_iso : Isometry fP := by
      refine Isometry.of_dist_eq fun x y ↦ ?_
      obtain ⟨px, hpx⟩ := x.2
      obtain ⟨py, hpy⟩ := y.2
      have hx_eq : x.2.choose = px := GridCenterPoint.grid.inj (x.2.choose_spec.trans hpx.symm)
      have hy_eq : y.2.choose = py := GridCenterPoint.grid.inj (y.2.choose_spec.trans hpy.symm)
      change dist (fP x) (fP y) = dist x.1 y.1
      rw [← hpx, ← hpy, dist_eq_norm]
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      rw [PiLp.norm_eq_ciSup]
      simp only [PiLp.sub_apply]
      change (⨆ i : Fin k, ‖(fP x) i - (fP y) i‖) = gridLinfDist px py
      unfold gridLinfDist
      have hcoord : ∀ i : Fin k,
          ‖(fP x) i - (fP y) i‖ = (natDist (px i).val (py i).val : ℝ) := by
        intro i
        simp only [fP, hx_eq, hy_eq, Real.norm_eq_abs, natDist]
        rcases le_total (px i).val (py i).val with h | h
        · rw [Nat.sub_eq_zero_of_le h, zero_add, abs_of_nonpos (by
            have : ((px i).val : ℝ) ≤ (py i).val := Nat.cast_le.mpr h; linarith), Nat.cast_sub h]
          ring
        · rw [Nat.sub_eq_zero_of_le h, add_zero, abs_of_nonneg (by
            have : ((py i).val : ℝ) ≤ (px i).val := Nat.cast_le.mpr h; linarith), Nat.cast_sub h]
      simp_rw [hcoord]
      have hsup : (⨆ i : Fin k, (natDist (px i).val (py i).val : ℝ)) =
          ((Finset.univ.sup fun i : Fin k ↦ natDist (px i).val (py i).val : ℕ) : ℝ) := by
        apply le_antisymm
        · refine ciSup_le fun i ↦ ?_
          exact_mod_cast Finset.le_sup (f := fun j : Fin k ↦ natDist (px j).val (py j).val)
            (Finset.mem_univ i)
        · have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne
            (fun i : Fin k ↦ natDist (px i).val (py i).val)
          rw [hi₀]
          exact le_ciSup (f := fun i : Fin k ↦ (natDist (px i).val (py i).val : ℝ))
            (Set.finite_range _).bddAbove i₀
      exact hsup
    have hsub := doubling_submetric (Set.range fP) hγ
    have hvec := (doubling_vector (PiLp ⊤ (fun _ : Fin k ↦ ℝ)) hγ).2
    have hfin : Module.finrank ℝ (PiLp ⊤ (fun _ : Fin k ↦ ℝ)) = k := by
      have e := WithLp.linearEquiv ⊤ ℝ (Fin k → ℝ)
      rw [e.finrank_eq]; simp
    rw [hfin] at hvec
    have h1 : gammaCoverDim P γ ≤ gammaCoverDim (Set.range fP) γ :=
      gammaCoverDim_le_range_of_isometry hfP_iso hγ
    have h2 : 0 ≤ 2 + Real.logb γ 2 := by
      linarith [Real.logb_nonneg hγ (by norm_num : (1 : ℝ) ≤ 2)]
    calc gammaCoverDim P γ ≤ gammaCoverDim (Set.range fP) γ := h1
      _ ≤ ENNReal.ofReal (2 + Real.logb γ 2) * gammaCoverDim (PiLp ⊤ (fun _ : Fin k ↦ ℝ)) γ := hsub
      _ ≤ ENNReal.ofReal (2 + Real.logb γ 2) *
            ENNReal.ofReal ((k : ℝ) * Real.logb γ (1 + 2 * γ)) := by gcongr
      _ = ENNReal.ofReal ((2 + Real.logb γ 2) * ((k : ℝ) * Real.logb γ (1 + 2 * γ))) :=
          (ENNReal.ofReal_mul h2).symm
  -- Upper bound on `dim_γ(Z)` via isometric embedding into `ℝ`.
  have hZ_up : gammaCoverDim Z γ ≤
      ENNReal.ofReal ((2 + Real.logb γ 2) * ((k : ℝ) * Real.logb γ (1 + 2 * γ))) := by
    let fZ : Z → ℝ := fun x ↦ centerLineIndex x.2.choose
    have hfZ_iso : Isometry fZ := by
      refine Isometry.of_dist_eq fun x y ↦ ?_
      obtain ⟨sx, hsx⟩ := x.2
      obtain ⟨sy, hsy⟩ := y.2
      have hx_eq : x.2.choose = sx := GridCenterPoint.center.inj (x.2.choose_spec.trans hsx.symm)
      have hy_eq : y.2.choose = sy := GridCenterPoint.center.inj (y.2.choose_spec.trans hsy.symm)
      change |fZ x - fZ y| = dist x.1 y.1
      rw [← hsx, ← hsy]
      simp only [fZ, hx_eq, hy_eq]
      rfl
    have hsub := doubling_submetric (Set.range fZ) hγ
    have hvec := (doubling_vector ℝ hγ).2
    have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
    rw [hfin, Nat.cast_one, one_mul] at hvec
    have h1 : gammaCoverDim Z γ ≤ gammaCoverDim (Set.range fZ) γ :=
      gammaCoverDim_le_range_of_isometry hfZ_iso hγ
    have h2 : 0 ≤ 2 + Real.logb γ 2 := by
      linarith [Real.logb_nonneg hγ (by norm_num : (1 : ℝ) ≤ 2)]
    have hlog_nn : 0 ≤ Real.logb γ (1 + 2 * γ) := Real.logb_nonneg hγ (by linarith)
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    calc gammaCoverDim Z γ ≤ gammaCoverDim (Set.range fZ) γ := h1
      _ ≤ ENNReal.ofReal (2 + Real.logb γ 2) * gammaCoverDim ℝ γ := hsub
      _ ≤ ENNReal.ofReal (2 + Real.logb γ 2) * ENNReal.ofReal (Real.logb γ (1 + 2 * γ)) := by
          gcongr
      _ = ENNReal.ofReal ((2 + Real.logb γ 2) * Real.logb γ (1 + 2 * γ)) :=
          (ENNReal.ofReal_mul h2).symm
      _ ≤ ENNReal.ofReal ((2 + Real.logb γ 2) * ((k : ℝ) * Real.logb γ (1 + 2 * γ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc (2 + Real.logb γ 2) * Real.logb γ (1 + 2 * γ)
              = (2 + Real.logb γ 2) * (1 * Real.logb γ (1 + 2 * γ)) := by ring
            _ ≤ (2 + Real.logb γ 2) * ((k : ℝ) * Real.logb γ (1 + 2 * γ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk_ge1 hlog_nn) h2
  rw [hunion]
  exact ⟨hP_low.trans (le_max_left _ _), max_le hP_up hZ_up⟩

/-- **Counterexample to the literal `∀ ρ > 0` quantifier in Theorem `\ref{doubling}`**:
for any `γ > 1`, any constant `c₂ > 0`, and any `N > 1`, there exists `ρ > 0` such that no metric
space `(X, d)` can simultaneously have `dim_γ(X) ≤ c₂ ρ` and `R̂(X, ballFamily X) ≥ N`. -/
theorem doubling_small_rho_counterexample {γ c₂ N : ℝ} (hγ : 1 < γ) (hc₂ : 0 < c₂) (hN : 1 < N) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (X : Type) [MetricSpace X],
      gammaCoverDim X γ ≤ ENNReal.ofReal (c₂ * ρ) →
      ¬ (ENNReal.ofReal N ≤ nestedChasingRatio X (ballFamily X)) := by
  have hlog2_pos : 0 < Real.logb γ 2 := Real.logb_pos hγ one_lt_two
  refine ⟨Real.logb γ 2 / (2 * c₂), by positivity, fun X _ hdim hrat ↦ ?_⟩
  have hsub : Subsingleton X := by
    by_contra hnot
    rw [not_subsingleton_iff_nontrivial] at hnot
    have h2 := two_le_gammaCoverConst_of_nontrivial X hγ
    have hge : ENNReal.ofReal (Real.logb γ 2) ≤ gammaCoverDim X γ := by
      by_cases htop : gammaCoverConst X γ = ⊤
      · rw [(gammaCoverDim_eq_top_iff X γ).mpr htop]; exact le_top
      · lift gammaCoverConst X γ to ℕ using htop with n hn
        rw [gammaCoverDim_of_const_eq_coe hn.symm]
        refine ENNReal.ofReal_le_ofReal ?_
        exact Real.logb_le_logb_of_le hγ (by norm_num) (by exact_mod_cast h2)
    have hlt :
        ENNReal.ofReal (c₂ * (Real.logb γ 2 / (2 * c₂))) < ENNReal.ofReal (Real.logb γ 2) := by
      refine (ENNReal.ofReal_lt_ofReal_iff hlog2_pos).mpr ?_
      have heq : c₂ * (Real.logb γ 2 / (2 * c₂)) = Real.logb γ 2 / 2 := by
        field_simp [hc₂.ne']
      rw [heq]; linarith
    exact not_lt_of_ge (hge.trans hdim) hlt
  -- On a subsingleton metric space, every trajectory has cost `0`, so `R̂(X) = 0`.
  have hzero : nestedChasingRatio X (ballFamily X) = 0 := by
    let alg0 : NestedChasingAlgorithm X (ballFamily X) :=
      ⟨fun _ ks hne hC _ ↦ (nonempty_of_mem_ballFamily (hC _ (List.getLast_mem hne))).some,
       fun _ ks hne hC _ ↦ (nonempty_of_mem_ballFamily (hC _ (List.getLast_mem hne))).some_mem⟩
    have hc0 : nestedCompetitiveRatio alg0 = 0 := by
      rw [← le_zero_iff, ← ENNReal.coe_zero, nestedCompetitiveRatio_le_iff]
      intro x₀ ks hC hN'
      rw [pathCost_eq_sum]
      simp only [NNReal.coe_zero, zero_mul]
      rw [Finset.sum_eq_zero fun i _ ↦ by
        rw [Subsingleton.elim (alg0.trajectory x₀ ks hC hN' i.castSucc)
          (alg0.trajectory x₀ ks hC hN' i.succ), dist_self]]
    exact le_antisymm ((nestedChasingRatio_le alg0).trans hc0.le) zero_le
  rw [hzero] at hrat
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal N := ENNReal.ofReal_pos.mpr (by linarith)
  exact not_lt_of_ge hrat hpos

/-- **Repaired Theorem `\ref{doubling}` (Section 4)**: for any `γ > 1`, there exist constants
`c₁, c₂ > 0` depending only on `γ` such that for every `ρ ≥ 1` and `N > 0`, there exists a finite
metric space `(X, d)` with `c₁ ρ ≤ dim_γ(X) ≤ c₂ ρ` and
`N ≤ R̂(X, ballFamily X) ≤ R(X, ballFamily X)`. -/
theorem doubling {γ : ℝ} (hγ : 1 < γ) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ (ρ N : ℝ), 1 ≤ ρ → 0 < N →
      ∃ (X : Type) (_ : MetricSpace X),
        Finite X ∧
        ENNReal.ofReal (c₁ * ρ) ≤ gammaCoverDim X γ ∧
        gammaCoverDim X γ ≤ ENNReal.ofReal (c₂ * ρ) ∧
        ENNReal.ofReal N ≤ nestedChasingRatio X (ballFamily X) ∧
        nestedChasingRatio X (ballFamily X) ≤ chasingRatio X (ballFamily X) := by
  have hlog3_pos : 0 < Real.logb γ 3 := Real.logb_pos hγ (by norm_num)
  have hlog2_nn : 0 ≤ Real.logb γ 2 := Real.logb_nonneg hγ (by norm_num)
  have hlog12_pos : 0 < Real.logb γ (1 + 2 * γ) := Real.logb_pos hγ (by linarith)
  refine ⟨Real.logb γ 3, hlog3_pos,
    3 * ((2 + Real.logb γ 2) * Real.logb γ (1 + 2 * γ)), by positivity,
    fun ρ N hρ hN ↦ ?_⟩
  let k : ℕ := Nat.ceil ρ + 1
  have hk_ge2 : 2 ≤ k := by
    have : 1 ≤ Nat.ceil ρ := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have hle : ρ ≤ (Nat.ceil ρ : ℝ) := Nat.le_ceil ρ
      rw [h0] at hle; simp at hle; linarith
    omega
  have hk_ge1 : 1 ≤ k := by omega
  let D : ℕ := max 3 (Nat.ceil N + 1)
  have hD_ge3 : 3 ≤ D := le_max_left _ _
  let instM : MetricSpace (GridSpace k D γ) := gridSpaceMetricSpace hk_ge1 hγ
  refine ⟨GridSpace k D γ, instM, Finite.of_fintype _, ?_, ?_, ?_,
    nestedChasingRatio_le_chasingRatio _ _⟩
  · have hlow := (gridSpace_gammaCoverDim_bounds hk_ge1 hD_ge3 hγ).1
    refine (ENNReal.ofReal_le_ofReal ?_).trans hlow
    have hρ_le_k : ρ ≤ (k : ℝ) := by
      have h1 : ρ ≤ (Nat.ceil ρ : ℝ) := Nat.le_ceil ρ
      dsimp only [k]; push_cast; linarith
    exact mul_comm (Real.logb γ 3) ρ ▸ mul_le_mul_of_nonneg_right hρ_le_k hlog3_pos.le
  · have hup := (gridSpace_gammaCoverDim_bounds hk_ge1 hD_ge3 hγ).2
    refine hup.trans (ENNReal.ofReal_le_ofReal ?_)
    have hk_le : (k : ℝ) ≤ 3 * ρ := by
      have hlt : (Nat.ceil ρ : ℝ) < ρ + 1 := Nat.ceil_lt_add_one (by linarith)
      dsimp only [k]; push_cast; linarith
    have hcoef_nn : 0 ≤ (2 + Real.logb γ 2) * Real.logb γ (1 + 2 * γ) := by positivity
    calc (2 + Real.logb γ 2) * ((k : ℝ) * Real.logb γ (1 + 2 * γ))
        = (k : ℝ) * ((2 + Real.logb γ 2) * Real.logb γ (1 + 2 * γ)) := by ring
      _ ≤ (3 * ρ) * ((2 + Real.logb γ 2) * Real.logb γ (1 + 2 * γ)) :=
          mul_le_mul_of_nonneg_right hk_le hcoef_nn
      _ = 3 * ((2 + Real.logb γ 2) * Real.logb γ (1 + 2 * γ)) * ρ := by ring
  · have hrat := gridSpace_nestedChasingRatio_ge hk_ge1 hD_ge3 hγ
    refine (ENNReal.ofReal_le_ofReal ?_).trans hrat
    have hD_gt_N : N ≤ (D : ℝ) := by
      have h1 : N ≤ (Nat.ceil N : ℝ) := Nat.le_ceil N
      have h2 : Nat.ceil N + 1 ≤ D := le_max_right _ _
      have h3 : (Nat.ceil N : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast h2
      linarith
    have hD1_pos : (0 : ℝ) < ((D - 1 : ℕ) : ℝ) := by
      have : 0 < D - 1 := by omega
      exact_mod_cast this
    have hD_le_frac : (D : ℝ) ≤ ((D ^ k - 1 : ℕ) : ℝ) / ((D - 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hD1_pos]
      have hnat : D * (D - 1) ≤ D ^ k - 1 := by
        have hsq : D ^ 2 ≤ D ^ k := Nat.pow_le_pow_right (by omega) hk_ge2
        have h1 : D * (D - 1) + 1 ≤ D * D := by
          have : D * (D - 1) + D = D * D := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
          omega
        rw [sq] at hsq
        omega
      exact_mod_cast hnat
    exact hD_gt_N.trans hD_le_frac

/-! ### Section 5: Greedy Upper Bound on `R̂(X)` for Nested Ball Chasing -/

/-- The problem-space set `P_{x₀, S} = B(x₀, d*)` for a starting point `x₀` and nonempty nested
ball sequence `S = (B₁, ..., B_T)`, where `d* = infDist x₀ B_T` (Section 5). -/
noncomputable def problemSpaceSet {X : Type*} [PseudoMetricSpace X] (x₀ : X)
    (ks : List (Set X)) (hne : ks ≠ []) : Set X :=
  Metric.ball x₀ (Metric.infDist x₀ (ks.getLast hne))

/-- **Theorem 5.1**: On an arbitrary metric space `(X, d)`, the nested ball
chasing competitive ratio satisfies
`R̂(X) ≤ sup_{x₀ ∈ X, S nested ball sequence} (2 |P_{x₀, S}| - 1)`. -/
theorem greedy (X : Type*) [MetricSpace X] :
    nestedChasingRatio X (ballFamily X) ≤
      ⨆ (x₀ : X) (ks : List (Set X)) (hne : ks ≠ [])
        (_ : ∀ K ∈ ks, K ∈ ballFamily X) (_ : IsNested ks),
        (((2 * (problemSpaceSet x₀ ks hne).encard - 1 : ℕ∞) : ℝ≥0∞)) := by
  classical
  set S_sup : ℕ∞ :=
    ⨆ (x₀ : X) (ks : List (Set X)) (hne : ks ≠ [])
      (_ : ∀ K ∈ ks, K ∈ ballFamily X) (_ : IsNested ks),
      (problemSpaceSet x₀ ks hne).encard
  by_cases htop : S_sup = ⊤
  · -- When `S_sup = ⊤`, the RHS supremum is `⊤`.
    have hrhs_top :
        (⨆ (x₀ : X) (ks : List (Set X)) (hne : ks ≠ [])
          (_ : ∀ K ∈ ks, K ∈ ballFamily X) (_ : IsNested ks),
          (((2 * (problemSpaceSet x₀ ks hne).encard - 1 : ℕ∞) : ℝ≥0∞))) = ⊤ := by
      rw [eq_top_iff]
      refine le_of_forall_lt fun c hc ↦ ?_
      lift c to ℝ≥0 using hc.ne
      set n : ℕ := Nat.ceil (c : ℝ) + 2
      have hlt' : (n : ℕ∞) < S_sup := by
        rw [htop]
        exact lt_top_iff_ne_top.mpr (ENat.natCast_ne_top n)
      simp only [S_sup, lt_iSup_iff] at hlt'
      obtain ⟨x₀, ks, hne, hC, hN, hcard⟩ := hlt'
      have h2m : ((n : ℕ∞) : ℝ≥0∞) ≤
          ((2 * (problemSpaceSet x₀ ks hne).encard - 1 : ℕ∞) : ℝ≥0∞) := by
        apply ENat.toENNReal_mono
        by_cases he : (problemSpaceSet x₀ ks hne).encard = ⊤
        · rw [he, ENat.mul_top (by decide)]; simp
        · lift (problemSpaceSet x₀ ks hne).encard to ℕ using he with c₀ hc₀
          have hn_lt : n < c₀ := by exact_mod_cast hcard
          have hle : n ≤ 2 * c₀ - 1 := by omega
          exact_mod_cast hle
      have hc_lt_n : (c : ℝ≥0∞) < ((n : ℕ∞) : ℝ≥0∞) := by
        have h1 : (c : ℝ) < (n : ℝ) := by
          have := Nat.le_ceil (c : ℝ); dsimp only [n]; push_cast; linarith
        rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h1
      exact lt_of_lt_of_le (lt_of_lt_of_le hc_lt_n h2m)
        (le_iSup_of_le x₀ (le_iSup_of_le ks (le_iSup_of_le hne
          (le_iSup_of_le hC (le_iSup_of_le hN le_rfl)))))
    rw [hrhs_top]; exact le_top
  · -- Finite case: `S_sup = m : ℕ`.
    lift S_sup to ℕ using htop with m hm
    -- Step 1: Every proper closed ball `B ∈ ballFamily X` (`x ∉ B`) has `B.encard ≤ m` (finite!).
    have hproper_card : ∀ {B : Set X}, B ∈ ballFamily X → ∀ x : X, x ∉ B → B.encard ≤ (m : ℕ∞) := by
      intro B hB x hx
      obtain ⟨c, r, hr, rfl⟩ := mem_ballFamily_iff.mp hB
      rw [Metric.mem_closedBall, not_le] at hx
      have hsub : Metric.closedBall c r ⊆ Metric.ball c (dist c x) := by
        intro y hy
        rw [Metric.mem_closedBall] at hy
        rw [Metric.mem_ball]
        rw [dist_comm] at hx
        exact lt_of_le_of_lt hy hx
      let ks₁ : List (Set X) := [Metric.closedBall x 0]
      have hC₁ : ∀ K ∈ ks₁, K ∈ ballFamily X := by
        intro K hK; simp only [ks₁, List.mem_singleton] at hK
        exact mem_ballFamily_iff.mpr ⟨x, 0, le_rfl, hK⟩
      have hN₁ : IsNested ks₁ := IsNested.singleton _
      have hP_eq : problemSpaceSet c ks₁ (by simp [ks₁]) = Metric.ball c (dist c x) := by
        unfold problemSpaceSet
        simp [ks₁, Metric.closedBall_zero, Metric.infDist_singleton]
      have hle_sup : (problemSpaceSet c ks₁ (by simp [ks₁])).encard ≤ (m : ℕ∞) := by
        rw [hm]
        exact le_iSup_of_le c (le_iSup_of_le ks₁ (le_iSup_of_le (by simp [ks₁])
          (le_iSup_of_le hC₁ (le_iSup_of_le hN₁ le_rfl))))
      rw [← hP_eq] at hsub
      exact (Set.encard_le_encard hsub).trans hle_sup
    -- Step 2: For any `B ∈ ballFamily X` and `x₀, prev : X`, define the greedy step:
    -- stay at `prev` if `prev ∈ B`; otherwise pick a closest point to `x₀` in (finite!) `B`.
    have hstep_exists : ∀ (x₀ prev : X) (B : Set X) (_ : B ∈ ballFamily X),
        ∃ nxt : X, nxt ∈ B ∧
          (prev ∈ B → nxt = prev) ∧
          (prev ∉ B → ∀ y ∈ B, dist x₀ nxt ≤ dist x₀ y) := by
      intro x₀ prev B hB
      by_cases hp : prev ∈ B
      · exact ⟨prev, hp, fun _ ↦ rfl, fun hnp ↦ absurd hp hnp⟩
      · have hfin : B.Finite := Set.encard_lt_top_iff.mp
          (lt_of_le_of_lt (hproper_card hB prev hp) (lt_top_iff_ne_top.mpr (ENat.natCast_ne_top m)))
        have hne : hfin.toFinset.Nonempty := by
          obtain ⟨y₀, hy₀⟩ := nonempty_of_mem_ballFamily hB
          exact ⟨y₀, hfin.mem_toFinset.mpr hy₀⟩
        obtain ⟨nxt, hnxt_mem, hnxt_min⟩ :=
          Finset.exists_min_image hfin.toFinset (fun y ↦ dist x₀ y) hne
        refine ⟨nxt, hfin.mem_toFinset.mp hnxt_mem, fun hp' ↦ absurd hp' hp, fun _ y hy ↦ ?_⟩
        exact hnxt_min y (hfin.mem_toFinset.mpr hy)
    choose greedyNext hgreedy_mem hgreedy_stay hgreedy_min using hstep_exists
    let stepFn (x₀ : X) (prev : X) (K : Set X) : X :=
      if hK : K ∈ ballFamily X then greedyNext x₀ prev K hK else prev
    let greedyRun (x₀ : X) (ks : List (Set X)) : X := ks.foldl (stepFn x₀) x₀
    have hrun_append (x₀ : X) (ks : List (Set X)) (B : Set X) :
        greedyRun x₀ (ks ++ [B]) = stepFn x₀ (greedyRun x₀ ks) B := by
      simp [greedyRun, List.foldl_append]
    have hrun_mem : ∀ (x₀ : X) (ks : List (Set X)) (hne : ks ≠ [])
        (hC : ∀ K ∈ ks, K ∈ ballFamily X), greedyRun x₀ ks ∈ ks.getLast hne := by
      intro x₀ ks hne hC
      have heq : ks.dropLast ++ [ks.getLast hne] = ks := List.dropLast_append_getLast hne
      have hB : ks.getLast hne ∈ ballFamily X := hC _ (List.getLast_mem hne)
      have hrun_last : greedyRun x₀ ks = greedyRun x₀ (ks.dropLast ++ [ks.getLast hne]) :=
        congrArg (greedyRun x₀) heq.symm
      rw [hrun_last, hrun_append]
      simp only [stepFn, hB, ↓reduceDIte]
      exact hgreedy_mem x₀ _ _ hB
    let greedyAlg : NestedChasingAlgorithm X (ballFamily X) :=
      ⟨fun x₀ ks _ _ _ ↦ greedyRun x₀ ks, fun x₀ ks hne hC _ ↦ hrun_mem x₀ ks hne hC⟩
    have htraj_eq : ∀ (x₀ : X) (ks : List (Set X)) (hC : ∀ K ∈ ks, K ∈ ballFamily X)
        (hN : IsNested ks) (i : Fin (ks.length + 1)),
        greedyAlg.trajectory x₀ ks hC hN i = greedyRun x₀ (ks.take i.val) := by
      intro x₀ ks hC hN i
      by_cases hi : i.val = 0
      · rw [greedyAlg.trajectory_zero x₀ ks hC hN hi, hi]; rfl
      · have hne_take : ks.take i.val ≠ [] := by
          intro hnil
          have hlen := congrArg List.length hnil
          simp only [List.length_take, List.length_nil] at hlen
          omega
        rw [greedyAlg.trajectory_of_ne_zero x₀ ks hC hN hi hne_take]
    have hcost_append : ∀ (x₀ : X) (init : List (Set X)) (B : Set X)
        (hC : ∀ K ∈ init ++ [B], K ∈ ballFamily X) (hN : IsNested (init ++ [B])),
        let hC_init : ∀ K ∈ init, K ∈ ballFamily X := fun K hK ↦ hC K (List.mem_append_left _ hK)
        let hN_init : IsNested init := hN.sublist (List.sublist_append_left init [B])
        pathCost (greedyAlg.trajectory x₀ (init ++ [B]) hC hN) =
          pathCost (greedyAlg.trajectory x₀ init hC_init hN_init) +
            dist (greedyRun x₀ init) (greedyRun x₀ (init ++ [B])) := by
      intro x₀ init B hC hN hC_init hN_init
      set ks' := init ++ [B]
      have hlen' : ks'.length = init.length + 1 := by simp [ks']
      rw [pathCost_eq_sum, pathCost_eq_sum]
      have hcast :
          ∑ i : Fin ks'.length,
              dist (greedyAlg.trajectory x₀ ks' hC hN i.castSucc)
                (greedyAlg.trajectory x₀ ks' hC hN i.succ) =
            ∑ i : Fin (init.length + 1),
              dist (greedyAlg.trajectory x₀ ks' hC hN (i.cast hlen'.symm).castSucc)
                (greedyAlg.trajectory x₀ ks' hC hN (i.cast hlen'.symm).succ) := by
        refine Fintype.sum_equiv (finCongr hlen') _ _ fun i ↦ ?_
        simp [finCongr]
      rw [hcast, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [htraj_eq, htraj_eq, htraj_eq, htraj_eq]
        have h1 : ks'.take i.val = init.take i.val :=
          List.take_append_of_le_length (Nat.le_of_lt i.isLt)
        have h2 : ks'.take (i.val + 1) = init.take (i.val + 1) :=
          List.take_append_of_le_length (Nat.succ_le_of_lt i.isLt)
        simp only [Fin.val_castSucc, Fin.val_cast, Fin.val_succ, h1, h2]
      · rw [htraj_eq, htraj_eq]
        have h1 : ks'.take init.length = init := by
          dsimp only [ks']
          rw [List.take_append_of_le_length le_rfl, List.take_length]
        have h2 : ks'.take (init.length + 1) = ks' := by
          rw [← hlen', List.take_length]
        simp only [Fin.val_castSucc, Fin.val_cast, Fin.val_last, Fin.val_succ, h1, h2]
        rfl
    -- Step 3: Prove the key inductive invariant on every nested ball sequence `ks`.
    have hinv : ∀ (x₀ : X) (ks : List (Set X)) (hC : ∀ K ∈ ks, K ∈ ballFamily X)
        (hN : IsNested ks),
        ∃ (M : Finset X),
          (∀ z ∈ M, z ≠ greedyRun x₀ ks → ∃ K ∈ ks, z ∉ K) ∧
          (M.Nonempty → ∃ B₁ ∈ ks, x₀ ∉ B₁ ∧ (M : Set X) ⊆ B₁) ∧
          (M = ∅ → greedyRun x₀ ks = x₀ ∧ pathCost (greedyAlg.trajectory x₀ ks hC hN) = 0) ∧
          (∀ hne : ks ≠ [],
            pathCost (greedyAlg.trajectory x₀ ks hC hN) + dist x₀ (greedyRun x₀ ks) ≤
              2 * (M.card : ℝ) * Metric.infDist x₀ (ks.getLast hne)) := by
      intro x₀ ks
      induction ks using List.reverseRecOn with
      | nil =>
        intro hC hN
        refine ⟨∅, by simp, by simp, fun _ ↦ ⟨rfl, pathCost_zero _⟩, fun h ↦ absurd rfl h⟩
      | append_singleton init B ih =>
        intro hC hN
        have hC_init : ∀ K ∈ init, K ∈ ballFamily X := fun K hK ↦ hC K (List.mem_append_left _ hK)
        have hB : B ∈ ballFamily X := hC B (by simp)
        have hN_init : IsNested init := hN.sublist (List.sublist_append_left init [B])
        have hB_sub_init : ∀ K ∈ init, B ⊆ K := by
          intro K hK
          have := hN.getLast_subset (by simp) (List.mem_append_left _ hK)
          simpa using this
        obtain ⟨M, hM_evict, hM_first, hM_empty, hM_bound⟩ := ih hC_init hN_init
        have hcost_eq := hcost_append x₀ init B hC hN
        set prev := greedyRun x₀ init
        set cur := greedyRun x₀ (init ++ [B])
        have hcur_eq : cur = greedyNext x₀ prev B hB := by
          dsimp only [cur, prev]
          rw [hrun_append]
          simp only [stepFn, hB, ↓reduceDIte]
        have hcur_mem : cur ∈ B := by
          rw [hcur_eq]; exact hgreedy_mem x₀ prev B hB
        have hB_ne : B.Nonempty := nonempty_of_mem_ballFamily hB
        have hlast_eq : (init ++ [B]).getLast (by simp) = B := List.getLast_append_singleton init
        by_cases hprev_mem : prev ∈ B
        · -- Greedy stays at `prev`.
          have hcur_prev : cur = prev := by
            rw [hcur_eq]; exact hgreedy_stay x₀ prev B hB hprev_mem
          refine ⟨M, ?_, ?_, ?_, ?_⟩
          · intro z hzM hz_ne
            rw [hcur_prev] at hz_ne
            obtain ⟨K, hK, hzK⟩ := hM_evict z hzM hz_ne
            exact ⟨K, List.mem_append_left _ hK, hzK⟩
          · intro hMne
            obtain ⟨B₁, hB₁, hx₀B₁, hMB₁⟩ := hM_first hMne
            exact ⟨B₁, List.mem_append_left _ hB₁, hx₀B₁, hMB₁⟩
          · intro hM0
            obtain ⟨hp0, hc0⟩ := hM_empty hM0
            refine ⟨hcur_prev.trans hp0, ?_⟩
            rw [hcost_eq, hcur_prev, dist_self, add_zero, hc0]
          · intro _
            rw [hlast_eq, hcost_eq, hcur_prev, dist_self, add_zero]
            by_cases hinit : init = []
            · subst hinit
              have hp0 : prev = x₀ := rfl
              have hc0 : pathCost (greedyAlg.trajectory x₀ [] hC_init hN_init) = 0 :=
                pathCost_zero _
              rw [hp0, hc0, dist_self, add_zero]
              have hd_nn : 0 ≤ Metric.infDist x₀ B := Metric.infDist_nonneg
              positivity
            · have hsub_last : B ⊆ init.getLast hinit := hB_sub_init _ (List.getLast_mem hinit)
              have hinf_le : Metric.infDist x₀ (init.getLast hinit) ≤ Metric.infDist x₀ B :=
                Metric.infDist_le_infDist_of_subset hsub_last hB_ne
              have h1 := hM_bound hinit
              have h2 : 2 * (M.card : ℝ) * Metric.infDist x₀ (init.getLast hinit) ≤
                  2 * (M.card : ℝ) * Metric.infDist x₀ B :=
                mul_le_mul_of_nonneg_left hinf_le (mul_nonneg zero_le_two (Nat.cast_nonneg _))
              exact h1.trans h2
        · -- Greedy moves from `prev ∉ B` to closest point `cur ∈ B`.
          have hcur_notMem : cur ∉ M := by
            intro hcurM
            by_cases heq : cur = prev
            · exact hprev_mem (heq ▸ hcur_mem)
            · obtain ⟨K, hK, hcurK⟩ := hM_evict cur hcurM heq
              exact hcurK (hB_sub_init K hK hcur_mem)
          have hcur_dist_le : dist x₀ cur ≤ Metric.infDist x₀ B := by
            rw [Metric.infDist_eq_iInf]
            have : Nonempty B := hB_ne.to_subtype
            refine le_ciInf fun y ↦ ?_
            rw [hcur_eq]
            exact hgreedy_min x₀ prev B hB hprev_mem y.1 y.2
          refine ⟨insert cur M, ?_, ?_, ?_, ?_⟩
          · intro z hzM' hz_ne
            have hzM : z ∈ M := (Finset.mem_insert.mp hzM').resolve_left hz_ne
            by_cases hzp : z = prev
            · exact ⟨B, by simp, hzp ▸ hprev_mem⟩
            · obtain ⟨K, hK, hzK⟩ := hM_evict z hzM hzp
              exact ⟨K, List.mem_append_left _ hK, hzK⟩
          · intro _
            by_cases hM0 : M = ∅
            · obtain ⟨hp0, _⟩ := hM_empty hM0
              refine ⟨B, by simp, hp0 ▸ hprev_mem, ?_⟩
              rw [hM0]
              intro z hz
              have hzc : z = cur := by simpa using hz
              exact hzc ▸ hcur_mem
            · have hMne : M.Nonempty := Finset.nonempty_iff_ne_empty.mpr hM0
              obtain ⟨B₁, hB₁, hx₀B₁, hMB₁⟩ := hM_first hMne
              refine ⟨B₁, List.mem_append_left _ hB₁, hx₀B₁, ?_⟩
              intro z hz
              rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hzM
              · exact hB_sub_init B₁ hB₁ hcur_mem
              · exact hMB₁ hzM
          · intro h0
            exact absurd h0 (Finset.insert_ne_empty cur M)
          · intro _
            rw [hlast_eq, hcost_eq, Finset.card_insert_of_notMem hcur_notMem]
            push_cast
            have htri : dist prev cur ≤ dist x₀ prev + dist x₀ cur := by
              calc dist prev cur ≤ dist prev x₀ + dist x₀ cur := dist_triangle prev x₀ cur
                _ = dist x₀ prev + dist x₀ cur := by rw [dist_comm prev x₀]
            by_cases hinit : init = []
            · subst hinit
              have hp0 : prev = x₀ := rfl
              have hc0 : pathCost (greedyAlg.trajectory x₀ [] hC_init hN_init) = 0 :=
                pathCost_zero _
              rw [hp0, hc0, zero_add]
              have hd_nn : 0 ≤ Metric.infDist x₀ B := Metric.infDist_nonneg
              have hM_nn : (0 : ℝ) ≤ M.card := Nat.cast_nonneg _
              nlinarith
            · have hsub_last : B ⊆ init.getLast hinit := hB_sub_init _ (List.getLast_mem hinit)
              have hinf_le : Metric.infDist x₀ (init.getLast hinit) ≤ Metric.infDist x₀ B :=
                Metric.infDist_le_infDist_of_subset hsub_last hB_ne
              have h1 := hM_bound hinit
              have h2 : 2 * (M.card : ℝ) * Metric.infDist x₀ (init.getLast hinit) ≤
                  2 * (M.card : ℝ) * Metric.infDist x₀ B :=
                mul_le_mul_of_nonneg_left hinf_le (mul_nonneg zero_le_two (Nat.cast_nonneg _))
              linarith
    -- Step 4: Bound `nestedCompetitiveRatio greedyAlg` and compare with the RHS supremum.
    rcases eq_or_ne m 0 with rfl | hm0
    · -- `m = 0`: every closed ball contains every point, so greedy never moves (`cost = 0`).
      have hzero : nestedCompetitiveRatio greedyAlg = 0 := by
        rw [← le_zero_iff, ← ENNReal.coe_zero, nestedCompetitiveRatio_le_iff]
        intro x₀ ks hC hN
        obtain ⟨M, _, hM_first, hM_empty, _⟩ := hinv x₀ ks hC hN
        have hM0 : M = ∅ := by
          by_contra hne
          obtain ⟨B₁, hB₁, hx₀B₁, _⟩ := hM_first (Finset.nonempty_iff_ne_empty.mpr hne)
          have hcard0 := hproper_card (hC B₁ hB₁) x₀ hx₀B₁
          have hne_B₁ : B₁.Nonempty := nonempty_of_mem_ballFamily (hC B₁ hB₁)
          have hge1 : 1 ≤ B₁.encard := Set.one_le_encard_iff_nonempty.mpr hne_B₁
          exact absurd (hge1.trans hcard0) (by decide)
        rw [(hM_empty hM0).2]
        simp
      exact ((nestedChasingRatio_le greedyAlg).trans hzero.le).trans zero_le
    · -- `m ≥ 1`: `nestedCompetitiveRatio greedyAlg ≤ 2 * m - 1 ≤ RHS`.
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hrat_le : nestedCompetitiveRatio greedyAlg ≤ (((2 * m - 1 : ℕ) : ℝ≥0) : ℝ≥0∞) := by
        rw [nestedCompetitiveRatio_le_iff]
        intro x₀ ks hC hN
        by_cases hne : ks = []
        · subst hne
          rw [pathCost_zero]
          exact mul_nonneg (Nat.cast_nonneg _) (optCost_nonneg x₀ [])
        · obtain ⟨M, _, hM_first, hM_empty, hM_bound⟩ := hinv x₀ ks hC hN
          by_cases hM0 : M = ∅
          · rw [(hM_empty hM0).2]
            exact mul_nonneg (Nat.cast_nonneg _) (optCost_nonneg x₀ ks)
          · have hMne : M.Nonempty := Finset.nonempty_iff_ne_empty.mpr hM0
            obtain ⟨B₁, hB₁, hx₀B₁, hMB₁⟩ := hM_first hMne
            have hMcard_le : M.card ≤ m := by
              have h1 : (M.card : ℕ∞) ≤ B₁.encard := by
                rw [← Set.encard_coe_eq_coe_finsetCard]
                exact Set.encard_le_encard hMB₁
              exact_mod_cast h1.trans (hproper_card (hC B₁ hB₁) x₀ hx₀B₁)
            have hlast_ne : (ks.getLast hne).Nonempty :=
              nonempty_of_mem_ballFamily (hC _ (List.getLast_mem hne))
            have hopt_eq : optCost x₀ ks = Metric.infDist x₀ (ks.getLast hne) :=
              optCost_eq_infDist_getLast x₀ hne hN hlast_ne
            have hinf_le : Metric.infDist x₀ (ks.getLast hne) ≤ dist x₀ (greedyRun x₀ ks) :=
              Metric.infDist_le_dist_of_mem (hrun_mem x₀ ks hne hC)
            have h1 := hM_bound hne
            have hd_nn : 0 ≤ Metric.infDist x₀ (ks.getLast hne) := Metric.infDist_nonneg
            have hM_real : (M.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hMcard_le
            have h2m_cast : (((2 * m - 1 : ℕ) : ℝ≥0) : ℝ) = 2 * (m : ℝ) - 1 := by
              simp only [NNReal.coe_natCast]
              have h2m1 : 1 ≤ 2 * m := by omega
              rw [Nat.cast_sub h2m1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
            rw [h2m_cast, hopt_eq]
            nlinarith
      -- Show `2 * m - 1 ≤ RHS` because `S_sup = m` is attained.
      have hlt_sup : ((m - 1 : ℕ) : ℕ∞) < S_sup := by
        rw [← hm]
        exact_mod_cast Nat.sub_lt (Nat.pos_of_ne_zero hm0) zero_lt_one
      simp only [S_sup, lt_iSup_iff] at hlt_sup
      obtain ⟨x₀, ks, hne, hC, hN, hcard_gt⟩ := hlt_sup
      have hm_le_card : (m : ℕ∞) ≤ (problemSpaceSet x₀ ks hne).encard := by
        have h1 : ((m - 1 : ℕ) : ℕ∞) + 1 ≤ (problemSpaceSet x₀ ks hne).encard :=
          Order.add_one_le_of_lt hcard_gt
        have heq : ((m - 1 : ℕ) : ℕ∞) + 1 = (m : ℕ∞) := by
          norm_cast
          exact Nat.sub_add_cancel hm1
        rwa [heq] at h1
      have h2m_le : (((2 * m - 1 : ℕ) : ℝ≥0) : ℝ≥0∞) ≤
          (((2 * (problemSpaceSet x₀ ks hne).encard - 1 : ℕ∞) : ℝ≥0∞)) := by
        have hcast : (((2 * m - 1 : ℕ) : ℝ≥0) : ℝ≥0∞) = (((2 * m - 1 : ℕ) : ℕ∞) : ℝ≥0∞) := by
          simp
        rw [hcast]
        apply ENat.toENNReal_mono
        have hmul : ((2 * m : ℕ) : ℕ∞) ≤ 2 * (problemSpaceSet x₀ ks hne).encard := by
          rw [Nat.cast_mul, Nat.cast_ofNat]
          exact mul_le_mul_of_nonneg_left hm_le_card zero_le
        have hsub : ((2 * m - 1 : ℕ) : ℕ∞) = ((2 * m : ℕ) : ℕ∞) - 1 := by
          norm_cast
        rw [hsub]
        exact tsub_le_tsub_right hmul 1
      exact ((nestedChasingRatio_le greedyAlg).trans hrat_le).trans
        (h2m_le.trans (le_iSup_of_le x₀ (le_iSup_of_le ks (le_iSup_of_le hne
          (le_iSup_of_le hC (le_iSup_of_le hN le_rfl))))))

end Papers.arxiv_2307_09350
