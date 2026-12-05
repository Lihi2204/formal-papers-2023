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

public import Papers.arxiv_2307_09350.AssouadIVP
public import Papers.arxiv_2307_09350.BallChasing

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinite Competitive Ratio at Any Fixed Assouad Dimension (Section 6, Theorem `\ref{assouad}`)

This module proves Section 6, Theorem `\ref{assouad}` of Hristo Papazov, *"The Role of Dimension in
the Online Chasing Problem"* (`arXiv:2307.09350`), unconditionally under standard Lean axioms, and
includes non-degenerate joint non-vacuity witnesses for the core chasing definitions.

## Main results

* `Papers.arxiv_2307_09350.assouad` (Section 6 / Introduction Theorem `\ref{assouad}`): there
  exists an absolute constant `c > 0` (`c = 6 log₂ 5`) such that for every `ρ ≥ c`, there exists a
  countable metric space `(X, d)` with `dim_A(X) = ρ` and `R̂(X) = R(X) = ∞` for closed-ball
  chasing.
* `Papers.arxiv_2307_09350.nonvacuity_chasing_witness`: concrete non-degenerate joint witness for
  `ChasingAlgorithm`, `NestedChasingAlgorithm`, `ballFamily`, and `convexBodyFamily`.
-/

public section

namespace Papers.arxiv_2307_09350

open scoped ENNReal NNReal

/-! ### Phase I: Countable Gluing of Section 4 Spaces -/

private def blockD (N : ℕ) : ℕ := N + 3

private abbrev BlockSpace (N : ℕ) : Type := GridSpace 2 (blockD N) 2

@[instance_reducible]
private noncomputable def blockMetric (N : ℕ) : MetricSpace (BlockSpace N) :=
  gridSpaceMetricSpace (by norm_num : 1 ≤ 2) one_lt_two

private noncomputable def blockDiamBound (N : ℕ) : ℝ :=
  gridCenterRadius 2 (blockD N) 2 + 1

private theorem blockDiamBound_pos (N : ℕ) : 0 < blockDiamBound N := by
  unfold blockDiamBound
  have h1 : (2 : ℝ) ^ ((blockD N) ^ 2) ≤ gridCenterRadius 2 (blockD N) 2 :=
    two_pow_le_gridCenterRadius one_lt_two
  have h2 : (0 : ℝ) < (2 : ℝ) ^ ((blockD N) ^ 2) := by positivity
  linarith

private theorem block_dist_le (N : ℕ) (x y : BlockSpace N) :
    @dist (BlockSpace N) (blockMetric N).toDist x y ≤ blockDiamBound N :=
  gridSpace_dist_le (by norm_num : 1 ≤ 2) one_lt_two x y

/-- Rapidly growing separation radii `R_N` for Phase I gluing. -/
private noncomputable def phaseIRadius : ℕ → ℝ
  | 0 => 8 * blockDiamBound 0
  | N + 1 => max (8 * blockDiamBound (N + 1)) (8 * phaseIRadius N)

private theorem phaseIRadius_pos (N : ℕ) : 0 < phaseIRadius N := by
  induction N with
  | zero => exact mul_pos (by norm_num) (blockDiamBound_pos 0)
  | succ N ih =>
    unfold phaseIRadius
    exact lt_of_lt_of_le (mul_pos (by norm_num) ih) (le_max_right _ _)

private theorem eight_mul_blockDiamBound_le (N : ℕ) :
    8 * blockDiamBound N ≤ phaseIRadius N := by
  cases N with
  | zero => exact le_rfl
  | succ N => exact le_max_left _ _

private theorem eight_mul_phaseIRadius_le (N : ℕ) :
    8 * phaseIRadius N ≤ phaseIRadius (N + 1) :=
  le_max_right _ _

private theorem phaseIRadius_mono : Monotone phaseIRadius := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    have h1 := eight_mul_phaseIRadius_le b
    have hpos := phaseIRadius_pos b
    linarith

private theorem phaseIRadius_growth (N : ℕ) :
    (8 : ℝ) ^ N * phaseIRadius 0 ≤ phaseIRadius N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 := eight_mul_phaseIRadius_le N
    rw [pow_succ', mul_assoc]
    linarith

/-- Point set of the Phase I glued space `Y = ⨆_N X_N`. -/
private abbrev PhaseISpace : Type := Σ N : ℕ, BlockSpace N

private noncomputable def phaseIDist (u v : PhaseISpace) : ℝ :=
  if h : u.1 = v.1 then
    @dist (BlockSpace u.1) (blockMetric u.1).toDist u.2 (h ▸ v.2)
  else
    phaseIRadius (max u.1 v.1)

private theorem phaseIDist_self (u : PhaseISpace) : phaseIDist u u = 0 := by
  simp only [phaseIDist, ↓reduceDIte]
  let _ : MetricSpace (BlockSpace u.1) := blockMetric u.1
  exact dist_self u.2

private theorem phaseIDist_comm (u v : PhaseISpace) : phaseIDist u v = phaseIDist v u := by
  unfold phaseIDist
  by_cases h : u.1 = v.1
  · rcases u with ⟨N, x⟩
    rcases v with ⟨M, y⟩
    dsimp only at h
    subst h
    simp only [↓reduceDIte]
    let _ : MetricSpace (BlockSpace N) := blockMetric N
    exact dist_comm x y
  · have h' : v.1 ≠ u.1 := Ne.symm h
    simp only [h, h', ↓reduceDIte, max_comm]

private theorem phaseIDist_triangle (u v w : PhaseISpace) :
    phaseIDist u w ≤ phaseIDist u v + phaseIDist v w := by
  rcases u with ⟨a, x⟩
  rcases v with ⟨b, y⟩
  rcases w with ⟨c, z⟩
  unfold phaseIDist
  by_cases hab : a = b
  · subst hab
    by_cases hbc : a = c
    · subst hbc
      simp only [↓reduceDIte]
      let _ : MetricSpace (BlockSpace a) := blockMetric a
      exact dist_triangle x y z
    · simp only [↓reduceDIte, hbc]
      let _ : MetricSpace (BlockSpace a) := blockMetric a
      have hnn : 0 ≤ dist x y := dist_nonneg
      linarith
  · by_cases hbc : b = c
    · subst hbc
      simp only [hab, ↓reduceDIte]
      let _ : MetricSpace (BlockSpace b) := blockMetric b
      have hnn : 0 ≤ dist y z := dist_nonneg
      linarith
    · by_cases hac : a = c
      · subst hac
        simp only [↓reduceDIte, hab, Ne.symm hab]
        have h1 : @dist (BlockSpace a) (blockMetric a).toDist x z ≤ blockDiamBound a :=
          block_dist_le a x z
        have h2 : 8 * blockDiamBound a ≤ phaseIRadius a := eight_mul_blockDiamBound_le a
        have h3 : phaseIRadius a ≤ phaseIRadius (max a b) := phaseIRadius_mono (le_max_left a b)
        have h4 : 0 < blockDiamBound a := blockDiamBound_pos a
        rw [max_comm b a]
        linarith
      · simp only [hac, hab, hbc, ↓reduceDIte]
        have hmax_le : max a c ≤ max (max a b) (max b c) := by omega
        have h1 : phaseIRadius (max a c) ≤ phaseIRadius (max (max a b) (max b c)) :=
          phaseIRadius_mono hmax_le
        have h2 : phaseIRadius (max (max a b) (max b c)) =
            max (phaseIRadius (max a b)) (phaseIRadius (max b c)) :=
          phaseIRadius_mono.map_max
        rw [h2] at h1
        have hp1 := phaseIRadius_pos (max a b)
        have hp2 := phaseIRadius_pos (max b c)
        rcases le_total (phaseIRadius (max a b)) (phaseIRadius (max b c)) with hle | hle
        · rw [max_eq_right hle] at h1; linarith
        · rw [max_eq_left hle] at h1; linarith

private theorem phaseIDist_eq_zero {u v : PhaseISpace} (h : phaseIDist u v = 0) : u = v := by
  rcases u with ⟨a, x⟩
  rcases v with ⟨b, y⟩
  unfold phaseIDist at h
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceDIte] at h
    let _ : MetricSpace (BlockSpace a) := blockMetric a
    have hxy : x = y := eq_of_dist_eq_zero h
    subst hxy
    rfl
  · simp only [hab, ↓reduceDIte] at h
    linarith [phaseIRadius_pos (max a b)]

@[instance_reducible]
private noncomputable def phaseIMetricSpace : MetricSpace PhaseISpace where
  dist := phaseIDist
  dist_self := phaseIDist_self
  dist_comm := phaseIDist_comm
  dist_triangle := phaseIDist_triangle
  eq_of_dist_eq_zero := phaseIDist_eq_zero

private theorem gammaCoverDim_le_of_isometryEquiv {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X ≃ᵢ Y) {γ : ℝ} (hγ : 1 < γ) : gammaCoverDim X γ ≤ gammaCoverDim Y γ := by
  have hsub := gammaCoverDim_le_range_of_isometry f.isometry hγ
  have hrng : Set.range f = Set.univ := f.surjective.range_eq
  have huniv : gammaCoverDim (Set.range f) γ ≤ gammaCoverDim Y γ := by
    apply gammaCoverDim_le_of_const_le hγ
    refine gammaCoverConst_le fun x R hR ↦ ?_
    have hle : openCoveringNumber (R / γ) (Metric.ball x R) ≤
        openCoveringNumber (R / γ) (Metric.ball x.1 R) := by
      refine le_openCoveringNumber fun C hC ↦ ?_
      let C' : Set (Set.range f) := { y | y.1 ∈ C }
      have hcov : Metric.ball x R ⊆ ⋃ y ∈ C', Metric.ball y (R / γ) := by
        intro w hw
        obtain ⟨c, hcC, hwc⟩ := Set.mem_iUnion₂.mp (hC (show w.1 ∈ Metric.ball x.1 R from hw))
        have hc_rng : c ∈ Set.range f := by rw [hrng]; trivial
        exact Set.mem_iUnion₂.mpr ⟨⟨c, hc_rng⟩, hcC, hwc⟩
      have hcard : C'.encard ≤ C.encard := by
        have himg : Subtype.val '' C' ⊆ C := by rintro _ ⟨y, hy, rfl⟩; exact hy
        rw [← Subtype.val_injective.encard_image C']
        exact Set.encard_le_encard himg
      exact (openCoveringNumber_le_encard hcov).trans hcard
    exact hle.trans (openCoveringNumber_ball_le_gammaCoverConst x.1 hR)
  exact hsub.trans huniv

/-- Isometric equivalences preserve `gammaCoverDim`. -/
private theorem gammaCoverDim_congr {A B : Type*} [MetricSpace A] [MetricSpace B]
    (e : A ≃ᵢ B) {γ : ℝ} (hγ : 1 < γ) : gammaCoverDim A γ = gammaCoverDim B γ :=
  le_antisymm (gammaCoverDim_le_of_isometryEquiv e hγ)
    (gammaCoverDim_le_of_isometryEquiv e.symm hγ)

/-- The explicit absolute constant `c = 6 * log₂ 5` for Theorem `\ref{assouad}`. -/
private noncomputable def assouadThreshold : ℝ := 6 * Real.logb 2 5

private theorem assouadThreshold_pos : 0 < assouadThreshold := by
  unfold assouadThreshold
  have h : 0 < Real.logb 2 5 := Real.logb_pos one_lt_two (by norm_num)
  linarith

private theorem assouadThreshold_eq_gridBound :
    assouadThreshold = (2 + Real.logb 2 2) * ((2 : ℝ) * Real.logb 2 (1 + 2 * 2)) := by
  unfold assouadThreshold
  rw [Real.logb_self_eq_one one_lt_two]
  norm_num
  ring

private theorem assouadThreshold_eq_logb_pow :
    assouadThreshold = Real.logb 2 ((5 ^ 6 : ℕ) : ℝ) := by
  unfold assouadThreshold
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow]
  norm_num

private theorem block_gammaCoverDim_le (N : ℕ) :
    @gammaCoverDim (BlockSpace N) (blockMetric N).toPseudoMetricSpace 2 ≤
      ENNReal.ofReal assouadThreshold := by
  rw [assouadThreshold_eq_gridBound]
  have hD : 3 ≤ blockD N := by unfold blockD; omega
  exact (gridSpace_gammaCoverDim_bounds (by norm_num : 1 ≤ 2) hD one_lt_two).2

/-- Upper bound `dim_A(PhaseISpace) ≤ assouadThreshold`. -/
private theorem phaseI_assouadDim_le :
    @assouadDim PhaseISpace phaseIMetricSpace.toPseudoMetricSpace ≤
      ENNReal.ofReal assouadThreshold := by
  let _ : MetricSpace PhaseISpace := phaseIMetricSpace
  let Prefix : ℕ → Set PhaseISpace := fun N ↦ { u | u.1 ≤ N }
  have hpref_dim : ∀ N : ℕ, gammaCoverDim (Prefix N) 2 ≤ ENNReal.ofReal assouadThreshold := by
    intro N
    induction N with
    | zero =>
      let _ : MetricSpace (BlockSpace 0) := blockMetric 0
      let e0 : Prefix 0 ≃ᵢ BlockSpace 0 :=
        { toFun := fun u ↦ (Nat.le_zero.mp u.2) ▸ u.1.2
          invFun := fun x ↦ ⟨⟨0, x⟩, show (0 : ℕ) ≤ 0 from le_rfl⟩
          left_inv := fun ⟨⟨k, x⟩, hk⟩ ↦ by
            have hk0 : k = 0 := Nat.le_zero.mp hk
            subst hk0
            rfl
          right_inv := fun _ ↦ rfl
          isometry_toFun := Isometry.of_dist_eq fun ⟨⟨k₁, x₁⟩, hk₁⟩ ⟨⟨k₂, x₂⟩, hk₂⟩ ↦ by
            have h1 : k₁ = 0 := Nat.le_zero.mp hk₁
            have h2 : k₂ = 0 := Nat.le_zero.mp hk₂
            subst h1; subst h2
            change dist x₁ x₂ = phaseIDist ⟨0, x₁⟩ ⟨0, x₂⟩
            simp [phaseIDist] }
      rw [gammaCoverDim_congr e0 one_lt_two]
      exact block_gammaCoverDim_le 0
    | succ N ih =>
      let A : Set (Prefix (N + 1)) := { u | u.1.1 ≤ N }
      let B : Set (Prefix (N + 1)) := { u | u.1.1 = N + 1 }
      have hAB : A ∪ B = Set.univ := by
        ext u
        simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have hu : u.1.1 ≤ N + 1 := u.2
        omega
      let p₀ : Fin 2 → Fin (blockD 0) := fun _ ↦ ⟨0, by unfold blockD; omega⟩
      have hAne : A.Nonempty := ⟨⟨⟨0, .grid p₀⟩, Nat.zero_le _⟩, Nat.zero_le _⟩
      let q₀ : Fin 2 → Fin (blockD (N + 1)) := fun _ ↦ ⟨0, by unfold blockD; omega⟩
      let q₁ : Fin 2 → Fin (blockD (N + 1)) := fun _ ↦ ⟨1, by unfold blockD; omega⟩
      have hBne : B.Nonempty := ⟨⟨⟨N + 1, .grid q₀⟩, show N + 1 ≤ N + 1 from le_rfl⟩, rfl⟩
      have hBnontriv : Nontrivial B := by
        refine ⟨⟨⟨⟨⟨N + 1, .grid q₀⟩, show N + 1 ≤ N + 1 from le_rfl⟩, rfl⟩,
          ⟨⟨⟨N + 1, .grid q₁⟩, show N + 1 ≤ N + 1 from le_rfl⟩, rfl⟩, ?_⟩⟩
        intro h
        have hsig : (⟨N + 1, GridCenterPoint.grid q₀⟩ : PhaseISpace) =
            ⟨N + 1, GridCenterPoint.grid q₁⟩ := congrArg (fun z : B ↦ z.1.1) h
        have h1 : (GridCenterPoint.grid q₀ : BlockSpace (N + 1)) = GridCenterPoint.grid q₁ :=
          eq_of_heq (Sigma.mk.inj hsig).2
        have h2 := congrFun (GridCenterPoint.grid.inj h1) ⟨0, by norm_num⟩
        simp [q₀, q₁] at h2
      have hA_dist : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ phaseIRadius N := by
        intro x hx y hy
        change phaseIDist x.1 y.1 ≤ phaseIRadius N
        unfold phaseIDist
        by_cases h : x.1.1 = y.1.1
        · simp only [h, ↓reduceDIte]
          have h1 := block_dist_le x.1.1 x.1.2 (h ▸ y.1.2)
          have h2 := eight_mul_blockDiamBound_le x.1.1
          have h3 := phaseIRadius_mono hx
          have h4 := blockDiamBound_pos x.1.1
          linarith
        · simp only [h, ↓reduceDIte]
          exact phaseIRadius_mono (max_le hx hy)
      have hB_dist : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ blockDiamBound (N + 1) := by
        intro x hx y hy
        change phaseIDist x.1 y.1 ≤ blockDiamBound (N + 1)
        rcases x with ⟨⟨k₁, x₁⟩, _⟩
        rcases y with ⟨⟨k₂, y₁⟩, _⟩
        change k₁ = N + 1 at hx
        change k₂ = N + 1 at hy
        subst hx; subst hy
        simp only [phaseIDist, ↓reduceDIte]
        exact block_dist_le (N + 1) x₁ y₁
      have hAbdd : Bornology.IsBounded A := Metric.isBounded_iff.mpr ⟨phaseIRadius N, hA_dist⟩
      have hBbdd : Bornology.IsBounded B :=
        Metric.isBounded_iff.mpr ⟨blockDiamBound (N + 1), hB_dist⟩
      have hA_diam : Metric.diam A ≤ phaseIRadius N :=
        Metric.diam_le_of_forall_dist_le (phaseIRadius_pos N).le hA_dist
      have hB_diam : Metric.diam B ≤ blockDiamBound (N + 1) :=
        Metric.diam_le_of_forall_dist_le (blockDiamBound_pos (N + 1)).le hB_dist
      have hsep : ∀ x ∈ A, ∀ y ∈ B, phaseIRadius (N + 1) ≤ dist x y := by
        intro x hx y hy
        change phaseIRadius (N + 1) ≤ phaseIDist x.1 y.1
        unfold phaseIDist
        have hne : x.1.1 ≠ y.1.1 := by change x.1.1 ≤ N at hx; change y.1.1 = N + 1 at hy; omega
        simp only [hne, ↓reduceDIte]
        have hmax : max x.1.1 y.1.1 = N + 1 := by
          change x.1.1 ≤ N at hx; change y.1.1 = N + 1 at hy; omega
        rw [hmax]
      have hdiam_le : 2 * 2 * max (Metric.diam A) (Metric.diam B) ≤ phaseIRadius (N + 1) := by
        have h1 : Metric.diam A ≤ phaseIRadius (N + 1) / 8 := by
          linarith [hA_diam, eight_mul_phaseIRadius_le N]
        have h2 : Metric.diam B ≤ phaseIRadius (N + 1) / 8 := by
          linarith [hB_diam, eight_mul_blockDiamBound_le (N + 1)]
        have h3 : max (Metric.diam A) (Metric.diam B) ≤ phaseIRadius (N + 1) / 8 := max_le h1 h2
        have hp := phaseIRadius_pos (N + 1)
        linarith
      have hunion := doubling_union A B hAB hAne hBne hAbdd hBbdd (Or.inr hBnontriv) one_lt_two
        (phaseIRadius_pos (N + 1)) hsep hdiam_le
      let eA : A ≃ᵢ Prefix N :=
        { toFun := fun u ↦ ⟨u.1.1, u.2⟩
          invFun := fun u ↦ ⟨⟨u.1, Nat.le_succ_of_le u.2⟩, u.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
      let _ : MetricSpace (BlockSpace (N + 1)) := blockMetric (N + 1)
      let eB : B ≃ᵢ BlockSpace (N + 1) :=
        { toFun := fun u ↦ u.2 ▸ u.1.1.2
          invFun := fun x ↦ ⟨⟨⟨N + 1, x⟩, show N + 1 ≤ N + 1 from le_rfl⟩, rfl⟩
          left_inv := fun ⟨⟨⟨k, x⟩, hk⟩, hkeq⟩ ↦ by
            change k = N + 1 at hkeq
            subst hkeq
            rfl
          right_inv := fun _ ↦ rfl
          isometry_toFun := Isometry.of_dist_eq fun ⟨⟨⟨k₁, x₁⟩, _⟩, h₁⟩ ⟨⟨⟨k₂, x₂⟩, _⟩, h₂⟩ ↦ by
            change k₁ = N + 1 at h₁
            change k₂ = N + 1 at h₂
            subst h₁; subst h₂
            change dist x₁ x₂ = phaseIDist ⟨N + 1, x₁⟩ ⟨N + 1, x₂⟩
            simp [phaseIDist] }
      rw [hunion, gammaCoverDim_congr eA one_lt_two, gammaCoverDim_congr eB one_lt_two]
      exact max_le ih (block_gammaCoverDim_le (N + 1))
  -- Deduce `gammaCoverConst PhaseISpace 2 ≤ 5 ^ 6`: every open ball lies inside some `Prefix N`.
  have hconst_le : gammaCoverConst PhaseISpace 2 ≤ ((5 ^ 6 : ℕ) : ℕ∞) := by
    refine gammaCoverConst_le fun u R hR ↦ ?_
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (R / phaseIRadius 0) (by norm_num : (1 : ℝ) < 8)
    set N : ℕ := max u.1 M
    have hR_lt : R < phaseIRadius (N + 1) := by
      have h1 : R < (8 : ℝ) ^ M * phaseIRadius 0 := (div_lt_iff₀ (phaseIRadius_pos 0)).mp hM
      have h2 : (8 : ℝ) ^ M * phaseIRadius 0 ≤ (8 : ℝ) ^ (N + 1) * phaseIRadius 0 :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (le_trans (le_max_right u.1 M) (Nat.le_succ N)))
          (phaseIRadius_pos 0).le
      exact (lt_of_lt_of_le h1 h2).trans_le (phaseIRadius_growth (N + 1))
    have hball_sub : Metric.ball u R ⊆ Prefix N := by
      intro v hv
      by_contra hgt
      have hv_ge : N + 1 ≤ v.1 := by change ¬ v.1 ≤ N at hgt; omega
      have hne : v.1 ≠ u.1 := by have : u.1 ≤ N := le_max_left _ _; omega
      have hd : dist v u = phaseIRadius v.1 := by
        change phaseIDist v u = phaseIRadius v.1
        unfold phaseIDist
        simp only [hne, ↓reduceDIte]
        have : max v.1 u.1 = v.1 := max_eq_left (by have : u.1 ≤ N := le_max_left _ _; omega)
        rw [this]
      have h1 : phaseIRadius (N + 1) ≤ dist v u := by rw [hd]; exact phaseIRadius_mono hv_ge
      linarith [Metric.mem_ball.mp hv]
    have hu_mem : u ∈ Prefix N := le_max_left u.1 M
    have hcov_le : openCoveringNumber (R / 2) (Metric.ball u R) ≤
        openCoveringNumber (R / 2) (Metric.ball (⟨u, hu_mem⟩ : Prefix N) R) := by
      refine le_openCoveringNumber fun C hC ↦ ?_
      have himg : Metric.ball u R ⊆ ⋃ w ∈ (Subtype.val '' C), Metric.ball w (R / 2) := by
        intro p hp
        obtain ⟨w, hwC, hpw⟩ :=
          Set.mem_iUnion₂.mp (hC (show (⟨p, hball_sub hp⟩ : Prefix N) ∈ Metric.ball _ R from hp))
        exact Set.mem_iUnion₂.mpr ⟨w.1, ⟨w, hwC, rfl⟩, hpw⟩
      exact (openCoveringNumber_le_encard himg).trans (Set.encard_image_le _ _)
    have hpref_const : gammaCoverConst (Prefix N) 2 ≤ ((5 ^ 6 : ℕ) : ℕ∞) := by
      have hdim := hpref_dim N
      have hne_top : gammaCoverConst (Prefix N) 2 ≠ ⊤ := by
        intro htop
        rw [(gammaCoverDim_eq_top_iff _ 2).mpr htop] at hdim
        exact ENNReal.ofReal_ne_top (top_le_iff.mp hdim)
      lift gammaCoverConst (Prefix N) 2 to ℕ using hne_top with m hm
      rw [gammaCoverDim_of_const_eq_coe hm.symm, assouadThreshold_eq_logb_pow] at hdim
      have hlog_le : Real.logb 2 (m : ℝ) ≤ Real.logb 2 ((5 ^ 6 : ℕ) : ℝ) :=
        (ENNReal.ofReal_le_ofReal_iff (Real.logb_nonneg one_lt_two (by norm_num))).mp hdim
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have hm_le : (m : ℝ) ≤ ((5 ^ 6 : ℕ) : ℝ) := by
          by_contra hgt
          push Not at hgt
          have hlt := Real.logb_lt_logb one_lt_two (by norm_num : (0 : ℝ) < ((5 ^ 6 : ℕ) : ℝ)) hgt
          linarith
        exact_mod_cast hm_le
    exact hcov_le.trans ((openCoveringNumber_ball_le_gammaCoverConst _ hR).trans hpref_const)
  have hdim_le : gammaCoverDim PhaseISpace 2 ≤ ENNReal.ofReal assouadThreshold := by
    rw [assouadThreshold_eq_logb_pow]
    have hne : gammaCoverConst PhaseISpace 2 ≠ ⊤ := ne_top_of_le_ne_top (by simp) hconst_le
    lift gammaCoverConst PhaseISpace 2 to ℕ using hne with m hm
    rw [gammaCoverDim_of_const_eq_coe hm.symm]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [Nat.cast_zero, Real.logb_zero]
      exact Real.logb_nonneg one_lt_two (by norm_num)
    · exact Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))
        (by exact_mod_cast hconst_le)
  exact (assouadDim_le_gammaCoverDim PhaseISpace one_lt_two).trans hdim_le

/-! ### Phase II: Euclidean Open Ball Assouad Dimension and Sum Metric Space -/

/-- Any open ball `B(0, r₀)` (`r₀ > 0`) in `EuclideanSpace ℝ (Fin m)` has Assouad dimension `m`. -/
private theorem assouadDim_ball_euclidean (m : ℕ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    assouadDim (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r₀ : Set (EuclideanSpace ℝ (Fin m))) =
      (m : ℝ≥0∞) := by
  let E := EuclideanSpace ℝ (Fin m)
  have hfin : Module.finrank ℝ E = m := finrank_euclideanSpace_fin
  apply le_antisymm
  · calc assouadDim (Metric.ball (0 : E) r₀ : Set E) ≤ assouadDim E := assouadDim_le_self _
      _ = (m : ℝ≥0∞) := by rw [assouad_vector E, hfin]
  · refine le_assouadDim_of_forall_bound fun t C hC hbound ↦ ?_
    have hmt : (m : ℝ) ≤ (t : ℝ) := by
      by_contra hlt
      push Not at hlt
      set δ : ℝ := (m : ℝ) - (t : ℝ)
      have hδ : 0 < δ := sub_pos.mpr hlt
      have hbase_gt1 : 1 < (2 : ℝ) ^ δ := Real.one_lt_rpow one_lt_two hδ
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C hbase_gt1
      set R : ℝ := r₀ / 2
      set r : ℝ := R / (2 : ℝ) ^ (k + 1)
      have hR_pos : 0 < R := by positivity
      have hr_pos : 0 < r := by positivity
      have h2k_gt1 : (1 : ℝ) < (2 : ℝ) ^ (k + 1) := one_lt_pow₀ one_lt_two (Nat.succ_ne_zero k)
      have hr_lt_R : r < R := (div_lt_self hR_pos h2k_gt1)
      let z₀ : (Metric.ball (0 : E) r₀ : Set E) := ⟨0, Metric.mem_ball_self hr₀⟩
      have hball_sub : Metric.ball (0 : E) R ⊆ Metric.ball (0 : E) r₀ :=
        Metric.ball_subset_ball (by dsimp only [R]; linarith)
      have hcov_le : openCoveringNumber r (Metric.ball (0 : E) R) ≤
          openCoveringNumber r (Metric.ball z₀ R) := by
        refine le_openCoveringNumber fun C' hC' ↦ ?_
        have himg : Metric.ball (0 : E) R ⊆ ⋃ w ∈ (Subtype.val '' C'), Metric.ball w r := by
          intro p hp
          obtain ⟨w, hwC, hpw⟩ := Set.mem_iUnion₂.mp
            (hC' (show (⟨p, hball_sub hp⟩ : (Metric.ball (0 : E) r₀ : Set E)) ∈
              Metric.ball z₀ R from hp))
          exact Set.mem_iUnion₂.mpr ⟨w.1, ⟨w, hwC, rfl⟩, hpw⟩
        exact (openCoveringNumber_le_encard himg).trans (Set.encard_image_le _ _)
      have hlow := (openCoveringNumber_ball_normedSpace_bounds E 0 hr_pos hr_lt_R).1
      rw [hfin] at hlow
      have hup := hbound z₀ r R hr_pos hr_lt_R
      have hcomb : ENNReal.ofReal ((R / r) ^ m) ≤ ENNReal.ofReal (C * (R / r) ^ (t : ℝ)) :=
        hlow.trans ((ENat.toENNReal_mono hcov_le).trans hup)
      have hrat : R / r = (2 : ℝ) ^ (k + 1) := by
        dsimp only [r]; field_simp [hR_pos.ne']
      rw [hrat] at hcomb
      have hreal : ((2 : ℝ) ^ (k + 1)) ^ m ≤ C * ((2 : ℝ) ^ (k + 1)) ^ (t : ℝ) :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
      have hsplit : ((2 : ℝ) ^ (k + 1)) ^ m =
          ((2 : ℝ) ^ (k + 1)) ^ δ * ((2 : ℝ) ^ (k + 1)) ^ (t : ℝ) := by
        rw [← Real.rpow_add (by positivity), show δ + (t : ℝ) = (m : ℝ) by dsimp only [δ]; ring,
          Real.rpow_natCast]
      rw [hsplit] at hreal
      have hleC : ((2 : ℝ) ^ (k + 1)) ^ δ ≤ C :=
        le_of_mul_le_mul_right hreal (Real.rpow_pos_of_pos (by positivity) _)
      have hpow_gt : ((2 : ℝ) ^ δ) ^ k < ((2 : ℝ) ^ (k + 1)) ^ δ := by
        have h1 : ((2 : ℝ) ^ (k + 1)) ^ δ = ((2 : ℝ) ^ δ) ^ (k + 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
            Real.rpow_mul (by norm_num), Real.rpow_natCast]
        rw [h1, pow_succ]
        have hp : 0 < ((2 : ℝ) ^ δ) ^ k := pow_pos (by linarith) k
        nlinarith
      linarith
    exact_mod_cast hmt

/-- The Phase II glued space `X = Y ⊕ L` for a subset `L ⊆ B(0, r₀) ⊂ ℝ^m`. -/
private abbrev PhaseIISpace {m : ℕ} {r₀ : ℝ}
    (L : Set (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r₀ : Set (EuclideanSpace ℝ (Fin m)))) :
    Type :=
  PhaseISpace ⊕ L

private noncomputable def phaseIIDist {m : ℕ} {r₀ : ℝ}
    {L : Set (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r₀ : Set (EuclideanSpace ℝ (Fin m)))} :
    PhaseIISpace L → PhaseIISpace L → ℝ
  | Sum.inl u, Sum.inl v => phaseIDist u v
  | Sum.inr x, Sum.inr y => dist x y
  | Sum.inl u, Sum.inr y => phaseIRadius u.1 + ‖(y.1.1 : EuclideanSpace ℝ (Fin m))‖
  | Sum.inr x, Sum.inl v => phaseIRadius v.1 + ‖(x.1.1 : EuclideanSpace ℝ (Fin m))‖

@[instance_reducible]
private noncomputable def phaseIIMetricSpace {m : ℕ} {r₀ : ℝ}
    (L : Set (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r₀ : Set (EuclideanSpace ℝ (Fin m)))) :
    MetricSpace (PhaseIISpace L) where
  dist := phaseIIDist
  dist_self x := by
    cases x with
    | inl u => exact phaseIDist_self u
    | inr y => exact dist_self y
  dist_comm x y := by
    cases x <;> cases y <;> simp [phaseIIDist, phaseIDist_comm, dist_comm]
  dist_triangle x y z := by
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        cases z with
        | inl w => exact phaseIDist_triangle u v w
        | inr q =>
          simp only [phaseIIDist]
          unfold phaseIDist
          by_cases huv : u.1 = v.1
          · simp only [huv, ↓reduceDIte]
            let _ : MetricSpace (BlockSpace v.1) := blockMetric v.1
            have hnn : 0 ≤ dist (huv ▸ u.2) v.2 := dist_nonneg
            have heq : @dist (BlockSpace u.1) (blockMetric u.1).toDist u.2 (huv ▸ v.2) ≥ 0 := by
              let _ : MetricSpace (BlockSpace u.1) := blockMetric u.1
              exact dist_nonneg
            linarith
          · simp only [huv, ↓reduceDIte]
            have h1 : phaseIRadius u.1 ≤ phaseIRadius (max u.1 v.1) :=
              phaseIRadius_mono (le_max_left u.1 v.1)
            have h2 := phaseIRadius_pos v.1
            linarith
      | inr p =>
        cases z with
        | inl w =>
          simp only [phaseIIDist]
          unfold phaseIDist
          by_cases huw : u.1 = w.1
          · simp only [huw, ↓reduceDIte]
            have h1 := block_dist_le u.1 u.2 (huw ▸ w.2)
            have h2 := eight_mul_blockDiamBound_le u.1
            have h3 := blockDiamBound_pos u.1
            have h4 : 0 ≤ ‖(p.1.1 : EuclideanSpace ℝ (Fin m))‖ := norm_nonneg _
            have hrad_eq : phaseIRadius u.1 = phaseIRadius w.1 := congrArg phaseIRadius huw
            linarith
          · simp only [huw, ↓reduceDIte]
            have h4 : 0 ≤ ‖(p.1.1 : EuclideanSpace ℝ (Fin m))‖ := norm_nonneg _
            have hp1 := phaseIRadius_pos u.1
            have hp2 := phaseIRadius_pos w.1
            rcases le_total u.1 w.1 with hle | hle
            · rw [max_eq_right hle]; linarith
            · rw [max_eq_left hle]; linarith
        | inr q =>
          simp only [phaseIIDist]
          have htri : ‖(q.1.1 : EuclideanSpace ℝ (Fin m))‖ ≤
              ‖(p.1.1 : EuclideanSpace ℝ (Fin m))‖ + dist p q := by
            have h1 : dist (q.1.1 : EuclideanSpace ℝ (Fin m)) 0 ≤
                dist (q.1.1 : EuclideanSpace ℝ (Fin m)) p.1.1 +
                  dist (p.1.1 : EuclideanSpace ℝ (Fin m)) 0 := dist_triangle _ _ _
            rw [dist_zero_right, dist_zero_right, dist_comm] at h1
            have h2 : dist (p.1.1 : EuclideanSpace ℝ (Fin m)) q.1.1 = dist p q := rfl
            linarith
          linarith
    | inr p =>
      cases y with
      | inl v =>
        cases z with
        | inl w =>
          simp only [phaseIIDist]
          unfold phaseIDist
          by_cases hvw : v.1 = w.1
          · simp only [hvw, ↓reduceDIte]
            have hnn : 0 ≤ @dist (BlockSpace v.1) (blockMetric v.1).toDist v.2 (hvw ▸ w.2) := by
              let _ : MetricSpace (BlockSpace v.1) := blockMetric v.1
              exact dist_nonneg
            linarith
          · simp only [hvw, ↓reduceDIte]
            have h1 : phaseIRadius w.1 ≤ phaseIRadius (max v.1 w.1) :=
              phaseIRadius_mono (le_max_right v.1 w.1)
            have h2 := phaseIRadius_pos v.1
            linarith
        | inr q =>
          simp only [phaseIIDist]
          have htri : dist p q ≤
              ‖(p.1.1 : EuclideanSpace ℝ (Fin m))‖ + ‖(q.1.1 : EuclideanSpace ℝ (Fin m))‖ := by
            change dist (p.1.1 : EuclideanSpace ℝ (Fin m)) q.1.1 ≤ _
            calc dist (p.1.1 : EuclideanSpace ℝ (Fin m)) q.1.1
                ≤ dist (p.1.1 : EuclideanSpace ℝ (Fin m)) 0 +
                    dist (0 : EuclideanSpace ℝ (Fin m)) q.1.1 := dist_triangle _ _ _
              _ = ‖(p.1.1 : EuclideanSpace ℝ (Fin m))‖ + ‖(q.1.1 : EuclideanSpace ℝ (Fin m))‖ := by
                  rw [dist_zero_right, dist_zero_left]
          have hv := phaseIRadius_pos v.1
          linarith
      | inr q =>
        cases z with
        | inl w =>
          simp only [phaseIIDist]
          have htri : ‖(p.1.1 : EuclideanSpace ℝ (Fin m))‖ ≤
              dist p q + ‖(q.1.1 : EuclideanSpace ℝ (Fin m))‖ := by
            have h1 : dist (p.1.1 : EuclideanSpace ℝ (Fin m)) 0 ≤
                dist (p.1.1 : EuclideanSpace ℝ (Fin m)) q.1.1 +
                  dist (q.1.1 : EuclideanSpace ℝ (Fin m)) 0 := dist_triangle _ _ _
            rw [dist_zero_right, dist_zero_right] at h1
            exact h1
          linarith
        | inr s => exact dist_triangle p q s
  eq_of_dist_eq_zero {x y} h := by
    cases x with
    | inl u =>
      cases y with
      | inl v => exact congrArg Sum.inl (phaseIDist_eq_zero h)
      | inr q =>
        simp only [phaseIIDist] at h
        have h1 := phaseIRadius_pos u.1
        have h2 : 0 ≤ ‖(q.1.1 : EuclideanSpace ℝ (Fin m))‖ := norm_nonneg _
        linarith
    | inr p =>
      cases y with
      | inl v =>
        simp only [phaseIIDist] at h
        have h1 := phaseIRadius_pos v.1
        have h2 : 0 ≤ ‖(p.1.1 : EuclideanSpace ℝ (Fin m))‖ := norm_nonneg _
        linarith
      | inr q => exact congrArg Sum.inr (eq_of_dist_eq_zero h)

/-! ### Section 6 Main Result: Theorem `\ref{assouad}` -/

/-- **Theorem 1.4 / Section 6**: There exists an absolute constant `c > 0`
(`c = 6 log₂ 5`) such that for every `ρ ≥ c`, there exists a countable metric space `(X, d)` with
Assouad dimension `dim_A(X) = ρ` for which no deterministic online algorithm achieves a finite
competitive ratio in nested (or general) closed-ball chasing: `R̂(X) = R(X) = ∞`. -/
theorem assouad :
    ∃ c : ℝ, 0 < c ∧
      ∀ ρ : ℝ, c ≤ ρ →
        ∃ (X : Type) (inst : MetricSpace X),
          Countable X ∧
          @assouadDim X inst.toPseudoMetricSpace = ENNReal.ofReal ρ ∧
          @nestedChasingRatio X inst.toPseudoMetricSpace
            (@ballFamily X inst.toPseudoMetricSpace) = ⊤ ∧
          @chasingRatio X inst.toPseudoMetricSpace
            (@ballFamily X inst.toPseudoMetricSpace) = ⊤ := by
  refine ⟨assouadThreshold, assouadThreshold_pos, fun ρ hρ ↦ ?_⟩
  have hρ_pos : 0 < ρ := lt_of_lt_of_le assouadThreshold_pos hρ
  set m : ℕ := Nat.floor ρ + 1
  have hρ_lt_m : ρ < (m : ℝ) := by
    dsimp only [m]
    push_cast
    exact Nat.lt_floor_add_one ρ
  set r₀ : ℝ := phaseIRadius 0 / 8
  have hr₀_pos : 0 < r₀ := div_pos (phaseIRadius_pos 0) (by norm_num)
  let M_ball : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 r₀
  have hM_dim : assouadDim M_ball = (m : ℝ≥0∞) := assouadDim_ball_euclidean m hr₀_pos
  have hM_doub : IsDoublingSpace M_ball :=
    (doubling_assouad M_ball).1.mp (by rw [hM_dim]; exact ENNReal.natCast_ne_top m)
  have hρ_lt_M : ENNReal.ofReal ρ < assouadDim M_ball := by
    rw [hM_dim, ← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (Nat.succ_pos _))).mpr hρ_lt_m
  obtain ⟨L, hL_cnt, hL_dim⟩ := assouad_ivp_countable hM_doub hρ_pos.le hρ_lt_M
  let instX : MetricSpace (PhaseIISpace L) := phaseIIMetricSpace L
  have hhat : @nestedChasingRatio (PhaseIISpace L) instX.toPseudoMetricSpace
      (@ballFamily (PhaseIISpace L) instX.toPseudoMetricSpace) = ⊤ := by
    let _ : MetricSpace (PhaseIISpace L) := instX
    have hge_all : ∀ N : ℕ, ENNReal.ofReal ((N + 4 : ℕ) : ℝ) ≤
        nestedChasingRatio (PhaseIISpace L) (ballFamily (PhaseIISpace L)) := by
      intro N
      let _ : MetricSpace (BlockSpace N) := blockMetric N
      let emb : BlockSpace N → PhaseIISpace L := fun x ↦ Sum.inl ⟨N, x⟩
      have hemb_iso : Isometry emb := Isometry.of_dist_eq fun x y ↦ by
        change phaseIDist ⟨N, x⟩ ⟨N, y⟩ = dist x y
        simp [phaseIDist]
      have hfam : ∀ K ∈ ballFamily (BlockSpace N), emb '' K ∈ ballFamily (PhaseIISpace L) := by
        intro K hK
        obtain ⟨c, r, hr, rfl⟩ := mem_ballFamily_iff.mp hK
        set r' : ℝ := min r (blockDiamBound N)
        have hr'_nn : 0 ≤ r' := le_min hr (blockDiamBound_pos N).le
        have hball_eq : Metric.closedBall c r = Metric.closedBall c r' := by
          ext x
          simp only [Metric.mem_closedBall, r', le_min_iff]
          exact ⟨fun hx ↦ ⟨hx, block_dist_le N x c⟩, fun hx ↦ hx.1⟩
        have himg_eq : emb '' Metric.closedBall c r' = Metric.closedBall (emb c) r' := by
          ext z
          constructor
          · rintro ⟨x, hx, rfl⟩
            rw [Metric.mem_closedBall, hemb_iso.dist_eq]
            exact hx
          · intro hz
            rw [Metric.mem_closedBall] at hz
            have hz_lt : dist z (emb c) < phaseIRadius N := by
              have h1 : r' ≤ blockDiamBound N := min_le_right _ _
              have h2 := eight_mul_blockDiamBound_le N
              have h3 := blockDiamBound_pos N
              linarith
            cases z with
            | inr q =>
              change phaseIRadius N + ‖(q.1.1 : EuclideanSpace ℝ (Fin m))‖ < phaseIRadius N at hz_lt
              linarith [norm_nonneg (q.1.1 : EuclideanSpace ℝ (Fin m))]
            | inl v =>
              by_cases hvN : v.1 = N
              · rcases v with ⟨M, x⟩
                dsimp only at hvN
                subst hvN
                refine ⟨x, ?_, rfl⟩
                rw [Metric.mem_closedBall, ← hemb_iso.dist_eq]
                exact hz
              · exfalso
                change phaseIDist v ⟨N, c⟩ < phaseIRadius N at hz_lt
                unfold phaseIDist at hz_lt
                simp only [hvN, ↓reduceDIte] at hz_lt
                linarith [phaseIRadius_mono (le_max_right v.1 N)]
        rw [hball_eq, himg_eq]
        exact mem_ballFamily_iff.mpr ⟨emb c, r', hr'_nn, rfl⟩
      have htrans := nestedChasingRatio_le_distortion_mul
        hemb_iso.lipschitzWith hemb_iso.antilipschitzWith hfam
        (fun _ hK ↦ nonempty_of_mem_ballFamily hK)
      simp only [mul_one, ENNReal.coe_one, one_mul] at htrans
      have hgrid := gridSpace_nestedChasingRatio_ge (k := 2) (D := blockD N) (γ := 2)
        (by norm_num) (by unfold blockD; omega) one_lt_two
      have hquot : (((blockD N ^ 2 - 1 : ℕ) : ℝ) / ((blockD N - 1 : ℕ) : ℝ)) =
          ((N + 4 : ℕ) : ℝ) := by
        have h1 : blockD N ^ 2 - 1 = (N + 2) * (N + 4) := by unfold blockD; ring_nf; omega
        have h2 : blockD N - 1 = N + 2 := by unfold blockD; omega
        rw [h1, h2, Nat.cast_mul]
        have hne : ((N + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hne]
      rw [hquot] at hgrid
      exact hgrid.trans htrans
    by_contra hne
    set B : ℝ := (nestedChasingRatio (PhaseIISpace L) (ballFamily (PhaseIISpace L))).toReal
    have heq : nestedChasingRatio (PhaseIISpace L) (ballFamily (PhaseIISpace L)) =
        ENNReal.ofReal B := (ENNReal.ofReal_toReal hne).symm
    have h1 := hge_all (Nat.floor (max 0 B))
    rw [heq] at h1
    have hreal : ((Nat.floor (max 0 B) + 4 : ℕ) : ℝ) ≤ B :=
      (ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg)).mp h1
    have hlt := Nat.lt_floor_add_one (max 0 B)
    have hmax : B ≤ max 0 B := le_max_right 0 B
    push_cast at hreal
    linarith
  refine ⟨PhaseIISpace L, instX, ?_, ?_, hhat, ?_⟩
  · -- Countability of `PhaseISpace ⊕ L`.
    have : Countable PhaseISpace := instCountableSigma
    have : Countable L := Set.countable_coe_iff.mpr hL_cnt
    exact instCountableSum
  · -- `assouadDim (PhaseIISpace L) = ENNReal.ofReal ρ`.
    let _ : MetricSpace PhaseISpace := phaseIMetricSpace
    let _ : MetricSpace (PhaseIISpace L) := instX
    have hinl_iso : Isometry (Sum.inl : PhaseISpace → PhaseIISpace L) :=
      Isometry.of_dist_eq fun _ _ ↦ rfl
    have hinr_iso : Isometry (Sum.inr : L → PhaseIISpace L) :=
      Isometry.of_dist_eq fun _ _ ↦ rfl
    have hunion :
        Set.range (Sum.inl : PhaseISpace → PhaseIISpace L) ∪
          Set.range (Sum.inr : L → PhaseIISpace L) = Set.univ := by
      ext x
      cases x with
      | inl u => simp
      | inr y => simp
    calc assouadDim (PhaseIISpace L)
        = assouadDim (Set.univ : Set (PhaseIISpace L)) := (assouadDim_univ _).symm
      _ = assouadDim (Set.range (Sum.inl : PhaseISpace → PhaseIISpace L) ∪
            Set.range (Sum.inr : L → PhaseIISpace L) : Set (PhaseIISpace L)) := by rw [hunion]
      _ = max (assouadDim (Set.range (Sum.inl : PhaseISpace → PhaseIISpace L)))
            (assouadDim (Set.range (Sum.inr : L → PhaseIISpace L))) := assouadDim_union _ _
      _ = max (assouadDim PhaseISpace) (assouadDim L) := by
            rw [assouadDim_range_eq hinl_iso, assouadDim_range_eq hinr_iso]
      _ = ENNReal.ofReal ρ := by
            rw [hL_dim]
            exact max_eq_right (phaseI_assouadDim_le.trans (ENNReal.ofReal_le_ofReal hρ))
  · -- `chasingRatio (PhaseIISpace L) (ballFamily _) = ⊤` follows from `R̂ ≤ R`.
    let _ : MetricSpace (PhaseIISpace L) := instX
    have hle := nestedChasingRatio_le_chasingRatio (PhaseIISpace L) (ballFamily (PhaseIISpace L))
    rw [hhat] at hle
    exact top_le_iff.mp hle

/-! ### Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Non-degenerate joint witness showing that `ChasingAlgorithm`, `NestedChasingAlgorithm`,
`ballFamily`, and `convexBodyFamily` are jointly inhabited on the 2-dimensional normed space
`Fin 2 → ℝ` with nontrivial closed-ball and convex-body requests. -/
theorem nonvacuity_chasing_witness :
    Nonempty (ChasingAlgorithm (Fin 2 → ℝ) (ballFamily (Fin 2 → ℝ))) ∧
    Nonempty (NestedChasingAlgorithm (Fin 2 → ℝ) (convexBodyFamily (Fin 2 → ℝ))) ∧
    Metric.closedBall (0 : Fin 2 → ℝ) 1 ∈ ballFamily (Fin 2 → ℝ) ∧
    1 ≤ nestedChasingRatio (Fin 2 → ℝ) (convexBodyFamily (Fin 2 → ℝ)) := by
  classical
  let E := Fin 2 → ℝ
  have hball_mem : Metric.closedBall (0 : E) 1 ∈ ballFamily E :=
    mem_ballFamily_iff.mpr ⟨0, 1, zero_le_one, rfl⟩
  refine ⟨⟨⟨fun _ ks hne hC ↦ (nonempty_of_mem_ballFamily (hC _ (List.getLast_mem hne))).some,
      fun _ ks hne hC ↦ (nonempty_of_mem_ballFamily (hC _ (List.getLast_mem hne))).some_mem⟩⟩,
    ⟨⟨fun _ ks hne hC _ ↦ (nonempty_of_mem_convexBodyFamily (hC _ (List.getLast_mem hne))).some,
      fun _ ks hne hC _ ↦
        (nonempty_of_mem_convexBodyFamily (hC _ (List.getLast_mem hne))).some_mem⟩⟩,
    hball_mem, one_le_nestedChasingRatio_convexBody E⟩

end Papers.arxiv_2307_09350
