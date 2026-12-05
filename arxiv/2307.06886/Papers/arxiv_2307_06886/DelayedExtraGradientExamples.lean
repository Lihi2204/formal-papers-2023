module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Adibi, Aritra Mitra, Hamed Hassani,
   "Min-Max Optimization under Delays", arXiv:2307.06886 (v3), https://arxiv.org/abs/2307.06886.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06886.DelayedExtraGradient
public import Papers.arxiv_2307_06886.Setup
public import PaperLib.Optimization.Minimax.StrongSaddle
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Delayed Extra-Gradient (`DEG`): Domain-Diameter Counterexample and Witness

Companion witness module to `Papers.arxiv_2307_06886.DelayedExtraGradient` for Section III
(`MainV2.tex` lines 224–408) of Adibi, Mitra, and Hassani, *Min-Max Optimization under Delays*
(`arXiv:2307.06886v3`).

## Main declarations

- `deg_theorem1_counterexample_small_diam`: explicit 1-dimensional counterexample with
  `D = 1 / 900 < 1` showing that `Theorem 1` (`10 * D^2 * √(G * L * τ_max / T)`) fails without
  `D ≥ 1`.
- `deg_theorem1_intended_domain_witness`: non-degenerate `2 × 2` bilinear saddle-point witness on
  closed unit balls (`D = 2 ≥ 1`) with distinct time-varying delays.
-/

@[expose] public section

noncomputable section

open Filter Topology PaperLib
open scoped InnerProductSpace

namespace Papers.arxiv_2307_06886

/-! ### 5. Domain-Diameter Sharpness Counterexample and Intended-Domain Witness -/

private lemma euclid_single_apply {n : ℕ} (i j : Fin n) (a : ℝ) :
    (EuclideanSpace.single i a : Euclid n) j = (Pi.single (M := fun _ : Fin n ↦ ℝ) i a) j :=
  rfl

private lemma euclid1_single_apply (a : ℝ) :
    (EuclideanSpace.single (0 : Fin 1) a) 0 = a :=
  Pi.single_eq_same (M := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1) a

private lemma euclid1_ext {x y : Euclid 1} (h : x 0 = y 0) : x = y := by
  ext i
  fin_cases i
  exact h

private lemma euclid1_norm_eq (x : Euclid 1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Finset.univ_unique, Finset.sum_singleton, Real.norm_eq_abs,
    Real.sqrt_sq_eq_abs, abs_abs]
  rfl

private lemma euclid1_inner_eq (x y : Euclid 1) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  simp [PiLp.inner_apply, Finset.univ_unique, mul_comm]

private lemma euclid_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Euclid n) (i : Fin n) : (∑ k ∈ s, g k) i = ∑ k ∈ s, g k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma avg_const_coord {m n : ℕ} (X_set : Set (Euclid m)) (Y_set : Set (Euclid n))
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) (x₁ : Euclid m) (y₁ : Euclid n)
    {T : ℕ} (hT : 1 ≤ T) (i : Fin n) (c : ℝ)
    (hc : ∀ k ∈ Finset.Icc 1 T,
      (degMidY X_set Y_set gx gy α τ τHat x₁ y₁ k) i = c) :
    (degAvgY X_set Y_set gx gy α τ τHat x₁ y₁ T) i = c := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  change (1 / (T : ℝ)) *
    (∑ k ∈ Finset.Icc 1 T, degMidY X_set Y_set gx gy α τ τHat x₁ y₁ k) i = c
  rw [euclid_sum_apply, Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Icc]
  have hsub : T + 1 - 1 = T := by omega
  rw [hsub, nsmul_eq_mul]; field_simp [hT_pos.ne']

private lemma convexMetricProj_euclid1_Icc {a b : ℝ} (hab : a ≤ b)
    (hSne : {z : Euclid 1 | z 0 ∈ Set.Icc a b}.Nonempty)
    (hScl : IsClosed {z : Euclid 1 | z 0 ∈ Set.Icc a b})
    (hSconv : Convex ℝ {z : Euclid 1 | z 0 ∈ Set.Icc a b}) (u : Euclid 1) :
    Optimization.convexProj {z : Euclid 1 | z 0 ∈ Set.Icc a b} u =
      EuclideanSpace.single 0 (max a (min b (u 0))) := by
  symm; rw [Optimization.eq_convexProj_iff_inner_le_zero hSne hScl hSconv]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, euclid1_single_apply, Set.mem_Icc]
    exact ⟨le_max_left a (min b (u 0)), max_le hab (min_le_left b (u 0))⟩
  · rw [euclid1_inner_eq]
    change (u 0 - (EuclideanSpace.single (0 : Fin 1) (max a (min b (u 0)))) 0) *
      (z 0 - (EuclideanSpace.single (0 : Fin 1) (max a (min b (u 0)))) 0) ≤ 0
    rw [euclid1_single_apply]
    rcases lt_trichotomy (u 0) a with hua | heq | hau
    · rw [min_eq_right (hua.le.trans hab), max_eq_left hua.le]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hua.le) (sub_nonneg.2 hz.1)
    · rw [heq, min_eq_right hab, max_self, sub_self, zero_mul]
    · rcases le_total (u 0) b with hub | hbu
      · rw [min_eq_right hub, max_eq_right hau.le, sub_self, zero_mul]
      · rw [min_eq_left hbu, max_eq_right hab]
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hbu) (sub_nonpos.2 hz.2)

private lemma norm_euclid_single {n : ℕ} (i : Fin n) (a : ℝ) :
    ‖EuclideanSpace.single i a‖ = |a| := by
  rw [EuclideanSpace.norm_eq, Finset.sum_eq_single i]
  · rw [euclid_single_apply, Pi.single_eq_same, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
  · intro j _ hji; rw [euclid_single_apply, Pi.single_eq_of_ne hji, norm_zero, sq, zero_mul]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- **Small-diameter counterexample to the `10 * D^2` bound (`0 < D < 1`)**:
for `m = n = 1`, `D = 1 / 900`, `X_set = Y_set = [-D / 2, D / 2]`, `f(x, y) = 3600 x y`,
`G = 2`, `L = 3600`, `T = τ_max = 3600`, `τ_k = τ̂_k = min (k - 1) 3600` (`= k - 1` for
`1 ≤ k ≤ 3600`), and `x₁ = y₁ = D / 2`, all standing assumptions and step-size conditions hold,
yet the primal–dual duality gap strictly exceeds `10 * D^2 * √(G * L * τ_max / T)`. -/
theorem deg_theorem1_counterexample_small_diam :
    ∃ (f : Euclid 1 → Euclid 1 → ℝ)
      (gx gy : Euclid 1 → Euclid 1 → Euclid 1)
      (X_set Y_set : Set (Euclid 1)),
      X_set.Nonempty ∧ IsClosed X_set ∧ Convex ℝ X_set ∧
      Y_set.Nonempty ∧ IsClosed Y_set ∧ Convex ℝ Y_set ∧
      ∃ (G L D α : ℝ) (τ τHat : ℕ → ℕ) (τ_max T : ℕ) (x₁ : Euclid 1) (y₁ : Euclid 1),
      0 < D ∧ D < 1 ∧
      HasPartialGradsOn f X_set Y_set gx gy ∧
      IsConvexConcaveOn f X_set Y_set ∧
      SatisfiesAssumption1On gx gy X_set Y_set G ∧
      SatisfiesAssumption2On gx gy X_set Y_set L ∧
      HasDiamBoundOn X_set Y_set D ∧
      IsBoundedDelaySeq τ τ_max ∧
      IsBoundedDelaySeq τHat τ_max ∧
      x₁ ∈ X_set ∧ y₁ ∈ Y_set ∧
      1 ≤ T ∧ L ≤ (T : ℝ) ∧
      α = Real.sqrt (1 / (24 * G * L * (τ_max : ℝ) * (T : ℝ))) ∧
      10 * D ^ 2 * Real.sqrt (G * L * (τ_max : ℝ) / (T : ℝ)) <
        dualityGapOn f X_set Y_set
          (degAvgX X_set Y_set gx gy α τ τHat x₁ y₁ T)
          (degAvgY X_set Y_set gx gy α τ τHat x₁ y₁ T) := by
  let D : ℝ := 1 / 900
  let X_set : Set (Euclid 1) := {x : Euclid 1 | x 0 ∈ Set.Icc (-D / 2) (D / 2)}
  let f : Euclid 1 → Euclid 1 → ℝ := fun x y ↦ 3600 * (x 0) * (y 0)
  let gx : Euclid 1 → Euclid 1 → Euclid 1 := fun _ y ↦ EuclideanSpace.single 0 (3600 * (y 0))
  let gy : Euclid 1 → Euclid 1 → Euclid 1 := fun x _ ↦ EuclideanSpace.single 0 (3600 * (x 0))
  let G : ℝ := 2; let L : ℝ := 3600; let T : ℕ := 3600; let τ_max : ℕ := 3600
  let τ : ℕ → ℕ := fun k ↦ min (k - 1) 3600
  let x₁ : Euclid 1 := EuclideanSpace.single 0 (D / 2)
  let α : ℝ := Real.sqrt (1 / (24 * G * L * (τ_max : ℝ) * (T : ℝ)))
  have hD_pos : 0 < D := by dsimp only [D]; norm_num
  have hD_lt1 : D < 1 := by dsimp only [D]; norm_num
  have hhalf_le : -D / 2 ≤ D / 2 := by linarith
  have hx₁_mem : x₁ ∈ X_set := by
    simp only [X_set, x₁, Set.mem_ofPred_eq, euclid1_single_apply, Set.mem_Icc]
    exact ⟨hhalf_le, le_rfl⟩
  have hXne : X_set.Nonempty := ⟨x₁, hx₁_mem⟩
  have hcoord_cont : Continuous (fun z : Euclid 1 ↦ z 0) := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun z₁ z₂ ↦ ?_).continuous
    rw [Real.dist_eq, dist_eq_norm, euclid1_norm_eq]; simp
  have hXcl : IsClosed X_set := isClosed_Icc.preimage hcoord_cont
  have hXconv : Convex ℝ X_set := fun u hu v hv a b ha hb hab ↦ by
    simp only [X_set, Set.mem_ofPred_eq, Set.mem_Icc] at hu hv ⊢
    exact convex_Icc (-D / 2) (D / 2) hu hv ha hb hab
  have hgrad : HasPartialGradsOn f X_set X_set gx gy :=
    ⟨fun x _ y _ ↦ ((innerSL ℝ (gx x y)).hasFDerivAt (x := x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x' ↦ by
        simp only [innerSL_apply_apply, euclid1_inner_eq, gx, euclid1_single_apply, f]; ring),
     fun x _ y _ ↦ ((innerSL ℝ (gy x y)).hasFDerivAt (x := y)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y' ↦ by
        simp only [innerSL_apply_apply, euclid1_inner_eq, gy, euclid1_single_apply, f])⟩
  have hcc : IsConvexConcaveOn f X_set X_set :=
    ⟨fun y _ ↦ ⟨hXconv, fun u _ v _ a b _ _ _ ↦ by
      simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith [show 3600 * (a * u 0 + b * v 0) * (y 0) =
        a * (3600 * (u 0) * (y 0)) + b * (3600 * (v 0) * (y 0)) by ring]⟩,
     fun x _ ↦ ⟨hXconv, fun u _ v _ a b _ _ _ ↦ by
      simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith [show a * (3600 * (x 0) * (u 0)) + b * (3600 * (x 0) * (v 0)) =
        3600 * (x 0) * (a * u 0 + b * v 0) by ring]⟩⟩
  have hG : SatisfiesAssumption1On gx gy X_set X_set G := by
    refine ⟨by dsimp only [G]; norm_num, fun x hx y hy ↦ ⟨?_, ?_⟩⟩
    · simp only [X_set, Set.mem_ofPred_eq, Set.mem_Icc] at hy
      have habs : |y 0| ≤ D / 2 := abs_le.2 ⟨by linarith [hy.1], hy.2⟩
      rw [norm_euclid_single, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3600)]
      dsimp only [G, D] at habs ⊢; linarith
    · simp only [X_set, Set.mem_ofPred_eq, Set.mem_Icc] at hx
      have habs : |x 0| ≤ D / 2 := abs_le.2 ⟨by linarith [hx.1], hx.2⟩
      rw [norm_euclid_single, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3600)]
      dsimp only [G, D] at habs ⊢; linarith
  have hL : SatisfiesAssumption2On gx gy X_set X_set L := by
    refine ⟨by dsimp only [L]; norm_num, fun u₁ _ u₂ _ v₁ _ v₂ _ ↦ ⟨?_, ?_⟩⟩
    · have hsub : gx u₁ v₁ - gx u₂ v₂ = EuclideanSpace.single 0 (3600 * (v₁ 0 - v₂ 0)) := by
        apply euclid1_ext; change (gx u₁ v₁) 0 - (gx u₂ v₂) 0 = _
        simp only [gx, euclid1_single_apply]; ring
      have hnorm : |v₁ 0 - v₂ 0| = ‖v₁ - v₂‖ := by rw [euclid1_norm_eq]; rfl
      rw [hsub, norm_euclid_single, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3600), hnorm]
      dsimp only [L]; nlinarith [norm_nonneg (u₁ - u₂)]
    · have hsub : gy u₁ v₁ - gy u₂ v₂ = EuclideanSpace.single 0 (3600 * (u₁ 0 - u₂ 0)) := by
        apply euclid1_ext; change (gy u₁ v₁) 0 - (gy u₂ v₂) 0 = _
        simp only [gy, euclid1_single_apply]; ring
      have hnorm : |u₁ 0 - u₂ 0| = ‖u₁ - u₂‖ := by rw [euclid1_norm_eq]; rfl
      rw [hsub, norm_euclid_single, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3600), hnorm]
      dsimp only [L]; nlinarith [norm_nonneg (v₁ - v₂)]
  have hD : HasDiamBoundOn X_set X_set D :=
    let hdiam : ∀ u ∈ X_set, ∀ v ∈ X_set, ‖u - v‖ ≤ D := fun u hu v hv ↦ by
      simp only [X_set, Set.mem_ofPred_eq, Set.mem_Icc] at hu hv
      rw [euclid1_norm_eq]; change |u 0 - v 0| ≤ D
      dsimp only [D] at hu hv ⊢; rw [abs_le]; constructor <;> linarith
    ⟨hdiam, hdiam⟩
  have hτ : IsBoundedDelaySeq τ τ_max :=
    ⟨by dsimp only [τ_max]; norm_num, fun k _ ↦ min_le_right _ _⟩
  have hT : 1 ≤ T := by dsimp only [T]; norm_num
  have hLT : L ≤ (T : ℝ) := by dsimp only [L, T]; norm_num
  refine ⟨f, gx, gy, X_set, X_set, hXne, hXcl, hXconv, hXne, hXcl, hXconv,
    G, L, D, α, τ, τ, τ_max, T, x₁, x₁,
    hD_pos, hD_lt1, hgrad, hcc, hG, hL, hD, hτ, hτ, hx₁_mem, hx₁_mem, hT, hLT, rfl, ?_⟩
  let xSeq := degX X_set X_set gx gy α τ τ x₁ x₁
  let ySeq := degY X_set X_set gx gy α τ τ x₁ x₁
  let xhSeq := degMidX X_set X_set gx gy α τ τ x₁ x₁
  let yhSeq := degMidY X_set X_set gx gy α τ τ x₁ x₁
  have hα_pos : 0 < α := by dsimp only [α, G, L, τ_max, T]; positivity
  have h2α_lt : 2 * α < D / 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by dsimp only [D]; positivity) ?_
    have hsq : (2 * α) ^ 2 = 4 * α ^ 2 := by ring
    rw [hsq]; dsimp only [α]; rw [Real.sq_sqrt (by dsimp only [G, L, τ_max, T]; positivity)]
    dsimp only [G, L, τ_max, T, D]; norm_num
  have hmidX1_pos : 0 < (xhSeq ((1 : ℕ) : ℤ)) 0 := by
    have h1 := (degMid_succ X_set X_set gx gy α τ τ x₁ x₁ (k := 1) le_rfl).1
    change xhSeq ((1 : ℕ) : ℤ) = _ at h1
    have hdel : ((1 : ℕ) : ℤ) - (τ 1 : ℤ) = (1 : ℤ) := by dsimp only [τ]; norm_num
    have hx1 : degX X_set X_set gx gy α τ τ x₁ x₁ ((1 : ℕ) : ℤ) = x₁ :=
      degX_of_le_one X_set X_set gx gy α τ τ x₁ x₁ (by norm_num)
    have hy1 : degY X_set X_set gx gy α τ τ x₁ x₁ (1 : ℤ) = x₁ :=
      degY_of_le_one X_set X_set gx gy α τ τ x₁ x₁ le_rfl
    rw [hdel, hx1, hy1, convexMetricProj_euclid1_Icc hhalf_le hXne hXcl hXconv] at h1
    have hcoord : (x₁ - α • gx x₁ x₁) 0 = D / 2 - 2 * α := by
      change x₁ 0 - α * (gx x₁ x₁) 0 = D / 2 - 2 * α
      simp only [x₁, gx, euclid1_single_apply]; dsimp only [D]; ring
    rw [h1, euclid1_single_apply, hcoord, min_eq_right (by linarith), max_eq_right (by linarith)]
    linarith
  have hy_only : ∀ m : ℕ, m < 3600 → (ySeq ((m + 1 : ℕ) : ℤ)) 0 = D / 2 := by
    intro m hm
    induction m with
    | zero =>
      dsimp only [ySeq]
      rw [degY_of_le_one X_set X_set gx gy α τ τ x₁ x₁ (by norm_num)]
      exact euclid1_single_apply (D / 2)
    | succ r ih =>
      have hdel_r : ((r + 1 : ℕ) : ℤ) - (τ (r + 1) : ℤ) = ((1 : ℕ) : ℤ) := by
        dsimp only [τ]; rw [min_eq_left (by omega)]; omega
      dsimp only [ySeq]
      have hcast : ((r + 1 + 1 : ℕ) : ℤ) = ((r + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [hcast]
      have hiter := (degIter_succ X_set X_set gx gy α τ τ x₁ x₁
        (k := r + 1) (by omega)).2
      rw [hdel_r, convexMetricProj_euclid1_Icc hhalf_le hXne hXcl hXconv] at hiter
      have hcoord :
          D / 2 < (degY X_set X_set gx gy α τ τ x₁ x₁ ((r + 1 : ℕ) : ℤ) +
            α • gy (degMidX X_set X_set gx gy α τ τ x₁ x₁ ((1 : ℕ) : ℤ))
              (degMidY X_set X_set gx gy α τ τ x₁ x₁ ((1 : ℕ) : ℤ))) 0 := by
        change (ySeq ((r + 1 : ℕ) : ℤ)) 0 +
          α * (gy (xhSeq ((1 : ℕ) : ℤ)) (yhSeq ((1 : ℕ) : ℤ))) 0 > D / 2
        rw [ih (by omega)]; simp only [gy, euclid1_single_apply]
        exact lt_add_of_pos_right (D / 2) (mul_pos hα_pos (mul_pos (by norm_num) hmidX1_pos))
      rw [hiter, euclid1_single_apply, min_eq_left hcoord.le, max_eq_right hhalf_le]
  have hy_top : ∀ m : ℕ, m < 3600 → (yhSeq ((m + 1 : ℕ) : ℤ)) 0 = D / 2 := fun m hm ↦ by
    have hdel : ((m + 1 : ℕ) : ℤ) - (τ (m + 1) : ℤ) = (1 : ℤ) := by
      dsimp only [τ]; rw [min_eq_left (by omega)]; omega
    have hmid :=
      (degMid_succ X_set X_set gx gy α τ τ x₁ x₁ (k := m + 1) (by omega)).2
    change yhSeq ((m + 1 : ℕ) : ℤ) = _ at hmid
    rw [hdel, degX_of_le_one X_set X_set gx gy α τ τ x₁ x₁ le_rfl,
      convexMetricProj_euclid1_Icc hhalf_le hXne hXcl hXconv] at hmid
    have hcoord : (degY X_set X_set gx gy α τ τ x₁ x₁ ((m + 1 : ℕ) : ℤ) +
        α • gy x₁ (degY X_set X_set gx gy α τ τ x₁ x₁ (1 : ℤ))) 0 =
        D / 2 + 2 * α := by
      change (ySeq ((m + 1 : ℕ) : ℤ)) 0 + α * (gy x₁ (ySeq (1 : ℤ))) 0 = D / 2 + 2 * α
      rw [hy_only m hm]; simp only [gy, x₁, euclid1_single_apply]; dsimp only [D]; ring
    rw [hmid, euclid1_single_apply, hcoord, min_eq_left (by linarith), max_eq_right hhalf_le]
  let xBar := degAvgX X_set X_set gx gy α τ τ x₁ x₁ T
  let yBar := degAvgY X_set X_set gx gy α τ τ x₁ x₁ T
  have hyBar_coord : yBar 0 = D / 2 :=
    avg_const_coord X_set X_set gx gy α τ τ x₁ x₁ hT 0 (D / 2)
      (fun k hk_mem ↦ by
        obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 :=
          ⟨k - 1, by rw [Finset.mem_Icc] at hk_mem; omega⟩
        exact hy_top m (by rw [Finset.mem_Icc] at hk_mem; dsimp only [T] at hk_mem; omega))
  have hbdd_above : BddAbove ((fun v ↦ f xBar v) '' X_set) := ⟨3600 * |xBar 0| * (D / 2), by
    rintro _ ⟨v, hv, rfl⟩; simp only [X_set, Set.mem_ofPred_eq, Set.mem_Icc] at hv
    have hv_abs : |v 0| ≤ D / 2 := abs_le.2 ⟨by linarith [hv.1], hv.2⟩
    linarith [le_abs_self (f xBar v),
      mul_le_mul_of_nonneg_left hv_abs (by positivity : 0 ≤ 3600 * |xBar 0|),
      show |f xBar v| = 3600 * |xBar 0| * |v 0| by
        dsimp only [f]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3600)]]⟩
  have hbdd_below : BddBelow ((fun u ↦ f u yBar) '' X_set) := ⟨3600 * (-D / 2) * (D / 2), by
    rintro _ ⟨u, hu, rfl⟩; simp only [X_set, Set.mem_ofPred_eq, Set.mem_Icc] at hu
    dsimp only [f]; rw [hyBar_coord]; nlinarith [hu.1]⟩
  have hsing_mem : ∀ c ∈ Set.Icc (-D / 2) (D / 2), EuclideanSpace.single 0 c ∈ X_set := fun c hc ↦
    by simpa [X_set, euclid1_single_apply] using hc
  let v₀ : Euclid 1 := EuclideanSpace.single 0 (if 0 ≤ xBar 0 then D / 2 else -D / 2)
  have hsup_ge : 0 ≤ sSup ((fun v ↦ f xBar v) '' X_set) := by
    refine (le_csSup hbdd_above
      ⟨v₀, hsing_mem _ (by split_ifs <;> constructor <;> linarith), rfl⟩).trans' ?_
    dsimp only [f, v₀]; rw [euclid1_single_apply]
    split_ifs with hx_nn <;> [positivity; (push Not at hx_nn; nlinarith)]
  have hu₀_mem : EuclideanSpace.single 0 (-D / 2) ∈ X_set := hsing_mem _ ⟨le_rfl, hhalf_le⟩
  have hinf_le : sInf ((fun u ↦ f u yBar) '' X_set) ≤ -900 * D ^ 2 := by
    refine (csInf_le hbdd_below ⟨_, hu₀_mem, rfl⟩).trans ?_
    dsimp only [f]; rw [euclid1_single_apply, hyBar_coord]
    linarith [show 3600 * (-D / 2) * (D / 2) = -900 * D ^ 2 by ring]
  have hsqrt_lt : Real.sqrt (G * L * (τ_max : ℝ) / (T : ℝ)) < 90 :=
    (Real.sqrt_lt' (by norm_num)).2 (by dsimp only [G, L, τ_max, T]; norm_num)
  refine (by nlinarith [sq_pos_of_pos hD_pos] :
    10 * D ^ 2 * Real.sqrt (G * L * (τ_max : ℝ) / (T : ℝ)) < 900 * D ^ 2).trans_le ?_
  change 900 * D ^ 2 ≤ Optimization.dualityGapOn f X_set X_set xBar yBar
  rw [Optimization.dualityGapOn_def]; linarith

/-- **Intended-domain non-vacuity witness**: non-degenerate `2 × 2` bilinear saddle-point
instance `f(x, y) = ⟪x, y⟫_ℝ` on closed unit balls `Metric.closedBall 0 1 ⊆ Euclid 2` (`D = 2 ≥ 1`)
with distinct time-varying delays `τ_k = (k mod 2) + 1`, `τ̂_k = ((k + 1) mod 2) + 1` (`τ_max = 2`),
`T = 4`, `G = L = 2`, and orthogonal unit initial vectors `x₁ ≠ y₁`, jointly inhabiting all
hypotheses of `deg_theorem1`. -/
theorem deg_theorem1_intended_domain_witness :
    ∃ (f : Euclid 2 → Euclid 2 → ℝ)
      (gx gy : Euclid 2 → Euclid 2 → Euclid 2)
      (X_set Y_set : Set (Euclid 2)),
      X_set.Nonempty ∧ IsClosed X_set ∧ Convex ℝ X_set ∧
      Y_set.Nonempty ∧ IsClosed Y_set ∧ Convex ℝ Y_set ∧
      ∃ (G L D α : ℝ) (τ τHat : ℕ → ℕ) (τ_max T : ℕ) (x₁ : Euclid 2) (y₁ : Euclid 2),
      HasPartialGradsOn f X_set Y_set gx gy ∧
      IsConvexConcaveOn f X_set Y_set ∧
      SatisfiesAssumption1On gx gy X_set Y_set G ∧
      SatisfiesAssumption2On gx gy X_set Y_set L ∧
      HasDiamBoundOn X_set Y_set D ∧
      IsBoundedDelaySeq τ τ_max ∧
      IsBoundedDelaySeq τHat τ_max ∧
      x₁ ∈ X_set ∧ y₁ ∈ Y_set ∧
      1 ≤ T ∧ L ≤ (T : ℝ) ∧ 1 ≤ D ∧
      α = Real.sqrt (1 / (24 * G * L * (τ_max : ℝ) * (T : ℝ))) ∧
      x₁ ≠ 0 ∧ y₁ ≠ 0 ∧ x₁ ≠ y₁ ∧ τ ≠ τHat ∧
      (∃ x ∈ X_set, ∃ y ∈ Y_set, f x y ≠ 0) ∧
      dualityGapOn f X_set Y_set
        (degAvgX X_set Y_set gx gy α τ τHat x₁ y₁ T)
        (degAvgY X_set Y_set gx gy α τ τHat x₁ y₁ T) ≤
        10 * D ^ 2 * Real.sqrt (G * L * (τ_max : ℝ) / (T : ℝ)) := by
  let X_set : Set (Euclid 2) := Metric.closedBall 0 1
  have hXconv : Convex ℝ X_set := convex_closedBall 0 1
  let f : Euclid 2 → Euclid 2 → ℝ := fun x y ↦ ⟪x, y⟫_ℝ
  let gx : Euclid 2 → Euclid 2 → Euclid 2 := fun _ y ↦ y
  let gy : Euclid 2 → Euclid 2 → Euclid 2 := fun x _ ↦ x
  let G : ℝ := 2; let L : ℝ := 2; let D : ℝ := 2; let τ_max : ℕ := 2; let T : ℕ := 4
  let τ : ℕ → ℕ := fun k ↦ k % 2 + 1; let τHat : ℕ → ℕ := fun k ↦ (k + 1) % 2 + 1
  let x₁ : Euclid 2 := EuclideanSpace.single 0 1; let y₁ : Euclid 2 := EuclideanSpace.single 1 1
  let α : ℝ := Real.sqrt (1 / (24 * G * L * (τ_max : ℝ) * (T : ℝ)))
  have hgrad : HasPartialGradsOn f X_set X_set gx gy :=
    ⟨fun x _ y _ ↦ ((innerSL ℝ y).hasFDerivAt (x := x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x' ↦ by simp [f, real_inner_comm]),
     fun x _ y _ ↦ (innerSL ℝ x).hasFDerivAt (x := y)⟩
  have hcc : IsConvexConcaveOn f X_set X_set :=
    ⟨fun y _ ↦ ⟨hXconv, fun u _ v _ a b _ _ _ ↦ by
      simp only [f, inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul, le_rfl]⟩,
     fun x _ ↦ ⟨hXconv, fun u _ v _ a b _ _ _ ↦ by
      simp only [f, inner_add_right, inner_smul_right, smul_eq_mul, le_rfl]⟩⟩
  have hG : SatisfiesAssumption1On gx gy X_set X_set G :=
    ⟨by dsimp only [G]; norm_num, fun x hx y hy ↦
      ⟨by dsimp only [gx, G]; linarith [show ‖y‖ ≤ 1 by simpa [X_set] using hy],
       by dsimp only [gy, G]; linarith [show ‖x‖ ≤ 1 by simpa [X_set] using hx]⟩⟩
  have hL : SatisfiesAssumption2On gx gy X_set X_set L :=
    ⟨by dsimp only [L]; norm_num, fun u₁ _ u₂ _ v₁ _ v₂ _ ↦
      ⟨by dsimp only [gx, L]; nlinarith [norm_nonneg (u₁ - u₂), norm_nonneg (v₁ - v₂)],
       by dsimp only [gy, L]; nlinarith [norm_nonneg (u₁ - u₂), norm_nonneg (v₁ - v₂)]⟩⟩
  have hD : HasDiamBoundOn X_set X_set D :=
    let hdiam : ∀ u ∈ X_set, ∀ v ∈ X_set, ‖u - v‖ ≤ D := fun u hu v hv ↦ by
      rw [← dist_eq_norm]; dsimp only [D]
      linarith [dist_triangle_right u v 0, Metric.mem_closedBall.1 hu, Metric.mem_closedBall.1 hv]
    ⟨hdiam, hdiam⟩
  have hτ : IsBoundedDelaySeq τ τ_max :=
    ⟨by dsimp only [τ_max]; norm_num, fun k _ ↦ by dsimp only [τ, τ_max]; omega⟩
  have hτHat : IsBoundedDelaySeq τHat τ_max :=
    ⟨by dsimp only [τ_max]; norm_num, fun k _ ↦ by dsimp only [τHat, τ_max]; omega⟩
  have hx₁_mem : x₁ ∈ X_set := by
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [x₁]; rw [norm_euclid_single]; norm_num
  have hy₁_mem : y₁ ∈ X_set := by
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [y₁]; rw [norm_euclid_single]; norm_num
  have hx₁_ne0 : x₁ ≠ 0 := fun h0 ↦ by
    have hc : x₁ 0 = (0 : Euclid 2) 0 := by rw [h0]
    dsimp only [x₁] at hc; rw [euclid_single_apply, Pi.single_eq_same] at hc; norm_num at hc
  have hy₁_ne0 : y₁ ≠ 0 := fun h0 ↦ by
    have hc : y₁ 1 = (0 : Euclid 2) 1 := by rw [h0]
    dsimp only [y₁] at hc; rw [euclid_single_apply, Pi.single_eq_same] at hc; norm_num at hc
  have hx₁_ne_y₁ : x₁ ≠ y₁ := fun heq ↦ by
    have hc : x₁ 0 = y₁ 0 := by rw [heq]
    dsimp only [x₁, y₁] at hc
    rw [euclid_single_apply, euclid_single_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide)] at hc; norm_num at hc
  have hτ_ne : τ ≠ τHat := fun heq ↦ by have h0 := congr_fun heq 0; simp [τ, τHat] at h0
  have hnontriv : ∃ x ∈ X_set, ∃ y ∈ X_set, f x y ≠ 0 := ⟨x₁, hx₁_mem, x₁, hx₁_mem, by
    dsimp only [f]; rw [real_inner_self_eq_norm_sq]; dsimp only [x₁]
    rw [norm_euclid_single]; norm_num⟩
  have hne : X_set.Nonempty := ⟨x₁, hx₁_mem⟩
  have hcl : IsClosed X_set := Metric.isClosed_closedBall
  exact ⟨f, gx, gy, X_set, X_set, hne, hcl, hXconv, hne, hcl, hXconv,
    G, L, D, α, τ, τHat, τ_max, T, x₁, y₁, hgrad, hcc, hG, hL, hD, hτ, hτHat, hx₁_mem, hy₁_mem,
    by dsimp only [T]; norm_num, by dsimp only [L, T]; norm_num, by dsimp only [D]; norm_num, rfl,
    hx₁_ne0, hy₁_ne0, hx₁_ne_y₁, hτ_ne, hnontriv,
    deg_theorem1 hne hcl hXconv hne hcl hXconv hgrad hcc hG hL hD hτ hτHat hx₁_mem hy₁_mem
      (by dsimp only [T]; norm_num) (by dsimp only [L, T]; norm_num)
      (by dsimp only [D]; norm_num) rfl⟩

end Papers.arxiv_2307_06886
