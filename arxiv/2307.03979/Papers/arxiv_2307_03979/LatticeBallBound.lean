module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Adamoudis, K. A. Draziotis, D. Poulakis,
   "Attacking (EC)DSA scheme with ephemeral keys sharing specific bits", arXiv:2307.03979,
   https://arxiv.org/abs/2307.03979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Lattice.Minimum
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# Lattice Points in Closed Euclidean Balls (Section 2 and Lemma 2.1)

This module formalizes Section 2 (*Lattices*, `main.tex:246-307`) and Lemma 2.1 (`\label{sphere}`,
`main.tex:277-307`) of Adamoudis, Draziotis, and Poulakis (`arXiv:2307.03979`) using canonical
`Mathlib`, `TauCeti`, and `CslibFrontier` lattice carriers (`Submodule ℤ (EuclideanSpace ℝ _)`,
`IsZLattice`, `ZLattice.minimum`, and `ZLattice.successiveMin`).

## Main definitions

* `Papers.arxiv_2307_03979.closedBallConvexBody`: the closed Euclidean ball of radius `r ≥ 0`
  as a `ConvexBody`.
* `Papers.arxiv_2307_03979.diffBody`: the difference body `{x - y | x ∈ S, y ∈ S}`
  (`main.tex:283-284`).
* `Papers.arxiv_2307_03979.stdIntLattice`: the standard integer lattice `ℤ^{n + 1}` inside
  `EuclideanSpace ℝ (Fin (n + 1))`.

## Main results

* `Papers.arxiv_2307_03979.diffBody_closedBall_eq`:
  `diffBody (closedBall v R) = closedBall 0 (2 * R)` (`main.tex:292-295`).
* `Papers.arxiv_2307_03979.successiveMin_closedBall_le`,
  `Papers.arxiv_2307_03979.minimum_div_two_mul_le_successiveMin`: inequalities (2.2) and (2.3)
  (`main.tex:297-303`) for all `i : Fin (n + 1)`.
* `Papers.arxiv_2307_03979.lemma_2_1_le`: the universal non-strict bound
  `|B_v(R) ∩ L| ≤ (2R / s(L) + 1)^(n + 1)` for all `n : ℕ` and `0 ≤ R`.
* `Papers.arxiv_2307_03979.lemma_2_1`: the sharp strict bound
  `|B_v(R) ∩ L| < (2R / s(L) + 1)^(n + 1)` for all `1 ≤ n` (`n + 1 ≥ 2`) and `0 < R`
  (`main.tex:277-281`), proved unconditionally from Haar volume packing and inner-product geometry.
* `Papers.arxiv_2307_03979.lemma_2_1_counterexample_radius_zero`,
  `Papers.arxiv_2307_03979.lemma_2_1_counterexample_dim_one`: counterexamples showing that
  strict `<` fails at `R = 0` (any `n`) and at `n = 0, R = 1, L = ℤ`.
-/

public section

namespace Papers.arxiv_2307_03979

open Metric MeasureTheory Module Set
open scoped ENNReal RealInnerProductSpace

/-- The difference body `D(S) = {x - y | x, y ∈ S}` (`main.tex:283-284`). -/
@[expose] def diffBody {E : Type*} [Sub E] (S : Set E) : Set E :=
  {z | ∃ x ∈ S, ∃ y ∈ S, z = x - y}

/-- The closed ball `B_0(r)` as a `ConvexBody` for `0 ≤ r`. -/
@[expose] noncomputable def closedBallConvexBody {n : ℕ} (r : ℝ) (hr : 0 ≤ r) :
    ConvexBody (EuclideanSpace ℝ (Fin (n + 1))) where
  carrier := closedBall 0 r
  convex' := convex_closedBall 0 r
  isCompact' := isCompact_closedBall 0 r
  nonempty' := nonempty_closedBall.mpr hr

/-- The difference body of a closed ball `B_v(R)` equals `B_0(2R)` (`main.tex:283-295`). -/
theorem diffBody_closedBall_eq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (R : ℝ) :
    diffBody (closedBall v R) = closedBall 0 (2 * R) := by
  ext z
  simp only [diffBody, Set.mem_ofPred_eq, mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    calc ‖x - y‖ = dist x y := (dist_eq_norm x y).symm
      _ ≤ dist x v + dist v y := dist_triangle x v y
      _ = dist x v + dist y v := by rw [dist_comm v y]
      _ ≤ R + R := add_le_add hx hy
      _ = 2 * R := by ring
  · intro hz
    refine ⟨v + (1 / 2 : ℝ) • z, ?_, v - (1 / 2 : ℝ) • z, ?_, ?_⟩
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      linarith
    · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      linarith
    · module

/-- Equation (2.2) (`main.tex:297-299`, corrected to all `i : Fin (n + 1)`):
`λ₁(B_0(2R), L) ≤ λ_i(B_0(2R), L)`. -/
theorem successiveMin_closedBall_le {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (n + 1))))
    [DiscreteTopology L] [IsZLattice ℝ L] {R : ℝ} (hR : 0 < R)
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) :
    ZLattice.successiveMin L (closedBallConvexBody (n := n) (2 * R) (by positivity))
        ⟨0, by rw [finrank_euclideanSpace_fin]; exact Nat.succ_pos n⟩ ≤
      ZLattice.successiveMin L (closedBallConvexBody (n := n) (2 * R) (by positivity)) i := by
  set K := closedBallConvexBody (n := n) (2 * R) (by positivity)
  have h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ interior (K : Set _) := by
    refine mem_interior.mpr ⟨ball 0 (2 * R), ball_subset_closedBall, isOpen_ball, ?_⟩
    exact mem_ball_self (by positivity)
  exact ZLattice.monotone_successiveMin L h0 (show (0 : ℕ) ≤ i.val from Nat.zero_le _)

/-- Equation (2.3) (`main.tex:301-303`): `s(L) / (2R) ≤ λ₁(B_0(2R), L)`. -/
theorem minimum_div_two_mul_le_successiveMin {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (n + 1))))
    [DiscreteTopology L] [IsZLattice ℝ L] {R : ℝ} (hR : 0 < R) :
    ZLattice.minimum L / (2 * R) ≤
      ZLattice.successiveMin L (closedBallConvexBody (n := n) (2 * R) (by positivity))
        ⟨0, by rw [finrank_euclideanSpace_fin]; exact Nat.succ_pos n⟩ := by
  have hE : 0 < finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_euclideanSpace_fin]
    exact Nat.succ_pos n
  set K := closedBallConvexBody (n := n) (2 * R) (by positivity)
  have h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ interior (K : Set _) := by
    refine mem_interior.mpr ⟨ball 0 (2 * R), ball_subset_closedBall, isOpen_ball, ?_⟩
    exact mem_ball_self (by positivity)
  set lam := ZLattice.successiveMin L K ⟨0, hE⟩
  have hlam_pos : 0 < lam := ZLattice.successiveMin_pos L h0 ⟨0, hE⟩
  obtain ⟨x, hxL, hx0, hxK⟩ :=
    (ZLattice.successiveMin_zero_le_iff L h0 hE hlam_pos.le).mp le_rfl
  obtain ⟨y, hyK, rfl⟩ := hxK
  have hy_norm : ‖y‖ ≤ 2 * R := by
    simpa [K, closedBallConvexBody, mem_closedBall, dist_zero_right] using hyK
  have hmin_le : ZLattice.minimum L ≤ lam * (2 * R) := by
    calc ZLattice.minimum L ≤ ‖lam • y‖ := ZLattice.minimum_le_norm hxL hx0
      _ = lam * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
      _ ≤ lam * (2 * R) := mul_le_mul_of_nonneg_left hy_norm hlam_pos.le
  exact (div_le_iff₀ (by positivity)).mpr hmin_le

/-- A discrete lattice in `EuclideanSpace ℝ (Fin (n + 1))` intersects every closed ball in a
finite set. -/
theorem closedBall_inter_lattice_finite {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (n + 1)))) [DiscreteTopology L]
    (v : EuclideanSpace ℝ (Fin (n + 1))) (R : ℝ) :
    (closedBall v R ∩ (L : Set (EuclideanSpace ℝ (Fin (n + 1))))).Finite :=
  finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete isBounded_closedBall
    L.toAddSubgroup.isClosed_of_discreteTopology

/-- Every full-rank `ℤ`-lattice in `EuclideanSpace ℝ (Fin (n + 1))` is nonzero. -/
theorem lattice_ne_bot_of_isZLattice {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (n + 1))))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    L ≠ ⊥ := by
  intro hbot
  have hspan : Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ⊤ :=
    IsZLattice.span_top (K := ℝ) (L := L)
  rw [hbot] at hspan
  have hbot_eq :
      Submodule.span ℝ ((⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin (n + 1)))) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) = ⊥ := by
    simp
  rw [hbot_eq] at hspan
  have h1 : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) ∈
      (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [hspan]
    trivial
  have h0 : EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) = 0 :=
    (Submodule.mem_bot ℝ).mp h1
  have hcoord := congrFun (congrArg (fun x => x.ofLp) h0) 0
  simp at hcoord

/-- Universal non-strict version of Lemma 2.1 (`main.tex:277-281`): for all `n : ℕ` and `R ≥ 0`,
`|B_v(R) ∩ L| ≤ (2R / s(L) + 1)^(n + 1)`. -/
theorem lemma_2_1_le {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (n + 1)))) [DiscreteTopology L] (hL : L ≠ ⊥)
    (v : EuclideanSpace ℝ (Fin (n + 1))) {R : ℝ} (hR : 0 ≤ R) :
    ((closedBall v R ∩ (L : Set (EuclideanSpace ℝ (Fin (n + 1))))).ncard : ℝ) ≤
      (2 * R / ZLattice.minimum L + 1) ^ (n + 1) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let μ : Measure E := Measure.addHaar
  have hfin := closedBall_inter_lattice_finite L v R
  set s : Finset E := hfin.toFinset
  have hncard : (closedBall v R ∩ (L : Set E)).ncard = s.card :=
    Set.ncard_eq_toFinset_card _ hfin
  rw [hncard]
  set δ : ℝ := ZLattice.minimum L / 2
  have hmin_pos : 0 < ZLattice.minimum L := ZLattice.minimum_pos hL
  have hδ : 0 < δ := half_pos hmin_pos
  have hRδ : 0 < R + δ := by linarith
  have hdisj : Set.PairwiseDisjoint (s : Set E) (fun x => ball x δ) := by
    intro x hx y hy hxy
    change Disjoint (ball x δ) (ball y δ)
    rw [Set.disjoint_left]
    intro z hzx hzy
    have hxL : x ∈ L := (hfin.mem_toFinset.mp hx).2
    have hyL : y ∈ L := (hfin.mem_toFinset.mp hy).2
    have hsep : ZLattice.minimum L ≤ dist x y := by
      rw [dist_eq_norm]
      exact ZLattice.minimum_le_norm_sub hxL hyL hxy
    have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    rw [dist_comm x z] at htri
    have hzx' : dist z x < δ := mem_ball.mp hzx
    have hzy' : dist z y < δ := mem_ball.mp hzy
    have h2δ : 2 * δ = ZLattice.minimum L := by simp only [δ]; ring
    linarith
  have hsub : (⋃ x ∈ s, ball x δ) ⊆ ball v (R + δ) := by
    intro z hz
    simp only [mem_iUnion, mem_ball] at hz ⊢
    obtain ⟨x, hx, hzx⟩ := hz
    have hxv : dist x v ≤ R := mem_closedBall.mp (hfin.mem_toFinset.mp hx).1
    calc dist z v ≤ dist z x + dist x v := dist_triangle z x v
      _ < δ + R := add_lt_add_of_lt_of_le hzx hxv
      _ = R + δ := add_comm δ R
  have hvol_union : μ (⋃ x ∈ s, ball x δ) =
      (s.card : ℝ≥0∞) * (ENNReal.ofReal (δ ^ (n + 1)) * μ (ball 0 1)) := by
    rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
    have hball : ∀ x : E, μ (ball x δ) = ENNReal.ofReal (δ ^ (n + 1)) * μ (ball 0 1) := by
      intro x
      have h := μ.addHaar_ball x hδ.le
      rwa [finrank_euclideanSpace_fin] at h
    simp only [hball, Finset.sum_const, nsmul_eq_mul]
  have hvol_big : μ (ball v (R + δ)) =
      ENNReal.ofReal ((R + δ) ^ (n + 1)) * μ (ball 0 1) := by
    have h := μ.addHaar_ball v hRδ.le
    rwa [finrank_euclideanSpace_fin] at h
  have hle_meas :
      (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ (n + 1)) * μ (ball 0 1) ≤
        ENNReal.ofReal ((R + δ) ^ (n + 1)) * μ (ball 0 1) := by
    rw [mul_assoc, ← hvol_union, ← hvol_big]
    exact measure_mono hsub
  have hmu_pos : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 zero_lt_one).ne'
  have hmu_top : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hle_enn : (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ (n + 1)) ≤
      ENNReal.ofReal ((R + δ) ^ (n + 1)) :=
    (ENNReal.mul_le_mul_iff_left hmu_pos hmu_top).mp hle_meas
  have hle_real : (s.card : ℝ) * δ ^ (n + 1) ≤ (R + δ) ^ (n + 1) := by
    have h := ENNReal.toReal_le_of_le_ofReal (by positivity) hle_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity)] at h
  have hratio : 2 * R / ZLattice.minimum L + 1 = (R + δ) / δ := by
    simp only [δ]
    field_simp
  rw [hratio, div_pow, le_div_iff₀ (by positivity)]
  exact hle_real

private lemma sphere_circle_param {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    let u : EuclideanSpace ℝ (Fin (n + 1)) :=
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (fun i =>
        if i.val = 0 then (1 - t ^ 2) / (1 + t ^ 2)
        else if i.val = 1 then (2 * t) / (1 + t ^ 2)
        else 0)
    ‖u‖ = 1 := by
  intro u
  have hden : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hsq : ‖u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h0 : (⟨0, by omega⟩ : Fin (n + 1)) ∈ (Finset.univ : Finset (Fin (n + 1))) :=
      Finset.mem_univ _
    have h1 : (⟨1, by omega⟩ : Fin (n + 1)) ∈
        (Finset.univ.erase (⟨0, by omega⟩ : Fin (n + 1))) := by
      simp
    rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
    have hrest : ∑ x ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, ‖u x‖ ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_erase] at hi
      have hne0 : i.val ≠ 0 := fun h => hi.2.1 (Fin.ext h)
      have hne1 : i.val ≠ 1 := fun h => hi.1 (Fin.ext h)
      have hui : u i = 0 := by
        change (if i.val = 0 then (1 - t ^ 2) / (1 + t ^ 2)
          else if i.val = 1 then (2 * t) / (1 + t ^ 2) else 0) = 0
        simp only [hne0, hne1, ↓reduceIte]
      rw [hui, norm_zero, zero_pow two_ne_zero]
    rw [hrest, add_zero]
    have hu0 : u ⟨0, by omega⟩ = (1 - t ^ 2) / (1 + t ^ 2) := by simp [u]
    have hu1 : u ⟨1, by omega⟩ = (2 * t) / (1 + t ^ 2) := by simp [u]
    rw [hu0, hu1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    field_simp [hden.ne']
    ring
  nlinarith [norm_nonneg u]

private lemma sphere_circle_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (fun t : ℝ =>
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (fun i : Fin (n + 1) =>
        if i.val = 0 then (1 - t ^ 2) / (1 + t ^ 2)
        else if i.val = 1 then (2 * t) / (1 + t ^ 2)
        else 0)) := by
  intro t₁ t₂ h
  have h0 : (1 - t₁ ^ 2) / (1 + t₁ ^ 2) = (1 - t₂ ^ 2) / (1 + t₂ ^ 2) := by
    have := congrFun (congrArg (fun x => x.ofLp) h) ⟨0, by omega⟩
    simpa using this
  have h1 : (2 * t₁) / (1 + t₁ ^ 2) = (2 * t₂) / (1 + t₂ ^ 2) := by
    have := congrFun (congrArg (fun x => x.ofLp) h) ⟨1, by omega⟩
    simpa using this
  have hd1 : (0 : ℝ) < 1 + t₁ ^ 2 := by positivity
  have hd2 : (0 : ℝ) < 1 + t₂ ^ 2 := by positivity
  have heq0 : (1 - t₁ ^ 2) * (1 + t₂ ^ 2) = (1 - t₂ ^ 2) * (1 + t₁ ^ 2) :=
    (div_eq_div_iff hd1.ne' hd2.ne').mp h0
  have hsq : t₁ ^ 2 = t₂ ^ 2 := by linarith
  rw [hsq] at h1
  have heq1 : (2 * t₁) * (1 + t₂ ^ 2) = (2 * t₂) * (1 + t₂ ^ 2) :=
    (div_eq_div_iff hd2.ne' hd2.ne').mp h1
  nlinarith

private lemma sphere_inter_closedBall_subsingleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x₀ y : E} {δ : ℝ} (hsep : 2 * δ ≤ ‖y - x₀‖) :
    {z : E | ‖z - x₀‖ = δ ∧ z ∈ closedBall y δ}.Subsingleton := by
  intro z₁ hz₁ z₂ hz₂
  have hmid : ∀ z : E, ‖z - x₀‖ = δ → z ∈ closedBall y δ → (2 : ℝ) • z = x₀ + y := by
    intro z hzx hzy
    have hzy' : ‖z - y‖ ≤ δ := by simpa [mem_closedBall, dist_eq_norm] using hzy
    have hpar : ‖(z - x₀) + (z - y)‖ ^ 2 + ‖(z - x₀) - (z - y)‖ ^ 2 =
        2 * ‖z - x₀‖ ^ 2 + 2 * ‖z - y‖ ^ 2 := by
      have h1 := norm_add_sq_real (z - x₀) (z - y)
      have h2 := norm_sub_sq_real (z - x₀) (z - y)
      linarith
    have hdiff : (z - x₀) - (z - y) = y - x₀ := by abel
    have hsum : (z - x₀) + (z - y) = (2 : ℝ) • z - (x₀ + y) := by module
    rw [hdiff, hsum] at hpar
    have hδ_nonneg : 0 ≤ δ := hzx ▸ norm_nonneg _
    have hle1 : 2 * ‖z - x₀‖ ^ 2 + 2 * ‖z - y‖ ^ 2 ≤ 4 * δ ^ 2 := by
      rw [hzx]
      nlinarith [norm_nonneg (z - y)]
    have hle2 : 4 * δ ^ 2 ≤ ‖y - x₀‖ ^ 2 := by nlinarith
    have hzero : ‖(2 : ℝ) • z - (x₀ + y)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖(2 : ℝ) • z - (x₀ + y)‖]
    have hnorm0 : ‖(2 : ℝ) • z - (x₀ + y)‖ = 0 := sq_eq_zero_iff.mp hzero
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have e1 := hmid z₁ hz₁.1 hz₁.2
  have e2 := hmid z₂ hz₂.1 hz₂.2
  have heq : (2 : ℝ) • z₁ = (2 : ℝ) • z₂ := e1.trans e2.symm
  exact smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0) heq

private lemma sphere_diff_outerBall_subsingleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v x₀ : E} {R δ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hx₀ : x₀ ∈ closedBall v R) :
    {z : E | ‖z - x₀‖ = δ ∧ z ∉ ball v (R + δ)}.Subsingleton := by
  intro z₁ hz₁ z₂ hz₂
  have huniq : ∀ z : E, ‖z - x₀‖ = δ → z ∉ ball v (R + δ) →
      R • (z - x₀) = δ • (x₀ - v) := by
    intro z hzx hzv
    have hge : R + δ ≤ ‖z - v‖ := by
      rw [mem_ball, dist_eq_norm, not_lt] at hzv
      exact hzv
    have hx₀' : ‖x₀ - v‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hx₀
    set a : E := x₀ - v
    set b : E := z - x₀
    have hab : a + b = z - v := by simp [a, b]
    rw [← hab] at hge
    have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    have ha_eq : ‖a‖ = R := by linarith
    have hab_eq : ‖a + b‖ = R + δ := by linarith
    have hinner : ⟪a, b⟫ = R * δ := by
      have hexp := norm_add_sq_real a b
      rw [hab_eq, ha_eq, hzx] at hexp
      linarith
    have hcol : ‖δ • a - R • b‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hδ.le,
        Real.norm_of_nonneg hR.le, real_inner_smul_left, real_inner_smul_right,
        ha_eq, hzx, hinner]
      ring
    have hzero : δ • a - R • b = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hcol)
    exact (sub_eq_zero.mp hzero).symm
  have e1 := huniq z₁ hz₁.1 hz₁.2
  have e2 := huniq z₂ hz₂.1 hz₂.2
  have hsub : z₁ - x₀ = z₂ - x₀ :=
    smul_right_injective E hR.ne' (e1.trans e2.symm)
  exact sub_left_injective hsub

/-- Sharp strict version of Lemma 2.1 (`\label{sphere}`, `main.tex:277-281`): in dimension
`n + 1 ≥ 2` (`1 ≤ n`) with radius `R > 0`,
`|B_v(R) ∩ L| < (2R / s(L) + 1)^(n + 1)`. -/
theorem lemma_2_1 {n : ℕ} (hn : 1 ≤ n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (n + 1)))) [DiscreteTopology L] (hL : L ≠ ⊥)
    (v : EuclideanSpace ℝ (Fin (n + 1))) {R : ℝ} (hR : 0 < R) :
    ((closedBall v R ∩ (L : Set (EuclideanSpace ℝ (Fin (n + 1))))).ncard : ℝ) <
      (2 * R / ZLattice.minimum L + 1) ^ (n + 1) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let μ : Measure E := Measure.addHaar
  have hfin := closedBall_inter_lattice_finite L v R
  set s : Finset E := hfin.toFinset
  have hncard : (closedBall v R ∩ (L : Set E)).ncard = s.card :=
    Set.ncard_eq_toFinset_card _ hfin
  rw [hncard]
  set δ : ℝ := ZLattice.minimum L / 2
  have hmin_pos : 0 < ZLattice.minimum L := ZLattice.minimum_pos hL
  have hδ : 0 < δ := half_pos hmin_pos
  have hRδ : 0 < R + δ := by linarith
  by_cases hs : s.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hs
    have hx₀_ball : x₀ ∈ closedBall v R := (hfin.mem_toFinset.mp hx₀).1
    have hx₀_L : x₀ ∈ L := (hfin.mem_toFinset.mp hx₀).2
    let u : ℝ → E := fun t =>
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (fun i =>
        if i.val = 0 then (1 - t ^ 2) / (1 + t ^ 2)
        else if i.val = 1 then (2 * t) / (1 + t ^ 2)
        else 0)
    let q : ℝ → E := fun t => x₀ + δ • u t
    have hq_inj : Function.Injective q := by
      intro t₁ t₂ h
      have h1 : δ • u t₁ = δ • u t₂ := add_left_cancel h
      exact sphere_circle_injective hn (smul_right_injective E hδ.ne' h1)
    have hq_norm : ∀ t, ‖q t - x₀‖ = δ := by
      intro t
      rw [show q t - x₀ = δ • u t by simp [q], norm_smul, Real.norm_of_nonneg hδ.le,
        sphere_circle_param hn t, mul_one]
    let badOuter : Set ℝ := {t | q t ∉ ball v (R + δ)}
    have hbadOuter_fin : badOuter.Finite := by
      refine (sphere_diff_outerBall_subsingleton hR hδ hx₀_ball).finite.preimage hq_inj.injOn
        |>.subset ?_
      intro t ht
      exact ⟨hq_norm t, ht⟩
    let badOther : Set ℝ := ⋃ y ∈ ((s.erase x₀ : Finset E) : Set E), {t | q t ∈ closedBall y δ}
    have hbadOther_fin : badOther.Finite := by
      refine (s.erase x₀).finite_toSet.biUnion fun y hy => ?_
      have hy_mem : y ∈ s ∧ y ≠ x₀ := by
        simpa [Finset.mem_erase] using hy
      have hyL : y ∈ L := (hfin.mem_toFinset.mp hy_mem.1).2
      have hsep : 2 * δ ≤ ‖y - x₀‖ := by
        have h := ZLattice.minimum_le_norm_sub hyL hx₀_L hy_mem.2
        have h2δ : 2 * δ = ZLattice.minimum L := by simp only [δ]; ring
        linarith
      refine (sphere_inter_closedBall_subsingleton hsep).finite.preimage hq_inj.injOn |>.subset ?_
      intro t ht
      exact ⟨hq_norm t, ht⟩
    have hbad_fin : (badOuter ∪ badOther).Finite := hbadOuter_fin.union hbadOther_fin
    obtain ⟨t₀, -, ht₀_not_bad⟩ := Set.Infinite.exists_notMem_finite Set.infinite_univ hbad_fin
    have ht₀_outer : q t₀ ∈ ball v (R + δ) := by
      by_contra h
      exact ht₀_not_bad (Or.inl h)
    have ht₀_other : ∀ y ∈ s.erase x₀, q t₀ ∉ closedBall y δ := by
      intro y hy hmem
      exact ht₀_not_bad (Or.inr (Set.mem_biUnion hy hmem))
    let W : Set E := ball v (R + δ) \ ⋃ y ∈ ((s.erase x₀ : Finset E) : Set E), closedBall y δ
    have hW_open : IsOpen W :=
      isOpen_ball.sdiff ((s.erase x₀).finite_toSet.isClosed_biUnion fun _ _ => isClosed_closedBall)
    have hqt₀_W : q t₀ ∈ W := by
      refine ⟨ht₀_outer, ?_⟩
      simp only [mem_iUnion, not_exists]
      exact fun y hy => ht₀_other y hy
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hW_open (q t₀) hqt₀_W
    let p : E := x₀ + (δ + ε / 2) • u t₀
    have hp_W : p ∈ W := by
      apply hε_sub
      rw [mem_ball, dist_eq_norm]
      have hdiff : p - q t₀ = (ε / 2) • u t₀ := by simp [p, q, add_smul]
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), sphere_circle_param hn t₀, mul_one]
      linarith
    let U : Set E := ball v (R + δ) \ ⋃ y ∈ (s : Set E), closedBall y δ
    have hU_open : IsOpen U :=
      isOpen_ball.sdiff (s.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closedBall)
    have hp_U : p ∈ U := by
      refine ⟨hp_W.1, ?_⟩
      simp only [mem_iUnion, not_exists]
      intro y hy hpy
      by_cases hyx : y = x₀
      · rw [hyx, mem_closedBall, dist_eq_norm] at hpy
        have hdiff : p - x₀ = (δ + ε / 2) • u t₀ := by simp [p]
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity),
          sphere_circle_param hn t₀, mul_one] at hpy
        linarith
      · have hy_er : y ∈ s.erase x₀ := Finset.mem_erase.mpr ⟨hyx, hy⟩
        exact hp_W.2 (Set.mem_biUnion hy_er hpy)
    have hU_pos : 0 < μ U := hU_open.measure_pos μ ⟨p, hp_U⟩
    have hdisj : Set.PairwiseDisjoint (s : Set E) (fun x => ball x δ) := by
      intro x hx y hy hxy
      change Disjoint (ball x δ) (ball y δ)
      rw [Set.disjoint_left]
      intro z hzx hzy
      have hsep : ZLattice.minimum L ≤ dist x y := by
        rw [dist_eq_norm]
        exact ZLattice.minimum_le_norm_sub
          (hfin.mem_toFinset.mp hx).2 (hfin.mem_toFinset.mp hy).2 hxy
      have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
      rw [dist_comm x z] at htri
      have h2δ : 2 * δ = ZLattice.minimum L := by simp only [δ]; ring
      linarith [mem_ball.mp hzx, mem_ball.mp hzy]
    have hsub_union : (⋃ x ∈ s, ball x δ) ⊆ ball v (R + δ) := by
      intro z hz
      simp only [mem_iUnion, mem_ball] at hz ⊢
      obtain ⟨x, hx, hzx⟩ := hz
      have hxv : dist x v ≤ R := mem_closedBall.mp (hfin.mem_toFinset.mp hx).1
      calc dist z v ≤ dist z x + dist x v := dist_triangle z x v
        _ < δ + R := add_lt_add_of_lt_of_le hzx hxv
        _ = R + δ := add_comm δ R
    have hdisj_U : Disjoint (⋃ x ∈ s, ball x δ) U := by
      rw [Set.disjoint_left]
      intro z hz hzu
      simp only [mem_iUnion] at hz
      obtain ⟨x, hx, hzx⟩ := hz
      exact hzu.2 (Set.mem_biUnion hx (ball_subset_closedBall hzx))
    have hmeas_union_sub : (⋃ x ∈ s, ball x δ) ∪ U ⊆ ball v (R + δ) :=
      Set.union_subset hsub_union Set.sdiff_subset
    have hadd_le : μ (⋃ x ∈ s, ball x δ) + μ U ≤ μ (ball v (R + δ)) := by
      rw [← measure_union hdisj_U hU_open.measurableSet]
      exact measure_mono hmeas_union_sub
    have hbig_lt_top : μ (ball v (R + δ)) < ⊤ := measure_ball_lt_top
    have hstrict_meas : μ (⋃ x ∈ s, ball x δ) < μ (ball v (R + δ)) := by
      by_contra hnot
      push Not at hnot
      have h1 : μ (ball v (R + δ)) + μ U ≤ μ (ball v (R + δ)) :=
        (add_le_add hnot le_rfl).trans hadd_le
      have h2 : μ (ball v (R + δ)) + 0 < μ (ball v (R + δ)) + μ U :=
        ENNReal.add_lt_add_left hbig_lt_top.ne hU_pos
      rw [add_zero] at h2
      exact (lt_of_lt_of_le h2 h1).false
    have hvol_union : μ (⋃ x ∈ s, ball x δ) =
        (s.card : ℝ≥0∞) * (ENNReal.ofReal (δ ^ (n + 1)) * μ (ball 0 1)) := by
      rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
      have hball : ∀ x : E, μ (ball x δ) = ENNReal.ofReal (δ ^ (n + 1)) * μ (ball 0 1) := by
        intro x
        have h := μ.addHaar_ball x hδ.le
        rwa [finrank_euclideanSpace_fin] at h
      simp only [hball, Finset.sum_const, nsmul_eq_mul]
    have hvol_big : μ (ball v (R + δ)) =
        ENNReal.ofReal ((R + δ) ^ (n + 1)) * μ (ball 0 1) := by
      have h := μ.addHaar_ball v hRδ.le
      rwa [finrank_euclideanSpace_fin] at h
    rw [hvol_union, ← mul_assoc, hvol_big] at hstrict_meas
    have hlt_enn : (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ (n + 1)) <
        ENNReal.ofReal ((R + δ) ^ (n + 1)) := by
      by_contra hge
      push Not at hge
      have hge' := mul_le_mul_left hge (μ (ball (0 : E) 1))
      exact (lt_of_lt_of_le hstrict_meas hge').false
    have hlt_real : (s.card : ℝ) * δ ^ (n + 1) < (R + δ) ^ (n + 1) := by
      have h := (ENNReal.toReal_lt_toReal
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top).mpr hlt_enn
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h
    have hratio : 2 * R / ZLattice.minimum L + 1 = (R + δ) / δ := by
      simp only [δ]
      field_simp
    rw [hratio, div_pow, lt_div_iff₀ (by positivity)]
    exact hlt_real
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    rw [hs, Finset.card_empty, Nat.cast_zero]
    positivity

/-! ### Counterexamples to the unguarded strict inequality in Lemma 2.1 (`main.tex:277-281`) -/

/-- The standard integer lattice `ℤ^{n + 1}` inside `EuclideanSpace ℝ (Fin (n + 1))`. -/
@[expose] noncomputable def stdIntLattice (n : ℕ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin (n + 1))) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin (n + 1)) ℝ))

private lemma stdIntLattice_mem_iff {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    x ∈ stdIntLattice n ↔ ∀ i : Fin (n + 1), ∃ z : ℤ, x i = z := by
  rw [stdIntLattice, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩ i
    refine ⟨c i, ?_⟩
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  · intro h
    choose c hc using h
    refine ⟨c, ?_⟩
    ext i
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply, hc i]

private lemma stdIntLattice_discrete (n : ℕ) : DiscreteTopology (stdIntLattice n) := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  refine Metric.isOpen_iff.mpr ?_
  rintro ⟨x, hx⟩ hx0
  have hx' : x = 0 := Subtype.ext_iff.mp hx0
  refine ⟨1, zero_lt_one, ?_⟩
  rintro ⟨y, hy⟩ hyball
  have hyball' : ‖y‖ < 1 := by
    have h1 : dist y x < 1 := by simpa [mem_ball, Subtype.dist_eq] using hyball
    rwa [hx', dist_zero_right] at h1
  apply Set.mem_singleton_iff.mpr
  apply Subtype.ext
  ext i
  obtain ⟨z, hz⟩ := (stdIntLattice_mem_iff y).mp hy i
  have hle : |y i| ≤ ‖y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  have habs : |(z : ℝ)| < 1 := by linarith [hz ▸ hle]
  have hz0 : z = 0 := by
    have hnat : z.natAbs < 1 := by
      have hcast : ((z.natAbs : ℕ) : ℝ) < 1 := by
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
        exact habs
      exact_mod_cast hcast
    exact Int.natAbs_eq_zero.mp (Nat.lt_one_iff.mp hnat)
  simp [hz, hz0]

private lemma stdIntLattice_minimum (n : ℕ) :
    ZLattice.minimum (stdIntLattice n) = 1 := by
  have he0 : EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0 ∈ stdIntLattice n :=
    Submodule.subset_span ⟨0, rfl⟩
  have he0_ne : EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0 ≠ 0 := by
    intro h
    have := congrFun (congrArg (fun x => x.ofLp) h) 0
    simp [EuclideanSpace.basisFun_apply] at this
  have he0_norm : ‖EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0‖ = 1 := by
    simp [EuclideanSpace.basisFun_apply]
  have hne : stdIntLattice n ≠ ⊥ := by
    intro hbot
    rw [hbot] at he0
    simp only [Submodule.mem_bot] at he0
    exact he0_ne he0
  apply le_antisymm
  · exact he0_norm ▸ ZLattice.minimum_le_norm he0 he0_ne
  · rw [ZLattice.le_minimum_iff hne]
    intro v hv hv0
    have hex : ∃ i, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv0
      ext i
      exact hall i
    obtain ⟨i, hi⟩ := hex
    obtain ⟨z, hz⟩ := (stdIntLattice_mem_iff v).mp hv i
    have hz0 : z ≠ 0 := by
      intro h0
      exact hi (by simp [hz, h0])
    have hone : (1 : ℝ) ≤ |(z : ℝ)| := by
      have : (1 : ℕ) ≤ z.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hz0)
      have hcast : (1 : ℝ) ≤ ((z.natAbs : ℕ) : ℝ) := by exact_mod_cast this
      rwa [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs] at hcast
    have hle : |v i| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    linarith [hz ▸ hle]

private lemma stdIntLattice_isZLattice (n : ℕ) :
    have : DiscreteTopology (stdIntLattice n) := stdIntLattice_discrete n
    IsZLattice ℝ (stdIntLattice n) := by
  have : DiscreteTopology (stdIntLattice n) := stdIntLattice_discrete n
  refine ⟨?_⟩
  rw [stdIntLattice, Submodule.span_span_of_tower (R := ℤ) (S := ℝ)]
  exact (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.span_eq

/-- Counterexample to strict `<` in Lemma 2.1 (`main.tex:277-281`) at radius `R = 0`:
for `L = ℤ^{n + 1}` and `v = 0`, `|B_0(0) ∩ L| = 1 = (2 * 0 / s(L) + 1)^(n + 1)`. -/
theorem lemma_2_1_counterexample_radius_zero (n : ℕ) :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin (n + 1)))) (_ : DiscreteTopology L),
      IsZLattice ℝ L ∧
      ¬ (((closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 0 ∩ (L : Set _)).ncard : ℝ) <
          (2 * 0 / ZLattice.minimum L + 1) ^ (n + 1)) := by
  have hD : DiscreteTopology (stdIntLattice n) := stdIntLattice_discrete n
  refine ⟨stdIntLattice n, hD, stdIntLattice_isZLattice n, ?_⟩
  have hset : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 0 ∩ (stdIntLattice n : Set _) =
      {0} := by
    ext x
    simp
  rw [hset, Set.ncard_singleton, stdIntLattice_minimum n]
  norm_num

/-- Counterexample to strict `<` in Lemma 2.1 (`main.tex:277-281`) at dimension `n + 1 = 1`
(`n = 0`) and positive radius `R = 1`: `|B_0(1) ∩ ℤ| = 3 = (2 * 1 / 1 + 1)^1`. -/
theorem lemma_2_1_counterexample_dim_one :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 1))) (_ : DiscreteTopology L),
      IsZLattice ℝ L ∧
      ¬ (((closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ∩ (L : Set _)).ncard : ℝ) <
          (2 * 1 / ZLattice.minimum L + 1) ^ (0 + 1)) := by
  have hD : DiscreteTopology (stdIntLattice 0) := stdIntLattice_discrete 0
  refine ⟨stdIntLattice 0, hD, stdIntLattice_isZLattice 0, ?_⟩
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ 0
  have hset : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ∩ (stdIntLattice 0 : Set _) =
      {-e, 0, e} := by
    ext x
    simp only [mem_inter_iff, mem_closedBall, dist_zero_right, SetLike.mem_coe,
      stdIntLattice_mem_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hnorm, hint⟩
      obtain ⟨z, hz⟩ := hint 0
      have hle : |x 0| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
      have habs : |(z : ℝ)| ≤ 1 := by linarith [hz ▸ hle]
      have hz_cases : z = -1 ∨ z = 0 ∨ z = 1 := by
        have hnat : z.natAbs ≤ 1 := by
          have hcast : ((z.natAbs : ℕ) : ℝ) ≤ 1 := by
            rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
            exact habs
          exact_mod_cast hcast
        omega
      rcases hz_cases with rfl | rfl | rfl
      · left; ext i; fin_cases i; simp [e, EuclideanSpace.basisFun_apply, hz]
      · right; left; ext i; fin_cases i; simp [hz]
      · right; right; ext i; fin_cases i; simp [e, EuclideanSpace.basisFun_apply, hz]
    · rintro (rfl | rfl | rfl)
      · refine ⟨?_, fun i => ⟨-1, ?_⟩⟩
        · simp [e, EuclideanSpace.basisFun_apply]
        · fin_cases i; simp [e, EuclideanSpace.basisFun_apply]
      · refine ⟨by simp, fun i => ⟨0, by simp⟩⟩
      · refine ⟨?_, fun i => ⟨1, ?_⟩⟩
        · simp [e, EuclideanSpace.basisFun_apply]
        · fin_cases i; simp [e, EuclideanSpace.basisFun_apply]
  have hne1 : (-e : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
    intro h
    have := congrFun (congrArg (fun x => x.ofLp) h) 0
    simp [e, EuclideanSpace.basisFun_apply] at this
  have hne2 : (-e : EuclideanSpace ℝ (Fin 1)) ≠ e := by
    intro h
    have := congrFun (congrArg (fun x => x.ofLp) h) 0
    simp [e, EuclideanSpace.basisFun_apply] at this
    linarith
  have hne3 : (0 : EuclideanSpace ℝ (Fin 1)) ≠ e := by
    intro h
    have := congrFun (congrArg (fun x => x.ofLp) h) 0
    simp [e, EuclideanSpace.basisFun_apply] at this
  rw [hset, Set.ncard_insert_of_notMem (by simp [hne1, hne2]),
    Set.ncard_insert_of_notMem (by simp [hne3]), Set.ncard_singleton, stdIntLattice_minimum 0]
  norm_num

end Papers.arxiv_2307_03979
