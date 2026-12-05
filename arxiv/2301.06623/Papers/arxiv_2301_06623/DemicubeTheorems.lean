module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Universal minima of
   potentials of certain spherical designs contained in the fewest parallel hyperplanes",
   arXiv:2301.06623, https://arxiv.org/abs/2301.06623. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06623.Demicube

import Papers.arxiv_2301_06623.DelsarteTheorems

/-!
# Universal Minima of the $d$-Demicube (`Lemma \ref{3design}`–`Theorem \ref{demicube}`)

Formalizes the main theorems of §3 (`main.tex` lines 351–446) of Sergiy Borodachov's paper
*"Universal minima of potentials of certain spherical designs contained in the fewest parallel
hyperplanes"* (`arXiv:2301.06623`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2301.06623».lemma_3design`: `Lemma \ref{3design}` characterizing $3$-design
  subsets of $U_d$ ($d \ge 3$).
* `Papers.«arxiv-2301.06623».lemma_2stiff`: `Lemma \ref{2stiff}`, proving that
  $\overline{\omega}^d$ is $2$-stiff for $d \ge 4$.
* `Papers.«arxiv-2301.06623».isMStiff_demicubeConfig_two`: the $2$-demicube is $1$-stiff.
* `Papers.«arxiv-2301.06623».lemma_dual`: `Lemma \ref{dual}`, proving
  $\mathcal{D}_2(\overline{\omega}^d) = \omega_{2d}^\ast$ for $d \ge 5$, and the strict
  double-dual inclusion `range_demicubeConfig_ssubset_doubleDual`.
* `Papers.«arxiv-2301.06623».theorem_demicube`: `Theorem \ref{demicube}`, characterizing
  universal minima of the $d$-demicube for $d \ge 5$.

## Source correspondence & errata

* `main.tex` lines 351–446. Source discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_06623

open Finset Metric Polynomial Quadrature Set
open scoped RealInnerProductSpace

private abbrev VecD (d : ℕ) := EuclideanSpace ℝ (Fin ((d - 1) + 1))

private theorem inv_sqrt_pos {d : ℕ} (hd : 1 ≤ d) : (0 : ℝ) < 1 / Real.sqrt d :=
  div_pos one_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))

private theorem unitSphere_sum_sq_eq_one {d : ℕ} (x : UnitSphere (d - 1)) :
    ∑ i : Fin ((d - 1) + 1), (x : VecD d) i ^ 2 = 1 := by
  have h : ‖(x : VecD d)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at h; simpa [Real.norm_eq_abs, sq_abs] using h

private theorem exists_coord_ne_zero {d : ℕ} (x : UnitSphere (d - 1)) :
    ∃ i : Fin ((d - 1) + 1), (x : VecD d) i ≠ 0 := by
  by_contra! hall; have hsum := unitSphere_sum_sq_eq_one x
  simp [hall] at hsum

private theorem inner_single_one_left {d : ℕ} (i : Fin ((d - 1) + 1)) (v : VecD d) :
    ⟪EuclideanSpace.single i (1 : ℝ), v⟫ = v i := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]

private theorem single_inner_single {d : ℕ} (p q : Fin ((d - 1) + 1)) :
    ⟪(EuclideanSpace.single p (1 : ℝ) : VecD d), EuclideanSpace.single q (1 : ℝ)⟫ =
      if p = q then 1 else 0 := by rw [inner_single_one_left, PiLp.single_apply]

private theorem sign_mul_decide_neg (v : ℝ) :
    (if decide (v < 0) then -(1 : ℝ) else 1) * v = |v| := by
  by_cases h : v < 0 <;> simp [h, abs_of_neg, abs_of_nonneg, not_lt.mp]

private theorem sign_mul_not_decide_neg (v : ℝ) :
    (if !decide (v < 0) then -(1 : ℝ) else 1) * v = -|v| := by
  by_cases h : v < 0 <;> simp [h, abs_of_neg, abs_of_nonneg, not_lt.mp]

private theorem mul_sign_inv_sqrt (v : ℝ) (d : ℕ) (b : Bool) :
    v * (if b then -(1 / Real.sqrt d) else 1 / Real.sqrt d) =
      ((if b then -(1 : ℝ) else 1) * v) / Real.sqrt d := by cases b <;> simp [div_eq_mul_inv]

private theorem encard_le_two_of_subset_pair {S : Set ℝ} {a b : ℝ} (h : S ⊆ {a, b}) :
    S.encard ≤ 2 :=
  (Set.encard_le_encard h).trans
    ((Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; norm_num))

private theorem encard_ge_three_of_lt {α : Type*} [LinearOrder α] {S : Set α} {a b c : α}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a < b) (hbc : b < c) : ¬ S.encard ≤ 2 := by
  intro hle
  have hsub : ({a, b, c} : Set α) ⊆ S := by rintro t (rfl | rfl | rfl) <;> assumption
  have hnot : a ∉ ({b, c} : Set α) := by
    rintro (h | h); { exact hab.ne h }; { exact (hab.trans hbc).ne h }
  have h3 : ({a, b, c} : Set α).encard = 3 := by
    rw [Set.encard_insert_of_notMem hnot, Set.encard_pair hbc.ne]; norm_num
  have := h3 ▸ (Set.encard_le_encard hsub).trans hle; norm_num at this

private theorem card_le_card_sdiff_add_card {α : Type*} [DecidableEq α] (s t : Finset α) :
    s.card ≤ (s \ t).card + t.card := by
  have := Finset.card_sdiff_add_card_inter s t
  have := Finset.card_le_card (Finset.inter_subset_right : s ∩ t ⊆ t); omega

/-! ### 1. Characterization of $3$-Design Subsets of $U_d$ (`Lemma \ref{3design}`) -/

private noncomputable def coordSum1 {d N : ℕ} (ω : Fin N → UnitSphere (d - 1))
    (i : Fin ((d - 1) + 1)) : ℝ :=
  ∑ j : Fin N, (ω j : VecD d) i

private noncomputable def coordSum2 {d N : ℕ} (ω : Fin N → UnitSphere (d - 1))
    (i l : Fin ((d - 1) + 1)) : ℝ :=
  ∑ j : Fin N, (ω j : VecD d) i * (ω j : VecD d) l

private noncomputable def coordSum3 {d N : ℕ} (ω : Fin N → UnitSphere (d - 1))
    (i l k : Fin ((d - 1) + 1)) : ℝ :=
  ∑ j : Fin N, (ω j : VecD d) i * (ω j : VecD d) l * (ω j : VecD d) k

private theorem coordSum2_diag {d N : ℕ} (hd : 1 ≤ d) {ω : Fin N → UnitSphere (d - 1)}
    (hω : Set.range ω ⊆ cubeSet d) (i : Fin ((d - 1) + 1)) :
    coordSum2 ω i i = (N : ℝ) / (d : ℝ) := by
  dsimp only [coordSum2]
  have hsq : ∀ j : Fin N, (ω j : VecD d) i * (ω j : VecD d) i = (d : ℝ)⁻¹ := fun j ↦ by
    rw [← sq]; exact (mem_cubeSet_iff_sq hd (ω j)).mp (hω ⟨j, rfl⟩) i
  simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    div_eq_mul_inv]

private theorem coordSum3_eq_of_eq_left {d N : ℕ} (hd : 1 ≤ d) {ω : Fin N → UnitSphere (d - 1)}
    (hω : Set.range ω ⊆ cubeSet d) (i k : Fin ((d - 1) + 1)) :
    coordSum3 ω i i k = (d : ℝ)⁻¹ * coordSum1 ω k := by
  dsimp only [coordSum3, coordSum1]; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sq, (mem_cubeSet_iff_sq hd (ω j)).mp (hω ⟨j, rfl⟩) i]

private theorem coordSum3_eq_of_eq_mid {d N : ℕ} (hd : 1 ≤ d) {ω : Fin N → UnitSphere (d - 1)}
    (hω : Set.range ω ⊆ cubeSet d) (i l : Fin ((d - 1) + 1)) :
    coordSum3 ω i l i = (d : ℝ)⁻¹ * coordSum1 ω l := by
  have hcomm : coordSum3 ω i l i = coordSum3 ω i i l := Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcomm, coordSum3_eq_of_eq_left hd hω]

private theorem coordSum3_eq_of_eq_right {d N : ℕ} (hd : 1 ≤ d) {ω : Fin N → UnitSphere (d - 1)}
    (hω : Set.range ω ⊆ cubeSet d) (i l : Fin ((d - 1) + 1)) :
    coordSum3 ω i l l = (d : ℝ)⁻¹ * coordSum1 ω i := by
  have hcomm : coordSum3 ω i l l = coordSum3 ω l l i := Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcomm, coordSum3_eq_of_eq_left hd hω]

private theorem sum_inner_eq_coordSum1 {d N : ℕ} (ω : Fin N → UnitSphere (d - 1))
    (x : UnitSphere (d - 1)) :
    ∑ j : Fin N, ⟪(x : VecD d), (ω j : VecD d)⟫ =
      ∑ i : Fin ((d - 1) + 1), coordSum1 ω i * (x : VecD d) i := by
  simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [coordSum1]; rw [Finset.sum_mul]

private theorem sum_inner_sq_eq_coordSum2 {d N : ℕ} (hd : 1 ≤ d) {ω : Fin N → UnitSphere (d - 1)}
    (hω : Set.range ω ⊆ cubeSet d) (x : UnitSphere (d - 1)) :
    ∑ j : Fin N, ⟪(x : VecD d), (ω j : VecD d)⟫ ^ 2 =
      (N : ℝ) / (d : ℝ) +
        ∑ i : Fin ((d - 1) + 1), ∑ l : Fin ((d - 1) + 1),
          if i = l then 0 else coordSum2 ω i l * (x : VecD d) i * (x : VecD d) l := by
  have hsq : ∀ j : Fin N, ⟪(x : VecD d), (ω j : VecD d)⟫ ^ 2 =
      ∑ i : Fin ((d - 1) + 1), ∑ l : Fin ((d - 1) + 1),
        ((ω j : VecD d) i * (ω j : VecD d) l) * (x : VecD d) i * (x : VecD d) l := fun j ↦ by
    rw [sq, PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have h1 : ∑ j : Fin N, ⟪(x : VecD d), (ω j : VecD d)⟫ ^ 2 =
      ∑ i : Fin ((d - 1) + 1), ∑ l : Fin ((d - 1) + 1),
        coordSum2 ω i l * (x : VecD d) i * (x : VecD d) l := by
    simp_rw [hsq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [coordSum2]; simp_rw [Finset.sum_mul]
  rw [h1]
  have hsplit : ∀ i : Fin ((d - 1) + 1),
      ∑ l : Fin ((d - 1) + 1), coordSum2 ω i l * (x : VecD d) i * (x : VecD d) l =
        coordSum2 ω i i * (x : VecD d) i ^ 2 +
          ∑ l : Fin ((d - 1) + 1),
            if i = l then 0 else coordSum2 ω i l * (x : VecD d) i * (x : VecD d) l := fun i ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun l ↦ if i = l then 0 else
        coordSum2 ω i l * (x : VecD d) i * (x : VecD d) l) (Finset.mem_univ i)]
    simp only [ite_true, zero_add]
    rw [show coordSum2 ω i i * (x : VecD d) i * (x : VecD d) i =
      coordSum2 ω i i * (x : VecD d) i ^ 2 by ring]
    congr 1; refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.mem_erase.mp hl).1]
  simp_rw [hsplit, Finset.sum_add_distrib, coordSum2_diag hd hω, ← Finset.mul_sum,
    unitSphere_sum_sq_eq_one, mul_one]

private theorem sum_inner_cube_eq_coordSum3 {d N : ℕ} (ω : Fin N → UnitSphere (d - 1))
    (x : UnitSphere (d - 1)) :
    ∑ j : Fin N, ⟪(x : VecD d), (ω j : VecD d)⟫ ^ 3 =
      ∑ i : Fin ((d - 1) + 1), ∑ l : Fin ((d - 1) + 1), ∑ k : Fin ((d - 1) + 1),
        coordSum3 ω i l k * (x : VecD d) i * (x : VecD d) l * (x : VecD d) k := by
  have hcb : ∀ j : Fin N, ⟪(x : VecD d), (ω j : VecD d)⟫ ^ 3 =
      ∑ i : Fin ((d - 1) + 1), ∑ l : Fin ((d - 1) + 1), ∑ k : Fin ((d - 1) + 1),
        ((ω j : VecD d) i * (ω j : VecD d) l * (ω j : VecD d) k) *
          (x : VecD d) i * (x : VecD d) l * (x : VecD d) k := fun j ↦ by
    rw [pow_three, PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hcb]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [coordSum3]; simp_rw [Finset.sum_mul]

private noncomputable def basisSphere {d : ℕ} (i : Fin ((d - 1) + 1)) : UnitSphere (d - 1) :=
  ⟨EuclideanSpace.single i 1, by simp⟩

private noncomputable def pairSphere {d : ℕ} {l n : Fin ((d - 1) + 1)} (hln : l ≠ n)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) : UnitSphere (d - 1) :=
  ⟨(1 / Real.sqrt 2) • (EuclideanSpace.single l 1 + sgn • EuclideanSpace.single n 1), by
    rw [mem_sphere_zero_iff_norm]
    set v : VecD d :=
      (1 / Real.sqrt 2) • (EuclideanSpace.single l 1 + sgn • EuclideanSpace.single n 1)
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]; dsimp only [v]
      have h2 : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        RCLike.conj_to_real, single_inner_single, ite_true, hln, hln.symm, ite_false]
      nlinarith
    nlinarith [norm_nonneg v]⟩

private noncomputable def tripleSphere {d : ℕ} {l n m : Fin ((d - 1) + 1)}
    (hln : l ≠ n) (hlm : l ≠ m) (hnm : n ≠ m) : UnitSphere (d - 1) :=
  ⟨(1 / Real.sqrt 3) •
      (EuclideanSpace.single l 1 + EuclideanSpace.single n 1 + EuclideanSpace.single m 1), by
    rw [mem_sphere_zero_iff_norm]
    set v : VecD d := (1 / Real.sqrt 3) •
      (EuclideanSpace.single l 1 + EuclideanSpace.single n 1 + EuclideanSpace.single m 1)
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]; dsimp only [v]
      have h3 : (1 / Real.sqrt 3 : ℝ) ^ 2 = 1 / 3 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        RCLike.conj_to_real, single_inner_single, ite_true, hln, hlm, hnm,
        hln.symm, hlm.symm, hnm.symm, ite_false]
      nlinarith
    nlinarith [norm_nonneg v]⟩

private theorem sum_prod_cube_eq {d N : ℕ} (hd : 1 ≤ d) {ω : Fin N → UnitSphere (d - 1)}
    (hω : Set.range ω ⊆ cubeSet d) (I : Finset (Fin ((d - 1) + 1))) :
    ∑ j : Fin N, ∏ i ∈ I, (ω j : VecD d) i =
      (1 / Real.sqrt d) ^ I.card *
        (((Finset.univ.filter (fun j : Fin N ↦
          Even (I.filter (fun i ↦ (ω j : VecD d) i < 0)).card)).card : ℝ) -
        ((Finset.univ.filter (fun j : Fin N ↦
          Odd (I.filter (fun i ↦ (ω j : VecD d) i < 0)).card)).card : ℝ)) := by
  have hpos := inv_sqrt_pos hd
  have hcoord : ∀ j : Fin N, ∀ i : Fin ((d - 1) + 1), (ω j : VecD d) i =
      (if (ω j : VecD d) i < 0 then (-1 : ℝ) else 1) * (1 / Real.sqrt d) := fun j i ↦ by
    rcases (mem_cubeSet_iff d (ω j)).mp (hω ⟨j, rfl⟩) i with h | h <;> rw [h]
    · rw [ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr hpos.le)), one_mul]
    · rw [ite_eq_left_iff.mpr (fun hge ↦ absurd (neg_lt_zero.mpr hpos) hge), neg_one_mul]
  have hterm : ∀ j : Fin N, ∏ i ∈ I, (ω j : VecD d) i =
      (-1 : ℝ) ^ (I.filter (fun i ↦ (ω j : VecD d) i < 0)).card *
        (1 / Real.sqrt d) ^ I.card := fun j ↦ by
    calc ∏ i ∈ I, (ω j : VecD d) i
        = ∏ i ∈ I, ((if (ω j : VecD d) i < 0 then (-1 : ℝ) else 1) * (1 / Real.sqrt d)) :=
          Finset.prod_congr rfl fun i _ ↦ hcoord j i
      _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite,
            Finset.prod_const, Finset.prod_const_one, mul_one]
  simp_rw [hterm, ← Finset.sum_mul, mul_comm _ ((1 / Real.sqrt d) ^ I.card)]; congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
    (fun j ↦ Even (I.filter (fun i ↦ (ω j : VecD d) i < 0)).card)]
  have heven : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦
        Even (I.filter (fun i ↦ (ω j : VecD d) i < 0)).card),
      (-1 : ℝ) ^ (I.filter (fun i ↦ (ω j : VecD d) i < 0)).card =
      ((Finset.univ.filter (fun j : Fin N ↦
        Even (I.filter (fun i ↦ (ω j : VecD d) i < 0)).card)).card : ℝ) := by
    rw [Finset.sum_congr rfl (fun j hj ↦ (Finset.mem_filter.mp hj).2.neg_one_pow),
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hodd : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦
        ¬ Even (I.filter (fun i ↦ (ω j : VecD d) i < 0)).card),
      (-1 : ℝ) ^ (I.filter (fun i ↦ (ω j : VecD d) i < 0)).card =
      -((Finset.univ.filter (fun j : Fin N ↦
        Odd (I.filter (fun i ↦ (ω j : VecD d) i < 0)).card)).card : ℝ) := by
    rw [Finset.sum_congr rfl (fun j hj ↦
        (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hj).2).neg_one_pow),
      Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    simp_rw [Nat.not_even_iff_odd]
  rw [heven, hodd, sub_eq_add_neg]

/-- **`Lemma \ref{3design}` (`main.tex` lines 355–405)**: a nonempty subset `ω` of `U_d`
(`3 ≤ d`) is a spherical `3`-design iff `N` is even and for every set `I` of `1`, `2`, or `3`
coordinates, half of the points of `ω` have an even number of negative coordinates in `I` and
half have an odd number. -/
theorem lemma_3design {d N : ℕ} (hd : 3 ≤ d) (hN : 1 ≤ N)
    (ω : Fin N → UnitSphere (d - 1))
    (hω_sub : Set.range ω ⊆ cubeSet d) :
    IsSphericalDesign (d - 1) 3 ω ↔
      Even N ∧
        ∀ I : Finset (Fin ((d - 1) + 1)), I.card ∈ ({1, 2, 3} : Finset ℕ) →
          (Finset.univ.filter (fun j : Fin N ↦
            Even (I.filter (fun i ↦
              (ω j : EuclideanSpace ℝ (Fin ((d - 1) + 1))) i < 0)).card)).card =
          (Finset.univ.filter (fun j : Fin N ↦
            Odd (I.filter (fun i ↦
              (ω j : EuclideanSpace ℝ (Fin ((d - 1) + 1))) i < 0)).card)).card := by
  have hd1 : 1 ≤ d := by omega
  have h_eq_sums :
      IsSphericalDesign (d - 1) 3 ω ↔
        (∀ i : Fin ((d - 1) + 1), coordSum1 ω i = 0) ∧
        (∀ i l : Fin ((d - 1) + 1), i ≠ l → coordSum2 ω i l = 0) ∧
        (∀ i l k : Fin ((d - 1) + 1), i ≠ l → i ≠ k → l ≠ k → coordSum3 ω i l k = 0) := by
    rw [theorem_cd_i_iff_iv (by omega) hN ω]
    constructor
    · intro hconst
      have hS1 : ∀ i : Fin ((d - 1) + 1), coordSum1 ω i = 0 := fun i ↦ by
        obtain ⟨C, hC⟩ := hconst Polynomial.X (by simp)
        have hp := hC (basisSphere i); have hn := hC (-basisSphere i)
        simp only [Polynomial.eval_X, basisSphere, coe_neg_sphere, inner_neg_left,
          inner_single_one_left] at hp hn
        have h1 : ∑ j : Fin N, (ω j : VecD d) i = coordSum1 ω i := rfl
        have h2 : ∑ j : Fin N, -(ω j : VecD d) i = -coordSum1 ω i := by
          rw [Finset.sum_neg_distrib]; rfl
        rw [h1] at hp; rw [h2] at hn; linarith
      have hS2 : ∀ l n : Fin ((d - 1) + 1), l ≠ n → coordSum2 ω l n = 0 := fun l n hln ↦ by
        obtain ⟨C, hC⟩ := hconst (Polynomial.X ^ 2) (by simp)
        have hp := hC (pairSphere hln 1 (Or.inl rfl))
        have hn := hC (pairSphere hln (-1) (Or.inr rfl))
        have hval : ∀ (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1),
            ∑ j : Fin N, (Polynomial.X ^ 2).eval
                ⟪(pairSphere hln sgn hsgn : VecD d), (ω j : VecD d)⟫ =
              (N : ℝ) / (d : ℝ) + sgn * coordSum2 ω l n := fun sgn hsgn ↦ by
          simp only [Polynomial.eval_pow, Polynomial.eval_X]
          have hpt : ∀ j : Fin N,
              ⟪(pairSphere hln sgn hsgn : VecD d), (ω j : VecD d)⟫ ^ 2 =
                (d : ℝ)⁻¹ + sgn * ((ω j : VecD d) l * (ω j : VecD d) n) := fun j ↦ by
            have hid :
                ⟪(pairSphere hln sgn hsgn : VecD d), (ω j : VecD d)⟫ =
                  (1 / Real.sqrt 2) * ((ω j : VecD d) l + sgn * (ω j : VecD d) n) := by
              simp [pairSphere, inner_smul_left, inner_add_left, inner_single_one_left]; ring
            rw [hid, mul_pow, show (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 by
                rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]]
            have hl2 := (mem_cubeSet_iff_sq hd1 (ω j)).mp (hω_sub ⟨j, rfl⟩) l
            have hn2 := (mem_cubeSet_iff_sq hd1 (ω j)).mp (hω_sub ⟨j, rfl⟩) n
            have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
            nlinarith
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, div_eq_mul_inv]; rfl
        rw [hval 1 (Or.inl rfl)] at hp; rw [hval (-1) (Or.inr rfl)] at hn; linarith
      have hS3 : ∀ l n m : Fin ((d - 1) + 1), l ≠ n → l ≠ m → n ≠ m →
          coordSum3 ω l n m = 0 := fun l n m hln hlm hnm ↦ by
        obtain ⟨C, hC⟩ := hconst (Polynomial.X ^ 3) (by simp)
        have hp := hC (tripleSphere hln hlm hnm); have hn := hC (-tripleSphere hln hlm hnm)
        simp only [Polynomial.eval_pow, Polynomial.eval_X, coe_neg_sphere,
          inner_neg_left] at hp hn
        have hC0 : C = 0 := by
          have hneg :
              ∑ j : Fin N, (-⟪(tripleSphere hln hlm hnm : VecD d), (ω j : VecD d)⟫) ^ 3 =
                -∑ j : Fin N, ⟪(tripleSphere hln hlm hnm : VecD d), (ω j : VecD d)⟫ ^ 3 := by
            simp_rw [show ∀ a : ℝ, (-a) ^ 3 = -(a ^ 3) from fun _ ↦ by ring,
              Finset.sum_neg_distrib]
          rw [hneg, hp] at hn; linarith
        rw [hC0] at hp
        have hsum3 :
            ∑ j : Fin N, ⟪(tripleSphere hln hlm hnm : VecD d), (ω j : VecD d)⟫ ^ 3 =
              (1 / Real.sqrt 3) ^ 3 * (6 * coordSum3 ω l n m) := by
          have hpt : ∀ j : Fin N,
              ⟪(tripleSphere hln hlm hnm : VecD d), (ω j : VecD d)⟫ ^ 3 =
                (1 / Real.sqrt 3) ^ 3 *
                  ((d : ℝ)⁻¹ * (7 * (ω j : VecD d) l + 7 * (ω j : VecD d) n +
                    7 * (ω j : VecD d) m) +
                    6 * ((ω j : VecD d) l * (ω j : VecD d) n * (ω j : VecD d) m)) := fun j ↦ by
            have hid : ⟪(tripleSphere hln hlm hnm : VecD d), (ω j : VecD d)⟫ =
                (1 / Real.sqrt 3) *
                  ((ω j : VecD d) l + (ω j : VecD d) n + (ω j : VecD d) m) := by
              simp [tripleSphere, inner_smul_left, inner_add_left, inner_single_one_left]; ring
            have hl2 := (mem_cubeSet_iff_sq hd1 (ω j)).mp (hω_sub ⟨j, rfl⟩) l
            have hn2 := (mem_cubeSet_iff_sq hd1 (ω j)).mp (hω_sub ⟨j, rfl⟩) n
            have hm2 := (mem_cubeSet_iff_sq hd1 (ω j)).mp (hω_sub ⟨j, rfl⟩) m
            rw [hid, mul_pow]; congr 1
            have hcub :
                ((ω j : VecD d) l + (ω j : VecD d) n + (ω j : VecD d) m) ^ 3 =
                  ((ω j : VecD d) l ^ 2 * ((ω j : VecD d) l + 3 * (ω j : VecD d) n +
                      3 * (ω j : VecD d) m) +
                    (ω j : VecD d) n ^ 2 * ((ω j : VecD d) n + 3 * (ω j : VecD d) l +
                      3 * (ω j : VecD d) m) +
                    (ω j : VecD d) m ^ 2 * ((ω j : VecD d) m + 3 * (ω j : VecD d) l +
                      3 * (ω j : VecD d) n)) +
                    6 * ((ω j : VecD d) l * (ω j : VecD d) n * (ω j : VecD d) m) := by ring
            rw [hcub, hl2, hn2, hm2]; ring
          simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_add_distrib, ← Finset.mul_sum]
          change (1 / Real.sqrt 3) ^ 3 *
            ((d : ℝ)⁻¹ * (7 * coordSum1 ω l + 7 * coordSum1 ω n + 7 * coordSum1 ω m) +
              6 * coordSum3 ω l n m) = _
          rw [hS1 l, hS1 n, hS1 m]; ring
        rw [hsum3] at hp
        have h3ne : (1 / Real.sqrt 3 : ℝ) ^ 3 ≠ 0 :=
          pow_ne_zero 3 (div_ne_zero one_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left h3ne)).resolve_left (by norm_num)
      exact ⟨hS1, hS2, hS3⟩
    · rintro ⟨hS1, hS2, hS3⟩ q hq_deg
      have hS3_all : ∀ i l k : Fin ((d - 1) + 1), coordSum3 ω i l k = 0 := fun i l k ↦ by
        by_cases hil : i = l
        · subst hil; rw [coordSum3_eq_of_eq_left hd1 hω_sub, hS1 k, mul_zero]
        · by_cases hik : i = k
          · subst hik; rw [coordSum3_eq_of_eq_mid hd1 hω_sub, hS1 l, mul_zero]
          · by_cases hlk : l = k
            · subst hlk; rw [coordSum3_eq_of_eq_right hd1 hω_sub, hS1 i, mul_zero]
            · exact hS3 i l k hil hik hlk
      have hc1 : ∀ x : UnitSphere (d - 1), ∑ j : Fin N, ⟪(x : VecD d), (ω j : VecD d)⟫ = 0 :=
        fun x ↦ by
          rw [sum_inner_eq_coordSum1]
          exact Finset.sum_eq_zero fun i _ ↦ by rw [hS1 i, zero_mul]
      have hc2 : ∀ x : UnitSphere (d - 1),
          ∑ j : Fin N, ⟪(x : VecD d), (ω j : VecD d)⟫ ^ 2 = (N : ℝ) / (d : ℝ) := fun x ↦ by
        rw [sum_inner_sq_eq_coordSum2 hd1 hω_sub]
        have hz : ∑ i : Fin ((d - 1) + 1), ∑ l : Fin ((d - 1) + 1),
            (if i = l then 0 else coordSum2 ω i l * (x : VecD d) i * (x : VecD d) l) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun l _ ↦ by
            split_ifs with h
            · rfl
            · rw [hS2 i l h, zero_mul, zero_mul]
        rw [hz, add_zero]
      have hc3 : ∀ x : UnitSphere (d - 1),
          ∑ j : Fin N, ⟪(x : VecD d), (ω j : VecD d)⟫ ^ 3 = 0 := fun x ↦ by
        rw [sum_inner_cube_eq_coordSum3]
        exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun l _ ↦
          Finset.sum_eq_zero fun k _ ↦ by rw [hS3_all i l k, zero_mul, zero_mul, zero_mul]
      refine ⟨q.coeff 0 * (N : ℝ) + q.coeff 2 * ((N : ℝ) / (d : ℝ)), fun x ↦ ?_⟩
      have hq_eq : ∀ t : ℝ, q.eval t =
          q.coeff 0 + q.coeff 1 * t + q.coeff 2 * t ^ 2 + q.coeff 3 * t ^ 3 := fun t ↦ by
        rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hq_deg (by omega) : q.natDegree < 4)]
        simp [Finset.sum_range_succ]
      simp_rw [hq_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hc1 x, hc2 x, hc3 x]; ring
  rw [h_eq_sums]
  have hprod_iff : ∀ I : Finset (Fin ((d - 1) + 1)),
      ∑ j : Fin N, ∏ i ∈ I, (ω j : VecD d) i = 0 ↔
        (Finset.univ.filter (fun j : Fin N ↦
          Even (I.filter (fun i ↦ (ω j : VecD d) i < 0)).card)).card =
        (Finset.univ.filter (fun j : Fin N ↦
          Odd (I.filter (fun i ↦ (ω j : VecD d) i < 0)).card)).card := fun I ↦ by
    rw [sum_prod_cube_eq hd1 hω_sub I, mul_eq_zero,
      or_iff_right (pow_ne_zero I.card (inv_sqrt_pos hd1).ne'), sub_eq_zero]
    exact Nat.cast_inj
  constructor
  · rintro ⟨hS1, hS2, hS3⟩
    have hI : ∀ I : Finset (Fin ((d - 1) + 1)), I.card ∈ ({1, 2, 3} : Finset ℕ) →
        (Finset.univ.filter (fun j : Fin N ↦
          Even (I.filter (fun i ↦ (ω j : VecD d) i < 0)).card)).card =
        (Finset.univ.filter (fun j : Fin N ↦
          Odd (I.filter (fun i ↦ (ω j : VecD d) i < 0)).card)).card := fun I hI ↦ by
      rw [← hprod_iff I]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hI
      rcases hI with h1 | h2 | h3
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        simp only [Finset.prod_singleton]; exact hS1 i
      · obtain ⟨i, l, hil, rfl⟩ := Finset.card_eq_two.mp h2
        simp only [Finset.prod_pair hil]; exact hS2 i l hil
      · obtain ⟨i, l, k, hil, hik, hlk, rfl⟩ := Finset.card_eq_three.mp h3
        have hi_not : i ∉ ({l, k} : Finset (Fin ((d - 1) + 1))) := by simp [hil, hik]
        simp_rw [Finset.prod_insert hi_not, Finset.prod_pair hlk, ← mul_assoc]
        exact hS3 i l k hil hik hlk
    refine ⟨?_, hI⟩
    let I₀ : Finset (Fin ((d - 1) + 1)) := {⟨0, by omega⟩}
    have h0 := hI I₀ (by simp [I₀])
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin N)))
      (p := fun j ↦ Even (I₀.filter (fun i ↦ (ω j : VecD d) i < 0)).card)
    simp_rw [Nat.not_even_iff_odd] at hpart
    rw [Finset.card_univ, Fintype.card_fin, ← h0] at hpart
    exact ⟨(Finset.univ.filter
      (fun j : Fin N ↦ Odd (I₀.filter (fun i ↦ (ω j : VecD d) i < 0)).card)).card, by omega⟩
  · rintro ⟨_, hI⟩
    refine ⟨fun i ↦ ?_, fun i l hil ↦ ?_, fun i l k hil hik hlk ↦ ?_⟩
    · have h0 := (hprod_iff {i}).mpr (hI {i} (by simp))
      simp only [Finset.prod_singleton] at h0; exact h0
    · have h0 := (hprod_iff {i, l}).mpr (hI {i, l} (by simp [Finset.card_pair hil]))
      simp only [Finset.prod_pair hil] at h0; exact h0
    · have hi_not : i ∉ ({l, k} : Finset (Fin ((d - 1) + 1))) := by simp [hil, hik]
      have h0 := (hprod_iff {i, l, k}).mpr (hI {i, l, k} (by
        simp [Finset.card_insert_of_notMem hi_not, Finset.card_pair hlk]))
      simp_rw [Finset.prod_insert hi_not, Finset.prod_pair hlk, ← mul_assoc] at h0
      exact h0

/-! ### 2. `2`-Stiffness of the Demicube (`Lemma \ref{2stiff}`) -/

private noncomputable def flipPairCube {d : ℕ} (hd : 1 ≤ d)
    (a b : Fin ((d - 1) + 1)) (x : UnitSphere (d - 1)) : UnitSphere (d - 1) :=
  cubeVertex d hd fun i ↦ if i = a ∨ i = b then !decide ((x : VecD d) i < 0)
    else decide ((x : VecD d) i < 0)

private theorem flipPairCube_mem_cubeSet {d : ℕ} (hd : 1 ≤ d)
    (a b : Fin ((d - 1) + 1)) (x : UnitSphere (d - 1)) :
    flipPairCube hd a b x ∈ cubeSet d :=
  cubeVertex_mem_cubeSet d hd _

private theorem flipPairCube_apply {d : ℕ} (hd : 1 ≤ d) {a b : Fin ((d - 1) + 1)}
    {x : UnitSphere (d - 1)} (hx : x ∈ cubeSet d) (i : Fin ((d - 1) + 1)) :
    (flipPairCube hd a b x : VecD d) i =
      if i = a ∨ i = b then -(x : VecD d) i else (x : VecD d) i := by
  have hpos := inv_sqrt_pos hd
  dsimp only [flipPairCube]; rw [cubeVertex_apply]
  rcases (mem_cubeSet_iff d x).mp hx i with hi | hi <;> rw [hi]
  · have hf : decide (1 / Real.sqrt d < 0) = false := decide_eq_false (not_lt.mpr hpos.le)
    by_cases hm : i = a ∨ i = b <;>
      simp only [hm, hf, ite_true, ite_false, Bool.not_false, Bool.false_eq_true]
  · have ht : decide (-(1 / Real.sqrt d) < 0) = true := decide_eq_true (by linarith)
    by_cases hm : i = a ∨ i = b <;>
      simp only [hm, ht, ite_true, ite_false, Bool.not_true, Bool.false_eq_true, neg_neg]

private theorem flipPairCube_lt_zero_iff {d : ℕ} (hd : 1 ≤ d)
    {a b : Fin ((d - 1) + 1)} (x : UnitSphere (d - 1)) (i : Fin ((d - 1) + 1)) :
    (flipPairCube hd a b x : VecD d) i < 0 ↔
      if i = a ∨ i = b then ¬ ((x : VecD d) i < 0) else (x : VecD d) i < 0 := by
  dsimp only [flipPairCube]; rw [cubeVertex_lt_zero_iff]; split_ifs <;> simp

private theorem flipPairCube_involutive {d : ℕ} (hd : 1 ≤ d) {a b : Fin ((d - 1) + 1)}
    {x : UnitSphere (d - 1)} (hx : x ∈ cubeSet d) :
    flipPairCube hd a b (flipPairCube hd a b x) = x := by
  apply Subtype.ext; apply PiLp.ext; intro i
  rw [flipPairCube_apply hd (flipPairCube_mem_cubeSet hd a b x) i, flipPairCube_apply hd hx i]
  split_ifs <;> simp

private theorem flipPairCube_even_neg {d : ℕ} (hd : 1 ≤ d) {a b : Fin ((d - 1) + 1)}
    (hab : a ≠ b) {x : UnitSphere (d - 1)}
    (hx_even : Even (Finset.univ.filter (fun i : Fin ((d - 1) + 1) ↦ (x : VecD d) i < 0)).card) :
    Even (Finset.univ.filter (fun i : Fin ((d - 1) + 1) ↦
      (flipPairCube hd a b x : VecD d) i < 0)).card := by
  let p : Fin ((d - 1) + 1) → Prop := fun i ↦ (x : VecD d) i < 0
  let q : Fin ((d - 1) + 1) → Prop := fun i ↦ (flipPairCube hd a b x : VecD d) i < 0
  have hsplit : ∀ r : Fin ((d - 1) + 1) → Prop, ∀ [DecidablePred r],
      (Finset.univ.filter r).card =
        ((Finset.univ.erase a).erase b |>.filter r).card +
          (if r a then 1 else 0) + (if r b then 1 else 0) := fun r _ ↦ by
    simp_rw [Finset.card_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]; ring
  have hrest : ((Finset.univ.erase a).erase b |>.filter q).card =
      ((Finset.univ.erase a).erase b |>.filter p).card := by
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      and_congr_right_iff]
    rintro ⟨hib, hia⟩; dsimp only [q, p]; rw [flipPairCube_lt_zero_iff]; simp [hia, hib]
  rw [hsplit p] at hx_even; rw [hsplit q, hrest]
  have hqa : q a ↔ ¬ p a := by dsimp only [q, p]; rw [flipPairCube_lt_zero_iff]; simp
  have hqb : q b ↔ ¬ p b := by dsimp only [q, p]; rw [flipPairCube_lt_zero_iff]; simp
  by_cases ha : p a <;> by_cases hb : p b <;>
    simp only [ha, hb, hqa, hqb, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hx_even ⊢
  · rw [Nat.even_iff] at hx_even ⊢; omega
  · exact hx_even
  · exact hx_even
  · rw [Nat.even_iff] at hx_even ⊢; omega

private theorem flipPairCube_flips_I_parity {d : ℕ} (hd : 1 ≤ d)
    {I : Finset (Fin ((d - 1) + 1))} {a b : Fin ((d - 1) + 1)}
    (haI : a ∈ I) (hbI : b ∉ I) (x : UnitSphere (d - 1)) :
    Odd (I.filter (fun i ↦ (flipPairCube hd a b x : VecD d) i < 0)).card ↔
      Even (I.filter (fun i ↦ (x : VecD d) i < 0)).card := by
  let p : Fin ((d - 1) + 1) → Prop := fun i ↦ (x : VecD d) i < 0
  let q : Fin ((d - 1) + 1) → Prop := fun i ↦ (flipPairCube hd a b x : VecD d) i < 0
  have hsplit : ∀ r : Fin ((d - 1) + 1) → Prop, ∀ [DecidablePred r],
      (I.filter r).card = ((I.erase a).filter r).card + (if r a then 1 else 0) := fun r _ ↦ by
    simp_rw [Finset.card_filter, ← Finset.add_sum_erase _ _ haI]; ring
  have hrest : ((I.erase a).filter q).card = ((I.erase a).filter p).card := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_erase, and_congr_right_iff]
    rintro ⟨hia, hiI⟩; have hib : i ≠ b := fun h ↦ hbI (h ▸ hiI); dsimp only [q, p]
    rw [flipPairCube_lt_zero_iff]; simp [hia, hib]
  have hqa : q a ↔ ¬ p a := by dsimp only [q, p]; rw [flipPairCube_lt_zero_iff]; simp
  rw [hsplit q, hsplit p, hrest]
  by_cases ha : p a
  · simp only [ha, hqa, not_true_eq_false, ↓reduceIte, add_zero]
    rw [Nat.odd_iff, Nat.even_iff]; omega
  · simp only [ha, hqa, not_false_eq_true, ↓reduceIte, add_zero]
    rw [Nat.odd_add_one, Nat.not_odd_iff_even]

/-- **`Lemma \ref{2stiff}` (`main.tex` lines 408–414)**: for `4 ≤ d`, the $d$-demicube
`demicubeConfig d _` is `2`-stiff on `S^{d-1}`. -/
theorem lemma_2stiff {d : ℕ} (hd : 4 ≤ d) :
    IsMStiff 2 (demicubeConfig d (by omega)) := by
  have hd1 : 1 ≤ d := by omega
  have hdes : IsSphericalDesign (d - 1) 3 (demicubeConfig d hd1) := by
    refine (lemma_3design (by omega) Nat.one_le_two_pow (demicubeConfig d hd1)
      (by rintro y ⟨k, rfl⟩; exact demicubeConfig_mem_cubeSet d hd1 k)).mpr ⟨?_, ?_⟩
    · rw [show (2 : ℕ) ^ (d - 1) = 2 * 2 ^ (d - 2) by
        rw [← pow_succ', show (d - 2) + 1 = d - 1 by omega]]
      exact even_two_mul _
    · intro I hI
      have hI_pos : 1 ≤ I.card := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hI; omega
      have hI_le : I.card ≤ 3 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hI; omega
      obtain ⟨a, haI⟩ := Finset.card_pos.mp hI_pos
      have hcompl_ne : (Finset.univ \ I).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro h0
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h0)
        rw [Finset.card_univ, Fintype.card_fin] at this; omega
      obtain ⟨b, hb⟩ := hcompl_ne
      have hbI : b ∉ I := (Finset.mem_sdiff.mp hb).2
      have hab : a ≠ b := fun h ↦ hbI (h ▸ haI)
      have hflip_range : ∀ k : Fin (2 ^ (d - 1)),
          flipPairCube hd1 a b (demicubeConfig d hd1 k) ∈
            Set.range (demicubeConfig d hd1) := fun k ↦ by
        rw [range_demicubeConfig]
        exact ⟨cubeVertex_mem_cubeSet d hd1 _,
          flipPairCube_even_neg hd1 hab (demicubeConfig_even_neg d hd1 k)⟩
      choose f hf using hflip_range
      have hff : ∀ k : Fin (2 ^ (d - 1)), f (f k) = k := fun k ↦
        demicubeConfig_injective d hd1 (by
          rw [hf, hf]; exact flipPairCube_involutive hd1 (demicubeConfig_mem_cubeSet d hd1 k))
      refine Finset.card_bij (fun k _ ↦ f k) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ heq ↦ ?_)
        (fun k hk ↦ ?_)
      · rw [Finset.mem_filter] at hk ⊢; refine ⟨Finset.mem_univ _, ?_⟩
        simp_rw [hf]; exact (flipPairCube_flips_I_parity hd1 haI hbI _).mpr hk.2
      · rw [← hff k₁, ← hff k₂, heq]
      · refine ⟨f k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hff k⟩
        rw [Finset.mem_filter] at hk; simp_rw [hf]
        rw [← flipPairCube_flips_I_parity hd1 haI hbI]
        rw [flipPairCube_involutive hd1 (demicubeConfig_mem_cubeSet d hd1 k)]
        exact hk.2
  have hdual : (dualConfig 2 (demicubeConfig d hd1)).Nonempty := by
    refine ⟨crossPolytopeConfig d hd1 ⟨0, by omega⟩, ?_⟩
    rw [mem_dualConfig_iff]
    refine encard_le_two_of_subset_pair (a := -(1 / Real.sqrt d)) (b := 1 / Real.sqrt d)
      fun t ht ↦ ?_
    rw [mem_dotSet_iff] at ht; rcases ht with ⟨k, rfl⟩
    rw [real_inner_comm, inner_crossPolytopeConfig_lt hd1 (by dsimp; omega)]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ((mem_cubeSet_iff d _).mp (demicubeConfig_mem_cubeSet d hd1 k) ⟨0, by omega⟩).symm
  exact (isMStiff_iff 2 (demicubeConfig d hd1)).mpr ⟨by omega, by omega, hdes, hdual⟩

/-- For `d = 2`, the `2`-demicube is `1`-stiff (`main.tex` line 351). -/
theorem isMStiff_demicubeConfig_two :
    IsMStiff 1 (demicubeConfig 2 (by omega)) := by
  have hd1 : 1 ≤ 2 := by omega
  have h00 : (demicubeConfig 2 hd1 0 : VecD 2) (Fin.castSucc 0) = 1 / Real.sqrt 2 := by
    rw [demicubeConfig_def, cubeVertex_apply, Fin.lastCases_castSucc]; simp
  have h01 : (demicubeConfig 2 hd1 0 : VecD 2) (Fin.last 1) = 1 / Real.sqrt 2 := by
    rw [demicubeConfig_def, cubeVertex_apply, Fin.lastCases_last]; simp
  have h10 : (demicubeConfig 2 hd1 1 : VecD 2) (Fin.castSucc 0) = -(1 / Real.sqrt 2) := by
    rw [demicubeConfig_def, cubeVertex_apply, Fin.lastCases_castSucc]; simp
  have h11 : (demicubeConfig 2 hd1 1 : VecD 2) (Fin.last 1) = -(1 / Real.sqrt 2) := by
    rw [demicubeConfig_def, cubeVertex_apply, Fin.lastCases_last]; simp
  have hsum0 : ∑ k : Fin (2 ^ (2 - 1)), (demicubeConfig 2 hd1 k : VecD 2) = 0 := by
    rw [show (Finset.univ : Finset (Fin (2 ^ (2 - 1)))) = {0, 1} by decide,
      Finset.sum_pair (by decide)]
    apply PiLp.ext; intro i; fin_cases i
    · change (demicubeConfig 2 hd1 0 : VecD 2) (Fin.castSucc 0) +
        (demicubeConfig 2 hd1 1 : VecD 2) (Fin.castSucc 0) = 0; rw [h00, h10, add_neg_cancel]
    · change (demicubeConfig 2 hd1 0 : VecD 2) (Fin.last 1) +
        (demicubeConfig 2 hd1 1 : VecD 2) (Fin.last 1) = 0; rw [h01, h11, add_neg_cancel]
  have hdes : IsSphericalDesign 1 1 (demicubeConfig 2 hd1) := by
    rw [theorem_cd_i_iff_iv le_rfl (by omega) _]
    intro q hq; refine ⟨2 * q.coeff 0, fun y ↦ ?_⟩
    have hq_eq : ∀ t : ℝ, q.eval t = q.coeff 0 + q.coeff 1 * t := fun t ↦ by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.sum_range_succ,
        Finset.sum_range_one]; simp
    simp_rw [hq_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum, hsum0, inner_zero_right, mul_zero, add_zero]
    push_cast; ring
  have hdual : (dualConfig 1 (demicubeConfig 2 hd1)).Nonempty := by
    let v : VecD 2 := WithLp.toLp 2 ![-(1 / Real.sqrt 2), 1 / Real.sqrt 2]
    let z : UnitSphere 1 := ⟨v, by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [v, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      nlinarith [norm_nonneg v]⟩
    refine ⟨z, ?_⟩; rw [mem_dualConfig_iff]
    have hsub : dotSet (demicubeConfig 2 hd1) z ⊆ {(0 : ℝ)} := by
      rintro t ht; rw [mem_dotSet_iff] at ht; rcases ht with ⟨k, rfl⟩
      rw [Set.mem_singleton_iff, PiLp.inner_apply, Fin.sum_univ_two]
      have hv0 : v (Fin.castSucc 0) = -(1 / Real.sqrt 2) := rfl
      have hv1 : v (Fin.last 1) = 1 / Real.sqrt 2 := rfl
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl <;>
        change (demicubeConfig 2 hd1 _ : VecD 2) (Fin.castSucc 0) * v (Fin.castSucc 0) +
          (demicubeConfig 2 hd1 _ : VecD 2) (Fin.last 1) * v (Fin.last 1) = 0
      · rw [h00, h01, hv0, hv1]; ring
      · rw [h10, h11, hv0, hv1]; ring
    exact (Set.encard_le_encard hsub).trans (by simp)
  exact (isMStiff_iff 1 (demicubeConfig 2 hd1)).mpr ⟨le_rfl, le_rfl, hdes, hdual⟩

/-! ### 3. Dual of the Demicube (`Lemma \ref{dual}`) and `Theorem \ref{demicube}` -/

private theorem dot_demicube_card_ge_three_of_three_nz {d : ℕ} (hd : 5 ≤ d)
    {x : UnitSphere (d - 1)}
    (h3 : 3 ≤ (Finset.univ.filter (fun i : Fin ((d - 1) + 1) ↦ (x : VecD d) i ≠ 0)).card) :
    ¬ (dotSet (demicubeConfig d (by omega)) x).encard ≤ 2 := by
  have hd1 : 1 ≤ d := by omega
  let S_nz := Finset.univ.filter (fun i : Fin ((d - 1) + 1) ↦ (x : VecD d) i ≠ 0)
  let S_neg := Finset.univ.filter (fun i : Fin ((d - 1) + 1) ↦ (x : VecD d) i < 0)
  have hex_b : ∃ B : Finset (Fin ((d - 1) + 1)), B.card ≤ 1 ∧
      Even (Finset.univ.filter (fun i : Fin ((d - 1) + 1) ↦
        (decide ((x : VecD d) i < 0) && decide (i ∉ B)) = true)).card := by
    by_cases hodd : Odd S_neg.card
    · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0] at hodd; exact Nat.not_odd_zero hodd)
      refine ⟨{i₀}, by simp, ?_⟩
      have heq : Finset.univ.filter (fun i : Fin ((d - 1) + 1) ↦
            (decide ((x : VecD d) i < 0) && decide (i ∉ ({i₀} : Finset _))) = true) =
          S_neg.erase i₀ := by ext i; simp [S_neg, and_comm]
      rw [heq, Finset.card_erase_of_mem hi₀]
      rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
    · refine ⟨∅, by simp, ?_⟩
      have heq : Finset.univ.filter (fun i : Fin ((d - 1) + 1) ↦
            (decide ((x : VecD d) i < 0) && decide (i ∉ (∅ : Finset _))) = true) = S_neg := by
        ext i; simp [S_neg]
      rw [heq]; exact Nat.not_odd_iff_even.mp hodd
  obtain ⟨B, hB_card, hs₀_even⟩ := hex_b
  let s₀ : Fin ((d - 1) + 1) → Bool := fun i ↦ decide ((x : VecD d) i < 0) && decide (i ∉ B)
  let z₀ := cubeVertex d hd1 s₀
  have hz₀_mem : z₀ ∈ Set.range (demicubeConfig d hd1) := by
    rw [range_demicubeConfig]; refine ⟨cubeVertex_mem_cubeSet d hd1 s₀, ?_⟩
    simp only [z₀, cubeVertex_lt_zero_iff]; exact hs₀_even
  have hnonneg_out : ∀ i : Fin ((d - 1) + 1), i ∉ B → 0 ≤ (x : VecD d) i * (z₀ : VecD d) i :=
    fun i hi ↦ by
      rw [cubeVertex_apply]
      by_cases hneg : (x : VecD d) i < 0
      · simp only [s₀, hneg, decide_true, decide_eq_true hi, Bool.and_self, ite_true]
        exact mul_nonneg_of_nonpos_of_nonpos hneg.le (neg_nonpos.mpr (inv_sqrt_pos hd1).le)
      · simp only [s₀, hneg, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
        exact mul_nonneg (not_lt.mp hneg) (inv_sqrt_pos hd1).le
  have hpos_nz : ∀ i ∈ S_nz \ B, 0 < (x : VecD d) i * (z₀ : VecD d) i := fun i hi ↦ by
    rw [Finset.mem_sdiff] at hi
    have hxi : (x : VecD d) i ≠ 0 := (Finset.mem_filter.mp hi.1).2
    have hz_ne : (z₀ : VecD d) i ≠ 0 := by
      rw [cubeVertex_apply]
      cases s₀ i
      · exact (inv_sqrt_pos hd1).ne'
      · exact neg_ne_zero.mpr (inv_sqrt_pos hd1).ne'
    exact lt_of_le_of_ne (hnonneg_out i hi.2) (Ne.symm (mul_ne_zero hxi hz_ne))
  have hsdiff_two : 2 ≤ (S_nz \ B).card := by
    have hSnz : 3 ≤ S_nz.card := h3
    have := card_le_card_sdiff_add_card S_nz B; omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hi₁₂⟩ :=
    Finset.one_lt_card.mp (lt_of_lt_of_le (by norm_num) hsdiff_two)
  let R := (((Finset.univ \ B).erase i₁).erase i₂)
  have hR_two : 2 ≤ R.card := by
    have h1 : (Finset.univ \ B).card ≥ d - 1 := by
      have := card_le_card_sdiff_add_card (Finset.univ : Finset (Fin ((d - 1) + 1))) B
      rw [Finset.card_univ, Fintype.card_fin] at this; omega
    have hi₁_mem : i₁ ∈ Finset.univ \ B :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₁, (Finset.mem_sdiff.mp hi₁).2⟩
    have hi₂_mem : i₂ ∈ (Finset.univ \ B).erase i₁ := Finset.mem_erase.mpr
      ⟨hi₁₂.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₂, (Finset.mem_sdiff.mp hi₂).2⟩⟩
    rw [Finset.card_erase_of_mem hi₂_mem, Finset.card_erase_of_mem hi₁_mem]; omega
  obtain ⟨j₁, hj₁, j₂, hj₂, hj₁₂⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by norm_num) hR_two)
  have hj₁_prop : j₁ ∉ B ∧ j₁ ≠ i₁ ∧ j₁ ≠ i₂ := by
    have h1 := Finset.mem_erase.mp hj₁; have h2 := Finset.mem_erase.mp h1.2
    exact ⟨(Finset.mem_sdiff.mp h2.2).2, h2.1, h1.1⟩
  have hj₂_prop : j₂ ∉ B ∧ j₂ ≠ i₁ ∧ j₂ ≠ i₂ := by
    have h1 := Finset.mem_erase.mp hj₂; have h2 := Finset.mem_erase.mp h1.2
    exact ⟨(Finset.mem_sdiff.mp h2.2).2, h2.1, h1.1⟩
  let z₁ := flipPairCube hd1 i₁ j₁ z₀
  let z₂ := flipPairCube hd1 i₂ j₂ z₁
  have hz₁_mem : z₁ ∈ Set.range (demicubeConfig d hd1) := by
    rw [range_demicubeConfig]
    exact ⟨cubeVertex_mem_cubeSet d hd1 _,
      flipPairCube_even_neg hd1 hj₁_prop.2.1.symm
        (by simp only [z₀, cubeVertex_lt_zero_iff]; exact hs₀_even)⟩
  have hz₂_mem : z₂ ∈ Set.range (demicubeConfig d hd1) := by
    rw [range_demicubeConfig]
    exact ⟨cubeVertex_mem_cubeSet d hd1 _,
      flipPairCube_even_neg hd1 hj₂_prop.2.2.symm ((range_demicubeConfig d hd1 ▸ hz₁_mem).2)⟩
  have hflip_inner : ∀ {a b : Fin ((d - 1) + 1)} (hab : a ≠ b) {z : UnitSphere (d - 1)},
      z ∈ cubeSet d →
      ⟪(x : VecD d), (flipPairCube hd1 a b z : VecD d)⟫ =
        ⟪(x : VecD d), (z : VecD d)⟫ -
          2 * ((x : VecD d) a * (z : VecD d) a + (x : VecD d) b * (z : VecD d) b) := by
    intro a b hab z hz
    have hsplit : ∀ f : Fin ((d - 1) + 1) → ℝ,
        ∑ m, f m = f a + (f b + ∑ m ∈ (Finset.univ.erase a).erase b, f m) := fun f ↦ by
      rw [← Finset.add_sum_erase _ f (Finset.mem_univ a),
        ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm _ ((x : VecD d) _),
      flipPairCube_apply hd1 hz, hsplit]
    have hrest : ∑ m ∈ (Finset.univ.erase a).erase b,
        (x : VecD d) m * (if m = a ∨ m = b then -(z : VecD d) m else (z : VecD d) m) =
        ∑ m ∈ (Finset.univ.erase a).erase b, (x : VecD d) m * (z : VecD d) m :=
      Finset.sum_congr rfl fun m hm ↦ by
        have hmb := (Finset.mem_erase.mp hm).1
        have hma := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
        simp [hma, hmb]
    rw [hrest]; simp [hab.symm]; ring
  have hz₀_cube : z₀ ∈ cubeSet d := cubeVertex_mem_cubeSet d hd1 s₀
  have hz₁_cube : z₁ ∈ cubeSet d := cubeVertex_mem_cubeSet d hd1 _
  have h1_lt : ⟪(x : VecD d), (z₁ : VecD d)⟫ < ⟪(x : VecD d), (z₀ : VecD d)⟫ := by
    rw [hflip_inner hj₁_prop.2.1.symm hz₀_cube]
    linarith [hpos_nz i₁ hi₁, hnonneg_out j₁ hj₁_prop.1]
  have hz₁_i₂ : (z₁ : VecD d) i₂ = (z₀ : VecD d) i₂ := by
    dsimp only [z₁]; rw [flipPairCube_apply hd1 hz₀_cube]; simp [hi₁₂.symm, hj₁_prop.2.2.symm]
  have hz₁_j₂ : (z₁ : VecD d) j₂ = (z₀ : VecD d) j₂ := by
    dsimp only [z₁]; rw [flipPairCube_apply hd1 hz₀_cube]; simp [hj₂_prop.2.1, hj₁₂.symm]
  have h2_lt : ⟪(x : VecD d), (z₂ : VecD d)⟫ < ⟪(x : VecD d), (z₁ : VecD d)⟫ := by
    rw [hflip_inner hj₂_prop.2.2.symm hz₁_cube, hz₁_i₂, hz₁_j₂]
    linarith [hpos_nz i₂ hi₂, hnonneg_out j₂ hj₂_prop.1]
  have hm₀ : ⟪(x : VecD d), (z₀ : VecD d)⟫ ∈ dotSet (demicubeConfig d hd1) x := by
    rcases hz₀_mem with ⟨k, hk⟩; exact (mem_dotSet_iff _ _ _).mpr ⟨k, by rw [hk]⟩
  have hm₁ : ⟪(x : VecD d), (z₁ : VecD d)⟫ ∈ dotSet (demicubeConfig d hd1) x := by
    rcases hz₁_mem with ⟨k, hk⟩; exact (mem_dotSet_iff _ _ _).mpr ⟨k, by rw [hk]⟩
  have hm₂ : ⟪(x : VecD d), (z₂ : VecD d)⟫ ∈ dotSet (demicubeConfig d hd1) x := by
    rcases hz₂_mem with ⟨k, hk⟩; exact (mem_dotSet_iff _ _ _).mpr ⟨k, by rw [hk]⟩
  exact encard_ge_three_of_lt hm₂ hm₁ hm₀ h2_lt h1_lt

private theorem dot_demicube_card_ge_three_of_two_nz {d : ℕ} (hd : 5 ≤ d)
    {x : UnitSphere (d - 1)}
    (h2 : (Finset.univ.filter (fun i : Fin ((d - 1) + 1) ↦ (x : VecD d) i ≠ 0)).card = 2) :
    ¬ (dotSet (demicubeConfig d (by omega)) x).encard ≤ 2 := by
  have hd1 : 1 ≤ d := by omega
  let S_nz := Finset.univ.filter (fun i : Fin ((d - 1) + 1) ↦ (x : VecD d) i ≠ 0)
  obtain ⟨l, n, hln, hSnz⟩ := Finset.card_eq_two.mp h2
  have hl_mem : l ∈ S_nz := by dsimp only [S_nz]; rw [hSnz]; simp
  have hn_mem : n ∈ S_nz := by dsimp only [S_nz]; rw [hSnz]; simp
  have hxl : (x : VecD d) l ≠ 0 := (Finset.mem_filter.mp hl_mem).2
  have hxn : (x : VecD d) n ≠ 0 := (Finset.mem_filter.mp hn_mem).2
  have hzero : ∀ m : Fin ((d - 1) + 1), m ≠ l → m ≠ n → (x : VecD d) m = 0 := fun m hml hmn ↦ by
    by_contra hm0
    have hmem : m ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm0⟩
    dsimp only [S_nz] at hmem; rw [hSnz, Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.elim hml hmn
  have hrest_ne : ((Finset.univ.erase l).erase n).Nonempty := by
    rw [← Finset.card_pos,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hln.symm, Finset.mem_univ n⟩),
      Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨p, hp⟩ := hrest_ne
  have hpn : p ≠ n := (Finset.mem_erase.mp hp).1
  have hpl : p ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
  let sPair : Bool → Bool → (Fin ((d - 1) + 1) → Bool) := fun a b m ↦
    if m = l then a else if m = n then b else if m = p then (a != b) else false
  have hsPair_mem : ∀ a b : Bool,
      cubeVertex d hd1 (sPair a b) ∈ Set.range (demicubeConfig d hd1) := fun a b ↦ by
    rw [range_demicubeConfig]; refine ⟨cubeVertex_mem_cubeSet d hd1 _, ?_⟩
    simp_rw [cubeVertex_lt_zero_iff, Finset.card_filter,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ l),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hln.symm, Finset.mem_univ n⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpn, Finset.mem_erase.mpr
        ⟨hpl, Finset.mem_univ p⟩⟩)]
    have hrem : ∑ m ∈ ((Finset.univ.erase l).erase n).erase p,
        (if sPair a b m = true then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        have hmp := (Finset.mem_erase.mp hm).1
        have hmn := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
        have hml := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2).1
        simp [sPair, hml, hmn, hmp]
    have hnl : n ≠ l := hln.symm; rw [hrem, add_zero]
    cases a <;> cases b <;> simp [sPair, *]
  have hdot_pair : ∀ a b : Bool,
      ⟪(x : VecD d), (cubeVertex d hd1 (sPair a b) : VecD d)⟫ =
        ((if a then -(1 : ℝ) else 1) * (x : VecD d) l +
          (if b then -(1 : ℝ) else 1) * (x : VecD d) n) / Real.sqrt d := fun a b ↦ by
    rw [PiLp.inner_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ l),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hln.symm, Finset.mem_univ n⟩)]
    have hrem : ∑ m ∈ (Finset.univ.erase l).erase n,
        ⟪(x : VecD d) m, (cubeVertex d hd1 (sPair a b) : VecD d) m⟫ = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        have hmn := (Finset.mem_erase.mp hm).1
        have hml := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
        rw [RCLike.inner_apply, conj_trivial, hzero m hml hmn, mul_zero]
    rw [hrem, add_zero]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm _ ((x : VecD d) _), cubeVertex_apply,
      sPair, ite_true, hln.symm, ite_false]
    rw [mul_sign_inv_sqrt, mul_sign_inv_sqrt]; ring
  have hmem_dot : ∀ a b : Bool,
      ⟪(x : VecD d), (cubeVertex d hd1 (sPair a b) : VecD d)⟫ ∈
        dotSet (demicubeConfig d hd1) x := fun a b ↦ by
    rcases hsPair_mem a b with ⟨k, hk⟩; exact (mem_dotSet_iff _ _ _).mpr ⟨k, by rw [hk]⟩
  have hdot1 := hmem_dot (!decide ((x : VecD d) l < 0)) (!decide ((x : VecD d) n < 0))
  have hdot2 := hmem_dot (decide ((x : VecD d) l < 0)) (!decide ((x : VecD d) n < 0))
  have hdot3 := hmem_dot (decide ((x : VecD d) l < 0)) (decide ((x : VecD d) n < 0))
  simp only [hdot_pair, sign_mul_decide_neg, sign_mul_not_decide_neg] at hdot1 hdot2 hdot3
  have hsqd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd1)
  have hlt1 : (-|(x : VecD d) l| + -|(x : VecD d) n|) / Real.sqrt d <
      (|(x : VecD d) l| + -|(x : VecD d) n|) / Real.sqrt d := by
    gcongr; linarith [abs_pos.mpr hxl]
  have hlt2 : (|(x : VecD d) l| + -|(x : VecD d) n|) / Real.sqrt d <
      (|(x : VecD d) l| + |(x : VecD d) n|) / Real.sqrt d := by
    gcongr; linarith [abs_pos.mpr hxn]
  exact encard_ge_three_of_lt hdot1 hdot2 hdot3 hlt1 hlt2

/-- **`Lemma \ref{dual}` (`main.tex` lines 418–428)**: for `5 ≤ d`, the `2`-dual of the
$d$-demicube equals the regular cross-polytope `ω_{2d}^*`. -/
theorem lemma_dual {d : ℕ} (hd : 5 ≤ d) :
    dualConfig 2 (demicubeConfig d (by omega)) =
      Set.range (crossPolytopeConfig d (by omega)) := by
  have hd1 : 1 ≤ d := by omega
  ext x; rw [mem_dualConfig_iff]
  constructor
  · intro hcard
    let S_nz := Finset.univ.filter (fun i : Fin ((d - 1) + 1) ↦ (x : VecD d) i ≠ 0)
    have hlt3 : S_nz.card < 3 := by
      by_contra! hge3; exact dot_demicube_card_ge_three_of_three_nz hd hge3 hcard
    have hne2 : S_nz.card ≠ 2 := fun h2 ↦ dot_demicube_card_ge_three_of_two_nz hd h2 hcard
    have hpos : 0 < S_nz.card := by
      obtain ⟨i, hi⟩ := exists_coord_ne_zero x
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by omega : S_nz.card = 1)
    refine mem_range_crossPolytopeConfig_of_unique_nonzero hd1 (i := i) fun k hk ↦ ?_
    by_contra hkne
    have hmem : k ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkne⟩
    rw [hi, Finset.mem_singleton] at hmem; exact hk hmem
  · intro hx
    rw [← dualConfigSet_cubeSet (by omega : 2 ≤ d), mem_dualConfigSet_iff] at hx
    refine (Set.encard_le_encard fun t ht ↦ ?_).trans hx
    rw [mem_dotSet_iff] at ht; rcases ht with ⟨k, rfl⟩
    exact (mem_dotSetOn_iff _ _ _).mpr ⟨_, demicubeConfig_mem_cubeSet d hd1 k, rfl⟩

/-- Remark following `Lemma \ref{dual}` (`main.tex` line 421): for `5 ≤ d`, the double dual
`D_2(D_2(\overline{\omega}^d))` equals `U_d` and strictly contains `\overline{\omega}^d`
(even when `d` is even so `\overline{\omega}^d` is antipodal). -/
theorem range_demicubeConfig_ssubset_doubleDual {d : ℕ} (hd : 5 ≤ d) :
    Set.range (demicubeConfig d (by omega)) ⊂
      dualConfigSet 2 (dualConfig 2 (demicubeConfig d (by omega))) := by
  have hd1 : 1 ≤ d := by omega
  have hdd : dualConfigSet 2 (dualConfig 2 (demicubeConfig d hd1)) = cubeSet d := by
    rw [lemma_dual hd, ← dualConfig_eq_dualConfigSet, dualConfig_crossPolytopeConfig (by omega)]
  rw [hdd, Set.ssubset_iff_of_subset
    (by rintro x ⟨k, rfl⟩; exact demicubeConfig_mem_cubeSet d hd1 k)]
  refine ⟨antidemicubeConfig d hd1 ⟨0, Nat.one_le_two_pow⟩,
    antidemicubeConfig_mem_cubeSet d hd1 _, ?_⟩
  exact Set.disjoint_right.mp (disjoint_range_demicubeConfig_antidemicubeConfig d hd1) ⟨_, rfl⟩

/-- **`Theorem \ref{demicube}` (`main.tex` lines 431–445)**: for `5 ≤ d` and an admissible
potential `g` whose second derivative `g''` is convex on `(-1, 1)` (with `g` and `g'`
differentiable on `(-1, 1)`), every point of the regular cross-polytope `ω_{2d}^*` minimizes
`potential g (demicubeConfig d _)` on `S^{d-1}` (and achieves `infPotential`). If `g''` is
strictly convex on `(-1, 1)`, only points of `ω_{2d}^*` minimize `potential g (demicubeConfig d _)`
on `S^{d-1}`. -/
theorem theorem_demicube {d : ℕ} (hd : 5 ≤ d) {g : ℝ → EReal}
    (hg : IsAdmissiblePotential g)
    (hreg : ∀ k < 2,
      DifferentiableOn ℝ (iteratedDeriv k (fun s ↦ (g s).toReal)) (Set.Ioo (-1 : ℝ) 1))
    (hconv : ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1)
      (iteratedDeriv 2 (fun s ↦ (g s).toReal))) :
    (∀ z ∈ Set.range (crossPolytopeConfig d (by omega)),
      IsMinOnSphere (potential g (demicubeConfig d (by omega))) z ∧
        infPotential g (demicubeConfig d (by omega)) =
          potential g (demicubeConfig d (by omega)) z) ∧
      (StrictConvexOn ℝ (Set.Ioo (-1 : ℝ) 1)
        (iteratedDeriv 2 (fun s ↦ (g s).toReal)) →
        ∀ x : UnitSphere (d - 1),
          IsMinOnSphere (potential g (demicubeConfig d (by omega))) x →
            x ∈ Set.range (crossPolytopeConfig d (by omega))) := by
  have hstiff : IsMStiff 2 (demicubeConfig d (by omega)) := lemma_2stiff (by omega)
  have hdual : dualConfig 2 (demicubeConfig d (by omega)) =
      Set.range (crossPolytopeConfig d (by omega)) := lemma_dual hd
  simpa only [hdual] using theorem_2m_sub_1 hstiff hg hreg hconv

end Papers.arxiv_2301_06623

end
