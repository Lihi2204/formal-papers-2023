/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiya Mori, "On the Scottish Book Problem
   155 by Mazur and Sternbach", arXiv:2308.03339 (v1), https://arxiv.org/abs/2308.03339.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.Mankiewicz


/-!
# Ball Rigidity and Affine Extensions from Local Isometries

This module establishes the two ball-rigidity lemmas of Michiya Mori's note *On the Scottish Book
Problem 155 by Mazur and Sternbach* (`main.tex`), together with an
open-set rigidity criterion for real-affine maps and a machine-checked counterexample to the literal
codomain statement of Lemma 1.

## Main declarations (in `namespace Papers.arxiv_2308_03339`)

* `AffineMap.eq_of_eqOn_open`: two real-affine maps agreeing on a nonempty open set are equal.
* `NormedSpace.eqOn_closedBall_double_of_eqOn_closedBall`: doubling rigidity on centered closed
  balls (Lemma 1 with codomain `X`, generalized to arbitrary real normed spaces without
  completeness).
* `NormedSpace.erratum_lemma1_codomain_counterexample`: disproof of Lemma 1 for an
  isometric embedding `X →ₗᵢ[ℝ] Y` into a distinct Banach space `Y` (witnessed on `ℝ` and `ℝ × ℝ`).
* `NormedSpace.existsUnique_affineIsometryEquiv_of_closedBall`: unique extension of an isometry
  from a closed ball with nonempty interior in its image to an affine surjective isometry
  `X ≃ᵃⁱ[ℝ] Y` (Lemma 2, generalized without completeness).

## Source correspondence

* `main.tex`:
  - Lemma 1 (`lines 95–99`, with codomain correction):
    `Papers.arxiv_2308_03339.NormedSpace.eqOn_closedBall_double_of_eqOn_closedBall` and
    `Papers.arxiv_2308_03339.NormedSpace.erratum_lemma1_codomain_counterexample`.
  - Lemma 2 (`lines 126–129`):
    `Papers.arxiv_2308_03339.NormedSpace.existsUnique_affineIsometryEquiv_of_closedBall`.
-/

public section

open Bornology Metric Set

namespace Papers.arxiv_2308_03339

namespace AffineMap

/-- Two real-affine maps agreeing on a nonempty open subset are globally equal. -/
theorem eq_of_eqOn_open {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {g₁ g₂ : X →ᵃ[ℝ] Y} {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) (hEq : EqOn g₁ g₂ U) : g₁ = g₂ := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU c hc
  have hgc : g₁ c = g₂ c := hEq (hball (mem_ball_self hr))
  ext x
  by_cases hd0 : dist x c = 0
  · refine hEq (hball ?_)
    rwa [mem_ball, hd0]
  · have hd : 0 < dist x c := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
    set t : ℝ := min 1 (r / (2 * dist x c))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hr (mul_pos zero_lt_two hd))
    set p : X := t • (x -ᵥ c) +ᵥ c
    have hp_mem : p ∈ U := by
      refine hball ?_
      dsimp only [p]
      rw [mem_ball, vadd_eq_add, vsub_eq_sub, dist_eq_norm, add_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm]
      calc
        t * dist x c ≤ (r / (2 * dist x c)) * dist x c :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg
        _ = r / 2 := by field_simp [hd.ne']
        _ < r := half_lt_self hr
    have hgp : g₁ p = g₂ p := hEq hp_mem
    have hmap : ∀ g : X →ᵃ[ℝ] Y, g p = t • (g x -ᵥ g c) +ᵥ g c := fun g ↦ by
      dsimp only [p]
      rw [g.map_vadd, map_smul, g.linear_apply_vsub]
    rw [hmap g₁, hmap g₂, hgc, vadd_right_cancel_iff] at hgp
    have hvsub := congrArg (t⁻¹ • ·) hgp
    simp only [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul, vsub_eq_sub] at hvsub
    exact sub_left_inj.mp hvsub

end AffineMap

namespace NormedSpace

section Lemma1

private def muStep {X : Type*} [PseudoMetricSpace X] (S : Set X) : Set X :=
  {z ∈ S | ∀ w ∈ S, dist z w ≤ diam S / 2}

private noncomputable def muSeq {X : Type*} [PseudoMetricSpace X] (a b : X) (n : ℕ) : Set X :=
  muStep^[n] (closedBall a (dist b a / 2) ∩ closedBall b (dist b a / 2))

private lemma muSeq_zero {X : Type*} [PseudoMetricSpace X] (a b : X) :
    muSeq a b 0 = closedBall a (dist b a / 2) ∩ closedBall b (dist b a / 2) :=
  rfl

private lemma muSeq_succ {X : Type*} [PseudoMetricSpace X] (a b : X) (n : ℕ) :
    muSeq a b (n + 1) = muStep (muSeq a b n) :=
  Function.iterate_succ_apply' muStep n _

private lemma muSeq_subset_zero {X : Type*} [PseudoMetricSpace X] (a b : X) :
    ∀ n : ℕ, muSeq a b n ⊆ muSeq a b 0
  | 0 => Subset.rfl
  | n + 1 => fun z hz ↦ by
    rw [muSeq_succ] at hz
    exact muSeq_subset_zero a b n hz.1

private lemma muSeq_isBounded {X : Type*} [PseudoMetricSpace X] (a b : X) (n : ℕ) :
    IsBounded (muSeq a b n) := by
  have hcb : IsBounded (closedBall a (dist b a / 2)) := isBounded_closedBall
  refine (hcb.subset ?_).subset (muSeq_subset_zero a b n)
  rw [muSeq_zero]
  exact inter_subset_left

private lemma midpoint_mem_muSeq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a b : X) :
    ∀ n : ℕ, ((2⁻¹ : ℝ) • (a + b) ∈ muSeq a b n) ∧
      (∀ z : X, z ∈ muSeq a b n ↔ a + b - z ∈ muSeq a b n)
  | 0 => by
    have hmid : (2⁻¹ : ℝ) • (a + b) ∈ muSeq a b 0 := by
      rw [muSeq_zero, mem_inter_iff]
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm,
          show (2⁻¹ : ℝ) • (a + b) - a = (2⁻¹ : ℝ) • (b - a) by module,
          norm_smul, Real.norm_of_nonneg (by positivity), dist_eq_norm]
        linarith
      · rw [mem_closedBall, dist_eq_norm,
          show (2⁻¹ : ℝ) • (a + b) - b = (2⁻¹ : ℝ) • (a - b) by module,
          norm_smul, Real.norm_of_nonneg (by positivity), dist_comm b a, dist_eq_norm]
        linarith
    have hsymm : ∀ z : X, z ∈ muSeq a b 0 ↔ a + b - z ∈ muSeq a b 0 := fun z ↦ by
      simp only [muSeq_zero, mem_inter_iff, mem_closedBall, dist_eq_norm]
      rw [show a + b - z - a = -(z - b) by abel, norm_neg,
        show a + b - z - b = -(z - a) by abel, norm_neg, and_comm]
    exact ⟨hmid, hsymm⟩
  | n + 1 => by
    obtain ⟨hmid_n, hsymm_n⟩ := midpoint_mem_muSeq a b n
    have hsymm_succ : ∀ z : X, z ∈ muSeq a b (n + 1) ↔ a + b - z ∈ muSeq a b (n + 1) := by
      intro z
      simp only [muSeq_succ, muStep, mem_ofPred_eq]
      constructor
      · rintro ⟨hz, hle⟩
        refine ⟨(hsymm_n z).mp hz, fun w hw ↦ ?_⟩
        have hdw : dist (a + b - z) w = dist z (a + b - w) := by
          rw [dist_eq_norm, dist_eq_norm, show z - (a + b - w) = -(a + b - z - w) by abel,
            norm_neg]
        rw [hdw]
        exact hle (a + b - w) ((hsymm_n w).mp hw)
      · rintro ⟨hz, hle⟩
        refine ⟨(hsymm_n z).mpr hz, fun w hw ↦ ?_⟩
        have hdw : dist z w = dist (a + b - z) (a + b - w) := by
          rw [dist_eq_norm, dist_eq_norm,
            show a + b - z - (a + b - w) = -(z - w) by abel, norm_neg]
        rw [hdw]
        exact hle (a + b - w) ((hsymm_n w).mp hw)
    have hmid_succ : (2⁻¹ : ℝ) • (a + b) ∈ muSeq a b (n + 1) := by
      rw [muSeq_succ, muStep, mem_ofPred_eq]
      refine ⟨hmid_n, fun w hw ↦ ?_⟩
      have hrefl_mem : a + b - w ∈ muSeq a b n := (hsymm_n w).mp hw
      have hcalc : dist (a + b - w) w = 2 * dist ((2⁻¹ : ℝ) • (a + b)) w := by
        rw [dist_eq_norm, dist_eq_norm,
          show a + b - w - w = (2 : ℝ) • ((2⁻¹ : ℝ) • (a + b) - w) by module,
          norm_smul, Real.norm_of_nonneg zero_le_two]
      have hdiam := dist_le_diam_of_mem (muSeq_isBounded a b n) hrefl_mem hw
      linarith
    exact ⟨hmid_succ, hsymm_succ⟩

private lemma diam_muSeq_le {X : Type*} [PseudoMetricSpace X] (a b : X) :
    ∀ n : ℕ, diam (muSeq a b n) ≤ (2⁻¹ : ℝ) ^ n * dist b a
  | 0 => by
    have hsub : muSeq a b 0 ⊆ closedBall a (dist b a / 2) := by
      rw [muSeq_zero]
      exact inter_subset_left
    have hle := diam_le_of_subset_closedBall (div_nonneg dist_nonneg zero_le_two) hsub
    simpa only [pow_zero, one_mul] using hle.trans_eq (by ring)
  | n + 1 => by
    have hstep : diam (muSeq a b (n + 1)) ≤ diam (muSeq a b n) / 2 := by
      refine diam_le_of_forall_dist_le (div_nonneg diam_nonneg zero_le_two) fun u hu v hv ↦ ?_
      rw [muSeq_succ] at hu hv
      exact hu.2 v hv.1
    calc
      diam (muSeq a b (n + 1)) ≤ diam (muSeq a b n) / 2 := hstep
      _ ≤ ((2⁻¹ : ℝ) ^ n * dist b a) / 2 := div_le_div_of_nonneg_right (diam_muSeq_le a b n)
        zero_le_two
      _ = (2⁻¹ : ℝ) ^ (n + 1) * dist b a := by
        rw [pow_succ, div_eq_inv_mul]
        ring

/-- **Doubling Rigidity on Centered Closed Balls**: if an isometry `g : D → X` defined on a subset
`D ⊆ X` containing `closedBall x₀ r` (`0 < r`) fixes every point of `closedBall x₀ r`, then `g`
fixes every point of `D ∩ closedBall x₀ (2 * r)`. -/
theorem eqOn_closedBall_double_of_eqOn_closedBall {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x₀ : X} {r : ℝ} (hr : 0 < r) {D : Set X} (hD : closedBall x₀ r ⊆ D)
    {g : D → X} (hg : Isometry g) (hg_id : ∀ x : D, x.1 ∈ closedBall x₀ r → g x = x.1)
    {x : D} (hx : x.1 ∈ closedBall x₀ (2 * r)) :
    g x = x.1 := by
  have hx0_mem : x₀ ∈ closedBall x₀ r := mem_closedBall_self hr.le
  have hgx0 : g ⟨x₀, hD hx0_mem⟩ = x₀ := hg_id ⟨x₀, hD hx0_mem⟩ hx0_mem
  have hdist_gx : dist (g x) x₀ = dist x.1 x₀ := by
    simpa only [Subtype.dist_eq, hgx0] using hg.dist_eq x ⟨x₀, hD hx0_mem⟩
  have hr_half : dist x.1 x₀ / 2 ≤ r := by
    have hx' : dist x.1 x₀ ≤ 2 * r := mem_closedBall.mp hx
    linarith
  have hseq_zero : muSeq x₀ x.1 0 = muSeq x₀ (g x) 0 := by
    ext w
    simp only [muSeq_zero, mem_inter_iff, mem_closedBall, hdist_gx]
    constructor
    · rintro ⟨hw0, hwx⟩
      have hw_r : w ∈ closedBall x₀ r := mem_closedBall.mpr (hw0.trans hr_half)
      have hgw : g ⟨w, hD hw_r⟩ = w := hg_id ⟨w, hD hw_r⟩ hw_r
      refine ⟨hw0, ?_⟩
      simpa only [Subtype.dist_eq, hgw] using (hg.dist_eq ⟨w, hD hw_r⟩ x).le.trans hwx
    · rintro ⟨hw0, hwgx⟩
      have hw_r : w ∈ closedBall x₀ r := mem_closedBall.mpr (hw0.trans hr_half)
      have hgw : g ⟨w, hD hw_r⟩ = w := hg_id ⟨w, hD hw_r⟩ hw_r
      refine ⟨hw0, ?_⟩
      have hdist_w : dist w x.1 = dist w (g x) := by
        simpa only [Subtype.dist_eq, hgw] using (hg.dist_eq ⟨w, hD hw_r⟩ x).symm
      exact hdist_w.le.trans hwgx
  have hseq_eq : ∀ n : ℕ, muSeq x₀ x.1 n = muSeq x₀ (g x) n := fun n ↦ by
    change muStep^[n] (muSeq x₀ x.1 0) = muStep^[n] (muSeq x₀ (g x) 0)
    rw [hseq_zero]
  set m₁ : X := (2⁻¹ : ℝ) • (x₀ + x.1)
  set m₂ : X := (2⁻¹ : ℝ) • (x₀ + g x)
  have hm_dist : dist m₁ m₂ = 0 := by
    refine le_antisymm ?_ dist_nonneg
    by_contra hpos
    push Not at hpos
    have hdenom : 0 < dist x.1 x₀ + 1 := add_pos_of_nonneg_of_pos dist_nonneg zero_lt_one
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hpos hdenom)
      (by norm_num : (2⁻¹ : ℝ) < 1)
    have hm1_mem : m₁ ∈ muSeq x₀ x.1 n := (midpoint_mem_muSeq x₀ x.1 n).1
    have hm2_mem : m₂ ∈ muSeq x₀ x.1 n := (hseq_eq n).symm ▸ (midpoint_mem_muSeq x₀ (g x) n).1
    have hle := (dist_le_diam_of_mem (muSeq_isBounded x₀ x.1 n) hm1_mem hm2_mem).trans
      (diam_muSeq_le x₀ x.1 n)
    have hlt : (2⁻¹ : ℝ) ^ n * dist x.1 x₀ < dist m₁ m₂ := by
      have hn' : (2⁻¹ : ℝ) ^ n * (dist x.1 x₀ + 1) < dist m₁ m₂ := by
        rwa [lt_div_iff₀ hdenom] at hn
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) n]
    linarith
  have hm_eq : m₁ = m₂ := dist_eq_zero.mp hm_dist
  have htwo := congrArg ((2 : ℝ) • ·) hm_eq
  have hsum : x₀ + x.1 = x₀ + g x := by
    simpa only [m₁, m₂, smul_smul, show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_smul] using htwo
  exact (add_left_cancel hsum).symm

/-- **Codomain Counterexample for Doubling Rigidity**: doubling rigidity for an isometry `g : D → Y`
into a distinct real Banach space `Y` fails even with a linear isometric embedding `ι : X →ₗᵢ[ℝ] Y`.
Witnessed on `X = ℝ`, `Y = ℝ × ℝ`, `ι t = (t, 0)`, `x₀ = 0`, `r = 1`, `D = Set.univ`, and
`g t = (t, max 0 (t - 1))`. -/
theorem erratum_lemma1_codomain_counterexample :
    ¬ ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        (ι : X →ₗᵢ[ℝ] Y) (x₀ : X) (r : ℝ), 0 < r →
        ∀ (D : Set X), closedBall x₀ r ⊆ D →
        ∀ (g : D → Y), Isometry g →
        (∀ x : D, x.1 ∈ closedBall x₀ r → g x = ι x.1) →
        ∀ (x : D), x.1 ∈ closedBall x₀ (2 * r) →
        g x = ι x.1 := by
  intro H
  let ι : ℝ →ₗᵢ[ℝ] ℝ × ℝ :=
    { toFun := fun t ↦ (t, 0)
      map_add' := fun a b ↦ by simp
      map_smul' := fun c a ↦ by simp
      norm_map' := fun t ↦ by simp [Prod.norm_def] }
  let D : Set ℝ := univ
  let g : D → ℝ × ℝ := fun t ↦ (t.1, max 0 (t.1 - 1))
  have hg : Isometry g := Isometry.of_dist_eq fun t₁ t₂ ↦ by
    change dist (t₁.1, max 0 (t₁.1 - 1)) (t₂.1, max 0 (t₂.1 - 1)) = dist t₁.1 t₂.1
    rw [Prod.dist_eq, max_eq_left]
    rw [Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
    dsimp only
    constructor
    · rcases le_total 0 (t₁.1 - 1) with h₁ | h₁ <;> rcases le_total 0 (t₂.1 - 1) with h₂ | h₂
      · rw [max_eq_right h₁, max_eq_right h₂]
        linarith [le_abs_self (t₁.1 - t₂.1)]
      · rw [max_eq_right h₁, max_eq_left h₂]
        linarith [le_abs_self (t₁.1 - t₂.1)]
      · rw [max_eq_left h₁, max_eq_right h₂]
        linarith [abs_nonneg (t₁.1 - t₂.1)]
      · rw [max_eq_left h₁, max_eq_left h₂]
        linarith [abs_nonneg (t₁.1 - t₂.1)]
    · rcases le_total 0 (t₁.1 - 1) with h₁ | h₁ <;> rcases le_total 0 (t₂.1 - 1) with h₂ | h₂
      · rw [max_eq_right h₁, max_eq_right h₂]
        linarith [neg_le_abs (t₁.1 - t₂.1)]
      · rw [max_eq_right h₁, max_eq_left h₂]
        linarith [abs_nonneg (t₁.1 - t₂.1)]
      · rw [max_eq_left h₁, max_eq_right h₂]
        linarith [neg_le_abs (t₁.1 - t₂.1)]
      · rw [max_eq_left h₁, max_eq_left h₂]
        linarith [abs_nonneg (t₁.1 - t₂.1)]
  have hg_id : ∀ t : D, t.1 ∈ closedBall (0 : ℝ) 1 → g t = ι t.1 := fun t ht ↦ by
    have ht' : t.1 - 1 ≤ 0 := by
      have h1 : |t.1| ≤ 1 := by simpa using ht
      linarith [(abs_le.mp h1).2]
    exact Prod.ext rfl (max_eq_left ht')
  have hbad := H ℝ (ℝ × ℝ) ι 0 1 zero_lt_one D (subset_univ _) g hg hg_id ⟨2, mem_univ _⟩
    (by simp)
  have h2 := congrArg Prod.snd hbad
  norm_num [g, ι] at h2

end Lemma1

section Lemma2

private noncomputable def rescaleBallFun {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x₀ : X} {r : ℝ} (hr : 0 < r)
    (f : closedBall x₀ r → Y) : closedBall (0 : X) 1 → Y :=
  fun u ↦ r⁻¹ • f ⟨r • u.1 + x₀, by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le]
    have hu : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
    nlinarith⟩

private lemma isometry_rescaleBallFun {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x₀ : X} {r : ℝ} (hr : 0 < r)
    {f : closedBall x₀ r → Y} (hf : Isometry f) :
    Isometry (rescaleBallFun hr f) := by
  refine Isometry.of_dist_eq fun u v ↦ ?_
  change dist (r⁻¹ • f ⟨r • u.1 + x₀, _⟩) (r⁻¹ • f ⟨r • v.1 + x₀, _⟩) = dist u.1 v.1
  rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
    show dist (f ⟨r • u.1 + x₀, _⟩) (f ⟨r • v.1 + x₀, _⟩) = dist (r • u.1 + x₀) (r • v.1 + x₀) from
      hf.dist_eq _ _,
    dist_add_right, dist_smul₀, Real.norm_of_nonneg hr.le, ← mul_assoc,
    inv_mul_cancel₀ hr.ne', one_mul]

private lemma nonempty_interior_range_rescaleBallFun {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x₀ : X} {r : ℝ} (hr : 0 < r)
    {f : closedBall x₀ r → Y} (hint : (interior (range f)).Nonempty) :
    (interior (range (rescaleBallFun hr f))).Nonempty := by
  obtain ⟨y₀, hy₀⟩ := hint
  obtain ⟨δ, hδ, hball⟩ := mem_interior_iff_mem_nhds.mp hy₀ |> Metric.mem_nhds_iff.mp
  refine ⟨r⁻¹ • y₀, mem_interior.mpr ⟨ball (r⁻¹ • y₀) (r⁻¹ * δ), ?_, isOpen_ball,
    mem_ball_self (mul_pos (inv_pos.mpr hr) hδ)⟩⟩
  intro y hy
  have hry : r • y ∈ ball y₀ δ := by
    rw [mem_ball, dist_eq_norm] at hy ⊢
    have heq : r • y - y₀ = r • (y - r⁻¹ • y₀) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg hr.le]
    calc
      r * ‖y - r⁻¹ • y₀‖ < r * (r⁻¹ * δ) := mul_lt_mul_of_pos_left hy hr
      _ = δ := by field_simp [hr.ne']
  obtain ⟨⟨x, hx⟩, hfx⟩ := hball hry
  refine ⟨⟨r⁻¹ • (x - x₀), ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    have hx' : ‖x - x₀‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hx
    calc
      r⁻¹ * ‖x - x₀‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hx' (inv_nonneg.mpr hr.le)
      _ = 1 := inv_mul_cancel₀ hr.ne'
  · simp only [rescaleBallFun, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel, hfx,
      inv_mul_cancel₀ hr.ne', one_smul]

private def FixedAt {X : Type*} [NormedAddCommGroup X] (F : closedBall (0 : X) 1 → X)
    (z : X) : Prop :=
  ∃ ρ > 0, closedBall z ρ ⊆ closedBall 0 1 ∧
    ∀ u : closedBall (0 : X) 1, u.1 ∈ closedBall z ρ → F u = u.1

private lemma eq_of_fixedAt_iter {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : closedBall (0 : X) 1 → X} (hF : Isometry F) {z : X} {ρ : ℝ} (hρ : 0 < ρ)
    (h_id : ∀ u : closedBall (0 : X) 1, u.1 ∈ closedBall z ρ → F u = u.1) :
    ∀ k : ℕ, (∀ j < k, ‖z‖ + (2 : ℝ) ^ j * ρ ≤ 1) →
      ∀ u : closedBall (0 : X) 1, u.1 ∈ closedBall z ((2 : ℝ) ^ k * ρ) → F u = u.1
  | 0, _, u, hu => by
    rw [pow_zero, one_mul] at hu
    exact h_id u hu
  | k + 1, hk, u, hu => by
    have hlt : ∀ j < k, ‖z‖ + (2 : ℝ) ^ j * ρ ≤ 1 := fun j hj ↦ hk j (Nat.lt_succ_of_lt hj)
    have hk_le : ‖z‖ + (2 : ℝ) ^ k * ρ ≤ 1 := hk k (Nat.lt_succ_self k)
    have hD : closedBall z ((2 : ℝ) ^ k * ρ) ⊆ closedBall (0 : X) 1 := fun w hw ↦ by
      rw [mem_closedBall_zero_iff]
      rw [mem_closedBall, dist_eq_norm] at hw
      have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
        simpa only [sub_add_cancel] using norm_add_le (w - z) z
      rw [add_comm] at hk_le
      exact htri.trans ((add_le_add hw le_rfl).trans hk_le)
    have ih := eq_of_fixedAt_iter hF hρ h_id k hlt
    have hu' : u.1 ∈ closedBall z (2 * ((2 : ℝ) ^ k * ρ)) := by
      simpa only [pow_succ', mul_assoc] using hu
    exact eqOn_closedBall_double_of_eqOn_closedBall (mul_pos (pow_pos zero_lt_two k) hρ)
      hD hF ih hu'

private lemma exists_doubling_fixedAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : closedBall (0 : X) 1 → X} (hF : Isometry F) {z : X} (hz_norm : ‖z‖ < 1)
    (hz : FixedAt F z) :
    ∃ R > 1 - ‖z‖, ∀ u : closedBall (0 : X) 1, u.1 ∈ closedBall z R → F u = u.1 := by
  classical
  obtain ⟨ρ₀, hρ₀, _, h_id₀⟩ := hz
  set ρ : ℝ := min ρ₀ ((1 - ‖z‖) / 2)
  have hρ : 0 < ρ := lt_min hρ₀ (div_pos (sub_pos.mpr hz_norm) zero_lt_two)
  have h_id : ∀ u : closedBall (0 : X) 1, u.1 ∈ closedBall z ρ → F u = u.1 := fun u hu ↦
    h_id₀ u (closedBall_subset_closedBall (min_le_left _ _) hu)
  have hex : ∃ k : ℕ, 1 < ‖z‖ + (2 : ℝ) ^ k * ρ := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((1 - ‖z‖) / ρ) one_lt_two
    refine ⟨k, ?_⟩
    have hk' : 1 - ‖z‖ < (2 : ℝ) ^ k * ρ := by rwa [div_lt_iff₀ hρ] at hk
    linarith
  set m : ℕ := Nat.find hex
  have hm_spec : 1 < ‖z‖ + (2 : ℝ) ^ m * ρ := Nat.find_spec hex
  have hm_min : ∀ j < m, ‖z‖ + (2 : ℝ) ^ j * ρ ≤ 1 := fun j hj ↦
    le_of_not_gt (Nat.find_min hex hj)
  refine ⟨(2 : ℝ) ^ m * ρ, by linarith, eq_of_fixedAt_iter hF hρ h_id m hm_min⟩

private lemma fixedAt_zero_of_step_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : closedBall (0 : X) 1 → X} (hF : Isometry F) :
    ∀ n : ℕ, ∀ z : X, ‖z‖ < 1 → FixedAt F z →
      (1 / 2 : ℝ) < (3 / 2 : ℝ) ^ n * (1 - ‖z‖) → FixedAt F 0
  | 0, z, hz_norm, hz, hbd => by
    obtain ⟨R, hR, h_eq⟩ := exists_doubling_fixedAt hF hz_norm hz
    have hz_half : ‖z‖ < 1 / 2 := by
      simp only [pow_zero, one_mul] at hbd
      linarith
    have h0_lt : dist (0 : X) z < R := by
      rw [dist_zero_left]
      linarith
    set ρ' : ℝ := min ((R - dist (0 : X) z) / 2) (1 / 2)
    refine ⟨ρ', lt_min (div_pos (sub_pos.mpr h0_lt) zero_lt_two) (by norm_num), fun w hw ↦ ?_,
      fun u hu ↦ h_eq u ?_⟩
    · rw [mem_closedBall_zero_iff] at hw ⊢
      exact hw.trans ((min_le_right _ _).trans (by norm_num))
    · rw [mem_closedBall] at hu ⊢
      have hu' : dist u.1 0 ≤ (R - dist 0 z) / 2 := hu.trans (min_le_left _ _)
      linarith [dist_triangle u.1 (0 : X) z]
  | n + 1, z, hz_norm, hz, hbd => by
    by_cases hz_half : ‖z‖ < 1 / 2
    · exact fixedAt_zero_of_step_bound hF 0 z hz_norm hz (by simp; linarith)
    · have hz_ge : 1 / 2 ≤ ‖z‖ := le_of_not_gt hz_half
      have hzn_pos : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz_ge
      obtain ⟨R, hR, h_eq⟩ := exists_doubling_fixedAt hF hz_norm hz
      let μ : ℝ := (3 * ‖z‖ - 1) / 2
      have hμ_pos : 0 < μ := by
        dsimp only [μ]
        linarith
      have hμ_lt_norm : μ < ‖z‖ := by
        dsimp only [μ]
        linarith
      let z' : X := (μ / ‖z‖) • z
      have hz'_norm : ‖z'‖ = μ := by
        dsimp only [z']
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hμ_pos.le hzn_pos.le),
          div_mul_cancel₀ μ hzn_pos.ne']
      have hz'_lt_one : ‖z'‖ < 1 := by
        rw [hz'_norm]
        dsimp only [μ]
        linarith
      have hdist_zz' : dist z' z = ‖z‖ - μ := by
        dsimp only [z']
        rw [dist_eq_norm, show (μ / ‖z‖) • z - z = (μ / ‖z‖ - 1) • z by
          simp only [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
        have hneg : μ / ‖z‖ - 1 ≤ 0 := by
          rw [sub_nonpos, div_le_one hzn_pos]
          exact hμ_lt_norm.le
        rw [abs_of_nonpos hneg, neg_sub, sub_mul, one_mul, div_mul_cancel₀ μ hzn_pos.ne']
      have hdist_lt_R : dist z' z < R := by
        have hstep : ‖z‖ - μ = (1 - ‖z‖) / 2 := by
          dsimp only [μ]
          ring
        linarith [sub_pos.mpr hz_norm]
      set ρ' : ℝ := min ((R - dist z' z) / 2) ((1 - ‖z'‖) / 2)
      have hρ' : 0 < ρ' :=
        lt_min (div_pos (sub_pos.mpr hdist_lt_R) zero_lt_two)
          (div_pos (sub_pos.mpr hz'_lt_one) zero_lt_two)
      have hz' : FixedAt F z' := by
        refine ⟨ρ', hρ', fun w hw ↦ ?_, fun u hu ↦ h_eq u ?_⟩
        · rw [mem_closedBall_zero_iff]
          rw [mem_closedBall, dist_eq_norm] at hw
          have hw' : ‖w - z'‖ ≤ (1 - ‖z'‖) / 2 := hw.trans (min_le_right _ _)
          have hnorm_w : ‖w‖ ≤ ‖w - z'‖ + ‖z'‖ := by
            simpa only [sub_add_cancel] using norm_add_le (w - z') z'
          linarith
        · rw [mem_closedBall] at hu ⊢
          have hu' : dist u.1 z' ≤ (R - dist z' z) / 2 := hu.trans (min_le_left _ _)
          linarith [dist_triangle u.1 z' z]
      have hbd' : (1 / 2 : ℝ) < (3 / 2 : ℝ) ^ n * (1 - ‖z'‖) := by
        rw [hz'_norm]
        have hcalc : (3 / 2 : ℝ) ^ n * (1 - μ) = (3 / 2 : ℝ) ^ (n + 1) * (1 - ‖z‖) := by
          dsimp only [μ]
          rw [pow_succ]
          ring
        linarith
      exact fixedAt_zero_of_step_bound hF n z' hz'_lt_one hz' hbd'

private lemma existsUnique_affineIsometryEquiv_of_closedUnitBall {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : closedBall (0 : X) 1 → Y} (hf : Isometry f)
    (hint : (interior (range f)).Nonempty) :
    ∃! g : X ≃ᵃⁱ[ℝ] Y, ∀ x : closedBall (0 : X) 1, g x.1 = f x := by
  classical
  obtain ⟨y₀, hy₀⟩ := hint
  obtain ⟨δ, hδ, hball0⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy₀)
  obtain ⟨x₀, hx₀⟩ := hball0 (mem_ball_self hδ)
  set α : ℝ := min (1 / 2) (δ / 2)
  have hα_pos : 0 < α := lt_min (by norm_num) (div_pos hδ zero_lt_two)
  have hα_lt_one : α < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set x₁ : X := (1 - α) • x₀.1
  have hx₁_norm : ‖x₁‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hα_lt_one.le)]
    have hx₀_le : ‖x₀.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x₀.2
    nlinarith [norm_nonneg x₀.1]
  have hx₁_mem : x₁ ∈ closedBall (0 : X) 1 := mem_closedBall_zero_iff.mpr hx₁_norm.le
  set y₁ : Y := f ⟨x₁, hx₁_mem⟩
  have hy₁_mem : y₁ ∈ ball y₀ δ := by
    rw [mem_ball, ← hx₀]
    change dist (f ⟨x₁, hx₁_mem⟩) (f x₀) < δ
    rw [hf.dist_eq, Subtype.dist_eq, dist_eq_norm,
      show x₁ - x₀.1 = (-α) • x₀.1 by simp only [x₁, sub_smul, one_smul, neg_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα_pos]
    have hx₀_le : ‖x₀.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x₀.2
    have hα_δ : α ≤ δ / 2 := min_le_right _ _
    have hle : α * ‖x₀.1‖ ≤ α := mul_le_of_le_one_right hα_pos.le hx₀_le
    linarith
  obtain ⟨r₁', hr₁', hball1⟩ := Metric.isOpen_iff.mp isOpen_ball y₁ hy₁_mem
  set r₁ : ℝ := min (r₁' / 2) ((1 - ‖x₁‖) / 2)
  have hr₁ : 0 < r₁ :=
    lt_min (div_pos hr₁' zero_lt_two) (div_pos (sub_pos.mpr hx₁_norm) zero_lt_two)
  have hx₁_sub : ∀ u : closedBall (0 : X) r₁, u.1 + x₁ ∈ closedBall (0 : X) 1 := fun u ↦ by
    rw [mem_closedBall_zero_iff]
    have hu : ‖u.1‖ ≤ (1 - ‖x₁‖) / 2 :=
      (mem_closedBall_zero_iff.mp u.2).trans (min_le_right _ _)
    linarith [norm_add_le u.1 x₁]
  have hy₁_sub : ∀ v : closedBall (0 : Y) r₁, v.1 + y₁ ∈ range f := fun v ↦ by
    refine hball0 (hball1 ?_)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
    have hv : ‖v.1‖ ≤ r₁' / 2 := (mem_closedBall_zero_iff.mp v.2).trans (min_le_left _ _)
    linarith
  have hinv_mem : ∀ (v : closedBall (0 : Y) r₁),
      (Classical.choose (hy₁_sub v)).1 - x₁ ∈ closedBall (0 : X) r₁ := fun v ↦ by
    rw [mem_closedBall_zero_iff, ← dist_eq_norm]
    have hspec : f (Classical.choose (hy₁_sub v)) = v.1 + y₁ :=
      Classical.choose_spec (hy₁_sub v)
    change dist (Classical.choose (hy₁_sub v)) ⟨x₁, hx₁_mem⟩ ≤ r₁
    rw [← hf.dist_eq (Classical.choose (hy₁_sub v)) ⟨x₁, hx₁_mem⟩, hspec]
    have hdist_y : dist (v.1 + y₁) y₁ ≤ r₁ := by
      rw [dist_eq_norm, add_sub_cancel_right]
      exact mem_closedBall_zero_iff.mp v.2
    exact hdist_y
  let G : closedBall (0 : X) r₁ ≃ᵢ closedBall (0 : Y) r₁ :=
    { toFun := fun u ↦ ⟨f ⟨u.1 + x₁, hx₁_sub u⟩ - y₁, by
        rw [mem_closedBall_zero_iff, ← dist_eq_norm]
        have hdist_u : dist (f ⟨u.1 + x₁, hx₁_sub u⟩) (f ⟨x₁, hx₁_mem⟩) ≤ r₁ := by
          rw [hf.dist_eq, Subtype.dist_eq, dist_eq_norm, add_sub_cancel_right]
          exact mem_closedBall_zero_iff.mp u.2
        exact hdist_u⟩
      invFun := fun v ↦ ⟨(Classical.choose (hy₁_sub v)).1 - x₁, hinv_mem v⟩
      left_inv := fun u ↦ Subtype.ext <| by
        set yv : closedBall (0 : Y) r₁ := ⟨f ⟨u.1 + x₁, hx₁_sub u⟩ - y₁, by
          rw [mem_closedBall_zero_iff, ← dist_eq_norm]
          have hdist_u : dist (f ⟨u.1 + x₁, hx₁_sub u⟩) (f ⟨x₁, hx₁_mem⟩) ≤ r₁ := by
            rw [hf.dist_eq, Subtype.dist_eq, dist_eq_norm, add_sub_cancel_right]
            exact mem_closedBall_zero_iff.mp u.2
          exact hdist_u⟩
        set w : closedBall (0 : X) 1 := Classical.choose (hy₁_sub yv)
        have hw : f w = yv.1 + y₁ := Classical.choose_spec (hy₁_sub yv)
        change w.1 - x₁ = u.1
        have hfw : f w = f ⟨u.1 + x₁, hx₁_sub u⟩ := by
          rw [hw]
          exact sub_add_cancel _ _
        have hw_eq : w = ⟨u.1 + x₁, hx₁_sub u⟩ := hf.injective hfw
        rw [hw_eq, add_sub_cancel_right]
      right_inv := fun v ↦ Subtype.ext <| by
        have hspec : f (Classical.choose (hy₁_sub v)) = v.1 + y₁ :=
          Classical.choose_spec (hy₁_sub v)
        have hsub : (⟨(Classical.choose (hy₁_sub v)).1 - x₁ + x₁,
            hx₁_sub ⟨(Classical.choose (hy₁_sub v)).1 - x₁, hinv_mem v⟩⟩ : closedBall (0 : X) 1) =
            Classical.choose (hy₁_sub v) := Subtype.ext (sub_add_cancel _ _)
        change f ⟨(Classical.choose (hy₁_sub v)).1 - x₁ + x₁, _⟩ - y₁ = v.1
        rw [hsub, hspec, add_sub_cancel_right]
      isometry_toFun := Isometry.of_dist_eq fun u₁ u₂ ↦ by
        change dist (f ⟨u₁.1 + x₁, hx₁_sub u₁⟩ - y₁) (f ⟨u₂.1 + x₁, hx₁_sub u₂⟩ - y₁) =
          dist u₁.1 u₂.1
        rw [dist_sub_right, hf.dist_eq, Subtype.dist_eq, dist_add_right] }
  let T : X ≃ₗᵢ[ℝ] Y := G.extendOfClosedBall hr₁
  let g : X ≃ᵃⁱ[ℝ] Y := AffineIsometryEquiv.mk' (fun x ↦ T (x - x₁) + y₁) T x₁ fun p ↦ by
    simp [vsub_eq_sub, vadd_eq_add]
  have hg_match : ∀ u : closedBall (0 : X) 1, u.1 ∈ closedBall x₁ r₁ → g u.1 = f u := by
    intro u hu
    have hux : u.1 - x₁ ∈ closedBall (0 : X) r₁ := by
      rw [mem_closedBall, dist_eq_norm] at hu
      exact mem_closedBall_zero_iff.mpr hu
    have hT := G.extendOfClosedBall_apply hr₁ ⟨u.1 - x₁, hux⟩
    have hG : (G ⟨u.1 - x₁, hux⟩).1 = f u - y₁ := by
      change f ⟨u.1 - x₁ + x₁, hx₁_sub ⟨u.1 - x₁, hux⟩⟩ - y₁ = f u - y₁
      congr 2
      exact Subtype.ext (sub_add_cancel u.1 x₁)
    change T (u.1 - x₁) + y₁ = f u
    change T (u.1 - x₁) = (G ⟨u.1 - x₁, hux⟩).1 at hT
    rw [hT, hG, sub_add_cancel]
  let F : closedBall (0 : X) 1 → X := fun u ↦ g.symm (f u)
  have hF : Isometry F := g.symm.isometry.comp hf
  have hFixed_x₁ : FixedAt F x₁ := by
    refine ⟨r₁, hr₁, fun w hw ↦ ?_, fun u hu ↦ ?_⟩
    · rw [mem_closedBall_zero_iff]
      rw [mem_closedBall, dist_eq_norm] at hw
      have hw' : ‖w - x₁‖ ≤ (1 - ‖x₁‖) / 2 := hw.trans (min_le_right _ _)
      have htri : ‖w‖ ≤ ‖w - x₁‖ + ‖x₁‖ := by
        simpa only [sub_add_cancel] using norm_add_le (w - x₁) x₁
      linarith
    · change g.symm (f u) = u.1
      rw [← hg_match u hu, AffineIsometryEquiv.symm_apply_apply]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((1 / 2) / (1 - ‖x₁‖)) (by norm_num : (1 : ℝ) < 3 / 2)
  have hn' : (1 / 2 : ℝ) < (3 / 2 : ℝ) ^ n * (1 - ‖x₁‖) := by
    rwa [div_lt_iff₀ (sub_pos.mpr hx₁_norm)] at hn
  have hFixed0 : FixedAt F 0 := fixedAt_zero_of_step_bound hF n x₁ hx₁_norm hFixed_x₁ hn'
  obtain ⟨R, hR, hF_id⟩ := exists_doubling_fixedAt hF (by simp) hFixed0
  have hg_all : ∀ x : closedBall (0 : X) 1, g x.1 = f x := fun x ↦ by
    have hxR : x.1 ∈ closedBall (0 : X) R := by
      rw [mem_closedBall_zero_iff]
      have hx1 : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
      have hR1 : 1 < R := by simpa only [norm_zero, sub_zero] using hR
      exact hx1.trans hR1.le
    have hFx : F x = x.1 := hF_id x hxR
    have hgx := congrArg g hFx
    simpa only [F, AffineIsometryEquiv.apply_symm_apply] using hgx.symm
  refine ⟨g, hg_all, fun g' hg' ↦ ?_⟩
  have haff : g'.toAffineMap = g.toAffineMap := by
    refine AffineMap.eq_of_eqOn_open isOpen_ball ⟨0, mem_ball_self zero_lt_one⟩ fun x hx ↦ ?_
    have hx_mem : x ∈ closedBall (0 : X) 1 := ball_subset_closedBall hx
    change g' x = g x
    rw [hg' ⟨x, hx_mem⟩, hg_all ⟨x, hx_mem⟩]
  ext x
  exact congrArg (fun a : X →ᵃ[ℝ] Y ↦ a x) haff

/-- **Extension of Closed-Ball Isometries with Nonempty Interior**: if `0 < r` and
`f : closedBall x₀ r → Y` is an isometry between real normed spaces such that `Set.range f` has
nonempty interior, then `f` extends uniquely to an affine surjective isometry `g : X ≃ᵃⁱ[ℝ] Y`. -/
theorem existsUnique_affineIsometryEquiv_of_closedBall {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x₀ : X} {r : ℝ} (hr : 0 < r)
    {f : closedBall x₀ r → Y} (hf : Isometry f) (hint : (interior (range f)).Nonempty) :
    ∃! g : X ≃ᵃⁱ[ℝ] Y, ∀ x : closedBall x₀ r, g x.1 = f x := by
  obtain ⟨g₁, hg₁, -⟩ := existsUnique_affineIsometryEquiv_of_closedUnitBall
    (isometry_rescaleBallFun hr hf) (nonempty_interior_range_rescaleBallFun hr hint)
  let g : X ≃ᵃⁱ[ℝ] Y :=
    AffineIsometryEquiv.mk' (fun x ↦ g₁.linearIsometryEquiv (x - x₀) + r • g₁ 0)
      g₁.linearIsometryEquiv x₀ fun p ↦ by simp [vsub_eq_sub, vadd_eq_add]
  have hg : ∀ x : closedBall x₀ r, g x.1 = f x := by
    intro x
    have hu_mem : r⁻¹ • (x.1 - x₀) ∈ closedBall (0 : X) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      have hx' : ‖x.1 - x₀‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using x.2
      calc
        r⁻¹ * ‖x.1 - x₀‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hx' (inv_nonneg.mpr hr.le)
        _ = 1 := inv_mul_cancel₀ hr.ne'
    have hval := hg₁ ⟨r⁻¹ • (x.1 - x₀), hu_mem⟩
    have hg1_apply : g₁ (r⁻¹ • (x.1 - x₀)) =
        g₁.linearIsometryEquiv (r⁻¹ • (x.1 - x₀)) + g₁ 0 := by
      have hv := (g₁.map_vsub (r⁻¹ • (x.1 - x₀)) 0).symm
      rw [vsub_eq_sub, vsub_eq_sub, sub_zero] at hv
      exact eq_add_of_sub_eq hv
    have hf1_apply : rescaleBallFun hr f ⟨r⁻¹ • (x.1 - x₀), hu_mem⟩ = r⁻¹ • f x := by
      simp only [rescaleBallFun, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]
    rw [hg1_apply, hf1_apply] at hval
    have hrval := congrArg (r • ·) hval
    simp only [smul_add, ← map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul] at hrval
    exact hrval
  refine ⟨g, hg, fun g' hg' ↦ ?_⟩
  have haff : g'.toAffineMap = g.toAffineMap := by
    refine AffineMap.eq_of_eqOn_open isOpen_ball ⟨x₀, mem_ball_self hr⟩ fun x hx ↦ ?_
    have hx_mem : x ∈ closedBall x₀ r := ball_subset_closedBall hx
    change g' x = g x
    rw [hg' ⟨x, hx_mem⟩, hg ⟨x, hx_mem⟩]
  ext x
  exact congrArg (fun a : X →ᵃ[ℝ] Y ↦ a x) haff

end Lemma2

end NormedSpace

end Papers.arxiv_2308_03339
