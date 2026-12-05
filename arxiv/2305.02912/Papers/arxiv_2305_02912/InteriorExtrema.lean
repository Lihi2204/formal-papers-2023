module
/- Source paper attribution (adapted work):
   Authors: Keaton Coletti, Pawel Kalczynski, and Zvi Drezner.
   Title: "On the Combined Inverse-Square Effect of Multiple Point Sources in Multidimensional
   Space", arXiv:2305.02912 (v1), https://arxiv.org/abs/2305.02912v1.
   Copyright © 2023 Keaton Coletti, Pawel Kalczynski, and Zvi Drezner.
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 disclaimer of warranties).
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
   from the source preprint; nothing herein implies author or licensor endorsement. -/

public import Papers.arxiv_2305_02912.AxialSphere
public import Papers.arxiv_2305_02912.AssuredRadii
import Papers.arxiv_2305_02912.BoundaryExtrema
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Interior and Boundary Attainment of Global Extrema for the Axial Sphere Configuration

This file formalizes Theorem 2 (`\label{th2}`, `main.tex:192–194`) of Keaton Coletti, Pawel
Kalczynski, and Zvi Drezner, *On the Combined Inverse-Square Effect of Multiple Point Sources in
Multidimensional Space* (`arXiv:2305.02912v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `exists_interior_and_boundary_max_of_four_lt`: for every dimension `D > 4`, constructs two
  nonempty bounded open source-free regions `Ω₁` and `Ω₂` on which `axialInverseSquareEffect D` is
  non-constant and attains its global maximum on `closure Ω₁` strictly in the interior `Ω₁`
  (via a centered ball within `assuredDecreaseRadius D`) and on `closure Ω₂` exclusively on the
  boundary `frontier Ω₂` (via an off-center ball `B(2 e₁, 1 / 2)` where `∂J/∂x₁ < 0`).
- `exists_interior_and_boundary_min_of_lt_four`: for every dimension `0 < D < 4`, constructs
  nonempty bounded open source-free regions `Ω₁` and `Ω₂` on which `axialInverseSquareEffect D` is
  non-constant and attains its global minimum on `closure Ω₁` strictly in `Ω₁` (via a small
  centered ball within `assuredIncreaseRadius D`) and on `closure Ω₂` exclusively on `frontier Ω₂`.
- `theorem_two_witness`: joint dimensional instantiation of Theorem 2 at `D = 5` and `D = 3`.
-/

namespace Papers.arxiv_2305_02912

public section

open Filter InnerProductSpace

section TheoremTwo

variable {D : ℕ}

private noncomputable def offCenterBall (hD0 : 0 < D) : Set (EuclideanSpace ℝ (Fin D)) :=
  Metric.ball ((2 : ℝ) • EuclideanSpace.single ⟨0, hD0⟩ 1) (1 / 2)

private lemma disjoint_closure_offCenterBall (hD0 : 0 < D) :
    Disjoint (closure (offCenterBall hD0)) (Set.range (axialSphereSource D)) := by
  let c : EuclideanSpace ℝ (Fin D) := (2 : ℝ) • EuclideanSpace.single ⟨0, hD0⟩ 1
  change Disjoint (closure (Metric.ball c (1 / 2))) (Set.range (axialSphereSource D))
  rw [closure_ball c (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  refine Set.disjoint_left.mpr fun x hx ⟨i, hi⟩ ↦ ?_
  rw [← hi, Metric.mem_closedBall, dist_eq_norm] at hx
  have hc_norm : ‖c‖ = 2 := by
    simp only [c, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]; norm_num
  have htri := norm_le_insert' c (axialSphereSource D i)
  rw [hc_norm, norm_axialSphereSource, norm_sub_rev] at htri; linarith

private lemma partialDeriv_neg_on_offCenterBall (hD0 : 0 < D) {x : EuclideanSpace ℝ (Fin D)}
    (hx : x ∈ offCenterBall hD0) : partialDeriv ⟨0, hD0⟩ (axialInverseSquareEffect D) x < 0 := by
  let k₀ : Fin D := ⟨0, hD0⟩
  let c : EuclideanSpace ℝ (Fin D) := (2 : ℝ) • EuclideanSpace.single k₀ 1
  have hx_ne : ∀ i, x ≠ axialSphereSource D i := ne_source_of_mem_of_disjoint hx
    ((disjoint_closure_offCenterBall hD0).mono_left subset_closure)
  rw [funext (axialInverseSquareEffect_def D), partialDeriv_inverseSquareEffect hx_ne k₀]
  have hdist : ‖x - c‖ < 1 / 2 := by
    simpa [offCenterBall, c, k₀, Metric.mem_ball, dist_eq_norm] using hx
  have hsq : (x.ofLp k₀ - 2) ^ 2 ≤ ‖x - c‖ ^ 2 := by
    simpa only [PiLp.sub_apply, c, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte,
      mul_one] using coord_sq_le_norm_sq (x - c) k₀
  have hx_k0 : 3 / 2 < x.ofLp k₀ := by nlinarith [norm_nonneg (x - c)]
  refine Finset.sum_neg (fun i _ ↦ ?_) ⟨Sum.inl k₀, Finset.mem_univ _⟩
  have hs_le : (axialSphereSource D i).ofLp k₀ ≤ 1 / 2 := by
    rcases i with k | k <;>
      simp only [axialSphereSource_inl, axialSphereSource_inr, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply] <;> split_ifs <;> norm_num
  have hnum_neg : -2 * (x.ofLp k₀ - (axialSphereSource D i).ofLp k₀) * axialUnitWeight D i < 0 := by
    rw [axialUnitWeight_apply]; linarith
  exact div_neg_of_neg_of_pos hnum_neg
    (pow_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx_ne i))) 2) 2)

private lemma exists_ne_axialInverseSquareEffect_of_isOpen (hD0 : 0 < D)
    {Ω : Set (EuclideanSpace ℝ (Fin D))} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hdisj : Disjoint Ω (Set.range (axialSphereSource D))) :
    ∃ x ∈ Ω, ∃ y ∈ Ω, axialInverseSquareEffect D x ≠ axialInverseSquareEffect D y := by
  have : Nonempty (Fin D ⊕ Fin D) := ⟨Sum.inl ⟨0, hD0⟩⟩
  rw [funext (axialInverseSquareEffect_def D)]
  exact exists_ne_inverseSquareEffect_of_isOpen (fun _ ↦ by simp) hΩ hne hdisj

private lemma mem_frontier_offCenterBall_of_isExtrOn (hD0 : 0 < D) {x : EuclideanSpace ℝ (Fin D)}
    (hxcl : x ∈ closure (offCenterBall hD0))
    (hextr : IsExtrOn (axialInverseSquareEffect D) (closure (offCenterBall hD0)) x) :
    x ∈ frontier (offCenterBall hD0) := by
  have hopen : IsOpen (offCenterBall hD0) := Metric.isOpen_ball
  rw [frontier, hopen.interior_eq]; refine ⟨hxcl, fun hxin ↦ ?_⟩
  have hloc := (hextr.of_subset subset_closure).isLocalExtr (hopen.mem_nhds hxin)
  have hzero : partialDeriv ⟨0, hD0⟩ (axialInverseSquareEffect D) x = 0 := by
    rw [partialDeriv_def, hloc.fderiv_eq_zero, zero_apply]
  linarith [partialDeriv_neg_on_offCenterBall hD0 hxin]

private lemma exists_boundary_max_and_min (hD0 : 0 < D) :
    (∃ Ω₂ : Set (EuclideanSpace ℝ (Fin D)), IsOpen Ω₂ ∧ Ω₂.Nonempty ∧ Bornology.IsBounded Ω₂ ∧
      Disjoint (closure Ω₂) (Set.range (axialSphereSource D)) ∧
      (∃ x ∈ Ω₂, ∃ y ∈ Ω₂, axialInverseSquareEffect D x ≠ axialInverseSquareEffect D y) ∧
      (∃ x ∈ frontier Ω₂, IsMaxOn (axialInverseSquareEffect D) (closure Ω₂) x) ∧
      ∀ x ∈ closure Ω₂, IsMaxOn (axialInverseSquareEffect D) (closure Ω₂) x → x ∈ frontier Ω₂) ∧
    (∃ Ω₂ : Set (EuclideanSpace ℝ (Fin D)), IsOpen Ω₂ ∧ Ω₂.Nonempty ∧ Bornology.IsBounded Ω₂ ∧
      Disjoint (closure Ω₂) (Set.range (axialSphereSource D)) ∧
      (∃ x ∈ Ω₂, ∃ y ∈ Ω₂, axialInverseSquareEffect D x ≠ axialInverseSquareEffect D y) ∧
      (∃ x ∈ frontier Ω₂, IsMinOn (axialInverseSquareEffect D) (closure Ω₂) x) ∧
      ∀ x ∈ closure Ω₂, IsMinOn (axialInverseSquareEffect D) (closure Ω₂) x → x ∈ frontier Ω₂) := by
  have hne : (offCenterBall hD0).Nonempty :=
    ⟨(2 : ℝ) • EuclideanSpace.single ⟨0, hD0⟩ 1, Metric.mem_ball_self (by norm_num)⟩
  have hdisj := disjoint_closure_offCenterBall hD0
  have hnc := exists_ne_axialInverseSquareEffect_of_isOpen hD0 Metric.isOpen_ball hne
    (hdisj.mono_left subset_closure)
  have hcont : ContinuousOn (axialInverseSquareEffect D) (closure (offCenterBall hD0)) := by
    rw [funext (axialInverseSquareEffect_def D)]; exact continuousOn_inverseSquareEffect hdisj
  have hcomp : IsCompact (closure (offCenterBall hD0)) := Metric.isBounded_ball.isCompact_closure
  obtain ⟨xM, hxM_cl, hxM⟩ := hcomp.exists_isMaxOn hne.closure hcont
  obtain ⟨xm, hxm_cl, hxm⟩ := hcomp.exists_isMinOn hne.closure hcont
  exact ⟨⟨offCenterBall hD0, Metric.isOpen_ball, hne, Metric.isBounded_ball, hdisj, hnc,
      ⟨xM, mem_frontier_offCenterBall_of_isExtrOn hD0 hxM_cl hxM.isExtrOn, hxM⟩,
      fun x hx hmx ↦ mem_frontier_offCenterBall_of_isExtrOn hD0 hx hmx.isExtrOn⟩,
    ⟨offCenterBall hD0, Metric.isOpen_ball, hne, Metric.isBounded_ball, hdisj, hnc,
      ⟨xm, mem_frontier_offCenterBall_of_isExtrOn hD0 hxm_cl hxm.isExtrOn, hxm⟩,
      fun x hx hmn ↦ mem_frontier_offCenterBall_of_isExtrOn hD0 hx hmn.isExtrOn⟩⟩

/-- For `4 < D`, `axialInverseSquareEffect D` can attain its global maximum on `closure Ω` either
strictly in `Ω` or exclusively on `frontier Ω` of a nonempty bounded open source-free region `Ω`. -/
theorem exists_interior_and_boundary_max_of_four_lt (hD : 4 < D) :
    (∃ Ω₁ : Set (EuclideanSpace ℝ (Fin D)), IsOpen Ω₁ ∧ Ω₁.Nonempty ∧ Bornology.IsBounded Ω₁ ∧
      Disjoint (closure Ω₁) (Set.range (axialSphereSource D)) ∧
      (∃ x ∈ Ω₁, ∃ y ∈ Ω₁, axialInverseSquareEffect D x ≠ axialInverseSquareEffect D y) ∧
      (∃ x ∈ Ω₁, IsMaxOn (axialInverseSquareEffect D) (closure Ω₁) x) ∧
      ∀ x ∈ closure Ω₁, IsMaxOn (axialInverseSquareEffect D) (closure Ω₁) x → x ∈ Ω₁) ∧
    (∃ Ω₂ : Set (EuclideanSpace ℝ (Fin D)), IsOpen Ω₂ ∧ Ω₂.Nonempty ∧ Bornology.IsBounded Ω₂ ∧
      Disjoint (closure Ω₂) (Set.range (axialSphereSource D)) ∧
      (∃ x ∈ Ω₂, ∃ y ∈ Ω₂, axialInverseSquareEffect D x ≠ axialInverseSquareEffect D y) ∧
      (∃ x ∈ frontier Ω₂, IsMaxOn (axialInverseSquareEffect D) (closure Ω₂) x) ∧
      ∀ x ∈ closure Ω₂, IsMaxOn (axialInverseSquareEffect D) (closure Ω₂) x → x ∈ frontier Ω₂) := by
  have hD0 : 0 < D := by omega
  have hr0 : 0 < assuredDecreaseRadius D := (assuredDecreaseRadius_pos_and_lt_half hD).1
  obtain ⟨hdisj₁, hmax₀⟩ := isMaxOn_axialInverseSquareEffect_closure_ball hD hr0 le_rfl
  have h0_mem : (0 : EuclideanSpace ℝ (Fin D)) ∈ Metric.ball 0 (assuredDecreaseRadius D) :=
    Metric.mem_ball_self hr0
  exact ⟨⟨Metric.ball 0 (assuredDecreaseRadius D), Metric.isOpen_ball, ⟨0, h0_mem⟩,
      Metric.isBounded_ball, hdisj₁, exists_ne_axialInverseSquareEffect_of_isOpen hD0
        Metric.isOpen_ball ⟨0, h0_mem⟩ (hdisj₁.mono_left subset_closure),
      ⟨0, h0_mem, hmax₀⟩, fun x hx hmx ↦
        eq_zero_of_isMaxOn_axialInverseSquareEffect_closure_ball hD hr0 le_rfl hx hmx ▸ h0_mem⟩,
    (exists_boundary_max_and_min hD0).1⟩

/-- For `0 < D < 4`, `axialInverseSquareEffect D` can attain its global minimum on `closure Ω`
either strictly in `Ω` or exclusively on `frontier Ω` of a nonempty bounded open source-free `Ω`. -/
theorem exists_interior_and_boundary_min_of_lt_four (hD0 : 0 < D) (hD : D < 4) :
    (∃ Ω₁ : Set (EuclideanSpace ℝ (Fin D)), IsOpen Ω₁ ∧ Ω₁.Nonempty ∧ Bornology.IsBounded Ω₁ ∧
      Disjoint (closure Ω₁) (Set.range (axialSphereSource D)) ∧
      (∃ x ∈ Ω₁, ∃ y ∈ Ω₁, axialInverseSquareEffect D x ≠ axialInverseSquareEffect D y) ∧
      (∃ x ∈ Ω₁, IsMinOn (axialInverseSquareEffect D) (closure Ω₁) x) ∧
      ∀ x ∈ closure Ω₁, IsMinOn (axialInverseSquareEffect D) (closure Ω₁) x → x ∈ Ω₁) ∧
    (∃ Ω₂ : Set (EuclideanSpace ℝ (Fin D)), IsOpen Ω₂ ∧ Ω₂.Nonempty ∧ Bornology.IsBounded Ω₂ ∧
      Disjoint (closure Ω₂) (Set.range (axialSphereSource D)) ∧
      (∃ x ∈ Ω₂, ∃ y ∈ Ω₂, axialInverseSquareEffect D x ≠ axialInverseSquareEffect D y) ∧
      (∃ x ∈ frontier Ω₂, IsMinOn (axialInverseSquareEffect D) (closure Ω₂) x) ∧
      ∀ x ∈ closure Ω₂, IsMinOn (axialInverseSquareEffect D) (closure Ω₂) x → x ∈ frontier Ω₂) := by
  have hD3 : D ≤ 3 := by omega
  let r : ℝ := min (1 / 4) (assuredIncreaseRadius D)
  have hr0 : 0 < r := lt_min (by norm_num) (assuredIncreaseRadius_pos hD0 hD3)
  have hr_half : r < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hr_le : r ≤ assuredIncreaseRadius D := min_le_right _ _
  obtain ⟨hdisj₁, hmin₀⟩ := isMinOn_axialInverseSquareEffect_closure_ball hD0 hD3 hr0 hr_half hr_le
  have h0_mem : (0 : EuclideanSpace ℝ (Fin D)) ∈ Metric.ball 0 r := Metric.mem_ball_self hr0
  exact ⟨⟨Metric.ball 0 r, Metric.isOpen_ball, ⟨0, h0_mem⟩, Metric.isBounded_ball, hdisj₁,
      exists_ne_axialInverseSquareEffect_of_isOpen hD0 Metric.isOpen_ball ⟨0, h0_mem⟩
        (hdisj₁.mono_left subset_closure),
      ⟨0, h0_mem, hmin₀⟩, fun x hx hmn ↦
        eq_zero_of_isMinOn_axialInverseSquareEffect_closure_ball hD0 hD3 hr0 hr_half hr_le hx hmn ▸
          h0_mem⟩,
    (exists_boundary_max_and_min hD0).2⟩

/-- Concrete dimensional instantiation of Theorem 2 at `D = 5` (interior and boundary global
maxima) and `D = 3` (interior and boundary global minima). -/
theorem theorem_two_witness :
    ((∃ Ω₁ : Set (EuclideanSpace ℝ (Fin 5)), IsOpen Ω₁ ∧ Ω₁.Nonempty ∧ Bornology.IsBounded Ω₁ ∧
        Disjoint (closure Ω₁) (Set.range (axialSphereSource 5)) ∧
        (∃ x ∈ Ω₁, ∃ y ∈ Ω₁, axialInverseSquareEffect 5 x ≠ axialInverseSquareEffect 5 y) ∧
        (∃ x ∈ Ω₁, IsMaxOn (axialInverseSquareEffect 5) (closure Ω₁) x) ∧
        ∀ x ∈ closure Ω₁, IsMaxOn (axialInverseSquareEffect 5) (closure Ω₁) x → x ∈ Ω₁) ∧
      (∃ Ω₂ : Set (EuclideanSpace ℝ (Fin 5)), IsOpen Ω₂ ∧ Ω₂.Nonempty ∧ Bornology.IsBounded Ω₂ ∧
        Disjoint (closure Ω₂) (Set.range (axialSphereSource 5)) ∧
        (∃ x ∈ Ω₂, ∃ y ∈ Ω₂, axialInverseSquareEffect 5 x ≠ axialInverseSquareEffect 5 y) ∧
        (∃ x ∈ frontier Ω₂, IsMaxOn (axialInverseSquareEffect 5) (closure Ω₂) x) ∧
        ∀ x ∈ closure Ω₂, IsMaxOn (axialInverseSquareEffect 5) (closure Ω₂) x → x ∈ frontier Ω₂)) ∧
    ((∃ Ω₁ : Set (EuclideanSpace ℝ (Fin 3)), IsOpen Ω₁ ∧ Ω₁.Nonempty ∧ Bornology.IsBounded Ω₁ ∧
        Disjoint (closure Ω₁) (Set.range (axialSphereSource 3)) ∧
        (∃ x ∈ Ω₁, ∃ y ∈ Ω₁, axialInverseSquareEffect 3 x ≠ axialInverseSquareEffect 3 y) ∧
        (∃ x ∈ Ω₁, IsMinOn (axialInverseSquareEffect 3) (closure Ω₁) x) ∧
        ∀ x ∈ closure Ω₁, IsMinOn (axialInverseSquareEffect 3) (closure Ω₁) x → x ∈ Ω₁) ∧
      (∃ Ω₂ : Set (EuclideanSpace ℝ (Fin 3)), IsOpen Ω₂ ∧ Ω₂.Nonempty ∧ Bornology.IsBounded Ω₂ ∧
        Disjoint (closure Ω₂) (Set.range (axialSphereSource 3)) ∧
        (∃ x ∈ Ω₂, ∃ y ∈ Ω₂, axialInverseSquareEffect 3 x ≠ axialInverseSquareEffect 3 y) ∧
        (∃ x ∈ frontier Ω₂, IsMinOn (axialInverseSquareEffect 3) (closure Ω₂) x) ∧
        ∀ x ∈ closure Ω₂, IsMinOn (axialInverseSquareEffect 3) (closure Ω₂) x → x ∈ frontier Ω₂)) :=
  ⟨exists_interior_and_boundary_max_of_four_lt (by decide),
    exists_interior_and_boundary_min_of_lt_four (by decide) (by decide)⟩

/-- Summary of Section 4 Conclusions (`main.tex:249–254`):
(1) for `D ≤ 4`, global maxima on `closure Ω` lie exclusively on `frontier Ω`;
(2) for `4 ≤ D` (with `Ω` bounded), global minima on `closure Ω` lie exclusively on `frontier Ω`;
(3) for `4 < D`, global maxima can be attained strictly in the interior `Ω`;
(4) for `0 < D < 4`, global minima can be attained strictly in the interior `Ω`. -/
theorem conclusions_summary :
    (∀ {D : ℕ} {ι : Type*} [Fintype ι] {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ}
        {Ω : Set (EuclideanSpace ℝ (Fin D))},
        (∀ i, 0 < w i) → IsOpen Ω → Disjoint (closure Ω) (Set.range S) →
        (∃ x ∈ Ω, ∃ y ∈ Ω, inverseSquareEffect S w x ≠ inverseSquareEffect S w y) → D ≤ 4 →
        (∃ x ∈ frontier Ω, IsMaxOn (inverseSquareEffect S w) (closure Ω) x) ∧
          ∀ x ∈ closure Ω, IsMaxOn (inverseSquareEffect S w) (closure Ω) x → x ∈ frontier Ω) ∧
    (∀ {D : ℕ} {ι : Type*} [Fintype ι] {S : ι → EuclideanSpace ℝ (Fin D)} {w : ι → ℝ}
        {Ω : Set (EuclideanSpace ℝ (Fin D))},
        (∀ i, 0 < w i) → IsOpen Ω → Bornology.IsBounded Ω →
        Disjoint (closure Ω) (Set.range S) →
        (∃ x ∈ Ω, ∃ y ∈ Ω, inverseSquareEffect S w x ≠ inverseSquareEffect S w y) → 4 ≤ D →
        (∃ x ∈ frontier Ω, IsMinOn (inverseSquareEffect S w) (closure Ω) x) ∧
          ∀ x ∈ closure Ω, IsMinOn (inverseSquareEffect S w) (closure Ω) x → x ∈ frontier Ω) ∧
    (∀ {D : ℕ}, 4 < D →
        ∃ Ω : Set (EuclideanSpace ℝ (Fin D)), IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
          Disjoint (closure Ω) (Set.range (axialSphereSource D)) ∧
          (∃ x ∈ Ω, ∃ y ∈ Ω, axialInverseSquareEffect D x ≠ axialInverseSquareEffect D y) ∧
          (∃ x ∈ Ω, IsMaxOn (axialInverseSquareEffect D) (closure Ω) x) ∧
          ∀ x ∈ closure Ω, IsMaxOn (axialInverseSquareEffect D) (closure Ω) x → x ∈ Ω) ∧
    (∀ {D : ℕ}, 0 < D → D < 4 →
        ∃ Ω : Set (EuclideanSpace ℝ (Fin D)), IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
          Disjoint (closure Ω) (Set.range (axialSphereSource D)) ∧
          (∃ x ∈ Ω, ∃ y ∈ Ω, axialInverseSquareEffect D x ≠ axialInverseSquareEffect D y) ∧
          (∃ x ∈ Ω, IsMinOn (axialInverseSquareEffect D) (closure Ω) x) ∧
          ∀ x ∈ closure Ω, IsMinOn (axialInverseSquareEffect D) (closure Ω) x → x ∈ Ω) :=
  ⟨fun hw hΩ hdisj hnc hD ↦ exists_mem_frontier_isMaxOn_inverseSquareEffect hw hΩ hdisj hnc hD,
   fun hw hΩ hbdd hdisj hnc hD ↦
     exists_mem_frontier_isMinOn_inverseSquareEffect hw hΩ hbdd hdisj hnc hD,
   fun hD ↦ (exists_interior_and_boundary_max_of_four_lt hD).1,
   fun hD0 hD ↦ (exists_interior_and_boundary_min_of_lt_four hD0 hD).1⟩

end TheoremTwo

end

end Papers.arxiv_2305_02912
