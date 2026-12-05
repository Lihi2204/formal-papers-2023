module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristina Topalova, Nadia Zlateva,
   "Simultaneous perturbed minimization of a convergent sequence of functions",
   arXiv:2310.19749, https://arxiv.org/abs/2310.19749, DOI:
   https://doi.org/10.1080/02331934.2024.2386112. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
public import Papers.arxiv_2310_19749.Lemmata
public import TauCeti.Topology.ContinuousMap.Bounded.UniformContinuous

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Abstract Perturbation Spaces and Bounded Lipschitz Perturbations

Abstract perturbation spaces on pseudometric spaces (`IsPerturbationSpace`), the generic
Baire-category theorem proving that perturbations yielding strong minima form a dense $G_\delta$
subset on complete metric spaces, and the canonical Banach perturbation space $\mathcal{P}_2$ of
bounded Lipschitz functions (`BoundedLipschitzFunction`).

## Main declarations

- `Papers.arxiv_2310_19749.IsPerturbationSpace`: perturbation space predicate requiring a Banach
  space `P` linearly embedded into bounded uniformly continuous real functions on `X` whose norm
  dominates the uniform norm and which admits localized small-diameter bumps.
- `Papers.arxiv_2310_19749.dense_isGδ_isStrongMinAt`: Baire-category theorem showing that the
  set of perturbations `g : P` for which `f + ι g` attains a strong minimum on `X` is a dense
  $G_\delta$ subset of `P`.
- `Papers.arxiv_2310_19749.exists_norm_le_isStrongMinAt`: existence of a perturbation `g : P`
  with `‖g‖ ≤ ε` for which `f + ι g` attains a strong minimum.
- `Papers.arxiv_2310_19749.BoundedLipschitzFunction`: Banach space $\mathcal{P}_2$ of bounded
  Lipschitz functions on a pseudometric space `X` under
  `‖g‖ = ‖(g : X →ᵇ ℝ)‖ + Metric.lipschitzSeminorm (g : X → ℝ)`.
- `Papers.arxiv_2310_19749.BoundedLipschitzFunction.isPerturbationSpace`: proof that
  $\mathcal{P}_2$ is a perturbation space on any pseudometric space `X`.

## Source correspondence

- `main.tex`: Section 3 (`pert_sp`, `thm:perturb-min`, and the
  space $\mathcal{P}_2$ from lines 308–339).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped BoundedContinuousFunction NNReal

namespace Papers.arxiv_2310_19749

open VariationalAnalysis

section AbstractPerturbation

private lemma lowerSemicontinuous_add_real {X : Type*} [TopologicalSpace X] {f : X → EReal}
    (hf_lsc : LowerSemicontinuous f) (hf_bdd : IsRealBoundedBelow f)
    {g : X → ℝ} (hg_cont : Continuous g) :
    LowerSemicontinuous (fun y ↦ f y + (g y : EReal)) := by
  intro x a ha
  change a < f x + (g x : EReal) at ha
  induction a with
  | bot =>
    refine Eventually.of_forall fun y ↦ ?_
    change ⊥ < f y + (g y : EReal)
    rw [bot_lt_iff_ne_bot]
    exact EReal.add_ne_bot_iff.mpr ⟨hf_bdd.ne_bot y, EReal.coe_ne_bot (g y)⟩
  | top =>
    exact absurd ha le_top.not_gt
  | coe r =>
    have hfx_gt : ((r - g x : ℝ) : EReal) < f x := by
      cases hx : f x with
      | bot =>
        rw [hx, EReal.bot_add] at ha
        exact absurd ha bot_le.not_gt
      | top => exact EReal.coe_lt_top (r - g x)
      | coe s =>
        rw [hx, ← EReal.coe_add, EReal.coe_lt_coe_iff] at ha
        rw [EReal.coe_lt_coe_iff]
        linarith
    obtain ⟨t, hlt_t, ht_fx⟩ := EReal.lt_iff_exists_real_btwn.mp hfx_gt
    rw [EReal.coe_lt_coe_iff] at hlt_t
    have hf_ev : ∀ᶠ y in 𝓝 x, (t : EReal) < f y := hf_lsc x (t : EReal) ht_fx
    have hg_ev : ∀ᶠ y in 𝓝 x, r - t < g y :=
      hg_cont.continuousAt (x := x) (Ioi_mem_nhds (by linarith))
    refine (hf_ev.and hg_ev).mono fun y ⟨hfy, hgy⟩ ↦ ?_
    change (r : EReal) < f y + (g y : EReal)
    have hr_eq : (r : EReal) = (t : EReal) + ((r - t : ℝ) : EReal) := by
      rw [← EReal.coe_add]
      congr 1
      ring
    rw [hr_eq]
    exact EReal.add_lt_add hfy (EReal.coe_lt_coe_iff.mpr hgy)

private lemma isFiniteProper_add_real {X : Type*} {f : X → EReal}
    (hf_prop : IsFiniteProper f) (g : X → ℝ) :
    IsFiniteProper (fun y ↦ f y + (g y : EReal)) := by
  obtain ⟨x₀, hx₀⟩ := hf_prop
  exact ⟨x₀, EReal.add_ne_bot_iff.mpr ⟨hx₀.1, EReal.coe_ne_bot _⟩,
    EReal.add_ne_top hx₀.2 (EReal.coe_ne_top _)⟩

private lemma isRealBoundedBelow_add_real {X : Type*} [TopologicalSpace X] {f : X → EReal}
    (hf_bdd : IsRealBoundedBelow f) (g : X →ᵇ ℝ) :
    IsRealBoundedBelow (fun y ↦ f y + ((g y : ℝ) : EReal)) := by
  obtain ⟨m, hm⟩ := hf_bdd
  refine ⟨m - ‖g‖, fun y ↦ ?_⟩
  have h1 := hm y
  have h2 : -‖g‖ ≤ g y := (abs_le.mp (g.norm_coe_le_norm y)).1
  have h3 : ((m - ‖g‖ : ℝ) : EReal) ≤ (m : EReal) + ((g y : ℝ) : EReal) := by
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  exact h3.trans (add_le_add h1 le_rfl)

/-- A Banach space `P` linearly embedded via `ι` into bounded uniformly continuous real functions
on a pseudometric space `X` is a perturbation space if:
(i) `P` is complete (`CompleteSpace P`) and `‖·‖` dominates the supremum norm:
`∃ c > 0, ∀ g x, |(ι g : X →ᵇ ℝ) x| ≤ c * ‖g‖`; and
(ii) for every `ε > 0` there is `δ > 0` such that every `x : X` admits `g : P` with `‖g‖ ≤ ε`,
`x ∈ epsMinimaSet (fun y ↦ ((ι g : X →ᵇ ℝ) y : EReal)) δ`, and
`Metric.ediam (epsMinimaSet (fun y ↦ ((ι g : X →ᵇ ℝ) y : EReal)) (3 * δ)) ≤ ENNReal.ofReal ε`. -/
def IsPerturbationSpace (X P : Type*) [PseudoMetricSpace X]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (ι : P →ₗ[ℝ] BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ) : Prop :=
  CompleteSpace P ∧
    (∃ c : ℝ, 0 < c ∧ ∀ (g : P) (x : X), |((ι g : X →ᵇ ℝ) x)| ≤ c * ‖g‖) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ∃ g : P,
      ‖g‖ ≤ ε ∧
      x ∈ epsMinimaSet (fun y ↦ (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) δ ∧
      Metric.ediam (epsMinimaSet (fun y ↦ (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) (3 * δ)) ≤
        ENNReal.ofReal ε

/-- Definitional unfolding of `IsPerturbationSpace`. -/
theorem isPerturbationSpace_def (X P : Type*) [PseudoMetricSpace X]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (ι : P →ₗ[ℝ] BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ) :
    IsPerturbationSpace X P ι =
      (CompleteSpace P ∧
        (∃ c : ℝ, 0 < c ∧ ∀ (g : P) (x : X), |((ι g : X →ᵇ ℝ) x)| ≤ c * ‖g‖) ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ∃ g : P,
          ‖g‖ ≤ ε ∧
          x ∈ epsMinimaSet (fun y ↦ (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) δ ∧
          Metric.ediam (epsMinimaSet (fun y ↦ (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) (3 * δ)) ≤
            ENNReal.ofReal ε) :=
  rfl

private def strongMinOpenSet {X P : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (ι : P →ₗ[ℝ] BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ)
    (f : X → EReal) (n : ℕ) : Set P :=
  {g : P | ∃ t : ℝ, 0 < t ∧
    Metric.ediam (epsMinimaSet (fun y ↦ f y + (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) t) <
      ENNReal.ofReal (1 / ((n : ℝ) + 1))}

private lemma isOpen_strongMinOpenSet {X P : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : P →ₗ[ℝ] BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ}
    (hdom : ∃ c : ℝ, 0 < c ∧ ∀ (g : P) (x : X), |((ι g : X →ᵇ ℝ) x)| ≤ c * ‖g‖)
    {f : X → EReal} (hf_prop : IsFiniteProper f) (hf_bdd : IsRealBoundedBelow f) (n : ℕ) :
    IsOpen (strongMinOpenSet ι f n) := by
  obtain ⟨c, hc_pos, hc_bound⟩ := hdom
  rw [Metric.isOpen_iff]
  rintro g ⟨t, ht_pos, ht_diam⟩
  let β : ℝ := t / 3
  have hβ_pos : 0 < β := by positivity
  refine ⟨β / (2 * c), by positivity, fun g' hg' ↦ ?_⟩
  let h : P := g' - g
  have hh_norm : ‖h‖ < β / (2 * c) := by
    rw [Metric.mem_ball, dist_eq_norm] at hg'
    exact hg'
  have h_osc : ∀ x y : X, ((ι h : X →ᵇ ℝ) x) - ((ι h : X →ᵇ ℝ) y) ≤ β := by
    intro x y
    have hx : |((ι h : X →ᵇ ℝ) x)| ≤ c * ‖h‖ := hc_bound h x
    have hy : |((ι h : X →ᵇ ℝ) y)| ≤ c * ‖h‖ := hc_bound h y
    have hc_mul : c * ‖h‖ < c * (β / (2 * c)) := mul_lt_mul_of_pos_left hh_norm hc_pos
    have hc_half : c * (β / (2 * c)) = β / 2 := by
      field_simp [hc_pos.ne']
    linarith [(abs_le.mp hx).2, (abs_le.mp hy).1]
  have h_univ : epsMinimaSet (fun y ↦ (((ι h : X →ᵇ ℝ) y : ℝ) : EReal)) β = univ :=
    epsMinimaSet_real_eq_univ_of_sub_le h_osc
  let fg : X → EReal := fun y ↦ f y + (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)
  have hfg_prop : IsFiniteProper fg := isFiniteProper_add_real hf_prop (ι g : X →ᵇ ℝ)
  have hfg_bdd : IsRealBoundedBelow fg := isRealBoundedBelow_add_real hf_bdd (ι g : X →ᵇ ℝ)
  have hh_bdd : IsRealBoundedBelow fun y ↦ (((ι h : X →ᵇ ℝ) y : ℝ) : EReal) :=
    ⟨-(c * ‖h‖), fun y ↦ EReal.coe_le_coe_iff.mpr (abs_le.mp (hc_bound h y)).1⟩
  have hne : (epsMinimaSet fg β ∩
      epsMinimaSet (fun y ↦ (((ι h : X →ᵇ ℝ) y : ℝ) : EReal)) β).Nonempty := by
    rw [h_univ, inter_univ]
    exact epsMinimaSet_nonempty hfg_prop hfg_bdd hβ_pos
  have hsub : epsMinimaSet (fun y ↦ fg y + (((ι h : X →ᵇ ℝ) y : ℝ) : EReal)) β ⊆
      epsMinimaSet fg (3 * β) :=
    (epsMinimaSet_add_real_subset hfg_prop hfg_bdd hh_bdd hβ_pos hne).trans inter_subset_left
  have hsum_eq : (fun y ↦ fg y + (((ι h : X →ᵇ ℝ) y : ℝ) : EReal)) =
      fun y ↦ f y + (((ι g' : X →ᵇ ℝ) y : ℝ) : EReal) := by
    ext y
    have hlin : (ι g' : X →ᵇ ℝ) y = (ι g : X →ᵇ ℝ) y + (ι h : X →ᵇ ℝ) y := by
      have hadd : g' = g + h := (add_sub_cancel g g').symm
      rw [hadd, map_add]
      rfl
    rw [hlin, EReal.coe_add, add_assoc]
  rw [hsum_eq] at hsub
  have h3β : 3 * β = t := by
    dsimp [β]
    ring
  rw [h3β] at hsub
  exact ⟨β, hβ_pos, (Metric.ediam_mono hsub).trans_lt ht_diam⟩

private lemma dense_strongMinOpenSet {X P : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : P →ₗ[ℝ] BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ}
    (hP : IsPerturbationSpace X P ι)
    {f : X → EReal} (hf_prop : IsFiniteProper f) (hf_bdd : IsRealBoundedBelow f) (n : ℕ) :
    Dense (strongMinOpenSet ι f n) := by
  obtain ⟨_, ⟨c, _, hc_bound⟩, h_bump⟩ := hP
  rw [Metric.dense_iff]
  intro h_pt r hr
  let ε : ℝ := min (r / 2) (1 / (2 * ((n : ℝ) + 1)))
  have hε_pos : 0 < ε := lt_min (half_pos hr) (by positivity)
  have hε_lt_r : ε < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hε_lt_inv : ε < 1 / ((n : ℝ) + 1) := by
    refine (min_le_right _ _).trans_lt ?_
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    nlinarith [div_mul_cancel₀ (1 : ℝ) h1.ne',
      div_mul_cancel₀ (1 : ℝ) (by positivity : 2 * ((n : ℝ) + 1) ≠ 0)]
  obtain ⟨δ, hδ_pos, h_exists⟩ := h_bump ε hε_pos
  let fh : X → EReal := fun y ↦ f y + (((ι h_pt : X →ᵇ ℝ) y : ℝ) : EReal)
  have hfh_prop : IsFiniteProper fh := isFiniteProper_add_real hf_prop (ι h_pt : X →ᵇ ℝ)
  have hfh_bdd : IsRealBoundedBelow fh := isRealBoundedBelow_add_real hf_bdd (ι h_pt : X →ᵇ ℝ)
  obtain ⟨x, hx⟩ := epsMinimaSet_nonempty hfh_prop hfh_bdd hδ_pos
  obtain ⟨g, hg_norm, hg_min, hg_diam⟩ := h_exists x
  have hg_bdd : IsRealBoundedBelow fun y ↦ (((ι g : X →ᵇ ℝ) y : ℝ) : EReal) :=
    ⟨-(c * ‖g‖), fun y ↦ EReal.coe_le_coe_iff.mpr (abs_le.mp (hc_bound g y)).1⟩
  have hne : (epsMinimaSet fh δ ∩
      epsMinimaSet (fun y ↦ (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) δ).Nonempty :=
    ⟨x, hx, hg_min⟩
  have hsub : epsMinimaSet (fun y ↦ fh y + (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) δ ⊆
      epsMinimaSet (fun y ↦ (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) (3 * δ) :=
    (epsMinimaSet_add_real_subset hfh_prop hfh_bdd hg_bdd hδ_pos hne).trans inter_subset_right
  have hsum_eq : (fun y ↦ fh y + (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) =
      fun y ↦ f y + (((ι (h_pt + g) : X →ᵇ ℝ) y : ℝ) : EReal) := by
    ext y
    have hlin : (ι (h_pt + g) : X →ᵇ ℝ) y = (ι h_pt : X →ᵇ ℝ) y + (ι g : X →ᵇ ℝ) y := by
      rw [map_add]
      rfl
    rw [hlin, EReal.coe_add, add_assoc]
  rw [hsum_eq] at hsub
  have h_mem_open : h_pt + g ∈ strongMinOpenSet ι f n :=
    ⟨δ, hδ_pos, (Metric.ediam_mono hsub).trans_lt
      (hg_diam.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hε_lt_inv))⟩
  refine ⟨h_pt + g, ?_, h_mem_open⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  exact hg_norm.trans_lt hε_lt_r

/-- On a complete metric space `X`, for any perturbation space `(P, ι)` and any finitely proper,
lower semicontinuous, real-bounded-below functional `f : X → EReal`, the set of all `g : P` for
which `f + ι g` attains a strong minimum on `X` is a dense $G_\delta$ subset of `P`. -/
theorem dense_isGδ_isStrongMinAt {X P : Type*} [MetricSpace X] [CompleteSpace X]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : P →ₗ[ℝ] BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ}
    (hP : IsPerturbationSpace X P ι)
    {f : X → EReal} (hf_prop : IsFiniteProper f) (hf_bdd : IsRealBoundedBelow f)
    (hf_lsc : LowerSemicontinuous f) :
    IsGδ {g : P | ∃ x : X,
        IsStrongMinAt (fun y ↦ f y + (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) x} ∧
      Dense {g : P | ∃ x : X,
        IsStrongMinAt (fun y ↦ f y + (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) x} := by
  let _ : CompleteSpace P := hP.1
  let S : Set P := {g : P | ∃ x : X,
    IsStrongMinAt (fun y ↦ f y + (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) x}
  let U : Set P := ⋂ n : ℕ, strongMinOpenSet ι f n
  have hSU : S = U := by
    ext g
    simp only [S, U, mem_ofPred_eq, mem_iInter]
    have hfg_prop := isFiniteProper_add_real hf_prop (ι g : X →ᵇ ℝ)
    have hfg_bdd := isRealBoundedBelow_add_real hf_bdd (ι g : X →ᵇ ℝ)
    constructor
    · rintro ⟨x₀, hx₀⟩
      exact forall_exists_ediam_epsMinimaSet_lt_of_isStrongMinAt hfg_prop hfg_bdd hx₀
    · intro hg
      exact exists_isStrongMinAt_of_forall_exists_ediam_epsMinimaSet_lt hfg_prop hfg_bdd
        (lowerSemicontinuous_add_real hf_lsc hf_bdd (ι g : X →ᵇ ℝ).continuous) hg
  have h_open : ∀ n : ℕ, IsOpen (strongMinOpenSet ι f n) :=
    isOpen_strongMinOpenSet hP.2.1 hf_prop hf_bdd
  have h_dense : ∀ n : ℕ, Dense (strongMinOpenSet ι f n) :=
    dense_strongMinOpenSet hP hf_prop hf_bdd
  change IsGδ S ∧ Dense S
  rw [hSU]
  exact ⟨IsGδ.iInter_of_isOpen h_open, dense_iInter_of_isOpen_nat h_open h_dense⟩

/-- For every `ε > 0`, there is `g : P` with `‖g‖ ≤ ε` such that `f + ι g` attains a strong
minimum on `X`. -/
theorem exists_norm_le_isStrongMinAt {X P : Type*} [MetricSpace X] [CompleteSpace X]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : P →ₗ[ℝ] BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ}
    (hP : IsPerturbationSpace X P ι)
    {f : X → EReal} (hf_prop : IsFiniteProper f) (hf_bdd : IsRealBoundedBelow f)
    (hf_lsc : LowerSemicontinuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : P, ‖g‖ ≤ ε ∧
      ∃ x : X, IsStrongMinAt (fun y ↦ f y + (((ι g : X →ᵇ ℝ) y : ℝ) : EReal)) x := by
  obtain ⟨_, hS_dense⟩ := dense_isGδ_isStrongMinAt hP hf_prop hf_bdd hf_lsc
  obtain ⟨g, hg_ball, hgS⟩ := Metric.dense_iff.mp hS_dense 0 ε hε
  rw [Metric.mem_ball, dist_zero_right] at hg_ball
  exact ⟨g, hg_ball.le, hgS⟩

end AbstractPerturbation

section BoundedLipschitzSpace

/-- The Banach space $\mathcal{P}_2$ of all bounded Lipschitz real functions on a pseudometric
space `X`, equipped with the norm
`‖g‖ = ‖(g : X →ᵇ ℝ)‖ + Metric.lipschitzSeminorm (g : X → ℝ)`. -/
structure BoundedLipschitzFunction (X : Type*) [PseudoMetricSpace X] where
  /-- Underlying bounded continuous function paired with its global Lipschitz property. -/
  val : { f : X →ᵇ ℝ // Metric.IsLipschitz (f : X → ℝ) }

namespace BoundedLipschitzFunction

section BasicAPI

variable {X : Type*} [PseudoMetricSpace X]

/-- `FunLike` coercion sending `g : BoundedLipschitzFunction X` to `X → ℝ`. -/
instance instFunLike : FunLike (BoundedLipschitzFunction X) X ℝ where
  coe f := f.val.1
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact Subtype.ext (DFunLike.coe_injective h)

/-- Extensionality for bounded Lipschitz functions via pointwise equality. -/
@[ext]
theorem ext {f g : BoundedLipschitzFunction X} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Construct a `BoundedLipschitzFunction X` from `f : X →ᵇ ℝ` and a global Lipschitz proof. -/
def mkOfIsLipschitz (f : X →ᵇ ℝ) (hf : Metric.IsLipschitz (f : X → ℝ)) :
    BoundedLipschitzFunction X :=
  ⟨⟨f, hf⟩⟩

/-- Underlying bounded continuous function of `g : BoundedLipschitzFunction X`. -/
def toBoundedContinuousFunction (g : BoundedLipschitzFunction X) : X →ᵇ ℝ :=
  g.val.1

@[simp]
lemma coe_toBoundedContinuousFunction (g : BoundedLipschitzFunction X) :
    ((g.toBoundedContinuousFunction : X →ᵇ ℝ) : X → ℝ) = g :=
  rfl

@[simp]
lemma toBoundedContinuousFunction_apply (g : BoundedLipschitzFunction X) (x : X) :
    g.toBoundedContinuousFunction x = g x :=
  rfl

/-- Every `g : BoundedLipschitzFunction X` is globally Lipschitz. -/
theorem isLipschitz (g : BoundedLipschitzFunction X) : Metric.IsLipschitz (g : X → ℝ) :=
  g.val.2

/-- Every `g : BoundedLipschitzFunction X` is uniformly continuous. -/
theorem uniformContinuous (g : BoundedLipschitzFunction X) : UniformContinuous (g : X → ℝ) :=
  g.isLipschitz.uniformContinuous

/-- Construct a `BoundedLipschitzFunction X` directly from a function `f : X → ℝ` with uniform
bound `‖f x‖ ≤ C` and `LipschitzWith L f`. -/
noncomputable def mkOfBoundedLipschitz (f : X → ℝ) {C : ℝ} {L : ℝ≥0}
    (hfC : ∀ x : X, |f x| ≤ C) (hfL : LipschitzWith L f) : BoundedLipschitzFunction X :=
  mkOfIsLipschitz
    (BoundedContinuousFunction.ofNormedAddCommGroup f hfL.continuous C hfC)
    hfL.isLipschitz

@[simp]
lemma mkOfBoundedLipschitz_apply (f : X → ℝ) {C : ℝ} {L : ℝ≥0}
    (hfC : ∀ x : X, |f x| ≤ C) (hfL : LipschitzWith L f) (x : X) :
    mkOfBoundedLipschitz f hfC hfL x = f x :=
  rfl

/-- Zero bounded Lipschitz function. -/
instance instZero : Zero (BoundedLipschitzFunction X) where
  zero := mkOfIsLipschitz 0 Metric.isLipschitz_zero

/-- Pointwise sum of two bounded Lipschitz functions. -/
instance instAdd : Add (BoundedLipschitzFunction X) where
  add f g := mkOfIsLipschitz (f.toBoundedContinuousFunction + g.toBoundedContinuousFunction)
    (f.isLipschitz.add g.isLipschitz)

/-- Pointwise negation of a bounded Lipschitz function. -/
noncomputable instance instNeg : Neg (BoundedLipschitzFunction X) where
  neg f := mkOfIsLipschitz (-f.toBoundedContinuousFunction) f.isLipschitz.neg

/-- Pointwise difference of two bounded Lipschitz functions. -/
noncomputable instance instSub : Sub (BoundedLipschitzFunction X) where
  sub f g := mkOfIsLipschitz (f.toBoundedContinuousFunction - g.toBoundedContinuousFunction)
    (f.isLipschitz.sub g.isLipschitz)

/-- Real scalar multiplication on bounded Lipschitz functions. -/
instance instSMul : SMul ℝ (BoundedLipschitzFunction X) where
  smul c f := mkOfIsLipschitz (c • f.toBoundedContinuousFunction) (f.isLipschitz.smul c)

@[simp] lemma zero_apply (x : X) : (0 : BoundedLipschitzFunction X) x = 0 := rfl
@[simp] lemma add_apply (f g : BoundedLipschitzFunction X) (x : X) : (f + g) x = f x + g x := rfl
@[simp] lemma neg_apply (f : BoundedLipschitzFunction X) (x : X) : (-f) x = -f x := rfl
@[simp] lemma sub_apply (f g : BoundedLipschitzFunction X) (x : X) : (f - g) x = f x - g x := rfl
@[simp] lemma smul_apply (c : ℝ) (f : BoundedLipschitzFunction X) (x : X) :
    (c • f) x = c * f x :=
  rfl

@[simp] lemma toBoundedContinuousFunction_zero :
    (0 : BoundedLipschitzFunction X).toBoundedContinuousFunction = 0 := rfl
@[simp] lemma toBoundedContinuousFunction_add (f g : BoundedLipschitzFunction X) :
    (f + g).toBoundedContinuousFunction =
      f.toBoundedContinuousFunction + g.toBoundedContinuousFunction := rfl
@[simp] lemma toBoundedContinuousFunction_neg (f : BoundedLipschitzFunction X) :
    (-f).toBoundedContinuousFunction = -f.toBoundedContinuousFunction := rfl
@[simp] lemma toBoundedContinuousFunction_sub (f g : BoundedLipschitzFunction X) :
    (f - g).toBoundedContinuousFunction =
      f.toBoundedContinuousFunction - g.toBoundedContinuousFunction := rfl
@[simp] lemma toBoundedContinuousFunction_smul (c : ℝ) (f : BoundedLipschitzFunction X) :
    (c • f).toBoundedContinuousFunction = c • f.toBoundedContinuousFunction := rfl

/-- Additive commutative group structure on `BoundedLipschitzFunction X`. -/
noncomputable instance instAddCommGroup : AddCommGroup (BoundedLipschitzFunction X) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext x; exact add_assoc (a x) (b x) (c x)
  zero_add a := by ext x; exact zero_add (a x)
  add_zero a := by ext x; exact add_zero (a x)
  neg_add_cancel a := by ext x; exact neg_add_cancel (a x)
  add_comm a b := by ext x; exact add_comm (a x) (b x)
  sub_eq_add_neg a b := by ext x; exact sub_eq_add_neg (a x) (b x)

/-- Real vector space structure on `BoundedLipschitzFunction X`. -/
instance instModule : Module ℝ (BoundedLipschitzFunction X) where
  one_smul a := by ext x; exact one_smul ℝ (a x)
  mul_smul c d a := by ext x; exact mul_smul c d (a x)
  smul_zero c := by ext x; exact smul_zero c
  smul_add c a b := by ext x; exact smul_add c (a x) (b x)
  add_smul c d a := by ext x; exact add_smul c d (a x)
  zero_smul a := by ext x; exact zero_smul ℝ (a x)

/-- Bounded Lipschitz norm `‖g‖ = ‖(g : X →ᵇ ℝ)‖ + Metric.lipschitzSeminorm (g : X → ℝ)`. -/
noncomputable instance instNorm : Norm (BoundedLipschitzFunction X) where
  norm g := ‖g.toBoundedContinuousFunction‖ + Metric.lipschitzSeminorm (g : X → ℝ)

/-- Definitional unfolding of the norm on `BoundedLipschitzFunction X`. -/
theorem norm_def (g : BoundedLipschitzFunction X) :
    ‖g‖ = ‖g.toBoundedContinuousFunction‖ + Metric.lipschitzSeminorm (g : X → ℝ) :=
  rfl

/-- Normed-space axioms for `BoundedLipschitzFunction X`. -/
theorem normedSpaceCore : NormedSpace.Core ℝ (BoundedLipschitzFunction X) where
  norm_nonneg g :=
    add_nonneg (norm_nonneg g.toBoundedContinuousFunction) (Metric.lipschitzSeminorm_nonneg _)
  norm_smul c g := by
    rw [norm_def, norm_def, toBoundedContinuousFunction_smul, norm_smul, Real.norm_eq_abs]
    have hcoe : ((c • g : BoundedLipschitzFunction X) : X → ℝ) = c • (g : X → ℝ) := rfl
    rw [hcoe, Metric.lipschitzSeminorm_smul, mul_add]
  norm_triangle f g := by
    have h1 : ‖(f + g).toBoundedContinuousFunction‖ ≤
        ‖f.toBoundedContinuousFunction‖ + ‖g.toBoundedContinuousFunction‖ := by
      simpa only [toBoundedContinuousFunction_add] using
        norm_add_le f.toBoundedContinuousFunction g.toBoundedContinuousFunction
    have h2 : Metric.lipschitzSeminorm ((f + g : BoundedLipschitzFunction X) : X → ℝ) ≤
        Metric.lipschitzSeminorm (f : X → ℝ) + Metric.lipschitzSeminorm (g : X → ℝ) := by
      have hsum : ((f + g : BoundedLipschitzFunction X) : X → ℝ) =
          (f : X → ℝ) + (g : X → ℝ) := rfl
      rw [hsum]
      exact Metric.lipschitzSeminorm_add_le f.isLipschitz g.isLipschitz
    rw [norm_def, norm_def, norm_def]
    linarith
  norm_eq_zero_iff g := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 : ‖g.toBoundedContinuousFunction‖ + Metric.lipschitzSeminorm (g : X → ℝ) = 0 := h
      have hnorm : ‖g.toBoundedContinuousFunction‖ = 0 := by
        have h1 : 0 ≤ ‖g.toBoundedContinuousFunction‖ := norm_nonneg _
        have h2 : 0 ≤ Metric.lipschitzSeminorm (g : X → ℝ) := Metric.lipschitzSeminorm_nonneg _
        linarith
      rw [norm_eq_zero] at hnorm
      ext x
      exact DFunLike.congr_fun hnorm x
    · rw [h, norm_def, toBoundedContinuousFunction_zero, norm_zero, zero_add]
      change Metric.lipschitzSeminorm (0 : X → ℝ) = 0
      exact Metric.lipschitzSeminorm_zero

/-- Normed group structure on `BoundedLipschitzFunction X`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (BoundedLipschitzFunction X) :=
  NormedAddCommGroup.ofCore normedSpaceCore

/-- Real normed space structure on `BoundedLipschitzFunction X`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (BoundedLipschitzFunction X) :=
  NormedSpace.ofCore normedSpaceCore

/-- The uniform norm `‖g.toBoundedContinuousFunction‖` is bounded by `‖g‖`. -/
theorem norm_boundedContinuous_le (g : BoundedLipschitzFunction X) :
    ‖g.toBoundedContinuousFunction‖ ≤ ‖g‖ := by
  rw [norm_def]
  linarith [Metric.lipschitzSeminorm_nonneg (g : X → ℝ)]

/-- The optimal Lipschitz seminorm `Metric.lipschitzSeminorm (g : X → ℝ)` is bounded by `‖g‖`. -/
theorem lipschitzSeminorm_le_norm (g : BoundedLipschitzFunction X) :
    Metric.lipschitzSeminorm (g : X → ℝ) ≤ ‖g‖ := by
  rw [norm_def]
  linarith [norm_nonneg g.toBoundedContinuousFunction]

/-- Pointwise bound `|g x| ≤ ‖g‖` on `BoundedLipschitzFunction X`. -/
theorem norm_apply_le (g : BoundedLipschitzFunction X) (x : X) : |g x| ≤ ‖g‖ :=
  (g.toBoundedContinuousFunction.norm_coe_le_norm x).trans g.norm_boundedContinuous_le

/-- Lipschitz difference bound `|g x - g y| ≤ ‖g‖ * dist x y` on `BoundedLipschitzFunction X`. -/
theorem dist_apply_le (g : BoundedLipschitzFunction X) (x y : X) :
    |g x - g y| ≤ ‖g‖ * dist x y := by
  have h1 := Metric.dist_le_lipschitzSeminorm_mul_dist g.isLipschitz x y
  rw [Real.dist_eq] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right g.lipschitzSeminorm_le_norm dist_nonneg)

/-- Completeness of $\mathcal{P}_2 = \mathrm{Lip}^\infty(X)$ under the bounded Lipschitz norm. -/
instance instCompleteSpace : CompleteSpace (BoundedLipschitzFunction X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hbcf_cauchy : CauchySeq (fun n ↦ (u n).toBoundedContinuousFunction) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub : (u m - u n).toBoundedContinuousFunction =
        (u m).toBoundedContinuousFunction - (u n).toBoundedContinuousFunction :=
      toBoundedContinuousFunction_sub (u m) (u n)
    rw [← hsub]
    exact ((u m - u n).norm_boundedContinuous_le).trans_lt
      (by simpa [dist_eq_norm] using hN m hm n hn)
  obtain ⟨g₀, hg₀⟩ := cauchySeq_tendsto_of_complete hbcf_cauchy
  have hg₀_unif : TendstoUniformly (fun n ↦ ((u n).toBoundedContinuousFunction : X → ℝ))
      (g₀ : X → ℝ) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg₀
  have hpt : ∀ x : X, Tendsto (fun n ↦ u n x) atTop (𝓝 (g₀ x)) := fun x ↦
    hg₀_unif.tendsto_at x
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨N₁, hN₁⟩ := hu 1 zero_lt_one
  have hdiff : ∀ {ε : ℝ} {N : ℕ},
      (∀ m ≥ N, ∀ n ≥ N, ‖u m - u n‖ < ε) →
      ∀ n ≥ N, ∀ x y : X, |(u n x - g₀ x) - (u n y - g₀ y)| ≤ ε * dist x y := by
    intro ε N hN n hn x y
    have h_tendsto :
        Tendsto (fun m ↦ |(u n x - u m x) - (u n y - u m y)|) atTop
          (𝓝 |(u n x - g₀ x) - (u n y - g₀ y)|) :=
      ((tendsto_const_nhds.sub (hpt x)).sub (tendsto_const_nhds.sub (hpt y))).abs
    refine le_of_tendsto h_tendsto (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
    have hmn : ‖u n - u m‖ ≤ ε := (hN n hn m hm).le
    exact ((u n - u m).dist_apply_le x y).trans (mul_le_mul_of_nonneg_right hmn dist_nonneg)
  have h_sub_lip : Metric.IsLipschitz (fun x ↦ u N₁ x - g₀ x) :=
    Metric.isLipschitz_iff_exists_real.mpr ⟨1, zero_le_one, fun x y ↦ by
      rw [Real.dist_eq]
      exact hdiff (fun m hm n hn ↦ by simpa [dist_eq_norm] using hN₁ m hm n hn) N₁ le_rfl x y⟩
  have hg₀_lip : Metric.IsLipschitz (g₀ : X → ℝ) := by
    have heq : (g₀ : X → ℝ) = (u N₁ : X → ℝ) - fun x ↦ u N₁ x - g₀ x := by
      ext x
      simp only [Pi.sub_apply]
      ring
    rw [heq]
    exact (u N₁).isLipschitz.sub h_sub_lip
  let g : BoundedLipschitzFunction X := mkOfIsLipschitz g₀ hg₀_lip
  refine ⟨g, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₂, hN₂⟩ := hu (ε / 4) (by positivity)
  have h_bcf_ev : ∀ᶠ n in atTop, ‖(u n).toBoundedContinuousFunction - g₀‖ < ε / 4 := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hg₀
    exact hg₀ (Iio_mem_nhds (by positivity))
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp h_bcf_ev
  refine ⟨max N₂ N₃, fun n hn ↦ ?_⟩
  have hn₂ : N₂ ≤ n := (le_max_left N₂ N₃).trans hn
  have hn₃ : N₃ ≤ n := (le_max_right N₂ N₃).trans hn
  have hg_bcf : g.toBoundedContinuousFunction = g₀ := rfl
  have hnorm_bcf : ‖(u n - g).toBoundedContinuousFunction‖ < ε / 4 := by
    rw [toBoundedContinuousFunction_sub, hg_bcf]
    exact hN₃ n hn₃
  have hnorm_lip : Metric.lipschitzSeminorm ((u n - g : BoundedLipschitzFunction X) : X → ℝ) ≤
      ε / 4 := by
    refine Metric.lipschitzSeminorm_le_of_forall (by positivity) fun x y ↦ ?_
    rw [Real.dist_eq]
    exact hdiff (fun m hm k hk ↦ by simpa [dist_eq_norm] using hN₂ m hm k hk) n hn₂ x y
  rw [dist_eq_norm, norm_def]
  linarith

end BasicAPI

/-- Canonical linear embedding of `BoundedLipschitzFunction X` into
`BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ`. -/
noncomputable def toUniformContinuous (X : Type*) [PseudoMetricSpace X] :
    BoundedLipschitzFunction X →ₗ[ℝ]
      BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ where
  toFun g := ⟨g.toBoundedContinuousFunction,
    (BoundedContinuousFunction.mem_uniformContinuousSubmodule _).mpr g.uniformContinuous⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma coe_toUniformContinuous {X : Type*} [PseudoMetricSpace X]
    (g : BoundedLipschitzFunction X) :
    ((toUniformContinuous X g : X →ᵇ ℝ) : X → ℝ) = g :=
  rfl

/-- `BoundedLipschitzFunction X` ($\mathcal{P}_2$) is a perturbation space on any pseudometric
space `X`. -/
theorem isPerturbationSpace (X : Type*) [PseudoMetricSpace X] :
    IsPerturbationSpace X (BoundedLipschitzFunction X) (toUniformContinuous X) := by
  refine ⟨inferInstance, ⟨1, zero_lt_one, fun g x ↦ ?_⟩, fun ε hε ↦ ?_⟩
  · rw [one_mul]
    exact g.norm_apply_le x
  · let R : ℝ := 2 / ε
    let α : ℝ := min (ε / 2) (ε / (2 * R))
    have hR_pos : 0 < R := by positivity
    have hα_pos : 0 < α := lt_min (half_pos hε) (by positivity)
    let δ : ℝ := α / 6
    have hδ_pos : 0 < δ := by positivity
    refine ⟨δ, hδ_pos, fun x ↦ ?_⟩
    let φ : X → ℝ := fun y ↦ -α * max 0 (1 - R * dist y x)
    have hφ_bd : ∀ y : X, |φ y| ≤ α := fun y ↦ by
      have h0 : 0 ≤ max 0 (1 - R * dist y x) := le_max_left 0 _
      have h1 : max 0 (1 - R * dist y x) ≤ 1 := by
        refine max_le zero_le_one ?_
        linarith [mul_nonneg hR_pos.le (dist_nonneg (x := y) (y := x))]
      dsimp [φ]
      rw [abs_mul, abs_neg, abs_of_pos hα_pos, abs_of_nonneg h0]
      nlinarith
    have hφ_lip : LipschitzWith ⟨α * R, mul_nonneg hα_pos.le hR_pos.le⟩ φ := by
      refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
      rw [Real.dist_eq]
      dsimp [φ]
      have htri : |max 0 (1 - R * dist y x) - max 0 (1 - R * dist z x)| ≤ R * dist y z := by
        have h_lip1 : |(1 - R * dist y x) - (1 - R * dist z x)| ≤ R * dist y z := by
          have heq : (1 - R * dist y x) - (1 - R * dist z x) = -(R * (dist y x - dist z x)) := by
            ring
          rw [heq, abs_neg, abs_mul, abs_of_pos hR_pos]
          exact mul_le_mul_of_nonneg_left (abs_dist_sub_le y z x) hR_pos.le
        have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
          rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
          · simp [max_eq_right ha, max_eq_right hb]
          · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
            exact le_trans (by linarith) (le_abs_self _)
          · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
            rw [abs_sub_comm]
            exact le_trans (by linarith) (le_abs_self _)
          · simp [max_eq_left ha, max_eq_left hb]
        exact (hmax _ _).trans h_lip1
      calc
        |-α * max 0 (1 - R * dist y x) - (-α * max 0 (1 - R * dist z x))|
            = |-α * (max 0 (1 - R * dist y x) - max 0 (1 - R * dist z x))| := by ring_nf
        _ = α * |max 0 (1 - R * dist y x) - max 0 (1 - R * dist z x)| := by
            rw [abs_mul, abs_neg, abs_of_pos hα_pos]
        _ ≤ α * (R * dist y z) := mul_le_mul_of_nonneg_left htri hα_pos.le
        _ = (α * R) * dist y z := (mul_assoc _ _ _).symm
    let g : BoundedLipschitzFunction X := mkOfBoundedLipschitz φ hφ_bd hφ_lip
    have hg_norm : ‖g‖ ≤ ε := by
      have hbcf : ‖g.toBoundedContinuousFunction‖ ≤ α :=
        BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) hφ_bd
      have hlip : Metric.lipschitzSeminorm (g : X → ℝ) ≤ α * R :=
        Metric.lipschitzSeminorm_le_coe hφ_lip
      have hα1 : α ≤ ε / 2 := min_le_left _ _
      have hα2 : α * R ≤ ε / 2 := by
        have h_le : α ≤ ε / (2 * R) := min_le_right _ _
        calc
          α * R ≤ (ε / (2 * R)) * R := mul_le_mul_of_nonneg_right h_le hR_pos.le
          _ = ε / 2 := by field_simp [hR_pos.ne']
      rw [norm_def]
      linarith
    have hg_x : g x = -α := by
      change φ x = -α
      dsimp [φ]
      simp
    have hg_ge : ∀ y : X, -α ≤ g y := fun y ↦ (abs_le.mp (hφ_bd y)).1
    have hg_inf : (⨅ y : X, ((g y : ℝ) : EReal)) = ((-α : ℝ) : EReal) :=
      le_antisymm ((iInf_le (fun y : X ↦ ((g y : ℝ) : EReal)) x).trans_eq (by simp [hg_x]))
        (le_iInf fun y ↦ EReal.coe_le_coe_iff.mpr (hg_ge y))
    have hx_mem :
        x ∈ epsMinimaSet (fun y ↦ (((toUniformContinuous X g : X →ᵇ ℝ) y : ℝ) : EReal)) δ := by
      rw [mem_epsMinimaSet]
      have hmin :
          IsMinOn (fun y ↦ (((toUniformContinuous X g : X →ᵇ ℝ) y : ℝ) : EReal)) univ x := by
        intro y _
        change ((g x : ℝ) : EReal) ≤ ((g y : ℝ) : EReal)
        rw [hg_x, EReal.coe_le_coe_iff]
        exact hg_ge y
      have hiInf_eq : (⨅ y, (((toUniformContinuous X g : X →ᵇ ℝ) y : ℝ) : EReal)) =
          (((toUniformContinuous X g : X →ᵇ ℝ) x : ℝ) : EReal) :=
        le_antisymm (iInf_le _ x) (le_iInf fun y ↦ hmin (mem_univ y))
      rw [hiInf_eq]
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    refine ⟨g, hg_norm, hx_mem, Metric.ediam_le fun y hy z hz ↦ ?_⟩
    rw [mem_epsMinimaSet] at hy hz
    have hy_real : g y ≤ -α / 2 := by
      have hy' : ((g y : ℝ) : EReal) ≤ ((-α : ℝ) : EReal) + ((3 * δ : ℝ) : EReal) := by
        simpa [coe_toUniformContinuous, hg_inf] using hy
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hy'
      dsimp [δ] at hy'
      linarith
    have hz_real : g z ≤ -α / 2 := by
      have hz' : ((g z : ℝ) : EReal) ≤ ((-α : ℝ) : EReal) + ((3 * δ : ℝ) : EReal) := by
        simpa [coe_toUniformContinuous, hg_inf] using hz
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hz'
      dsimp [δ] at hz'
      linarith
    have hball : ∀ w : X, g w ≤ -α / 2 → dist w x ≤ ε / 2 := by
      intro w hw
      have hmax_ge : 1 / 2 ≤ max 0 (1 - R * dist w x) := by
        have hmul : -α * max 0 (1 - R * dist w x) ≤ -α / 2 := hw
        nlinarith [hα_pos]
      have h_lin : 1 / 2 ≤ 1 - R * dist w x := by
        rcases max_choice (0 : ℝ) (1 - R * dist w x) with h0 | h1
        · exfalso
          linarith
        · linarith
      have h_dist_R : dist w x ≤ 1 / (2 * R) := by
        have hmul : R * dist w x ≤ 1 / 2 := by linarith
        calc
          dist w x = (R * dist w x) / R := by field_simp [hR_pos.ne']
          _ ≤ (1 / 2) / R := div_le_div_of_nonneg_right hmul hR_pos.le
          _ = 1 / (2 * R) := by ring
      have hR_eq : 1 / (2 * R) = ε / 4 := by
        dsimp [R]
        field_simp [hε.ne']
        norm_num
      linarith
    have hy_ball : dist y x ≤ ε / 2 := hball y hy_real
    have hz_ball : dist z x ≤ ε / 2 := hball z hz_real
    have hyz : dist y z ≤ ε := by
      calc
        dist y z ≤ dist y x + dist z x := by
          rw [dist_comm z x]
          exact dist_triangle y x z
        _ ≤ ε / 2 + ε / 2 := add_le_add hy_ball hz_ball
        _ = ε := add_halves ε
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hyz

end BoundedLipschitzFunction

end BoundedLipschitzSpace

end Papers.arxiv_2310_19749
