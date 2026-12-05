module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Guan and Velibor V. Mišić, "Randomized Robust Price Optimization", arXiv:2306.09659 (v2),
https://arxiv.org/abs/2306.09659v2. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2306_09659.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Papers.arxiv_2306_09659.QuasiconvexMinimax
import Papers.arxiv_2306_09659.FinitePriceExtensions
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Price Set Discretization and Uniform Lipschitz Approximation

This module formalizes Section 5.7 (`sec:approximation_convex_discrete`) and Section EC.6 of
Xinyi Guan and Velibor V. Mišić, *"Randomized Robust Price Optimization"* (`arXiv:2306.09659v2`),
showing that the continuous-price RRPO optimal value over a compact price set `P` is approximated to
arbitrary precision `ε > 0` by a finite discretization `Phat ⊆ P` whenever `R(p, ·)` is convex on
a compact convex uncertainty set `U` and `R(·, u)` is uniformly Lipschitz on `P`.

## Main declarations

- `bddBelow_of_convexOn_isBounded`, `bddBelow_of_convexOn_isCompact`: any convex real-valued
  function on a nonempty bounded (or compact) convex subset of a finite-dimensional real normed
  space is bounded below on that subset (without assuming boundary continuity).
- `IsUniformPriceLipschitz`, `isUniformPriceLipschitz_def`, `isUniformPriceLipschitz_iff`:
  uniform price-Lipschitz predicate `|R p u - R p' u| ≤ L * ‖p - p'‖` with `0 < L`.
- `sSup_sub_finset_max_le_of_isUniformPriceLipschitz`,
  `iInf_sSup_sub_finset_le_of_isUniformPriceLipschitz`,
  `iInf_sSup_sub_finset_le_of_convexOn_isCompact`: finite `δ`-net nominal and minimax `L * δ`
  approximation bounds.
- `rrpoParamValue_le_inf_sup_of_continuousOn`,
  `rrpoParamValue_finset_eq_inf_sup_of_convexOn_isCompact`,
  `rrpoParamValue_sub_finset_le_of_isDeltaNet`,
  `rrpoParamValue_discrete_approx_of_isUniformPriceLipschitz`,
  `rrpoValue_discrete_approx_of_isUniformPriceLipschitz`,
  `rrpoDiscreteValue_approx_of_isUniformPriceLipschitz`,
  `rrpoParamValue_discrete_approx_of_isUniformPriceLipschitz_fin`,
  `rrpoParamValue_discrete_approx_of_isUniformPriceLipschitz_demandParams`:
  continuous-to-discrete RRPO approximation theorems.
- `isUniformPriceLipschitz_of_grad_l1_le`, `isUniformPriceLipschitz_of_continuousOn_grad`:
  uniform price-Lipschitz certificates from `ℓ_1` bounds on the Fréchet derivative in `Fin I → ℝ`.
- `uniformBoxGrid`, `mem_uniformBoxGrid_iff`, `uniformBoxGrid_nonempty`,
  `uniformBoxGrid_subset`, `uniformBoxGrid_isDeltaNet`, `rrpoParamValue_uniformBoxGrid_approx`,
  `discrete_vs_continuous_two_product_witness`:
  uniform rectangular grid `δ`-net on box price sets and a non-degenerate two-product semi-log
  witness.

## Source correspondence

- `assumption:R_lipschitz` (Section 5.7 / EC.6): `IsUniformPriceLipschitz`.
- `lemma:max_over_p_Ldelta` (Section 5.7 / EC.6):
  `sSup_sub_finset_max_le_of_isUniformPriceLipschitz`.
- `lemma:inf_sup_leq_L_delta` (Section 5.7 / EC.6):
  `iInf_sSup_sub_finset_le_of_isUniformPriceLipschitz`.
- `theorem:discrete_vs_continuous_Lipschitz` (Section 5.7 / EC.6):
  `rrpoParamValue_discrete_approx_of_isUniformPriceLipschitz` and its finite-coordinate and
  `DemandParams` specializations.
- Section EC.6 remarks: `isUniformPriceLipschitz_of_grad_l1_le`,
  `isUniformPriceLipschitz_of_continuousOn_grad`, `uniformBoxGrid`, `uniformBoxGrid_isDeltaNet`,
  `rrpoParamValue_uniformBoxGrid_approx`, and `discrete_vs_continuous_two_product_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2306_09659

open MeasureTheory Metric Set Topology

/-! ### Lower boundedness of convex functions on compact convex sets -/

section ConvexBddBelow

/-- Any convex real-valued function on a nonempty bounded convex subset of a finite-dimensional
real normed space is bounded below on that subset. -/
theorem bddBelow_of_convexOn_isBounded {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] {U : Set Θ} (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    (hU_bd : Bornology.IsBounded U) {f : Θ → ℝ} (hf : ConvexOn ℝ U f) :
    BddBelow (f '' U) := by
  obtain ⟨x₀, hx₀⟩ := hU_ne.intrinsicInterior hU_conv
  obtain ⟨y₀, hy₀, hy₀_eq⟩ := mem_intrinsicInterior.mp hx₀
  have hy₀_mem : (y₀ : Θ) ∈ intrinsicInterior ℝ U := ⟨y₀, hy₀, rfl⟩
  have hy₀_U : (y₀ : Θ) ∈ U := intrinsicInterior_subset hy₀_mem
  have hcont_at : ContinuousWithinAt f (intrinsicInterior ℝ U) (y₀ : Θ) :=
    hf.continuousOn_intrinsicInterior (y₀ : Θ) hy₀_mem
  obtain ⟨δ₁, hδ₁, hball_f⟩ := Metric.continuousWithinAt_iff.mp hcont_at 1 zero_lt_one
  obtain ⟨δ₂, hδ₂, hball_int⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨R₀, hR₀⟩ := hU_bd.subset_closedBall (y₀ : Θ)
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  have hU_dist : ∀ u ∈ U, dist u (y₀ : Θ) ≤ R := fun u hu ↦
    (mem_closedBall.mp (hR₀ hu)).trans (le_max_left R₀ 0)
  let t : ℝ := δ / (2 * (R + 1))
  have ht_pos : 0 < t := by positivity
  have ht_mul_R : t * R < δ := by
    have h1 : t * R ≤ t * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
    have h2 : t * (R + 1) = δ / 2 := by
      dsimp only [t]
      have hR1 : R + 1 ≠ 0 := by linarith
      field_simp [hR1]
    linarith
  refine ⟨f (y₀ : Θ) - 1 / t, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  let z : Θ := (y₀ : Θ) - t • (u - (y₀ : Θ))
  have hz_span : z ∈ affineSpan ℝ U := by
    have hv : u -ᵥ (y₀ : Θ) ∈ (affineSpan ℝ U).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ U hu) y₀.2
    have hmem : (-t) • (u -ᵥ (y₀ : Θ)) +ᵥ (y₀ : Θ) ∈ affineSpan ℝ U :=
      AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem (affineSpan ℝ U).direction (-t) hv) y₀.2
    have hz_eq : (-t) • (u -ᵥ (y₀ : Θ)) +ᵥ (y₀ : Θ) = z := by
      rw [vsub_eq_sub, vadd_eq_add, neg_smul]
      dsimp only [z]
      abel
    exact hz_eq ▸ hmem
  have hz_dist : dist z (y₀ : Θ) < δ := by
    have hsub : z - (y₀ : Θ) = (-t) • (u - (y₀ : Θ)) := by
      dsimp only [z]
      rw [neg_smul]
      abel
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos,
      ← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (hU_dist u hu) ht_pos.le).trans_lt ht_mul_R
  have hz_sub_dist : dist (⟨z, hz_span⟩ : affineSpan ℝ U) y₀ < δ₂ := by
    have hdist : dist (⟨z, hz_span⟩ : affineSpan ℝ U) y₀ = dist z (y₀ : Θ) := rfl
    exact hdist ▸ hz_dist.trans_le (min_le_right δ₁ δ₂)
  have hz_int : z ∈ intrinsicInterior ℝ U :=
    ⟨⟨z, hz_span⟩, hball_int hz_sub_dist, rfl⟩
  have hz_U : z ∈ U := intrinsicInterior_subset hz_int
  have hfz_lt : f z < f (y₀ : Θ) + 1 := by
    have hdist_f : dist (f z) (f (y₀ : Θ)) < 1 :=
      hball_f hz_int (hz_dist.trans_le (min_le_left δ₁ δ₂))
    rw [Real.dist_eq, abs_lt] at hdist_f
    linarith
  let a : ℝ := 1 / (1 + t)
  let b : ℝ := t / (1 + t)
  have h1t : 0 < 1 + t := by linarith
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hab : a + b = 1 := by
    dsimp only [a, b]
    field_simp [h1t.ne']
  have hcombo : a • z + b • u = (y₀ : Θ) := by
    have hba : b - a * t = 0 := by
      dsimp only [a, b]
      field_simp [h1t.ne']
      ring
    calc
      a • z + b • u = (a + b) • (y₀ : Θ) + (b - a * t) • (u - (y₀ : Θ)) := by
        dsimp only [z]
        module
      _ = (y₀ : Θ) := by rw [hab, one_smul, hba, zero_smul, add_zero]
  have hconv := hf.2 hz_U hu ha hb hab
  rw [hcombo, smul_eq_mul, smul_eq_mul] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv h1t.le
  have h1 : (1 + t) * (a * f z + b * f u) = f z + t * f u := by
    dsimp only [a, b]
    field_simp [h1t.ne']
  rw [h1] at hmul
  have hmul_t : t * (f (y₀ : Θ) - 1 / t) ≤ t * f u := by
    have hmul_sub : t * (f (y₀ : Θ) - 1 / t) = t * f (y₀ : Θ) - 1 := by
      field_simp [ht_pos.ne']
    linarith
  exact le_of_mul_le_mul_left hmul_t ht_pos

/-- Any convex real-valued function on a nonempty compact convex subset of a finite-dimensional
real normed space is bounded below on that subset. -/
theorem bddBelow_of_convexOn_isCompact {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] {U : Set Θ} (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    (hU_comp : IsCompact U) {f : Θ → ℝ} (hf : ConvexOn ℝ U f) :
    BddBelow (f '' U) :=
  bddBelow_of_convexOn_isBounded hU_ne hU_conv hU_comp.isBounded hf

/-- When `P` is compact, `U` is a nonempty compact convex subset of a finite-dimensional real normed
space, each `R(·, u)` is continuous on `P`, and each `R(p, ·)` is convex on `U`, expected revenue
under any probability measure `F` on `P` is bounded below on `U`. -/
theorem bddBelow_expectedRev_of_convexOn_isCompact {E Θ : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] {P : Set E} {U : Set Θ} {R : E → Θ → ℝ} (hP_comp : IsCompact P)
    (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) (hU_comp : IsCompact U)
    (hcont_p : ∀ u ∈ U, ContinuousOn (fun p ↦ R p u) P)
    (hRconv : ∀ p ∈ P, ConvexOn ℝ U (R p)) (F : ProbabilityMeasure P) :
    BddBelow ((fun u ↦ expectedRev F (fun p ↦ R p u)) '' U) :=
  bddBelow_of_convexOn_isCompact hU_ne hU_conv hU_comp
    (convexOn_expectedRev hP_comp hU_conv hcont_p hRconv F)

end ConvexBddBelow

/-! ### Uniform price-Lipschitz condition and finite delta-net bounds -/

section UniformPriceLipschitz

/-- Uniform Lipschitz continuity of the revenue function `R(·, u)` in prices `p ∈ P` with
positive constant `L` uniform across all uncertainty parameters `u ∈ U`. -/
def IsUniformPriceLipschitz {E Θ : Type*} [SeminormedAddCommGroup E] (P : Set E) (U : Set Θ)
    (R : E → Θ → ℝ) (L : ℝ) : Prop :=
  0 < L ∧ ∀ u ∈ U, ∀ p ∈ P, ∀ p' ∈ P, |R p u - R p' u| ≤ L * ‖p - p'‖

/-- Characterization of `IsUniformPriceLipschitz`. -/
@[simp, grind =]
theorem isUniformPriceLipschitz_iff {E Θ : Type*} [SeminormedAddCommGroup E] {P : Set E}
    {U : Set Θ} {R : E → Θ → ℝ} {L : ℝ} :
    IsUniformPriceLipschitz P U R L ↔
      0 < L ∧ ∀ u ∈ U, ∀ p ∈ P, ∀ p' ∈ P, |R p u - R p' u| ≤ L * ‖p - p'‖ :=
  Iff.rfl

/-- Definitional expansion of `IsUniformPriceLipschitz`. -/
lemma isUniformPriceLipschitz_def {E Θ : Type*} [SeminormedAddCommGroup E] (P : Set E) (U : Set Θ)
    (R : E → Θ → ℝ) (L : ℝ) :
    IsUniformPriceLipschitz P U R L =
      (0 < L ∧ ∀ u ∈ U, ∀ p ∈ P, ∀ p' ∈ P, |R p u - R p' u| ≤ L * ‖p - p'‖) :=
  propext isUniformPriceLipschitz_iff

/-- The uniform Lipschitz constant `L` in `IsUniformPriceLipschitz` is strictly positive. -/
theorem IsUniformPriceLipschitz.pos {E Θ : Type*} [SeminormedAddCommGroup E] {P : Set E}
    {U : Set Θ} {R : E → Θ → ℝ} {L : ℝ} (hLip : IsUniformPriceLipschitz P U R L) : 0 < L :=
  hLip.1

/-- The uniform Lipschitz constant `L` in `IsUniformPriceLipschitz` is nonnegative. -/
theorem IsUniformPriceLipschitz.nonneg {E Θ : Type*} [SeminormedAddCommGroup E] {P : Set E}
    {U : Set Θ} {R : E → Θ → ℝ} {L : ℝ} (hLip : IsUniformPriceLipschitz P U R L) : 0 ≤ L :=
  hLip.1.le

/-- Pointwise Lipschitz bound extracted from `IsUniformPriceLipschitz`. -/
theorem IsUniformPriceLipschitz.abs_sub_le {E Θ : Type*} [SeminormedAddCommGroup E] {P : Set E}
    {U : Set Θ} {R : E → Θ → ℝ} {L : ℝ} (hLip : IsUniformPriceLipschitz P U R L) {u : Θ}
    (hu : u ∈ U) {p p' : E} (hp : p ∈ P) (hp' : p' ∈ P) :
    |R p u - R p' u| ≤ L * ‖p - p'‖ :=
  hLip.2 u hu p hp p' hp'

/-- Uniform price-Lipschitz continuity implies `ContinuousOn (fun p ↦ R p u) P` for every
`u ∈ U`. -/
theorem IsUniformPriceLipschitz.continuousOn {E Θ : Type*} [SeminormedAddCommGroup E] {P : Set E}
    {U : Set Θ} {R : E → Θ → ℝ} {L : ℝ} (hLip : IsUniformPriceLipschitz P U R L) {u : Θ}
    (hu : u ∈ U) :
    ContinuousOn (fun p ↦ R p u) P := by
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  refine ⟨ε / L, div_pos hε hLip.pos, fun p' hp' hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  rw [dist_eq_norm] at hdist
  have hle : |R p u - R p' u| ≤ L * ‖p - p'‖ := hLip.abs_sub_le hu hp hp'
  have hlt : L * ‖p - p'‖ < ε := by
    have hnorm : ‖p - p'‖ < ε / L := by simpa [norm_sub_rev] using hdist
    calc
      L * ‖p - p'‖ < L * (ε / L) := mul_lt_mul_of_pos_left hnorm hLip.pos
      _ = ε := mul_div_cancel₀ ε hLip.pos.ne'
  exact hle.trans_lt hlt

/-- Any finite `δ`-net covering a nonempty set `P` is nonempty. -/
lemma finset_nonempty_of_isDeltaNet {E : Type*} [SeminormedAddCommGroup E] {P : Set E}
    (hP_ne : P.Nonempty) {Phat : Finset E} {δ : ℝ}
    (hnet : ∀ p ∈ P, ∃ p' ∈ Phat, ‖p - p'‖ ≤ δ) : Phat.Nonempty := by
  obtain ⟨p, hp⟩ := hP_ne
  obtain ⟨p', hp', _⟩ := hnet p hp
  exact ⟨p', hp'⟩

/-- Under `IsUniformPriceLipschitz`, the existence of a finite `δ`-net `Phat ⊆ P` ensures that
`p ↦ R p u` is bounded above on `P` for every `u ∈ U`. -/
lemma bddAbove_of_isUniformPriceLipschitz_of_isDeltaNet {E Θ : Type*} [SeminormedAddCommGroup E]
    {P : Set E} {U : Set Θ} {R : E → Θ → ℝ} {L δ : ℝ} (hP_ne : P.Nonempty)
    {Phat : Finset E} (hPhat_sub : (Phat : Set E) ⊆ P)
    (hnet : ∀ p ∈ P, ∃ p' ∈ Phat, ‖p - p'‖ ≤ δ) (hLip : IsUniformPriceLipschitz P U R L)
    {u : Θ} (hu : u ∈ U) :
    BddAbove ((fun p ↦ R p u) '' P) := by
  have hPhat_ne : Phat.Nonempty := finset_nonempty_of_isDeltaNet hP_ne hnet
  refine ⟨Phat.sup' hPhat_ne (fun q ↦ R q u) + L * δ, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨p', hp', hdist⟩ := hnet p hp
  have h1 : R p u - R p' u ≤ L * δ := by
    calc
      R p u - R p' u ≤ |R p u - R p' u| := le_abs_self _
      _ ≤ L * ‖p - p'‖ := hLip.abs_sub_le hu hp (hPhat_sub hp')
      _ ≤ L * δ := mul_le_mul_of_nonneg_left hdist hLip.nonneg
  have h2 : R p' u ≤ Phat.sup' hPhat_ne (fun q ↦ R q u) := Finset.le_sup' (fun q ↦ R q u) hp'
  linarith

/-- For any finite `δ`-net `Phat ⊆ P` and any parameter `u ∈ U`, the nominal supremum of `R(·, u)`
over `P` exceeds the maximum over `Phat` by at most `L * δ`. -/
theorem sSup_sub_finset_max_le_of_isUniformPriceLipschitz {E Θ : Type*} [SeminormedAddCommGroup E]
    {P : Set E} {U : Set Θ} {R : E → Θ → ℝ} {L δ : ℝ} (hP_ne : P.Nonempty)
    {Phat : Finset E} (hPhat_sub : (Phat : Set E) ⊆ P)
    (hnet : ∀ p ∈ P, ∃ p' ∈ Phat, ‖p - p'‖ ≤ δ) (hLip : IsUniformPriceLipschitz P U R L)
    {u : Θ} (hu : u ∈ U) :
    sSup ((fun p ↦ R p u) '' P) - sSup ((fun p ↦ R p u) '' (Phat : Set E)) ≤ L * δ := by
  have hPhat_ne : Phat.Nonempty := finset_nonempty_of_isDeltaNet hP_ne hnet
  have hPhat_bdd : BddAbove ((fun p ↦ R p u) '' (Phat : Set E)) :=
    (Phat.finite_toSet.image _).bddAbove
  have hsup_le : sSup ((fun p ↦ R p u) '' P) ≤
      sSup ((fun p ↦ R p u) '' (Phat : Set E)) + L * δ := by
    refine csSup_le (hP_ne.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨p', hp', hdist⟩ := hnet p hp
    have h1 : R p u - R p' u ≤ L * δ :=
      (le_abs_self _).trans ((hLip.abs_sub_le hu hp (hPhat_sub hp')).trans
        (mul_le_mul_of_nonneg_left hdist hLip.nonneg))
    have h2 : R p' u ≤ sSup ((fun q ↦ R q u) '' (Phat : Set E)) :=
      le_csSup hPhat_bdd ⟨p', hp', rfl⟩
    linarith
  linarith

/-- For any finite `δ`-net `Phat ⊆ P`, if each slice `R(p, ·)` (`p ∈ Phat`) is bounded below on
`U`, then the minimax value over `P` exceeds that over `Phat` by at most `L * δ`. -/
theorem iInf_sSup_sub_finset_le_of_isUniformPriceLipschitz {E Θ : Type*}
    [SeminormedAddCommGroup E] {P : Set E} {U : Set Θ} {R : E → Θ → ℝ} {L δ : ℝ}
    (hP_ne : P.Nonempty) {Phat : Finset E} (hPhat_sub : (Phat : Set E) ⊆ P)
    (hnet : ∀ p ∈ P, ∃ p' ∈ Phat, ‖p - p'‖ ≤ δ) (hLip : IsUniformPriceLipschitz P U R L)
    (hU_ne : U.Nonempty) (hbdd : ∀ p ∈ Phat, BddBelow ((fun u ↦ R p u) '' U)) :
    sInf ((fun u ↦ sSup ((fun p ↦ R p u) '' P)) '' U) -
        sInf ((fun u ↦ sSup ((fun p ↦ R p u) '' (Phat : Set E))) '' U) ≤
      L * δ := by
  have hPhat_ne : Phat.Nonempty := finset_nonempty_of_isDeltaNet hP_ne hnet
  obtain ⟨p₀, hp₀⟩ := hPhat_ne
  obtain ⟨m, hm⟩ := hbdd p₀ hp₀
  have hbdd_P : BddBelow ((fun u ↦ sSup ((fun p ↦ R p u) '' P)) '' U) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hm_le : m ≤ R p₀ u := hm ⟨u, hu, rfl⟩
    have hR_le : R p₀ u ≤ sSup ((fun p ↦ R p u) '' P) :=
      le_csSup (bddAbove_of_isUniformPriceLipschitz_of_isDeltaNet hP_ne hPhat_sub hnet hLip hu)
        ⟨p₀, hPhat_sub hp₀, rfl⟩
    exact hm_le.trans hR_le
  have hle_inf :
      sInf ((fun u ↦ sSup ((fun p ↦ R p u) '' P)) '' U) - L * δ ≤
        sInf ((fun u ↦ sSup ((fun p ↦ R p u) '' (Phat : Set E))) '' U) := by
    refine le_csInf (hU_ne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hinf_le : sInf ((fun v ↦ sSup ((fun p ↦ R p v) '' P)) '' U) ≤
        sSup ((fun p ↦ R p u) '' P) :=
      csInf_le hbdd_P ⟨u, hu, rfl⟩
    have hdiff := sSup_sub_finset_max_le_of_isUniformPriceLipschitz hP_ne hPhat_sub hnet hLip hu
    linarith
  linarith

/-- Minimax `L * δ` approximation bound when `U` is a nonempty compact convex subset of a
finite-dimensional real normed space and each slice `R(p, ·)` is convex on `U`. -/
theorem iInf_sSup_sub_finset_le_of_convexOn_isCompact {E Θ : Type*} [SeminormedAddCommGroup E]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ] {P : Set E} {U : Set Θ}
    {R : E → Θ → ℝ} {L δ : ℝ} (hP_ne : P.Nonempty) {Phat : Finset E}
    (hPhat_sub : (Phat : Set E) ⊆ P) (hnet : ∀ p ∈ P, ∃ p' ∈ Phat, ‖p - p'‖ ≤ δ)
    (hLip : IsUniformPriceLipschitz P U R L) (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    (hU_comp : IsCompact U) (hRconv : ∀ p ∈ P, ConvexOn ℝ U (R p)) :
    sInf ((fun u ↦ sSup ((fun p ↦ R p u) '' P)) '' U) -
        sInf ((fun u ↦ sSup ((fun p ↦ R p u) '' (Phat : Set E))) '' U) ≤
      L * δ :=
  iInf_sSup_sub_finset_le_of_isUniformPriceLipschitz hP_ne hPhat_sub hnet hLip hU_ne
    fun p hp ↦ bddBelow_of_convexOn_isCompact hU_ne hU_conv hU_comp (hRconv p (hPhat_sub hp))

end UniformPriceLipschitz

/-! ### Continuous-to-discrete RRPO approximation theorem -/

section ContinuousDiscreteApprox

/-- Weak minimax upper bound for `rrpoParamValue` on a compact price set `P` when each
`R(·, u)` is continuous on `P` and each expected revenue slice is bounded below on `U`. -/
theorem rrpoParamValue_le_inf_sup_of_continuousOn {E Θ : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {P : Set E} {U : Set Θ} {R : E → Θ → ℝ}
    (hP_ne : P.Nonempty) (hP_comp : IsCompact P) (hU_ne : U.Nonempty)
    (hcont_p : ∀ u ∈ U, ContinuousOn (fun p ↦ R p u) P)
    (hbdd_F : ∀ F : ProbabilityMeasure P,
      BddBelow ((fun u ↦ expectedRev F (fun p ↦ R p u)) '' U)) :
    rrpoParamValue P U R ≤ sInf ((fun u ↦ sSup ((fun p ↦ R p u) '' P)) '' U) := by
  have hP_cs : CompactSpace P := isCompact_iff_compactSpace.mp hP_comp
  obtain ⟨p₀, hp₀⟩ := hP_ne
  have hF_ne : ((fun F : ProbabilityMeasure P ↦
      sInf ((fun u ↦ expectedRev F (fun p ↦ R p u)) '' U)) '' Set.univ).Nonempty :=
    ⟨_, diracProb ⟨p₀, hp₀⟩, Set.mem_univ _, rfl⟩
  rw [rrpoParamValue_def]
  refine csSup_le hF_ne ?_
  rintro _ ⟨F, _, rfl⟩
  refine le_csInf (hU_ne.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  have hBdd_u : BddAbove ((fun p ↦ R p u) '' P) :=
    (hP_comp.image_of_continuousOn (hcont_p u hu)).bddAbove
  have hInt_u : Integrable (fun x : P ↦ R x.1 u) (F : Measure P) :=
    (hcont_p u hu).domRestrict.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact (csInf_le (hbdd_F F) ⟨u, hu, rfl⟩).trans (expectedRev_le_sSup F hBdd_u hInt_u)

/-- Weak minimax upper bound for `rrpoParamValue` under compact `P`, compact convex `U` in a
finite-dimensional normed space, slicewise parameter convexity, and uniform price-Lipschitz
continuity. -/
theorem rrpoParamValue_le_inf_sup_of_convexOn_isCompact_of_isUniformPriceLipschitz {E Θ : Type*}
    [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ] {P : Set E} {U : Set Θ}
    {R : E → Θ → ℝ} {L : ℝ} (hP_ne : P.Nonempty) (hP_comp : IsCompact P)
    (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) (hU_comp : IsCompact U)
    (hRconv : ∀ p ∈ P, ConvexOn ℝ U (R p)) (hLip : IsUniformPriceLipschitz P U R L) :
    rrpoParamValue P U R ≤ sInf ((fun u ↦ sSup ((fun p ↦ R p u) '' P)) '' U) :=
  rrpoParamValue_le_inf_sup_of_continuousOn hP_ne hP_comp hU_ne
    (fun _ hu ↦ hLip.continuousOn hu)
    (fun F ↦ bddBelow_expectedRev_of_convexOn_isCompact hP_comp hU_ne hU_conv hU_comp
      (fun _ hu ↦ hLip.continuousOn hu) hRconv F)

/-- For any nonempty finite price set `Phat` and nonempty compact convex `U` in a
finite-dimensional real normed space, parameter convexity yields exact equality between
measure-valued `rrpoParamValue (Phat : Set E) U R` and the minimax value. -/
theorem rrpoParamValue_finset_eq_inf_sup_of_convexOn_isCompact {E Θ : Type*}
    [MeasurableSpace E] [MeasurableSingletonClass E] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] {Phat : Finset E} (hPhat : Phat.Nonempty) {U : Set Θ}
    (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) (hU_comp : IsCompact U)
    {R : E → Θ → ℝ} (hRconv : ∀ p ∈ Phat, ConvexOn ℝ U (R p)) :
    rrpoParamValue (Phat : Set E) U R =
      sInf ((fun u ↦ sSup ((fun p ↦ R p u) '' (Phat : Set E))) '' U) := by
  rw [rrpoParamValue_finset_eq_rrpoDiscreteValue]
  exact rrpoDiscreteValue_eq_inf_sup_of_convexOn_of_bddBelow hPhat hU_ne hU_conv
    (fun p hp ↦ bddBelow_of_convexOn_isCompact hU_ne hU_conv hU_comp (hRconv p hp)) hRconv

/-- Quantitative `L * δ` RRPO discretization bound for any explicit finite `δ`-net `Phat ⊆ P`. -/
theorem rrpoParamValue_sub_finset_le_of_isDeltaNet {E Θ : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] {P : Set E} {U : Set Θ} {R : E → Θ → ℝ} {L δ : ℝ}
    (hP_ne : P.Nonempty) (hP_comp : IsCompact P) {Phat : Finset E}
    (hPhat_sub : (Phat : Set E) ⊆ P) (hnet : ∀ p ∈ P, ∃ p' ∈ Phat, ‖p - p'‖ ≤ δ)
    (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) (hU_comp : IsCompact U)
    (hRconv : ∀ p ∈ P, ConvexOn ℝ U (R p)) (hLip : IsUniformPriceLipschitz P U R L) :
    rrpoParamValue P U R - rrpoParamValue (Phat : Set E) U R ≤ L * δ := by
  have hPhat_ne : Phat.Nonempty := finset_nonempty_of_isDeltaNet hP_ne hnet
  have hupper := rrpoParamValue_le_inf_sup_of_convexOn_isCompact_of_isUniformPriceLipschitz
    hP_ne hP_comp hU_ne hU_conv hU_comp hRconv hLip
  have hfin := rrpoParamValue_finset_eq_inf_sup_of_convexOn_isCompact hPhat_ne hU_ne hU_conv
    hU_comp (fun p hp ↦ hRconv p (hPhat_sub hp))
  have hgap := iInf_sSup_sub_finset_le_of_convexOn_isCompact hP_ne hPhat_sub hnet hLip
    hU_ne hU_conv hU_comp hRconv
  linarith

/-- **Continuous-to-discrete RRPO approximation theorem**: when `P` is nonempty and compact, `U`
is nonempty, compact, and convex in a finite-dimensional real normed space, each slice `R(p, ·)` is
convex on `U`, and `R` is uniformly price-Lipschitz on `P` across `U`, for every `ε > 0` there
exists a nonempty finite subset `Phat ⊆ P` satisfying
`rrpoParamValue P U R - rrpoParamValue (Phat : Set E) U R ≤ ε`. -/
theorem rrpoParamValue_discrete_approx_of_isUniformPriceLipschitz {E Θ : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ] {P : Set E} {U : Set Θ} {R : E → Θ → ℝ} {L : ℝ}
    (hP_ne : P.Nonempty) (hP_comp : IsCompact P) (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    (hU_comp : IsCompact U) (hRconv : ∀ p ∈ P, ConvexOn ℝ U (R p))
    (hLip : IsUniformPriceLipschitz P U R L) :
    ∀ ε > 0, ∃ Phat : Finset E, Phat.Nonempty ∧ (Phat : Set E) ⊆ P ∧
      rrpoParamValue P U R - rrpoParamValue (Phat : Set E) U R ≤ ε := by
  intro ε hε
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    Metric.finite_approx_of_totallyBounded hP_comp.totallyBounded (ε / L)
      (div_pos hε hLip.pos)
  let Phat : Finset E := ht_fin.toFinset
  have hPhat_sub : (Phat : Set E) ⊆ P := by
    intro p hp
    exact ht_sub (ht_fin.mem_toFinset.mp hp)
  have hnet : ∀ p ∈ P, ∃ p' ∈ Phat, ‖p - p'‖ ≤ ε / L := by
    intro p hp
    obtain ⟨p', hp'_t, hp'_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hp)
    refine ⟨p', ht_fin.mem_toFinset.mpr hp'_t, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hp'_ball
    exact hp'_ball.le
  have hPhat_ne : Phat.Nonempty := finset_nonempty_of_isDeltaNet hP_ne hnet
  have hbound := rrpoParamValue_sub_finset_le_of_isDeltaNet hP_ne hP_comp hPhat_sub hnet
    hU_ne hU_conv hU_comp hRconv hLip
  rw [mul_div_cancel₀ ε hLip.pos.ne'] at hbound
  exact ⟨Phat, hPhat_ne, hPhat_sub, hbound⟩

/-- Set-based `rrpoValue` formulation of the continuous-to-discrete approximation theorem on the
induced family `{(fun p ↦ R p u) | u ∈ U}`. -/
theorem rrpoValue_discrete_approx_of_isUniformPriceLipschitz {E Θ : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] {P : Set E} {U : Set Θ} {R : E → Θ → ℝ} {L : ℝ}
    (hP_ne : P.Nonempty) (hP_comp : IsCompact P) (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    (hU_comp : IsCompact U) (hRconv : ∀ p ∈ P, ConvexOn ℝ U (R p))
    (hLip : IsUniformPriceLipschitz P U R L) :
    ∀ ε > 0, ∃ Phat : Finset E, Phat.Nonempty ∧ (Phat : Set E) ⊆ P ∧
      rrpoValue P ((fun u p ↦ R p u) '' U) -
        rrpoValue (Phat : Set E) ((fun u p ↦ R p u) '' U) ≤ ε := by
  intro ε hε
  obtain ⟨Phat, hPhat_ne, hPhat_sub, hle⟩ :=
    rrpoParamValue_discrete_approx_of_isUniformPriceLipschitz hP_ne hP_comp hU_ne hU_conv hU_comp
      hRconv hLip ε hε
  refine ⟨Phat, hPhat_ne, hPhat_sub, ?_⟩
  simpa only [← rrpoParamValue_eq_rrpoValue_image] using hle

/-- Discrete simplex-valued `rrpoDiscreteValue` formulation of the continuous-to-discrete
approximation theorem. -/
theorem rrpoDiscreteValue_approx_of_isUniformPriceLipschitz {E Θ : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] {P : Set E} {U : Set Θ} {R : E → Θ → ℝ} {L : ℝ}
    (hP_ne : P.Nonempty) (hP_comp : IsCompact P) (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    (hU_comp : IsCompact U) (hRconv : ∀ p ∈ P, ConvexOn ℝ U (R p))
    (hLip : IsUniformPriceLipschitz P U R L) :
    ∀ ε > 0, ∃ Phat : Finset E, Phat.Nonempty ∧ (Phat : Set E) ⊆ P ∧
      rrpoParamValue P U R - rrpoDiscreteValue Phat U R ≤ ε := by
  intro ε hε
  obtain ⟨Phat, hPhat_ne, hPhat_sub, hle⟩ :=
    rrpoParamValue_discrete_approx_of_isUniformPriceLipschitz hP_ne hP_comp hU_ne hU_conv hU_comp
      hRconv hLip ε hε
  refine ⟨Phat, hPhat_ne, hPhat_sub, ?_⟩
  simpa only [← rrpoParamValue_finset_eq_rrpoDiscreteValue] using hle

/-- Euclidean-coordinate specialization of the continuous-to-discrete RRPO approximation theorem for
`P ⊆ Fin I → ℝ` and `U ⊆ Fin M → ℝ`. -/
theorem rrpoParamValue_discrete_approx_of_isUniformPriceLipschitz_fin {I M : ℕ}
    {P : Set (Fin I → ℝ)} {U : Set (Fin M → ℝ)} {R : (Fin I → ℝ) → (Fin M → ℝ) → ℝ} {L : ℝ}
    (hP_ne : P.Nonempty) (hP_comp : IsCompact P) (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    (hU_comp : IsCompact U) (hRconv : ∀ p ∈ P, ConvexOn ℝ U (R p))
    (hLip : IsUniformPriceLipschitz P U R L) :
    ∀ ε > 0, ∃ Phat : Finset (Fin I → ℝ), Phat.Nonempty ∧ (Phat : Set (Fin I → ℝ)) ⊆ P ∧
      rrpoParamValue P U R - rrpoParamValue (Phat : Set (Fin I → ℝ)) U R ≤ ε :=
  rrpoParamValue_discrete_approx_of_isUniformPriceLipschitz hP_ne hP_comp hU_ne hU_conv hU_comp
    hRconv hLip

/-- Specialization of the continuous-to-discrete RRPO approximation theorem to parametric demand
model uncertainty sets `U ⊆ DemandParams M` and price vectors `P ⊆ Fin I → ℝ`. -/
theorem rrpoParamValue_discrete_approx_of_isUniformPriceLipschitz_demandParams {I M : ℕ}
    {P : Set (Fin I → ℝ)} {U : Set (DemandParams M)}
    {R : (Fin I → ℝ) → DemandParams M → ℝ} {L : ℝ} (hP_ne : P.Nonempty) (hP_comp : IsCompact P)
    (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) (hU_comp : IsCompact U)
    (hRconv : ∀ p ∈ P, ConvexOn ℝ U (R p)) (hLip : IsUniformPriceLipschitz P U R L) :
    ∀ ε > 0, ∃ Phat : Finset (Fin I → ℝ), Phat.Nonempty ∧ (Phat : Set (Fin I → ℝ)) ⊆ P ∧
      rrpoParamValue P U R - rrpoParamValue (Phat : Set (Fin I → ℝ)) U R ≤ ε := by
  let U' := DemandParams.toProd '' U
  let R' : (Fin I → ℝ) → (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → Fin M → ℝ) → ℝ :=
    fun p x ↦ R p (DemandParams.ofProd x)
  have hU'_ne : U'.Nonempty := hU_ne.image _
  have hU'_comp : IsCompact U' := hU_comp.image DemandParams.continuous_toProd
  have hU'_conv : Convex ℝ U' :=
    hU_conv.linear_image DemandParams.toProdLinearEquiv.toLinearMap
  have hR'conv : ∀ p ∈ P, ConvexOn ℝ U' (R' p) := by
    intro p hp
    have hcomp := (hRconv p hp).comp_linearMap DemandParams.toProdLinearEquiv.symm.toLinearMap
    refine hcomp.subset (fun x hx ↦ ?_) hU'_conv
    rcases hx with ⟨u, hu, rfl⟩
    simpa using hu
  have hLip' : IsUniformPriceLipschitz P U' R' L := by
    refine ⟨hLip.pos, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ p hp p' hp'
    simpa [R'] using hLip.abs_sub_le hu hp hp'
  have hrr_eq : ∀ Q : Set (Fin I → ℝ), rrpoParamValue Q U R = rrpoParamValue Q U' R' := by
    intro Q
    simp only [rrpoParamValue_def, U', Set.image_image, R', DemandParams.ofProd_toProd]
  intro ε hε
  obtain ⟨Phat, hPhat_ne, hPhat_sub, hbound⟩ :=
    rrpoParamValue_discrete_approx_of_isUniformPriceLipschitz hP_ne hP_comp hU'_ne hU'_conv hU'_comp
      hR'conv hLip' ε hε
  rw [← hrr_eq P, ← hrr_eq (Phat : Set (Fin I → ℝ))] at hbound
  exact ⟨Phat, hPhat_ne, hPhat_sub, hbound⟩

end ContinuousDiscreteApprox

/-! ### Gradient `ℓ_1` Lipschitz bound, uniform box grid, and two-product witness -/

section RemarksAndWitness

private lemma opNorm_le_sum_abs_single {I : ℕ} (φ : (Fin I → ℝ) →L[ℝ] ℝ) :
    ‖φ‖ ≤ ∑ i : Fin I, |φ (Pi.single i 1)| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    fun v ↦ ?_
  have hv : v = ∑ i : Fin I, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    ‖φ v‖ = |φ (∑ i : Fin I, v i • Pi.single i (1 : ℝ))| := by
      conv_lhs => rw [hv]
      exact Real.norm_eq_abs _
    _ = |∑ i : Fin I, v i * φ (Pi.single i 1)| := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ ≤ ∑ i : Fin I, |v i * φ (Pi.single i 1)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin I, |v i| * |φ (Pi.single i 1)| := by simp only [abs_mul]
    _ ≤ ∑ i : Fin I, ‖v‖ * |φ (Pi.single i 1)| :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i) (abs_nonneg _)
    _ = (∑ i : Fin I, |φ (Pi.single i 1)|) * ‖v‖ := by
      rw [← Finset.mul_sum, mul_comm]

/-- On a convex price set `P ⊆ Fin I → ℝ`, if `R(·, u)` has Fréchet derivative `Df u p` within
`P` at every `p ∈ P` and the `ℓ_1` norm `∑ i, |Df u p (Pi.single i 1)|` is uniformly bounded by
`L > 0`, then `R` is uniformly price-Lipschitz on `P` across `U` with constant `L`. -/
theorem isUniformPriceLipschitz_of_grad_l1_le {I : ℕ} {Θ : Type*} {P : Set (Fin I → ℝ)}
    {U : Set Θ} {R : (Fin I → ℝ) → Θ → ℝ}
    (Df : Θ → (Fin I → ℝ) → (Fin I → ℝ) →L[ℝ] ℝ) {L : ℝ} (hL : 0 < L)
    (hP_conv : Convex ℝ P) (hderiv : ∀ u ∈ U, ∀ p ∈ P,
      HasFDerivWithinAt (fun q ↦ R q u) (Df u p) P p)
    (hgrad : ∀ u ∈ U, ∀ p ∈ P, ∑ i : Fin I, |Df u p (Pi.single i 1)| ≤ L) :
    IsUniformPriceLipschitz P U R L := by
  refine ⟨hL, fun u hu p hp p' hp' ↦ ?_⟩
  have hnorm : ∀ q ∈ P, ‖Df u q‖ ≤ L := fun q hq ↦
    (opNorm_le_sum_abs_single (Df u q)).trans (hgrad u hu q hq)
  simpa only [Real.norm_eq_abs] using
    hP_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le (hderiv u hu) hnorm hp' hp

/-- When `P ⊆ Fin I → ℝ` is compact and convex, `U` is compact, and the partial derivatives
`Df u p (Pi.single i 1)` are jointly continuous on `U ×ˢ P`, the maximum `ℓ_1` gradient norm on
`U ×ˢ P` is finite and any positive upper bound `L` yields uniform price-Lipschitz continuity. -/
theorem isUniformPriceLipschitz_of_continuousOn_grad {I : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    {P : Set (Fin I → ℝ)} {U : Set Θ} {R : (Fin I → ℝ) → Θ → ℝ}
    (Df : Θ → (Fin I → ℝ) → (Fin I → ℝ) →L[ℝ] ℝ) (hP_comp : IsCompact P)
    (hP_conv : Convex ℝ P) (hU_comp : IsCompact U)
    (hderiv : ∀ u ∈ U, ∀ p ∈ P, HasFDerivWithinAt (fun q ↦ R q u) (Df u p) P p)
    (hcont_grad : ∀ i : Fin I,
      ContinuousOn (fun q : Θ × (Fin I → ℝ) ↦ Df q.1 q.2 (Pi.single i 1)) (U ×ˢ P))
    {L : ℝ} (hL : 0 < L)
    (hL_ge : sSup ((fun q : Θ × (Fin I → ℝ) ↦
      ∑ i : Fin I, |Df q.1 q.2 (Pi.single i 1)|) '' (U ×ˢ P)) ≤ L) :
    IsUniformPriceLipschitz P U R L := by
  have hcont_l1 :
      ContinuousOn (fun q : Θ × (Fin I → ℝ) ↦ ∑ i : Fin I, |Df q.1 q.2 (Pi.single i 1)|)
        (U ×ˢ P) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦ (hcont_grad i).abs
  have hbdd :
      BddAbove ((fun q : Θ × (Fin I → ℝ) ↦ ∑ i : Fin I, |Df q.1 q.2 (Pi.single i 1)|) ''
        (U ×ˢ P)) :=
    ((hU_comp.prod hP_comp).image_of_continuousOn hcont_l1).bddAbove
  refine isUniformPriceLipschitz_of_grad_l1_le Df hL hP_conv hderiv fun u hu p hp ↦ ?_
  exact (le_csSup hbdd ⟨(u, p), ⟨hu, hp⟩, rfl⟩).trans hL_ge

/-- Uniform rectangular grid discretization of the box `[a, b] = ∏ i, [a i, b i]` in `Fin I → ℝ`
at mesh size `δ`, containing all vectors whose `i`-th coordinate is `k * δ` for an integer
`k ∈ [⌈a i / δ⌉, ⌊b i / δ⌋]`. -/
noncomputable def uniformBoxGrid {I : ℕ} (a b : Fin I → ℝ) (δ : ℝ) : Finset (Fin I → ℝ) :=
  Fintype.piFinset fun i : Fin I ↦
    (Finset.Icc ⌈a i / δ⌉ ⌊b i / δ⌋).image fun k : ℤ ↦ (k : ℝ) * δ

/-- Membership characterization for `uniformBoxGrid`. -/
@[simp]
theorem mem_uniformBoxGrid_iff {I : ℕ} {a b : Fin I → ℝ} {δ : ℝ} {p : Fin I → ℝ} :
    p ∈ uniformBoxGrid a b δ ↔
      ∀ i : Fin I, ∃ k : ℤ, ⌈a i / δ⌉ ≤ k ∧ k ≤ ⌊b i / δ⌋ ∧ (k : ℝ) * δ = p i := by
  simp only [uniformBoxGrid, Fintype.mem_piFinset, Finset.mem_image, Finset.mem_Icc]
  exact forall_congr' fun i ↦ exists_congr fun k ↦ by tauto

/-- Definitional expansion of `uniformBoxGrid`. -/
lemma uniformBoxGrid_def {I : ℕ} (a b : Fin I → ℝ) (δ : ℝ) :
    uniformBoxGrid a b δ =
      Fintype.piFinset fun i : Fin I ↦
        (Finset.Icc ⌈a i / δ⌉ ⌊b i / δ⌋).image fun k : ℤ ↦ (k : ℝ) * δ := by
  ext p
  simp only [mem_uniformBoxGrid_iff, Fintype.mem_piFinset, Finset.mem_image, Finset.mem_Icc]
  exact forall_congr' fun i ↦ exists_congr fun k ↦ by tauto

/-- If `0 < δ` and every coordinate interval `[a i, b i]` has width at least `δ`, then
`uniformBoxGrid a b δ` is nonempty. -/
theorem uniformBoxGrid_nonempty {I : ℕ} {a b : Fin I → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hwidth : ∀ i : Fin I, δ ≤ b i - a i) :
    (uniformBoxGrid a b δ).Nonempty := by
  refine ⟨fun i ↦ (⌈a i / δ⌉ : ℝ) * δ, mem_uniformBoxGrid_iff.mpr fun i ↦ ?_⟩
  refine ⟨⌈a i / δ⌉, le_rfl, ?_, rfl⟩
  rw [Int.le_floor]
  have h1 : (⌈a i / δ⌉ : ℝ) < a i / δ + 1 := Int.ceil_lt_add_one (a i / δ)
  have h2 : a i / δ + 1 ≤ b i / δ := by
    have h := hwidth i
    rw [← div_le_div_iff_of_pos_right hδ, div_self hδ.ne', sub_div] at h
    linarith
  exact (h1.trans_le h2).le

/-- Every point of `uniformBoxGrid a b δ` lies in the coordinate box `∏ i, [a i, b i]` whenever
`0 < δ`. -/
theorem uniformBoxGrid_subset {I : ℕ} {a b : Fin I → ℝ} {δ : ℝ} (hδ : 0 < δ) :
    (uniformBoxGrid a b δ : Set (Fin I → ℝ)) ⊆ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)) := by
  intro p hp i _
  obtain ⟨k, hk_lo, hk_hi, hpk⟩ := mem_uniformBoxGrid_iff.mp hp i
  rw [← hpk]
  have hk_lo' : a i / δ ≤ (k : ℝ) := Int.ceil_le.mp hk_lo
  have hk_hi' : (k : ℝ) ≤ b i / δ := Int.le_floor.mp hk_hi
  exact ⟨(div_le_iff₀ hδ).mp hk_lo', (le_div_iff₀ hδ).mp hk_hi'⟩

/-- If `0 < δ` and `∀ i, δ ≤ b i - a i`, then `uniformBoxGrid a b δ` is a `δ`-net in `ℓ_∞` for
the coordinate box `∏ i, [a i, b i]`. -/
theorem uniformBoxGrid_isDeltaNet {I : ℕ} {a b : Fin I → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hwidth : ∀ i : Fin I, δ ≤ b i - a i) :
    ∀ p ∈ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)),
      ∃ p' ∈ uniformBoxGrid a b δ, ‖p - p'‖ ≤ δ := by
  intro p hp
  have hcoord : ∀ i : Fin I,
      ∃ k : ℤ, ⌈a i / δ⌉ ≤ k ∧ k ≤ ⌊b i / δ⌋ ∧ |p i - (k : ℝ) * δ| ≤ δ := by
    intro i
    have hpi : a i ≤ p i ∧ p i ≤ b i := hp i (Set.mem_univ i)
    have hgrid_le : ⌈a i / δ⌉ ≤ ⌊b i / δ⌋ := by
      rw [Int.le_floor]
      have h1 : (⌈a i / δ⌉ : ℝ) < a i / δ + 1 := Int.ceil_lt_add_one (a i / δ)
      have h2 : a i / δ + 1 ≤ b i / δ := by
        have h := hwidth i
        rw [← div_le_div_iff_of_pos_right hδ, div_self hδ.ne', sub_div] at h
        linarith
      exact (h1.trans_le h2).le
    by_cases hlt : p i < (⌈a i / δ⌉ : ℝ) * δ
    · refine ⟨⌈a i / δ⌉, le_rfl, hgrid_le, ?_⟩
      have h1 : (⌈a i / δ⌉ : ℝ) < a i / δ + 1 := Int.ceil_lt_add_one (a i / δ)
      have h2 : (⌈a i / δ⌉ : ℝ) * δ < a i + δ := by
        have := mul_lt_mul_of_pos_right h1 hδ
        rwa [add_mul, one_mul, div_mul_cancel₀ _ hδ.ne'] at this
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · push Not at hlt
      by_cases hgt : (⌊b i / δ⌋ : ℝ) * δ < p i
      · refine ⟨⌊b i / δ⌋, hgrid_le, le_rfl, ?_⟩
        have h1 : b i / δ < (⌊b i / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one (b i / δ)
        have h2 : b i < (⌊b i / δ⌋ : ℝ) * δ + δ := by
          have := mul_lt_mul_of_pos_right h1 hδ
          rwa [add_mul, one_mul, div_mul_cancel₀ _ hδ.ne'] at this
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      · push Not at hgt
        refine ⟨⌊p i / δ⌋, ?_, ?_, ?_⟩
        · rw [Int.le_floor]
          exact (le_div_iff₀ hδ).mpr hlt
        · exact Int.floor_le_iff.mpr (by
            have h1 : p i / δ ≤ (⌊b i / δ⌋ : ℝ) := (div_le_iff₀ hδ).mpr hgt
            linarith)
        · have hfl : (⌊p i / δ⌋ : ℝ) ≤ p i / δ := Int.floor_le (p i / δ)
          have hfl' : p i / δ < (⌊p i / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one (p i / δ)
          have hlo : (⌊p i / δ⌋ : ℝ) * δ ≤ p i := (le_div_iff₀ hδ).mp hfl
          have hhi : p i < (⌊p i / δ⌋ : ℝ) * δ + δ := by
            have := mul_lt_mul_of_pos_right hfl' hδ
            rwa [add_mul, one_mul, div_mul_cancel₀ _ hδ.ne'] at this
          rw [abs_le]
          exact ⟨by linarith, by linarith⟩
  choose k hk_lo hk_hi hk_dist using hcoord
  refine ⟨fun i ↦ (k i : ℝ) * δ, mem_uniformBoxGrid_iff.mpr fun i ↦
    ⟨k i, hk_lo i, hk_hi i, rfl⟩, ?_⟩
  rw [pi_norm_le_iff_of_nonneg hδ.le]
  intro i
  simpa [Real.norm_eq_abs] using hk_dist i

/-- Uniform box-grid discretization bound for rectangular price boxes `∏ i, [a i, b i]`. -/
theorem rrpoParamValue_uniformBoxGrid_approx {I : ℕ} {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ] {a b : Fin I → ℝ} {U : Set Θ}
    {R : (Fin I → ℝ) → Θ → ℝ} {L δ : ℝ} (hδ : 0 < δ) (hwidth : ∀ i : Fin I, δ ≤ b i - a i)
    (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) (hU_comp : IsCompact U)
    (hRconv : ∀ p ∈ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)), ConvexOn ℝ U (R p))
    (hLip : IsUniformPriceLipschitz (Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i))) U R L) :
    let P : Set (Fin I → ℝ) := Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i))
    let Phat : Finset (Fin I → ℝ) := uniformBoxGrid a b δ
    Phat.Nonempty ∧ (Phat : Set (Fin I → ℝ)) ⊆ P ∧
      rrpoParamValue P U R - rrpoParamValue (Phat : Set (Fin I → ℝ)) U R ≤ L * δ := by
  intro P Phat
  have hP_ne : P.Nonempty := ⟨a, fun i _ ↦ ⟨le_rfl, by linarith [hwidth i]⟩⟩
  have hP_comp : IsCompact P := isCompact_univ_pi fun i ↦ isCompact_Icc
  have hPhat_ne : Phat.Nonempty := uniformBoxGrid_nonempty hδ hwidth
  have hPhat_sub : (Phat : Set (Fin I → ℝ)) ⊆ P := uniformBoxGrid_subset hδ
  have hnet : ∀ p ∈ P, ∃ p' ∈ Phat, ‖p - p'‖ ≤ δ := uniformBoxGrid_isDeltaNet hδ hwidth
  exact ⟨hPhat_ne, hPhat_sub, rrpoParamValue_sub_finset_le_of_isDeltaNet hP_ne hP_comp hPhat_sub
    hnet hU_ne hU_conv hU_comp hRconv hLip⟩

private lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have hneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at hneg
  have hexp_pos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hneg (by positivity : 0 ≤ 2 * Real.exp (1 / 2))
  have hl : (1 / 2 : ℝ) * (2 * Real.exp (1 / 2)) = Real.exp (1 / 2) := by ring
  have hr : (Real.exp (1 / 2))⁻¹ * (2 * Real.exp (1 / 2)) = 2 := by
    field_simp [hexp_pos.ne']
  linarith

/-- Non-degenerate two-product semi-log box discretization witness on `P = [1, 3] × [2, 4]` and
uncertainty box `U = [0, 1/2] × [0, 1/2]`: all demands are strictly positive, the revenue function
is convex in `u` and satisfies the gradient `ℓ_1` Lipschitz bound `L = 10`, the uniform grid at
mesh `δ = 1/2` gives an explicit `5`-approximation, and arbitrary `ε > 0` approximation holds via
uniform box discretization. -/
theorem discrete_vs_continuous_two_product_witness :
    let a : Fin 2 → ℝ := ![1, 2]
    let b : Fin 2 → ℝ := ![3, 4]
    let P : Set (Fin 2 → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)
    let U : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) (1 / 2)
    let uOf : (Fin 2 → ℝ) → DemandParams 2 :=
      fun u ↦ ⟨u, ![1, 1], !![0, 1 / 4; 1 / 4, 0]⟩
    let R : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun p u ↦ semiLogRevenue (uOf u) p
    let Phat : Finset (Fin 2 → ℝ) := uniformBoxGrid a b (1 / 2)
    (∃ p₁ ∈ P, ∃ p₂ ∈ P, p₁ ≠ p₂) ∧
      (∃ u₁ ∈ U, ∃ u₂ ∈ U, u₁ ≠ u₂) ∧
      (∀ p ∈ P, ∀ u ∈ U, ∀ i, 0 < semiLogDemand (uOf u) p i) ∧
      (∀ p ∈ P, ConvexOn ℝ U (R p)) ∧
      IsUniformPriceLipschitz P U R 10 ∧
      Phat.Nonempty ∧ (Phat : Set (Fin 2 → ℝ)) ⊆ P ∧
      (∀ p ∈ P, ∃ p' ∈ Phat, ‖p - p'‖ ≤ 1 / 2) ∧
      rrpoParamValue P U R - rrpoParamValue (Phat : Set (Fin 2 → ℝ)) U R ≤ 5 ∧
      (∀ ε > 0, ∃ Qhat : Finset (Fin 2 → ℝ), Qhat.Nonempty ∧ (Qhat : Set (Fin 2 → ℝ)) ⊆ P ∧
        rrpoParamValue P U R - rrpoParamValue (Qhat : Set (Fin 2 → ℝ)) U R ≤ ε) := by
  intro a b P U uOf R Phat
  have hp1_mem : a ∈ P := fun i _ ↦ by
    fin_cases i <;> simp [a, b]
    norm_num
  have hp2_mem : b ∈ P := fun i _ ↦ by
    fin_cases i <;> simp [a, b]
    norm_num
  have hp12 : a ≠ b := fun h ↦ by
    have := congrFun h 0
    norm_num [a, b] at this
  have hu1_mem : (fun _ : Fin 2 ↦ (0 : ℝ)) ∈ U := fun _ _ ↦ ⟨le_rfl, by norm_num⟩
  have hu2_mem : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈ U := fun _ _ ↦ ⟨by norm_num, le_rfl⟩
  have hu12 : (fun _ : Fin 2 ↦ (0 : ℝ)) ≠ (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := fun h ↦ by
    have := congrFun h 0
    norm_num at this
  have hU_ne : U.Nonempty := ⟨fun _ ↦ 0, hu1_mem⟩
  have hU_conv : Convex ℝ U := convex_pi fun _ _ ↦ convex_Icc 0 (1 / 2)
  have hU_comp : IsCompact U := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hP_conv : Convex ℝ P := convex_pi fun i _ ↦ convex_Icc (a i) (b i)
  have hd_pos : ∀ p ∈ P, ∀ u ∈ U, ∀ i, 0 < semiLogDemand (uOf u) p i :=
    fun _ _ _ _ _ ↦ semiLogDemand_pos _ _ _
  have hR_conv : ∀ p ∈ P, ConvexOn ℝ U (R p) := by
    intro p hp
    have hp_nn : ∀ i : Fin 2, 0 ≤ p i := fun i ↦ by
      have hi := (hp i (Set.mem_univ i)).1
      fin_cases i <;> dsimp only at hi <;> exact le_trans (by norm_num [a]) hi
    have hbase := convexOn_semiLogRevenue_param hp_nn
    refine ⟨hU_conv, fun u hu v hv s t hs ht hst ↦ ?_⟩
    have hcomb : uOf (s • u + t • v) = s • uOf u + t • uOf v := by
      ext i
      · rfl
      · change (![1, 1] : Fin 2 → ℝ) i =
            s * (![1, 1] : Fin 2 → ℝ) i + t * (![1, 1] : Fin 2 → ℝ) i
        linear_combination -(![1, 1] : Fin 2 → ℝ) i * hst
      · change (!![0, 1 / 4; 1 / 4, 0] : Fin 2 → Fin 2 → ℝ) i _ =
            s * (!![0, 1 / 4; 1 / 4, 0] : Fin 2 → Fin 2 → ℝ) i _ +
              t * (!![0, 1 / 4; 1 / 4, 0] : Fin 2 → Fin 2 → ℝ) i _
        linear_combination -(!![0, 1 / 4; 1 / 4, 0] : Fin 2 → Fin 2 → ℝ) i _ * hst
    dsimp only [R]
    rw [hcomb]
    exact hbase.2 (Set.mem_univ _) (Set.mem_univ _) hs ht hst
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hR_eval : ∀ (u q : Fin 2 → ℝ),
      R q u = q 0 * Real.exp (u 0 - q 0 + (1 / 4) * q 1) +
        q 1 * Real.exp (u 1 - q 1 + (1 / 4) * q 0) := fun u q ↦ by
    simp only [R, semiLogRevenue_def, revenue_def, Fin.sum_univ_two, semiLogDemand_def,
      herase0, herase1, Finset.sum_singleton, uOf]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  let f₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let f₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  let e₀ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun u q ↦ Real.exp (u 0 - q 0 + (1 / 4) * q 1)
  let e₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun u q ↦ Real.exp (u 1 - q 1 + (1 / 4) * q 0)
  let Df : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ := fun u p ↦
    e₀ u p • f₀ + p 0 • (e₀ u p • (-f₀ + (1 / 4 : ℝ) • f₁)) +
      (e₁ u p • f₁ + p 1 • (e₁ u p • ((1 / 4 : ℝ) • f₀ - f₁)))
  have hderiv : ∀ u ∈ U, ∀ p ∈ P,
      HasFDerivWithinAt (fun q ↦ R q u) (Df u p) P p := by
    intro u _ p _
    have hf₀ : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 0) f₀ p := f₀.hasFDerivAt
    have hf₁ : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 1) f₁ p := f₁.hasFDerivAt
    have hlin0 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ u 0 - q 0 + (1 / 4) * q 1)
        (-f₀ + (1 / 4 : ℝ) • f₁) p := by
      have h1 := ((hasFDerivAt_const (u 0) p).fun_sub hf₀).fun_add (hf₁.const_mul (1 / 4 : ℝ))
      refine h1.congr_fderiv ?_
      ext v
      simp
    have hexp0 : HasFDerivAt (e₀ u) (e₀ u p • (-f₀ + (1 / 4 : ℝ) • f₁)) p :=
      hlin0.exp
    have hlin1 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ u 1 - q 1 + (1 / 4) * q 0)
        ((1 / 4 : ℝ) • f₀ - f₁) p := by
      have h1 := ((hasFDerivAt_const (u 1) p).fun_sub hf₁).fun_add (hf₀.const_mul (1 / 4 : ℝ))
      refine h1.congr_fderiv ?_
      ext v
      simp [sub_eq_add_neg, add_comm]
    have hexp1 : HasFDerivAt (e₁ u) (e₁ u p • ((1 / 4 : ℝ) • f₀ - f₁)) p :=
      hlin1.exp
    have hterm0 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 0 * e₀ u q)
        (e₀ u p • f₀ + p 0 • (e₀ u p • (-f₀ + (1 / 4 : ℝ) • f₁))) p :=
      (hf₀.fun_mul hexp0).congr_fderiv (add_comm _ _)
    have hterm1 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 1 * e₁ u q)
        (e₁ u p • f₁ + p 1 • (e₁ u p • ((1 / 4 : ℝ) • f₀ - f₁))) p :=
      (hf₁.fun_mul hexp1).congr_fderiv (add_comm _ _)
    have hsum : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 0 * e₀ u q + q 1 * e₁ u q) (Df u p) p :=
      hterm0.fun_add hterm1
    have hfun : (fun q ↦ R q u) = fun q ↦ q 0 * e₀ u q + q 1 * e₁ u q :=
      funext fun q ↦ hR_eval u q
    rw [hfun]
    exact hsum.hasFDerivWithinAt
  have hgrad : ∀ u ∈ U, ∀ p ∈ P, ∑ i : Fin 2, |Df u p (Pi.single i 1)| ≤ 10 := by
    intro u hu p hp
    have hu0 : 0 ≤ u 0 ∧ u 0 ≤ 1 / 2 := hu 0 (Set.mem_univ 0)
    have hu1 : 0 ≤ u 1 ∧ u 1 ≤ 1 / 2 := hu 1 (Set.mem_univ 1)
    have hp0 : 1 ≤ p 0 ∧ p 0 ≤ 3 := hp 0 (Set.mem_univ 0)
    have hp1 : 2 ≤ p 1 ∧ p 1 ≤ 4 := hp 1 (Set.mem_univ 1)
    have hp0_nn : 0 ≤ p 0 := by linarith
    have hp1_nn : 0 ≤ p 1 := by linarith
    have he0_pos : 0 < e₀ u p := Real.exp_pos _
    have he1_pos : 0 < e₁ u p := Real.exp_pos _
    have he0_le : e₀ u p ≤ 2 :=
      (Real.exp_le_exp.mpr (by linarith)).trans exp_half_le_two
    have he1_le : e₁ u p ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have hD0 : Df u p (Pi.single 0 1) = e₀ u p * (1 - p 0) + (1 / 4) * p 1 * e₁ u p := by
      simp only [Df, f₀, f₁, add_apply, smul_apply, neg_apply, sub_apply,
        ContinuousLinearMap.proj_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]
      ring
    have hD1 : Df u p (Pi.single 1 1) = (1 / 4) * p 0 * e₀ u p + e₁ u p * (1 - p 1) := by
      simp only [Df, f₀, f₁, add_apply, smul_apply, neg_apply, sub_apply,
        ContinuousLinearMap.proj_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul]
      ring
    have habs0 : |Df u p (Pi.single 0 1)| ≤ 5 := by
      rw [hD0]
      have h1m0 : |1 - p 0| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have ha1 : |e₀ u p * (1 - p 0)| ≤ 4 := by
        rw [abs_mul, abs_of_pos he0_pos]
        nlinarith
      have ha2 : |(1 / 4) * p 1 * e₁ u p| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]
        nlinarith
      exact (abs_add_le _ _).trans (by linarith)
    have habs1 : |Df u p (Pi.single 1 1)| ≤ 9 / 2 := by
      rw [hD1]
      have ha1 : |(1 / 4) * p 0 * e₀ u p| ≤ 3 / 2 := by
        rw [abs_of_nonneg (by positivity)]
        nlinarith
      have h1m1 : |1 - p 1| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      have ha2 : |e₁ u p * (1 - p 1)| ≤ 3 := by
        rw [abs_mul, abs_of_pos he1_pos]
        nlinarith
      exact (abs_add_le _ _).trans (by linarith)
    rw [Fin.sum_univ_two]
    linarith
  have hLip : IsUniformPriceLipschitz P U R 10 :=
    isUniformPriceLipschitz_of_grad_l1_le Df (by norm_num) hP_conv hderiv hgrad
  have hwidth : ∀ i : Fin 2, (1 / 2 : ℝ) ≤ b i - a i := fun i ↦ by
    fin_cases i <;> norm_num [a, b]
  have happrox := rrpoParamValue_uniformBoxGrid_approx (by norm_num : (0 : ℝ) < 1 / 2) hwidth
    hU_ne hU_conv hU_comp hR_conv hLip
  refine ⟨⟨a, hp1_mem, b, hp2_mem, hp12⟩,
    ⟨fun _ ↦ 0, hu1_mem, fun _ ↦ 1 / 2, hu2_mem, hu12⟩,
    hd_pos, hR_conv, hLip, happrox.1, happrox.2.1,
    uniformBoxGrid_isDeltaNet (by norm_num) hwidth,
    by linarith [happrox.2.2], ?_⟩
  intro ε hε
  let δ : ℝ := min (ε / 10) 2
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hwidth_δ : ∀ i : Fin 2, δ ≤ b i - a i := fun i ↦ by
    have h2 : δ ≤ 2 := min_le_right _ _
    fin_cases i <;> norm_num [a, b] <;> linarith
  have happrox_δ := rrpoParamValue_uniformBoxGrid_approx hδ hwidth_δ hU_ne hU_conv hU_comp
    hR_conv hLip
  refine ⟨uniformBoxGrid a b δ, happrox_δ.1, happrox_δ.2.1, ?_⟩
  have h10 : (10 : ℝ) * δ ≤ ε := by
    have hle : δ ≤ ε / 10 := min_le_left _ _
    linarith
  exact happrox_δ.2.2.trans h10

end RemarksAndWitness

end Papers.arxiv_2306_09659
