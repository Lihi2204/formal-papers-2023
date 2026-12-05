module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Kenis, Emanuel Laude, Panagiotis
   Patrinos, "Convex relaxations for large-scale graphically structured nonconvex problems with
   spherical constraints: An optimal transport approach", arXiv:2308.00079,
   https://arxiv.org/abs/2308.00079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00079.Basic
public import Papers.arxiv_2308_00079.Defs
public import Papers.arxiv_2308_00079.Duality
public import Papers.arxiv_2308_00079.TreeTightness

import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Polynomial Dual Approximation Bounds and Qualitative Convergence (Theorem 3.1)

This file formalizes the general polynomial approximation bounds and Theorem 3.1
(`thm:polynomial_duality_gap_vanishes`, `content.tex:184–186`, Appendix D
`content_supplementary.tex:158–201`) of Kenis, Laude, and Patrinos (2023), *Convex relaxations
for large-scale graphically structured nonconvex problems with spherical constraints: An optimal
transport approach* (`arXiv:2308.00079`), together with the core duality-gap sup-norm bounds used
for quantitative rates in Section 3:

* `polyDualVal_mono`, `polyDualVal_le_localMarginalDualVal`, `polyDualVal_le_localMarginalVal`,
  `metricPolyDualVal_mono`, `metricPolyDualVal_le_metricDualVal`: monotonicity and upper bounds
  for `(R-D^n)` and `(mR-D^n)`.
* `unconstrainedDualObjective_sub_le`, `dualObjective_sub_polyDualVal_le`,
  `metricDualObjective_sub_metricPolyDualVal_le`: sup-norm duality-gap approximation bounds.
* `exists_poly_dist_lt`: Stone–Weierstrass density of multivariate polynomials on compact subsets
  `Ω ⊆ ℝ^M`.
* `polyDualVal_tendsto_localMarginalVal` and `polyDualVal_tendsto_mrfPrimalVal_of_isDirectedTree`
  (Theorem 3.1): monotone vanishing of the polynomial duality gap as `n → ∞`.
-/

public section

noncomputable section

open scoped BigOperators Topology
open MeasureTheory Set Filter

namespace Papers.arxiv_2308_00079

/-! ### Part 1: Monotonicity and upper bounds -/

/-- Monotonicity of `(R-D^n)` in the polynomial degree bound `n`. -/
theorem polyDualVal_mono {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin M))} [MeasurableSpace Ω] (E : Finset (V × V))
    (fV : V → Ω → ℝ) (fE : V × V → Ω × Ω → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    polyDualVal E fV fE m ≤ polyDualVal E fV fE n := by
  rw [polyDualVal_def, polyDualVal_def]
  refine iSup_le fun φ ↦ iSup_le fun ψ ↦ iSup_le fun hpoly ↦ iSup_le fun hfeas ↦ ?_
  exact le_iSup_of_le φ (le_iSup_of_le ψ (le_iSup_of_le
    (fun e he ↦ ⟨(hpoly e he).1.mono hmn, (hpoly e he).2.mono hmn⟩) (le_iSup_of_le hfeas le_rfl)))

/-- Upper bound `(R-D^n) ≤ (R-D)`. -/
theorem polyDualVal_le_localMarginalDualVal {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin M))} [MeasurableSpace Ω] (E : Finset (V × V))
    (fV : V → Ω → ℝ) (fE : V × V → Ω × Ω → ℝ) (n : ℕ) :
    polyDualVal E fV fE n ≤ localMarginalDualVal E fV fE := by
  rw [polyDualVal_def, localMarginalDualVal_def]
  refine iSup_le fun φ ↦ iSup_le fun ψ ↦ iSup_le fun _ ↦ iSup_le fun hfeas ↦ ?_
  exact le_iSup_of_le φ (le_iSup_of_le ψ (le_iSup_of_le hfeas le_rfl))

/-- Upper bound `(R-D^n) ≤ (R-P)` via weak duality. -/
theorem polyDualVal_le_localMarginalVal {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin M))} [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (E : Finset (V × V))
    {fV : V → Ω → ℝ} {fE : V × V → Ω × Ω → ℝ}
    (hfV : ∀ u, LowerSemicontinuous (fV u)) (hfE : ∀ e ∈ E, LowerSemicontinuous (fE e))
    (n : ℕ) :
    polyDualVal E fV fE n ≤ localMarginalVal E fV fE :=
  (polyDualVal_le_localMarginalDualVal E fV fE n).trans
    (localMarginalDualVal_le_localMarginalVal E hfV hfE)

/-- Monotonicity of `(mR-D^n)` in the polynomial degree bound `n`. -/
theorem metricPolyDualVal_mono {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin M))} [MeasurableSpace Ω] (E : Finset (V × V))
    (fV : V → Ω → ℝ) (d : Ω × Ω → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    metricPolyDualVal E fV d m ≤ metricPolyDualVal E fV d n := by
  rw [metricPolyDualVal_def, metricPolyDualVal_def]
  refine iSup_le fun φ ↦ iSup_le fun hpoly ↦ iSup_le fun hlip ↦ ?_
  exact le_iSup_of_le φ (le_iSup_of_le (fun e he ↦ (hpoly e he).mono hmn)
    (le_iSup_of_le hlip le_rfl))

/-- Upper bound `(mR-D^n) ≤ (mR-D)`. -/
theorem metricPolyDualVal_le_metricDualVal {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin M))} [MeasurableSpace Ω] (E : Finset (V × V))
    (fV : V → Ω → ℝ) (d : Ω × Ω → ℝ) (n : ℕ) :
    metricPolyDualVal E fV d n ≤ metricDualVal E fV d := by
  rw [metricPolyDualVal_def, metricDualVal_def]
  refine iSup_le fun φ ↦ iSup_le fun _ ↦ iSup_le fun hlip ↦ ?_
  exact le_iSup_of_le φ (le_iSup_of_le hlip le_rfl)

/-! ### Part 2: Duality-gap approximation bounds -/

section GapBounds

private lemma exists_isMinOn_sub_continuous {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [Nonempty Ω] {f : Ω → ℝ} (hf : LowerSemicontinuous f) (g : C(Ω, ℝ)) :
    ∃ x₀ : Ω, ∀ x : Ω, f x₀ - g x₀ ≤ f x - g x := by
  have hlsc : LowerSemicontinuous (fun x ↦ f x - g x) := by
    simpa [sub_eq_add_neg] using hf.add g.continuous.neg.lowerSemicontinuous
  exact exists_isMinOn_of_lsc hlsc

private lemma inf_sub_le_inf_sub_add_norm {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [Nonempty Ω] {f : Ω → ℝ} (hf : LowerSemicontinuous f) (g₁ g₂ : C(Ω, ℝ)) :
    (⨅ x : Ω, (f x - g₁ x)) - (⨅ x : Ω, (f x - g₂ x)) ≤ ‖g₂ - g₁‖ := by
  obtain ⟨x₀, hx₀⟩ := exists_isMinOn_sub_continuous hf g₂
  have hbd₂ : BddBelow (range fun x : Ω ↦ f x - g₂ x) :=
    ⟨f x₀ - g₂ x₀, forall_mem_range.mpr hx₀⟩
  have hle : (⨅ x : Ω, (f x - g₁ x)) ≤ (⨅ x : Ω, (f x - g₂ x)) + ‖g₂ - g₁‖ := by
    refine le_trans (ciInf_le ?_ x₀) ?_
    · obtain ⟨y₀, hy₀⟩ := exists_isMinOn_sub_continuous hf g₁
      exact ⟨f y₀ - g₁ y₀, forall_mem_range.mpr hy₀⟩
    · have hinf₂ : (⨅ x : Ω, (f x - g₂ x)) = f x₀ - g₂ x₀ :=
        le_antisymm (ciInf_le hbd₂ x₀) (le_ciInf hx₀)
      have hnorm : g₂ x₀ - g₁ x₀ ≤ ‖g₂ - g₁‖ := by
        have h1 := ContinuousMap.norm_coe_le_norm (g₂ - g₁) x₀
        rw [Real.norm_eq_abs, ContinuousMap.sub_apply] at h1
        exact le_trans (le_abs_self _) h1
      linarith
  linarith

private lemma sum_dualLinearOp_norm_sub_le {V Ω : Type*} [Fintype V] [DecidableEq V]
    [TopologicalSpace Ω] [CompactSpace Ω] (E : Finset (V × V))
    (α β γ ψ : V × V → C(Ω, ℝ)) :
    ∑ u : V, ‖dualLinearOp E γ ψ u - dualLinearOp E α β u‖ ≤
      ∑ e ∈ E, (‖α e - γ e‖ + ‖β e - ψ e‖) := by
  have hterm : ∀ u : V, ‖dualLinearOp E γ ψ u - dualLinearOp E α β u‖ ≤
      ∑ e ∈ E.filter (fun e ↦ e.1 = u), ‖α e - γ e‖ +
        ∑ e ∈ E.filter (fun e ↦ e.2 = u), ‖β e - ψ e‖ := by
    intro u
    refine (ContinuousMap.norm_le _ (add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))).mpr fun x ↦ ?_
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply, dualLinearOp_apply, dualLinearOp_apply]
    have hsplit : -(∑ e ∈ E.filter (fun e ↦ e.1 = u), γ e x) -
          ∑ e ∈ E.filter (fun e ↦ e.2 = u), ψ e x -
          (-(∑ e ∈ E.filter (fun e ↦ e.1 = u), α e x) -
          ∑ e ∈ E.filter (fun e ↦ e.2 = u), β e x) =
        ∑ e ∈ E.filter (fun e ↦ e.1 = u), (α e x - γ e x) +
          ∑ e ∈ E.filter (fun e ↦ e.2 = u), (β e x - ψ e x) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
      have h1 := ContinuousMap.norm_coe_le_norm (α e - γ e) x
      rwa [Real.norm_eq_abs, ContinuousMap.sub_apply] at h1
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
      have h1 := ContinuousMap.norm_coe_le_norm (β e - ψ e) x
      rwa [Real.norm_eq_abs, ContinuousMap.sub_apply] at h1
  refine (Finset.sum_le_sum fun u _ ↦ hterm u).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib]
  have h1 : ∑ u : V, ∑ e ∈ E.filter (fun e ↦ e.1 = u), ‖α e - γ e‖ =
      ∑ e ∈ E, ‖α e - γ e‖ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  have h2 : ∑ u : V, ∑ e ∈ E.filter (fun e ↦ e.2 = u), ‖β e - ψ e‖ =
      ∑ e ∈ E, ‖β e - ψ e‖ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  rw [h1, h2, ← Finset.sum_add_distrib]

private lemma sum_graphDivOp_norm_sub_le {V Ω : Type*} [Fintype V] [DecidableEq V]
    [TopologicalSpace Ω] [CompactSpace Ω] (E : Finset (V × V))
    (φ ψ : V × V → C(Ω, ℝ)) :
    ∑ u : V, ‖graphDivOp E φ u - graphDivOp E ψ u‖ ≤
      2 * ∑ e ∈ E, ‖φ e - ψ e‖ := by
  have hterm : ∀ u : V, ‖graphDivOp E φ u - graphDivOp E ψ u‖ ≤
      ∑ e ∈ E.filter (fun e ↦ e.1 = u), ‖φ e - ψ e‖ +
        ∑ e ∈ E.filter (fun e ↦ e.2 = u), ‖φ e - ψ e‖ := by
    intro u
    refine (ContinuousMap.norm_le _ (add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))).mpr fun x ↦ ?_
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply, graphDivOp_apply, graphDivOp_apply]
    have hsplit : -(∑ e ∈ E.filter (fun e ↦ e.1 = u), φ e x) +
          ∑ e ∈ E.filter (fun e ↦ e.2 = u), φ e x -
          (-(∑ e ∈ E.filter (fun e ↦ e.1 = u), ψ e x) +
          ∑ e ∈ E.filter (fun e ↦ e.2 = u), ψ e x) =
        -(∑ e ∈ E.filter (fun e ↦ e.1 = u), (φ e x - ψ e x)) +
          ∑ e ∈ E.filter (fun e ↦ e.2 = u), (φ e x - ψ e x) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
      have h1 := ContinuousMap.norm_coe_le_norm (φ e - ψ e) x
      rwa [Real.norm_eq_abs, ContinuousMap.sub_apply] at h1
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
      have h1 := ContinuousMap.norm_coe_le_norm (φ e - ψ e) x
      rwa [Real.norm_eq_abs, ContinuousMap.sub_apply] at h1
  refine (Finset.sum_le_sum fun u _ ↦ hterm u).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib]
  have h1 : ∑ u : V, ∑ e ∈ E.filter (fun e ↦ e.1 = u), ‖φ e - ψ e‖ =
      ∑ e ∈ E, ‖φ e - ψ e‖ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  have h2 : ∑ u : V, ∑ e ∈ E.filter (fun e ↦ e.2 = u), ‖φ e - ψ e‖ =
      ∑ e ∈ E, ‖φ e - ψ e‖ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  rw [h1, h2, two_mul]

private lemma ereal_coe_sub_le_coe_of_le {a g c : ℝ} {b : EReal}
    (hgb : (g : EReal) ≤ b) (hac : a - g ≤ c) :
    (a : EReal) - b ≤ (c : EReal) := by
  cases b with
  | bot => exact absurd hgb (by simp)
  | top => simp
  | coe r =>
    rw [EReal.coe_le_coe_iff] at hgb
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

end GapBounds

/-- Sup-norm stability bound for the unconstrained general dual objective
(`content_supplementary.tex:164–195`). -/
theorem unconstrainedDualObjective_sub_le {V Ω : Type*} [Fintype V] [DecidableEq V]
    [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω] (E : Finset (V × V))
    {fV : V → Ω → ℝ} {fE : V × V → Ω × Ω → ℝ}
    (hfV : ∀ u, LowerSemicontinuous (fV u)) (hfE : ∀ e ∈ E, LowerSemicontinuous (fE e))
    (α β γ ψ : V × V → C(Ω, ℝ)) :
    unconstrainedDualObjective E fV fE α β - unconstrainedDualObjective E fV fE γ ψ ≤
      2 * ∑ e ∈ E, (‖α e - γ e‖ + ‖β e - ψ e‖) := by
  rw [unconstrainedDualObjective_def, unconstrainedDualObjective_def]
  have hV : ∑ u : V, (⨅ x : Ω, (fV u x - dualLinearOp E α β u x)) -
      ∑ u : V, (⨅ x : Ω, (fV u x - dualLinearOp E γ ψ u x)) ≤
      ∑ e ∈ E, (‖α e - γ e‖ + ‖β e - ψ e‖) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun u _ ↦
      inf_sub_le_inf_sub_add_norm (hfV u) (dualLinearOp E α β u)
        (dualLinearOp E γ ψ u)).trans (sum_dualLinearOp_norm_sub_le E α β γ ψ)
  have hE : ∑ e ∈ E, (⨅ p : Ω × Ω, (fE e p - α e p.1 - β e p.2)) -
      ∑ e ∈ E, (⨅ p : Ω × Ω, (fE e p - γ e p.1 - ψ e p.2)) ≤
      ∑ e ∈ E, (‖α e - γ e‖ + ‖β e - ψ e‖) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e he ↦ ?_
    let g₁ : C(Ω × Ω, ℝ) :=
      ⟨fun p ↦ α e p.1 + β e p.2,
        ((α e).continuous.comp continuous_fst).add ((β e).continuous.comp continuous_snd)⟩
    let g₂ : C(Ω × Ω, ℝ) :=
      ⟨fun p ↦ γ e p.1 + ψ e p.2,
        ((γ e).continuous.comp continuous_fst).add ((ψ e).continuous.comp continuous_snd)⟩
    have hinf := inf_sub_le_inf_sub_add_norm (hfE e he) g₁ g₂
    have hnorm : ‖g₂ - g₁‖ ≤ ‖α e - γ e‖ + ‖β e - ψ e‖ := by
      refine (ContinuousMap.norm_le _ (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        fun p ↦ ?_
      rw [Real.norm_eq_abs, ContinuousMap.sub_apply]
      have hpt : g₂ p - g₁ p = (γ e p.1 - α e p.1) + (ψ e p.2 - β e p.2) := by
        dsimp only [g₁, g₂, ContinuousMap.coe_mk]
        ring
      rw [hpt]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_sub_comm]
        have h1 := ContinuousMap.norm_coe_le_norm (α e - γ e) p.1
        rwa [Real.norm_eq_abs, ContinuousMap.sub_apply] at h1
      · rw [abs_sub_comm]
        have h1 := ContinuousMap.norm_coe_le_norm (β e - ψ e) p.2
        rwa [Real.norm_eq_abs, ContinuousMap.sub_apply] at h1
    have heq₁ : (⨅ p : Ω × Ω, (fE e p - g₁ p)) =
        ⨅ p : Ω × Ω, (fE e p - α e p.1 - β e p.2) := by
      congr 1; ext p; dsimp only [g₁, ContinuousMap.coe_mk]; ring
    have heq₂ : (⨅ p : Ω × Ω, (fE e p - g₂ p)) =
        ⨅ p : Ω × Ω, (fE e p - γ e p.1 - ψ e p.2) := by
      congr 1; ext p; dsimp only [g₂, ContinuousMap.coe_mk]; ring
    rw [heq₁, heq₂] at hinf
    exact hinf.trans hnorm
  linarith

/-- Sup-norm bound comparing any unconstrained dual value to `(R-D^n)`. -/
theorem dualObjective_sub_polyDualVal_le {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin M))} [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (E : Finset (V × V))
    {fV : V → Ω → ℝ} {fE : V × V → Ω × Ω → ℝ}
    (hfV : ∀ u, LowerSemicontinuous (fV u)) (hfE : ∀ e ∈ E, LowerSemicontinuous (fE e))
    {n : ℕ} (α β γ ψ : V × V → C(Ω, ℝ))
    (hpoly : ∀ e ∈ E, IsPolyOfDegreeLe n (γ e) ∧ IsPolyOfDegreeLe n (ψ e)) :
    (unconstrainedDualObjective E fV fE α β : EReal) - polyDualVal E fV fE n ≤
      ((2 * ∑ e ∈ E, (‖α e - γ e‖ + ‖β e - ψ e‖) : ℝ) : EReal) := by
  rw [polyDualVal_eq_unconstrainedPolyDualVal E hfV hfE n]
  have hle : (unconstrainedDualObjective E fV fE γ ψ : EReal) ≤
      unconstrainedPolyDualVal E fV fE n := by
    rw [unconstrainedPolyDualVal_def]
    exact le_iSup_of_le γ (le_iSup_of_le ψ (le_iSup_of_le hpoly le_rfl))
  exact ereal_coe_sub_le_coe_of_le hle (unconstrainedDualObjective_sub_le E hfV hfE α β γ ψ)

/-- Sup-norm bound comparing any metric dual objective to `(mR-D^n)` (`content.tex:333–345`). -/
theorem metricDualObjective_sub_metricPolyDualVal_le {V : Type*} [Fintype V] [DecidableEq V]
    {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (E : Finset (V × V))
    {fV : V → Ω → ℝ} (hfV : ∀ u, LowerSemicontinuous (fV u)) (d : Ω × Ω → ℝ)
    {n : ℕ} (ψ φ : V × V → C(Ω, ℝ))
    (hpoly : ∀ e ∈ E, IsPolyOfDegreeLe n (φ e))
    (hlip : ∀ e ∈ E, IsOneLipschitz d (φ e)) :
    metricDualObjective E fV ψ - metricPolyDualVal E fV d n ≤
      ((2 * ∑ e ∈ E, ‖φ e - ψ e‖ : ℝ) : EReal) := by
  have hψ_eq : metricDualObjective E fV ψ =
      ((∑ u : V, negSupportReal (graphDivOp E ψ u) (fV u) : ℝ) : EReal) := by
    rw [metricDualObjective_def]
    simp_rw [fun u ↦ neg_probSupportFun_eq_negSupportReal (graphDivOp E ψ u) (hfV u)]
    rw [ereal_coe_finset_sum]
  have hφ_eq : metricDualObjective E fV φ =
      ((∑ u : V, negSupportReal (graphDivOp E φ u) (fV u) : ℝ) : EReal) := by
    rw [metricDualObjective_def]
    simp_rw [fun u ↦ neg_probSupportFun_eq_negSupportReal (graphDivOp E φ u) (hfV u)]
    rw [ereal_coe_finset_sum]
  have hle_val : metricDualObjective E fV φ ≤ metricPolyDualVal E fV d n := by
    rw [metricPolyDualVal_def]
    exact le_iSup_of_le φ (le_iSup_of_le hpoly (le_iSup_of_le hlip le_rfl))
  rw [hφ_eq] at hle_val
  rw [hψ_eq]
  refine ereal_coe_sub_le_coe_of_le hle_val ?_
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun u _ ↦ ?_).trans (sum_graphDivOp_norm_sub_le E φ ψ)
  rw [negSupportReal_def, negSupportReal_def]
  exact inf_sub_le_inf_sub_add_norm (hfV u) (graphDivOp E ψ u) (graphDivOp E φ u)

/-! ### Part 3: Stone–Weierstrass polynomial density -/

section StoneWeierstrassPoly

private def polySubalgebra {M : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin M))) :
    Subalgebra ℝ C(Ω, ℝ) where
  carrier := {g : C(Ω, ℝ) | ∃ n : ℕ, IsPolyOfDegreeLe n g}
  mul_mem' := by
    intro f g hf hg
    rcases hf with ⟨n₁, hf⟩
    rcases hg with ⟨n₂, hg⟩
    rw [isPolyOfDegreeLe_iff] at hf hg
    rcases hf with ⟨p, hp, hfeq⟩
    rcases hg with ⟨q, hq, hgeq⟩
    refine ⟨n₁ + n₂, isPolyOfDegreeLe_iff.mpr
      ⟨p * q, (MvPolynomial.totalDegree_mul p q).trans (Nat.add_le_add hp hq), fun x ↦ by
        simp [hfeq x, hgeq x]⟩⟩
  add_mem' := by
    intro f g hf hg
    rcases hf with ⟨n₁, hf⟩
    rcases hg with ⟨n₂, hg⟩
    rw [isPolyOfDegreeLe_iff] at hf hg
    rcases hf with ⟨p, hp, hfeq⟩
    rcases hg with ⟨q, hq, hgeq⟩
    refine ⟨max n₁ n₂, isPolyOfDegreeLe_iff.mpr
      ⟨p + q, (MvPolynomial.totalDegree_add p q).trans (max_le_max hp hq), fun x ↦ by
        simp [hfeq x, hgeq x]⟩⟩
  algebraMap_mem' r :=
    ⟨0, isPolyOfDegreeLe_iff.mpr ⟨MvPolynomial.C r, by simp, fun x ↦ by simp⟩⟩

private lemma polySubalgebra_separatesPoints {M : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin M))) :
    (polySubalgebra Ω).SeparatesPoints := by
  intro x y hxy
  have hne : (x : EuclideanSpace ℝ (Fin M)) ≠ (y : EuclideanSpace ℝ (Fin M)) :=
    Subtype.coe_ne_coe.mpr hxy
  obtain ⟨i, hi⟩ : ∃ i : Fin M, (x : EuclideanSpace ℝ (Fin M)) i ≠
    (y : EuclideanSpace ℝ (Fin M)) i := by
    by_contra h
    push Not at h
    exact hne (PiLp.ext h)
  let coord : C(Ω, ℝ) :=
    ⟨fun z : Ω ↦ (z : EuclideanSpace ℝ (Fin M)) i,
      (EuclideanSpace.proj i).continuous.comp continuous_subtype_val⟩
  have hmem : coord ∈ polySubalgebra Ω :=
    ⟨1, isPolyOfDegreeLe_iff.mpr ⟨MvPolynomial.X i, (MvPolynomial.totalDegree_X i).le, fun z ↦ by
      simp only [MvPolynomial.eval_X]; rfl⟩⟩
  exact ⟨coord, ⟨coord, hmem, rfl⟩, hi⟩

end StoneWeierstrassPoly

/-- Stone–Weierstrass density of polynomials on compact subsets `Ω ⊆ ℝ^M`. -/
theorem exists_poly_dist_lt {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} [CompactSpace Ω]
    (f : C(Ω, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ p : C(Ω, ℝ), IsPolyOfDegreeLe n p ∧ ‖p - f‖ < ε := by
  obtain ⟨⟨p, n, hp⟩, hdist⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      (polySubalgebra Ω) (polySubalgebra_separatesPoints Ω) f ε hε
  exact ⟨n, p, hp, hdist⟩

/-! ### Part 4: Qualitative convergence of `(R-D^n)` (Theorem 3.1) -/

/-- **Theorem 3.1 (`thm:polynomial_duality_gap_vanishes`)**: for compact nonempty `Ω ⊆ ℝ^M`,
lower semicontinuous unary costs `fV`, and continuous pairwise costs `fE`, the polynomial duality
gap `(R-P) - (R-D^n)` decreases monotonically to `0` as `n → ∞`. -/
theorem polyDualVal_tendsto_localMarginalVal {V : Type*} [Fintype V] [DecidableEq V]
    {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (E : Finset (V × V))
    {fV : V → Ω → ℝ} {fE : V × V → Ω × Ω → ℝ}
    (hfV : ∀ u, LowerSemicontinuous (fV u)) (hfE : ∀ e ∈ E, Continuous (fE e)) :
    Antitone (fun n ↦ localMarginalVal E fV fE - polyDualVal E fV fE n) ∧
      (∀ n, 0 ≤ localMarginalVal E fV fE - polyDualVal E fV fE n) ∧
      Filter.Tendsto (fun n ↦ localMarginalVal E fV fE - polyDualVal E fV fE n)
        Filter.atTop (𝓝 0) := by
  have hfE_lsc : ∀ e ∈ E, LowerSemicontinuous (fE e) := fun e he ↦
    (hfE e he).lowerSemicontinuous
  obtain ⟨hstrong, _⟩ := strong_duality_and_primal_existence E hfV hfE_lsc
  obtain ⟨hL_ne_top, hL_ne_bot⟩ := localMarginalVal_ne_top_and_ne_bot E hfV hfE_lsc
  let L : ℝ := (localMarginalVal E fV fE).toReal
  have hL_coe : (L : EReal) = localMarginalVal E fV fE :=
    EReal.coe_toReal hL_ne_top hL_ne_bot
  have hP_ge : ∀ n : ℕ, (unconstrainedDualObjective E fV fE 0 0 : EReal) ≤
      polyDualVal E fV fE n := fun n ↦ by
    rw [polyDualVal_eq_unconstrainedPolyDualVal E hfV hfE_lsc n, unconstrainedPolyDualVal_def]
    have hzero : IsPolyOfDegreeLe n (0 : C(Ω, ℝ)) :=
      isPolyOfDegreeLe_iff.mpr ⟨0, by simp, fun x ↦ by simp⟩
    exact le_iSup_of_le 0 (le_iSup_of_le 0 (le_iSup_of_le (fun _ _ ↦ ⟨hzero, hzero⟩) le_rfl))
  have hP_le : ∀ n : ℕ, polyDualVal E fV fE n ≤ (L : EReal) := fun n ↦ by
    rw [hL_coe]
    exact polyDualVal_le_localMarginalVal E hfV hfE_lsc n
  have hP_coe : ∀ n : ℕ, ((polyDualVal E fV fE n).toReal : EReal) = polyDualVal E fV fE n :=
    fun n ↦ EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top L) (hP_le n))
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hP_ge n))
  have hgap_coe : ∀ n : ℕ, localMarginalVal E fV fE - polyDualVal E fV fE n =
      ((L - (polyDualVal E fV fE n).toReal : ℝ) : EReal) := fun n ↦ by
    conv_lhs => rw [← hL_coe, ← hP_coe n, ← EReal.coe_sub]
  have hgap_nonneg_real : ∀ n : ℕ, 0 ≤ L - (polyDualVal E fV fE n).toReal := fun n ↦ by
    have h := hP_le n
    conv_lhs at h => rw [← hP_coe n]
    rw [EReal.coe_le_coe_iff] at h
    linarith
  have hanti : Antitone (fun n ↦ localMarginalVal E fV fE - polyDualVal E fV fE n) := by
    intro m n hmn
    change localMarginalVal E fV fE - polyDualVal E fV fE n ≤
      localMarginalVal E fV fE - polyDualVal E fV fE m
    rw [hgap_coe m, hgap_coe n, EReal.coe_le_coe_iff]
    have hpmn := polyDualVal_mono E fV fE hmn
    conv_lhs at hpmn => rw [← hP_coe m]
    conv_rhs at hpmn => rw [← hP_coe n]
    rw [EReal.coe_le_coe_iff] at hpmn
    linarith
  have hnonneg : ∀ n, 0 ≤ localMarginalVal E fV fE - polyDualVal E fV fE n := fun n ↦ by
    rw [hgap_coe n, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact hgap_nonneg_real n
  refine ⟨hanti, hnonneg, ?_⟩
  have hreal_tendsto : Filter.Tendsto (fun n ↦ L - (polyDualVal E fV fE n).toReal)
      Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt_uncon : ((L - ε / 2 : ℝ) : EReal) < unconstrainedDualVal E fV fE := by
      rw [← localMarginalDualVal_eq_unconstrainedDualVal E hfV hfE_lsc, ← hstrong, ← hL_coe,
        EReal.coe_lt_coe_iff]
      linarith
    rw [unconstrainedDualVal_def] at hlt_uncon
    obtain ⟨α, hlt1⟩ := lt_iSup_iff.mp hlt_uncon
    obtain ⟨β, hαβ⟩ := lt_iSup_iff.mp hlt1
    rw [EReal.coe_lt_coe_iff] at hαβ
    let δ : ℝ := ε / (8 * ((E.card : ℝ) + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    choose n1 γ hγ_poly hγ_dist using fun e : V × V ↦ exists_poly_dist_lt (α e) hδ
    choose n2 ψ hψ_poly hψ_dist using fun e : V × V ↦ exists_poly_dist_lt (β e) hδ
    let N : ℕ := E.sup (fun e ↦ max (n1 e) (n2 e))
    have hpoly_N : ∀ e ∈ E, IsPolyOfDegreeLe N (γ e) ∧ IsPolyOfDegreeLe N (ψ e) := by
      intro e he
      have h1 : n1 e ≤ N := (le_max_left _ _).trans
        (Finset.le_sup (f := fun e ↦ max (n1 e) (n2 e)) he)
      have h2 : n2 e ≤ N := (le_max_right _ _).trans
        (Finset.le_sup (f := fun e ↦ max (n1 e) (n2 e)) he)
      exact ⟨(hγ_poly e).mono h1, (hψ_poly e).mono h2⟩
    have hgapN := dualObjective_sub_polyDualVal_le E hfV hfE_lsc α β γ ψ hpoly_N
    conv_lhs at hgapN => rw [← hP_coe N, ← EReal.coe_sub]
    rw [EReal.coe_le_coe_iff] at hgapN
    have hsum_bd : 2 * ∑ e ∈ E, (‖α e - γ e‖ + ‖β e - ψ e‖) < ε / 2 := by
      have hterm_lt : ∀ e ∈ E, ‖α e - γ e‖ + ‖β e - ψ e‖ < 2 * δ := fun e _ ↦ by
        rw [norm_sub_rev (α e) (γ e), norm_sub_rev (β e) (ψ e)]
        linarith [hγ_dist e, hψ_dist e]
      have hle_sum : ∑ e ∈ E, (‖α e - γ e‖ + ‖β e - ψ e‖) ≤ ∑ _e ∈ E, (2 * δ) :=
        Finset.sum_le_sum fun e he ↦ (hterm_lt e he).le
      rw [Finset.sum_const, nsmul_eq_mul] at hle_sum
      have hmul : 2 * ((E.card : ℝ) * (2 * δ)) =
          (ε / 2) * ((E.card : ℝ) / ((E.card : ℝ) + 1)) := by
        dsimp only [δ]
        field_simp
        ring
      have hfrac : (E.card : ℝ) / ((E.card : ℝ) + 1) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith)
      have hmul_lt : 2 * ((E.card : ℝ) * (2 * δ)) < ε / 2 := by
        rw [hmul]
        nlinarith
      linarith
    refine ⟨N, fun n hn ↦ ?_⟩
    have hP_mono : (polyDualVal E fV fE N).toReal ≤ (polyDualVal E fV fE n).toReal := by
      have h1 := polyDualVal_mono E fV fE hn
      conv_lhs at h1 => rw [← hP_coe N]
      conv_rhs at h1 => rw [← hP_coe n]
      rwa [EReal.coe_le_coe_iff] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hgap_nonneg_real n)]
    linarith
  have hcoe_tendsto : Filter.Tendsto (fun n ↦ ((L - (polyDualVal E fV fE n).toReal : ℝ) : EReal))
      Filter.atTop (𝓝 ((0 : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr hreal_tendsto
  simpa only [← hgap_coe, EReal.coe_zero] using hcoe_tendsto

/-- **Theorem 3.1 (tree specialization)**: when `(V, E)` is a directed tree and `V` is nonempty,
the polynomial duality gap `(P) - (R-D^n)` decreases monotonically to `0` as `n → ∞`. -/
theorem polyDualVal_tendsto_mrfPrimalVal_of_isDirectedTree {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (E : Finset (V × V)) (hT : IsDirectedTree E)
    {fV : V → Ω → ℝ} {fE : V × V → Ω × Ω → ℝ}
    (hfV : ∀ u, LowerSemicontinuous (fV u)) (hfE : ∀ e ∈ E, Continuous (fE e)) :
    Antitone (fun n ↦ mrfPrimalVal E fV fE - polyDualVal E fV fE n) ∧
      (∀ n, 0 ≤ mrfPrimalVal E fV fE - polyDualVal E fV fE n) ∧
      Filter.Tendsto (fun n ↦ mrfPrimalVal E fV fE - polyDualVal E fV fE n)
        Filter.atTop (𝓝 0) := by
  have htight := (localMarginalVal_eq_mrfPrimalVal_of_isDirectedTree E hT hfV
    (fun e he ↦ (hfE e he).lowerSemicontinuous)).2
  simpa only [← htight] using polyDualVal_tendsto_localMarginalVal E hfV hfE

end Papers.arxiv_2308_00079

end
