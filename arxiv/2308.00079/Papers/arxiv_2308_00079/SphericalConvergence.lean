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

public import Papers.arxiv_2308_00079.Defs
public import Papers.arxiv_2308_00079.PolyGapCore
public import Papers.arxiv_2308_00079.SphericalJackson
public import Papers.arxiv_2308_00079.SphericalJacksonRates
public import PaperLib.Geometry.Riemannian.SphereSobolev.Volume

import PaperLib.Geometry.Riemannian.SphereSobolev.Stereographic

/-!
# Quantitative Spherical Polynomial Convergence Rates (Theorems 3.2, 3.6 and Corollary 3.3)

This file formalizes the quantitative convergence rates for polynomial dual hierarchies on the
unit `m`-sphere `S^m ⊆ ℝ^{m+1}` from Section 3 of Kenis, Laude, and Patrinos (2023), *Convex
relaxations for large-scale graphically structured nonconvex problems with spherical constraints:
An optimal transport approach* (`arXiv:2308.00079`):

* `general_spherical_convergence_rate` and `general_spherical_convergence_rate_tree`: Theorem 3.2
  (`thm:GeneralmetricProblemConvergenceRate`, `content.tex:210–212`, Appendix E
  `content_supplementary.tex:203–225`), establishing the `4 C_m ∑_{e ∈ E} ω_e(1/n)` duality-gap
  rate for `(R-D^n)` on `S^m` for all `m : ℕ` (and exact primal-dual rate on directed trees).
* `jackson_geodesic_general_rate` and `jackson_geodesic_general_rate_tree`: Corollary 3.3
  (`thm:jackson`, `content.tex:218–220`), specializing Theorem 3.2 to geodesic pairwise costs
  `f_e = d_g` with both the sharp `4 C_m |E| / n` bound and the literal `4 C_m |E| m / n` bound.
* `geodesic_metric_convergence_rate` and `geodesic_metric_convergence_rate_tree`: Theorem 3.6
  (`thm:geodesic_approximation`, `content.tex:228–230`), establishing the improved `2 |E| C_m / n`
  rate for the Lipschitz-constrained metric polynomial hierarchy `(mR-D^n)` on `S^m` for all
  `m : ℕ` (and exact primal-dual rate on directed trees).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped BigOperators Topology
open MeasureTheory Set Filter

namespace Papers.arxiv_2308_00079

/-! ### Private auxiliary lemmas -/

private lemma nonempty_unitSphere (m : ℕ) : Nonempty (UnitSphere m) :=
  ⟨⟨EuclideanSpace.single 0 (1 : ℝ), by simp [PiLp.norm_single]⟩⟩

private lemma ereal_sub_self_of_ne {a : EReal} (htop : a ≠ ⊤) (hbot : a ≠ ⊥) :
    a - a = 0 := by
  have hcoe : (a.toReal : EReal) = a := EReal.coe_toReal htop hbot
  rw [← hcoe, ← EReal.coe_sub, sub_self, EReal.coe_zero]

private lemma ereal_sub_nonneg_of_le {a b : EReal} (hab : b ≤ a) (ha_top : a ≠ ⊤)
    (hb_bot : b ≠ ⊥) : 0 ≤ a - b := by
  have ha_bot : a ≠ ⊥ := ne_bot_of_le_ne_bot hb_bot hab
  have hb_top : b ≠ ⊤ := ne_top_of_le_ne_top ha_top hab
  rw [← EReal.coe_toReal ha_top ha_bot, ← EReal.coe_toReal hb_top hb_bot, ← EReal.coe_sub,
    ← EReal.coe_zero, EReal.coe_le_coe_iff]
  have hreal : b.toReal ≤ a.toReal := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hb_top hb_bot, EReal.coe_toReal ha_top ha_bot]
    exact hab
  linarith

private lemma continuous_of_hasProdModulus_sphere {m : ℕ} {ω : ℝ → ℝ}
    {f : UnitSphere m × UnitSphere m → ℝ}
    (hmod : HasProdModulusOfContinuity (sphereGeodesicDist m) ω f) :
    Continuous f := by
  obtain ⟨hmono, hcont0, hω0, hx, hy⟩ := hasProdModulusOfContinuity_iff.mp hmod
  rw [continuous_iff_continuousAt]
  intro p
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hω_lim : Tendsto ω (𝓝 0) (𝓝 0) := by
    simpa [hω0] using hcont0.tendsto
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hω_lim (ε / 2) (half_pos hε)
  have hd1 : Continuous (fun q : UnitSphere m × UnitSphere m ↦ TauCeti.sphereDist q.1 p.1) :=
    TauCeti.continuous_sphereDist.comp (continuous_fst.prodMk continuous_const)
  have hd2 : Continuous (fun q : UnitSphere m × UnitSphere m ↦ TauCeti.sphereDist q.2 p.2) :=
    TauCeti.continuous_sphereDist.comp (continuous_snd.prodMk continuous_const)
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousAt_iff.mp hd1.continuousAt δ hδ_pos
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.continuousAt_iff.mp hd2.continuousAt δ hδ_pos
  refine ⟨min η₁ η₂, lt_min hη₁_pos hη₂_pos, fun q hq ↦ ?_⟩
  have h1 : TauCeti.sphereDist q.1 p.1 < δ := by
    have h := hη₁ (lt_of_lt_of_le hq (min_le_left _ _))
    rwa [TauCeti.sphereDist_self, Real.dist_eq, sub_zero,
      abs_of_nonneg (TauCeti.sphereDist_nonneg _ _)] at h
  have h2 : TauCeti.sphereDist q.2 p.2 < δ := by
    have h := hη₂ (lt_of_lt_of_le hq (min_le_right _ _))
    rwa [TauCeti.sphereDist_self, Real.dist_eq, sub_zero,
      abs_of_nonneg (TauCeti.sphereDist_nonneg _ _)] at h
  have hω1 : ω (TauCeti.sphereDist q.1 p.1) < ε / 2 := by
    have h := hδ (x := TauCeti.sphereDist q.1 p.1) (by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (TauCeti.sphereDist_nonneg q.1 p.1)])
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have hω2 : ω (TauCeti.sphereDist q.2 p.2) < ε / 2 := by
    have h := hδ (x := TauCeti.sphereDist q.2 p.2) (by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (TauCeti.sphereDist_nonneg q.2 p.2)])
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  rw [Real.dist_eq]
  calc |f q - f p|
      = |(f (q.1, q.2) - f (p.1, q.2)) + (f (p.1, q.2) - f (p.1, p.2))| := by ring_nf
    _ ≤ |f (q.1, q.2) - f (p.1, q.2)| + |f (p.1, q.2) - f (p.1, p.2)| := abs_add_le _ _
    _ ≤ ω (TauCeti.sphereDist q.1 p.1) + ω (TauCeti.sphereDist q.2 p.2) :=
        add_le_add (hx q.1 p.1 q.2) (hy p.1 q.2 p.2)
    _ < ε / 2 + ε / 2 := add_lt_add hω1 hω2
    _ = ε := add_halves ε

private lemma sphereGeodesicDist_hasProdModulus (m : ℕ) :
    HasProdModulusOfContinuity (sphereGeodesicDist m) id (sphereGeodesicDist m) := by
  rw [hasProdModulusOfContinuity_iff]
  refine ⟨monotoneOn_id, continuousAt_id, rfl, fun x₁ x₂ y ↦ ?_, fun x y₁ y₂ ↦ ?_⟩
  · change |TauCeti.sphereDist x₁ y - TauCeti.sphereDist x₂ y| ≤ TauCeti.sphereDist x₁ x₂
    exact abs_le.mpr
      ⟨by linarith [PaperLib.sphereDist_triangle x₂ x₁ y, TauCeti.sphereDist_symm x₂ x₁],
       by linarith [PaperLib.sphereDist_triangle x₁ x₂ y]⟩
  · change |TauCeti.sphereDist x y₁ - TauCeti.sphereDist x y₂| ≤ TauCeti.sphereDist y₁ y₂
    exact abs_le.mpr
      ⟨by linarith [PaperLib.sphereDist_triangle x y₁ y₂],
       by linarith [PaperLib.sphereDist_triangle x y₂ y₁, TauCeti.sphereDist_symm y₂ y₁]⟩

private lemma dualObjective_le_unconstrainedDualObjective {V Ω : Type*} [Fintype V]
    [DecidableEq V] [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [T2Space Ω] (E : Finset (V × V)) {fV : V → Ω → ℝ}
    {fE : V × V → Ω × Ω → ℝ} (hfV : ∀ u, LowerSemicontinuous (fV u))
    (α β : V × V → C(Ω, ℝ)) (hfeas : ∀ e ∈ E, (α e, β e) ∈ dualConstraintSet (fE e)) :
    dualObjective E fV α β ≤ (unconstrainedDualObjective E fV fE α β : EReal) := by
  rw [dualObjective_def, unconstrainedDualObjective_def]
  simp_rw [fun u ↦ neg_probSupportFun_eq_negSupportReal (dualLinearOp E α β u) (hfV u)]
  rw [← ereal_coe_finset_sum, EReal.coe_le_coe_iff]
  simp_rw [negSupportReal_def]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun e he ↦ ?_)
  exact le_ciInf fun p ↦ by linarith [(mem_dualConstraintSet.mp (hfeas e he)) p.1 p.2]

private lemma norm_sphereJacksonOp_sub_le {m n : ℕ} {C : ℝ} (hC : 0 ≤ C) {ω : ℝ → ℝ}
    (hω_nn : 0 ≤ ω (1 / (n : ℝ))) (φ : C(UnitSphere m, ℝ))
    (hpt : ∀ x : UnitSphere m, |sphereJacksonOp m n φ x - φ x| ≤ C * ω (1 / (n : ℝ))) :
    ‖φ - sphereJacksonOp m n φ‖ ≤ C * ω (1 / (n : ℝ)) := by
  rw [norm_sub_rev]
  refine (ContinuousMap.norm_le _ (mul_nonneg hC hω_nn)).mpr fun x ↦ ?_
  simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using hpt x

private lemma isLipschitzWithConst_one_iff {Ω : Type*} {d : Ω × Ω → ℝ} {φ : Ω → ℝ} :
    IsLipschitzWithConst d 1 φ ↔ IsOneLipschitz d φ := by
  simp only [isLipschitzWithConst_iff, isOneLipschitz_iff, one_mul]

private lemma metricDualObjective_ne_bot {V Ω : Type*} [Fintype V] [DecidableEq V]
    [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [T2Space Ω] (E : Finset (V × V)) {fV : V → Ω → ℝ}
    (hfV : ∀ u, LowerSemicontinuous (fV u)) (φ : V × V → C(Ω, ℝ)) :
    metricDualObjective E fV φ ≠ ⊥ := by
  rw [metricDualObjective_def]
  simp_rw [fun u ↦ neg_probSupportFun_eq_negSupportReal (graphDivOp E φ u) (hfV u)]
  rw [← ereal_coe_finset_sum]
  exact EReal.coe_ne_bot _

/-! ### Theorem 3.2: General spherical polynomial convergence rate -/

/-- **Theorem 3.2** (`thm:GeneralmetricProblemConvergenceRate`, `content.tex:210–212`,
Appendix E `content_supplementary.tex:203–225`): for every dimension `m : ℕ`, there exists a
constant `C > 0` depending only on `m` such that for any finite directed graph `(V, E)`, lower
semicontinuous unary costs `fV` on `S^m`, pairwise costs `fE` with geodesic continuity moduli
`ω_e` (`e ∈ E`), and every polynomial degree `n ≥ 1`, the duality gap `(R-P) - (R-D^n)` satisfies
`0 ≤ (R-P) - (R-D^n) ≤ 4 C ∑_{e ∈ E} ω_e(1/n)`. -/
theorem general_spherical_convergence_rate (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V))
        (ω : V × V → ℝ → ℝ) {fV : V → UnitSphere m → ℝ}
        {fE : V × V → UnitSphere m × UnitSphere m → ℝ},
        (∀ u, LowerSemicontinuous (fV u)) →
        (∀ e ∈ E, HasProdModulusOfContinuity (sphereGeodesicDist m) (ω e) (fE e)) →
        ∀ n : ℕ, 1 ≤ n →
          0 ≤ localMarginalVal E fV fE - polyDualVal E fV fE n ∧
            localMarginalVal E fV fE - polyDualVal E fV fE n ≤
              ((4 * C * ∑ e ∈ E, ω e (1 / (n : ℝ)) : ℝ) : EReal) := by
  have : Nonempty (UnitSphere m) := nonempty_unitSphere m
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨1, zero_lt_one, fun {V} _ _ E ω fV fE hfV hfE_mod n hn ↦ ?_⟩
    have hfE_lsc : ∀ e ∈ E, LowerSemicontinuous (fE e) := fun e he ↦
      (continuous_of_hasProdModulus_sphere (hfE_mod e he)).lowerSemicontinuous
    obtain ⟨hstrong, _⟩ := strong_duality_and_primal_existence E hfV hfE_lsc
    obtain ⟨hL_top, hL_bot⟩ := localMarginalVal_ne_top_and_ne_bot E hfV hfE_lsc
    obtain ⟨φStar, ψStar, hfeas, hopt, _, _, _⟩ :=
      dual_maximizer_existence_cConcave E (sphereGeodesicDist 0) TauCeti.continuous_sphereDist
        (fun p ↦ TauCeti.sphereDist_nonneg p.1 p.2) TauCeti.sphereDist_self ω hfV hfE_mod
    have hpoly : ∀ e ∈ E, IsPolyOfDegreeLe n (φStar e) ∧ IsPolyOfDegreeLe n (ψStar e) :=
      fun e _ ↦ ⟨(isPolyOfDegreeLe_one_unitSphere_zero (φStar e)).mono hn,
        (isPolyOfDegreeLe_one_unitSphere_zero (ψStar e)).mono hn⟩
    have hge : localMarginalVal E fV fE ≤ polyDualVal E fV fE n := by
      rw [hstrong, ← hopt, polyDualVal_def]
      exact le_iSup_of_le φStar (le_iSup_of_le ψStar
        (le_iSup_of_le hpoly (le_iSup_of_le hfeas le_rfl)))
    have hle : polyDualVal E fV fE n ≤ localMarginalVal E fV fE :=
      polyDualVal_le_localMarginalVal E hfV hfE_lsc n
    have hgap0 : localMarginalVal E fV fE - polyDualVal E fV fE n = 0 := by
      rw [le_antisymm hle hge, ereal_sub_self_of_ne hL_top hL_bot]
    rw [hgap0]
    refine ⟨le_rfl, ?_⟩
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun e he ↦ ?_)
    obtain ⟨hmono, _, hω0, _, _⟩ := hasProdModulusOfContinuity_iff.mp (hfE_mod e he)
    rw [← hω0]
    exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by positivity)) (by positivity)
  · have hm : 1 ≤ m := hm_pos
    obtain ⟨C, hC_pos, hbound⟩ := sphereJacksonOp_uniform_bound hm
    refine ⟨C, hC_pos, fun {V} _ _ E ω fV fE hfV hfE_mod n hn ↦ ?_⟩
    have hfE_lsc : ∀ e ∈ E, LowerSemicontinuous (fE e) := fun e he ↦
      (continuous_of_hasProdModulus_sphere (hfE_mod e he)).lowerSemicontinuous
    obtain ⟨hstrong, _⟩ := strong_duality_and_primal_existence E hfV hfE_lsc
    obtain ⟨hL_top, hL_bot⟩ := localMarginalVal_ne_top_and_ne_bot E hfV hfE_lsc
    obtain ⟨α, β, hfeas, hopt, _, _, hmod⟩ :=
      dual_maximizer_existence_cConcave E (sphereGeodesicDist m) TauCeti.continuous_sphereDist
        (fun p ↦ TauCeti.sphereDist_nonneg p.1 p.2) TauCeti.sphereDist_self ω hfV hfE_mod
    let γ : V × V → C(UnitSphere m, ℝ) := fun e ↦ sphereJacksonOp m n (α e)
    let ψ : V × V → C(UnitSphere m, ℝ) := fun e ↦ sphereJacksonOp m n (β e)
    have hpoly : ∀ e ∈ E, IsPolyOfDegreeLe n (γ e) ∧ IsPolyOfDegreeLe n (ψ e) := fun e _ ↦
      ⟨sphereJacksonOp_isPolyOfDegreeLe m n (α e), sphereJacksonOp_isPolyOfDegreeLe m n (β e)⟩
    have hP_ne_bot : polyDualVal E fV fE n ≠ ⊥ := by
      rw [polyDualVal_eq_unconstrainedPolyDualVal E hfV hfE_lsc n, unconstrainedPolyDualVal_def]
      exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
        (le_iSup_of_le γ (le_iSup_of_le ψ (le_iSup_of_le hpoly le_rfl)))
    have hnonneg : 0 ≤ localMarginalVal E fV fE - polyDualVal E fV fE n :=
      ereal_sub_nonneg_of_le (polyDualVal_le_localMarginalVal E hfV hfE_lsc n) hL_top hP_ne_bot
    have huncon_eq :
        (unconstrainedDualObjective E fV fE α β : EReal) = localMarginalVal E fV fE := by
      refine le_antisymm ?_ ?_
      · rw [hstrong, localMarginalDualVal_eq_unconstrainedDualVal E hfV hfE_lsc,
          unconstrainedDualVal_def]
        exact le_iSup₂ (f := fun (g₁ g₂ : V × V → C(UnitSphere m, ℝ)) ↦
          (unconstrainedDualObjective E fV fE g₁ g₂ : EReal)) α β
      · rw [hstrong, ← hopt]
        exact dualObjective_le_unconstrainedDualObjective E hfV α β hfeas
    have hgap := dualObjective_sub_polyDualVal_le E hfV hfE_lsc α β γ ψ hpoly
    rw [huncon_eq] at hgap
    refine ⟨hnonneg, hgap.trans ?_⟩
    rw [EReal.coe_le_coe_iff]
    have hsum_le : ∑ e ∈ E, (‖α e - γ e‖ + ‖β e - ψ e‖) ≤
        ∑ e ∈ E, (2 * C * ω e (1 / (n : ℝ))) := by
      refine Finset.sum_le_sum fun e he ↦ ?_
      obtain ⟨hmono, _, hω0, _, _⟩ := hasProdModulusOfContinuity_iff.mp (hfE_mod e he)
      have hω_nn : 0 ≤ ω e (1 / (n : ℝ)) := by
        rw [← hω0]
        exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by positivity)) (by positivity)
      have hα_bd : ‖α e - γ e‖ ≤ C * ω e (1 / (n : ℝ)) :=
        norm_sphereJacksonOp_sub_le hC_pos.le hω_nn (α e)
          (hbound n hn (ω e) (α e) (hmod e he).1)
      have hβ_bd : ‖β e - ψ e‖ ≤ C * ω e (1 / (n : ℝ)) :=
        norm_sphereJacksonOp_sub_le hC_pos.le hω_nn (β e)
          (hbound n hn (ω e) (β e) (hmod e he).2)
      linarith
    have hmul : 2 * ∑ e ∈ E, (2 * C * ω e (1 / (n : ℝ))) =
        4 * C * ∑ e ∈ E, ω e (1 / (n : ℝ)) := by
      rw [← Finset.mul_sum]; ring
    linarith

/-- **Theorem 3.2 (tree specialization)**: when `(V, E)` is a directed tree with nonempty `V`,
the exact primal-dual gap `(P) - (R-D^n)` vanishes at rate `4 C_m ∑_{e ∈ E} ω_e(1/n)`. -/
theorem general_spherical_convergence_rate_tree (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (E : Finset (V × V)),
        IsDirectedTree E →
        ∀ (ω : V × V → ℝ → ℝ) {fV : V → UnitSphere m → ℝ}
          {fE : V × V → UnitSphere m × UnitSphere m → ℝ},
          (∀ u, LowerSemicontinuous (fV u)) →
          (∀ e ∈ E, HasProdModulusOfContinuity (sphereGeodesicDist m) (ω e) (fE e)) →
          ∀ n : ℕ, 1 ≤ n →
            0 ≤ mrfPrimalVal E fV fE - polyDualVal E fV fE n ∧
              mrfPrimalVal E fV fE - polyDualVal E fV fE n ≤
                ((4 * C * ∑ e ∈ E, ω e (1 / (n : ℝ)) : ℝ) : EReal) := by
  have : Nonempty (UnitSphere m) := nonempty_unitSphere m
  obtain ⟨C, hC_pos, hrate⟩ := general_spherical_convergence_rate m
  refine ⟨C, hC_pos, fun {V} _ _ _ E hT ω fV fE hfV hfE_mod n hn ↦ ?_⟩
  have hfE_lsc : ∀ e ∈ E, LowerSemicontinuous (fE e) := fun e he ↦
    (continuous_of_hasProdModulus_sphere (hfE_mod e he)).lowerSemicontinuous
  have htight := (localMarginalVal_eq_mrfPrimalVal_of_isDirectedTree E hT hfV hfE_lsc).2
  rw [← htight]
  exact hrate E ω hfV hfE_mod n hn

/-! ### Corollary 3.3: Geodesic pairwise costs in the general polynomial dual -/

/-- **Corollary 3.3** (`thm:jackson`, `content.tex:218–220`): specializing Theorem 3.2 to geodesic
pairwise costs `f_e = d_g` on `S^m` (`m : ℕ`), there exists a constant `C > 0` depending only on
`m` such that for all `n ≥ 1`, both the sharp bound `4 C |E| / n` and the literal paper bound
`4 C |E| m / n` hold for `(R-P) - (R-D^n)`. -/
theorem jackson_geodesic_general_rate (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V))
        {fV : V → UnitSphere m → ℝ},
        (∀ u, LowerSemicontinuous (fV u)) →
        ∀ n : ℕ, 1 ≤ n →
          0 ≤ localMarginalVal E fV (fun _ ↦ sphereGeodesicDist m) -
              polyDualVal E fV (fun _ ↦ sphereGeodesicDist m) n ∧
            localMarginalVal E fV (fun _ ↦ sphereGeodesicDist m) -
                polyDualVal E fV (fun _ ↦ sphereGeodesicDist m) n ≤
              ((4 * C * (E.card : ℝ) / (n : ℝ) : ℝ) : EReal) ∧
            localMarginalVal E fV (fun _ ↦ sphereGeodesicDist m) -
                polyDualVal E fV (fun _ ↦ sphereGeodesicDist m) n ≤
              ((4 * C * (E.card : ℝ) * (m : ℝ) / (n : ℝ) : ℝ) : EReal) := by
  have : Nonempty (UnitSphere m) := nonempty_unitSphere m
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨1, zero_lt_one, fun {V} _ _ E fV hfV n hn ↦ ?_⟩
    have hfE_lsc : ∀ e ∈ E, LowerSemicontinuous (sphereGeodesicDist 0) := fun _ _ ↦
      TauCeti.continuous_sphereDist.lowerSemicontinuous
    obtain ⟨hstrong, _⟩ := strong_duality_and_primal_existence E hfV hfE_lsc
    obtain ⟨hL_top, hL_bot⟩ := localMarginalVal_ne_top_and_ne_bot E hfV hfE_lsc
    obtain ⟨φStar, ψStar, hfeas, hopt, _, _, _⟩ :=
      dual_maximizer_existence_cConcave E (sphereGeodesicDist 0) TauCeti.continuous_sphereDist
        (fun p ↦ TauCeti.sphereDist_nonneg p.1 p.2) TauCeti.sphereDist_self (fun _ ↦ id) hfV
        (fun _ _ ↦ sphereGeodesicDist_hasProdModulus 0)
    have hpoly : ∀ e ∈ E, IsPolyOfDegreeLe n (φStar e) ∧ IsPolyOfDegreeLe n (ψStar e) :=
      fun e _ ↦ ⟨(isPolyOfDegreeLe_one_unitSphere_zero (φStar e)).mono hn,
        (isPolyOfDegreeLe_one_unitSphere_zero (ψStar e)).mono hn⟩
    have hge : localMarginalVal E fV (fun _ ↦ sphereGeodesicDist 0) ≤
        polyDualVal E fV (fun _ ↦ sphereGeodesicDist 0) n := by
      rw [hstrong, ← hopt, polyDualVal_def]
      exact le_iSup_of_le φStar (le_iSup_of_le ψStar
        (le_iSup_of_le hpoly (le_iSup_of_le hfeas le_rfl)))
    have hle := polyDualVal_le_localMarginalVal E hfV hfE_lsc n
    have hgap0 : localMarginalVal E fV (fun _ ↦ sphereGeodesicDist 0) -
        polyDualVal E fV (fun _ ↦ sphereGeodesicDist 0) n = 0 := by
      rw [le_antisymm hle hge, ereal_sub_self_of_ne hL_top hL_bot]
    rw [hgap0]
    refine ⟨le_rfl, ?_, ?_⟩
    · rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; positivity
    · simp
  · obtain ⟨C, hC_pos, hrate⟩ := general_spherical_convergence_rate m
    refine ⟨C, hC_pos, fun {V} _ _ E fV hfV n hn ↦ ?_⟩
    obtain ⟨hnn, hbd⟩ := hrate E (fun _ ↦ id) hfV
      (fun _ _ ↦ sphereGeodesicDist_hasProdModulus m) n hn
    have hsum : 4 * C * ∑ _e ∈ E, id (1 / (n : ℝ)) = 4 * C * (E.card : ℝ) / (n : ℝ) := by
      simp only [id, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum] at hbd
    refine ⟨hnn, hbd, hbd.trans ?_⟩
    rw [EReal.coe_le_coe_iff]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hbase_nn : 0 ≤ 4 * C * (E.card : ℝ) / (n : ℝ) := by positivity
    calc 4 * C * (E.card : ℝ) / (n : ℝ)
        = (4 * C * (E.card : ℝ) / (n : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (4 * C * (E.card : ℝ) / (n : ℝ)) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hm1 hbase_nn
      _ = 4 * C * (E.card : ℝ) * (m : ℝ) / (n : ℝ) := by ring

/-- **Corollary 3.3 (tree specialization)**: when `(V, E)` is a directed tree with nonempty `V`
and `f_e = d_g`, the exact primal-dual gap `(P) - (R-D^n)` satisfies `≤ 4 C_m |E| / n`. -/
theorem jackson_geodesic_general_rate_tree (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (E : Finset (V × V)),
        IsDirectedTree E →
        ∀ {fV : V → UnitSphere m → ℝ},
          (∀ u, LowerSemicontinuous (fV u)) →
          ∀ n : ℕ, 1 ≤ n →
            0 ≤ mrfPrimalVal E fV (fun _ ↦ sphereGeodesicDist m) -
                polyDualVal E fV (fun _ ↦ sphereGeodesicDist m) n ∧
              mrfPrimalVal E fV (fun _ ↦ sphereGeodesicDist m) -
                  polyDualVal E fV (fun _ ↦ sphereGeodesicDist m) n ≤
                ((4 * C * (E.card : ℝ) / (n : ℝ) : ℝ) : EReal) := by
  have : Nonempty (UnitSphere m) := nonempty_unitSphere m
  obtain ⟨C, hC_pos, hrate⟩ := jackson_geodesic_general_rate m
  refine ⟨C, hC_pos, fun {V} _ _ _ E hT fV hfV n hn ↦ ?_⟩
  have htight := (localMarginalVal_eq_mrfPrimalVal_of_isDirectedTree E hT hfV
    (fun _ _ ↦ TauCeti.continuous_sphereDist.lowerSemicontinuous)).2
  rw [← htight]
  exact ⟨(hrate E hfV n hn).1, (hrate E hfV n hn).2.1⟩

/-! ### Theorem 3.6: Metric polynomial dual convergence rate -/

/-- **Theorem 3.6** (`thm:geodesic_approximation`, `content.tex:228–230`): for every dimension
`m : ℕ`, there exists a constant `C > 0` depending only on `m` such that for any finite directed
graph `(V, E)`, lower semicontinuous unary costs `fV` on `S^m`, geodesic pairwise costs
`f_e = d_g`, and every polynomial degree `n ≥ 1`, the metric polynomial duality gap
`(R-P) - (mR-D^n)` satisfies `0 ≤ (R-P) - (mR-D^n) ≤ 2 |E| C / n`. -/
theorem geodesic_metric_convergence_rate (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V))
        {fV : V → UnitSphere m → ℝ},
        (∀ u, LowerSemicontinuous (fV u)) →
        ∀ n : ℕ, 1 ≤ n →
          0 ≤ localMarginalVal E fV (fun _ ↦ sphereGeodesicDist m) -
              metricPolyDualVal E fV (sphereGeodesicDist m) n ∧
            localMarginalVal E fV (fun _ ↦ sphereGeodesicDist m) -
                metricPolyDualVal E fV (sphereGeodesicDist m) n ≤
              ((2 * (E.card : ℝ) * C / (n : ℝ) : ℝ) : EReal) := by
  have : Nonempty (UnitSphere m) := nonempty_unitSphere m
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨1, zero_lt_one, fun {V} _ _ E fV hfV n hn ↦ ?_⟩
    have hfE_lsc : ∀ e ∈ E, LowerSemicontinuous (sphereGeodesicDist 0) := fun _ _ ↦
      TauCeti.continuous_sphereDist.lowerSemicontinuous
    obtain ⟨hL_top, hL_bot⟩ := localMarginalVal_ne_top_and_ne_bot E hfV hfE_lsc
    obtain ⟨hstrong, _, ⟨ψStar, hψ_lip, hψ_opt⟩⟩ :=
      metric_duality_and_attainment E (sphereGeodesicDist 0) TauCeti.continuous_sphereDist
        TauCeti.sphereDist_self TauCeti.sphereDist_symm PaperLib.sphereDist_triangle hfV
    have hpoly : ∀ e ∈ E, IsPolyOfDegreeLe n (ψStar e) := fun e _ ↦
      (isPolyOfDegreeLe_one_unitSphere_zero (ψStar e)).mono hn
    have hge : localMarginalVal E fV (fun _ ↦ sphereGeodesicDist 0) ≤
        metricPolyDualVal E fV (sphereGeodesicDist 0) n := by
      rw [hstrong, ← hψ_opt, metricPolyDualVal_def]
      exact le_iSup_of_le ψStar (le_iSup_of_le hpoly (le_iSup_of_le hψ_lip le_rfl))
    have hle : metricPolyDualVal E fV (sphereGeodesicDist 0) n ≤
        localMarginalVal E fV (fun _ ↦ sphereGeodesicDist 0) := by
      rw [hstrong]
      exact metricPolyDualVal_le_metricDualVal E fV (sphereGeodesicDist 0) n
    have hgap0 : localMarginalVal E fV (fun _ ↦ sphereGeodesicDist 0) -
        metricPolyDualVal E fV (sphereGeodesicDist 0) n = 0 := by
      rw [le_antisymm hle hge, ereal_sub_self_of_ne hL_top hL_bot]
    rw [hgap0]
    refine ⟨le_rfl, ?_⟩
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    positivity
  · have hm : 1 ≤ m := hm_pos
    obtain ⟨C, hC_pos, hbound⟩ := sphereJacksonOp_uniform_bound_lipschitz hm
    refine ⟨C, hC_pos, fun {V} _ _ E fV hfV n hn ↦ ?_⟩
    have hfE_lsc : ∀ e ∈ E, LowerSemicontinuous (sphereGeodesicDist m) := fun _ _ ↦
      TauCeti.continuous_sphereDist.lowerSemicontinuous
    obtain ⟨hL_top, _⟩ := localMarginalVal_ne_top_and_ne_bot E hfV hfE_lsc
    obtain ⟨hstrong, _, ⟨ψStar, hψ_lip, hψ_opt⟩⟩ :=
      metric_duality_and_attainment E (sphereGeodesicDist m) TauCeti.continuous_sphereDist
        TauCeti.sphereDist_self TauCeti.sphereDist_symm PaperLib.sphereDist_triangle hfV
    let φ : V × V → C(UnitSphere m, ℝ) := fun e ↦ sphereJacksonOp m n (ψStar e)
    have hφ_poly : ∀ e ∈ E, IsPolyOfDegreeLe n (φ e) := fun e _ ↦
      sphereJacksonOp_isPolyOfDegreeLe m n (ψStar e)
    have hφ_lip : ∀ e ∈ E, IsOneLipschitz (sphereGeodesicDist m) (φ e) := fun e he ↦
      isLipschitzWithConst_one_iff.mp
        (sphereJacksonOp_isLipschitz hm n zero_le_one
          (isLipschitzWithConst_one_iff.mpr (hψ_lip e he)))
    have hP_ne_bot : metricPolyDualVal E fV (sphereGeodesicDist m) n ≠ ⊥ := by
      rw [metricPolyDualVal_def]
      exact ne_bot_of_le_ne_bot (metricDualObjective_ne_bot E hfV φ)
        (le_iSup_of_le φ (le_iSup_of_le hφ_poly (le_iSup_of_le hφ_lip le_rfl)))
    have hle_val : metricPolyDualVal E fV (sphereGeodesicDist m) n ≤
        localMarginalVal E fV (fun _ ↦ sphereGeodesicDist m) := by
      rw [hstrong]
      exact metricPolyDualVal_le_metricDualVal E fV (sphereGeodesicDist m) n
    have hnonneg : 0 ≤ localMarginalVal E fV (fun _ ↦ sphereGeodesicDist m) -
        metricPolyDualVal E fV (sphereGeodesicDist m) n :=
      ereal_sub_nonneg_of_le hle_val hL_top hP_ne_bot
    have hgap := metricDualObjective_sub_metricPolyDualVal_le E hfV (sphereGeodesicDist m)
      ψStar φ hφ_poly hφ_lip
    rw [hψ_opt, ← hstrong] at hgap
    refine ⟨hnonneg, hgap.trans ?_⟩
    rw [EReal.coe_le_coe_iff]
    have hterm : ∀ e ∈ E, ‖φ e - ψStar e‖ ≤ C / (n : ℝ) := fun e he ↦ by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
      rw [Real.norm_eq_abs, ContinuousMap.sub_apply]
      simpa only [mul_one] using
        hbound n hn zero_le_one (ψStar e) (isLipschitzWithConst_one_iff.mpr (hψ_lip e he)) x
    have hsum_le : ∑ e ∈ E, ‖φ e - ψStar e‖ ≤ ∑ _e ∈ E, (C / (n : ℝ)) :=
      Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    linarith [show 2 * ((E.card : ℝ) * (C / (n : ℝ))) = 2 * (E.card : ℝ) * C / (n : ℝ) by ring]

/-- **Theorem 3.6 (tree specialization)**: when `(V, E)` is a directed tree with nonempty `V`
and `f_e = d_g`, the exact metric polynomial primal-dual gap `(P) - (mR-D^n)` satisfies
`≤ 2 |E| C_m / n`. -/
theorem geodesic_metric_convergence_rate_tree (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (E : Finset (V × V)),
        IsDirectedTree E →
        ∀ {fV : V → UnitSphere m → ℝ},
          (∀ u, LowerSemicontinuous (fV u)) →
          ∀ n : ℕ, 1 ≤ n →
            0 ≤ mrfPrimalVal E fV (fun _ ↦ sphereGeodesicDist m) -
                metricPolyDualVal E fV (sphereGeodesicDist m) n ∧
              mrfPrimalVal E fV (fun _ ↦ sphereGeodesicDist m) -
                  metricPolyDualVal E fV (sphereGeodesicDist m) n ≤
                ((2 * (E.card : ℝ) * C / (n : ℝ) : ℝ) : EReal) := by
  have : Nonempty (UnitSphere m) := nonempty_unitSphere m
  obtain ⟨C, hC_pos, hrate⟩ := geodesic_metric_convergence_rate m
  refine ⟨C, hC_pos, fun {V} _ _ _ E hT fV hfV n hn ↦ ?_⟩
  have htight := (localMarginalVal_eq_mrfPrimalVal_of_isDirectedTree E hT hfV
    (fun _ _ ↦ TauCeti.continuous_sphereDist.lowerSemicontinuous)).2
  rw [← htight]
  exact hrate E hfV n hn

end Papers.arxiv_2308_00079

end
