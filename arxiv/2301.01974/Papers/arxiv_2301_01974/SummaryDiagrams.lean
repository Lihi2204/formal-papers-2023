module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradipta Bandyopadhyay, Deepak Gothwal,
   "The generalised (uniform) Mazur Intersection Property", arXiv:2301.01974,
   https://arxiv.org/abs/2301.01974v1, DOI: https://doi.org/10.1016/j.jmaa.2023.127001. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.Gateaux
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2301_01974.ConeDensity
public import Papers.arxiv_2301_01974.UniformCMIP

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Classical Bridges, Bornological Smoothness, Summary Diagrams, and Hilbert Witnesses

Classical denting/semidenting bridges, subspace topologies on bounded dual sets, extreme-point
cone-density characterisations, bornological Gâteaux/Fréchet smoothness equivalences, the MIP and
UMIP implication diagrams across $\mathcal{B}, \mathcal{W}, \mathcal{K}, \mathcal{F}$, and
infinite-dimensional sequence-space witnesses under standard Lean axioms.

## Main declarations

- `isCDentingPoint_boundedSubsets_iff_isWeakStarDentingPoint`,
  `isStrongCSemidentingPoint_boundedSubsets_iff_isWeakStarSemidentingPoint`,
  `isCSemidentingPoint_boundedSubsets_iff_isWeakStarSemidentingPoint`,
  `hasCMIP_boundedSubsets_iff_forall_isWeakStarSemidentingPoint`,
  `hasCMIP_boundedSubsets_iff_dense_isWeakStarDentingPoint`,
  `hasCUMIP_iff_forall_closed_convex`.
- `induced_compatTopology_compactSubsets_eq_finiteDimSubsets_of_isBounded`,
  `induced_compatTopology_compactSubsets_eq_weakStar_of_isBounded`,
  `hasCMIP_finiteDimSubsets_iff_dense_coneGen_extremePoints`,
  `hasCMIP_compactSubsets_iff_dense_coneGen_extremePoints`.
- `smoothSphereDelta_closedBall_eq_unscaled_of_le_one`,
  `not_smoothSphereDelta_eq_unscaled_lp_one`.
- `IsCSmoothNorm.mono_anti`, `isCSmoothNorm_finiteDimSubsets_iff_gateauxDifferentiableAt`,
  `isCSmoothNorm_compactSubsets_iff_gateauxDifferentiableAt`,
  `isCSmoothNorm_boundedSubsets_iff_differentiableAt`,
  `hasCMIP_boundedSubsets_of_differentiableAt_norm`.
- Section 5 MIP & UMIP arrows (`hasCMIP_bounded_imp_hasStrongCMIP_weakCompact` through
  `hasCUMIP_compact_imp_finiteDim`) and Hilbert / $\ell^2(\mathbb{N})$ witnesses
  (`hasStrongCUMIP_boundedSubsets_of_innerProductSpace`,
  `isWeakStarDentingPoint_of_mem_sphere_innerProductSpace`,
  `isCDentingPoint_of_mem_sphere_innerProductSpace`,
  `isCSmoothNorm_boundedSubsets_of_innerProductSpace`,
  `not_finiteDimensional_lp_nat_real`, `lp_two_nat_joint_mazur_properties`).

## Source correspondence

- `main.tex` (`arXiv:2301.01974v1`): Introduction (lines 101–103,
  113–115), Preliminaries (lines 168, 185–188, 208–214), Section 3 (lines 379–393, 412–419),
  Section 4 (lines 590–592), and Section 5 (, lines 607–632).

## Formalization Notes

- Section 2, Definition 2.3(d) (`main.tex`, lines 186 vs. 188): line 186 displays
  $\{x \in S(X) : \sup_{0 < \|y\| < \delta,\; y \in C} (\|x + y\| + \|x - y\| - 2) / \|y\| <
  \varepsilon\}$ and writes on line 188 "In other words, $M_{\varepsilon, \delta, C}(X) =
  \{x \in S(X) : d_1(C, x, \delta) < \varepsilon\}$". Both sets coincide on $C = B[0, 1]$ for
  $\delta \le 1$ (`smoothSphereDelta_closedBall_eq_unscaled_of_le_one`), whereas for
  $C = \{e_1\} \subseteq \ell^1(\mathbb{N})$, $x = e_0$, $\delta = 1/2$, $\varepsilon = 1$,
  $0 < \|y\| < 1/2$ is vacuous on $C$ (giving supremum $0 < 1$) while $d_1(C, e_0, 1/2) = 2 \ge 1$
  (`not_smoothSphereDelta_eq_unscaled_lp_one`). All proofs in the paper use $d_1(C, x, \delta)$.
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2301_01974

section ClassicalBridges

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma dualSetDiam_closedBall_zero_one {S : Set (StrongDual ℝ X)}
    (hS : Bornology.IsBounded S) :
    dualSetDiam (Metric.closedBall (0 : X) 1) S = Metric.diam S :=
  le_antisymm ((dualSetDiam_le_iff Metric.isBounded_closedBall hS).mpr ⟨Metric.diam_nonneg,
    fun f hf g hg ↦ by simpa [dualSetSeminorm_closedBall_zero_one, ← dist_eq_norm] using
      Metric.dist_le_diam_of_mem hS hf hg⟩)
    (Metric.diam_le_of_forall_dist_le (dualSetDiam_nonneg _ _) fun f hf g hg ↦ by
      simpa [dist_eq_norm, ← dualSetSeminorm_closedBall_zero_one] using
        dualSetSeminorm_sub_le_dualSetDiam Metric.isBounded_closedBall hS hf hg)

/-- A functional $f \in X^*$ is a $\mathcal{B}$-denting point of $B(X^*)$ iff it is a weak$^*$
denting point of $B(X^*)$. -/
theorem isCDentingPoint_boundedSubsets_iff_isWeakStarDentingPoint {f : StrongDual ℝ X} :
    IsCDentingPoint (boundedSubsets X) f ↔ IsWeakStarDentingPoint f := by
  rw [isCDentingPoint_iff, isWeakStarDentingPoint_iff]
  refine ⟨fun ⟨hf, h⟩ ↦ ⟨hf, fun ε hε ↦ ?_⟩, fun ⟨hf, h⟩ ↦ ⟨hf, fun A hA ε hε ↦ ?_⟩⟩
  · obtain ⟨S, hSw, hfS, hd⟩ :=
      h (Metric.closedBall (0 : X) 1) (mem_boundedSubsets_iff.mpr Metric.isBounded_closedBall) ε hε
    exact ⟨S, hSw, hfS, dualSetDiam_closedBall_zero_one hSw.isBounded ▸ hd⟩
  · obtain ⟨R, hRpos, hAR⟩ := (mem_boundedSubsets_iff.mp hA).exists_pos_norm_le
    obtain ⟨S, hSw, hfS, hd⟩ := h (ε / R) (div_pos hε hRpos)
    exact ⟨S, hSw, hfS, lt_of_le_of_lt ((dualSetDiam_le_iff hA hSw.isBounded).mpr
      ⟨mul_nonneg hRpos.le (Metric.diam_nonneg (s := S)), fun g₁ hg₁ g₂ hg₂ ↦
        (dualSetSeminorm_le_norm_mul hAR hRpos.le).trans (mul_le_mul_of_nonneg_left
          (dist_eq_norm g₁ g₂ ▸ Metric.dist_le_diam_of_mem hSw.isBounded hg₁ hg₂) hRpos.le)⟩)
      ((mul_lt_mul_of_pos_left hd hRpos).trans_eq (mul_div_cancel₀ ε hRpos.ne'))⟩

/-- A functional $f \in X^*$ is a strong $\mathcal{B}$-semidenting point of $B(X^*)$ iff it is a
weak$^*$ semidenting point of $B(X^*)$. -/
theorem isStrongCSemidentingPoint_boundedSubsets_iff_isWeakStarSemidentingPoint
    {f : StrongDual ℝ X} :
    IsStrongCSemidentingPoint (boundedSubsets X) f ↔ IsWeakStarSemidentingPoint f := by
  rw [isStrongCSemidentingPoint_iff, isWeakStarSemidentingPoint_iff]
  refine ⟨fun ⟨hf, h⟩ ↦ ⟨hf, fun ε hε ↦ ?_⟩, fun ⟨hf, h⟩ ↦ ⟨hf, fun A hA ε hε ↦ ?_⟩⟩
  · obtain ⟨S, hSw, hsub⟩ :=
      h (Metric.closedBall (0 : X) 1) (mem_boundedSubsets_iff.mpr Metric.isBounded_closedBall) ε hε
    exact ⟨S, hSw, fun g hg ↦ by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using mem_dualSetBall_iff.mp (hsub hg)⟩
  · obtain ⟨R, hRpos, hAR⟩ := (mem_boundedSubsets_iff.mp hA).exists_pos_norm_le
    obtain ⟨S, hSw, hsub⟩ := h (ε / R) (div_pos hε hRpos)
    refine ⟨S, hSw, fun g hg ↦ mem_dualSetBall_iff.mpr ((dualSetSeminorm_le_norm_mul hAR
      hRpos.le).trans_lt ((mul_lt_mul_of_pos_left ?_ hRpos).trans_eq
        (mul_div_cancel₀ ε hRpos.ne')))⟩
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hsub hg

/-- A functional $f \in X^*$ is a $\mathcal{B}$-semidenting point of $B(X^*)$ iff it is a
weak$^*$ semidenting point of $B(X^*)$. -/
theorem isCSemidentingPoint_boundedSubsets_iff_isWeakStarSemidentingPoint {f : StrongDual ℝ X} :
    IsCSemidentingPoint (boundedSubsets X) f ↔ IsWeakStarSemidentingPoint f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦
    (isStrongCSemidentingPoint_boundedSubsets_iff_isWeakStarSemidentingPoint.mpr
      hf).isCSemidentingPoint⟩
  obtain ⟨hf_sph, hcone⟩ := isCSemidentingPoint_iff.mp hf
  have hnf : ‖f‖ = 1 := mem_sphere_zero_iff_norm.mp hf_sph
  refine isWeakStarSemidentingPoint_iff.mpr ⟨hf_sph, fun ε hε ↦ ?_⟩
  let ε' : ℝ := min (ε / 3) (1 / 2)
  have hε' : 0 < ε' := lt_min (by positivity) (by norm_num)
  obtain ⟨S₀, hSw₀, hS₀_cone⟩ := hcone (Metric.closedBall (0 : X) 1)
    (mem_boundedSubsets_iff.mpr Metric.isBounded_closedBall) ε' hε'
  obtain ⟨x, hx_sph, δ₀, hδ₀, rfl⟩ := isWeakStarSlice_iff.mp hSw₀
  have hnx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx_sph
  refine ⟨weakStarSlice x (min δ₀ ε'), isWeakStarSlice_iff.mpr ⟨x, hx_sph, min δ₀ ε',
    ⟨lt_min hδ₀.1 hε', (min_le_left _ _).trans_lt hδ₀.2⟩, rfl⟩, fun g hg ↦ ?_⟩
  obtain ⟨hg_ball, hg_x⟩ := mem_weakStarSlice_iff.mp hg
  have hg_le : ‖g‖ ≤ 1 := mem_closedBall_zero_iff.mp hg_ball
  have hgx : g x ≤ ‖g‖ :=
    (le_abs_self (g x)).trans (Real.norm_eq_abs (g x) ▸ (g.le_opNorm x).trans_eq (by simp [hnx]))
  have hg_gt : 1 - ε' < ‖g‖ := by linarith [min_le_right δ₀ ε']
  obtain ⟨c, hc, p, hp, rfl⟩ :=
    mem_coneGen_iff.mp (hS₀_cone (weakStarSlice_mono (min_le_left δ₀ ε') hg))
  rw [mem_dualSetBall_iff, dualSetSeminorm_closedBall_zero_one] at hp
  have hpg : ‖p - c • p‖ < 2 * ε' := by
    have hc_norm : ‖c • p‖ = c * ‖p‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    have hid : |1 - c| * ‖p‖ = |‖p‖ - c * ‖p‖| := by
      rw [← abs_of_nonneg (norm_nonneg p), ← abs_mul, sub_mul, one_mul,
        abs_of_nonneg (norm_nonneg p)]
    rw [show p - c • p = (1 - c) • p by module, norm_smul, Real.norm_eq_abs, hid, ← hc_norm]
    exact abs_lt.mpr ⟨by linarith [norm_sub_norm_le f p, norm_sub_rev p f ▸ norm_sub_norm_le p f],
      by linarith [norm_sub_norm_le f p, norm_sub_rev p f ▸ norm_sub_norm_le p f]⟩
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  have htri : ‖f - c • p‖ ≤ ‖f - p‖ + ‖p - c • p‖ := by simpa using norm_add_le (f - p) (p - c • p)
  linarith [min_le_left (ε / 3) (1 / 2)]

/-- **Chen--Lin characterisation**: a nontrivial real normed space $X$ has the $\mathcal{B}$-MIP
iff every $f \in S(X^*)$ is a weak$^*$ semidenting point of $B(X^*)$. -/
theorem hasCMIP_boundedSubsets_iff_forall_isWeakStarSemidentingPoint [Nontrivial X] :
    HasCMIP X (boundedSubsets X) ↔
      ∀ f ∈ Metric.sphere (0 : StrongDual ℝ X) 1, IsWeakStarSemidentingPoint f := by
  rw [hasCMIP_iff_forall_isCSemidentingPoint isCompatibleClass_boundedSubsets]
  exact forall₂_congr fun _ _ ↦ isCSemidentingPoint_boundedSubsets_iff_isWeakStarSemidentingPoint

/-- **Giles--Gregory--Sims characterisation**: a nontrivial real normed space $X$ has the
$\mathcal{B}$-MIP iff the weak$^*$ denting points of $B(X^*)$ are norm-dense in $S(X^*)$. -/
theorem hasCMIP_boundedSubsets_iff_dense_isWeakStarDentingPoint [Nontrivial X] :
    HasCMIP X (boundedSubsets X) ↔
      Metric.sphere (0 : StrongDual ℝ X) 1 ⊆
        closure {g : StrongDual ℝ X | IsWeakStarDentingPoint g} := by
  have hset : {g : StrongDual ℝ X | IsCDentingPoint (boundedSubsets X) g} =
      {g : StrongDual ℝ X | IsWeakStarDentingPoint g} :=
    Set.ext fun _ ↦ isCDentingPoint_boundedSubsets_iff_isWeakStarDentingPoint
  refine ⟨fun hMIP ↦ ?_, fun hd ↦ ?_⟩
  · have hsemi := (hasCMIP_boundedSubsets_iff_forall_isWeakStarSemidentingPoint (X := X)).mp hMIP
    let Sph := Metric.sphere (0 : StrongDual ℝ X) 1
    have : CompleteSpace Sph := Metric.isClosed_sphere.completeSpace_coe
    let W : ℕ → Set Sph := fun n ↦
      {g : Sph | ∃ S, IsWeakStarSlice S ∧ g.1 ∈ S ∧ Metric.diam S < 1 / ((n : ℝ) + 1)}
    have hW_open : ∀ n : ℕ, IsOpen (W n) := fun n ↦ by
      have heq : W n = ⋃ (S : Set (StrongDual ℝ X))
          (_ : IsWeakStarSlice S ∧ Metric.diam S < 1 / ((n : ℝ) + 1)), {g : Sph | g.1 ∈ S} := by
        ext g; simp only [W, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]; tauto
      rw [heq]
      refine isOpen_iUnion fun S ↦ isOpen_iUnion fun ⟨hSw, _⟩ ↦ ?_
      obtain ⟨x, _, δ, _, rfl⟩ := isWeakStarSlice_iff.mp hSw
      have hpre : {g : Sph | g.1 ∈ weakStarSlice x δ} =
          (fun g : Sph ↦ g.1 x) ⁻¹' Set.Ioi (1 - δ) := by
        ext g; simp [mem_weakStarSlice_iff]
      rw [hpre]
      exact isOpen_Ioi.preimage
        (((ContinuousLinearMap.apply ℝ ℝ x).continuous).comp continuous_subtype_val)
    have hW_dense : ∀ n : ℕ, Dense (W n) := fun n ↦ Metric.dense_iff.mpr fun f r hr ↦ by
      let η : ℝ := min r (1 / (3 * ((n : ℝ) + 1)))
      have hη : 0 < η := lt_min hr (by positivity)
      obtain ⟨S, hSw, hsub⟩ := (isWeakStarSemidentingPoint_iff.mp (hsemi f.1 f.2)).2 η hη
      obtain ⟨x, hx_sph, δ, hδ, rfl⟩ := isWeakStarSlice_iff.mp hSw
      obtain ⟨g₀, hg₀⟩ := unitDualSet_nonempty hx_sph
      have hg₀_sph : g₀ ∈ Sph := (mem_unitDualSet_iff.mp hg₀).1
      have hg₀_S : g₀ ∈ weakStarSlice x δ := unitDualSet_subset_weakStarSlice hδ.1 hg₀
      have hdiam : Metric.diam (weakStarSlice x δ) < 1 / ((n : ℝ) + 1) := by
        have hle : η ≤ 1 / (3 * ((n : ℝ) + 1)) := min_le_right _ _
        have hlt : 2 * (1 / (3 * ((n : ℝ) + 1))) < 1 / ((n : ℝ) + 1) := by
          have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          field_simp; linarith
        refine lt_of_le_of_lt
          (Metric.diam_le_of_forall_dist_le (C := 2 * η) (by positivity) fun u hu v hv ↦ ?_)
          (by linarith)
        have hu_d : dist u f.1 < η := Metric.mem_ball.mp (hsub hu)
        have hv_d : dist f.1 v < η := dist_comm v f.1 ▸ Metric.mem_ball.mp (hsub hv)
        linarith [dist_triangle u f.1 v]
      refine ⟨⟨g₀, hg₀_sph⟩, ?_, ⟨weakStarSlice x δ, hSw, hg₀_S, hdiam⟩⟩
      rw [Metric.mem_ball, Subtype.dist_eq]
      exact (Metric.mem_ball.mp (hsub hg₀_S)).trans_le (min_le_left _ _)
    have hd_inter : Dense (⋂ n : ℕ, W n) := dense_iInter_of_isOpen_nat hW_open hW_dense
    intro f hf
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨g, hg_ball, hg_mem⟩ := Metric.dense_iff.mp hd_inter ⟨f, hf⟩ ε hε
    refine ⟨g.1, isWeakStarDentingPoint_iff.mpr ⟨g.2, fun ε' hε' ↦ ?_⟩, ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε'
      obtain ⟨S, hSw, hgS, hdiam⟩ := Set.mem_iInter.mp hg_mem n
      exact ⟨S, hSw, hgS, hdiam.trans hn⟩
    · exact dist_comm f g.1 ▸ Metric.mem_ball.mp hg_ball
  · rw [← hasStrongCMIP_boundedSubsets_iff_hasCMIP,
      hasStrongCMIP_iff_forall_isStrongCSemidentingPoint isCompatibleClass_boundedSubsets]
    exact forall_isStrongCSemidentingPoint_of_dense_isCDentingPoint
      isCompatibleClass_boundedSubsets (by rwa [compatTopology_boundedSubsets, hset])

/-- Equivalence of `HasCUMIP X 𝒞` with the statement omitting `C.Nonempty`, since
$\mathrm{infDist}(0, \emptyset) = 0 < \varepsilon$. -/
theorem hasCUMIP_iff_forall_closed_convex {𝒞 : Set (Set X)} :
    HasCUMIP X 𝒞 ↔
      ∀ ε > 0, ∀ M ≥ (2 : ℝ), ∃ K > 0, ∃ η > 0, η ≤ ε ∧
        ∀ ⦃C : Set X⦄, C ∈ 𝒞 → IsClosed C → Convex ℝ C →
          Metric.diam C ≤ M → ε ≤ Metric.infDist 0 C →
          ∃ z₀ : X, ∃ r > 0, r ≤ K ∧ C ⊆ Metric.closedBall z₀ r ∧
            η ≤ Metric.infDist 0 (Metric.closedBall z₀ r) := by
  rw [hasCUMIP_iff]
  refine ⟨fun h ε hε M hM ↦ ?_, fun h ε hε M hM ↦
    let ⟨K, hK, η, hη, hηε, HK⟩ := h ε hε M hM; ⟨K, hK, η, hη, hηε, fun C hC _ ↦ HK hC⟩⟩
  obtain ⟨K, hK, η, hη, hηε, HK⟩ := h ε hε M hM
  refine ⟨K, hK, η, hη, hηε, fun C hC hCl hCv hdiam hdist ↦ ?_⟩
  rcases C.eq_empty_or_nonempty with rfl | hne
  · rw [Metric.infDist_empty] at hdist; linarith
  · exact HK hC hne hCl hCv hdiam hdist

end ClassicalBridges

section SubspaceTopologiesAndExtremeCones

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma mem_closure_induced_subtype_iff {B : Set (StrongDual ℝ X)}
    (τ : TopologicalSpace (StrongDual ℝ X)) {T : Set B} {x : B} :
    x ∈ @closure B (@TopologicalSpace.induced B _ Subtype.val τ) T ↔
      x.1 ∈ @closure _ τ (Subtype.val '' T) := by
  let _ : TopologicalSpace (StrongDual ℝ X) := τ
  change x ∈ closure T ↔ x.1 ∈ closure (Subtype.val '' T)
  rw [mem_closure_iff_nhds, mem_closure_iff_nhds, nhds_induced]
  simp only [Filter.mem_comap]
  refine ⟨fun hx U hU ↦ ?_, fun hx _ ⟨U, hU, hUV⟩ ↦ ?_⟩
  · obtain ⟨y, hyU, hyT⟩ := hx (Subtype.val ⁻¹' U) ⟨U, hU, Subset.rfl⟩
    exact ⟨y.1, hyU, ⟨y, hyT, rfl⟩⟩
  · obtain ⟨_, hyU, ⟨y, hyT, rfl⟩⟩ := hx U hU
    exact ⟨y, hUV hyU, hyT⟩

/-- On any norm-bounded subset $B \subseteq X^*$, the subspace topologies induced by
$\tau_{\mathcal{K}}$ and $\tau_{\mathcal{F}}$ coincide. -/
theorem induced_compatTopology_compactSubsets_eq_finiteDimSubsets_of_isBounded
    {B : Set (StrongDual ℝ X)} (hB : Bornology.IsBounded B) :
    @TopologicalSpace.induced B _ Subtype.val (compatTopology (compactSubsets X)) =
      @TopologicalSpace.induced B _ Subtype.val (compatTopology (finiteDimSubsets X)) := by
  let τK := @TopologicalSpace.induced B _ Subtype.val (compatTopology (compactSubsets X))
  let τF := @TopologicalSpace.induced B _ Subtype.val (compatTopology (finiteDimSubsets X))
  have hcl : ∀ T : Set B, @closure B τK T = @closure B τF T := fun T ↦ Set.ext fun x ↦ by
    rw [mem_closure_induced_subtype_iff, mem_closure_induced_subtype_iff]
    exact mem_closure_compatTopology_compactSubsets_iff_finiteDimSubsets_of_isBounded
      (hB.subset (Subtype.coe_image_subset B T))
  refine TopologicalSpace.ext_iff.mpr fun U ↦ ?_
  rw [← @isClosed_compl_iff B τK, ← @isClosed_compl_iff B τF,
    ← @closure_eq_iff_isClosed B τK, ← @closure_eq_iff_isClosed B τF, hcl]

/-- On any norm-bounded subset $B \subseteq X^*$, the $\tau_{\mathcal{K}}$ subspace topology
coincides with the weak$^*$ subspace topology. -/
theorem induced_compatTopology_compactSubsets_eq_weakStar_of_isBounded
    {B : Set (StrongDual ℝ X)} (hB : Bornology.IsBounded B) :
    @TopologicalSpace.induced B _ Subtype.val (compatTopology (compactSubsets X)) =
      TopologicalSpace.induced (StrongDual.toWeakDual ∘ (Subtype.val : B → StrongDual ℝ X))
        inferInstance := by
  rw [induced_compatTopology_compactSubsets_eq_finiteDimSubsets_of_isBounded hB,
    compatTopology_finiteDimSubsets_eq_induced_toWeakDual, induced_compose]

private lemma hasCMIP_iff_dense_coneGen_extremePoints_of_isCDentingPoint [Nontrivial X]
    {𝒞 : Set (Set X)} (h𝒞 : IsCompatibleClass 𝒞)
    (hext : ∀ e ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ,
      IsCDentingPoint 𝒞 e) :
    HasCMIP X 𝒞 ↔
      @Dense _ (compatTopology 𝒞)
        (coneGen ((Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ)) := by
  refine ⟨fun h ↦ ?_, fun hd ↦ ?_⟩
  · have he := (hasCMIP_iff_forall_isCSemidentingPoint h𝒞).mp h
    let _ : TopologicalSpace (StrongDual ℝ X) := compatTopology 𝒞
    refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun f₀ ↦ ?_)
    rcases eq_or_ne f₀ 0 with rfl | hf₀
    · obtain ⟨v, hv⟩ := exists_ne (0 : X)
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : X) 1 := mem_sphere_zero_iff_norm.mpr
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne'])
      obtain ⟨e, heE, -⟩ := exists_mem_extremePoints_of_isWeakStarSlice
        (isWeakStarSlice_iff.mpr ⟨_, hu, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩)
      exact subset_closure (zero_mem_coneGen_of_nonempty ⟨e, heE⟩)
    · have hr : 0 < ‖f₀‖ := norm_pos_iff.mpr hf₀
      let f : StrongDual ℝ X := ‖f₀‖⁻¹ • f₀
      have hf_sph : f ∈ Metric.sphere (0 : StrongDual ℝ X) 1 := mem_sphere_zero_iff_norm.mpr
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne'])
      refine (mem_closure_compatTopology_iff h𝒞).mpr fun C hC ε hε ↦ ?_
      obtain ⟨S, hSw, hS_cone⟩ :=
        (isCSemidentingPoint_iff.mp (he f hf_sph)).2 C hC (ε / ‖f₀‖) (div_pos hε hr)
      obtain ⟨e, heE, heS⟩ := exists_mem_extremePoints_of_isWeakStarSlice hSw
      obtain ⟨c, hc0, p, hp_ball, hcp⟩ := mem_coneGen_iff.mp (hS_cone heS)
      have he_norm := mem_sphere_zero_iff_norm.mp (extremePoints_closedBall_subset_sphere heE)
      have hc_ne : c ≠ 0 := by rintro rfl; rw [zero_smul] at hcp; simp [← hcp] at he_norm
      refine ⟨(‖f₀‖ / c) • e, mem_coneGen_iff.mpr ⟨‖f₀‖ / c,
        (div_pos hr (lt_of_le_of_ne hc0 hc_ne.symm)).le, e, heE, rfl⟩, ?_⟩
      have hdiff : f₀ - (‖f₀‖ / c) • e = ‖f₀‖ • (f - p) := by
        rw [show (‖f₀‖ / c) • e = ‖f₀‖ • p by rw [← hcp, smul_smul, div_mul_cancel₀ ‖f₀‖ hc_ne]]
        nth_rw 1 [(smul_inv_smul₀ hr.ne' f₀).symm]; rw [smul_sub]
      rw [mem_dualSetBall_iff, hdiff, dualSetSeminorm_smul_right, abs_of_pos hr]
      exact (mul_lt_mul_of_pos_left (mem_dualSetBall_iff.mp hp_ball) hr).trans_eq
        (mul_div_cancel₀ ε hr.ne')
  · have hslice : ∀ S, IsWeakStarSlice S → ∃ g ∈ S, IsCDentingPoint 𝒞 g := fun S hSw ↦
      let ⟨e, heE, heS⟩ := exists_mem_extremePoints_of_isWeakStarSlice hSw; ⟨e, heS, hext e heE⟩
    refine (hasCMIP_iff_dense_coneGen_isCDentingPoint_of_forall_weakStarSlice h𝒞 hslice).mpr ?_
    let _ : TopologicalSpace (StrongDual ℝ X) := compatTopology 𝒞
    exact hd.mono (coneGen_mono fun e heE ↦ hext e heE)

/-- **Sersouri characterisation**: a nontrivial real normed space $X$ has the $\mathcal{F}$-MIP iff
$\mathrm{cone}(\mathrm{ext}(B(X^*)))$ is $\tau_{\mathcal{F}}$-dense in $X^*$. -/
theorem hasCMIP_finiteDimSubsets_iff_dense_coneGen_extremePoints [Nontrivial X] :
    HasCMIP X (finiteDimSubsets X) ↔
      @Dense _ (compatTopology (finiteDimSubsets X))
        (coneGen ((Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ)) :=
  hasCMIP_iff_dense_coneGen_extremePoints_of_isCDentingPoint isCompatibleClass_finiteDimSubsets
    fun _ ↦ isCDentingPoint_finiteDimSubsets_of_mem_extremePoints

/-- **Sersouri / Whitfield--Zizler characterisation**: a nontrivial real Banach space $X$ has the
$\mathcal{K}$-MIP iff $\mathrm{cone}(\mathrm{ext}(B(X^*)))$ is $\tau_{\mathcal{K}}$-dense in
$X^*$. -/
theorem hasCMIP_compactSubsets_iff_dense_coneGen_extremePoints [CompleteSpace X] [Nontrivial X] :
    HasCMIP X (compactSubsets X) ↔
      @Dense _ (compatTopology (compactSubsets X))
        (coneGen ((Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ)) :=
  hasCMIP_iff_dense_coneGen_extremePoints_of_isCDentingPoint isCompatibleClass_compactSubsets
    fun _ ↦ isCDentingPoint_compactSubsets_of_mem_extremePoints

end SubspaceTopologiesAndExtremeCones

section SmoothSphereDiscrepancy

/-- On $C = B[0, 1]$ with $\delta \le 1$ (in particular, for $0 < \delta \le 1$),
$M_{\varepsilon, \delta, B[0, 1]}(X)$ coincides with
$\{x \in S(X) : \sup (\{0\} \cup \{(\|x + y\| + \|x - y\| - 2) / \|y\| : y \in B[0, 1],\;
0 < \|y\| < \delta\}) < \varepsilon\}$. -/
theorem smoothSphereDelta_closedBall_eq_unscaled_of_le_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (ε : ℝ) {δ : ℝ} (hδ₁ : δ ≤ 1) :
    smoothSphereDelta ε δ (Metric.closedBall (0 : X) 1) =
      {x ∈ Metric.sphere (0 : X) 1 |
        sSup (insert 0 {r | ∃ y ∈ Metric.closedBall (0 : X) 1,
          0 < ‖y‖ ∧ ‖y‖ < δ ∧ r = (‖x + y‖ + ‖x - y‖ - 2) / ‖y‖}) < ε} := by
  ext x; rw [mem_smoothSphereDelta_iff]
  refine and_congr_right fun hx ↦ ?_
  have hnx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  let S₂ : Set ℝ := {r | ∃ y ∈ Metric.closedBall (0 : X) 1,
    0 < ‖y‖ ∧ ‖y‖ < δ ∧ r = (‖x + y‖ + ‖x - y‖ - 2) / ‖y‖}
  have hb₂ : BddAbove (insert 0 S₂) := (BddAbove.insert 0) ⟨2, by
    rintro _ ⟨y, -, hy0, -, rfl⟩; rw [div_le_iff₀ hy0]; linarith [norm_add_le x y, norm_sub_le x y]⟩
  suffices sliceModulus1 (Metric.closedBall (0 : X) 1) x δ = sSup (insert 0 S₂) by rw [this]
  refine le_antisymm ((sliceModulus1_le_iff hx Metric.isBounded_closedBall).mpr
    ⟨le_csSup hb₂ (Set.mem_insert 0 S₂), fun l hl y hy ↦ ?_⟩)
    (csSup_le (Set.insert_nonempty 0 S₂) ?_)
  · rcases eq_or_ne y 0 with rfl | hy_ne
    · simp only [smul_zero, add_zero, sub_zero, hnx]; norm_num
      exact le_csSup hb₂ (Set.mem_insert 0 S₂)
    · have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      let z : X := l • y
      have hnz : ‖z‖ = l * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl.1]
      have hnz_pos : 0 < ‖z‖ := hnz ▸ mul_pos hl.1 hny_pos
      have hnz_le : ‖z‖ ≤ l := hnz ▸ mul_le_of_le_one_right hl.1.le (mem_closedBall_zero_iff.mp hy)
      have hnz_lt : ‖z‖ < δ := hnz_le.trans_lt hl.2
      have h2x : (2 : ℝ) = ‖(x + z) + (x - z)‖ := by
        rw [show (x + z) + (x - z) = (2 : ℝ) • x by module, norm_smul, Real.norm_eq_abs,
          abs_of_pos two_pos, hnx, mul_one]
      have hnum : 0 ≤ ‖x + z‖ + ‖x - z‖ - 2 := by linarith [norm_add_le (x + z) (x - z)]
      exact (div_le_div_of_nonneg_left hnum hnz_pos hnz_le).trans (le_csSup hb₂
        (Set.mem_insert_of_mem 0 ⟨z, mem_closedBall_zero_iff.mpr (hnz_lt.le.trans hδ₁),
          hnz_pos, hnz_lt, rfl⟩))
  · rintro r (rfl | ⟨z, -, hnz_pos, hnz_lt, rfl⟩)
    · exact sliceModulus1_nonneg _ _ _
    · have hu_ball : ‖z‖⁻¹ • z ∈ Metric.closedBall (0 : X) 1 := mem_closedBall_zero_iff.mpr
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnz_pos),
          inv_mul_cancel₀ hnz_pos.ne'])
      simpa [smul_inv_smul₀ hnz_pos.ne' z] using
        div_le_sliceModulus1 hx Metric.isBounded_closedBall ⟨hnz_pos, hnz_lt⟩ hu_ball

private lemma norm_single_zero_add_smul_single_one_lp_one (c : ℝ) :
    ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 1 + c • lp.single (E := fun _ : ℕ ↦ ℝ) 1 1 1‖ =
      1 + |c| := by
  let f : ℕ → ℝ := fun i ↦ if i = 0 then 1 else c
  have hsum : ∑ i ∈ ({0, 1} : Finset ℕ), lp.single (E := fun _ : ℕ ↦ ℝ) 1 i (f i) =
      lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 1 + c • lp.single (E := fun _ : ℕ ↦ ℝ) 1 1 1 := by
    rw [Finset.sum_pair zero_ne_one]; simp [f, ← lp.single_smul]
  have hnorm := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) (p := 1) (by simp) f {0, 1}
  rw [ENNReal.toReal_one, Real.rpow_one, hsum, Finset.sum_pair zero_ne_one] at hnorm
  simpa [f, Real.norm_eq_abs] using hnorm

/-- Counterexample on $\ell^1(\mathbb{N})$ with $C = \{e_1\} \in \mathcal{B}$, $x = e_0 \in S(X)$,
$\delta = 1/2$, and $\varepsilon = 1$: $\{y \in C : 0 < \|y\| < 1/2\} = \emptyset$ makes the
unscaled supremum $0 < 1$, whereas $d_1(C, x, 1/2) = 2 \ge 1$, so $x \notin
M_{1, 1/2, C}(\ell^1(\mathbb{N}))$. -/
theorem not_smoothSphereDelta_eq_unscaled_lp_one :
    let C : Set (lp (fun _ : ℕ ↦ ℝ) 1) := {lp.single 1 1 (1 : ℝ)}
    let x : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 0 (1 : ℝ)
    C ∈ boundedSubsets (lp (fun _ : ℕ ↦ ℝ) 1) ∧
      x ∈ Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 ∧
      {y ∈ C | 0 < ‖y‖ ∧ ‖y‖ < (1 / 2 : ℝ)} = ∅ ∧
      sSup (insert (0 : ℝ) {r | ∃ y ∈ C, 0 < ‖y‖ ∧ ‖y‖ < (1 / 2 : ℝ) ∧
        r = (‖x + y‖ + ‖x - y‖ - 2) / ‖y‖}) = 0 ∧
      sliceModulus1 C x (1 / 2) = 2 ∧
      x ∉ smoothSphereDelta 1 (1 / 2) C ∧
      smoothSphereDelta 1 (1 / 2) C ≠
        {z ∈ Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 |
          sSup (insert (0 : ℝ) {r | ∃ y ∈ C, 0 < ‖y‖ ∧ ‖y‖ < (1 / 2 : ℝ) ∧
            r = (‖z + y‖ + ‖z - y‖ - 2) / ‖y‖}) < 1} := by
  intro C x
  let y₀ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 1 (1 : ℝ)
  have hx_sph : x ∈ Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 :=
    mem_sphere_zero_iff_norm.mpr (by simp [x, lp.norm_single zero_lt_one])
  have hy_norm : ‖y₀‖ = 1 := by simp [y₀, lp.norm_single zero_lt_one]
  have hC_bdd : Bornology.IsBounded C := Bornology.isBounded_singleton
  have hemp : {y ∈ C | 0 < ‖y‖ ∧ ‖y‖ < (1 / 2 : ℝ)} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    fun y ⟨hy, _, hlt⟩ ↦ by rw [Set.mem_singleton_iff.mp hy] at hlt; linarith [hy_norm]
  have hremp : {r : ℝ | ∃ y ∈ C, 0 < ‖y‖ ∧ ‖y‖ < (1 / 2 : ℝ) ∧
      r = (‖x + y‖ + ‖x - y‖ - 2) / ‖y‖} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    fun _ ⟨y, hy, _, hlt, _⟩ ↦ by rw [Set.mem_singleton_iff.mp hy] at hlt; linarith [hy_norm]
  have hsup0 : sSup (insert (0 : ℝ) {r | ∃ y ∈ C, 0 < ‖y‖ ∧ ‖y‖ < (1 / 2 : ℝ) ∧
      r = (‖x + y‖ + ‖x - y‖ - 2) / ‖y‖}) = 0 := by rw [hremp]; simp
  have hquot : ∀ l > (0 : ℝ), (‖x + l • y₀‖ + ‖x - l • y₀‖ - 2) / l = 2 := fun l hl ↦ by
    have h1 := norm_single_zero_add_smul_single_one_lp_one l
    have h2 := norm_single_zero_add_smul_single_one_lp_one (-l)
    rw [neg_smul, ← sub_eq_add_neg, abs_neg] at h2; rw [abs_of_pos hl] at h1 h2
    change (‖x + l • y₀‖ + ‖x - l • y₀‖ - 2) / l = 2
    rw [h1, h2, show 1 + l + (1 + l) - 2 = 2 * l by ring, mul_div_cancel_right₀ 2 hl.ne']
  have hd1 : sliceModulus1 C x (1 / 2) = 2 := le_antisymm
    ((sliceModulus1_le_iff hx_sph hC_bdd).mpr ⟨by norm_num, fun l hl y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy, hquot l hl.1]⟩)
    (by
      have hle := div_le_sliceModulus1 hx_sph hC_bdd
        (show (1 / 4 : ℝ) ∈ Set.Ioo 0 (1 / 2) by constructor <;> norm_num) (Set.mem_singleton _)
      rwa [hquot (1 / 4) (by norm_num)] at hle)
  have hx_not : x ∉ smoothSphereDelta 1 (1 / 2) C := fun h ↦ by
    linarith [(mem_smoothSphereDelta_iff.mp h).2, hd1]
  refine ⟨mem_boundedSubsets_iff.mpr hC_bdd, hx_sph, hemp, hsup0, hd1, hx_not, fun heq ↦ hx_not ?_⟩
  rw [heq]; exact ⟨hx_sph, by rw [hsup0]; norm_num⟩

end SmoothSphereDiscrepancy

section BornologicalSmoothness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Antitone monotonicity of `IsCSmoothNorm` in the family $\mathcal{C}$. -/
theorem IsCSmoothNorm.mono_anti {𝒞₁ 𝒞₂ : Set (Set X)} (h : 𝒞₁ ⊆ 𝒞₂)
    (hs : IsCSmoothNorm X 𝒞₂) : IsCSmoothNorm X 𝒞₁ := by
  rw [isCSmoothNorm_iff] at hs ⊢
  exact fun x hx ↦ let ⟨f, hf⟩ := hs x hx; ⟨f, fun C hC ↦ hf C (h hC)⟩

private lemma hasLineDerivAt_norm_iff_forall_eps {x y : X} {L : ℝ} :
    HasLineDerivAt ℝ (fun z : X ↦ ‖z‖) L x y ↔
      ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, 0 < |t| → |t| < δ → |(‖x + t • y‖ - ‖x‖) / t - L| < ε := by
  rw [HasLineDerivAt, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    ⟨fun h t ht0 htd ↦ ?_, fun h t ht0 htd ↦ ?_⟩
  · simpa [Real.dist_eq, smul_eq_mul, div_eq_inv_mul] using
      h (abs_pos.mp ht0) (by simpa [Real.dist_eq] using htd)
  · simpa [Real.dist_eq, smul_eq_mul, div_eq_inv_mul] using
      h t (abs_pos.mpr (Set.mem_compl_singleton_iff.mp ht0)) (by simpa [Real.dist_eq] using htd)

private lemma isCSmoothNorm_compactSubsets_of_gateauxDifferentiableAt
    (hg : ∀ x ∈ Metric.sphere (0 : X) 1, GateauxDifferentiableAt ℝ (fun z : X ↦ ‖z‖) x) :
    IsCSmoothNorm X (compactSubsets X) := by
  rw [isCSmoothNorm_iff]; intro x hx
  obtain ⟨f, hf⟩ := gateauxDifferentiableAt_iff.mp (hg x hx)
  refine ⟨f, fun C ⟨K, hK_cpt, hCK⟩ ε hε ↦ ?_⟩
  let L : ℝ := 1 + ‖f‖
  have hL : 0 < L := by positivity
  obtain ⟨F, hF_fin, hCF⟩ :=
    Metric.totallyBounded_iff.mp (hK_cpt.totallyBounded.subset hCK) (ε / (2 * L)) (by positivity)
  have hmem : ∀ w ∈ F,
      {t : ℝ | |(‖x + t • w‖ - ‖x‖) / t - f w| < ε / 2} ∈ 𝓝[≠] (0 : ℝ) := fun w _ ↦ by
    obtain ⟨δw, hδw, hw⟩ :=
      (hasLineDerivAt_norm_iff_forall_eps.mp (hasGateauxDerivAt_iff.mp hf w)) (ε / 2) (half_pos hε)
    exact Metric.mem_nhdsWithin_iff.mpr ⟨δw, hδw, fun t ht ↦
      hw t (abs_pos.mpr (Set.mem_compl_singleton_iff.mp ht.2)) (by simpa [Real.dist_eq] using ht.1)⟩
  obtain ⟨δ, hδ, hFδ⟩ := Metric.mem_nhdsWithin_iff.mp ((Filter.biInter_mem hF_fin).mpr hmem)
  refine ⟨δ, hδ, fun t ht0 htd y hy ↦ ?_⟩
  obtain ⟨w, hwF, hyw⟩ := Set.mem_iUnion₂.mp (hCF hy)
  have hyw_norm : ‖y - w‖ < ε / (2 * L) := by simpa [dist_eq_norm] using hyw
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ ∩ {(0 : ℝ)}ᶜ :=
    ⟨by simpa [Real.dist_eq] using htd, Set.mem_compl_singleton_iff.mpr (abs_pos.mp ht0)⟩
  have hw_lt : |(‖x + t • w‖ - ‖x‖) / t - f w| < ε / 2 := Set.mem_iInter₂.mp (hFδ ht_ball) w hwF
  have hq_diff : |(‖x + t • y‖ - ‖x‖) / t - (‖x + t • w‖ - ‖x‖) / t| ≤ ‖y - w‖ := by
    rw [← sub_div, show (‖x + t • y‖ - ‖x‖) - (‖x + t • w‖ - ‖x‖) =
      ‖x + t • y‖ - ‖x + t • w‖ by ring, abs_div, div_le_iff₀ ht0]
    exact (abs_norm_sub_norm_le _ _).trans_eq (by
      rw [show (x + t • y) - (x + t • w) = t • (y - w) by module, norm_smul, Real.norm_eq_abs,
        mul_comm])
  have hf_diff : |f y - f w| ≤ ‖f‖ * ‖y - w‖ := by
    rw [← map_sub, ← Real.norm_eq_abs]; exact f.le_opNorm (y - w)
  have hL_lt : L * ‖y - w‖ < ε / 2 :=
    (mul_lt_mul_of_pos_left hyw_norm hL).trans_eq (by field_simp [hL.ne'])
  have herr : |((‖x + t • y‖ - ‖x‖) / t - (‖x + t • w‖ - ‖x‖) / t) - (f y - f w)| < ε / 2 :=
    (abs_sub _ _).trans_lt ((add_le_add hq_diff hf_diff).trans_lt
      (by simpa [L, add_mul, one_mul] using hL_lt))
  rw [show (‖x + t • y‖ - ‖x‖) / t - f y = ((‖x + t • w‖ - ‖x‖) / t - f w) +
    (((‖x + t • y‖ - ‖x‖) / t - (‖x + t • w‖ - ‖x‖) / t) - (f y - f w)) by ring]
  linarith [abs_add_le ((‖x + t • w‖ - ‖x‖) / t - f w)
    (((‖x + t • y‖ - ‖x‖) / t - (‖x + t • w‖ - ‖x‖) / t) - (f y - f w))]

/-- The norm on $X$ is $\mathcal{F}$-smooth (`finiteDimSubsets X`) iff $z \mapsto \|z\|$ is
Gâteaux differentiable at every $x \in S(X)$. -/
theorem isCSmoothNorm_finiteDimSubsets_iff_gateauxDifferentiableAt :
    IsCSmoothNorm X (finiteDimSubsets X) ↔
      ∀ x ∈ Metric.sphere (0 : X) 1, GateauxDifferentiableAt ℝ (fun z : X ↦ ‖z‖) x := by
  refine ⟨fun hs x hx ↦ ?_, fun hg ↦
    (isCSmoothNorm_compactSubsets_of_gateauxDifferentiableAt hg).mono_anti
      finiteDimSubsets_subset_compactSubsets⟩
  obtain ⟨f, hf⟩ := isCSmoothNorm_iff.mp hs x hx
  refine gateauxDifferentiableAt_iff.mpr ⟨f, hasGateauxDerivAt_iff.mpr fun y ↦
    hasLineDerivAt_norm_iff_forall_eps.mpr fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hy⟩ := hf {y} (isCompatibleClass_finiteDimSubsets.singleton_mem y) ε hε
  exact ⟨δ, hδ, fun t ht0 htd ↦ hy t ht0 htd y (Set.mem_singleton y)⟩

/-- The norm on $X$ is $\mathcal{K}$-smooth (`compactSubsets X`) iff $z \mapsto \|z\|$ is
Gâteaux differentiable at every $x \in S(X)$. -/
theorem isCSmoothNorm_compactSubsets_iff_gateauxDifferentiableAt :
    IsCSmoothNorm X (compactSubsets X) ↔
      ∀ x ∈ Metric.sphere (0 : X) 1, GateauxDifferentiableAt ℝ (fun z : X ↦ ‖z‖) x :=
  ⟨fun hs ↦ isCSmoothNorm_finiteDimSubsets_iff_gateauxDifferentiableAt.mp
    (hs.mono_anti finiteDimSubsets_subset_compactSubsets),
    isCSmoothNorm_compactSubsets_of_gateauxDifferentiableAt⟩

/-- The norm on $X$ is $\mathcal{B}$-smooth (`boundedSubsets X`) iff $z \mapsto \|z\|$ is
Fréchet differentiable at every $x \in S(X)$. -/
theorem isCSmoothNorm_boundedSubsets_iff_differentiableAt :
    IsCSmoothNorm X (boundedSubsets X) ↔
      ∀ x ∈ Metric.sphere (0 : X) 1, DifferentiableAt ℝ (fun z : X ↦ ‖z‖) x := by
  rw [isCSmoothNorm_iff]
  refine ⟨fun hs x hx ↦ ?_, fun hd x hx ↦ ?_⟩
  · obtain ⟨f, hf⟩ := hs x hx
    refine HasFDerivAt.differentiableAt (f' := f) ?_
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
    obtain ⟨δ, hδ, hfδ⟩ := hf (Metric.closedBall (0 : X) 1)
      (mem_boundedSubsets_iff.mpr Metric.isBounded_closedBall) c hc
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x hδ) fun z hz ↦ ?_
    change ‖‖z‖ - ‖x‖ - f (z - x)‖ ≤ c * ‖z - x‖
    rcases eq_or_ne (z - x) 0 with hzx | hzx
    · simp [sub_eq_zero.mp hzx]
    · have ht_pos : 0 < ‖z - x‖ := norm_pos_iff.mpr hzx
      have ht_lt : ‖z - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      let y : X := ‖z - x‖⁻¹ • (z - x)
      have hy_ball : y ∈ Metric.closedBall (0 : X) 1 := mem_closedBall_zero_iff.mpr
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos),
          inv_mul_cancel₀ ht_pos.ne'])
      have hquot := hfδ ‖z - x‖ (by simpa [abs_of_pos ht_pos] using ht_pos)
        (by simpa [abs_of_pos ht_pos] using ht_lt) y hy_ball
      rw [show x + ‖z - x‖ • y = z by dsimp [y]; rw [smul_inv_smul₀ ht_pos.ne', add_sub_cancel]]
        at hquot
      have hfy : ‖z - x‖ * f y = f (z - x) := by
        dsimp [y]; rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]
      have heq : ‖z - x‖ * |(‖z‖ - ‖x‖) / ‖z - x‖ - f y| = |‖z‖ - ‖x‖ - f (z - x)| := by
        nth_rw 1 [← abs_of_pos ht_pos]
        rw [← abs_mul, mul_sub, mul_div_cancel₀ _ ht_pos.ne', hfy]
      rw [Real.norm_eq_abs, ← heq, mul_comm c]
      exact (mul_lt_mul_of_pos_left hquot ht_pos).le
  · let f : StrongDual ℝ X := fderiv ℝ (fun z : X ↦ ‖z‖) x
    have hf : HasFDerivAt (fun z : X ↦ ‖z‖) f x := (hd x hx).hasFDerivAt
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hf
    refine ⟨f, fun C hC ε hε ↦ ?_⟩
    obtain ⟨R, hRpos, hCR⟩ := (mem_boundedSubsets_iff.mp hC).exists_pos_norm_le
    obtain ⟨r, hrpos, hfr⟩ := Metric.mem_nhds_iff.mp (hf (by positivity : 0 < ε / (2 * R)))
    refine ⟨r / R, div_pos hrpos hRpos, fun t ht0 htd y hy ↦ ?_⟩
    have htne : t ≠ 0 := abs_pos.mp ht0
    have hty_norm : ‖t • y‖ ≤ |t| * R := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hCR y hy) (abs_nonneg t)
    have hty_lt : ‖t • y‖ < r := hty_norm.trans_lt
      ((mul_lt_mul_of_pos_right htd hRpos).trans_eq (div_mul_cancel₀ r hRpos.ne'))
    have hbound : ‖‖x + t • y‖ - ‖x‖ - f (x + t • y - x)‖ ≤ ε / (2 * R) * ‖x + t • y - x‖ :=
      hfr (by simpa [Metric.mem_ball, dist_eq_norm] using hty_lt)
    rw [add_sub_cancel_left, Real.norm_eq_abs, map_smul, smul_eq_mul] at hbound
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    rw [show (‖x + t • y‖ - ‖x‖) / t - f y = (‖x + t • y‖ - ‖x‖ - t * f y) / t by
      field_simp [htne], abs_div, div_le_iff₀ ht0]
    exact hbound.trans ((mul_le_mul_of_nonneg_left hty_norm (by positivity)).trans_eq
      (by field_simp [hRpos.ne']))

/-- **Mazur's smoothness theorem**: every nontrivial real Banach space $X$ with Fréchet
differentiable norm on $S(X)$ has the $\mathcal{B}$-MIP. -/
theorem hasCMIP_boundedSubsets_of_differentiableAt_norm [CompleteSpace X] [Nontrivial X]
    (hd : ∀ x ∈ Metric.sphere (0 : X) 1, DifferentiableAt ℝ (fun z : X ↦ ‖z‖) x) :
    HasCMIP X (boundedSubsets X) :=
  ((isCSmoothNorm_boundedSubsets_iff_differentiableAt.mpr hd).hasStrongCMIP
    isCompatibleClass_boundedSubsets).hasCMIP

end BornologicalSmoothness

section SummaryDiagrams

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Classical MIP (`boundedSubsets X`) implies strong $\mathcal{W}$-MIP. -/
theorem hasCMIP_bounded_imp_hasStrongCMIP_weakCompact (h : HasCMIP X (boundedSubsets X)) :
    HasStrongCMIP X (weakCompactSubsets X) :=
  (hasStrongCMIP_boundedSubsets_iff_hasCMIP.mpr h).mono_anti
    weakCompactSubsets_subset_boundedSubsets

/-- Strong $\mathcal{W}$-MIP implies strong $\mathcal{K}$-MIP. -/
theorem hasStrongCMIP_weakCompact_imp_compact (h : HasStrongCMIP X (weakCompactSubsets X)) :
    HasStrongCMIP X (compactSubsets X) := h.mono_anti compactSubsets_subset_weakCompactSubsets

/-- Strong $\mathcal{W}$-MIP implies $\mathcal{W}$-MIP. -/
theorem hasStrongCMIP_weakCompact_imp_hasCMIP (h : HasStrongCMIP X (weakCompactSubsets X)) :
    HasCMIP X (weakCompactSubsets X) := h.hasCMIP

/-- Strong $\mathcal{K}$-MIP implies $\mathcal{K}$-MIP. -/
theorem hasStrongCMIP_compact_imp_hasCMIP (h : HasStrongCMIP X (compactSubsets X)) :
    HasCMIP X (compactSubsets X) := h.hasCMIP

/-- Strong $\mathcal{F}$-MIP implies $\mathcal{F}$-MIP. -/
theorem hasStrongCMIP_finiteDim_imp_hasCMIP (h : HasStrongCMIP X (finiteDimSubsets X)) :
    HasCMIP X (finiteDimSubsets X) := h.hasCMIP

/-- Classical MIP implies $\mathcal{W}$-MIP. -/
theorem hasCMIP_bounded_imp_weakCompact (h : HasCMIP X (boundedSubsets X)) :
    HasCMIP X (weakCompactSubsets X) := h.mono_anti weakCompactSubsets_subset_boundedSubsets

/-- $\mathcal{W}$-MIP implies $\mathcal{K}$-MIP. -/
theorem hasCMIP_weakCompact_imp_compact (h : HasCMIP X (weakCompactSubsets X)) :
    HasCMIP X (compactSubsets X) := h.mono_anti compactSubsets_subset_weakCompactSubsets

/-- $\mathcal{K}$-MIP implies $\mathcal{F}$-MIP. -/
theorem hasCMIP_compact_imp_finiteDim (h : HasCMIP X (compactSubsets X)) :
    HasCMIP X (finiteDimSubsets X) := h.mono_anti finiteDimSubsets_subset_compactSubsets

/-- Classical UMIP (`boundedSubsets X`) implies strong $\mathcal{W}$-UMIP. -/
theorem hasCUMIP_bounded_imp_hasStrongCUMIP_weakCompact (h : HasCUMIP X (boundedSubsets X)) :
    HasStrongCUMIP X (weakCompactSubsets X) :=
  (hasStrongCUMIP_boundedSubsets_iff_hasCUMIP.mpr h).mono_anti
    weakCompactSubsets_subset_boundedSubsets

/-- Strong $\mathcal{W}$-UMIP implies strong $\mathcal{K}$-UMIP. -/
theorem hasStrongCUMIP_weakCompact_imp_compact (h : HasStrongCUMIP X (weakCompactSubsets X)) :
    HasStrongCUMIP X (compactSubsets X) := h.mono_anti compactSubsets_subset_weakCompactSubsets

/-- In a real Banach space $X$, strong $\mathcal{W}$-UMIP implies $\mathcal{W}$-UMIP. -/
theorem hasStrongCUMIP_weakCompact_imp_hasCUMIP [CompleteSpace X]
    (h : HasStrongCUMIP X (weakCompactSubsets X)) : HasCUMIP X (weakCompactSubsets X) :=
  h.hasCUMIP isCompatibleClass_weakCompactSubsets

/-- In a real Banach space $X$, strong $\mathcal{K}$-UMIP implies $\mathcal{K}$-UMIP. -/
theorem hasStrongCUMIP_compact_imp_hasCUMIP [CompleteSpace X]
    (h : HasStrongCUMIP X (compactSubsets X)) : HasCUMIP X (compactSubsets X) :=
  h.hasCUMIP isCompatibleClass_compactSubsets

/-- Strong $\mathcal{F}$-UMIP implies $\mathcal{F}$-UMIP. -/
theorem hasStrongCUMIP_finiteDim_imp_hasCUMIP (h : HasStrongCUMIP X (finiteDimSubsets X)) :
    HasCUMIP X (finiteDimSubsets X) := h.hasCUMIP isCompatibleClass_finiteDimSubsets

/-- Classical UMIP implies $\mathcal{W}$-UMIP. -/
theorem hasCUMIP_bounded_imp_weakCompact (h : HasCUMIP X (boundedSubsets X)) :
    HasCUMIP X (weakCompactSubsets X) := h.mono_anti weakCompactSubsets_subset_boundedSubsets

/-- $\mathcal{W}$-UMIP implies $\mathcal{K}$-UMIP. -/
theorem hasCUMIP_weakCompact_imp_compact (h : HasCUMIP X (weakCompactSubsets X)) :
    HasCUMIP X (compactSubsets X) := h.mono_anti compactSubsets_subset_weakCompactSubsets

/-- $\mathcal{K}$-UMIP implies $\mathcal{F}$-UMIP. -/
theorem hasCUMIP_compact_imp_finiteDim (h : HasCUMIP X (compactSubsets X)) :
    HasCUMIP X (finiteDimSubsets X) := h.mono_anti finiteDimSubsets_subset_compactSubsets

end SummaryDiagrams

section HilbertWitnesses

private lemma norm_sub_lt_of_mem_weakStarSlice_toDual_symm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f g : StrongDual ℝ H}
    (hf : f ∈ Metric.sphere (0 : StrongDual ℝ H) 1) {η : ℝ} (hη : 0 < η)
    (hg : g ∈ weakStarSlice ((InnerProductSpace.toDual ℝ H).symm f) (η ^ 2 / 2)) :
    ‖f - g‖ < η := by
  let x : H := (InnerProductSpace.toDual ℝ H).symm f
  let y : H := (InnerProductSpace.toDual ℝ H).symm g
  have hx_norm : ‖x‖ = 1 :=
    ((InnerProductSpace.toDual ℝ H).symm.norm_map f).trans (mem_sphere_zero_iff_norm.mp hf)
  obtain ⟨hg_ball, hg_x⟩ := mem_weakStarSlice_iff.mp hg
  have hy_norm : ‖y‖ ≤ 1 :=
    ((InnerProductSpace.toDual ℝ H).symm.norm_map g).trans_le (mem_closedBall_zero_iff.mp hg_ball)
  have hyx : 1 - η ^ 2 / 2 < ⟪x, y⟫ := real_inner_comm y x ▸
    hg_x.trans_eq (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := x) (y := g)).symm
  have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
  have hsq : ‖x - y‖ ^ 2 < η ^ 2 := by rw [norm_sub_sq_real, hx_norm]; linarith
  have hiso : ‖f - g‖ = ‖x - y‖ := by dsimp [x, y]; rw [← map_sub, LinearIsometryEquiv.norm_map]
  exact hiso.trans_lt (by nlinarith [norm_nonneg (x - y)])

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Every real Hilbert space $H$ has the strong $\mathcal{B}$-UMIP. -/
theorem hasStrongCUMIP_boundedSubsets_of_innerProductSpace :
    HasStrongCUMIP H (boundedSubsets H) := by
  rw [hasStrongCUMIP_iff]
  exact fun ε hε ↦ ⟨ε ^ 2 / 2, by positivity, fun C _ hCB f hf ↦
    ⟨(InnerProductSpace.toDual ℝ H).symm f, mem_sphere_zero_iff_norm.mpr
      (((InnerProductSpace.toDual ℝ H).symm.norm_map f).trans (mem_sphere_zero_iff_norm.mp hf)),
      fun g hg ↦ mem_dualSetBall_iff.mpr (((dualSetSeminorm_mono Metric.isBounded_closedBall
        hCB).trans_eq (dualSetSeminorm_closedBall_zero_one _)).trans_lt
          (norm_sub_lt_of_mem_weakStarSlice_toDual_symm hf hε hg))⟩⟩

/-- In a real Hilbert space $H$, every $f \in S(H^*)$ is a weak$^*$ denting point of $B(H^*)$. -/
theorem isWeakStarDentingPoint_of_mem_sphere_innerProductSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : StrongDual ℝ H}
    (hf : f ∈ Metric.sphere (0 : StrongDual ℝ H) 1) : IsWeakStarDentingPoint f := by
  rw [isWeakStarDentingPoint_iff]; refine ⟨hf, fun ε hε ↦ ?_⟩
  let x : H := (InnerProductSpace.toDual ℝ H).symm f
  have hx_norm : ‖x‖ = 1 :=
    ((InnerProductSpace.toDual ℝ H).symm.norm_map f).trans (mem_sphere_zero_iff_norm.mp hf)
  let δ : ℝ := min ((ε / 3) ^ 2 / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hfx : f x = 1 := by
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := x) (y := f),
      real_inner_self_eq_norm_sq, hx_norm, one_pow]
  refine ⟨weakStarSlice x δ, isWeakStarSlice_iff.mpr ⟨x, mem_sphere_zero_iff_norm.mpr hx_norm, δ,
    ⟨hδ_pos, (min_le_right _ _).trans_lt (by norm_num)⟩, rfl⟩,
    mem_weakStarSlice_iff.mpr ⟨Metric.sphere_subset_closedBall hf, by linarith⟩,
    lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le (by positivity) fun g₁ hg₁ g₂ hg₂ ↦ ?_)
      (by linarith : 2 * ε / 3 < ε)⟩
  have h₁ := norm_sub_lt_of_mem_weakStarSlice_toDual_symm hf (by positivity : 0 < ε / 3)
    (weakStarSlice_mono (min_le_left _ _) hg₁)
  have h₂ := norm_sub_lt_of_mem_weakStarSlice_toDual_symm hf (by positivity : 0 < ε / 3)
    (weakStarSlice_mono (min_le_left _ _) hg₂)
  rw [dist_eq_norm, show g₁ - g₂ = (f - g₂) - (f - g₁) by abel]
  linarith [norm_sub_le (f - g₂) (f - g₁)]

/-- In a real Hilbert space $H$, every $f \in S(H^*)$ is a $\mathcal{C}$-denting point of $B(H^*)$
for every $\mathcal{C} \subseteq \mathcal{B}$. -/
theorem isCDentingPoint_of_mem_sphere_innerProductSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {𝒞 : Set (Set H)} (h𝒞 : 𝒞 ⊆ boundedSubsets H)
    {f : StrongDual ℝ H} (hf : f ∈ Metric.sphere (0 : StrongDual ℝ H) 1) : IsCDentingPoint 𝒞 f :=
  (isCDentingPoint_boundedSubsets_iff_isWeakStarDentingPoint.mpr
    (isWeakStarDentingPoint_of_mem_sphere_innerProductSpace hf)).mono_anti h𝒞

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- Every real inner product space $H$ has a $\mathcal{B}$-smooth norm. -/
theorem isCSmoothNorm_boundedSubsets_of_innerProductSpace : IsCSmoothNorm H (boundedSubsets H) :=
  isCSmoothNorm_boundedSubsets_iff_differentiableAt.mpr fun x hx ↦
    (TauCeti.hasFDerivAt_norm_of_ne (norm_ne_zero_iff.mp
      (by rw [mem_sphere_zero_iff_norm.mp hx]; exact one_ne_zero))).differentiableAt

/-- For every $p \in [0, \infty]$, $\ell^p(\mathbb{N})$ is infinite dimensional over
$\mathbb{R}$. -/
theorem not_finiteDimensional_lp_nat_real (p : ℝ≥0∞) :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) p) := by
  intro hfin
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) p := fun n ↦ lp.single p n 1
  have hli : LinearIndependent ℝ e := linearIndependent_iff'.mpr fun s c hsum i hi ↦ by
    have h := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) p ↦ (v : ℕ → ℝ) i) hsum
    simpa only [e, ← lp.single_smul, smul_eq_mul, mul_one, lp.coeFn_sum, lp.coeFn_single,
      lp.coeFn_zero, Finset.sum_apply, Finset.sum_pi_single, hi, ↓reduceIte, Pi.zero_apply] using h
  have hfin_li :
      LinearIndependent ℝ (fun k : Fin (Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) p) + 1) ↦ e k) :=
    hli.comp Fin.val Fin.val_injective
  have hle := hfin_li.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle; omega

/-- Infinite-dimensional joint witness on $\ell^2(\mathbb{N})$ satisfying `HasStrongCUMIP`,
`HasCUMIP`, `HasStrongCMIP`, `HasCMIP`, `IsCSmoothNorm` on `boundedSubsets`, and full-sphere
$\mathcal{B}$-denting support coverage. -/
theorem lp_two_nat_joint_mazur_properties :
    let X := lp (fun _ : ℕ ↦ ℝ) 2
    ¬ FiniteDimensional ℝ X ∧ HasStrongCUMIP X (boundedSubsets X) ∧
      HasCUMIP X (boundedSubsets X) ∧ HasStrongCMIP X (boundedSubsets X) ∧
      HasCMIP X (boundedSubsets X) ∧ IsCSmoothNorm X (boundedSubsets X) ∧
      {x ∈ Metric.sphere (0 : X) 1 |
        ∃ g ∈ unitDualSet x, IsCDentingPoint (boundedSubsets X) g} = Metric.sphere (0 : X) 1 := by
  intro X
  have _ : Nontrivial X := ⟨lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1, 0, fun h0 ↦ by
    have hn : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1‖ = 1 := by simp [lp.norm_single two_pos]
    simp [h0] at hn⟩
  have hscumip := hasStrongCUMIP_boundedSubsets_of_innerProductSpace X
  have hscmip := hscumip.hasStrongCMIP isCompatibleClass_boundedSubsets
  refine ⟨not_finiteDimensional_lp_nat_real 2, hscumip,
    hscumip.hasCUMIP isCompatibleClass_boundedSubsets, hscmip, hscmip.hasCMIP,
    isCSmoothNorm_boundedSubsets_of_innerProductSpace X,
    Subset.antisymm (Set.sep_subset _ _) fun x hx ↦ ⟨hx, ?_⟩⟩
  obtain ⟨g, hg⟩ := unitDualSet_nonempty hx
  exact ⟨g, hg, isCDentingPoint_of_mem_sphere_innerProductSpace Subset.rfl
    (mem_unitDualSet_iff.mp hg).1⟩

end HilbertWitnesses

end Papers.arxiv_2301_01974
