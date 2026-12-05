module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Group-Frames for Banach
   Spaces", arXiv:2305.01499 (v1), https://arxiv.org/abs/2305.01499. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Connected.PathConnected
public import Papers.arxiv_2305_01499.Defs
public import Papers.arxiv_2305_01499.RegularRep

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.IntermediateValue

/-!
# Generators of Group-$p$-USFs, Commutant Orbits, and Double-Commutant Regimes

This module formalizes the generator theory of group-$p$-USFs in Banach spaces: single-commutant
orbit invariance, sharp valid double-commutant invariance theorems (for abelian groups,
$J$-conjugates of double-commutant isometries on $\ell^p(G)$, and unit-scaled group-element
isometries on arbitrary groups), and complete one-dimensional structural characterizations and
path-connectedness dichotomy for the open questions at the end of Section 2, proved under standard
Lean axioms. The companion finite-dimensional counterexample on `QuaternionGroup 2` at $p = 4$ is
in `Papers.arxiv_2305_01499.PauliCounterexample`.

## Main declarations

- Single-commutant orbit invariance:
  `invertibleIsometriesIn_mono`, `commutantVectorOrbit_mono`, `self_mem_commutantVectorOrbit`,
  `mem_groupPUSFVectors_of_mem_invertibleIsometriesIn_centralizer`,
  `commutantVectorOrbit_subset_groupPUSFVectors`.
- Sharp double-commutant invariance theorems:
  `repRange_subset_centralizer_of_commGroup`,
  `doubleCentralizer_repRange_subset_centralizer_of_commGroup`,
  `doubleCommutantOrbit_subset_groupPUSFVectors_of_commGroup`,
  `repRange_leftRegularRep_eq`, `repRange_rightRegularRep_eq`,
  `invConj_mem_invertibleIsometriesIn_centralizer_leftRegular`,
  `invConj_doubleCommutant_mem_groupPUSFVectors_leftRegular`,
  `evalOne_singleOne_mem_groupPUSFVectors_leftRegular`,
  `rep_mem_invertibleIsometriesIn_doubleCentralizer`,
  `rep_doubleCommutant_mem_groupPUSFVectors`,
  `unitSmulEquiv`, `unitSmulRep_mem_invertibleIsometriesIn_doubleCentralizer`,
  `unitSmulRep_doubleCommutant_mem_groupPUSFVectors`.
- One-dimensional generator characterization and path-connectedness dichotomy (`G = PUnit`):
  `mem_groupPUSFVectors_punit_iff`, `commutantVectorOrbit_eq_groupPUSFVectors_punit`,
  `isPathConnected_groupPUSFVectors_punit_complex`,
  `not_isPathConnected_groupPUSFVectors_punit_real`.

## Source correspondence

From `GROUP_BANACH.tex` (arXiv:2305.01499v1):

- Proposition 2.14 (`\label{SINGLECOM}`, lines 468--483):
  `commutantVectorOrbit_subset_groupPUSFVectors`,
  `mem_groupPUSFVectors_of_mem_invertibleIsometriesIn_centralizer`.
- Theorem 2.17 (`\label{DOUBLECOM}`, lines 545--566):
  `doubleCommutantOrbit_subset_groupPUSFVectors_of_commGroup`,
  `invConj_doubleCommutant_mem_groupPUSFVectors_leftRegular`,
  `rep_doubleCommutant_mem_groupPUSFVectors`,
  `unitSmulRep_doubleCommutant_mem_groupPUSFVectors` (with companion `Q₈`, $p = 4$ counterexample
  in `Papers.arxiv_2305_01499.PauliCounterexample`).
- Problems 2.18 & 2.19 (lines 568--584):
  `mem_groupPUSFVectors_punit_iff`, `commutantVectorOrbit_eq_groupPUSFVectors_punit`,
  `isPathConnected_groupPUSFVectors_punit_complex`,
  `not_isPathConnected_groupPUSFVectors_punit_real`.

## Formalization Notes

- Statement discrepancy in Theorem 2.17 (`\label{DOUBLECOM}`, `GROUP_BANACH.tex`, lines 545--566):
  For non-abelian groups and $p \neq 2$, the proof step on line 556 invokes
  `\ref{COMMUTATIONTHEOREM}` ($\lambda(G)' = \rho(G)''$, $\rho(G)' = \lambda(G)''$) and
  `\ref{JAJTHEOREM}` ($V \in \lambda(G)'' \iff J V J \in \rho(G)''$) to treat an arbitrary
  $U \in \mathbb{I}^*(\pi(G)'')$ as commuting with $\lambda_g|_{\theta_f(\mathcal{X})}$. On the
  full regular representation $\lambda$ on $\ell^p(G)$, it is the $J$-conjugate $J V J$ rather
  than $V$ that lies in $\lambda(G)'$, and on proper subspaces $\theta_f(\mathcal{X})$ an
  irreducible unitary representation of `QuaternionGroup 2` on `EuclideanSpace ℂ (Fin 2)` at
  $p = 4$ has $\pi(Q_8)' = \mathbb{C} I$ and $\mathbb{I}^*(\pi(Q_8)'') = U(2)$, while the
  $\ell^4(Q_8)$ analysis-isometry condition is not $U(2)$-invariant (proved in
  `Papers.arxiv_2305_01499.PauliCounterexample`; see `README.md#formalization-notes`). Here
  we prove the exact valid regimes in `doubleCommutantOrbit_subset_groupPUSFVectors_of_commGroup`,
  `invConj_doubleCommutant_mem_groupPUSFVectors_leftRegular`, and
  `unitSmulRep_doubleCommutant_mem_groupPUSFVectors`.
-/

public noncomputable section

namespace Papers.arxiv_2305_01499

open InnerProductSpace Set Topology
open scoped ENNReal InnerProductSpace lp

/-! ### 1. Commutant Orbits and Single-Commutant Generator Invariance -/

section SingleCommutant

variable {𝕜 G X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Monotonicity of `invertibleIsometriesIn` with respect to inclusion of operator sets. -/
theorem invertibleIsometriesIn_mono {A B : Set (X →L[𝕜] X)} (hAB : A ⊆ B) :
    invertibleIsometriesIn A ⊆ invertibleIsometriesIn B := fun _ hU ↦
  mem_invertibleIsometriesIn_iff.mpr (hAB (mem_invertibleIsometriesIn_iff.mp hU))

/-- Monotonicity of `commutantVectorOrbit` with respect to inclusion of operator sets. -/
theorem commutantVectorOrbit_mono {A B : Set (X →L[𝕜] X)} (hAB : A ⊆ B)
    (f₀ : StrongDual 𝕜 X) (τ₀ : X) :
    commutantVectorOrbit A f₀ τ₀ ⊆ commutantVectorOrbit B f₀ τ₀ := by
  intro q hq
  rcases mem_commutantVectorOrbit_iff.mp hq with ⟨U, hU, rfl⟩
  exact mem_commutantVectorOrbit_iff.mpr ⟨U, invertibleIsometriesIn_mono hAB hU, rfl⟩

/-- Whenever `1 ∈ A`, the base pair `(f₀, τ₀)` belongs to `commutantVectorOrbit A f₀ τ₀`. -/
theorem self_mem_commutantVectorOrbit {A : Set (X →L[𝕜] X)} (h1 : (1 : X →L[𝕜] X) ∈ A)
    (f₀ : StrongDual 𝕜 X) (τ₀ : X) :
    (f₀, τ₀) ∈ commutantVectorOrbit A f₀ τ₀ := by
  refine mem_commutantVectorOrbit_iff.mpr ⟨LinearIsometryEquiv.refl 𝕜 X, ?_, ?_⟩
  · rw [mem_invertibleIsometriesIn_iff]
    exact h1
  · refine Prod.ext ?_ rfl
    ext x
    rfl

private lemma apply_rep_comm_of_mem_centralizer [Group G] {π : G →* (X ≃ₗᵢ[𝕜] X)}
    {U : X ≃ₗᵢ[𝕜] X} (hU : U ∈ invertibleIsometriesIn (Set.centralizer (repRange π)))
    (g : G) (x : X) :
    U (π g x) = π g (U x) := by
  have hmem : U.toLinearIsometry.toContinuousLinearMap ∈ Set.centralizer (repRange π) :=
    mem_invertibleIsometriesIn_iff.mp hU
  have hcomm := hmem (π g).toLinearIsometry.toContinuousLinearMap (mem_repRange_iff.mpr ⟨g, rfl⟩)
  exact (DFunLike.congr_fun hcomm x).symm

private lemma symm_apply_rep_comm_of_mem_centralizer [Group G] {π : G →* (X ≃ₗᵢ[𝕜] X)}
    {U : X ≃ₗᵢ[𝕜] X} (hU : U ∈ invertibleIsometriesIn (Set.centralizer (repRange π)))
    (g : G) (x : X) :
    U.symm (π g x) = π g (U.symm x) := by
  apply U.injective
  rw [U.apply_symm_apply, apply_rep_comm_of_mem_centralizer hU, U.apply_symm_apply]

/-- Pointwise single-commutant invariance: if `(f₀, τ₀)` generates a group-$p$-USF for `π` and
`U` is an invertible linear isometry commuting with `repRange π`, then `(f₀ ∘ U⁻¹, U τ₀)` also
generates a group-$p$-USF for `π`. -/
theorem mem_groupPUSFVectors_of_mem_invertibleIsometriesIn_centralizer [Group G]
    {π : G →* (X ≃ₗᵢ[𝕜] X)} {f₀ : StrongDual 𝕜 X} {τ₀ : X}
    (h : (f₀, τ₀) ∈ groupPUSFVectors 𝕜 p π)
    {U : X ≃ₗᵢ[𝕜] X} (hU : U ∈ invertibleIsometriesIn (Set.centralizer (repRange π))) :
    (f₀.comp U.symm.toLinearIsometry.toContinuousLinearMap, U τ₀) ∈ groupPUSFVectors 𝕜 p π := by
  rcases isPUSF_iff.mp (isGroupPUSFWith_iff.mp (mem_groupPUSFVectors_iff.mp h)) with
    ⟨husf, hana, hsyn⟩
  rcases hasAnalysisIsometry_iff.mp hana with ⟨θf, hθf⟩
  rcases hasBoundedSynthesis_iff.mp hsyn with ⟨θτ, hθτ⟩
  have husf' := isUnconditionalSchauderFrameOn_iff.mp husf
  rw [mem_groupPUSFVectors_iff, isGroupPUSFWith_iff, isPUSF_iff]
  refine ⟨isUnconditionalSchauderFrameOn_iff.mpr ?_, hasAnalysisIsometry_iff.mpr ?_,
    hasBoundedSynthesis_iff.mpr ?_⟩
  · intro x
    have hsum := U.toLinearIsometry.toContinuousLinearMap.hasSum (husf' (U.symm x))
    rw [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      U.apply_symm_apply] at hsum
    refine hsum.congr_fun fun g ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, map_smul,
      apply_rep_comm_of_mem_centralizer hU g τ₀,
      symm_apply_rep_comm_of_mem_centralizer hU g⁻¹ x]
  · refine ⟨θf.comp U.symm.toLinearIsometry, fun x g ↦ ?_⟩
    change θf (U.symm x) g = f₀ (U.symm (π g⁻¹ x))
    rw [hθf (U.symm x) g]
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry,
      symm_apply_rep_comm_of_mem_centralizer hU g⁻¹ x]
  · refine ⟨U.toLinearIsometry.toContinuousLinearMap.comp θτ, fun a ↦ ?_⟩
    have hsum := U.toLinearIsometry.toContinuousLinearMap.hasSum (hθτ a)
    refine hsum.congr_fun fun g ↦ ?_
    simp only [LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, map_smul,
      apply_rep_comm_of_mem_centralizer hU g τ₀]

/-- Single-commutant generator theorem: if `(f₀, τ₀)` generates a group-$p$-USF for `π`, then the
entire single-commutant isometric orbit `f₀[II*(π(G)')⁻¹, II*(π(G)')]τ₀` is contained in
`groupPUSFVectors 𝕜 p π`. -/
theorem commutantVectorOrbit_subset_groupPUSFVectors [Group G]
    {π : G →* (X ≃ₗᵢ[𝕜] X)} {f₀ : StrongDual 𝕜 X} {τ₀ : X}
    (h : (f₀, τ₀) ∈ groupPUSFVectors 𝕜 p π) :
    commutantVectorOrbit (Set.centralizer (repRange π)) f₀ τ₀ ⊆ groupPUSFVectors 𝕜 p π := by
  intro q hq
  rcases mem_commutantVectorOrbit_iff.mp hq with ⟨U, hU, rfl⟩
  exact mem_groupPUSFVectors_of_mem_invertibleIsometriesIn_centralizer h hU

end SingleCommutant

/-! ### 2. Sharp Double-Commutant Generator Theorems -/

section DoubleCommutantRepairs

variable {𝕜 G X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For a commutative group `G`, the image `repRange π` of any representation `π` is contained in
its own centralizer. -/
theorem repRange_subset_centralizer_of_commGroup [CommGroup G] (π : G →* (X ≃ₗᵢ[𝕜] X)) :
    repRange π ⊆ Set.centralizer (repRange π) := by
  intro T hT S hS
  rcases mem_repRange_iff.mp hT with ⟨g₁, rfl⟩
  rcases mem_repRange_iff.mp hS with ⟨g₂, rfl⟩
  ext x
  change (π g₂ * π g₁) x = (π g₁ * π g₂) x
  rw [← map_mul, ← map_mul, mul_comm]

/-- For a commutative group `G`, the double commutant `(repRange π)''` is contained in the single
commutant `(repRange π)'`. -/
theorem doubleCentralizer_repRange_subset_centralizer_of_commGroup [CommGroup G]
    (π : G →* (X ≃ₗᵢ[𝕜] X)) :
    Set.centralizer (Set.centralizer (repRange π)) ⊆ Set.centralizer (repRange π) :=
  Set.centralizer_subset (repRange_subset_centralizer_of_commGroup π)

/-- Double-commutant generator invariance for abelian groups: when `G` is commutative and
`(f₀, τ₀)` generates a group-$p$-USF for `π`, the entire double-commutant isometric orbit
`f₀[II*(π(G)'')⁻¹, II*(π(G)'')]τ₀` is contained in `groupPUSFVectors 𝕜 p π`. -/
theorem doubleCommutantOrbit_subset_groupPUSFVectors_of_commGroup [CommGroup G]
    {π : G →* (X ≃ₗᵢ[𝕜] X)} {f₀ : StrongDual 𝕜 X} {τ₀ : X}
    (h : (f₀, τ₀) ∈ groupPUSFVectors 𝕜 p π) :
    commutantVectorOrbit (Set.centralizer (Set.centralizer (repRange π))) f₀ τ₀ ⊆
      groupPUSFVectors 𝕜 p π :=
  (commutantVectorOrbit_mono (doubleCentralizer_repRange_subset_centralizer_of_commGroup π)
    f₀ τ₀).trans (commutantVectorOrbit_subset_groupPUSFVectors h)

/-- Identification of `repRange (leftRegularRep 𝕜 G p)` with `leftRegularRange 𝕜 G p`. -/
@[simp, grind =]
theorem repRange_leftRegularRep_eq [Group G] :
    repRange (leftRegularRep 𝕜 G p) = leftRegularRange 𝕜 G p := by
  ext T
  simp only [mem_repRange_iff, mem_leftRegularRange_iff, leftRegularCLM_def]

/-- Identification of `repRange (rightRegularRep 𝕜 G p)` with `rightRegularRange 𝕜 G p`. -/
@[simp, grind =]
theorem repRange_rightRegularRep_eq [Group G] :
    repRange (rightRegularRep 𝕜 G p) = rightRegularRange 𝕜 G p := by
  ext T
  simp only [mem_repRange_iff, mem_rightRegularRange_iff, rightRegularCLM_def]

/-- For any group `G` and `1 ≤ p < ∞`, conjugating any invertible linear isometry `V` in the
double commutant `λ(G)''` by the coordinate-inversion involution `J = invEquiv 𝕜 G p` produces an
invertible linear isometry `J V J` in the single commutant `λ(G)'`. -/
theorem invConj_mem_invertibleIsometriesIn_centralizer_leftRegular [Group G] (hp : p ≠ ⊤)
    {V : lp (fun _ : G ↦ 𝕜) p ≃ₗᵢ[𝕜] lp (fun _ : G ↦ 𝕜) p}
    (hV : V ∈ invertibleIsometriesIn
      (Set.centralizer (Set.centralizer (repRange (leftRegularRep 𝕜 G p))))) :
    ((invEquiv 𝕜 G p).trans (V.trans (invEquiv 𝕜 G p))) ∈
      invertibleIsometriesIn (Set.centralizer (repRange (leftRegularRep 𝕜 G p))) := by
  rw [mem_invertibleIsometriesIn_iff, repRange_leftRegularRep_eq,
    centralizer_leftRegularRange_eq_doubleCentralizer_rightRegularRange 𝕜 G p hp,
    ← mem_rightDoubleCentralizer_iff]
  have hVB : V.toLinearIsometry.toContinuousLinearMap ∈ leftDoubleCentralizer 𝕜 G p := by
    rw [mem_leftDoubleCentralizer_iff, ← repRange_leftRegularRep_eq]
    exact mem_invertibleIsometriesIn_iff.mp hV
  let B : leftDoubleCentralizer 𝕜 G p := ⟨V.toLinearIsometry.toContinuousLinearMap, hVB⟩
  have hclm : ((invEquiv 𝕜 G p).trans
      (V.trans (invEquiv 𝕜 G p))).toLinearIsometry.toContinuousLinearMap =
      ((invConjAlgEquiv 𝕜 G p hp).symm B :
        lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p) := by
    rw [coe_invConjAlgEquiv_symm]
    ext a g
    change invEquiv 𝕜 G p (V (invEquiv 𝕜 G p a)) g =
      invCLM 𝕜 G p (V (invCLM 𝕜 G p a)) g
    rw [invCLM_def]
    rfl
  rw [hclm]
  exact ((invConjAlgEquiv 𝕜 G p hp).symm B).2

/-- Sharp regular-representation double-commutant generator theorem (`1 ≤ p < ∞`): for any
(possibly non-abelian) group `G`, if `(f₀, τ₀)` generates a group-$p$-USF for `leftRegularRep` and
`V ∈ II*(λ(G)'')`, then the `J`-conjugated pair `(f₀ ∘ (J V J)⁻¹, (J V J) τ₀)` generates a
group-$p$-USF for `leftRegularRep`. -/
theorem invConj_doubleCommutant_mem_groupPUSFVectors_leftRegular [Group G] (hp : p ≠ ⊤)
    {f₀ : StrongDual 𝕜 (lp (fun _ : G ↦ 𝕜) p)} {τ₀ : lp (fun _ : G ↦ 𝕜) p}
    (hf : (f₀, τ₀) ∈ groupPUSFVectors 𝕜 p (leftRegularRep 𝕜 G p))
    {V : lp (fun _ : G ↦ 𝕜) p ≃ₗᵢ[𝕜] lp (fun _ : G ↦ 𝕜) p}
    (hV : V ∈ invertibleIsometriesIn
      (Set.centralizer (Set.centralizer (repRange (leftRegularRep 𝕜 G p))))) :
    (f₀.comp ((invEquiv 𝕜 G p).trans
        (V.trans (invEquiv 𝕜 G p))).symm.toLinearIsometry.toContinuousLinearMap,
      ((invEquiv 𝕜 G p).trans (V.trans (invEquiv 𝕜 G p))) τ₀) ∈
      groupPUSFVectors 𝕜 p (leftRegularRep 𝕜 G p) :=
  mem_groupPUSFVectors_of_mem_invertibleIsometriesIn_centralizer hf
    (invConj_mem_invertibleIsometriesIn_centralizer_leftRegular hp hV)

/-- For every group `G` and `1 ≤ p < ∞`, the identity-coordinate evaluation functional and unit
basis vector `(ζ₁, δ₁)` belong to `groupPUSFVectors 𝕜 p (leftRegularRep 𝕜 G p)`. -/
theorem evalOne_singleOne_mem_groupPUSFVectors_leftRegular [Group G] [DecidableEq G]
    (hp : p ≠ ⊤) :
    (lp.evalCLM 𝕜 (fun _ : G ↦ 𝕜) p 1, lp.single (E := fun _ : G ↦ 𝕜) p (1 : G) (1 : 𝕜)) ∈
      groupPUSFVectors 𝕜 p (leftRegularRep 𝕜 G p) := by
  rw [mem_groupPUSFVectors_iff, isGroupPUSFWith_iff]
  have hstd := isPUSF_lp_standard (𝕜 := 𝕜) (G := G) (p := p) hp
  have hf : (fun g : G ↦ (lp.evalCLM 𝕜 (fun _ : G ↦ 𝕜) p 1).comp
      (leftRegularRep 𝕜 G p g⁻¹).toLinearIsometry.toContinuousLinearMap) =
      fun g : G ↦ lp.evalCLM 𝕜 (fun _ : G ↦ 𝕜) p g := by
    funext g
    ext a
    change leftRegularRep 𝕜 G p g⁻¹ a 1 = a g
    simp only [leftRegularRep_apply, inv_inv, mul_one]
  have hτ : (fun g : G ↦ leftRegularRep 𝕜 G p g
      (lp.single (E := fun _ : G ↦ 𝕜) p (1 : G) (1 : 𝕜))) =
      fun g : G ↦ lp.single (E := fun _ : G ↦ 𝕜) p g (1 : 𝕜) := by
    funext g
    simp
  rwa [hf, hτ]

/-- Every representation operator `π h` (`h : G`) lies in `invertibleIsometriesIn` of the double
commutant `Set.centralizer (Set.centralizer (repRange π))`. -/
theorem rep_mem_invertibleIsometriesIn_doubleCentralizer [Group G]
    (π : G →* (X ≃ₗᵢ[𝕜] X)) (h : G) :
    π h ∈ invertibleIsometriesIn (Set.centralizer (Set.centralizer (repRange π))) :=
  mem_invertibleIsometriesIn_iff.mpr
    (Set.subset_centralizer_centralizer (mem_repRange_iff.mpr ⟨h, rfl⟩))

private lemma rep_symm_apply [Group G] (π : G →* (X ≃ₗᵢ[𝕜] X)) (h : G) (x : X) :
    (π h).symm x = π h⁻¹ x := by
  apply (π h).injective
  rw [(π h).apply_symm_apply]
  change x = (π h * π h⁻¹) x
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

/-- Group-element invariance inside `II*(π(G)'')`: for any (possibly non-abelian) group `G`, if
`(f₀, τ₀)` generates a group-$p$-USF for `π`, then `(f₀ ∘ (π h)⁻¹, π h τ₀)` generates a
group-$p$-USF for `π` for every `h : G`. -/
theorem rep_doubleCommutant_mem_groupPUSFVectors [Group G]
    {π : G →* (X ≃ₗᵢ[𝕜] X)} {f₀ : StrongDual 𝕜 X} {τ₀ : X}
    (hf : (f₀, τ₀) ∈ groupPUSFVectors 𝕜 p π) (h : G) :
    (f₀.comp (π h).symm.toLinearIsometry.toContinuousLinearMap, π h τ₀) ∈
      groupPUSFVectors 𝕜 p π := by
  rcases isPUSF_iff.mp (isGroupPUSFWith_iff.mp (mem_groupPUSFVectors_iff.mp hf)) with
    ⟨husf, hana, hsyn⟩
  rcases hasAnalysisIsometry_iff.mp hana with ⟨θf, hθf⟩
  rcases hasBoundedSynthesis_iff.mp hsyn with ⟨θτ, hθτ⟩
  have husf' := isUnconditionalSchauderFrameOn_iff.mp husf
  have hmul_tau : ∀ g : G, π g (π h τ₀) = π (g * h) τ₀ := fun g ↦ by
    change (π g * π h) τ₀ = π (g * h) τ₀
    rw [← map_mul]
  have hmul_f : ∀ (g : G) (x : X),
      f₀ ((π h).symm (π g⁻¹ x)) = f₀ (π (g * h)⁻¹ x) := fun g x ↦ by
    rw [rep_symm_apply, mul_inv_rev]
    congr 1
    change (π h⁻¹ * π g⁻¹) x = π (h⁻¹ * g⁻¹) x
    rw [← map_mul]
  rw [mem_groupPUSFVectors_iff, isGroupPUSFWith_iff, isPUSF_iff]
  refine ⟨isUnconditionalSchauderFrameOn_iff.mpr ?_, hasAnalysisIsometry_iff.mpr ?_,
    hasBoundedSynthesis_iff.mpr ?_⟩
  · intro x
    have hsum := (Equiv.mulRight h).hasSum_iff.mpr (husf' x)
    refine hsum.congr_fun fun g ↦ ?_
    dsimp only [Function.comp_apply, Equiv.coe_mulRight, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    rw [hmul_f, hmul_tau]
  · refine ⟨(rightRegularEquiv 𝕜 G p h).toLinearIsometry.comp θf, fun x g ↦ ?_⟩
    change rightRegularEquiv 𝕜 G p h (θf x) g = f₀ ((π h).symm (π g⁻¹ x))
    rw [rightRegularEquiv_apply, hθf x (g * h)]
    exact (hmul_f g x).symm
  · refine ⟨θτ.comp (rightRegularCLM 𝕜 G p h⁻¹), fun a ↦ ?_⟩
    have hsum := (Equiv.mulRight h).hasSum_iff.mpr (hθτ (rightRegularCLM 𝕜 G p h⁻¹ a))
    refine hsum.congr_fun fun g ↦ ?_
    dsimp only [Function.comp_apply, Equiv.coe_mulRight]
    rw [rightRegularCLM_apply, mul_inv_cancel_right, hmul_tau]

variable (X) in
/-- Invertible linear isometry `x ↦ c • x` induced by a unit-norm scalar `c : 𝕜` (`‖c‖ = 1`). -/
def unitSmulEquiv {c : 𝕜} (hc : ‖c‖ = 1) : X ≃ₗᵢ[𝕜] X where
  toFun x := c • x
  invFun x := c⁻¹ • x
  left_inv x := inv_smul_smul₀ (by intro h0; rw [h0, norm_zero] at hc; exact zero_ne_one hc) x
  right_inv x := smul_inv_smul₀ (by intro h0; rw [h0, norm_zero] at hc; exact zero_ne_one hc) x
  map_add' x y := smul_add c x y
  map_smul' r x := by rw [RingHom.id_apply, smul_comm]
  norm_map' x := by simp [norm_smul, hc]

/-- Evaluation of `unitSmulEquiv`. -/
@[simp, grind =]
theorem unitSmulEquiv_apply {c : 𝕜} (hc : ‖c‖ = 1) (x : X) :
    unitSmulEquiv X hc x = c • x := by rfl

/-- Evaluation of `(unitSmulEquiv X hc).symm`. -/
@[simp, grind =]
theorem unitSmulEquiv_symm_apply {c : 𝕜} (hc : ‖c‖ = 1) (x : X) :
    (unitSmulEquiv X hc).symm x = c⁻¹ • x := by rfl

/-- Every unit-scalar multiple `c • π h` (`‖c‖ = 1`, `h : G`) belongs to `invertibleIsometriesIn`
of the double commutant `Set.centralizer (Set.centralizer (repRange π))`. -/
theorem unitSmulRep_mem_invertibleIsometriesIn_doubleCentralizer [Group G]
    (π : G →* (X ≃ₗᵢ[𝕜] X)) {c : 𝕜} (hc : ‖c‖ = 1) (h : G) :
    (π h).trans (unitSmulEquiv X hc) ∈
      invertibleIsometriesIn (Set.centralizer (Set.centralizer (repRange π))) := by
  rw [mem_invertibleIsometriesIn_iff]
  intro S hS
  have hSh := hS (π h).toLinearIsometry.toContinuousLinearMap (mem_repRange_iff.mpr ⟨h, rfl⟩)
  ext x
  have hShx : π h (S x) = S (π h x) := DFunLike.congr_fun hSh x
  change S (c • π h x) = c • π h (S x)
  rw [S.map_smul, hShx]

/-- Scaled group-element invariance inside `II*(π(G)'')`: for any group `G`, unit-norm scalar
`‖c‖ = 1`, and `h : G`, `(π h).trans (unitSmulEquiv X hc)` preserves `groupPUSFVectors 𝕜 p π`. -/
theorem unitSmulRep_doubleCommutant_mem_groupPUSFVectors [Group G]
    {π : G →* (X ≃ₗᵢ[𝕜] X)} {f₀ : StrongDual 𝕜 X} {τ₀ : X}
    (hf : (f₀, τ₀) ∈ groupPUSFVectors 𝕜 p π) {c : 𝕜} (hc : ‖c‖ = 1) (h : G) :
    (f₀.comp ((π h).trans (unitSmulEquiv X hc)).symm.toLinearIsometry.toContinuousLinearMap,
      ((π h).trans (unitSmulEquiv X hc)) τ₀) ∈ groupPUSFVectors 𝕜 p π := by
  have hc_cent : unitSmulEquiv X hc ∈ invertibleIsometriesIn (Set.centralizer (repRange π)) := by
    rw [mem_invertibleIsometriesIn_iff]
    intro T _
    ext x
    exact T.map_smul c x
  have hstep := mem_groupPUSFVectors_of_mem_invertibleIsometriesIn_centralizer
    (rep_doubleCommutant_mem_groupPUSFVectors hf h) hc_cent
  have heq :
      ((f₀.comp (π h).symm.toLinearIsometry.toContinuousLinearMap).comp
          (unitSmulEquiv X hc).symm.toLinearIsometry.toContinuousLinearMap,
        unitSmulEquiv X hc (π h τ₀)) =
      (f₀.comp ((π h).trans (unitSmulEquiv X hc)).symm.toLinearIsometry.toContinuousLinearMap,
        ((π h).trans (unitSmulEquiv X hc)) τ₀) := by
    refine Prod.ext ?_ rfl
    ext x
    rfl
  rwa [← heq]

end DoubleCommutantRepairs

/-! ### 3. One-Dimensional Generator Characterization and Path-Connectedness Dichotomy -/

section OneDimensionalStructure

universe u

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Complete characterization of `groupPUSFVectors` for the trivial representation of `PUnit` on
the one-dimensional Banach space `𝕜`: `(f₀, τ₀)` generates a group-$p$-USF if and only if
`‖τ₀‖ = 1` and `f₀` is scalar multiplication by `τ₀⁻¹`. -/
theorem mem_groupPUSFVectors_punit_iff
    {q : StrongDual 𝕜 𝕜 × 𝕜} :
    q ∈ groupPUSFVectors 𝕜 p (1 : PUnit.{u + 1} →* (𝕜 ≃ₗᵢ[𝕜] 𝕜)) ↔
      ‖q.2‖ = 1 ∧ q.1 = (ContinuousLinearMap.id 𝕜 𝕜).smulRight q.2⁻¹ := by
  rcases q with ⟨f₀, τ₀⟩
  dsimp only
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  rw [mem_groupPUSFVectors_iff, isGroupPUSFWith_iff, isPUSF_iff]
  constructor
  · rintro ⟨husf, hana, _⟩
    have hrec1 : HasSum (fun _ : PUnit.{u + 1} ↦ f₀ 1 • τ₀) (1 : 𝕜) := by
      simpa using isUnconditionalSchauderFrameOn_iff.mp husf 1
    have hsum1 : (1 : 𝕜) = f₀ 1 * τ₀ := by
      have hu := hrec1.unique (hasSum_fintype (fun _ : PUnit.{u + 1} ↦ f₀ 1 • τ₀))
      simpa [Finset.univ_unique, smul_eq_mul] using hu
    have hτ_ne : τ₀ ≠ 0 := right_ne_zero_of_mul_eq_one hsum1.symm
    have hf1 : f₀ 1 = τ₀⁻¹ := eq_inv_of_mul_eq_one_left hsum1.symm
    have hfeq : f₀ = (ContinuousLinearMap.id 𝕜 𝕜).smulRight τ₀⁻¹ := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      have hx : x = x • (1 : 𝕜) := by simp
      conv_lhs => rw [hx]
      rw [map_smul, hf1]
      simp [smul_eq_mul]
    rcases hasAnalysisIsometry_iff_memℓp_and_norm.mp hana τ₀ with ⟨hmem, hnorm⟩
    have hsingle :
        (⟨fun g : PUnit.{u + 1} ↦ (f₀.comp
            ((1 : PUnit.{u + 1} →* (𝕜 ≃ₗᵢ[𝕜] 𝕜)) g⁻¹).toLinearIsometry.toContinuousLinearMap) τ₀,
          hmem⟩ : lp (fun _ : PUnit.{u + 1} ↦ 𝕜) p) =
        lp.single p PUnit.unit (1 : 𝕜) := by
      ext v
      rcases v with ⟨⟩
      simp [hfeq, mul_inv_cancel₀ hτ_ne]
    rw [hsingle, lp.norm_single hp0, norm_one] at hnorm
    exact ⟨hnorm.symm, hfeq⟩
  · rintro ⟨hnorm, hfeq⟩
    have hτ_ne : τ₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    refine ⟨isUnconditionalSchauderFrameOn_iff.mpr ?_,
      hasAnalysisIsometry_iff_memℓp_and_norm.mpr ?_, hasBoundedSynthesis_iff.mpr ?_⟩
    · intro x
      let triv : PUnit.{u + 1} →* (𝕜 ≃ₗᵢ[𝕜] 𝕜) := 1
      have hterm : (fun g : PUnit.{u + 1} ↦
          ((f₀.comp (triv g⁻¹).toLinearIsometry.toContinuousLinearMap) x) • (triv g τ₀)) =
          fun _ : PUnit.{u + 1} ↦ x := by
        funext g
        simp only [triv, hfeq, MonoidHom.one_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        change (x * τ₀⁻¹) * τ₀ = x
        rw [mul_assoc, inv_mul_cancel₀ hτ_ne, mul_one]
      rw [hterm]
      have hsum := hasSum_fintype (fun _ : PUnit.{u + 1} ↦ x)
      rwa [Finset.univ_unique, Finset.sum_singleton] at hsum
    · intro x
      have hfun : (fun g : PUnit.{u + 1} ↦
          (f₀.comp
            ((1 : PUnit.{u + 1} →* (𝕜 ≃ₗᵢ[𝕜] 𝕜)) g⁻¹).toLinearIsometry.toContinuousLinearMap) x) =
          (lp.single p PUnit.unit (x * τ₀⁻¹) : lp (fun _ : PUnit.{u + 1} ↦ 𝕜) p) := by
        funext v
        rcases v with ⟨⟩
        simp [hfeq]
      have hmem : Memℓp (fun g : PUnit.{u + 1} ↦
          (f₀.comp
            ((1 : PUnit.{u + 1} →* (𝕜 ≃ₗᵢ[𝕜] 𝕜)) g⁻¹).toLinearIsometry.toContinuousLinearMap) x)
          p := by
        rw [hfun]
        exact lp.memℓp _
      refine ⟨hmem, ?_⟩
      have hsingle :
          (⟨fun g : PUnit.{u + 1} ↦ (f₀.comp
              ((1 : PUnit.{u + 1} →* (𝕜 ≃ₗᵢ[𝕜] 𝕜)) g⁻¹).toLinearIsometry.toContinuousLinearMap) x,
            hmem⟩ : lp (fun _ : PUnit.{u + 1} ↦ 𝕜) p) =
          lp.single p PUnit.unit (x * τ₀⁻¹) :=
        Subtype.ext hfun
      rw [hsingle, lp.norm_single hp0, norm_mul, norm_inv, hnorm, inv_one, mul_one]
    · refine ⟨(lp.evalCLM 𝕜 (fun _ : PUnit.{u + 1} ↦ 𝕜) p PUnit.unit).smulRight τ₀, fun a ↦ ?_⟩
      have hsum := hasSum_fintype
        (fun g : PUnit.{u + 1} ↦ a g • (1 : PUnit.{u + 1} →* (𝕜 ≃ₗᵢ[𝕜] 𝕜)) g τ₀)
      rw [Finset.univ_unique, Finset.sum_singleton] at hsum
      exact hsum

/-- Exact equality of both the single-commutant orbit and the double-commutant orbit with
`groupPUSFVectors 𝕜 p 1` for the trivial representation of `PUnit` on `𝕜`. -/
theorem commutantVectorOrbit_eq_groupPUSFVectors_punit
    {f₀ : StrongDual 𝕜 𝕜} {τ₀ : 𝕜}
    (hf : (f₀, τ₀) ∈ groupPUSFVectors 𝕜 p (1 : PUnit.{u + 1} →* (𝕜 ≃ₗᵢ[𝕜] 𝕜))) :
    commutantVectorOrbit
        (Set.centralizer (repRange (1 : PUnit.{u + 1} →* (𝕜 ≃ₗᵢ[𝕜] 𝕜)))) f₀ τ₀ =
      groupPUSFVectors 𝕜 p (1 : PUnit.{u + 1} →* (𝕜 ≃ₗᵢ[𝕜] 𝕜)) ∧
    commutantVectorOrbit
        (Set.centralizer (Set.centralizer (repRange (1 : PUnit.{u + 1} →* (𝕜 ≃ₗᵢ[𝕜] 𝕜))))) f₀ τ₀ =
      groupPUSFVectors 𝕜 p (1 : PUnit.{u + 1} →* (𝕜 ≃ₗᵢ[𝕜] 𝕜)) := by
  rcases (mem_groupPUSFVectors_punit_iff (p := p)).mp hf with ⟨hτ₀_norm, hf₀_eq⟩
  dsimp only at hτ₀_norm hf₀_eq
  have hτ₀_ne : τ₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hτ₀_norm; exact zero_ne_one hτ₀_norm
  have hsub_dc : groupPUSFVectors 𝕜 p (1 : PUnit.{u + 1} →* (𝕜 ≃ₗᵢ[𝕜] 𝕜)) ⊆
      commutantVectorOrbit
        (Set.centralizer (Set.centralizer (repRange (1 : PUnit.{u + 1} →* (𝕜 ≃ₗᵢ[𝕜] 𝕜)))))
        f₀ τ₀ := by
    rintro ⟨f₁, τ₁⟩ h₁
    rcases (mem_groupPUSFVectors_punit_iff (p := p)).mp h₁ with ⟨hτ₁_norm, hf₁_eq⟩
    dsimp only at hτ₁_norm hf₁_eq
    have hc_norm : ‖τ₁ * τ₀⁻¹‖ = 1 := by
      rw [norm_mul, norm_inv, hτ₁_norm, hτ₀_norm, inv_one, mul_one]
    let U := unitSmulEquiv 𝕜 hc_norm
    have hU_dc : U ∈ invertibleIsometriesIn
        (Set.centralizer (Set.centralizer (repRange (1 : PUnit.{u + 1} →* (𝕜 ≃ₗᵢ[𝕜] 𝕜))))) := by
      rw [mem_invertibleIsometriesIn_iff]
      intro S _
      refine ContinuousLinearMap.ext fun x ↦ ?_
      change S ((τ₁ * τ₀⁻¹) • x) = (τ₁ * τ₀⁻¹) • S x
      exact S.map_smul (τ₁ * τ₀⁻¹) x
    refine mem_commutantVectorOrbit_iff.mpr ⟨U, hU_dc, Prod.ext ?_ ?_⟩
    · refine ContinuousLinearMap.ext fun x ↦ ?_
      rw [hf₁_eq, hf₀_eq]
      change x * τ₁⁻¹ = ((τ₁ * τ₀⁻¹)⁻¹ * x) * τ₀⁻¹
      rw [mul_inv_rev, inv_inv]
      have hcancel : τ₀ * τ₀⁻¹ = 1 := mul_inv_cancel₀ hτ₀_ne
      calc x * τ₁⁻¹ = x * τ₁⁻¹ * 1 := (mul_one _).symm
        _ = x * τ₁⁻¹ * (τ₀ * τ₀⁻¹) := by rw [hcancel]
        _ = (τ₀ * τ₁⁻¹ * x) * τ₀⁻¹ := by ring
    · dsimp only
      change τ₁ = (τ₁ * τ₀⁻¹) * τ₀
      rw [mul_assoc, inv_mul_cancel₀ hτ₀_ne, mul_one]
  have hdc_le_sc :
      commutantVectorOrbit
        (Set.centralizer (Set.centralizer (repRange (1 : PUnit.{u + 1} →* (𝕜 ≃ₗᵢ[𝕜] 𝕜)))))
        f₀ τ₀ ⊆
      commutantVectorOrbit
        (Set.centralizer (repRange (1 : PUnit.{u + 1} →* (𝕜 ≃ₗᵢ[𝕜] 𝕜)))) f₀ τ₀ :=
    commutantVectorOrbit_mono
      (doubleCentralizer_repRange_subset_centralizer_of_commGroup
        (1 : PUnit.{u + 1} →* (𝕜 ≃ₗᵢ[𝕜] 𝕜))) f₀ τ₀
  have hsc_le :
      commutantVectorOrbit
        (Set.centralizer (repRange (1 : PUnit.{u + 1} →* (𝕜 ≃ₗᵢ[𝕜] 𝕜)))) f₀ τ₀ ⊆
      groupPUSFVectors 𝕜 p (1 : PUnit.{u + 1} →* (𝕜 ≃ₗᵢ[𝕜] 𝕜)) :=
    commutantVectorOrbit_subset_groupPUSFVectors hf
  exact ⟨Set.Subset.antisymm hsc_le (hsub_dc.trans hdc_le_sc),
    Set.Subset.antisymm (hdc_le_sc.trans hsc_le) hsub_dc⟩

/-- Over `ℂ`, the generator set `groupPUSFVectors ℂ p 1` for the trivial representation of `PUnit`
on `ℂ` is path-connected in the norm topology. -/
theorem isPathConnected_groupPUSFVectors_punit_complex :
    IsPathConnected (groupPUSFVectors ℂ p (1 : PUnit.{u + 1} →* (ℂ ≃ₗᵢ[ℂ] ℂ))) := by
  let γ : ℝ → StrongDual ℂ ℂ × ℂ := fun θ ↦
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (Complex.exp (-(θ : ℂ) * Complex.I)),
      Complex.exp ((θ : ℂ) * Complex.I))
  have hcont_exp1 : Continuous (fun θ : ℝ ↦ Complex.exp (-(θ : ℂ) * Complex.I)) := by fun_prop
  have hcont_exp2 : Continuous (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
  have hcont_γ : Continuous γ := by
    refine Continuous.prodMk ?_ hcont_exp2
    have hsmul : (fun θ : ℝ ↦
        (ContinuousLinearMap.id ℂ ℂ).smulRight (Complex.exp (-(θ : ℂ) * Complex.I))) =
        fun θ : ℝ ↦ Complex.exp (-(θ : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ := by
      funext θ
      refine ContinuousLinearMap.ext fun z ↦ ?_
      simp [mul_comm]
    rw [hsmul]
    exact hcont_exp1.smul continuous_const
  have himg : γ '' Set.univ = groupPUSFVectors ℂ p (1 : PUnit.{u + 1} →* (ℂ ≃ₗᵢ[ℂ] ℂ)) := by
    ext q
    simp only [Set.mem_image, Set.mem_univ, true_and, mem_groupPUSFVectors_punit_iff]
    constructor
    · rintro ⟨θ, rfl⟩
      refine ⟨Complex.norm_exp_ofReal_mul_I θ, ?_⟩
      dsimp [γ]
      rw [← Complex.exp_neg, neg_mul]
    · rintro ⟨hnorm, hfeq⟩
      have hexp : Complex.exp ((Complex.arg q.2 : ℂ) * Complex.I) = q.2 := by
        have h := Complex.norm_mul_exp_arg_mul_I q.2
        rwa [hnorm, Complex.ofReal_one, one_mul] at h
      have hinv : Complex.exp (-(Complex.arg q.2 : ℂ) * Complex.I) = q.2⁻¹ := by
        rw [neg_mul, Complex.exp_neg, hexp]
      refine ⟨Complex.arg q.2, Prod.ext ?_ hexp⟩
      dsimp [γ]
      rw [hfeq, hinv]
  rw [← himg]
  exact isPathConnected_univ.image hcont_γ

/-- Over `ℝ`, the generator set `groupPUSFVectors ℝ p 1` for the trivial representation of `PUnit`
on `ℝ` is not path-connected in the norm topology. -/
theorem not_isPathConnected_groupPUSFVectors_punit_real :
    ¬ IsPathConnected (groupPUSFVectors ℝ p (1 : PUnit.{u + 1} →* (ℝ ≃ₗᵢ[ℝ] ℝ))) := by
  intro hconn
  have hm1 : ((ContinuousLinearMap.id ℝ ℝ).smulRight (-1 : ℝ)⁻¹, (-1 : ℝ)) ∈
      groupPUSFVectors ℝ p (1 : PUnit.{u + 1} →* (ℝ ≃ₗᵢ[ℝ] ℝ)) :=
    (mem_groupPUSFVectors_punit_iff (p := p)).mpr ⟨by norm_num, rfl⟩
  have hp1 : ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℝ)⁻¹, (1 : ℝ)) ∈
      groupPUSFVectors ℝ p (1 : PUnit.{u + 1} →* (ℝ ≃ₗᵢ[ℝ] ℝ)) :=
    (mem_groupPUSFVectors_punit_iff (p := p)).mpr ⟨by norm_num, rfl⟩
  have hivt : Set.Icc (-1 : ℝ) 1 ⊆
      Prod.snd '' groupPUSFVectors ℝ p (1 : PUnit.{u + 1} →* (ℝ ≃ₗᵢ[ℝ] ℝ)) :=
    hconn.isConnected.isPreconnected.intermediate_value hm1 hp1 continuous_snd.continuousOn
  have h0_mem : (0 : ℝ) ∈
      Prod.snd '' groupPUSFVectors ℝ p (1 : PUnit.{u + 1} →* (ℝ ≃ₗᵢ[ℝ] ℝ)) :=
    hivt ⟨by norm_num, by norm_num⟩
  rcases h0_mem with ⟨q, hq, hq0⟩
  have hnorm := ((mem_groupPUSFVectors_punit_iff (p := p)).mp hq).1
  rw [hq0, norm_zero] at hnorm
  exact zero_ne_one hnorm

end OneDimensionalStructure

end Papers.arxiv_2305_01499

end
