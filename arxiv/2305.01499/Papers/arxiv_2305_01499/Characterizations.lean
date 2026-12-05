module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Group-Frames for Banach
   Spaces", arXiv:2305.01499 (v1), https://arxiv.org/abs/2305.01499. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01499.Defs
public import Papers.arxiv_2305_01499.RegularRep

/-!
# Characterizations of Group-$p$-USFs for Banach Spaces

Characterizations of group-$p$-unconditional Schauder frames (group-$p$-USFs) for Banach spaces
via subrepresentations of the $p$-left regular representation, group-matrices, left-translation
invariance of cross-evaluations, commutation of the Gramian with the $p$-left regular
representation, and series expansions of the Gramian in the $p$-right regular representation,
proved under standard Lean axioms.

## Main declarations

- Regular representations on discrete groups and standard $\ell^p(G)$ group-$p$-USFs:
  `isInvertibleIsometricRep_leftRegularRep`, `isInvertibleIsometricRep_rightRegularRep`,
  `isGroupPUSFWith_lp_standard`, `isGroupPUSF_lp_standard`.
- Invariance of the analysis range and subrepresentation equivalence:
  `IsPUSF.leftRegularRep_analysisOp_of_eq`, `IsPUSF.synthesisOp_leftRegularCLM_of_eq`,
  `IsPUSF.analysisEquivRange`, `IsGroupPUSF.leftRegularRep_mem_range_analysisOp`,
  `IsGroupPUSF.image_leftRegularRep_range_analysisOp_subset`,
  `IsGroupPUSFWith.leftRegularRep_mem_range_analysisOp`,
  `IsGroupPUSFWith.areIsometricallyEquivReps_restrictLeftRegular`,
  `areIsometricallyEquivReps_restrictLeftRegular_of_exists_isGroupPUSFWith`.
- Candidate representation operator, algebraic characterization, and group-matrix equivalence:
  `IsPUSF.frameRepCLM`, `IsPUSF.leftRegularCLM_comp_gramianOp_of_leftInvariant`,
  `IsPUSF.frameRep`, `IsPUSF.frameRep_tau_one`, `IsPUSF.comp_frameRep_inv`,
  `IsPUSF.exists_rep_iff_leftInvariant`, `IsPUSF.isGroupPUSF_iff_leftInvariant`,
  `IsGroupPUSF.isGroupMatrix`, `IsPUSF.isGroupPUSF_iff_isGroupMatrix`,
  `IsPUSF.isGroupPUSF_iff_isGroupMatrix_gramianOp`.
- Commutation of the Gramian with the $p$-left regular representation and expansion in the
  $p$-right regular representation:
  `IsGroupPUSF.leftRegularCLM_comp_gramianOp`,
  `IsPUSF.gramianOp_hasSum_rightRegular_apply_of_rep`,
  `IsPUSF.exists_rep_iff_gramianOp_hasSum_rightRegular_apply`,
  `IsPUSF.exists_rep_iff_exists_hasSum_rightRegular_apply`,
  `IsPUSF.exists_rep_iff_gramianOp_single_hasSum_rightRegular`,
  `IsPUSF.exists_rep_iff_exists_single_hasSum_rightRegular`,
  `IsPUSF.exists_rep_iff_gramianOp_hasSum_rightRegular_of_finite`,
  `IsPUSF.exists_rep_iff_gramianOp_eq_sum_rightRegular`.
- Non-vacuity witness on a non-abelian group:
  `groupPUSF_permFin3_witness`.

## Source correspondence

From `GROUP_BANACH.tex` (arXiv:2305.01499v1):

- Section 2 (`GROUP_BANACH.tex`, lines 169--179):
  `isInvertibleIsometricRep_leftRegularRep`, `isInvertibleIsometricRep_rightRegularRep`.
- `\label{SUBLEMMA}`:
  `IsGroupPUSF.leftRegularRep_mem_range_analysisOp`,
  `IsGroupPUSF.image_leftRegularRep_range_analysisOp_subset`,
  `IsGroupPUSFWith.leftRegularRep_mem_range_analysisOp`.
- `\label{LEFTREGULAR}`:
  `IsGroupPUSFWith.areIsometricallyEquivReps_restrictLeftRegular`,
  `areIsometricallyEquivReps_restrictLeftRegular_of_exists_isGroupPUSFWith`.
- `\label{GMTHEOREM}` and `\label{GROUPEQUATION}`:
  `IsGroupPUSF.isGroupMatrix`, `IsPUSF.isGroupPUSF_iff_isGroupMatrix`,
  `IsPUSF.isGroupPUSF_iff_isGroupMatrix_gramianOp`.
- `\label{IFFGROUP}`, and
  `\label{INBETWEEN}`:
  `IsPUSF.frameRepCLM`, `IsPUSF.leftRegularCLM_comp_gramianOp_of_leftInvariant`,
  `IsPUSF.frameRep`, `IsPUSF.frameRep_tau_one`, `IsPUSF.comp_frameRep_inv`,
  `IsPUSF.exists_rep_iff_leftInvariant`, `IsPUSF.isGroupPUSF_iff_leftInvariant`.
- `\label{LEFTREGULARCOMMUTES}`:
  `IsGroupPUSF.leftRegularCLM_comp_gramianOp`, `IsGroupPUSF.leftRegularCLM_gramianOp`.
- `\label{GRAMIFFGROUP}`, and `\label{GRAMREP}`:
  `IsPUSF.gramianOp_hasSum_rightRegular_apply_of_rep`,
  `IsPUSF.exists_rep_iff_gramianOp_hasSum_rightRegular_apply`,
  `IsPUSF.exists_rep_iff_exists_hasSum_rightRegular_apply`,
  `IsPUSF.exists_rep_iff_gramianOp_single_hasSum_rightRegular`,
  `IsPUSF.exists_rep_iff_exists_single_hasSum_rightRegular`,
  `IsPUSF.exists_rep_iff_gramianOp_hasSum_rightRegular_of_finite`,
  `IsPUSF.exists_rep_iff_gramianOp_eq_sum_rightRegular`.
-/

public noncomputable section

namespace Papers.arxiv_2305_01499

open Set
open scoped ENNReal lp

/-! ### Discrete continuity and standard group-$p$-USFs on $\ell^p(G)$ -/

private lemma evalCLM_apply {𝕜 G : Type*} [NontriviallyNormedField 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (g : G) (a : lp (fun _ : G ↦ 𝕜) p) :
    lp.evalCLM 𝕜 (fun _ : G ↦ 𝕜) p g a = a g := rfl

section DiscreteRegularReps

variable (𝕜 G : Type*) (p : ℝ≥0∞) [NontriviallyNormedField 𝕜]

/-- On any discrete group `G`, the $p$-left regular representation `leftRegularRep 𝕜 G p` is a
strongly continuous invertible isometric representation on `ℓᵖ(G, 𝕜)`. -/
theorem isInvertibleIsometricRep_leftRegularRep [TopologicalSpace G] [DiscreteTopology G]
    [Group G] [Fact (1 ≤ p)] :
    IsInvertibleIsometricRep 𝕜 G (lp (fun _ : G ↦ 𝕜) p) (leftRegularRep 𝕜 G p) :=
  isInvertibleIsometricRep_of_discreteTopology (leftRegularRep 𝕜 G p)

/-- On any discrete group `G`, the $p$-right regular representation `rightRegularRep 𝕜 G p` is a
strongly continuous invertible isometric representation on `ℓᵖ(G, 𝕜)`. -/
theorem isInvertibleIsometricRep_rightRegularRep [TopologicalSpace G] [DiscreteTopology G]
    [Group G] [Fact (1 ≤ p)] :
    IsInvertibleIsometricRep 𝕜 G (lp (fun _ : G ↦ 𝕜) p) (rightRegularRep 𝕜 G p) :=
  isInvertibleIsometricRep_of_discreteTopology (rightRegularRep 𝕜 G p)

variable {𝕜 G p}

/-- For `1 ≤ p < ∞`, the coordinate functional at `1 : G` and the standard basis vector at `1 : G`
generate the standard $p$-USF on `ℓᵖ(G, 𝕜)` under `leftRegularRep 𝕜 G p`. -/
theorem isGroupPUSFWith_lp_standard [Group G] [DecidableEq G] [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    IsGroupPUSFWith 𝕜 p (leftRegularRep 𝕜 G p) (lp.evalCLM 𝕜 (fun _ : G ↦ 𝕜) p 1)
      (lp.single (E := fun _ : G ↦ 𝕜) p 1 (1 : 𝕜)) := by
  rw [isGroupPUSFWith_iff]
  have hf :
      (fun g : G ↦ (lp.evalCLM 𝕜 (fun _ : G ↦ 𝕜) p 1).comp
          (leftRegularRep 𝕜 G p g⁻¹).toLinearIsometry.toContinuousLinearMap) =
        fun g : G ↦ lp.evalCLM 𝕜 (fun _ : G ↦ 𝕜) p g := by
    funext g
    ext a
    change leftRegularRep 𝕜 G p g⁻¹ a 1 = a g
    rw [leftRegularRep_apply, inv_inv, mul_one]
  have hτ :
      (fun g : G ↦ leftRegularRep 𝕜 G p g (lp.single (E := fun _ : G ↦ 𝕜) p 1 (1 : 𝕜))) =
        fun g : G ↦ lp.single (E := fun _ : G ↦ 𝕜) p g (1 : 𝕜) := by
    funext g
    rw [leftRegularRep_single, mul_one]
  rw [hf, hτ]
  exact isPUSF_lp_standard hp

/-- For `1 ≤ p < ∞`, the standard coordinate functionals and standard basis vectors form a
group-$p$-USF on `ℓᵖ(G, 𝕜)`. -/
theorem isGroupPUSF_lp_standard [Group G] [DecidableEq G] [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    IsGroupPUSF 𝕜 p (fun g : G ↦ lp.evalCLM 𝕜 (fun _ : G ↦ 𝕜) p g)
      (fun g : G ↦ lp.single (E := fun _ : G ↦ 𝕜) p g (1 : 𝕜)) := by
  rw [isGroupPUSF_iff]
  refine ⟨isPUSF_lp_standard hp, leftRegularRep 𝕜 G p, lp.evalCLM 𝕜 (fun _ : G ↦ 𝕜) p 1,
    lp.single (E := fun _ : G ↦ 𝕜) p 1 (1 : 𝕜), ?_, ?_⟩
  · intro g
    ext a
    change a g = leftRegularRep 𝕜 G p g⁻¹ a 1
    rw [leftRegularRep_apply, inv_inv, mul_one]
  · intro g
    rw [leftRegularRep_single, mul_one]

end DiscreteRegularReps

/-! ### Invariance of the analysis range and subrepresentation equivalence -/

section Subrepresentation

variable {𝕜 G X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma analysisOp_synthesisOp {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (a : lp (fun _ : G ↦ 𝕜) p) :
    hf.analysisOp (hf.synthesisOp a) = hf.gramianOp a := by
  rw [hf.gramianOp_def]
  rfl

/-- Underlying $p$-USF of a group-$p$-USF. -/
theorem IsGroupPUSF.isPUSF [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hG : IsGroupPUSF 𝕜 p f τ) : IsPUSF 𝕜 p f τ :=
  (isGroupPUSF_iff.mp hG).1

/-- Underlying $p$-USF of a generator pair satisfying `IsGroupPUSFWith`. -/
theorem IsGroupPUSFWith.isPUSF [Group G] {π : G →* (X ≃ₗᵢ[𝕜] X)} {f₀ : StrongDual 𝕜 X}
    {τ₀ : X} (h : IsGroupPUSFWith 𝕜 p π f₀ τ₀) :
    IsPUSF 𝕜 p (fun g ↦ f₀.comp (π g⁻¹).toLinearIsometry.toContinuousLinearMap)
      (fun g ↦ π g τ₀) :=
  isGroupPUSFWith_iff.mp h

/-- Reformulation of `IsGroupPUSF` eliminating the auxiliary generator pair `(f₀, τ₀)` in favor
of `(f 1, τ 1)`. -/
theorem isGroupPUSF_iff_exists_rep [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X} :
    IsGroupPUSF 𝕜 p f τ ↔
      IsPUSF 𝕜 p f τ ∧
        ∃ π : G →* (X ≃ₗᵢ[𝕜] X),
          (∀ g, τ g = π g (τ 1)) ∧
          (∀ g, f g = (f 1).comp (π g⁻¹).toLinearIsometry.toContinuousLinearMap) := by
  rw [isGroupPUSF_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨π, f₀, τ₀, hfgen, hτgen⟩
    have hτ1 : τ 1 = τ₀ := by
      rw [hτgen 1, map_one]
      rfl
    have hf1 : f 1 = f₀ := by
      ext x
      rw [hfgen 1, inv_one, map_one]
      rfl
    exact ⟨π, fun g ↦ by rw [hτ1, hτgen g], fun g ↦ by rw [hf1, hfgen g]⟩
  · rintro ⟨π, hτ, hfgen⟩
    exact ⟨π, f 1, τ 1, hfgen, hτ⟩

/-- If `f g = f₀ ∘ π g⁻¹` for all `g : G`, then the analysis operator `hf.analysisOp` intertwines
`π` with the $p$-left regular representation `leftRegularRep 𝕜 G p`. -/
theorem IsPUSF.leftRegularRep_analysisOp_of_eq [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) {π : G →* (X ≃ₗᵢ[𝕜] X)} {f₀ : StrongDual 𝕜 X}
    (hfgen : ∀ g, f g = f₀.comp (π g⁻¹).toLinearIsometry.toContinuousLinearMap)
    (g : G) (x : X) :
    leftRegularRep 𝕜 G p g (hf.analysisOp x) = hf.analysisOp (π g x) := by
  ext u
  rw [leftRegularRep_apply, hf.analysisOp_apply, hf.analysisOp_apply, hfgen (g⁻¹ * u), hfgen u]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, mul_inv_rev, inv_inv, map_mul]
  rfl

/-- Continuous linear map form of `IsPUSF.leftRegularRep_analysisOp_of_eq`. -/
theorem IsPUSF.leftRegularCLM_analysisOp_of_eq [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) {π : G →* (X ≃ₗᵢ[𝕜] X)} {f₀ : StrongDual 𝕜 X}
    (hfgen : ∀ g, f g = f₀.comp (π g⁻¹).toLinearIsometry.toContinuousLinearMap)
    (g : G) (x : X) :
    leftRegularCLM 𝕜 G p g (hf.analysisOp x) = hf.analysisOp (π g x) := by
  rw [leftRegularCLM_def]
  exact hf.leftRegularRep_analysisOp_of_eq hfgen g x

/-- If `τ g = π g τ₀` for all `g : G`, then the synthesis operator `hf.synthesisOp` intertwines
`leftRegularCLM 𝕜 G p` with `π`. -/
theorem IsPUSF.synthesisOp_leftRegularCLM_of_eq [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) {π : G →* (X ≃ₗᵢ[𝕜] X)} {τ₀ : X}
    (hτgen : ∀ g, τ g = π g τ₀) (g : G) (a : lp (fun _ : G ↦ 𝕜) p) :
    hf.synthesisOp (leftRegularCLM 𝕜 G p g a) = π g (hf.synthesisOp a) := by
  have h1 := hf.synthesisOp_hasSum (leftRegularCLM 𝕜 G p g a)
  have h1' : HasSum (fun h : G ↦ a h • τ (g * h))
      (hf.synthesisOp (leftRegularCLM 𝕜 G p g a)) := by
    have hre := (Equiv.mulLeft g).hasSum_iff.mpr h1
    refine hre.congr_fun fun h ↦ ?_
    change a h • τ (g * h) = leftRegularCLM 𝕜 G p g a (g * h) • τ (g * h)
    rw [leftRegularCLM_apply, inv_mul_cancel_left]
  have h2 := ((π g).toLinearIsometry.toContinuousLinearMap).hasSum (hf.synthesisOp_hasSum a)
  have h2' : HasSum (fun h : G ↦ a h • τ (g * h)) (π g (hf.synthesisOp a)) := by
    refine h2.congr_fun fun h ↦ ?_
    simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      map_smul, hτgen, map_mul]
    rfl
  exact h1'.unique h2'

/-- Canonical linear isometric equivalence `X ≃ₗᵢ[𝕜] LinearMap.range hf.analysisOp.toLinearMap`
induced by the isometric analysis operator `hf.analysisOp` with explicit inverse
`hf.synthesisOp`. -/
def IsPUSF.analysisEquivRange {f : G → StrongDual 𝕜 X} {τ : G → X} (hf : IsPUSF 𝕜 p f τ) :
    X ≃ₗᵢ[𝕜] LinearMap.range hf.analysisOp.toLinearMap where
  toFun x := ⟨hf.analysisOp x, ⟨x, rfl⟩⟩
  invFun y := hf.synthesisOp y.1
  left_inv x := hf.synthesisOp_analysisOp x
  right_inv y := by
    rcases y with ⟨_, x, rfl⟩
    apply Subtype.ext
    change hf.analysisOp (hf.synthesisOp (hf.analysisOp x)) = hf.analysisOp x
    rw [analysisOp_synthesisOp, hf.gramianOp_analysisOp]
  map_add' x y := Subtype.ext (hf.analysisOp.map_add x y)
  map_smul' c x := Subtype.ext (hf.analysisOp.map_smul c x)
  norm_map' x := hf.analysisOp.norm_map x

/-- Coercion of `hf.analysisEquivRange x` to `ℓᵖ(G, 𝕜)`. -/
@[simp, grind =]
theorem IsPUSF.coe_analysisEquivRange {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (x : X) :
    ((hf.analysisEquivRange x : LinearMap.range hf.analysisOp.toLinearMap) :
      lp (fun _ : G ↦ 𝕜) p) = hf.analysisOp x := by rfl

/-- Evaluation of `hf.analysisEquivRange.symm` via the synthesis operator. -/
@[simp, grind =]
theorem IsPUSF.analysisEquivRange_symm_apply {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (y : LinearMap.range hf.analysisOp.toLinearMap) :
    hf.analysisEquivRange.symm y = hf.synthesisOp (y : lp (fun _ : G ↦ 𝕜) p) := by rfl

/-- For any group-$p$-USF `(f, τ)`, the submodule range of its analysis operator is invariant
under the $p$-left regular representation `leftRegularRep 𝕜 G p`. -/
theorem IsGroupPUSF.leftRegularRep_mem_range_analysisOp [Group G] {f : G → StrongDual 𝕜 X}
    {τ : G → X} (hG : IsGroupPUSF 𝕜 p f τ) (g : G) {y : lp (fun _ : G ↦ 𝕜) p}
    (hy : y ∈ LinearMap.range hG.isPUSF.analysisOp.toLinearMap) :
    leftRegularRep 𝕜 G p g y ∈ LinearMap.range hG.isPUSF.analysisOp.toLinearMap := by
  rcases isGroupPUSF_iff.mp hG with ⟨hf, π, f₀, _, hfgen, _⟩
  rcases hy with ⟨x, rfl⟩
  exact ⟨π g x, (hf.leftRegularRep_analysisOp_of_eq hfgen g x).symm⟩

/-- Set-image form of the invariance of the range of the analysis operator of a group-$p$-USF
under `leftRegularRep 𝕜 G p`: `λ_g (θ_f(X)) ⊆ θ_f(X)`. -/
theorem IsGroupPUSF.image_leftRegularRep_range_analysisOp_subset [Group G]
    {f : G → StrongDual 𝕜 X} {τ : G → X} (hG : IsGroupPUSF 𝕜 p f τ) (g : G) :
    (leftRegularRep 𝕜 G p g) '' Set.range hG.isPUSF.analysisOp ⊆
      Set.range hG.isPUSF.analysisOp := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  rcases isGroupPUSF_iff.mp hG with ⟨hf, π, f₀, _, hfgen, _⟩
  exact ⟨π g x, (hf.leftRegularRep_analysisOp_of_eq hfgen g x).symm⟩

/-- Intertwining of `h.isPUSF.analysisOp` with `leftRegularRep 𝕜 G p` for a generator pair
satisfying `IsGroupPUSFWith 𝕜 p π f₀ τ₀`. -/
theorem IsGroupPUSFWith.leftRegularRep_analysisOp [Group G] {π : G →* (X ≃ₗᵢ[𝕜] X)}
    {f₀ : StrongDual 𝕜 X} {τ₀ : X} (h : IsGroupPUSFWith 𝕜 p π f₀ τ₀) (g : G) (x : X) :
    leftRegularRep 𝕜 G p g (h.isPUSF.analysisOp x) = h.isPUSF.analysisOp (π g x) :=
  h.isPUSF.leftRegularRep_analysisOp_of_eq (fun _ ↦ rfl) g x

/-- Invariance of the range of `h.isPUSF.analysisOp` under `leftRegularRep 𝕜 G p` for
`h : IsGroupPUSFWith 𝕜 p π f₀ τ₀`. -/
theorem IsGroupPUSFWith.leftRegularRep_mem_range_analysisOp [Group G] {π : G →* (X ≃ₗᵢ[𝕜] X)}
    {f₀ : StrongDual 𝕜 X} {τ₀ : X} (h : IsGroupPUSFWith 𝕜 p π f₀ τ₀) (g : G)
    {y : lp (fun _ : G ↦ 𝕜) p}
    (hy : y ∈ LinearMap.range h.isPUSF.analysisOp.toLinearMap) :
    leftRegularRep 𝕜 G p g y ∈ LinearMap.range h.isPUSF.analysisOp.toLinearMap := by
  rcases hy with ⟨x, rfl⟩
  exact ⟨π g x, (h.leftRegularRep_analysisOp g x).symm⟩

/-- Every group-$p$-USF representation `π` is invertibly isometrically equivalent, via the
analysis operator onto its range, to the restriction of the $p$-left regular representation
`leftRegularRep 𝕜 G p` to the range of the analysis operator. -/
theorem IsGroupPUSFWith.areIsometricallyEquivReps_restrictLeftRegular [Group G]
    {π : G →* (X ≃ₗᵢ[𝕜] X)} {f₀ : StrongDual 𝕜 X} {τ₀ : X}
    (h : IsGroupPUSFWith 𝕜 p π f₀ τ₀) :
    AreIsometricallyEquivReps π
      (restrictRep (leftRegularRep 𝕜 G p)
        (LinearMap.range h.isPUSF.analysisOp.toLinearMap)
        h.leftRegularRep_mem_range_analysisOp) := by
  rw [areIsometricallyEquivReps_iff]
  refine ⟨h.isPUSF.analysisEquivRange, fun g x ↦ ?_⟩
  apply Subtype.ext
  rw [restrictRep_apply, h.isPUSF.coe_analysisEquivRange, h.isPUSF.coe_analysisEquivRange,
    h.leftRegularRep_analysisOp]

/-- Existential subrepresentation form: if `π` admits a functional-vector pair generating a
group-$p$-USF on `X`, then `π` is invertibly isometrically equivalent to a subrepresentation of
`leftRegularRep 𝕜 G p`. -/
theorem areIsometricallyEquivReps_restrictLeftRegular_of_exists_isGroupPUSFWith [Group G]
    {π : G →* (X ≃ₗᵢ[𝕜] X)}
    (h : ∃ (f₀ : StrongDual 𝕜 X) (τ₀ : X), IsGroupPUSFWith 𝕜 p π f₀ τ₀) :
    ∃ (M : Submodule 𝕜 (lp (fun _ : G ↦ 𝕜) p))
      (hM : ∀ g, ∀ y ∈ M, leftRegularRep 𝕜 G p g y ∈ M),
      AreIsometricallyEquivReps π (restrictRep (leftRegularRep 𝕜 G p) M hM) := by
  rcases h with ⟨f₀, τ₀, h₀⟩
  exact ⟨LinearMap.range h₀.isPUSF.analysisOp.toLinearMap,
    h₀.leftRegularRep_mem_range_analysisOp,
    h₀.areIsometricallyEquivReps_restrictLeftRegular⟩

end Subrepresentation

/-! ### Algebraic and group-matrix characterizations of group-$p$-USFs -/

section AlgebraicAndGroupMatrixCharacterizations

variable {𝕜 G X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Candidate representation operator `π_g := θ_τ ∘ λ_g ∘ θ_f : X →L[𝕜] X` associated to a
$p$-USF `(f, τ)`. -/
def IsPUSF.frameRepCLM [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (g : G) : X →L[𝕜] X :=
  hf.synthesisOp.comp ((leftRegularCLM 𝕜 G p g).comp hf.analysisOp.toContinuousLinearMap)

/-- Definitional equation for `IsPUSF.frameRepCLM`. -/
theorem IsPUSF.frameRepCLM_def [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (g : G) :
    hf.frameRepCLM g =
      hf.synthesisOp.comp
        ((leftRegularCLM 𝕜 G p g).comp hf.analysisOp.toContinuousLinearMap) := by rfl

/-- Evaluation of `hf.frameRepCLM g` on `x : X`. -/
@[simp, grind =]
theorem IsPUSF.frameRepCLM_apply [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (g : G) (x : X) :
    hf.frameRepCLM g x = hf.synthesisOp (leftRegularCLM 𝕜 G p g (hf.analysisOp x)) := by rfl

/-- Unconditional series expansion `HasSum (fun h ↦ f h x • τ (g * h)) (hf.frameRepCLM g x)` of
the candidate operator `π_g x = ∑_{h ∈ G} f_h(x) τ_{gh}`. -/
theorem IsPUSF.frameRepCLM_hasSum [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (g : G) (x : X) :
    HasSum (fun h ↦ f h x • τ (g * h)) (hf.frameRepCLM g x) := by
  have hsum := hf.synthesisOp_hasSum (leftRegularCLM 𝕜 G p g (hf.analysisOp x))
  have hre := (Equiv.mulLeft g).hasSum_iff.mpr hsum
  refine hre.congr_fun fun h ↦ ?_
  change f h x • τ (g * h) = leftRegularCLM 𝕜 G p g (hf.analysisOp x) (g * h) • τ (g * h)
  rw [leftRegularCLM_apply, inv_mul_cancel_left, hf.analysisOp_apply]

/-- Unconditional series expansion `HasSum (fun h ↦ f (g * h) x • τ h) (hf.frameRepCLM g⁻¹ x)`
of the candidate inverse operator `Δ_g x = ∑_{h ∈ G} f_{gh}(x) τ_h`. -/
theorem IsPUSF.frameRepCLM_inv_hasSum [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (g : G) (x : X) :
    HasSum (fun h ↦ f (g * h) x • τ h) (hf.frameRepCLM g⁻¹ x) := by
  have hsum := hf.synthesisOp_hasSum (leftRegularCLM 𝕜 G p g⁻¹ (hf.analysisOp x))
  refine hsum.congr_fun fun h ↦ ?_
  simp only [leftRegularCLM_apply, inv_inv, hf.analysisOp_apply]

/-- Uniqueness of the representation: any representation `π` satisfying `f g = f₀ ∘ π g⁻¹` for a
$p$-USF `(f, τ)` agrees pointwise with `hf.frameRepCLM`. -/
theorem IsPUSF.eq_frameRepCLM_of_eq [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) {π : G →* (X ≃ₗᵢ[𝕜] X)} {f₀ : StrongDual 𝕜 X}
    (hfgen : ∀ g, f g = f₀.comp (π g⁻¹).toLinearIsometry.toContinuousLinearMap)
    (g : G) (x : X) :
    π g x = hf.frameRepCLM g x := by
  rw [hf.frameRepCLM_apply, hf.leftRegularCLM_analysisOp_of_eq hfgen g x,
    hf.synthesisOp_analysisOp]

/-- If `1 ≤ p < ∞` and `f (u * g) (τ (u * h)) = f g (τ h)` for all `u, g, h : G`, then every
$p$-left regular operator `leftRegularCLM 𝕜 G p g` commutes with the Gramian `hf.gramianOp`. -/
theorem IsPUSF.leftRegularCLM_comp_gramianOp_of_leftInvariant [Group G]
    {f : G → StrongDual 𝕜 X} {τ : G → X} (hf : IsPUSF 𝕜 p f τ) (hp : p ≠ ⊤)
    (hinv : ∀ u g h : G, f (u * g) (τ (u * h)) = f g (τ h)) (g : G) :
    (leftRegularCLM 𝕜 G p g).comp hf.gramianOp =
      hf.gramianOp.comp (leftRegularCLM 𝕜 G p g) := by
  classical
  have hsingle : ∀ h : G,
      leftRegularCLM 𝕜 G p g (hf.gramianOp (lp.single (E := fun _ : G ↦ 𝕜) p h (1 : 𝕜))) =
        hf.gramianOp (leftRegularCLM 𝕜 G p g (lp.single (E := fun _ : G ↦ 𝕜) p h (1 : 𝕜))) := by
    intro h
    ext w
    rw [leftRegularCLM_apply, hf.gramianOp_apply_single, leftRegularCLM_single,
      hf.gramianOp_apply_single]
    have hw := hinv g (g⁻¹ * w) h
    rw [mul_inv_cancel_left] at hw
    exact hw.symm
  refine lp.ext_continuousLinearMap hp fun h ↦ ?_
  refine ContinuousLinearMap.ext fun c ↦ ?_
  change leftRegularCLM 𝕜 G p g (hf.gramianOp (lp.single (E := fun _ : G ↦ 𝕜) p h c)) =
    hf.gramianOp (leftRegularCLM 𝕜 G p g (lp.single (E := fun _ : G ↦ 𝕜) p h c))
  have hc : lp.single (E := fun _ : G ↦ 𝕜) p h c =
      c • lp.single (E := fun _ : G ↦ 𝕜) p h (1 : 𝕜) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [hc, map_smul, map_smul, map_smul, map_smul, hsingle h]

private lemma frameRepCLM_analysisOp [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (hp : p ≠ ⊤)
    (hinv : ∀ u g h : G, f (u * g) (τ (u * h)) = f g (τ h)) (g : G) (x : X) :
    hf.analysisOp (hf.frameRepCLM g x) = leftRegularCLM 𝕜 G p g (hf.analysisOp x) := by
  have hcomm := DFunLike.congr_fun
    (hf.leftRegularCLM_comp_gramianOp_of_leftInvariant hp hinv g) (hf.analysisOp x)
  simp only [ContinuousLinearMap.comp_apply, hf.gramianOp_analysisOp] at hcomm
  rw [hf.frameRepCLM_apply, analysisOp_synthesisOp, ← hcomm]

private lemma frameRepCLM_one_apply [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (x : X) :
    hf.frameRepCLM 1 x = x := by
  rw [hf.frameRepCLM_apply, leftRegularCLM_one, one_apply_eq_self, hf.synthesisOp_analysisOp]

private lemma frameRepCLM_mul_apply [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (hp : p ≠ ⊤)
    (hinv : ∀ u g h : G, f (u * g) (τ (u * h)) = f g (τ h)) (g h : G) (x : X) :
    hf.frameRepCLM g (hf.frameRepCLM h x) = hf.frameRepCLM (g * h) x := by
  rw [hf.frameRepCLM_apply, frameRepCLM_analysisOp hf hp hinv h x]
  change hf.synthesisOp
      ((leftRegularCLM 𝕜 G p g * leftRegularCLM 𝕜 G p h) (hf.analysisOp x)) =
    hf.frameRepCLM (g * h) x
  rw [leftRegularCLM_mul, ← hf.frameRepCLM_apply]

private lemma frameRepCLM_norm [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (hp : p ≠ ⊤)
    (hinv : ∀ u g h : G, f (u * g) (τ (u * h)) = f g (τ h)) (g : G) (x : X) :
    ‖hf.frameRepCLM g x‖ = ‖x‖ := by
  rw [← hf.analysisOp.norm_map (hf.frameRepCLM g x), frameRepCLM_analysisOp hf hp hinv g x,
    leftRegularCLM_def, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, (leftRegularRep 𝕜 G p g).norm_map,
    hf.analysisOp.norm_map]

/-- Canonical invertible isometric representation `π : G →* (X ≃ₗᵢ[𝕜] X)` constructed via
`π_g = θ_τ ∘ λ_g ∘ θ_f` from a $p$-USF (`1 ≤ p < ∞`) satisfying left-translation invariance
`f (u * g) (τ (u * h)) = f g (τ h)`. -/
def IsPUSF.frameRep [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (hp : p ≠ ⊤)
    (hinv : ∀ u g h : G, f (u * g) (τ (u * h)) = f g (τ h)) :
    G →* (X ≃ₗᵢ[𝕜] X) where
  toFun g :=
    { toFun := hf.frameRepCLM g
      invFun := hf.frameRepCLM g⁻¹
      left_inv := fun x ↦ by
        rw [frameRepCLM_mul_apply hf hp hinv g⁻¹ g x, inv_mul_cancel, frameRepCLM_one_apply]
      right_inv := fun x ↦ by
        rw [frameRepCLM_mul_apply hf hp hinv g g⁻¹ x, mul_inv_cancel, frameRepCLM_one_apply]
      map_add' := (hf.frameRepCLM g).map_add
      map_smul' := (hf.frameRepCLM g).map_smul
      norm_map' := frameRepCLM_norm hf hp hinv g }
  map_one' := by
    ext x
    exact frameRepCLM_one_apply hf x
  map_mul' g h := by
    ext x
    exact (frameRepCLM_mul_apply hf hp hinv g h x).symm

/-- Action of `hf.frameRep hp hinv g` on `x : X` equals `hf.frameRepCLM g x`. -/
@[simp, grind =]
theorem IsPUSF.frameRep_apply [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (hp : p ≠ ⊤)
    (hinv : ∀ u g h : G, f (u * g) (τ (u * h)) = f g (τ h)) (g : G) (x : X) :
    hf.frameRep hp hinv g x = hf.frameRepCLM g x := by rfl

/-- Action of `(hf.frameRep hp hinv g).symm` on `x : X` equals `hf.frameRepCLM g⁻¹ x`. -/
@[simp, grind =]
theorem IsPUSF.frameRep_symm_apply [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (hp : p ≠ ⊤)
    (hinv : ∀ u g h : G, f (u * g) (τ (u * h)) = f g (τ h)) (g : G) (x : X) :
    (hf.frameRep hp hinv g).symm x = hf.frameRepCLM g⁻¹ x := by rfl

/-- Vector generator identity `π_g τ_1 = τ_g` for `hf.frameRep`. -/
theorem IsPUSF.frameRep_tau_one [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (hp : p ≠ ⊤)
    (hinv : ∀ u g h : G, f (u * g) (τ (u * h)) = f g (τ h)) (g : G) :
    hf.frameRep hp hinv g (τ 1) = τ g := by
  classical
  have hcomm := DFunLike.congr_fun
    (hf.leftRegularCLM_comp_gramianOp_of_leftInvariant hp hinv g)
    (lp.single (E := fun _ : G ↦ 𝕜) p 1 (1 : 𝕜))
  simp only [ContinuousLinearMap.comp_apply, leftRegularCLM_single, mul_one] at hcomm
  rw [hf.frameRep_apply, hf.frameRepCLM_apply, ← hf.synthesisOp_single_one 1,
    analysisOp_synthesisOp, hcomm, hf.gramianOp_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, hf.synthesisOp_analysisOp,
    hf.synthesisOp_single_one]

/-- Functional generator identity `f_1 ∘ π_{g⁻¹} = f_g` for `hf.frameRep`. -/
theorem IsPUSF.comp_frameRep_inv [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (hp : p ≠ ⊤)
    (hinv : ∀ u g h : G, f (u * g) (τ (u * h)) = f g (τ h)) (g : G) :
    (f 1).comp (hf.frameRep hp hinv g⁻¹).toLinearIsometry.toContinuousLinearMap = f g := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, hf.frameRep_apply]
  rw [← hf.analysisOp_apply (hf.frameRepCLM g⁻¹ x) 1,
    frameRepCLM_analysisOp hf hp hinv g⁻¹ x, leftRegularCLM_apply, inv_inv, mul_one,
    hf.analysisOp_apply]

/-- Every group-$p$-USF satisfies left-translation invariance `f (u * g) (τ (u * h)) = f g (τ h)`
for all `u, g, h : G`. -/
theorem IsGroupPUSF.leftInvariant [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hG : IsGroupPUSF 𝕜 p f τ) (u g h : G) :
    f (u * g) (τ (u * h)) = f g (τ h) := by
  rcases isGroupPUSF_iff.mp hG with ⟨_, π, f₀, τ₀, hfgen, hτgen⟩
  rw [hfgen (u * g), hτgen (u * h), hfgen g, hτgen h]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  congr 1
  change (π (u * g)⁻¹ * π (u * h)) τ₀ = (π g⁻¹ * π h) τ₀
  rw [← map_mul, ← map_mul, mul_inv_rev, mul_assoc, ← mul_assoc u⁻¹, inv_mul_cancel, one_mul]

/-- Algebraic characterization of group-$p$-USFs (`1 ≤ p < ∞`): a $p$-USF `(f, τ)` admits an
invertible isometric representation `π : G →* (X ≃ₗᵢ[𝕜] X)` with `τ g = π g (τ 1)` and
`f g = f 1 ∘ π g⁻¹` for all `g : G` if and only if `f (u * g) (τ (u * h)) = f g (τ h)` for all
`u, g, h : G`. -/
theorem IsPUSF.exists_rep_iff_leftInvariant [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (hp : p ≠ ⊤) :
    (∃ π : G →* (X ≃ₗᵢ[𝕜] X),
        (∀ g, τ g = π g (τ 1)) ∧
        (∀ g, f g = (f 1).comp (π g⁻¹).toLinearIsometry.toContinuousLinearMap)) ↔
      ∀ u g h : G, f (u * g) (τ (u * h)) = f g (τ h) := by
  constructor
  · intro hrep
    have hG : IsGroupPUSF 𝕜 p f τ := isGroupPUSF_iff_exists_rep.mpr ⟨hf, hrep⟩
    exact hG.leftInvariant
  · intro hinv
    exact ⟨hf.frameRep hp hinv, fun g ↦ (hf.frameRep_tau_one hp hinv g).symm,
      fun g ↦ (hf.comp_frameRep_inv hp hinv g).symm⟩

/-- Equivalent predicate form of `IsPUSF.exists_rep_iff_leftInvariant`: for `1 ≤ p < ∞`, a $p$-USF
`(f, τ)` is a group-$p$-USF if and only if `f (u * g) (τ (u * h)) = f g (τ h)` for all
`u, g, h : G`. -/
theorem IsPUSF.isGroupPUSF_iff_leftInvariant [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (hp : p ≠ ⊤) :
    IsGroupPUSF 𝕜 p f τ ↔ ∀ u g h : G, f (u * g) (τ (u * h)) = f g (τ h) := by
  rw [isGroupPUSF_iff_exists_rep, and_iff_right hf]
  exact hf.exists_rep_iff_leftInvariant hp

/-- The cross-evaluation matrix `(g, h) ↦ f g (τ h)` of any group-$p$-USF is a group-matrix. -/
theorem IsGroupPUSF.isGroupMatrix [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hG : IsGroupPUSF 𝕜 p f τ) :
    IsGroupMatrix (fun g h ↦ f g (τ h)) :=
  isGroupMatrix_iff_leftInvariant.mpr hG.leftInvariant

/-- Group-matrix characterization of group-$p$-USFs (`1 ≤ p < ∞`): a $p$-USF `(f, τ)` is a
group-$p$-USF if and only if its Gramian matrix `(g, h) ↦ f g (τ h)` is a group-matrix. -/
theorem IsPUSF.isGroupPUSF_iff_isGroupMatrix [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (hp : p ≠ ⊤) :
    IsGroupPUSF 𝕜 p f τ ↔ IsGroupMatrix (fun g h ↦ f g (τ h)) := by
  rw [hf.isGroupPUSF_iff_leftInvariant hp, isGroupMatrix_iff_leftInvariant]

/-- Standard-basis Gramian entry form of `IsPUSF.isGroupPUSF_iff_isGroupMatrix` (`1 ≤ p < ∞`): a
$p$-USF `(f, τ)` is a group-$p$-USF if and only if
`(g, h) ↦ hf.gramianOp (lp.single p h 1) g` is a group-matrix. -/
theorem IsPUSF.isGroupPUSF_iff_isGroupMatrix_gramianOp [Group G] [DecidableEq G]
    {f : G → StrongDual 𝕜 X} {τ : G → X} (hf : IsPUSF 𝕜 p f τ) (hp : p ≠ ⊤) :
    IsGroupPUSF 𝕜 p f τ ↔
      IsGroupMatrix
        (fun g h ↦ hf.gramianOp (lp.single (E := fun _ : G ↦ 𝕜) p h (1 : 𝕜)) g) := by
  simp only [hf.gramianOp_apply_single]
  exact hf.isGroupPUSF_iff_isGroupMatrix hp

/-- For any group-$p$-USF `(f, τ)`, every $p$-left regular operator `leftRegularCLM 𝕜 G p g`
commutes with the Gramian operator `hG.isPUSF.gramianOp`: `λ_g ∘ θ_f ∘ θ_τ = θ_f ∘ θ_τ ∘ λ_g`. -/
theorem IsGroupPUSF.leftRegularCLM_comp_gramianOp [Group G] {f : G → StrongDual 𝕜 X}
    {τ : G → X} (hG : IsGroupPUSF 𝕜 p f τ) (g : G) :
    (leftRegularCLM 𝕜 G p g).comp hG.isPUSF.gramianOp =
      hG.isPUSF.gramianOp.comp (leftRegularCLM 𝕜 G p g) := by
  rcases isGroupPUSF_iff.mp hG with ⟨hf, π, f₀, τ₀, hfgen, hτgen⟩
  refine ContinuousLinearMap.ext fun a ↦ ?_
  change leftRegularCLM 𝕜 G p g (hf.gramianOp a) =
    hf.gramianOp (leftRegularCLM 𝕜 G p g a)
  rw [hf.gramianOp_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, hf.leftRegularCLM_analysisOp_of_eq hfgen,
    ← hf.synthesisOp_leftRegularCLM_of_eq hτgen, analysisOp_synthesisOp, ← hf.gramianOp_def]

/-- Pointwise evaluation of `IsGroupPUSF.leftRegularCLM_comp_gramianOp`. -/
theorem IsGroupPUSF.leftRegularCLM_gramianOp [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hG : IsGroupPUSF 𝕜 p f τ) (g : G) (a : lp (fun _ : G ↦ 𝕜) p) :
    leftRegularCLM 𝕜 G p g (hG.isPUSF.gramianOp a) =
      hG.isPUSF.gramianOp (leftRegularCLM 𝕜 G p g a) :=
  DFunLike.congr_fun (hG.leftRegularCLM_comp_gramianOp g) a

end AlgebraicAndGroupMatrixCharacterizations

/-! ### Right-regular series expansion of the Gramian -/

section RightRegularGramianCharacterization

variable {𝕜 G X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Coordinatewise expansion of the Gramian `hf.gramianOp` in terms of the $p$-right regular
representation with coefficient function `η g = f 1 (π g (τ 1))` when `(f, τ)` is generated by
`π`. -/
theorem IsPUSF.gramianOp_hasSum_rightRegular_apply_of_rep [Group G] {f : G → StrongDual 𝕜 X}
    {τ : G → X} (hf : IsPUSF 𝕜 p f τ) {π : G →* (X ≃ₗᵢ[𝕜] X)}
    (hτ : ∀ g, τ g = π g (τ 1))
    (hfgen : ∀ g, f g = (f 1).comp (π g⁻¹).toLinearIsometry.toContinuousLinearMap)
    (a : lp (fun _ : G ↦ 𝕜) p) (u : G) :
    HasSum (fun g ↦ f 1 (π g (τ 1)) * rightRegularCLM 𝕜 G p g a u) (hf.gramianOp a u) := by
  have hG : IsGroupPUSF 𝕜 p f τ := isGroupPUSF_iff_exists_rep.mpr ⟨hf, π, hτ, hfgen⟩
  have hinv := hG.leftInvariant
  have hsum : HasSum (fun h ↦ (f u) (a h • τ h)) ((f u) (hf.synthesisOp a)) :=
    (f u).hasSum (hf.synthesisOp_hasSum a)
  have hval : (f u) (hf.synthesisOp a) = hf.gramianOp a u := by
    rw [hf.gramianOp_def, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, hf.analysisOp_apply]
  rw [hval] at hsum
  have hre := (Equiv.mulLeft u).hasSum_iff.mpr hsum
  refine hre.congr_fun fun g ↦ ?_
  change f 1 (π g (τ 1)) * rightRegularCLM 𝕜 G p g a u = (f u) (a (u * g) • τ (u * g))
  have hu : f u (τ (u * g)) = f 1 (τ g) := by
    simpa only [mul_one] using hinv u 1 g
  rw [map_smul, smul_eq_mul, rightRegularCLM_apply, ← hτ g, hu, mul_comm]

private lemma leftInvariant_of_exists_single_coord_hasSum [Group G] [DecidableEq G]
    {f : G → StrongDual 𝕜 X} {τ : G → X} (hf : IsPUSF 𝕜 p f τ) {η : G → 𝕜}
    (hη : ∀ x y : G, HasSum
      (fun v ↦ η v * rightRegularCLM 𝕜 G p v (lp.single (E := fun _ : G ↦ 𝕜) p y (1 : 𝕜)) x)
      (hf.gramianOp (lp.single (E := fun _ : G ↦ 𝕜) p y (1 : 𝕜)) x)) :
    ∀ u g h : G, f (u * g) (τ (u * h)) = f g (τ h) := by
  have hentry : ∀ x y : G, f x (τ y) = η (x⁻¹ * y) := by
    intro x y
    have h1 := hη x y
    rw [hf.gramianOp_apply_single] at h1
    have h2' : HasSum
        (fun v : G ↦ η v * rightRegularCLM 𝕜 G p v
          (lp.single (E := fun _ : G ↦ 𝕜) p y (1 : 𝕜)) x)
        (η (x⁻¹ * y)) := by
      refine (hasSum_ite_eq (x⁻¹ * y) (η (x⁻¹ * y))).congr_fun fun v ↦ ?_
      rw [rightRegularCLM_apply, lp.single_apply, Pi.single_apply]
      by_cases hv : v = x⁻¹ * y
      · subst hv; simp [mul_inv_cancel_left]
      · have hne : x * v ≠ y := fun hxv ↦ hv (eq_inv_mul_of_mul_eq hxv)
        simp [hv, hne]
    exact h1.unique h2'
  intro u g h
  rw [hentry (u * g) (u * h), hentry g h, mul_inv_rev, mul_assoc, ← mul_assoc u⁻¹,
    inv_mul_cancel, one_mul]

private lemma leftInvariant_of_exists_hasSum_rightRegular_apply [Group G]
    {f : G → StrongDual 𝕜 X} {τ : G → X} (hf : IsPUSF 𝕜 p f τ) {η : G → 𝕜}
    (hη : ∀ (a : lp (fun _ : G ↦ 𝕜) p) (w : G),
      HasSum (fun v ↦ η v * rightRegularCLM 𝕜 G p v a w) (hf.gramianOp a w)) :
    ∀ u g h : G, f (u * g) (τ (u * h)) = f g (τ h) := by
  classical
  exact leftInvariant_of_exists_single_coord_hasSum hf
    fun x y ↦ hη (lp.single (E := fun _ : G ↦ 𝕜) p y (1 : 𝕜)) x

/-- Characterization of group-$p$-USFs (`1 ≤ p < ∞`) via coordinatewise expansion of the Gramian
`hf.gramianOp` in the $p$-right regular representation with coefficients `η g = f 1 (τ g)`. -/
theorem IsPUSF.exists_rep_iff_gramianOp_hasSum_rightRegular_apply [Group G]
    {f : G → StrongDual 𝕜 X} {τ : G → X} (hf : IsPUSF 𝕜 p f τ) (hp : p ≠ ⊤) :
    (∃ π : G →* (X ≃ₗᵢ[𝕜] X),
        (∀ g, τ g = π g (τ 1)) ∧
        (∀ g, f g = (f 1).comp (π g⁻¹).toLinearIsometry.toContinuousLinearMap)) ↔
      ∀ (a : lp (fun _ : G ↦ 𝕜) p) (u : G),
        HasSum (fun g ↦ f 1 (τ g) * rightRegularCLM 𝕜 G p g a u) (hf.gramianOp a u) := by
  constructor
  · rintro ⟨π, hτ, hfgen⟩ a u
    have h := hf.gramianOp_hasSum_rightRegular_apply_of_rep hτ hfgen a u
    simpa only [← hτ] using h
  · intro hsum
    rw [hf.exists_rep_iff_leftInvariant hp]
    exact leftInvariant_of_exists_hasSum_rightRegular_apply hf hsum

/-- Existential-coefficient variant of
`IsPUSF.exists_rep_iff_gramianOp_hasSum_rightRegular_apply` (`1 ≤ p < ∞`). -/
theorem IsPUSF.exists_rep_iff_exists_hasSum_rightRegular_apply [Group G]
    {f : G → StrongDual 𝕜 X} {τ : G → X} (hf : IsPUSF 𝕜 p f τ) (hp : p ≠ ⊤) :
    (∃ π : G →* (X ≃ₗᵢ[𝕜] X),
        (∀ g, τ g = π g (τ 1)) ∧
        (∀ g, f g = (f 1).comp (π g⁻¹).toLinearIsometry.toContinuousLinearMap)) ↔
      ∃ η : G → 𝕜, ∀ (a : lp (fun _ : G ↦ 𝕜) p) (u : G),
        HasSum (fun g ↦ η g * rightRegularCLM 𝕜 G p g a u) (hf.gramianOp a u) := by
  constructor
  · intro hrep
    exact ⟨fun g ↦ f 1 (τ g),
      (hf.exists_rep_iff_gramianOp_hasSum_rightRegular_apply hp).mp hrep⟩
  · rintro ⟨η, hη⟩
    rw [hf.exists_rep_iff_leftInvariant hp]
    exact leftInvariant_of_exists_hasSum_rightRegular_apply hf hη

private lemma leftInvariant_of_exists_single_hasSum_rightRegular [Group G] [DecidableEq G]
    {f : G → StrongDual 𝕜 X} {τ : G → X} (hf : IsPUSF 𝕜 p f τ) {η : G → 𝕜}
    (hη : ∀ h : G, HasSum
      (fun g ↦ η g •
        rightRegularCLM 𝕜 G p g (lp.single (E := fun _ : G ↦ 𝕜) p h (1 : 𝕜)))
      (hf.gramianOp (lp.single (E := fun _ : G ↦ 𝕜) p h (1 : 𝕜)))) :
    ∀ u g h : G, f (u * g) (τ (u * h)) = f g (τ h) := by
  refine leftInvariant_of_exists_single_coord_hasSum hf (η := η) fun x y ↦ ?_
  have hx := (lp.evalCLM 𝕜 (fun _ : G ↦ 𝕜) p x).hasSum (hη y)
  rw [evalCLM_apply] at hx
  refine hx.congr_fun fun v ↦ ?_
  rw [evalCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

/-- Norm-convergence characterization of group-$p$-USFs (`1 ≤ p < ∞`) on standard basis vectors
`lp.single p h 1` in `ℓᵖ(G, 𝕜)` via `rightRegularCLM 𝕜 G p`. -/
theorem IsPUSF.exists_rep_iff_gramianOp_single_hasSum_rightRegular [Group G] [DecidableEq G]
    {f : G → StrongDual 𝕜 X} {τ : G → X} (hf : IsPUSF 𝕜 p f τ) (hp : p ≠ ⊤) :
    (∃ π : G →* (X ≃ₗᵢ[𝕜] X),
        (∀ g, τ g = π g (τ 1)) ∧
        (∀ g, f g = (f 1).comp (π g⁻¹).toLinearIsometry.toContinuousLinearMap)) ↔
      ∀ h : G, HasSum
        (fun g ↦ f 1 (τ g) •
          rightRegularCLM 𝕜 G p g (lp.single (E := fun _ : G ↦ 𝕜) p h (1 : 𝕜)))
        (hf.gramianOp (lp.single (E := fun _ : G ↦ 𝕜) p h (1 : 𝕜))) := by
  constructor
  · rintro ⟨π, hτ, hfgen⟩ h
    have hG : IsGroupPUSF 𝕜 p f τ := isGroupPUSF_iff_exists_rep.mpr ⟨hf, π, hτ, hfgen⟩
    have hinv := hG.leftInvariant
    have hsingle := lp.hasSum_single hp (hf.analysisOp (τ h))
    have hgram : hf.analysisOp (τ h) =
        hf.gramianOp (lp.single (E := fun _ : G ↦ 𝕜) p h (1 : 𝕜)) := by
      rw [hf.gramianOp_def, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, hf.synthesisOp_single_one]
    rw [← hgram]
    let e : G ≃ G :=
      { toFun := fun g ↦ h * g⁻¹
        invFun := fun u ↦ u⁻¹ * h
        left_inv := fun g ↦ by simp
        right_inv := fun u ↦ by simp }
    have hre := e.hasSum_iff.mpr hsingle
    refine hre.congr_fun fun g ↦ ?_
    change f 1 (τ g) • rightRegularCLM 𝕜 G p g (lp.single (E := fun _ : G ↦ 𝕜) p h (1 : 𝕜)) =
      lp.single (E := fun _ : G ↦ 𝕜) p (h * g⁻¹) (hf.analysisOp (τ h) (h * g⁻¹))
    have hg : f (h * g⁻¹) (τ h) = f 1 (τ g) := by
      have := hinv (h * g⁻¹) 1 g
      simpa [mul_assoc] using this
    rw [hf.analysisOp_apply, rightRegularCLM_single, hg, ← lp.single_smul, smul_eq_mul, mul_one]
  · intro hsum
    rw [hf.exists_rep_iff_leftInvariant hp]
    exact leftInvariant_of_exists_single_hasSum_rightRegular hf hsum

/-- Existential-coefficient norm-convergence characterization on standard basis vectors
`lp.single p h 1` (`1 ≤ p < ∞`). -/
theorem IsPUSF.exists_rep_iff_exists_single_hasSum_rightRegular [Group G] [DecidableEq G]
    {f : G → StrongDual 𝕜 X} {τ : G → X} (hf : IsPUSF 𝕜 p f τ) (hp : p ≠ ⊤) :
    (∃ π : G →* (X ≃ₗᵢ[𝕜] X),
        (∀ g, τ g = π g (τ 1)) ∧
        (∀ g, f g = (f 1).comp (π g⁻¹).toLinearIsometry.toContinuousLinearMap)) ↔
      ∃ η : G → 𝕜, ∀ h : G, HasSum
        (fun g ↦ η g •
          rightRegularCLM 𝕜 G p g (lp.single (E := fun _ : G ↦ 𝕜) p h (1 : 𝕜)))
        (hf.gramianOp (lp.single (E := fun _ : G ↦ 𝕜) p h (1 : 𝕜))) := by
  constructor
  · intro hrep
    exact ⟨fun g ↦ f 1 (τ g),
      (hf.exists_rep_iff_gramianOp_single_hasSum_rightRegular hp).mp hrep⟩
  · rintro ⟨η, hη⟩
    rw [hf.exists_rep_iff_leftInvariant hp]
    exact leftInvariant_of_exists_single_hasSum_rightRegular hf hη

/-- Norm-convergence characterization of group-$p$-USFs (`1 ≤ p < ∞`) on all vectors
`a : ℓᵖ(G, 𝕜)` when `G` is finite. -/
theorem IsPUSF.exists_rep_iff_gramianOp_hasSum_rightRegular_of_finite [Group G] [Finite G]
    {f : G → StrongDual 𝕜 X} {τ : G → X} (hf : IsPUSF 𝕜 p f τ) (hp : p ≠ ⊤) :
    (∃ π : G →* (X ≃ₗᵢ[𝕜] X),
        (∀ g, τ g = π g (τ 1)) ∧
        (∀ g, f g = (f 1).comp (π g⁻¹).toLinearIsometry.toContinuousLinearMap)) ↔
      ∀ a : lp (fun _ : G ↦ 𝕜) p,
        HasSum (fun g ↦ f 1 (τ g) • rightRegularCLM 𝕜 G p g a) (hf.gramianOp a) := by
  cases nonempty_fintype G
  rw [hf.exists_rep_iff_gramianOp_hasSum_rightRegular_apply hp]
  constructor
  · intro hcoord a
    have hfin : HasSum (fun g ↦ f 1 (τ g) • rightRegularCLM 𝕜 G p g a)
        (∑ g : G, f 1 (τ g) • rightRegularCLM 𝕜 G p g a) :=
      hasSum_fintype _
    have heq : (∑ g : G, f 1 (τ g) • rightRegularCLM 𝕜 G p g a) = hf.gramianOp a := by
      ext u
      have hu := (lp.evalCLM 𝕜 (fun _ : G ↦ 𝕜) p u).hasSum hfin
      rw [evalCLM_apply] at hu
      have hu' : HasSum (fun g ↦ f 1 (τ g) * rightRegularCLM 𝕜 G p g a u)
          ((∑ g : G, f 1 (τ g) • rightRegularCLM 𝕜 G p g a) u) := by
        refine hu.congr_fun fun g ↦ ?_
        rw [evalCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      exact hu'.unique (hcoord a u)
    rwa [heq] at hfin
  · intro hnorm a u
    have hu := (lp.evalCLM 𝕜 (fun _ : G ↦ 𝕜) p u).hasSum (hnorm a)
    rw [evalCLM_apply] at hu
    refine hu.congr_fun fun g ↦ ?_
    rw [evalCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

/-- Finite-sum Gramian expansion characterization of group-$p$-USFs (`1 ≤ p < ∞`) on finite
groups `G`: `G_{f, τ} a = ∑_{g ∈ G} f_1(τ_g) ρ_g a` for all `a : ℓᵖ(G, 𝕜)`. -/
theorem IsPUSF.exists_rep_iff_gramianOp_eq_sum_rightRegular [Group G] [Fintype G]
    {f : G → StrongDual 𝕜 X} {τ : G → X} (hf : IsPUSF 𝕜 p f τ) (hp : p ≠ ⊤) :
    (∃ π : G →* (X ≃ₗᵢ[𝕜] X),
        (∀ g, τ g = π g (τ 1)) ∧
        (∀ g, f g = (f 1).comp (π g⁻¹).toLinearIsometry.toContinuousLinearMap)) ↔
      ∀ a : lp (fun _ : G ↦ 𝕜) p,
        hf.gramianOp a = ∑ g : G, f 1 (τ g) • rightRegularCLM 𝕜 G p g a := by
  rw [hf.exists_rep_iff_gramianOp_hasSum_rightRegular_of_finite hp]
  refine forall_congr' fun a ↦ ?_
  constructor
  · intro h
    exact h.unique (hasSum_fintype _)
  · intro h
    rw [h]
    exact hasSum_fintype _

end RightRegularGramianCharacterization

/-! ### Non-vacuity witness on a non-abelian group -/

section NonVacuityWitness

/-- Concrete intended-domain witness on the non-abelian symmetric group `Equiv.Perm (Fin 3)` over
`ℂ` with `p = 2`: `Equiv.Perm (Fin 3)` is non-abelian, the standard $2$-USF on
`ℓ²(Equiv.Perm (Fin 3), ℂ)` is a group-$2$-USF generated by `leftRegularRep`, its Gramian is the
identity operator and a group-matrix, and the subrepresentation, left-commutation, and
right-regular Gramian characterizations hold jointly. -/
theorem groupPUSF_permFin3_witness :
    (∃ σ τ : Equiv.Perm (Fin 3), σ * τ ≠ τ * σ) ∧
    IsGroupPUSF ℂ 2
      (fun g : Equiv.Perm (Fin 3) ↦ lp.evalCLM ℂ (fun _ : Equiv.Perm (Fin 3) ↦ ℂ) 2 g)
      (fun g : Equiv.Perm (Fin 3) ↦
        lp.single (E := fun _ : Equiv.Perm (Fin 3) ↦ ℂ) 2 g (1 : ℂ)) ∧
    IsGroupMatrix (fun g h : Equiv.Perm (Fin 3) ↦
      lp.evalCLM ℂ (fun _ : Equiv.Perm (Fin 3) ↦ ℂ) 2 g
        (lp.single (E := fun _ : Equiv.Perm (Fin 3) ↦ ℂ) 2 h (1 : ℂ))) ∧
    (isPUSF_lp_standard (𝕜 := ℂ) (G := Equiv.Perm (Fin 3)) (p := 2) (by simp)).gramianOp =
      ContinuousLinearMap.id ℂ (lp (fun _ : Equiv.Perm (Fin 3) ↦ ℂ) 2) ∧
    (∃ (M : Submodule ℂ (lp (fun _ : Equiv.Perm (Fin 3) ↦ ℂ) 2))
        (hM : ∀ g, ∀ y ∈ M, leftRegularRep ℂ (Equiv.Perm (Fin 3)) 2 g y ∈ M),
      AreIsometricallyEquivReps (leftRegularRep ℂ (Equiv.Perm (Fin 3)) 2)
        (restrictRep (leftRegularRep ℂ (Equiv.Perm (Fin 3)) 2) M hM)) ∧
    (∀ a : lp (fun _ : Equiv.Perm (Fin 3) ↦ ℂ) 2,
      (isPUSF_lp_standard (𝕜 := ℂ) (G := Equiv.Perm (Fin 3)) (p := 2) (by simp)).gramianOp a =
        ∑ g : Equiv.Perm (Fin 3),
          lp.evalCLM ℂ (fun _ : Equiv.Perm (Fin 3) ↦ ℂ) 2 1
            (lp.single (E := fun _ : Equiv.Perm (Fin 3) ↦ ℂ) 2 g (1 : ℂ)) •
            rightRegularCLM ℂ (Equiv.Perm (Fin 3)) 2 g a) := by
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hG : IsGroupPUSF ℂ 2
      (fun g : Equiv.Perm (Fin 3) ↦ lp.evalCLM ℂ (fun _ : Equiv.Perm (Fin 3) ↦ ℂ) 2 g)
      (fun g : Equiv.Perm (Fin 3) ↦
        lp.single (E := fun _ : Equiv.Perm (Fin 3) ↦ ℂ) 2 g (1 : ℂ)) :=
    isGroupPUSF_lp_standard hp
  have hW : IsGroupPUSFWith ℂ 2 (leftRegularRep ℂ (Equiv.Perm (Fin 3)) 2)
      (lp.evalCLM ℂ (fun _ : Equiv.Perm (Fin 3) ↦ ℂ) 2 1)
      (lp.single (E := fun _ : Equiv.Perm (Fin 3) ↦ ℂ) 2 1 (1 : ℂ)) :=
    isGroupPUSFWith_lp_standard hp
  refine ⟨?_, hG, hG.isGroupMatrix, ?_, ?_, ?_⟩
  · refine ⟨Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2, ?_⟩
    intro h
    have h0 := congr_arg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at h0
  · let hf := isPUSF_lp_standard (𝕜 := ℂ) (G := Equiv.Perm (Fin 3)) (p := 2) hp
    ext a u
    have hsum := lp.hasSum_single hp a
    have hsyn := hf.synthesisOp.hasSum hsum
    have hsyn' : HasSum (fun g : Equiv.Perm (Fin 3) ↦
        lp.single (E := fun _ : Equiv.Perm (Fin 3) ↦ ℂ) 2 g (a g)) (hf.synthesisOp a) := by
      refine hsyn.congr_fun fun g ↦ ?_
      have hc : lp.single (E := fun _ : Equiv.Perm (Fin 3) ↦ ℂ) 2 g (a g) =
          a g • lp.single (E := fun _ : Equiv.Perm (Fin 3) ↦ ℂ) 2 g (1 : ℂ) := by
        rw [← lp.single_smul, smul_eq_mul, mul_one]
      rw [hc, map_smul, hf.synthesisOp_single_one]
    have heq : hf.synthesisOp a = a := hsyn'.unique hsum
    change hf.gramianOp a u = a u
    rw [hf.gramianOp_def, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, heq, hf.analysisOp_apply, evalCLM_apply]
  · exact areIsometricallyEquivReps_restrictLeftRegular_of_exists_isGroupPUSFWith ⟨_, _, hW⟩
  · let hf := isPUSF_lp_standard (𝕜 := ℂ) (G := Equiv.Perm (Fin 3)) (p := 2) hp
    have hrep := (isGroupPUSF_iff_exists_rep.mp hG).2
    exact (hf.exists_rep_iff_gramianOp_eq_sum_rightRegular hp).mp hrep

end NonVacuityWitness

end Papers.arxiv_2305_01499

end
