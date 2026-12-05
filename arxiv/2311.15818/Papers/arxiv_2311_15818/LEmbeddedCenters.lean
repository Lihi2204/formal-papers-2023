module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Syamantak Das, Tanmoy Paul, "A study on various generalizations of Generalized centers $(GC)$ in
   Banach spaces", arXiv:2311.15818 (v2), https://arxiv.org/abs/2311.15818, DOI:
   https://doi.org/10.1080/02331934.2024.2410253#d1e328. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Normed.LEmbedded
public import PaperLib.MeasureTheory.Function.BochnerMartingale
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Papers.arxiv_2311_15818.CentralSubspaces
public import Papers.arxiv_2311_15818.WeakStarCenters

/-!
# Restricted Generalized Centers in $L$-Embedded Spaces and Norm-$1$ Projections

This module formalizes Theorem 3.5, Corollary 3.6, Proposition 3.13, and Remark 3.14 of
Section 3 (`main.tex` lines 513–554, 623–640) of Das and Paul (`arXiv:2311.15818v2`):

* **Isometric pullback API**: `linIsomLiftFun`, `bidualLiftFun`, `bidualStrongSubmodule`
  and its radius/center characterizations (`restrictedRadius_bidualStrongSubmodule_eq`,
  `restrictedRadius_bidualStrongSubmodule_eq_of_weaklyStrictlyMonotone`,
  `image_restrictedCenters_eq_bidualStrongSubmodule`).
* **Theorem 3.5 (`\label{T1}`)**: Existence (`theorem_3_5_a`) and weak compactness
  (`theorem_3_5_b`) of restricted $f$-centers $\mathrm{Cent}_Y^f(F)$ for an $L$-embedded
  subspace $Y \le X$ of an $L$-embedded Banach space $X$.
* **Corollary 3.6 (`\label{10}`)**: Every $L$-embedded subspace $Y \le X$ having $n.X.I.P.$ for
  all $n$ is a central subspace (`corollary_3_6_a`), and when $L_1(\Sigma, X)$ is $L$-embedded,
  $\mathrm{Cent}_{L_1(\Sigma', X)}^f(F) \neq \emptyset$ for every sub-$\sigma$-algebra
  $\Sigma' \subseteq \Sigma$ (`corollary_3_6_b`).
* **Proposition 3.13 (`\label{P2}`) and Remark 3.14**: Inheritance under norm-$1$ projections
  (`norm_one_proj_restrictedCenters_nonempty`) of restricted $\mathscr{F}$-`rcp` for families of
  monotone functionals on $\mathcal{F}(P(X))$ (`proposition_3_12`) and on fixed
  $F \in \mathcal{B}(P(X))$ (`remark_3_13_a`), and of unweighted/monotone closed-unit-ball
  restricted Chebyshev center properties (`remark_3_13_b`, `remark_3_13_b_of_monotone`).

## Source correspondence

* `main.tex` (`arXiv:2311.15818v2`), Section 3:
  - Theorem 3.5 (`\label{T1}`, lines 514–540): `theorem_3_5_a`, `theorem_3_5_b`.
  - Corollary 3.6 (`\label{10}`, lines 543–554): `corollary_3_6_a`, `corollary_3_6_b`.
  - Proposition 3.13 (`\label{P2}`, lines 625–633): `proposition_3_12`.
  - Remark 3.14 (lines 635–640): `remark_3_13_a`, `remark_3_13_b`, `remark_3_13_b_of_monotone`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology WeakDual
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2311_15818

/-! ### Isometric Pullback of Radius Functionals -/

section IsometricLift

/-- Pullback of a radius functional `f : ℓ_∞(F) → ℝ` along a linear isometry `e : X →ₗᵢ[ℝ] Y` to
`ℓ_∞(e '' F) → ℝ`. -/
@[expose] noncomputable def linIsomLiftFun {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X →ₗᵢ[ℝ] Y) (F : Set X)
    (f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ) (ψ : lp (fun _ : (e '' F) ↦ ℝ) ⊤) : ℝ :=
  f ⟨fun a : F ↦ ψ ⟨e a.1, ⟨a.1, a.2, rfl⟩⟩, by
    obtain ⟨C, hC⟩ := memℓp_infty_iff.mp ψ.2
    refine memℓp_infty ⟨C, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact hC ⟨⟨e a.1, ⟨a.1, a.2, rfl⟩⟩, rfl⟩⟩

@[simp]
theorem linIsomLiftFun_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X →ₗᵢ[ℝ] Y) (F : Set X)
    (f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ) (ψ : lp (fun _ : (e '' F) ↦ ℝ) ⊤) :
    linIsomLiftFun e F f ψ =
      f ⟨fun a : F ↦ ψ ⟨e a.1, ⟨a.1, a.2, rfl⟩⟩, by
        obtain ⟨C, hC⟩ := memℓp_infty_iff.mp ψ.2
        refine memℓp_infty ⟨C, ?_⟩
        rintro _ ⟨a, rfl⟩
        exact hC ⟨⟨e a.1, ⟨a.1, a.2, rfl⟩⟩, rfl⟩⟩ := rfl

private lemma linIsomLiftFun_norm_arg {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X →ₗᵢ[ℝ] Y) (F : Set X)
    (ψ : lp (fun _ : (e '' F) ↦ ℝ) ⊤) :
    ‖(⟨fun b : F ↦ ψ ⟨e b.1, ⟨b.1, b.2, rfl⟩⟩, by
      obtain ⟨C, hC⟩ := memℓp_infty_iff.mp ψ.2
      refine memℓp_infty ⟨C, ?_⟩
      rintro _ ⟨b, rfl⟩
      exact hC ⟨⟨e b.1, ⟨b.1, b.2, rfl⟩⟩, rfl⟩⟩ : lp (fun _ : F ↦ ℝ) ⊤)‖ = ‖ψ‖ := by
  let φ : lp (fun _ : F ↦ ℝ) ⊤ := ⟨fun b : F ↦ ψ ⟨e b.1, ⟨b.1, b.2, rfl⟩⟩, by
    obtain ⟨C, hC⟩ := memℓp_infty_iff.mp ψ.2
    refine memℓp_infty ⟨C, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact hC ⟨⟨e b.1, ⟨b.1, b.2, rfl⟩⟩, rfl⟩⟩
  change ‖φ‖ = ‖ψ‖
  refine le_antisymm ?_ ?_
  · refine lp.norm_le_of_forall_le (norm_nonneg ψ) fun a ↦ ?_
    exact lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero ψ ⟨e a.1, ⟨a.1, a.2, rfl⟩⟩
  · refine lp.norm_le_of_forall_le (norm_nonneg φ) fun b ↦ ?_
    rcases b.2 with ⟨a, ha, hba⟩
    have hb_eq : b = ⟨e a, ⟨a, ha, rfl⟩⟩ := Subtype.ext hba.symm
    rw [hb_eq]
    exact lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero φ ⟨a, ha⟩

/-- Monotonicity is preserved under isometric pullback `linIsomLiftFun`. -/
theorem linIsomLiftFun_isMonotoneRadiusFun {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X →ₗᵢ[ℝ] Y) {F : Set X}
    {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ} (hf : IsMonotoneRadiusFun f) :
    IsMonotoneRadiusFun (linIsomLiftFun e F f) := fun _ _ h0 hle ↦
  hf (fun a ↦ h0 ⟨e a.1, ⟨a.1, a.2, rfl⟩⟩) (fun a ↦ hle ⟨e a.1, ⟨a.1, a.2, rfl⟩⟩)

/-- Monotonicity of `linIsomLiftFun e F f` implies monotonicity of `f`. -/
theorem isMonotoneRadiusFun_of_linIsomLiftFun {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X →ₗᵢ[ℝ] Y) {F : Set X}
    {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ} (hf : IsMonotoneRadiusFun (linIsomLiftFun e F f)) :
    IsMonotoneRadiusFun f := by
  classical
  intro φ₁ φ₂ h0 hle
  let inv : (e '' F) → F := fun b ↦ ⟨Classical.choose b.2, (Classical.choose_spec b.2).1⟩
  have hinv_apply (a : F) : inv ⟨e a.1, ⟨a.1, a.2, rfl⟩⟩ = a :=
    Subtype.ext (e.injective (Classical.choose_spec (⟨a.1, a.2, rfl⟩ : e a.1 ∈ e '' F)).2)
  let lift (φ : lp (fun _ : F ↦ ℝ) ⊤) : lp (fun _ : (e '' F) ↦ ℝ) ⊤ :=
    ⟨fun b ↦ φ (inv b), memℓp_infty ⟨‖φ‖, by
      rintro _ ⟨b, rfl⟩
      exact lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero φ (inv b)⟩⟩
  have h_eq (φ : lp (fun _ : F ↦ ℝ) ⊤) : linIsomLiftFun e F f (lift φ) = f φ := by
    rw [linIsomLiftFun_apply]
    congr 1
    ext a
    change φ (inv ⟨e a.1, ⟨a.1, a.2, rfl⟩⟩) = φ a
    rw [hinv_apply]
  rw [← h_eq φ₁, ← h_eq φ₂]
  exact hf (fun b ↦ h0 (inv b)) (fun b ↦ hle (inv b))

/-- Pullback of `weightedSupFun F (unitWeight F)` along a linear isometry `e : X →ₗᵢ[ℝ] Y`
recovers `weightedSupFun (e '' F) (unitWeight (e '' F))`. -/
theorem linIsomLiftFun_weightedSupFun_unitWeight {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X →ₗᵢ[ℝ] Y) (F : Set X) :
    linIsomLiftFun e F (weightedSupFun F (unitWeight F)) =
      weightedSupFun (e '' F) (unitWeight (e '' F)) := by
  ext ψ
  rw [linIsomLiftFun_apply, weightedSupFun_apply, weightedSupFun_apply]
  congr 1
  ext r
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨e a.1, ⟨a.1, a.2, rfl⟩⟩, by simp⟩
  · rintro ⟨⟨y, a, ha, rfl⟩, rfl⟩
    exact ⟨⟨a, ha⟩, by simp⟩

/-- Weak strict monotonicity is preserved under isometric pullback `linIsomLiftFun`. -/
theorem linIsomLiftFun_isWeaklyStrictlyMonotoneRadiusFun {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X →ₗᵢ[ℝ] Y) {F : Set X}
    {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ} (hf : IsWeaklyStrictlyMonotoneRadiusFun f) :
    IsWeaklyStrictlyMonotoneRadiusFun (linIsomLiftFun e F f) := fun _ _ h0 hlt ↦
  hf (fun a ↦ h0 ⟨e a.1, ⟨a.1, a.2, rfl⟩⟩) (fun a ↦ hlt ⟨e a.1, ⟨a.1, a.2, rfl⟩⟩)

/-- Coercivity is preserved under isometric pullback `linIsomLiftFun`. -/
theorem linIsomLiftFun_isCoerciveRadiusFun {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X →ₗᵢ[ℝ] Y) {F : Set X}
    {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ} (hf : IsCoerciveRadiusFun f) :
    IsCoerciveRadiusFun (linIsomLiftFun e F f) := by
  intro R
  obtain ⟨M, hM⟩ := hf R
  refine ⟨M, fun ψ h0 hnorm ↦ ?_⟩
  refine hM _ (fun a ↦ h0 ⟨e a.1, ⟨a.1, a.2, rfl⟩⟩) ?_
  rwa [linIsomLiftFun_norm_arg]

/-- Image of a nonempty closed bounded subset of a complete normed space under a linear isometry
remains nonempty, closed, and bounded. -/
theorem image_mem_nonemptyClosedBoundedSubsets {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X →ₗᵢ[ℝ] Y) {F : Set X} (hF : F ∈ nonemptyClosedBoundedSubsets X) :
    (e '' F) ∈ nonemptyClosedBoundedSubsets Y := by
  rcases mem_nonemptyClosedBoundedSubsets_iff.mp hF with ⟨hne, hclosed, hbdd⟩
  exact mem_nonemptyClosedBoundedSubsets_iff.mpr
    ⟨hne.image e, e.isometry.isClosedEmbedding.isClosedMap F hclosed,
      e.lipschitzWith.isBounded_image hbdd⟩

/-- Evaluating `radiusFun (e '' F) (linIsomLiftFun e F f)` at `e x` recovers `radiusFun F f x`. -/
theorem radiusFun_linIsomLiftFun_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X →ₗᵢ[ℝ] Y) {F : Set X}
    (hF_bdd : Bornology.IsBounded F) (f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ) (x : X) :
    radiusFun (e '' F) (linIsomLiftFun e F f) (e x) = radiusFun F f x := by
  have heF_bdd : Bornology.IsBounded (e '' F) := e.lipschitzWith.isBounded_image hF_bdd
  rw [radiusFun_def, radiusFun_def, linIsomLiftFun_apply]
  congr 1
  ext a
  change distProfile (e x) (e '' F) ⟨e a.1, ⟨a.1, a.2, rfl⟩⟩ = distProfile x F a
  rw [distProfile_apply heF_bdd, distProfile_apply hF_bdd, ← map_sub, e.norm_map]

/-- Canonical pullback of a radius functional `f : ℓ_∞(F) → ℝ` along
`NormedSpace.inclusionInDoubleDualLi ℝ : X →ₗᵢ[ℝ] X**`. -/
@[expose] noncomputable def bidualLiftFun {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : Set X) (f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ) :
    lp (fun _ : (NormedSpace.inclusionInDoubleDual ℝ X '' F) ↦ ℝ) ⊤ → ℝ :=
  linIsomLiftFun (NormedSpace.inclusionInDoubleDualLi ℝ) F f

/-- Definitional unfolding of `bidualLiftFun`. -/
theorem bidualLiftFun_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : Set X) (f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ) :
    bidualLiftFun F f = linIsomLiftFun (NormedSpace.inclusionInDoubleDualLi ℝ) F f := rfl

/-- Evaluating `radiusFun (j '' F) (bidualLiftFun F f)` at `j x` equals `radiusFun F f x`. -/
theorem radiusFun_bidualLiftFun_inclusionInDoubleDual {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {F : Set X} (hF_bdd : Bornology.IsBounded F)
    (f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ) (x : X) :
    radiusFun (NormedSpace.inclusionInDoubleDual ℝ X '' F) (bidualLiftFun F f)
      (NormedSpace.inclusionInDoubleDual ℝ X x) = radiusFun F f x :=
  radiusFun_linIsomLiftFun_apply (NormedSpace.inclusionInDoubleDualLi ℝ) hF_bdd f x

end IsometricLift

/-! ### Weak-$*$ Closure in the Bidual, Theorem 3.5, and Corollary 3.6 -/

section LEmbeddedCenters

/-- The weak-$*$ closure in `X**` (with weak-$*$ topology on `WeakDual ℝ (StrongDual ℝ X)`) of the
canonical image of a subspace `Y : Submodule ℝ X`. -/
noncomputable def bidualWeakStarSubmodule {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) : Submodule ℝ (WeakDual ℝ (StrongDual ℝ X)) :=
  (Y.map (StrongDual.toWeakDual.toLinearMap.comp
    (NormedSpace.inclusionInDoubleDual ℝ X).toLinearMap)).topologicalClosure

/-- The strong-dual submodule of `X**` corresponding to `bidualWeakStarSubmodule Y`. -/
noncomputable def bidualStrongSubmodule {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) : Submodule ℝ (StrongDual ℝ (StrongDual ℝ X)) :=
  (bidualWeakStarSubmodule Y).map WeakDual.toStrongDual.toLinearMap

private lemma preimage_bidualStrongSubmodule_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (Y : Submodule ℝ X) :
    WeakDual.toStrongDual ⁻¹' (bidualStrongSubmodule Y : Set (StrongDual ℝ (StrongDual ℝ X))) =
      (bidualWeakStarSubmodule Y : Set (WeakDual ℝ (StrongDual ℝ X))) := by
  ext φ
  simp only [Set.mem_preimage, SetLike.mem_coe, bidualStrongSubmodule, Submodule.mem_map,
    LinearEquiv.coe_coe]
  exact ⟨fun ⟨ψ, hψ, hEq⟩ ↦ WeakDual.toStrongDual.injective hEq ▸ hψ, fun hφ ↦ ⟨φ, hφ, rfl⟩⟩

/-- The weak-$*$ preimage of `bidualStrongSubmodule Y` is closed in
`WeakDual ℝ (StrongDual ℝ X)`. -/
theorem isClosed_preimage_bidualStrongSubmodule {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) :
    IsClosed (WeakDual.toStrongDual ⁻¹'
      (bidualStrongSubmodule Y : Set (StrongDual ℝ (StrongDual ℝ X)))) := by
  rw [preimage_bidualStrongSubmodule_eq]
  exact Submodule.isClosed_topologicalClosure _

/-- The canonical image of every `y ∈ Y` belongs to `bidualStrongSubmodule Y`. -/
theorem inclusionInDoubleDual_mem_bidualStrongSubmodule {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (Y : Submodule ℝ X) {y : X} (hy : y ∈ Y) :
    NormedSpace.inclusionInDoubleDual ℝ X y ∈ bidualStrongSubmodule Y := by
  refine ⟨StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℝ X y), ?_, rfl⟩
  exact Submodule.le_topologicalClosure _ ⟨y, hy, rfl⟩

/-- Membership in `bidualStrongSubmodule Y` implies weak-$*$ membership in the closure of the
canonical image of `Y`. -/
theorem toWeakDual_mem_closure_of_mem_bidualStrongSubmodule {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Y : Submodule ℝ X} {z : StrongDual ℝ (StrongDual ℝ X)}
    (hz : z ∈ bidualStrongSubmodule Y) :
    StrongDual.toWeakDual z ∈ closure (StrongDual.toWeakDual ''
      (NormedSpace.inclusionInDoubleDual ℝ X '' (Y : Set X))) := by
  have hmem : StrongDual.toWeakDual z ∈
      (bidualWeakStarSubmodule Y : Set (WeakDual ℝ (StrongDual ℝ X))) := by
    rw [← preimage_bidualStrongSubmodule_eq]
    exact hz
  have himg : ((Y.map (StrongDual.toWeakDual.toLinearMap.comp
      (NormedSpace.inclusionInDoubleDual ℝ X).toLinearMap) :
      Submodule ℝ (WeakDual ℝ (StrongDual ℝ X))) :
      Set (WeakDual ℝ (StrongDual ℝ X))) =
      StrongDual.toWeakDual '' (NormedSpace.inclusionInDoubleDual ℝ X '' (Y : Set X)) := by
    ext w
    simp [Set.mem_image]
  rwa [bidualWeakStarSubmodule, Submodule.topologicalClosure_coe, himg] at hmem

/-- If `X` and `Y ≤ X` are $L$-embedded, the $L$-projection retraction `hX.bidualRetr` maps
`bidualStrongSubmodule Y` into `Y`. -/
theorem bidualRetr_mem_of_mem_bidualStrongSubmodule {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hX : NormedSpace.IsLEmbedded ℝ X) {Y : Submodule ℝ X}
    (hY : NormedSpace.IsLEmbedded ℝ Y) {z : StrongDual ℝ (StrongDual ℝ X)}
    (hz : z ∈ bidualStrongSubmodule Y) :
    hX.bidualRetr z ∈ Y :=
  hX.bidualRetr_mem_of_toWeakDual_mem_closure hY
    (toWeakDual_mem_closure_of_mem_bidualStrongSubmodule hz)

/-- Monotone radius functionals satisfy `r_f(P z, F) ≤ r_f(z, F)` for the $L$-projection
retraction `P = hX.bidualRetr`. -/
theorem radiusFun_bidualRetr_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : NormedSpace.IsLEmbedded ℝ X) {F : Set X} (hF_bdd : Bornology.IsBounded F)
    {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ} (hf_mono : IsMonotoneRadiusFun f)
    (z : StrongDual ℝ (StrongDual ℝ X)) :
    radiusFun F f (hX.bidualRetr z) ≤
      radiusFun (NormedSpace.inclusionInDoubleDual ℝ X '' F) (bidualLiftFun F f) z := by
  have hjF_bdd : Bornology.IsBounded (NormedSpace.inclusionInDoubleDual ℝ X '' F) := by
    change Bornology.IsBounded (⇑(NormedSpace.inclusionInDoubleDualLi ℝ (E := X)) '' F)
    exact (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).lipschitzWith.isBounded_image hF_bdd
  rw [radiusFun_def, radiusFun_def, bidualLiftFun]
  change f (distProfile (hX.bidualRetr z) F) ≤
    linIsomLiftFun (NormedSpace.inclusionInDoubleDualLi ℝ) F f
      (distProfile z (NormedSpace.inclusionInDoubleDualLi ℝ '' F))
  rw [linIsomLiftFun_apply]
  refine hf_mono (distProfile_nonneg _ _) fun a ↦ ?_
  change distProfile (hX.bidualRetr z) F a ≤
    distProfile z (NormedSpace.inclusionInDoubleDual ℝ X '' F)
      ⟨NormedSpace.inclusionInDoubleDual ℝ X a.1, ⟨a.1, a.2, rfl⟩⟩
  rw [distProfile_apply hF_bdd, distProfile_apply hjF_bdd]
  have hdecomp := hX.norm_bidual_decomp z a.1
  linarith [norm_nonneg (z - NormedSpace.inclusionInDoubleDual ℝ X (hX.bidualRetr z))]

private lemma radiusFun_bidualRetr_lt_of_ne {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hX : NormedSpace.IsLEmbedded ℝ X) {F : Set X}
    (hF_bdd : Bornology.IsBounded F) {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ}
    (hf_wstrict : IsWeaklyStrictlyMonotoneRadiusFun f)
    {z : StrongDual ℝ (StrongDual ℝ X)}
    (hne : z ≠ NormedSpace.inclusionInDoubleDual ℝ X (hX.bidualRetr z)) :
    radiusFun F f (hX.bidualRetr z) <
      radiusFun (NormedSpace.inclusionInDoubleDual ℝ X '' F) (bidualLiftFun F f) z := by
  let j := NormedSpace.inclusionInDoubleDual ℝ X
  have hjF_bdd : Bornology.IsBounded (j '' F) := by
    change Bornology.IsBounded (⇑(NormedSpace.inclusionInDoubleDualLi ℝ (E := X)) '' F)
    exact (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).lipschitzWith.isBounded_image hF_bdd
  have hpos : 0 < ‖z - j (hX.bidualRetr z)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hlt_all : ∀ a : F, distProfile (hX.bidualRetr z) F a <
      (⟨fun b : F ↦ distProfile z (j '' F) ⟨j b.1, ⟨b.1, b.2, rfl⟩⟩, by
        obtain ⟨C, hC⟩ := memℓp_infty_iff.mp (distProfile z (j '' F)).2
        refine memℓp_infty ⟨C, ?_⟩
        rintro _ ⟨b, rfl⟩
        exact hC ⟨⟨j b.1, ⟨b.1, b.2, rfl⟩⟩, rfl⟩⟩ : lp (fun _ : F ↦ ℝ) ⊤) a := fun a ↦ by
    change distProfile (hX.bidualRetr z) F a < distProfile z (j '' F) ⟨j a.1, ⟨a.1, a.2, rfl⟩⟩
    rw [distProfile_apply hF_bdd, distProfile_apply hjF_bdd]
    have hdecomp := hX.norm_bidual_decomp z a.1
    linarith
  rw [radiusFun_def, radiusFun_def, bidualLiftFun]
  change f (distProfile (hX.bidualRetr z) F) <
    linIsomLiftFun (NormedSpace.inclusionInDoubleDualLi ℝ) F f
      (distProfile z (NormedSpace.inclusionInDoubleDualLi ℝ '' F))
  rw [linIsomLiftFun_apply]
  exact hf_wstrict (distProfile_nonneg _ F) hlt_all

/-- Weakly strictly monotone radius functionals satisfy `r_f(P z, F) ≤ r_f(z, F)` for the
$L$-projection retraction `P = hX.bidualRetr`. -/
theorem radiusFun_bidualRetr_le_of_weaklyStrictlyMonotone {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hX : NormedSpace.IsLEmbedded ℝ X) {F : Set X}
    (hF_bdd : Bornology.IsBounded F) {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ}
    (hf_wstrict : IsWeaklyStrictlyMonotoneRadiusFun f)
    (z : StrongDual ℝ (StrongDual ℝ X)) :
    radiusFun F f (hX.bidualRetr z) ≤
      radiusFun (NormedSpace.inclusionInDoubleDual ℝ X '' F) (bidualLiftFun F f) z := by
  rcases eq_or_ne z (NormedSpace.inclusionInDoubleDual ℝ X (hX.bidualRetr z)) with hz | hne
  · conv_rhs => rw [hz]
    rw [radiusFun_bidualLiftFun_inclusionInDoubleDual hF_bdd f (hX.bidualRetr z)]
  · exact (radiusFun_bidualRetr_lt_of_ne hX hF_bdd hf_wstrict hne).le

private lemma bddBelow_radiusFun_bidual_of_coercive_lsc {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hX : NormedSpace.IsLEmbedded ℝ X) {F : Set X}
    (hF : F ∈ nonemptyClosedBoundedSubsets X) {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ}
    (hf_coerc : IsCoerciveRadiusFun f)
    (hf_lsc : LowerSemicontinuous (fun φ : WeakDual ℝ (StrongDual ℝ X) ↦
      radiusFun (NormedSpace.inclusionInDoubleDual ℝ X '' F) (bidualLiftFun F f)
        (WeakDual.toStrongDual φ))) :
    ∃ c : ℝ, ∀ z : StrongDual ℝ (StrongDual ℝ X),
      c ≤ radiusFun (NormedSpace.inclusionInDoubleDual ℝ X '' F) (bidualLiftFun F f) z := by
  have : CompleteSpace X := hX.completeSpace
  let j := NormedSpace.inclusionInDoubleDual ℝ X
  have hjF := image_mem_nonemptyClosedBoundedSubsets (NormedSpace.inclusionInDoubleDualLi ℝ) hF
  have hjf_coerc := linIsomLiftFun_isCoerciveRadiusFun (NormedSpace.inclusionInDoubleDualLi ℝ)
    hf_coerc
  let r₀ : ℝ := radiusFun (j '' F) (bidualLiftFun F f) 0
  obtain ⟨M, hM⟩ := coercive_radiusFun_of_isCoerciveRadiusFun hjF hjf_coerc r₀
  let K : Set (WeakDual ℝ (StrongDual ℝ X)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 (max M 0)
  have hK_ne : K.Nonempty := ⟨0, by simp [K]⟩
  have hK_comp : IsCompact K := WeakDual.isCompact_closedBall 0 (max M 0)
  obtain ⟨φ₀, _, hφ₀_min⟩ :=
    (hf_lsc.lowerSemicontinuousOn K).exists_isMinOn hK_ne hK_comp
  have h0_mem : (0 : WeakDual ℝ (StrongDual ℝ X)) ∈ K := by simp [K]
  have hφ₀_le_r₀ : radiusFun (j '' F) (bidualLiftFun F f) (WeakDual.toStrongDual φ₀) ≤ r₀ :=
    hφ₀_min h0_mem
  refine ⟨radiusFun (j '' F) (bidualLiftFun F f) (WeakDual.toStrongDual φ₀), fun z ↦ ?_⟩
  by_cases hz : ‖z‖ ≤ max M 0
  · have hz_K : WeakDual.toStrongDual.symm z ∈ K := by
      simp only [K, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      simpa using hz
    exact (hφ₀_min hz_K).trans_eq (by simp)
  · push Not at hz
    exact hφ₀_le_r₀.trans (hM z ((le_max_left M 0).trans_lt hz).le)

private lemma bddBelow_radiusFun_bidualStrongSubmodule_of_coercive_lsc {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : NormedSpace.IsLEmbedded ℝ X)
    (Y : Submodule ℝ X) {F : Set X} (hF : F ∈ nonemptyClosedBoundedSubsets X)
    {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ} (hf_coerc : IsCoerciveRadiusFun f)
    (hf_lsc : LowerSemicontinuous (fun φ : WeakDual ℝ (StrongDual ℝ X) ↦
      radiusFun (NormedSpace.inclusionInDoubleDual ℝ X '' F) (bidualLiftFun F f)
        (WeakDual.toStrongDual φ))) :
    BddBelow ((fun z ↦ radiusFun (NormedSpace.inclusionInDoubleDual ℝ X '' F)
      (bidualLiftFun F f) z) '' (bidualStrongSubmodule Y : Set _)) := by
  obtain ⟨c, hc⟩ := bddBelow_radiusFun_bidual_of_coercive_lsc hX hF hf_coerc hf_lsc
  exact ⟨c, by rintro _ ⟨z, _, rfl⟩; exact hc z⟩

private lemma bddBelow_radiusFun_of_bidual_coercive_lsc {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hX : NormedSpace.IsLEmbedded ℝ X) (Y : Submodule ℝ X) {F : Set X}
    (hF : F ∈ nonemptyClosedBoundedSubsets X) {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ}
    (hf_coerc : IsCoerciveRadiusFun f)
    (hf_lsc : LowerSemicontinuous (fun φ : WeakDual ℝ (StrongDual ℝ X) ↦
      radiusFun (NormedSpace.inclusionInDoubleDual ℝ X '' F) (bidualLiftFun F f)
        (WeakDual.toStrongDual φ))) :
    BddBelow ((fun y : X ↦ radiusFun F f y) '' (Y : Set X)) := by
  have hF_bdd : Bornology.IsBounded F := (mem_nonemptyClosedBoundedSubsets_iff.mp hF).2.2
  obtain ⟨c, hc⟩ := bddBelow_radiusFun_bidual_of_coercive_lsc hX hF hf_coerc hf_lsc
  refine ⟨c, ?_⟩
  rintro _ ⟨y, _, rfl⟩
  dsimp only
  rw [← radiusFun_bidualLiftFun_inclusionInDoubleDual hF_bdd f y]
  exact hc _

/-- Equality of restricted radii `rad_{\overline{Y}^{w*}}^f(j(F)) = rad_Y^f(F)` for
$L$-embedded `Y ≤ X` and monotone `f`. -/
theorem restrictedRadius_bidualStrongSubmodule_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hX : NormedSpace.IsLEmbedded ℝ X) {Y : Submodule ℝ X}
    (hY : NormedSpace.IsLEmbedded ℝ Y) {F : Set X} (hF : F ∈ nonemptyClosedBoundedSubsets X)
    {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ} (hf_mono : IsMonotoneRadiusFun f) :
    restrictedRadius (bidualStrongSubmodule Y : Set (StrongDual ℝ (StrongDual ℝ X)))
      (NormedSpace.inclusionInDoubleDual ℝ X '' F) (bidualLiftFun F f) =
      restrictedRadius (Y : Set X) F f := by
  have hF_bdd : Bornology.IsBounded F := (mem_nonemptyClosedBoundedSubsets_iff.mp hF).2.2
  have hbdd_Y := bddBelow_radiusFun_image_of_isMonotoneRadiusFun (Y : Set X) hf_mono
  have hbdd_bar := bddBelow_radiusFun_image_of_isMonotoneRadiusFun
    (bidualStrongSubmodule Y : Set (StrongDual ℝ (StrongDual ℝ X)))
    (linIsomLiftFun_isMonotoneRadiusFun (NormedSpace.inclusionInDoubleDualLi ℝ) hf_mono)
  refine le_antisymm ?_ ?_
  · refine le_restrictedRadius ⟨0, Y.zero_mem⟩ fun y hy ↦ ?_
    rw [← radiusFun_bidualLiftFun_inclusionInDoubleDual hF_bdd f y]
    exact restrictedRadius_le_radiusFun hbdd_bar
      (inclusionInDoubleDual_mem_bidualStrongSubmodule Y hy)
  · refine le_restrictedRadius ⟨0, (bidualStrongSubmodule Y).zero_mem⟩ fun z hz ↦ ?_
    have hretr : hX.bidualRetr z ∈ Y := bidualRetr_mem_of_mem_bidualStrongSubmodule hX hY hz
    exact (restrictedRadius_le_radiusFun hbdd_Y hretr).trans
      (radiusFun_bidualRetr_le hX hF_bdd hf_mono z)

/-- Equality of restricted radii `rad_{\overline{Y}^{w*}}^f(j(F)) = rad_Y^f(F)` for
$L$-embedded `Y ≤ X` and weakly strictly monotone, coercive `f` with weak-$*$ lower
semicontinuous radius function `r_f(·, F)` on `X**`. -/
theorem restrictedRadius_bidualStrongSubmodule_eq_of_weaklyStrictlyMonotone {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : NormedSpace.IsLEmbedded ℝ X)
    {Y : Submodule ℝ X} (hY : NormedSpace.IsLEmbedded ℝ Y) {F : Set X}
    (hF : F ∈ nonemptyClosedBoundedSubsets X) {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ}
    (hf_wstrict : IsWeaklyStrictlyMonotoneRadiusFun f) (hf_coerc : IsCoerciveRadiusFun f)
    (hf_lsc : LowerSemicontinuous (fun φ : WeakDual ℝ (StrongDual ℝ X) ↦
      radiusFun (NormedSpace.inclusionInDoubleDual ℝ X '' F) (bidualLiftFun F f)
        (WeakDual.toStrongDual φ))) :
    restrictedRadius (bidualStrongSubmodule Y : Set (StrongDual ℝ (StrongDual ℝ X)))
      (NormedSpace.inclusionInDoubleDual ℝ X '' F) (bidualLiftFun F f) =
      restrictedRadius (Y : Set X) F f := by
  have hF_bdd : Bornology.IsBounded F := (mem_nonemptyClosedBoundedSubsets_iff.mp hF).2.2
  have hbdd_Y := bddBelow_radiusFun_of_bidual_coercive_lsc hX Y hF hf_coerc hf_lsc
  have hbdd_bar := bddBelow_radiusFun_bidualStrongSubmodule_of_coercive_lsc hX Y hF hf_coerc hf_lsc
  refine le_antisymm ?_ ?_
  · refine le_restrictedRadius ⟨0, Y.zero_mem⟩ fun y hy ↦ ?_
    rw [← radiusFun_bidualLiftFun_inclusionInDoubleDual hF_bdd f y]
    exact restrictedRadius_le_radiusFun hbdd_bar
      (inclusionInDoubleDual_mem_bidualStrongSubmodule Y hy)
  · refine le_restrictedRadius ⟨0, (bidualStrongSubmodule Y).zero_mem⟩ fun z hz ↦ ?_
    have hretr : hX.bidualRetr z ∈ Y := bidualRetr_mem_of_mem_bidualStrongSubmodule hX hY hz
    exact (restrictedRadius_le_radiusFun hbdd_Y hretr).trans
      (radiusFun_bidualRetr_le_of_weaklyStrictlyMonotone hX hF_bdd hf_wstrict z)

/-- For weakly strictly monotone, coercive `f` with `r_f(·, F)` weak-$*$ lower semicontinuous on
`X**`, the weak-$*$ centers in `bidualStrongSubmodule Y` coincide with the canonical image of
`Cent_Y^f(F)`. -/
theorem image_restrictedCenters_eq_bidualStrongSubmodule {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hX : NormedSpace.IsLEmbedded ℝ X) {Y : Submodule ℝ X}
    (hY : NormedSpace.IsLEmbedded ℝ Y) {F : Set X} (hF : F ∈ nonemptyClosedBoundedSubsets X)
    {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ} (hf_wstrict : IsWeaklyStrictlyMonotoneRadiusFun f)
    (hf_coerc : IsCoerciveRadiusFun f)
    (hf_lsc : LowerSemicontinuous (fun φ : WeakDual ℝ (StrongDual ℝ X) ↦
      radiusFun (NormedSpace.inclusionInDoubleDual ℝ X '' F) (bidualLiftFun F f)
        (WeakDual.toStrongDual φ))) :
    NormedSpace.inclusionInDoubleDual ℝ X '' restrictedCenters (Y : Set X) F f =
      restrictedCenters (bidualStrongSubmodule Y : Set (StrongDual ℝ (StrongDual ℝ X)))
        (NormedSpace.inclusionInDoubleDual ℝ X '' F) (bidualLiftFun F f) := by
  have hF_bdd : Bornology.IsBounded F := (mem_nonemptyClosedBoundedSubsets_iff.mp hF).2.2
  let j := NormedSpace.inclusionInDoubleDual ℝ X
  have hrad_eq := restrictedRadius_bidualStrongSubmodule_eq_of_weaklyStrictlyMonotone
    hX hY hF hf_wstrict hf_coerc hf_lsc
  have hbdd_Y := bddBelow_radiusFun_of_bidual_coercive_lsc hX Y hF hf_coerc hf_lsc
  ext z
  simp only [Set.mem_image, restrictedCenters_def, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, ⟨hyY, hy_min⟩, rfl⟩
    refine ⟨inclusionInDoubleDual_mem_bidualStrongSubmodule Y hyY, ?_⟩
    rw [radiusFun_bidualLiftFun_inclusionInDoubleDual hF_bdd f y, hy_min, hrad_eq]
  · rintro ⟨hz_bar, hz_min⟩
    let y : X := hX.bidualRetr z
    have hyY : y ∈ Y := bidualRetr_mem_of_mem_bidualStrongSubmodule hX hY hz_bar
    have hz_eq : z = j y := by
      by_contra hne
      have hlt_rad := radiusFun_bidualRetr_lt_of_ne hX hF_bdd hf_wstrict hne
      linarith [restrictedRadius_le_radiusFun hbdd_Y hyY, hz_min, hrad_eq]
    refine ⟨y, ⟨hyY, ?_⟩, hz_eq.symm⟩
    rw [← radiusFun_bidualLiftFun_inclusionInDoubleDual hF_bdd f y, ← hz_eq, hz_min, hrad_eq]

/-- **Theorem 3.5(a)** (`\label{T1}`, `main.tex` lines 514–529): If `X` is an $L$-embedded Banach
space, `Y ≤ X` is an $L$-embedded subspace, `F ∈ ℬ(X)`, and `f : ℓ_∞(F) → ℝ_{≥ 0}` is monotone and
coercive with `r_f(·, F)` weak-$*$ lower semicontinuous on `X**`, then `Cent_Y^f(F) ≠ ∅`. -/
theorem theorem_3_5_a {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : NormedSpace.IsLEmbedded ℝ X) (Y : Submodule ℝ X) (hY : NormedSpace.IsLEmbedded ℝ Y)
    {F : Set X} (hF : F ∈ nonemptyClosedBoundedSubsets X) {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ}
    (hf_mono : IsMonotoneRadiusFun f) (hf_coerc : IsCoerciveRadiusFun f)
    (hf_lsc : LowerSemicontinuous (fun φ : WeakDual ℝ (StrongDual ℝ X) ↦
      radiusFun (NormedSpace.inclusionInDoubleDual ℝ X '' F) (bidualLiftFun F f)
        (WeakDual.toStrongDual φ))) :
    (restrictedCenters (Y : Set X) F f).Nonempty := by
  have : CompleteSpace X := hX.completeSpace
  have hF_bdd : Bornology.IsBounded F := (mem_nonemptyClosedBoundedSubsets_iff.mp hF).2.2
  let j := NormedSpace.inclusionInDoubleDual ℝ X
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := proposition_3_4
    (bidualStrongSubmodule Y) (isClosed_preimage_bidualStrongSubmodule Y)
    (image_mem_nonemptyClosedBoundedSubsets (NormedSpace.inclusionInDoubleDualLi ℝ) hF)
    (linIsomLiftFun_isMonotoneRadiusFun (NormedSpace.inclusionInDoubleDualLi ℝ) hf_mono)
    (linIsomLiftFun_isCoerciveRadiusFun (NormedSpace.inclusionInDoubleDualLi ℝ) hf_coerc)
    hf_lsc
  have hretr : hX.bidualRetr z₀ ∈ Y := bidualRetr_mem_of_mem_bidualStrongSubmodule hX hY hz₀_mem
  have hbdd_Y := bddBelow_radiusFun_image_of_isMonotoneRadiusFun (Y : Set X) hf_mono
  refine ⟨hX.bidualRetr z₀, hretr, le_antisymm ?_ (restrictedRadius_le_radiusFun hbdd_Y hretr)⟩
  calc radiusFun F f (hX.bidualRetr z₀)
      ≤ radiusFun (j '' F) (bidualLiftFun F f) z₀ :=
        radiusFun_bidualRetr_le hX hF_bdd hf_mono z₀
    _ = restrictedRadius (bidualStrongSubmodule Y : Set (StrongDual ℝ (StrongDual ℝ X)))
          (j '' F) (bidualLiftFun F f) := hz₀_min
    _ = restrictedRadius (Y : Set X) F f :=
        restrictedRadius_bidualStrongSubmodule_eq hX hY hF hf_mono

/-- **Theorem 3.5(b)** (`\label{T1}`, `main.tex` lines 518–540): If `X` is an $L$-embedded Banach
space, `Y ≤ X` is an $L$-embedded subspace, `F ∈ ℬ(X)`, and `f : ℓ_∞(F) → ℝ` is weakly strictly
monotone and coercive with `r_f(·, F)` weak-$*$ lower semicontinuous on `X**`, then `Cent_Y^f(F)`
is weakly compact in `X`. -/
theorem theorem_3_5_b {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : NormedSpace.IsLEmbedded ℝ X) (Y : Submodule ℝ X) (hY : NormedSpace.IsLEmbedded ℝ Y)
    {F : Set X} (hF : F ∈ nonemptyClosedBoundedSubsets X) {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ}
    (hf_wstrict : IsWeaklyStrictlyMonotoneRadiusFun f) (hf_coerc : IsCoerciveRadiusFun f)
    (hf_lsc : LowerSemicontinuous (fun φ : WeakDual ℝ (StrongDual ℝ X) ↦
      radiusFun (NormedSpace.inclusionInDoubleDual ℝ X '' F) (bidualLiftFun F f)
        (WeakDual.toStrongDual φ))) :
    IsCompact (toWeakSpace ℝ X '' restrictedCenters (Y : Set X) F f) := by
  have : CompleteSpace X := hX.completeSpace
  let j := NormedSpace.inclusionInDoubleDual ℝ X
  let C_Y := restrictedCenters (Y : Set X) F f
  let C_bar := restrictedCenters (bidualStrongSubmodule Y : Set (StrongDual ℝ (StrongDual ℝ X)))
    (j '' F) (bidualLiftFun F f)
  have hj_eq : j '' C_Y = C_bar :=
    image_restrictedCenters_eq_bidualStrongSubmodule hX hY hF hf_wstrict hf_coerc hf_lsc
  set R_bar := restrictedRadius (bidualStrongSubmodule Y : Set (StrongDual ℝ (StrongDual ℝ X)))
    (j '' F) (bidualLiftFun F f)
  obtain ⟨M, hM⟩ := coercive_radiusFun_of_isCoerciveRadiusFun
    (image_mem_nonemptyClosedBoundedSubsets (NormedSpace.inclusionInDoubleDualLi ℝ) hF)
    (linIsomLiftFun_isCoerciveRadiusFun (NormedSpace.inclusionInDoubleDualLi ℝ) hf_coerc)
    (R_bar + 1)
  let K_bar : Set (WeakDual ℝ (StrongDual ℝ X)) :=
    (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 (max M 0)) ∩
      (WeakDual.toStrongDual ⁻¹' (bidualStrongSubmodule Y : Set _)) ∩
      {φ : WeakDual ℝ (StrongDual ℝ X) |
        radiusFun (j '' F) (bidualLiftFun F f) (WeakDual.toStrongDual φ) ≤ R_bar}
  have hK_bar_comp : IsCompact K_bar :=
    ((WeakDual.isCompact_closedBall 0 (max M 0)).inter_right
      (isClosed_preimage_bidualStrongSubmodule Y)).inter_right
      (hf_lsc.isClosed_preimage R_bar)
  have hK_bar_eq : StrongDual.toWeakDual '' C_bar = K_bar := by
    ext φ
    simp only [Set.mem_image, C_bar, restrictedCenters_def, Set.mem_ofPred_eq, K_bar,
      Set.mem_inter_iff, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, ⟨hzY, hz_eq⟩, rfl⟩
      have hnorm : ‖z‖ ≤ max M 0 := by
        by_contra hgt
        push Not at hgt
        have h1 : R_bar + 1 ≤ radiusFun (j '' F) (bidualLiftFun F f) z :=
          hM z ((le_max_left M 0).trans_lt hgt).le
        linarith
      exact ⟨⟨hnorm, hzY⟩, hz_eq.le⟩
    · rintro ⟨⟨_, hzY⟩, hz_le⟩
      have hbdd_bar :=
        bddBelow_radiusFun_bidualStrongSubmodule_of_coercive_lsc hX Y hF hf_coerc hf_lsc
      refine ⟨WeakDual.toStrongDual φ,
        ⟨hzY, le_antisymm hz_le (restrictedRadius_le_radiusFun hbdd_bar hzY)⟩, rfl⟩
  rw [(NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ X).isInducing.isCompact_iff]
  have himg_weak : NormedSpace.inclusionInDoubleDualWeak ℝ X '' (toWeakSpace ℝ X '' C_Y) =
      StrongDual.toWeakDual '' C_bar := by
    rw [← hj_eq]
    ext φ
    simp only [Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨j y, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨toWeakSpace ℝ X y, ⟨y, hy, rfl⟩, rfl⟩
  rw [himg_weak, hK_bar_eq]
  exact hK_bar_comp

/-- **Corollary 3.6(a)** (`\label{10}`, `main.tex` lines 545, 551): If `X` is an $L$-embedded
Banach space and `Y ≤ X` is an $L$-embedded subspace having `n.X.I.P.` in `X` for all `n : ℕ`,
then `Y` is a central subspace of `X`. -/
theorem corollary_3_6_a {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : NormedSpace.IsLEmbedded ℝ X) (Y : Submodule ℝ X) (hY : NormedSpace.IsLEmbedded ℝ Y)
    (hNXIP : ∀ n : ℕ, HasNXIP X Y n) :
    IsCentralSubspace X Y := by
  have := hX.completeSpace
  have : CompleteSpace Y := hY.completeSpace
  have hGC_Y : HasClassGC Y := by
    rw [hasClassGC_iff_weightedChebyshev]
    intro n _ b ρ hρ
    let F : Set Y := Set.range b
    have hF_mem : F ∈ nonemptyClosedBoundedSubsets Y :=
      mem_nonemptyClosedBoundedSubsets_iff.mpr
        ⟨Set.range_nonempty b, (Set.finite_range b).isClosed, (Set.finite_range b).isBounded⟩
    let ρ_F := rangeTupleWeight b ρ
    let c : ℝ := Finset.univ.inf' Finset.univ_nonempty ρ
    have hc_pos : 0 < c := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hρ i
    have hρ_F_ge : ∀ t : F, c ≤ ρ_F t :=
      le_rangeTupleWeight b ρ fun i ↦ Finset.inf'_le ρ (Finset.mem_univ i)
    have hρ_F_nonneg : ∀ t : F, 0 ≤ ρ_F t := fun t ↦ hc_pos.le.trans (hρ_F_ge t)
    let eTop : (⊤ : Submodule ℝ Y) ≃ₗᵢ[ℝ] Y :=
      { toLinearEquiv := Submodule.topEquiv, norm_map' := fun _ ↦ rfl }
    have htop_LEmb : NormedSpace.IsLEmbedded ℝ (⊤ : Submodule ℝ Y) :=
      eTop.isLEmbedded_iff.mpr hY
    let F_dual : Set (StrongDual ℝ (StrongDual ℝ Y)) :=
      NormedSpace.inclusionInDoubleDual ℝ Y '' F
    let ρ_dual : lp (fun _ : F_dual ↦ ℝ) ⊤ :=
      ⟨fun t ↦ ρ_F ⟨Classical.choose t.2, (Classical.choose_spec t.2).1⟩,
        memℓp_infty ⟨‖ρ_F‖, by
          rintro _ ⟨t, rfl⟩
          exact lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero ρ_F _⟩⟩
    have hρ_dual_nonneg : ∀ t : F_dual, 0 ≤ ρ_dual t := fun t ↦ hρ_F_nonneg _
    have hF_dual_mem : F_dual ∈ nonemptyClosedBoundedSubsets (StrongDual ℝ (StrongDual ℝ Y)) :=
      image_mem_nonemptyClosedBoundedSubsets (NormedSpace.inclusionInDoubleDualLi ℝ) hF_mem
    have hlsc_dual : LowerSemicontinuous (fun φ : WeakDual ℝ (StrongDual ℝ Y) ↦
        radiusFun (NormedSpace.inclusionInDoubleDual ℝ Y '' F)
          (bidualLiftFun F (weightedSupFun F ρ_F)) (WeakDual.toStrongDual φ)) := by
      have heq : (fun φ : WeakDual ℝ (StrongDual ℝ Y) ↦
          radiusFun (NormedSpace.inclusionInDoubleDual ℝ Y '' F)
            (bidualLiftFun F (weightedSupFun F ρ_F)) (WeakDual.toStrongDual φ)) =
          (fun φ : WeakDual ℝ (StrongDual ℝ Y) ↦
            weightedRadius ρ_dual (WeakDual.toStrongDual φ)) := by
        ext φ
        rw [weightedRadius_def, radiusFun_def, radiusFun_def, bidualLiftFun]
        change linIsomLiftFun (NormedSpace.inclusionInDoubleDualLi ℝ) F (weightedSupFun F ρ_F)
          (distProfile (WeakDual.toStrongDual φ)
            (NormedSpace.inclusionInDoubleDualLi ℝ '' F)) =
          weightedSupFun F_dual ρ_dual (distProfile (WeakDual.toStrongDual φ) F_dual)
        rw [linIsomLiftFun_apply, weightedSupFun_apply, weightedSupFun_apply]
        congr 1
        ext r
        have hρ_dual_apply (s : F_dual) :
            ρ_dual s = ρ_F ⟨Classical.choose s.2, (Classical.choose_spec s.2).1⟩ := rfl
        constructor
        · rintro ⟨a, rfl⟩
          let t : F_dual := ⟨NormedSpace.inclusionInDoubleDual ℝ Y a.1, ⟨a.1, a.2, rfl⟩⟩
          have hch : Classical.choose t.2 = a.1 :=
            (NormedSpace.inclusionInDoubleDualLi ℝ (E := Y)).injective
              (Classical.choose_spec t.2).2
          have ht_sub : (⟨Classical.choose t.2, (Classical.choose_spec t.2).1⟩ : F) = a :=
            Subtype.ext hch
          refine ⟨t, ?_⟩
          change ρ_dual t * _ = ρ_F a * _
          rw [hρ_dual_apply t, ht_sub]
          rfl
        · rintro ⟨t, rfl⟩
          let a : F := ⟨Classical.choose t.2, (Classical.choose_spec t.2).1⟩
          let t' : F_dual :=
            ⟨(NormedSpace.inclusionInDoubleDualLi ℝ (E := Y)) a.1, ⟨a.1, a.2, rfl⟩⟩
          have ht_eq : t' = t := Subtype.ext (Classical.choose_spec t.2).2
          refine ⟨a, ?_⟩
          change ρ_F a * distProfile (WeakDual.toStrongDual φ) F_dual t' =
            ρ_dual t * distProfile (WeakDual.toStrongDual φ) F_dual t
          rw [hρ_dual_apply t]
          exact congrArg (fun s : F_dual ↦
            ρ_F a * distProfile (WeakDual.toStrongDual φ) F_dual s) ht_eq
      rw [heq]
      exact remark_3_3_b_weakStar hF_dual_mem hρ_dual_nonneg
    obtain ⟨y₀, hy₀_cent⟩ := theorem_3_5_a hY (⊤ : Submodule ℝ Y) htop_LEmb hF_mem
      (isMonotoneRadiusFun_weightedSupFun hρ_F_nonneg)
      (isCoerciveRadiusFun_weightedSupFun hc_pos hρ_F_ge) hlsc_dual
    rw [restrictedCenters_def, Set.mem_ofPred_eq] at hy₀_cent
    obtain ⟨_, hy₀_min⟩ := hy₀_cent
    refine ⟨y₀, fun z ↦ ?_⟩
    rw [tupleWeightedSup_eq_weightedRadius_range b (fun i ↦ (hρ i).le),
      tupleWeightedSup_eq_weightedRadius_range b (fun i ↦ (hρ i).le),
      weightedRadius_def, weightedRadius_def]
    exact hy₀_min.le.trans (restrictedRadius_le_radiusFun
      (bddBelow_radiusFun_image_of_isMonotoneRadiusFun _
        (isMonotoneRadiusFun_weightedSupFun hρ_F_nonneg)) Submodule.mem_top)
  exact isCentralSubspace_of_hasClassGC_of_forall_hasNXIP hGC_Y hNXIP

/-- **Corollary 3.6(b)** (`\label{10}`, `main.tex` lines 546–547, 553): When `L_1(Σ, X)` is
$L$-embedded and `Σ' ≤ Σ` is a sub-σ-algebra, `Cent_{L_1(Σ', X)}^f(F) ≠ ∅` for every
`F ∈ ℬ(L_1(Σ, X))` and every monotone, coercive functional `f` with `r_f(·, F)` weak-$*$ lower
semicontinuous on `L_1(Σ, X)**`. -/
theorem corollary_3_6_b {Ω X : Type*} {m' : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hL1 : NormedSpace.IsLEmbedded ℝ (Lp X 1 μ))
    {F : Set (Lp X 1 μ)} (hF : F ∈ nonemptyClosedBoundedSubsets (Lp X 1 μ))
    {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ}
    (hf_mono : IsMonotoneRadiusFun f) (hf_coerc : IsCoerciveRadiusFun f)
    (hf_lsc : LowerSemicontinuous (fun φ : WeakDual ℝ (StrongDual ℝ (Lp X 1 μ)) ↦
      radiusFun (NormedSpace.inclusionInDoubleDual ℝ (Lp X 1 μ) '' F) (bidualLiftFun F f)
        (WeakDual.toStrongDual φ)))
    (hm' : m' ≤ m0) :
    (restrictedCenters (lpMeas X ℝ m' 1 μ : Set (Lp X 1 μ)) F f).Nonempty := by
  have hLpMeas : NormedSpace.IsLEmbedded ℝ (lpMeas X ℝ m' 1 μ : Submodule ℝ (Lp X 1 μ)) :=
    hL1.of_isIdempotentElem_norm_le_one
      (isIdempotentElem_condExpLp (E := X) (μ := μ) (m := m') (m0 := m0) hm' ENNReal.one_ne_top)
      (norm_condExpLp_le (E := X) (μ := μ) (m := m') (m0 := m0) hm' ENNReal.one_ne_top)
      (range_condExpLp (E := X) (μ := μ) (m := m') (m0 := m0) hm' ENNReal.one_ne_top)
  exact theorem_3_5_a hL1 (lpMeas X ℝ m' 1 μ) hLpMeas hF hf_mono hf_coerc hf_lsc

end LEmbeddedCenters

/-! ### Proposition 3.13 and Remark 3.14: Restricted `rcp` under Norm-$1$ Projections -/

section NormOneProjRCP

private lemma isClosed_range_of_idem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : X →L[ℝ] X} (hP_idem : P.comp P = P) :
    IsClosed (LinearMap.range P.toLinearMap : Set X) := by
  have heq : (LinearMap.range P.toLinearMap : Set X) =
      (ContinuousLinearMap.id ℝ X - P) ⁻¹' {0} := by
    ext x
    simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe, Set.mem_preimage,
      Set.mem_singleton_iff, sub_apply, ContinuousLinearMap.id_apply,
      sub_eq_zero]
    exact ⟨fun ⟨u, hu⟩ ↦ by rw [← hu, ← ContinuousLinearMap.comp_apply, hP_idem],
      fun hx ↦ ⟨x, hx.symm⟩⟩
  rw [heq]
  exact isClosed_singleton.preimage (ContinuousLinearMap.id ℝ X - P).continuous

/-- General norm-`1` projection inheritance criterion for restricted $f$-centers: if `P` is a
norm-`1` projection on `X`, `S_Z ⊆ range P` is nonempty, `S_Z ⊆ S_YZ`, `P(S_YZ) ⊆ S_Z`, and `F`
is bounded in `range P` with monotone `f : ℓ_∞(F) → ℝ`, then nonemptiness of restricted centers in
`S_YZ` for the pullback of `f` implies nonemptiness of `Cent_{S_Z}^f(F)`. -/
theorem norm_one_proj_restrictedCenters_nonempty {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {P : X →L[ℝ] X} (hP_idem : P.comp P = P) (hP_norm : ‖P‖ ≤ 1)
    {S_YZ : Set X} {S_Z : Set (LinearMap.range P.toLinearMap)} (hS_Z_ne : S_Z.Nonempty)
    (h_into_YZ : ∀ z ∈ S_Z, (z : X) ∈ S_YZ)
    (h_proj_in : ∀ w ∈ S_YZ, (⟨P w, ⟨w, rfl⟩⟩ : LinearMap.range P.toLinearMap) ∈ S_Z)
    {F : Set (LinearMap.range P.toLinearMap)} (hF_bdd : Bornology.IsBounded F)
    {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ} (hf_mono : IsMonotoneRadiusFun f)
    (hcenter : (restrictedCenters S_YZ ((LinearMap.range P.toLinearMap).subtypeₗᵢ '' F)
      (linIsomLiftFun (LinearMap.range P.toLinearMap).subtypeₗᵢ F f)).Nonempty) :
    (restrictedCenters S_Z F f).Nonempty := by
  let ι : LinearMap.range P.toLinearMap →ₗᵢ[ℝ] X := (LinearMap.range P.toLinearMap).subtypeₗᵢ
  let F' : Set X := ι '' F
  let f' : lp (fun _ : F' ↦ ℝ) ⊤ → ℝ := linIsomLiftFun ι F f
  have hf'_mono : IsMonotoneRadiusFun f' := linIsomLiftFun_isMonotoneRadiusFun ι hf_mono
  obtain ⟨w, hw_mem, hw_min⟩ := hcenter
  let z_proj : LinearMap.range P.toLinearMap := ⟨P w, ⟨w, rfl⟩⟩
  have hz_proj_mem : z_proj ∈ S_Z := h_proj_in w hw_mem
  have hbdd_Z := bddBelow_radiusFun_image_of_isMonotoneRadiusFun S_Z hf_mono
  have hbdd_YZ := bddBelow_radiusFun_image_of_isMonotoneRadiusFun S_YZ hf'_mono
  refine ⟨z_proj, hz_proj_mem, le_antisymm ?_ (restrictedRadius_le_radiusFun hbdd_Z hz_proj_mem)⟩
  have hrad_le : radiusFun F f z_proj ≤ radiusFun F' f' w := by
    rw [radiusFun_def, radiusFun_def]
    dsimp only [f', F']
    rw [linIsomLiftFun_apply]
    refine hf_mono (distProfile_nonneg z_proj F) fun a ↦ ?_
    change distProfile z_proj F a ≤ distProfile w F' ⟨ι a.1, ⟨a.1, a.2, rfl⟩⟩
    rw [distProfile_apply hF_bdd, distProfile_apply (ι.lipschitzWith.isBounded_image hF_bdd)]
    have hPa : P (a.1 : X) = (a.1 : X) := by
      rcases a.1.2 with ⟨u, hu⟩
      exact hu ▸ DFunLike.congr_fun hP_idem u
    change ‖P w - (a.1 : X)‖ ≤ ‖w - (a.1 : X)‖
    calc ‖P w - (a.1 : X)‖ = ‖P (w - (a.1 : X))‖ := by rw [map_sub, hPa]
      _ ≤ ‖P‖ * ‖w - (a.1 : X)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖w - (a.1 : X)‖ := mul_le_mul_of_nonneg_right hP_norm (norm_nonneg _)
      _ = ‖w - (a.1 : X)‖ := one_mul _
  have hrad_YZ_le : restrictedRadius S_YZ F' f' ≤ restrictedRadius S_Z F f := by
    refine le_restrictedRadius hS_Z_ne fun z hz ↦ ?_
    rw [← radiusFun_linIsomLiftFun_apply ι hF_bdd f z]
    exact restrictedRadius_le_radiusFun hbdd_YZ (h_into_YZ z hz)
  linarith

private lemma proj_mem_comap_of_mem_sup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : X →L[ℝ] X} (hP_idem : P.comp P = P) {Z : Submodule ℝ X}
    (hZ : Z ≤ LinearMap.range P.toLinearMap) {w : X}
    (hw : w ∈ (LinearMap.ker P.toLinearMap ⊔ Z : Submodule ℝ X)) :
    (⟨P w, ⟨w, rfl⟩⟩ : LinearMap.range P.toLinearMap) ∈
      Z.comap (LinearMap.range P.toLinearMap).subtype := by
  obtain ⟨y₀, hy₀, z₀, hz₀, hyz⟩ := Submodule.mem_sup.mp hw
  have hPz₀ : P z₀ = z₀ := by rcases hZ hz₀ with ⟨u, rfl⟩; exact DFunLike.congr_fun hP_idem u
  have hPw : P w = z₀ := by
    rw [← hyz, map_add, (show P y₀ = 0 from hy₀), hPz₀, zero_add]
  change P w ∈ Z
  rwa [hPw]

/-- **Proposition 3.13** (`\label{P2}`, `main.tex` lines 625–633): Let `P : X →L[ℝ] X` be a
norm-`1` projection (`P.comp P = P`, `‖P‖ ≤ 1`), `Y = ker P`, and `Z ≤ range P`. For any family
`ℱ` of monotone radius functionals on finite subsets of `X`, if `(X, Y + Z, ℱ(X))` has the
restricted `ℱ`-center property, then `(range P, Z, ℱ(range P))` has the restricted center
property for the pulled-back family on `range P`. -/
theorem proposition_3_12 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : X →L[ℝ] X} (hP_idem : P.comp P = P) (hP_norm : ‖P‖ ≤ 1)
    {Z : Submodule ℝ X} (hZ : Z ≤ LinearMap.range P.toLinearMap)
    {ℱ : ∀ F : Set X, Set (lp (fun _ : F ↦ ℝ) ⊤ → ℝ)}
    (hℱ : ∀ F ∈ nonemptyFiniteSubsets X, ∀ f ∈ ℱ F, IsMonotoneRadiusFun f)
    (hYZ : HasRestrictedFCenterProp
      ((LinearMap.ker P.toLinearMap ⊔ Z : Submodule ℝ X) : Set X)
      (nonemptyFiniteSubsets X) ℱ) :
    HasRestrictedFCenterProp
      ((Z.comap (LinearMap.range P.toLinearMap).subtype :
        Submodule ℝ (LinearMap.range P.toLinearMap)) : Set (LinearMap.range P.toLinearMap))
      (nonemptyFiniteSubsets (LinearMap.range P.toLinearMap))
      (fun F ↦ {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ |
        linIsomLiftFun (LinearMap.range P.toLinearMap).subtypeₗᵢ F f ∈
          ℱ ((LinearMap.range P.toLinearMap).subtype '' F)}) := by
  intro F hF f hf_mem
  rcases mem_nonemptyFiniteSubsets_iff.mp hF with ⟨hne, hfin⟩
  let ι := (LinearMap.range P.toLinearMap).subtypeₗᵢ
  have hF'_mem : ((LinearMap.range P.toLinearMap).subtype '' F) ∈ nonemptyFiniteSubsets X :=
    mem_nonemptyFiniteSubsets_iff.mpr ⟨hne.image _, hfin.image _⟩
  have hf'_mono : IsMonotoneRadiusFun (linIsomLiftFun ι F f) :=
    hℱ ((LinearMap.range P.toLinearMap).subtype '' F) hF'_mem _ hf_mem
  have hf_mono : IsMonotoneRadiusFun f := isMonotoneRadiusFun_of_linIsomLiftFun ι hf'_mono
  refine norm_one_proj_restrictedCenters_nonempty hP_idem hP_norm ⟨0, Submodule.zero_mem _⟩
    (fun z hz ↦ Submodule.mem_sup_right hz) (fun w hw ↦ proj_mem_comap_of_mem_sup hP_idem hZ hw)
    hfin.isBounded hf_mono ?_
  exact hYZ ((LinearMap.range P.toLinearMap).subtype '' F) hF'_mem (linIsomLiftFun ι F f) hf_mem

/-- **Remark 3.14(a)** (`main.tex` line 637): Under the hypotheses of Proposition 3.13, for any
fixed `F ∈ ℬ(range P)` and any family `ℱ` of monotone radius functionals on `ℓ_∞(F)`, if `F` has
`ℱ`-`rcp` in `Y + Z`, then `F` has `ℱ`-`rcp` in `Z`. -/
theorem remark_3_13_a {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : X →L[ℝ] X} (hP_idem : P.comp P = P) (hP_norm : ‖P‖ ≤ 1)
    {Z : Submodule ℝ X} (hZ : Z ≤ LinearMap.range P.toLinearMap)
    {F : Set (LinearMap.range P.toLinearMap)}
    (hF : F ∈ nonemptyClosedBoundedSubsets (LinearMap.range P.toLinearMap))
    {ℱ : Set (lp (fun _ : F ↦ ℝ) ⊤ → ℝ)} (hℱ : ∀ f ∈ ℱ, IsMonotoneRadiusFun f)
    (hYZ : ∀ f ∈ ℱ,
      (restrictedCenters ((LinearMap.ker P.toLinearMap ⊔ Z : Submodule ℝ X) : Set X)
        ((LinearMap.range P.toLinearMap).subtypeₗᵢ '' F)
        (linIsomLiftFun (LinearMap.range P.toLinearMap).subtypeₗᵢ F f)).Nonempty) :
    ∀ f ∈ ℱ,
      (restrictedCenters
        ((Z.comap (LinearMap.range P.toLinearMap).subtype :
          Submodule ℝ (LinearMap.range P.toLinearMap)) :
          Set (LinearMap.range P.toLinearMap))
        F f).Nonempty := by
  intro f hf_mem
  have hF_bdd : Bornology.IsBounded F := (mem_nonemptyClosedBoundedSubsets_iff.mp hF).2.2
  exact norm_one_proj_restrictedCenters_nonempty hP_idem hP_norm ⟨0, Submodule.zero_mem _⟩
    (fun z hz ↦ Submodule.mem_sup_right hz) (fun w hw ↦ proj_mem_comap_of_mem_sup hP_idem hZ hw)
    hF_bdd (hℱ f hf_mem) (hYZ f hf_mem)

/-- General monotone-family unit-ball version of **Remark 3.14(b)** (`main.tex` line 638): under
the hypotheses of Proposition 3.13, if `(X, B_{Y + Z}, ℬ(X))` has restricted `ℱ`-centers for a
family `ℱ` of monotone radius functionals on `ℬ(X)`, then `(range P, B_Z, ℬ(range P))` has
restricted centers for the pulled-back family on `ℬ(range P)`. -/
theorem remark_3_13_b_of_monotone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : X →L[ℝ] X} (hP_idem : P.comp P = P) (hP_norm : ‖P‖ ≤ 1)
    {Z : Submodule ℝ X} (hZ : Z ≤ LinearMap.range P.toLinearMap)
    {ℱ : ∀ F : Set X, Set (lp (fun _ : F ↦ ℝ) ⊤ → ℝ)}
    (hℱ : ∀ F ∈ nonemptyClosedBoundedSubsets X, ∀ f ∈ ℱ F, IsMonotoneRadiusFun f)
    (hYZ : HasRestrictedFCenterProp
      (Metric.closedBall (0 : X) 1 ∩ ((LinearMap.ker P.toLinearMap ⊔ Z : Submodule ℝ X) : Set X))
      (nonemptyClosedBoundedSubsets X) ℱ) :
    HasRestrictedFCenterProp
      (Metric.closedBall (0 : LinearMap.range P.toLinearMap) 1 ∩
        ((Z.comap (LinearMap.range P.toLinearMap).subtype :
          Submodule ℝ (LinearMap.range P.toLinearMap)) : Set (LinearMap.range P.toLinearMap)))
      (nonemptyClosedBoundedSubsets (LinearMap.range P.toLinearMap))
      (fun F ↦ {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ |
        linIsomLiftFun (LinearMap.range P.toLinearMap).subtypeₗᵢ F f ∈
          ℱ ((LinearMap.range P.toLinearMap).subtype '' F)}) := by
  intro F hF f hf_mem
  rcases mem_nonemptyClosedBoundedSubsets_iff.mp hF with ⟨hne, hclosed, hbdd⟩
  let ι := (LinearMap.range P.toLinearMap).subtypeₗᵢ
  have hF'_closed : IsClosed ((LinearMap.range P.toLinearMap).subtype '' F) :=
    (isClosed_range_of_idem hP_idem).isClosedEmbedding_subtypeVal.isClosedMap F hclosed
  have hF'_mem : ((LinearMap.range P.toLinearMap).subtype '' F) ∈ nonemptyClosedBoundedSubsets X :=
    mem_nonemptyClosedBoundedSubsets_iff.mpr
      ⟨hne.image _, hF'_closed, ι.lipschitzWith.isBounded_image hbdd⟩
  have hf'_mono : IsMonotoneRadiusFun (linIsomLiftFun ι F f) :=
    hℱ ((LinearMap.range P.toLinearMap).subtype '' F) hF'_mem _ hf_mem
  have hf_mono : IsMonotoneRadiusFun f := isMonotoneRadiusFun_of_linIsomLiftFun ι hf'_mono
  refine norm_one_proj_restrictedCenters_nonempty hP_idem hP_norm
    (S_YZ := Metric.closedBall (0 : X) 1 ∩
      ((LinearMap.ker P.toLinearMap ⊔ Z : Submodule ℝ X) : Set X))
    (S_Z := Metric.closedBall (0 : LinearMap.range P.toLinearMap) 1 ∩
      ((Z.comap (LinearMap.range P.toLinearMap).subtype :
        Submodule ℝ (LinearMap.range P.toLinearMap)) : Set (LinearMap.range P.toLinearMap)))
    ⟨0, Metric.mem_closedBall_self zero_le_one, Submodule.zero_mem _⟩
    (fun z hz ↦ ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1,
      Submodule.mem_sup_right hz.2⟩)
    (fun w hw ↦ ⟨by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hw_norm : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw.1
      change ‖P w‖ ≤ 1
      calc ‖P w‖ ≤ ‖P‖ * ‖w‖ := P.le_opNorm w
        _ ≤ 1 * 1 := mul_le_mul hP_norm hw_norm (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1,
      proj_mem_comap_of_mem_sup hP_idem hZ hw.2⟩)
    hbdd hf_mono ?_
  exact hYZ ((LinearMap.range P.toLinearMap).subtype '' F) hF'_mem (linIsomLiftFun ι F f) hf_mem

/-- **Remark 3.14(b)** (`main.tex` line 638): Under the hypotheses of Proposition 3.13, if
`(X, B_{Y + Z}, ℬ(X))` has the restricted Chebyshev center property (`rcp`), then
`(range P, B_Z, ℬ(range P))` has `rcp`, where `B_{Y + Z}` and `B_Z` are the closed unit balls
of `Y + Z` in `X` and `Z` in `range P`. -/
theorem remark_3_13_b {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : X →L[ℝ] X} (hP_idem : P.comp P = P) (hP_norm : ‖P‖ ≤ 1)
    {Z : Submodule ℝ X} (hZ : Z ≤ LinearMap.range P.toLinearMap)
    (hYZ : ∀ F ∈ nonemptyClosedBoundedSubsets X,
      (restrictedChebyshevCenters
        (Metric.closedBall (0 : X) 1 ∩
          ((LinearMap.ker P.toLinearMap ⊔ Z : Submodule ℝ X) : Set X)) F).Nonempty) :
    ∀ F ∈ nonemptyClosedBoundedSubsets (LinearMap.range P.toLinearMap),
      (restrictedChebyshevCenters
        (Metric.closedBall (0 : LinearMap.range P.toLinearMap) 1 ∩
          ((Z.comap (LinearMap.range P.toLinearMap).subtype :
            Submodule ℝ (LinearMap.range P.toLinearMap)) :
            Set (LinearMap.range P.toLinearMap))) F).Nonempty := by
  let ι := (LinearMap.range P.toLinearMap).subtypeₗᵢ
  have hmon := remark_3_13_b_of_monotone hP_idem hP_norm hZ
    (ℱ := fun F ↦ {weightedSupFun F (unitWeight F)})
    (fun F _ f hf ↦ by
      rcases Set.mem_singleton_iff.mp hf with rfl
      exact isMonotoneRadiusFun_weightedSupFun fun _ ↦ zero_le_one)
    (fun F hF f hf ↦ by
      rcases Set.mem_singleton_iff.mp hf with rfl
      simpa only [restrictedChebyshevCenters_def, restrictedWeightedCenters_def] using hYZ F hF)
  intro F hF
  have hmem : linIsomLiftFun ι F (weightedSupFun F (unitWeight F)) =
      weightedSupFun ((LinearMap.range P.toLinearMap).subtype '' F)
        (unitWeight ((LinearMap.range P.toLinearMap).subtype '' F)) :=
    linIsomLiftFun_weightedSupFun_unitWeight ι F
  rw [restrictedChebyshevCenters_def, restrictedWeightedCenters_def]
  exact hmon F hF (weightedSupFun F (unitWeight F)) (Set.mem_singleton_iff.mpr hmem)

end NormOneProjRCP

end Papers.arxiv_2311_15818
