module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Functional
   Ghobber-Jaming Uncertainty Principle", arXiv:2306.01014, https://arxiv.org/abs/2306.01014,
   DOI: https://doi.org/10.1134/S000143462411018X. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.PFrame.FiniteOrthonormal

/-!
# Finite $p$-Orthonormal Bases and Isometric Classification

This module formalizes the foundational definitions, examples, and isometric classification
theorems of Section 2 of K. Mahesh Krishna's *Functional Ghobber-Jaming Uncertainty Principle*
(`arXiv:2306.01014`, version `arXiv:2306.01014v1`): the basis-and-coordinate-functional
characterization of a finite $p$-orthonormal basis (`1 < p < \infty`), the coordinate expansion
and $\ell^p$-norm identity, the canonical example on $\ell^p([d])$, the characterization of all
$p$-orthonormal bases on `X` via surjective linear isometries `V : X ≃ₗᵢ[𝕜] X`, and the isometric
isomorphism between `X` and $\ell^p([n])$.

## Main declarations

* `Papers.arxiv_2306_01014.pOrthonormalBasis_iff_basis_coords`: equivalence between
  `NormedSpace.IsFinitePOrthonormalBasis` on `Fin n` and the basis-plus-coordinate-functional
  formulation.
* `Papers.arxiv_2306_01014.finiteDimensional_of_isFinitePOrthonormalBasis`,
  `Papers.arxiv_2306_01014.completeSpace_of_isFinitePOrthonormalBasis`: finite-dimensionality and
  completeness of any normed space admitting a finite $p$-orthonormal basis.
* `Papers.arxiv_2306_01014.norm_eq_norm_sum_and_sum_rpow`: coordinate expansion norm identity
  `‖x‖ = ‖∑ j, f j x • τ j‖ = (∑ j, ‖f j x‖ ^ p) ^ (1 / p)`.
* `Papers.arxiv_2306_01014.piLp_isFinitePOrthonormalBasis`,
  `Papers.arxiv_2306_01014.ell3_fin3_isFinitePOrthonormalBasis`: canonical $p$-orthonormal basis
  on $\ell^p([d])$ and concrete $3$-orthonormal basis witness on $\ell^3([3])$.
* `Papers.arxiv_2306_01014.interBasisIsometry`,
  `Papers.arxiv_2306_01014.compLinearIsometryEquiv`,
  `Papers.arxiv_2306_01014.isFinitePOrthonormalBasis_iff_exists_linearIsometryEquiv`:
  inter-basis linear isometry `V x = ∑ j, f j x • ω j` and characterization of all
  $p$-orthonormal bases on `X` via surjective linear isometries `X ≃ₗᵢ[𝕜] X`.
* `Papers.arxiv_2306_01014.equivPiLp`,
  `Papers.arxiv_2306_01014.exists_linearIsometryEquiv_piLp`: canonical surjective linear isometry
  `x ↦ ∑ j, f j x • δ_j` from `X` onto $\ell^p([n])$.

## Source correspondence

* `GHOBBER-JAMING.tex` (`arXiv:2306.01014v1`, Section 2):
  * Definition 2.1 (`\label{PONB}`, lines 136--145): `NormedSpace.IsFinitePOrthonormalBasis`,
    `Papers.arxiv_2306_01014.pOrthonormalBasis_iff_basis_coords`.
  * Expansion norm identity (lines 146--149):
    `Papers.arxiv_2306_01014.norm_eq_norm_sum_and_sum_rpow`.
  * Example 2.2 (`\label{E}`, lines 150--152):
    `Papers.arxiv_2306_01014.piLp_isFinitePOrthonormalBasis`,
    `Papers.arxiv_2306_01014.ell3_fin3_isFinitePOrthonormalBasis`.
  * Theorem 2.3 (`\label{ONB}`, lines 154--178):
    `Papers.arxiv_2306_01014.interBasisIsometry`,
    `Papers.arxiv_2306_01014.compLinearIsometryEquiv`,
    `Papers.arxiv_2306_01014.isFinitePOrthonormalBasis_iff_exists_linearIsometryEquiv`.
  * Theorem 2.4 (lines 180--185): `Papers.arxiv_2306_01014.equivPiLp`,
    `Papers.arxiv_2306_01014.exists_linearIsometryEquiv_piLp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01014

open PaperLib
open scoped BigOperators ENNReal

section BasicResults

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A pair `(f, τ)` of continuous linear functionals `f : Fin n → StrongDual 𝕜 X` and vectors
`τ : Fin n → X` is a $p$-orthonormal basis (`1 < p < ∞`) for `X` if and only if `1 < p`, `τ` is a
linear basis for `X` whose coordinate functionals are `f`, every `f j` and `τ j` has norm `1`, and
`‖∑ j, a j • τ j‖ = (∑ j, ‖a j‖ ^ p) ^ (1 / p)` for every `a : Fin n → 𝕜`. -/
theorem pOrthonormalBasis_iff_basis_coords {n : ℕ} (p : ℝ)
    (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) :
    NormedSpace.IsFinitePOrthonormalBasis p f τ ↔
      1 < p ∧
      (∃ b : Module.Basis (Fin n) 𝕜 X,
        (∀ j : Fin n, b j = τ j) ∧
        (∀ j : Fin n, ∀ x : X, b.repr x j = f j x) ∧
        (∀ j : Fin n, ‖f j‖ = 1 ∧ ‖τ j‖ = 1) ∧
        (∀ a : Fin n → 𝕜, ‖∑ j : Fin n, a j • τ j‖ = (∑ j : Fin n, ‖a j‖ ^ p) ^ (1 / p))) := by
  constructor
  · intro hfτ
    exact ⟨hfτ.one_lt, hfτ.basis, hfτ.basis_apply, fun j x ↦ hfτ.basis_repr_apply x j,
      fun j ↦ ⟨hfτ.norm_dual j, hfτ.norm_vec j⟩, hfτ.norm_sum_smul⟩
  · rintro ⟨hp, b, hb_vec, hb_repr, hnorm1, hlp⟩
    have hτ_eq : τ = b := funext fun j ↦ (hb_vec j).symm
    have hli : LinearIndependent 𝕜 τ := by
      rw [hτ_eq]
      exact b.linearIndependent
    have hspan : Submodule.span 𝕜 (Set.range τ) = ⊤ := by
      rw [hτ_eq]
      exact b.span_eq
    have hbio : ∀ j k : Fin n, f j (τ k) = if j = k then 1 else 0 := fun j k ↦ by
      rw [← hb_repr j (τ k), ← hb_vec k, b.repr_self, Finsupp.single_apply]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk, Ne.symm hjk]
    exact (NormedSpace.isFinitePOrthonormalBasis_iff p f τ).mpr
      ⟨hp, hli, hspan, hbio, hnorm1, hlp⟩

/-- Every normed space admitting a finite $p$-orthonormal basis is finite-dimensional. -/
theorem finiteDimensional_of_isFinitePOrthonormalBasis {n : ℕ} {p : ℝ}
    {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ) :
    FiniteDimensional 𝕜 X :=
  hfτ.finiteDimensional

/-- Every normed space admitting a finite $p$-orthonormal basis is complete (a Banach space). -/
theorem completeSpace_of_isFinitePOrthonormalBasis {n : ℕ} {p : ℝ}
    {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ) :
    CompleteSpace X :=
  hfτ.completeSpace

/-- For a $p$-orthonormal basis `(f, τ)` of `X` and any `x : X`,
`‖x‖ = ‖∑ j, f j x • τ j‖` and `‖∑ j, f j x • τ j‖ = (∑ j, ‖f j x‖ ^ p) ^ (1 / p)`. -/
theorem norm_eq_norm_sum_and_sum_rpow {n : ℕ} {p : ℝ}
    {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ) (x : X) :
    ‖x‖ = ‖∑ j : Fin n, f j x • τ j‖ ∧
      ‖∑ j : Fin n, f j x • τ j‖ = (∑ j : Fin n, ‖f j x‖ ^ p) ^ (1 / p) :=
  ⟨congrArg norm (hfτ.sum_repr x).symm, hfτ.norm_sum_smul (fun j ↦ f j x)⟩

/-- The canonical coordinate functionals `NormedSpace.piLpCoordCLM p 𝕜 (Fin d)` and standard unit
basis vectors `NormedSpace.piLpBasisFun p 𝕜 (Fin d)` form a $p$-orthonormal basis for
`PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ 𝕜)` whenever `1 < p`. -/
theorem piLp_isFinitePOrthonormalBasis (d : ℕ) {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    NormedSpace.IsFinitePOrthonormalBasis p
      (NormedSpace.piLpCoordCLM p 𝕜 (Fin d))
      (NormedSpace.piLpBasisFun p 𝕜 (Fin d)) :=
  NormedSpace.isFinitePOrthonormalBasis_piLp hp 𝕜 (Fin d)

/-- Concrete non-Hilbert witness on `ℓ^3([3])` over `ℝ` admitting a $3$-orthonormal basis. -/
theorem ell3_fin3_isFinitePOrthonormalBasis :
    ∃ (p : ℝ) (_ : Fact (1 ≤ ENNReal.ofReal p))
      (f : Fin 3 → StrongDual ℝ (PiLp (ENNReal.ofReal p) (fun _ : Fin 3 ↦ ℝ)))
      (τ : Fin 3 → PiLp (ENNReal.ofReal p) (fun _ : Fin 3 ↦ ℝ)),
      NormedSpace.IsFinitePOrthonormalBasis p f τ := by
  let _ : Fact (1 ≤ ENNReal.ofReal 3) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
  exact ⟨3, inferInstance, NormedSpace.piLpCoordCLM 3 ℝ (Fin 3),
    NormedSpace.piLpBasisFun 3 ℝ (Fin 3),
    piLp_isFinitePOrthonormalBasis 3 (by norm_num)⟩

end BasicResults

section IsometricClassification

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Given two $p$-orthonormal bases `(f, τ)` and `(g, ω)` of `X` indexed by `Fin n`, the
surjective linear isometry `V : X ≃ₗᵢ[𝕜] X` sending `x` to `∑ j, f j x • ω j` with inverse
`y ↦ ∑ j, g j y • τ j`. -/
def interBasisIsometry {n : ℕ} {p : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω) :
    X ≃ₗᵢ[𝕜] X where
  toFun := fun x ↦ ∑ j : Fin n, f j x • ω j
  invFun := fun y ↦ ∑ j : Fin n, g j y • τ j
  map_add' := fun x y ↦ by
    simp only [map_add, add_smul, Finset.sum_add_distrib]
  map_smul' := fun c x ↦ by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, smul_smul]
  left_inv := fun x ↦ by
    dsimp only
    have hcalc : ∑ k : Fin n, g k (∑ j : Fin n, f j x • ω j) • τ k =
        ∑ k : Fin n, f k x • τ k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hgω.apply_sum_smul (fun j ↦ f j x) k]
    rw [hcalc, hfτ.sum_repr]
  right_inv := fun y ↦ by
    dsimp only
    have hcalc : ∑ k : Fin n, f k (∑ j : Fin n, g j y • τ j) • ω k =
        ∑ k : Fin n, g k y • ω k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hfτ.apply_sum_smul (fun j ↦ g j y) k]
    rw [hcalc, hgω.sum_repr]
  norm_map' := fun x ↦ by
    change ‖∑ j : Fin n, f j x • ω j‖ = ‖x‖
    rw [hgω.norm_sum_smul (fun j ↦ f j x), ← hfτ.norm_eq_sum_rpow x]

/-- Evaluation of `interBasisIsometry` on `x : X`. -/
@[simp, grind =]
lemma interBasisIsometry_apply {n : ℕ} {p : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω) (x : X) :
    interBasisIsometry hfτ hgω x = ∑ j : Fin n, f j x • ω j := by
  rw [interBasisIsometry]
  rfl

/-- The inverse of `interBasisIsometry hfτ hgω` is `interBasisIsometry hgω hfτ`. -/
@[simp, grind =]
lemma interBasisIsometry_symm {n : ℕ} {p : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω) :
    (interBasisIsometry hfτ hgω).symm = interBasisIsometry hgω hfτ := by
  ext y
  rw [interBasisIsometry, interBasisIsometry]
  rfl

/-- `interBasisIsometry hfτ hgω` maps `τ j` to `ω j`. -/
lemma interBasisIsometry_apply_basis {n : ℕ} {p : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω) (j : Fin n) :
    interBasisIsometry hfτ hgω (τ j) = ω j := by
  rw [interBasisIsometry_apply]
  have hterm : (fun k : Fin n ↦ f k (τ j) • ω k) = fun k : Fin n ↦ if k = j then ω j else 0 := by
    ext k
    rw [hfτ.apply_basis]
    by_cases hjk : k = j
    · subst hjk; simp
    · simp [hjk]
  rw [hterm, Finset.sum_ite_eq' Finset.univ j (fun _ ↦ ω j)]
  simp

/-- Precomposing `f j` with `(interBasisIsometry hfτ hgω).symm` recovers `g j`. -/
lemma interBasisIsometry_comp_symm {n : ℕ} {p : ℝ}
    {f g : Fin n → StrongDual 𝕜 X} {τ ω : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hgω : NormedSpace.IsFinitePOrthonormalBasis p g ω) (j : Fin n) :
    (f j).comp (interBasisIsometry hfτ hgω).symm.toLinearIsometry.toContinuousLinearMap =
      g j := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, interBasisIsometry_symm,
    interBasisIsometry_apply]
  exact hfτ.apply_sum_smul (fun k ↦ g k x) j

/-- Pushing forward a $p$-orthonormal basis `(f, τ)` along a surjective linear isometry
`V : X ≃ₗᵢ[𝕜] Y` produces a $p$-orthonormal basis `(j ↦ f j ∘ V⁻¹, j ↦ V (τ j))` on `Y`. -/
theorem compLinearIsometryEquiv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {n : ℕ} {p : ℝ} {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ) (V : X ≃ₗᵢ[𝕜] Y) :
    NormedSpace.IsFinitePOrthonormalBasis p
      (fun j ↦ (f j).comp V.symm.toLinearIsometry.toContinuousLinearMap)
      (fun j ↦ V (τ j)) := by
  let g : Fin n → StrongDual 𝕜 Y :=
    fun j ↦ (f j).comp V.symm.toLinearIsometry.toContinuousLinearMap
  let ω : Fin n → Y := fun j ↦ V (τ j)
  have hli : LinearIndependent 𝕜 ω :=
    hfτ.linearIndependent.map' V.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr V.injective)
  have hspan : Submodule.span 𝕜 (Set.range ω) = ⊤ := by
    have hrange : Set.range ω = V.toLinearEquiv.toLinearMap '' Set.range τ := by
      ext y
      simp only [ω, Set.mem_range, Set.mem_image, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨τ j, ⟨j, rfl⟩, rfl⟩
      · rintro ⟨x, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩
    rw [hrange, ← Submodule.map_span, hfτ.span_eq, Submodule.map_top, LinearEquiv.range]
  have hbio : ∀ j k : Fin n, g j (ω k) = if j = k then 1 else 0 := fun j k ↦ by
    simp only [g, ω, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, V.symm_apply_apply, hfτ.apply_basis]
  have hω_norm : ∀ j : Fin n, ‖ω j‖ = 1 := fun j ↦ by
    rw [V.norm_map, hfτ.norm_vec j]
  have hg_norm : ∀ j : Fin n, ‖g j‖ = 1 := fun j ↦ by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
      rw [one_mul]
      calc
        ‖g j y‖ = ‖f j (V.symm y)‖ := rfl
        _ ≤ ‖f j‖ * ‖V.symm y‖ := (f j).le_opNorm (V.symm y)
        _ = 1 * ‖y‖ := by rw [hfτ.norm_dual j, V.symm.norm_map]
        _ = ‖y‖ := one_mul ‖y‖
    · calc
        (1 : ℝ) = ‖g j (ω j)‖ := by simp [hbio j j]
        _ ≤ ‖g j‖ * ‖ω j‖ := (g j).le_opNorm (ω j)
        _ = ‖g j‖ := by rw [hω_norm j, mul_one]
  have hlp : ∀ a : Fin n → 𝕜, ‖∑ j : Fin n, a j • ω j‖ = (∑ j : Fin n, ‖a j‖ ^ p) ^ (1 / p) :=
    fun a ↦ by
      have hsum : ∑ j : Fin n, a j • ω j = V (∑ j : Fin n, a j • τ j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact (V.map_smul (a j) (τ j)).symm
      rw [hsum, V.norm_map, hfτ.norm_sum_smul a]
  exact (NormedSpace.isFinitePOrthonormalBasis_iff p g ω).mpr
    ⟨hfτ.one_lt, hli, hspan, hbio, fun j ↦ ⟨hg_norm j, hω_norm j⟩, hlp⟩

/-- Given a $p$-orthonormal basis `(f, τ)` for `X`, a pair `(g, ω)` is a $p$-orthonormal basis
for `X` if and only if there exists a surjective linear isometry `V : X ≃ₗᵢ[𝕜] X` such that
`g j = f j ∘ V⁻¹` and `ω j = V (τ j)` for all `j : Fin n`. -/
theorem isFinitePOrthonormalBasis_iff_exists_linearIsometryEquiv {n : ℕ} {p : ℝ}
    {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (g : Fin n → StrongDual 𝕜 X) (ω : Fin n → X) :
    NormedSpace.IsFinitePOrthonormalBasis p g ω ↔
      ∃ V : X ≃ₗᵢ[𝕜] X,
        (∀ j : Fin n, g j = (f j).comp V.symm.toLinearIsometry.toContinuousLinearMap) ∧
        (∀ j : Fin n, ω j = V (τ j)) := by
  constructor
  · intro hgω
    refine ⟨interBasisIsometry hfτ hgω, fun j ↦ ?_, fun j ↦ ?_⟩
    · exact (interBasisIsometry_comp_symm hfτ hgω j).symm
    · exact (interBasisIsometry_apply_basis hfτ hgω j).symm
  · rintro ⟨V, hg, hω⟩
    have hcomp := compLinearIsometryEquiv hfτ V
    have hg_eq : (fun j ↦ (f j).comp V.symm.toLinearIsometry.toContinuousLinearMap) = g :=
      funext fun j ↦ (hg j).symm
    have hω_eq : (fun j ↦ V (τ j)) = ω := funext fun j ↦ (hω j).symm
    rwa [hg_eq, hω_eq] at hcomp

/-- Canonical surjective linear isometry `V : X ≃ₗᵢ[𝕜] PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ 𝕜)`
associated to a $p$-orthonormal basis `(f, τ)`, sending `x` to `∑ j, f j x • δ_j` with inverse
`a ↦ ∑ j, a j • τ j`. -/
def equivPiLp {n : ℕ} {p : ℝ} {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ) [Fact (1 ≤ ENNReal.ofReal p)] :
    X ≃ₗᵢ[𝕜] PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ 𝕜) where
  toFun := fun x ↦ ∑ j : Fin n, f j x • NormedSpace.piLpBasisFun p 𝕜 (Fin n) j
  invFun := fun a ↦ ∑ j : Fin n, NormedSpace.piLpCoordCLM p 𝕜 (Fin n) j a • τ j
  map_add' := fun x y ↦ by
    simp only [map_add, add_smul, Finset.sum_add_distrib]
  map_smul' := fun c x ↦ by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, smul_smul]
  left_inv := fun x ↦ by
    dsimp only
    have hpi := piLp_isFinitePOrthonormalBasis (𝕜 := 𝕜) n hfτ.one_lt
    have hcalc :
        ∑ k : Fin n,
          NormedSpace.piLpCoordCLM p 𝕜 (Fin n) k
            (∑ j : Fin n, f j x • NormedSpace.piLpBasisFun p 𝕜 (Fin n) j) • τ k =
        ∑ k : Fin n, f k x • τ k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hpi.apply_sum_smul (fun j ↦ f j x) k]
    rw [hcalc, hfτ.sum_repr]
  right_inv := fun a ↦ by
    dsimp only
    have hpi := piLp_isFinitePOrthonormalBasis (𝕜 := 𝕜) n hfτ.one_lt
    have hcalc :
        ∑ k : Fin n,
          f k (∑ j : Fin n, NormedSpace.piLpCoordCLM p 𝕜 (Fin n) j a • τ j) •
            NormedSpace.piLpBasisFun p 𝕜 (Fin n) k =
        ∑ k : Fin n,
          NormedSpace.piLpCoordCLM p 𝕜 (Fin n) k a • NormedSpace.piLpBasisFun p 𝕜 (Fin n) k :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [hfτ.apply_sum_smul (fun j ↦ NormedSpace.piLpCoordCLM p 𝕜 (Fin n) j a) k]
    rw [hcalc, hpi.sum_repr]
  norm_map' := fun x ↦ by
    have hpi := piLp_isFinitePOrthonormalBasis (𝕜 := 𝕜) n hfτ.one_lt
    change ‖∑ j : Fin n, f j x • NormedSpace.piLpBasisFun p 𝕜 (Fin n) j‖ = ‖x‖
    rw [hpi.norm_sum_smul (fun j ↦ f j x), ← hfτ.norm_eq_sum_rpow x]

/-- Coordinate evaluation of `equivPiLp hfτ` at `k : Fin n`. -/
@[simp, grind =]
lemma equivPiLp_apply {n : ℕ} {p : ℝ} {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ) [Fact (1 ≤ ENNReal.ofReal p)]
    (x : X) (k : Fin n) :
    equivPiLp hfτ x k = f k x := by
  have hpi := piLp_isFinitePOrthonormalBasis (𝕜 := 𝕜) n hfτ.one_lt
  rw [← NormedSpace.piLpCoordCLM_apply p 𝕜 (Fin n) k (equivPiLp hfτ x)]
  have hexp : equivPiLp hfτ x = ∑ j : Fin n, f j x • NormedSpace.piLpBasisFun p 𝕜 (Fin n) j := by
    rw [equivPiLp]
    rfl
  rw [hexp]
  exact hpi.apply_sum_smul (fun j ↦ f j x) k

/-- Inverse evaluation of `equivPiLp hfτ` on `a : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ 𝕜)`. -/
@[simp, grind =]
lemma equivPiLp_symm_apply {n : ℕ} {p : ℝ} {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ) [Fact (1 ≤ ENNReal.ofReal p)]
    (a : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ 𝕜)) :
    (equivPiLp hfτ).symm a = ∑ j : Fin n, a j • τ j := by
  have hexp : (equivPiLp hfτ).symm a =
      ∑ j : Fin n, NormedSpace.piLpCoordCLM p 𝕜 (Fin n) j a • τ j := by
    rw [equivPiLp]
    rfl
  rw [hexp]
  simp only [NormedSpace.piLpCoordCLM_apply]

/-- If `X` admits a $p$-orthonormal basis `(f, τ)` indexed by `Fin n`, then `X` is linearly
isometrically isomorphic to `ℓ^p([n])`. -/
theorem exists_linearIsometryEquiv_piLp {n : ℕ} {p : ℝ}
    {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X}
    (hfτ : NormedSpace.IsFinitePOrthonormalBasis p f τ) [Fact (1 ≤ ENNReal.ofReal p)] :
    Nonempty (X ≃ₗᵢ[𝕜] PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ 𝕜)) :=
  ⟨equivPiLp hfτ⟩

end IsometricClassification

end Papers.arxiv_2306_01014
