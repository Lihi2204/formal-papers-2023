module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Marcos R. do Carmo, Marcos S.
   Ferreira, "On the invariant subspace problem via universal Toeplitz operators on the Hardy
   space $H^{2}(\\mathbb{D}^{2})$", arXiv:2309.03427v1, https://arxiv.org/abs/2309.03427v1, DOI:
   https://doi.org/10.1007/s00574-024-00386-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.Beurling
public import PaperLib.Analysis.InvariantSubspace.Universal

import TauCeti.Analysis.Fourier.Hardy.Index

/-!
# Universal Operators, Caradus Criterion, Perturbations, and 1D Toeplitz Examples

This module formalizes under standard Lean axioms the introductory operator-theoretic criteria
and one-dimensional Hardy-space universality results from `arXiv:2309.03427`
(`main.tex`, Sections 1, 2.2, and 3):

1. **Nonzero-operator universality characterization** (`isUniversal_iff_forall_ne_zero`):
   on any separable infinite-dimensional complex Hilbert space, Rota universality against all
   bounded operators is equivalent to universality against all nonzero bounded operators.
2. **Caradus universality criterion** (`not_finiteDimensional_of_not_finiteDimensional_ker`,
   `isUniversal_of_surjective_of_not_finiteDimensional_ker`,
   `isUniversal_of_range_eq_top_of_not_finiteDimensional_ker`): every surjective bounded operator
   with infinite-dimensional kernel on a separable complex Hilbert space is universal.
3. **Rota's infinite-multiplicity backward shift** (`kerRotaBackwardShiftEquiv`,
   `range_rotaBackwardShift_eq_top`): isometric identification of the kernel with the fiber space
   and full-range property of `ContinuousLinearMap.rotaBackwardShift`.
4. **Bounded-below operators, adjoint surjectivity, and small scalar translations**
   (`isClosed_range_and_ker_eq_bot_of_exists_norm_le`, `surjective_adjoint_of_exists_norm_le`,
   `exists_pos_inCaradusClass_add_smul_id`, `exists_pos_isUniversal_add_smul_id`): operators
   bounded below have closed range, trivial kernel, and surjective adjoint; Caradus-class
   operators remain in the Caradus class (hence universal on separable spaces) under sufficiently
   small scalar perturbations $U + \mu I$.
5. **1D analytic Toeplitz adjoint universality and atomic singular inner witnesses**
   (`separableSpace_hardySpace`, `not_finiteDimensional_hardySpace`,
   `inCaradusClass_adjoint_toeplitz_of_isUnit`, `isUniversal_adjoint_toeplitz_of_isUnit`,
   `isUnit_of_isInnerMultiplier`, `mem_hardyMultiplierAlgebra_atomicSingularInner`,
   `isUnit_atomicSingularInner`,
   `not_finiteDimensional_ker_adjoint_toeplitz_atomicSingularInner`,
   `inCaradusClass_adjoint_toeplitz_atomicSingularInner`,
   `isUniversal_adjoint_toeplitz_atomicSingularInner`): Cowen–Gallardo-Gutiérrez universality of
   $t_\varphi^*$ for $L^\infty$-invertible analytic symbols with infinite-dimensional adjoint
   kernel, instantiated unconditionally on every atomic singular inner symbol $S_a$ ($a > 0$).
6. **One-dimensional unilateral shift contrast**
   (`isProperNonzeroClosedInvariant_range_hardyShift`, `ker_adjoint_hardyShift_eq_span`,
   `finrank_ker_adjoint_hardyShift`, `not_inCaradusClass_adjoint_hardyShift`,
   `not_isUniversal_adjoint_hardyShift`): the range $z H^2(\mathbb{D})$ of `TauCeti.hardyShift` is
   a proper nonzero closed invariant subspace, whereas `hardyShift†` has $1$-dimensional kernel
   and is therefore neither in the Caradus class nor universal.

## Main declarations

- `Papers.«arxiv-2309.03427».isUniversal_iff_forall_ne_zero`
- `Papers.«arxiv-2309.03427».not_finiteDimensional_of_not_finiteDimensional_ker`,
  `Papers.«arxiv-2309.03427».isUniversal_of_surjective_of_not_finiteDimensional_ker`,
  `Papers.«arxiv-2309.03427».isUniversal_of_range_eq_top_of_not_finiteDimensional_ker`
- `Papers.«arxiv-2309.03427».kerRotaBackwardShiftEquiv`,
  `Papers.«arxiv-2309.03427».kerRotaBackwardShiftEquiv_apply`,
  `Papers.«arxiv-2309.03427».coe_kerRotaBackwardShiftEquiv_symm_apply`,
  `Papers.«arxiv-2309.03427».range_rotaBackwardShift_eq_top`
- `Papers.«arxiv-2309.03427».isClosed_range_and_ker_eq_bot_of_exists_norm_le`,
  `Papers.«arxiv-2309.03427».surjective_adjoint_of_exists_norm_le`,
  `Papers.«arxiv-2309.03427».exists_pos_inCaradusClass_add_smul_id`,
  `Papers.«arxiv-2309.03427».exists_pos_isUniversal_add_smul_id`
- `Papers.«arxiv-2309.03427».separableSpace_hardySpace`,
  `Papers.«arxiv-2309.03427».not_finiteDimensional_hardySpace`,
  `Papers.«arxiv-2309.03427».inCaradusClass_adjoint_toeplitz_of_isUnit`,
  `Papers.«arxiv-2309.03427».isUniversal_adjoint_toeplitz_of_isUnit`,
  `Papers.«arxiv-2309.03427».isUnit_of_isInnerMultiplier`,
  `Papers.«arxiv-2309.03427».mem_hardyMultiplierAlgebra_atomicSingularInner`,
  `Papers.«arxiv-2309.03427».isUnit_atomicSingularInner`,
  `Papers.«arxiv-2309.03427».not_finiteDimensional_ker_adjoint_toeplitz_atomicSingularInner`,
  `Papers.«arxiv-2309.03427».inCaradusClass_adjoint_toeplitz_atomicSingularInner`,
  `Papers.«arxiv-2309.03427».isUniversal_adjoint_toeplitz_atomicSingularInner`
- `Papers.«arxiv-2309.03427».isProperNonzeroClosedInvariant_range_hardyShift`,
  `Papers.«arxiv-2309.03427».ker_adjoint_hardyShift_eq_span`,
  `Papers.«arxiv-2309.03427».finrank_ker_adjoint_hardyShift`,
  `Papers.«arxiv-2309.03427».not_inCaradusClass_adjoint_hardyShift`,
  `Papers.«arxiv-2309.03427».not_isUniversal_adjoint_hardyShift`

## Source correspondence

`main.tex` (`arXiv:2309.03427`):
- Section 1, Definition 1 (lines 48–50): `isUniversal_iff_forall_ne_zero`.
- Section 1, Theorem 2 (Caradus criterion, lines 54–61):
  `not_finiteDimensional_of_not_finiteDimensional_ker`,
  `isUniversal_of_surjective_of_not_finiteDimensional_ker`,
  `isUniversal_of_range_eq_top_of_not_finiteDimensional_ker`.
- Section 1, Rota shift discussion (lines 63–71): `kerRotaBackwardShiftEquiv`,
  `range_rotaBackwardShift_eq_top`.
- Section 1, Theorem 3 (Cowen–Gallardo-Gutiérrez 1D Toeplitz criterion, lines 73–76):
  `separableSpace_hardySpace`, `not_finiteDimensional_hardySpace`,
  `inCaradusClass_adjoint_toeplitz_of_isUnit`, `isUniversal_adjoint_toeplitz_of_isUnit`,
  and atomic singular inner witness `isUniversal_adjoint_toeplitz_atomicSingularInner`.
- Section 2.2, 1D forward/backward shift contrast (line 162):
  `isProperNonzeroClosedInvariant_range_hardyShift`, `ker_adjoint_hardyShift_eq_span`,
  `finrank_ker_adjoint_hardyShift`, `not_inCaradusClass_adjoint_hardyShift`,
  `not_isUniversal_adjoint_hardyShift`.
- Section 3, small scalar perturbation discussion citing `[Cowen, Thm. 2]`
  (line 183): `isClosed_range_and_ker_eq_bot_of_exists_norm_le`,
  `surjective_adjoint_of_exists_norm_le`, `exists_pos_inCaradusClass_add_smul_id`,
  `exists_pos_isUniversal_add_smul_id`.
-/

open MeasureTheory Module Submodule Topology TopologicalSpace
open scoped ENNReal NNReal InnerProduct InnerProductSpace

namespace Papers.arxiv_2309_03427
public noncomputable section

/-! ### 1. Nonzero-Operator Characterization of Universality -/

section NonzeroUniversality
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SeparableSpace H]

/-- On a separable infinite-dimensional complex Hilbert space $H$, an operator
$U \in \mathcal{B}(H)$ is universal in Rota's sense if and only if every nonzero operator
$A \in \mathcal{B}(H)$ has a nonzero scalar multiple continuously similar to $U|_M$ on some closed
$U$-invariant subspace $M$. -/
theorem isUniversal_iff_forall_ne_zero (hinf : ¬ FiniteDimensional ℂ H) (U : H →L[ℂ] H) :
    U.IsUniversal ↔
      ∀ A : H →L[ℂ] H, A ≠ 0 →
        ∃ (c : ℂ) (_ : c ≠ 0) (M : Submodule ℂ H) (_ : U.IsClosedInvariantSubspace M)
          (X : H ≃L[ℂ] M), ∀ x : H, U (X x : H) = c • (X (A x) : H) := by
  rw [U.isUniversal_iff]
  refine ⟨fun h A _ ↦ h A, fun h A ↦ ?_⟩
  by_cases hA : A = 0
  · subst hA
    have : Nontrivial H := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact hinf inferInstance
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
    let A₁ : H →L[ℂ] H := (innerSL ℂ x₀).smulRight x₀
    have hA₁_ne : A₁ ≠ 0 := fun h0 ↦ by
      have hx := congrArg (fun T : H →L[ℂ] H ↦ T x₀) h0
      have hne : ⟪x₀, x₀⟫_ℂ • x₀ ≠ 0 := smul_ne_zero (inner_self_ne_zero.mpr hx₀) hx₀
      exact hne (by simpa [A₁] using hx)
    let K : Submodule ℂ H := A₁.ker
    have : CompleteSpace K := A₁.isClosed_ker.completeSpace_coe
    have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
    have hK_inf : ¬ FiniteDimensional ℂ K := fun hfin ↦ by
      have : FiniteDimensional ℂ K := hfin
      let P : H →ₗ[ℂ] K × ℂ :=
        K.orthogonalProjectionOnto.toLinearMap.prod (innerSL ℂ x₀).toLinearMap
      have hP_inj : Function.Injective P := fun u v huv ↦ by
        have hdiff : P (u - v) = 0 := by rw [map_sub, huv, sub_self]
        have h1 : K.orthogonalProjectionOnto (u - v) = 0 := congrArg Prod.fst hdiff
        have h2 : ⟪x₀, u - v⟫_ℂ = 0 := congrArg Prod.snd hdiff
        have hmem : u - v ∈ K := by
          change ⟪x₀, u - v⟫_ℂ • x₀ = 0
          rw [h2, zero_smul]
        have hproj : (K.orthogonalProjectionOnto (u - v) : H) = u - v := by
          rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u - v, hmem⟩]
        exact sub_eq_zero.mp (by rw [← hproj, h1, Submodule.coe_zero])
      exact hinf (Module.Finite.of_injective P hP_inj)
    obtain ⟨W⟩ := ContinuousLinearMap.exists_linearIsometryEquiv_of_separable H K hinf hK_inf
    obtain ⟨c, hc, M, hM, X, hinter⟩ := h A₁ hA₁_ne
    have hM_cl : IsClosed (M : Set H) ∧ M ∈ Module.End.invtSubmodule U.toLinearMap :=
      (U.isClosedInvariantSubspace_iff M).mp hM
    let K_M : Submodule ℂ M := K.map X.toLinearMap
    let M₀ : Submodule ℂ H := K_M.map M.subtype
    have hKM_cl : IsClosed (K_M : Set M) := by
      change IsClosed (X '' (K : Set H))
      exact X.toHomeomorph.isClosed_image.mpr A₁.isClosed_ker
    have hM₀_cl : IsClosed (M₀ : Set H) :=
      hM_cl.1.isClosedEmbedding_subtypeVal.isClosedMap _ hKM_cl
    have hM₀_ker : ∀ y ∈ M₀, U y = 0 := by
      rintro _ ⟨_, ⟨x, hxK, rfl⟩, rfl⟩
      have hAx : A₁ x = 0 := hxK
      change U (X x : H) = 0
      rw [hinter x, hAx, map_zero, Submodule.coe_zero, smul_zero]
    have hM₀_inv : U.IsClosedInvariantSubspace M₀ :=
      (U.isClosedInvariantSubspace_iff M₀).mpr ⟨hM₀_cl, fun y hy ↦ by
        rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, hM₀_ker y hy]
        exact M₀.zero_mem⟩
    have hmemM (y : M₀) : y.1 ∈ M := by
      rcases y.2 with ⟨z, -, hzy⟩; exact hzy ▸ z.2
    have hmemK (y : M₀) : X.symm ⟨y.1, hmemM y⟩ ∈ K := by
      rcases y.2 with ⟨z, ⟨x, hxK, hzx⟩, hzy⟩
      have hz_eq : ⟨y.1, hmemM y⟩ = z := Subtype.ext hzy.symm
      rw [hz_eq, ← hzx]
      simpa using hxK
    let eKM₀ : K ≃L[ℂ] M₀ :=
      { toFun := fun k ↦ ⟨(X (k : H) : H), ⟨X (k : H), ⟨(k : H), k.2, rfl⟩, rfl⟩⟩
        invFun := fun y ↦ ⟨X.symm ⟨y.1, hmemM y⟩, hmemK y⟩
        map_add' := fun k₁ k₂ ↦ Subtype.ext (by simp)
        map_smul' := fun s k ↦ Subtype.ext (by simp)
        left_inv := fun k ↦ Subtype.ext (X.symm_apply_apply k.1)
        right_inv := fun y ↦ Subtype.ext (by simp)
        continuous_toFun :=
          (continuous_subtype_val.comp (X.continuous.comp continuous_subtype_val)).subtype_mk _
        continuous_invFun :=
          (X.symm.continuous.comp (continuous_subtype_val.subtype_mk hmemM)).subtype_mk hmemK }
    let X₀ : H ≃L[ℂ] M₀ := W.toContinuousLinearEquiv.trans eKM₀
    refine ⟨1, one_ne_zero, M₀, hM₀_inv, X₀, fun x ↦ ?_⟩
    rw [hM₀_ker (X₀ x : H) (X₀ x).2, zero_apply, map_zero,
      Submodule.coe_zero, smul_zero]
  · exact h A hA

end NonzeroUniversality

/-! ### 2. Caradus Universality Criterion -/

section CaradusFiniteDim
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Any bounded linear operator with infinite-dimensional kernel forces the ambient complex normed
space to be infinite-dimensional. -/
theorem not_finiteDimensional_of_not_finiteDimensional_ker {U : H →L[ℂ] H}
    (hker : ¬ FiniteDimensional ℂ U.ker) : ¬ FiniteDimensional ℂ H := fun hfin ↦ by
  have : FiniteDimensional ℂ H := hfin
  exact hker inferInstance

end CaradusFiniteDim

section CaradusCriterion
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SeparableSpace H]

/-- Caradus's universality criterion: on a separable complex Hilbert space $H$, every surjective
bounded linear operator $U \in \mathcal{B}(H)$ with infinite-dimensional kernel is universal. -/
theorem isUniversal_of_surjective_of_not_finiteDimensional_ker {U : H →L[ℂ] H}
    (hker : ¬ FiniteDimensional ℂ U.ker) (hsurj : Function.Surjective U) : U.IsUniversal :=
  ContinuousLinearMap.InCaradusClass.isUniversal
    (not_finiteDimensional_of_not_finiteDimensional_ker hker)
    ((U.inCaradusClass_iff).mpr ⟨hsurj, hker⟩)

/-- Range-top formulation of Caradus's universality criterion: on a separable complex Hilbert
space $H$, if $\ker U$ is infinite-dimensional and $\mathrm{ran}(U) = \top$, then $U$ is
universal. -/
theorem isUniversal_of_range_eq_top_of_not_finiteDimensional_ker {U : H →L[ℂ] H}
    (hker : ¬ FiniteDimensional ℂ U.ker) (hrange : U.range = ⊤) : U.IsUniversal :=
  isUniversal_of_surjective_of_not_finiteDimensional_ker hker (LinearMap.range_eq_top.mp hrange)

end CaradusCriterion

/-! ### 3. Rota's Infinite-Multiplicity Backward Shift -/

section RotaShift
variable (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]

private lemma eq_single_zero_of_mem_ker_rotaBackwardShift
    {x : lp (fun _ : ℕ ↦ H) 2} (hx : x ∈ (ContinuousLinearMap.rotaBackwardShift H).ker) :
    x = lp.single 2 0 (x 0) := by
  have h0 : ContinuousLinearMap.rotaBackwardShift H x = 0 := hx
  ext n
  cases n with
  | zero => simp [lp.single_apply]
  | succ k =>
    have hkx : x (k + 1) = 0 := by
      simpa using congrArg (fun y : lp (fun _ : ℕ ↦ H) 2 ↦ y k) h0
    simp [lp.single_apply, hkx]

/-- Linear isometric equivalence identifying the kernel of Rota's infinite-multiplicity backward
shift on $\ell^2(\mathbb{N}; H)$ with the zeroth coordinate space $H$. -/
def kerRotaBackwardShiftEquiv : (ContinuousLinearMap.rotaBackwardShift H).ker ≃ₗᵢ[ℂ] H where
  toFun x := (x : lp (fun _ : ℕ ↦ H) 2) 0
  invFun v := ⟨lp.single 2 0 v, by
    rw [LinearMap.mem_ker]
    ext n
    simp [ContinuousLinearMap.rotaBackwardShift_apply, lp.single_apply]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Subtype.ext (eq_single_zero_of_mem_ker_rotaBackwardShift H x.2).symm
  right_inv v := by simp [lp.single_apply]
  norm_map' x := by
    rw [← Submodule.norm_coe x,
      ← lp.norm_single (E := fun _ : ℕ ↦ H) (p := 2) (zero_lt_one.trans_le Fact.out) 0]
    exact congrArg norm (eq_single_zero_of_mem_ker_rotaBackwardShift H x.2).symm

@[simp, grind =]
theorem kerRotaBackwardShiftEquiv_apply (x : (ContinuousLinearMap.rotaBackwardShift H).ker) :
    kerRotaBackwardShiftEquiv H x = (x : lp (fun _ : ℕ ↦ H) 2) 0 := by exact rfl

@[simp, grind =]
theorem coe_kerRotaBackwardShiftEquiv_symm_apply (v : H) :
    ((kerRotaBackwardShiftEquiv H).symm v : lp (fun _ : ℕ ↦ H) 2) = lp.single 2 0 v := by
  exact rfl

/-- Rota's infinite-multiplicity backward shift on $\ell^2(\mathbb{N}; H)$ has full range $\top$. -/
theorem range_rotaBackwardShift_eq_top :
    (ContinuousLinearMap.rotaBackwardShift H).range = ⊤ :=
  LinearMap.range_eq_top.mpr fun y ↦
    ⟨ContinuousLinearMap.rotaForwardShift H y,
      ContinuousLinearMap.rotaBackwardShift_rotaForwardShift_apply H y⟩

end RotaShift

/-! ### 4. Bounded-Below Operators, Adjoint Surjectivity, and Small Scalar Perturbations -/

section BoundedBelowAndPerturbation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every bounded linear operator $T \in \mathcal{B}(H)$ bounded below by $\delta \|x\| \le \|T x\|$
for some $\delta > 0$ has closed range and trivial kernel. -/
theorem isClosed_range_and_ker_eq_bot_of_exists_norm_le {T : H →L[ℂ] H}
    (hT : ∃ δ > 0, ∀ x : H, δ * ‖x‖ ≤ ‖T x‖) :
    IsClosed (T.range : Set H) ∧ T.ker = ⊥ := by
  obtain ⟨δ, hδ, hbound⟩ := hT
  have hanti : AntilipschitzWith ⟨δ⁻¹, inv_nonneg.mpr hδ.le⟩ T :=
    AntilipschitzWith.of_le_mul_dist fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      change ‖x - y‖ ≤ δ⁻¹ * ‖T (x - y)‖
      rw [← mul_le_mul_iff_right₀ hδ, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
      exact hbound (x - y)
  exact ⟨by rw [LinearMap.coe_range]; exact hanti.isClosed_range T.uniformContinuous,
    LinearMap.ker_eq_bot.mpr hanti.injective⟩

/-- If $T \in \mathcal{B}(H)$ is bounded below on a complex Hilbert space $H$, then its Hilbert
adjoint $T^\dagger$ is surjective. -/
theorem surjective_adjoint_of_exists_norm_le {T : H →L[ℂ] H}
    (hT : ∃ δ > 0, ∀ x : H, δ * ‖x‖ ≤ ‖T x‖) :
    Function.Surjective (T†) := by
  obtain ⟨hcl, hker⟩ := isClosed_range_and_ker_eq_bot_of_exists_norm_le hT
  have : CompleteSpace T.range := hcl.completeSpace_coe
  have hT_ker : T.rangeRestrict.ker = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    have hx' : x ∈ T.ker := congrArg Subtype.val hx
    rwa [hker] at hx'
  let e : H ≃L[ℂ] T.range := ContinuousLinearEquiv.ofBijective T.rangeRestrict hT_ker
    (LinearMap.range_eq_top.mpr Set.rangeFactorization_surjective)
  have hT_eq : T = T.range.subtypeL.comp e.toContinuousLinearMap := by ext x; rfl
  intro y
  let z : T.range := ((e.symm.toContinuousLinearMap)†) y
  refine ⟨(z : H), ?_⟩
  have hadj := congrArg ContinuousLinearMap.adjoint hT_eq
  rw [ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL] at hadj
  have hid : ((e.toContinuousLinearMap)†).comp ((e.symm.toContinuousLinearMap)†) =
      ContinuousLinearMap.id ℂ H := by
    rw [← ContinuousLinearMap.adjoint_comp]
    have hcomp : e.symm.toContinuousLinearMap.comp e.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ H := by ext x; simp
    rw [hcomp, ContinuousLinearMap.adjoint_id]
  have hz_apply := congrArg (fun L : H →L[ℂ] H ↦ L (z : H)) hadj
  rw [ContinuousLinearMap.comp_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z] at hz_apply
  exact hz_apply.trans (congrArg (fun L : H →L[ℂ] H ↦ L y) hid)

private lemma exists_rightInverse_of_surjective {U : H →L[ℂ] H} (hsurj : Function.Surjective U) :
    ∃ R : H →L[ℂ] H, ∀ x : H, U (R x) = x := by
  have : CompleteSpace U.ker := U.isClosed_ker.completeSpace_coe
  have : CompleteSpace (U.ker)ᗮ := (Submodule.isClosed_orthogonal U.ker).completeSpace_coe
  let U_orth : (U.ker)ᗮ →L[ℂ] H := U.comp (U.ker)ᗮ.subtypeL
  have hU_ker : U_orth.ker = ⊥ := eq_bot_iff.mpr fun ⟨x, hx_orth⟩ hx_ker ↦
    Subtype.ext (inner_self_eq_zero.mp (hx_orth x hx_ker))
  have hU_range : U_orth.range = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨x, rfl⟩ := hsurj y
    refine ⟨⟨x - U.ker.starProjection x, Submodule.sub_starProjection_mem_orthogonal x⟩, ?_⟩
    have hker0 : U (U.ker.starProjection x) = 0 := Submodule.starProjection_apply_mem U.ker x
    simp [U_orth, map_sub, hker0]
  let e_orth := ContinuousLinearEquiv.ofBijective U_orth hU_ker hU_range
  exact ⟨(U.ker)ᗮ.subtypeL.comp e_orth.symm.toContinuousLinearMap,
    fun x ↦ e_orth.apply_symm_apply x⟩

/-- Stability of the Caradus class under small scalar translations: if $U \in \mathcal{B}(H)$
belongs to the Caradus class, then there exists $\varepsilon > 0$ such that $U + \mu I$ belongs to
the Caradus class for all $\mu \in \mathbb{C}$ with $\|\mu\| < \varepsilon$. -/
theorem exists_pos_inCaradusClass_add_smul_id {U : H →L[ℂ] H} (hU : U.InCaradusClass) :
    ∃ ε > 0, ∀ μ : ℂ, ‖μ‖ < ε → (U + μ • ContinuousLinearMap.id ℂ H).InCaradusClass := by
  obtain ⟨hsurj, hker⟩ := (U.inCaradusClass_iff).mp hU
  obtain ⟨R, hUR⟩ := exists_rightInverse_of_surjective hsurj
  have hR1_pos : 0 < ‖R‖ + 1 := by positivity
  refine ⟨(‖R‖ + 1)⁻¹, inv_pos.mpr hR1_pos, fun μ hμ ↦ ?_⟩
  let T : H →L[ℂ] H := (-μ) • R
  have hT_lt : ‖T‖ < 1 := by
    calc ‖T‖ = ‖μ‖ * ‖R‖ := by simp [T, norm_smul]
      _ ≤ ‖μ‖ * (‖R‖ + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg μ)
      _ < (‖R‖ + 1)⁻¹ * (‖R‖ + 1) := mul_lt_mul_of_pos_right hμ hR1_pos
      _ = 1 := inv_mul_cancel₀ hR1_pos.ne'
  have h1T_pos : 0 < 1 - ‖T‖ := sub_pos.mpr hT_lt
  have hgeom : Summable (fun k : ℕ ↦ ‖T‖ ^ k) :=
    summable_geometric_of_lt_one (norm_nonneg T) hT_lt
  have hTk_norm (x : H) (k : ℕ) : ‖(T ^ k) x‖ ≤ ‖T‖ ^ k * ‖x‖ := by
    cases k with
    | zero => simp
    | succ n =>
      exact ((T ^ (n + 1)).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (norm_pow_le' T (Nat.succ_pos n)) (norm_nonneg x))
  have hsum (x : H) : Summable (fun k : ℕ ↦ (T ^ k) x) :=
    Summable.of_norm_bounded (hgeom.mul_right ‖x‖) (hTk_norm x)
  let SLM : H →ₗ[ℂ] H :=
    { toFun := fun x ↦ ∑' k : ℕ, (T ^ k) x
      map_add' := fun x y ↦ by
        simp only [map_add]; exact (hsum x).tsum_add (hsum y)
      map_smul' := fun c x ↦ by
        simp only [map_smul, RingHom.id_apply]; exact ((hsum x).hasSum.const_smul c).tsum_eq }
  let S : H →L[ℂ] H := SLM.mkContinuous (1 - ‖T‖)⁻¹ fun x ↦ by
    have hsum_norm : Summable (fun k : ℕ ↦ ‖(T ^ k) x‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hTk_norm x) (hgeom.mul_right ‖x‖)
    calc ‖SLM x‖ ≤ ∑' k : ℕ, ‖(T ^ k) x‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℕ, ‖T‖ ^ k * ‖x‖ :=
          hsum_norm.tsum_le_tsum (hTk_norm x) (hgeom.mul_right ‖x‖)
      _ = (∑' k : ℕ, ‖T‖ ^ k) * ‖x‖ := tsum_mul_right
      _ = (1 - ‖T‖)⁻¹ * ‖x‖ := by
          rw [tsum_geometric_of_lt_one (norm_nonneg T) hT_lt]
  have hS_id (x : H) : S x + μ • R (S x) = x := by
    have hstep : S x = x + T (S x) := by
      conv_lhs =>
        rw [show S x = ∑' k : ℕ, (T ^ k) x from rfl, (hsum x).tsum_eq_zero_add, pow_zero,
          one_apply_eq_self]
      conv_rhs => rw [show S x = ∑' k : ℕ, (T ^ k) x from rfl, T.map_tsum (hsum x)]
      congr 1
      exact tsum_congr fun k ↦ by rw [pow_succ', mul_apply_eq_comp]
    have hTS : T (S x) = -(μ • R (S x)) := by
      dsimp only [T]; rw [neg_smul, neg_apply, smul_apply]
    rw [hTS] at hstep
    exact eq_sub_iff_add_eq.mp (by rwa [sub_eq_add_neg])
  refine ((U + μ • ContinuousLinearMap.id ℂ H).inCaradusClass_iff).mpr ⟨?_, ?_⟩
  · intro y
    refine ⟨R (S y), ?_⟩
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, hUR]
    exact hS_id y
  · intro hfin
    have : FiniteDimensional ℂ (U + μ • ContinuousLinearMap.id ℂ H).ker := hfin
    have hS_ker (x : U.ker) : S (x : H) ∈ (U + μ • ContinuousLinearMap.id ℂ H).ker := by
      rw [LinearMap.mem_ker]
      simp only [ContinuousLinearMap.coe_coe, add_apply, smul_apply, ContinuousLinearMap.id_apply]
      calc U (S (x : H)) + μ • S (x : H)
          = U (S (x : H)) + μ • U (R (S (x : H))) := by rw [hUR]
        _ = U (S (x : H) + μ • R (S (x : H))) := by rw [map_add, map_smul]
        _ = U (x : H) := by rw [hS_id (x : H)]
        _ = 0 := x.2
    let ι : U.ker →ₗ[ℂ] (U + μ • ContinuousLinearMap.id ℂ H).ker :=
      { toFun := fun x ↦ ⟨S (x : H), hS_ker x⟩
        map_add' := fun x y ↦ Subtype.ext (S.map_add x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (S.map_smul c x.1) }
    have hι_inj : Function.Injective ι := fun x₁ x₂ h₁₂ ↦ by
      have hSeq : S (x₁ : H) = S (x₂ : H) := congrArg Subtype.val h₁₂
      apply Subtype.ext
      rw [← hS_id (x₁ : H), hSeq, hS_id (x₂ : H)]
    exact hker (FiniteDimensional.of_injective ι hι_inj)

/-- Cowen–Gallardo-Gutiérrez small-translation universality theorem: if $U \in \mathcal{B}(H)$ on a
separable complex Hilbert space $H$ satisfies the Caradus criterion, then there exists
$\varepsilon > 0$ such that $U + \mu I$ is universal for every $\mu \in \mathbb{C}$ with
$\|\mu\| < \varepsilon$. -/
theorem exists_pos_isUniversal_add_smul_id [SeparableSpace H] {U : H →L[ℂ] H}
    (hU : U.InCaradusClass) :
    ∃ ε > 0, ∀ μ : ℂ, ‖μ‖ < ε → (U + μ • ContinuousLinearMap.id ℂ H).IsUniversal := by
  obtain ⟨ε, hε, hC⟩ := exists_pos_inCaradusClass_add_smul_id hU
  refine ⟨ε, hε, fun μ hμ ↦ ?_⟩
  obtain ⟨hsurj, hker⟩ := ((U + μ • ContinuousLinearMap.id ℂ H).inCaradusClass_iff).mp (hC μ hμ)
  exact isUniversal_of_surjective_of_not_finiteDimensional_ker hker hsurj

end BoundedBelowAndPerturbation

/-! ### 5. Cowen–Gallardo-Gutiérrez 1D Toeplitz Universality and Atomic Singular Inner Witness -/

section OneDimToeplitz

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT

/-- The boundary Hardy space $H^2(\mathbb{T})$ (`TauCeti.HardySpace`) is separable. -/
theorem separableSpace_hardySpace : SeparableSpace TauCeti.HardySpace := by
  have : SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) := ContinuousLinearMap.separableSpace_lp_nat
  obtain ⟨s, hs_count, hs_dense⟩ := exists_countable_dense (lp (fun _ : ℕ ↦ ℂ) 2)
  exact ⟨⟨TauCeti.hardyBasis.repr.symm '' s, hs_count.image _,
    TauCeti.hardyBasis.repr.symm.surjective.denseRange.dense_image
      TauCeti.hardyBasis.repr.symm.continuous hs_dense⟩⟩

/-- The boundary Hardy space $H^2(\mathbb{T})$ (`TauCeti.HardySpace`) is infinite-dimensional over
$\mathbb{C}$. -/
theorem not_finiteDimensional_hardySpace : ¬ FiniteDimensional ℂ TauCeti.HardySpace :=
  fun hfin ↦ by
    have : FiniteDimensional ℂ TauCeti.HardySpace := hfin
    exact ContinuousLinearMap.not_finiteDimensional_lp_nat
      (LinearEquiv.finiteDimensional TauCeti.hardyBasis.repr.toLinearEquiv)

private lemma exists_pos_norm_le_toeplitz_of_isUnit {φ : LinfT}
    (hφ : φ ∈ TauCeti.hardyMultiplierAlgebra) (hunit : IsUnit φ) :
    ∃ δ > 0, ∀ f : TauCeti.HardySpace, δ * ‖f‖ ≤ ‖TauCeti.toeplitz φ f‖ := by
  rcases hunit with ⟨u, rfl⟩
  let ψ : LinfT := ↑u⁻¹
  have hmul : ψ * (u : LinfT) = 1 := u.inv_mul
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
    have h10 : (1 : LinfT) = 0 := by rw [← hmul, h0, zero_mul]
    have he0 : TauCeti.toeplitz (1 : LinfT) (TauCeti.hardyBasis 0) = TauCeti.hardyBasis 0 := by
      have halg : (1 : LinfT) = algebraMap ℂ LinfT 1 := (map_one _).symm
      rw [halg, TauCeti.toeplitz_algebraMap, one_smul, ContinuousLinearMap.id_apply]
    rw [h10, map_zero, zero_apply] at he0
    exact TauCeti.hardyBasis.orthonormal.ne_zero 0 he0.symm
  have hψ_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ_ne
  refine ⟨‖ψ‖⁻¹, inv_pos.mpr hψ_pos, fun f ↦ ?_⟩
  rw [inv_mul_le_iff₀ hψ_pos]
  have hf_eq : (f : L2T) = Lp.multiplicationOperator ψ (TauCeti.toeplitz (u : LinfT) f : L2T) := by
    rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hφ f,
      ← ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_comp_multiplicationOperator,
      hmul]
    have h1 : Lp.multiplicationOperator (E := ℂ) (1 : LinfT) =
        ContinuousLinearMap.id ℂ L2T := by
      simpa using Lp.multiplicationOperator_algebraMap (E := ℂ) (μ := μT) (1 : ℂ)
    rw [h1, ContinuousLinearMap.id_apply]
  calc ‖f‖ = ‖(f : L2T)‖ := (Submodule.norm_coe f).symm
    _ = ‖Lp.multiplicationOperator ψ (TauCeti.toeplitz (u : LinfT) f : L2T)‖ :=
        congrArg norm hf_eq
    _ ≤ ‖ψ‖ * ‖(TauCeti.toeplitz (u : LinfT) f : L2T)‖ :=
        Lp.norm_multiplicationOperator_apply_le ψ _
    _ = ‖ψ‖ * ‖TauCeti.toeplitz (u : LinfT) f‖ := by rw [Submodule.norm_coe]

/-- For any analytic multiplier $\varphi \in H^\infty(\mathbb{T})$ that is invertible in
$L^\infty(\mathbb{T})$ and whose adjoint Toeplitz operator $T_\varphi^\dagger$ has
infinite-dimensional kernel, $T_\varphi^\dagger$ belongs to the Caradus class on
$H^2(\mathbb{T})$. -/
theorem inCaradusClass_adjoint_toeplitz_of_isUnit
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hφ : φ ∈ TauCeti.hardyMultiplierAlgebra) (hunit : IsUnit φ)
    (hker : ¬ FiniteDimensional ℂ ((TauCeti.toeplitz φ)†).ker) :
    ((TauCeti.toeplitz φ)†).InCaradusClass :=
  (((TauCeti.toeplitz φ)†).inCaradusClass_iff).mpr
    ⟨surjective_adjoint_of_exists_norm_le (exists_pos_norm_le_toeplitz_of_isUnit hφ hunit), hker⟩

/-- Cowen–Gallardo-Gutiérrez 1D Toeplitz universality criterion: if
$\varphi \in H^\infty(\mathbb{T})$ is invertible in $L^\infty(\mathbb{T})$ and
$\ker(T_\varphi^\dagger)$ is infinite-dimensional, then $T_\varphi^\dagger$ is a universal operator
on $H^2(\mathbb{T})$. -/
theorem isUniversal_adjoint_toeplitz_of_isUnit
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hφ : φ ∈ TauCeti.hardyMultiplierAlgebra) (hunit : IsUnit φ)
    (hker : ¬ FiniteDimensional ℂ ((TauCeti.toeplitz φ)†).ker) :
    ((TauCeti.toeplitz φ)†).IsUniversal := by
  have : SeparableSpace TauCeti.HardySpace := separableSpace_hardySpace
  obtain ⟨hsurj, hker'⟩ :=
    (((TauCeti.toeplitz φ)†).inCaradusClass_iff).mp
      (inCaradusClass_adjoint_toeplitz_of_isUnit hφ hunit hker)
  exact isUniversal_of_surjective_of_not_finiteDimensional_ker hker' hsurj

/-- Every inner multiplier $\theta \in H^\infty(\mathbb{T})$ is invertible in
$L^\infty(\mathbb{T})$, with inverse $\theta^*$. -/
theorem isUnit_of_isInnerMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ) :
    IsUnit θ := by
  refine isUnit_iff_exists_inv.mpr ⟨star θ, Lp.ext ?_⟩
  filter_upwards [Lp.coeFn_mul θ (star θ), Lp.coeFn_star θ, hθ.ae_norm_eq_one,
    Lp.coeFn_one (E := ℂ) (μ := μT)] with t hmul hst hnorm h1
  rw [hmul, Pi.mul_apply, hst, Pi.star_apply, RCLike.star_def, Complex.mul_conj',
    hnorm, h1, Pi.one_apply]
  simp

/-- Every atomic singular inner function $S_a$ ($a \ge 0$) belongs to the analytic multiplier
algebra $H^\infty(\mathbb{T})$. -/
theorem mem_hardyMultiplierAlgebra_atomicSingularInner {a : ℝ} (ha : 0 ≤ a) :
    TauCeti.atomicSingularInner a ∈ TauCeti.hardyMultiplierAlgebra :=
  (TauCeti.isInnerMultiplier_atomicSingularInner a ha).mem_hardyMultiplierAlgebra

/-- Every atomic singular inner function $S_a$ ($a \ge 0$) is a unit in $L^\infty(\mathbb{T})$. -/
theorem isUnit_atomicSingularInner {a : ℝ} (ha : 0 ≤ a) :
    IsUnit (TauCeti.atomicSingularInner a) :=
  isUnit_of_isInnerMultiplier (TauCeti.isInnerMultiplier_atomicSingularInner a ha)

private lemma inner_toeplitz_atomicSingularInner {b : ℝ} (hb : 0 ≤ b)
    (x y : TauCeti.HardySpace) :
    ⟪TauCeti.toeplitz (TauCeti.atomicSingularInner b) x,
      TauCeti.toeplitz (TauCeti.atomicSingularInner b) y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (LinearMap.norm_map_iff_inner_map_map
    (TauCeti.toeplitz (TauCeti.atomicSingularInner b)).toLinearMap).mp
      (TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier
        (TauCeti.isInnerMultiplier_atomicSingularInner b hb)) x y

private lemma range_toeplitz_atomicSingularInner_ne_top {δ : ℝ} (hδ : 0 < δ) :
    (TauCeti.toeplitz (TauCeti.atomicSingularInner δ)).range ≠ ⊤ := fun htop ↦ by
  have hθ := TauCeti.isInnerMultiplier_atomicSingularInner δ hδ.le
  let w₀ : Metric.ball (0 : ℂ) 1 := ⟨0, by simp⟩
  let k₀ : TauCeti.HardySpace := TauCeti.HardySpace.reproducingKernel w₀
  obtain ⟨x, hx⟩ : k₀ ∈ (TauCeti.toeplitz (TauCeti.atomicSingularInner δ)).range := by
    rw [htop]; exact Submodule.mem_top
  have hx' : TauCeti.toeplitz (TauCeti.atomicSingularInner δ) x = k₀ := hx
  have hadj_eq : ((TauCeti.toeplitz (TauCeti.atomicSingularInner δ))†) k₀ = x :=
    ext_inner_left ℂ fun u ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, ← hx']
      exact inner_toeplitz_atomicSingularInner hδ.le u x
  have hnorm1 : ‖((TauCeti.toeplitz (TauCeti.atomicSingularInner δ))†) k₀‖ = ‖k₀‖ := by
    rw [hadj_eq, ← TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier hθ x, hx']
  have hdisk0 : (TauCeti.toeplitz (TauCeti.atomicSingularInner δ)
      (TauCeti.hardyBasis 0)).diskFunction (w₀ : ℂ) = Complex.exp (-(δ : ℂ)) := by
    rw [TauCeti.diskFunction_toeplitz_atomicSingularInner δ hδ.le (TauCeti.hardyBasis 0)
      (by simp [w₀]), TauCeti.HardySpace.diskFunction_hardyBasis]
    simp [w₀]
  have hnorm2 : ‖((TauCeti.toeplitz (TauCeti.atomicSingularInner δ))†) k₀‖ =
      Real.exp (-δ) * ‖k₀‖ := by
    rw [TauCeti.adjoint_toeplitz_reproducingKernel hθ.mem_hardyMultiplierAlgebra w₀, hdisk0,
      norm_smul, Complex.norm_conj, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
  have hk₀_pos : 0 < ‖k₀‖ := norm_pos_iff.mpr (TauCeti.HardySpace.reproducingKernel_ne_zero w₀)
  have hexp_lt : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)
  have hlt : Real.exp (-δ) * ‖k₀‖ < 1 * ‖k₀‖ := mul_lt_mul_of_pos_right hexp_lt hk₀_pos
  linarith

private lemma toeplitz_atomicSingularInner_comp {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (f : TauCeti.HardySpace) :
    TauCeti.toeplitz (TauCeti.atomicSingularInner (b + c)) f =
      TauCeti.toeplitz (TauCeti.atomicSingularInner b)
        (TauCeti.toeplitz (TauCeti.atomicSingularInner c) f) := by
  have hc_mem := (TauCeti.mem_hardyMultiplierAlgebra_iff _).mp
    (mem_hardyMultiplierAlgebra_atomicSingularInner hc)
  rw [TauCeti.atomicSingularInner_add hb hc, ← ContinuousLinearMap.comp_apply,
    TauCeti.toeplitz_comp_of_analytic _ _ hc_mem]

/-- For every $a > 0$, the adjoint Toeplitz operator $T_{S_a}^\dagger$ of the atomic singular inner
function $S_a$ has infinite-dimensional kernel in $H^2(\mathbb{T})$. -/
theorem not_finiteDimensional_ker_adjoint_toeplitz_atomicSingularInner {a : ℝ} (ha : 0 < a) :
    ¬ FiniteDimensional ℂ ((TauCeti.toeplitz (TauCeti.atomicSingularInner a))†).ker :=
  fun hfin ↦ by
    let K := ((TauCeti.toeplitz (TauCeti.atomicSingularInner a))†).ker
    have : FiniteDimensional ℂ K := hfin
    let m : ℕ := Module.finrank ℂ K
    let δ : ℝ := a / ((m : ℝ) + 1)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hδ : 0 < δ := div_pos ha hm1_pos
    let Rδ := (TauCeti.toeplitz (TauCeti.atomicSingularInner δ)).range
    have : CompleteSpace Rδ :=
      (TauCeti.isClosed_range_toeplitz_of_isInnerMultiplier
        (TauCeti.isInnerMultiplier_atomicSingularInner δ hδ.le)).completeSpace_coe
    have hRδ_orth_ne : Rδᗮ ≠ ⊥ := fun hbot ↦
      range_toeplitz_atomicSingularInner_ne_top hδ <| by
        change Rδ = ⊤
        rw [← Submodule.orthogonal_orthogonal Rδ, hbot, Submodule.bot_orthogonal_eq_top]
    obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hRδ_orth_ne
    let v₀ : TauCeti.HardySpace := ((‖u₀‖⁻¹ : ℝ) : ℂ) • u₀
    have hv₀_orth : v₀ ∈ Rδᗮ := Rδᗮ.smul_mem _ hu₀_mem
    have hv₀_norm : ‖v₀‖ = 1 := by
      dsimp only [v₀]
      rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀_ne)]
    let vec (k : ℕ) : TauCeti.HardySpace :=
      TauCeti.toeplitz (TauCeti.atomicSingularInner ((k : ℝ) * δ)) v₀
    have hvec_ker (k : Fin (m + 1)) : vec k ∈ K := by
      rw [LinearMap.mem_ker]
      refine ext_inner_right ℂ fun f ↦ ?_
      rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      let r : ℕ := m - (k : ℕ)
      have ha_split : a = (k : ℝ) * δ + (δ + (r : ℝ) * δ) := by
        have hkr : (k : ℕ) + r = m := Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.2)
        have hkrR : (k : ℝ) + (r : ℝ) = (m : ℝ) := by exact_mod_cast hkr
        calc a = δ * ((m : ℝ) + 1) := (div_mul_cancel₀ a hm1_pos.ne').symm
          _ = δ * ((k : ℝ) + (r : ℝ) + 1) := by rw [hkrR]
          _ = (k : ℝ) * δ + (δ + (r : ℝ) * δ) := by ring
      have hkδ : 0 ≤ (k : ℝ) * δ := by positivity
      have hrδ : 0 ≤ (r : ℝ) * δ := by positivity
      have hSa : TauCeti.toeplitz (TauCeti.atomicSingularInner a) f =
          TauCeti.toeplitz (TauCeti.atomicSingularInner ((k : ℝ) * δ))
            (TauCeti.toeplitz (TauCeti.atomicSingularInner δ)
              (TauCeti.toeplitz (TauCeti.atomicSingularInner ((r : ℝ) * δ)) f)) := by
        rw [ha_split, toeplitz_atomicSingularInner_comp hkδ (add_nonneg hδ.le hrδ),
          toeplitz_atomicSingularInner_comp hδ.le hrδ]
      dsimp only [vec]
      rw [hSa, inner_toeplitz_atomicSingularInner hkδ]
      exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal Rδ v₀).mp hv₀_orth _ ⟨_, rfl⟩)
    let fam (k : Fin (m + 1)) : K := ⟨vec k, hvec_ker k⟩
    have horth : Orthonormal ℂ fam := by
      refine orthonormal_iff_ite.mpr fun i j ↦ ?_
      change ⟪vec i, vec j⟫_ℂ = if i = j then 1 else 0
      split_ifs with hije
      · rw [hije, inner_self_eq_norm_sq_to_K,
          TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier
            (TauCeti.isInnerMultiplier_atomicSingularInner _ (by positivity)),
          hv₀_norm]
        simp
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hije) with hij | hij
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
          have hj_split : ((j : ℕ) : ℝ) * δ = ((i : ℕ) : ℝ) * δ + (δ + (d : ℝ) * δ) := by
            have hjd : ((j : ℕ) : ℝ) = ((i : ℕ) : ℝ) + 1 + (d : ℝ) := by
              rw [hd]; push_cast; ring
            rw [hjd]; ring
          have hiδ : 0 ≤ ((i : ℕ) : ℝ) * δ := by positivity
          have hdδ : 0 ≤ (d : ℝ) * δ := by positivity
          dsimp only [vec]
          rw [hj_split, toeplitz_atomicSingularInner_comp hiδ (add_nonneg hδ.le hdδ),
            toeplitz_atomicSingularInner_comp hδ.le hdδ,
            inner_toeplitz_atomicSingularInner hiδ]
          exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal Rδ v₀).mp hv₀_orth _ ⟨_, rfl⟩)
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
          have hi_split : ((i : ℕ) : ℝ) * δ = ((j : ℕ) : ℝ) * δ + (δ + (d : ℝ) * δ) := by
            have hid : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) + 1 + (d : ℝ) := by
              rw [hd]; push_cast; ring
            rw [hid]; ring
          have hjδ : 0 ≤ ((j : ℕ) : ℝ) * δ := by positivity
          have hdδ : 0 ≤ (d : ℝ) * δ := by positivity
          dsimp only [vec]
          rw [hi_split, toeplitz_atomicSingularInner_comp hjδ (add_nonneg hδ.le hdδ),
            toeplitz_atomicSingularInner_comp hδ.le hdδ,
            inner_toeplitz_atomicSingularInner hjδ]
          exact (Submodule.mem_orthogonal Rδ v₀).mp hv₀_orth _ ⟨_, rfl⟩
    have hcard := horth.linearIndependent.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    change m + 1 ≤ m at hcard
    omega

/-- For every $a > 0$, the adjoint Toeplitz operator $T_{S_a}^\dagger$ of the atomic singular inner
function $S_a$ belongs to the Caradus class on $H^2(\mathbb{T})$. -/
theorem inCaradusClass_adjoint_toeplitz_atomicSingularInner {a : ℝ} (ha : 0 < a) :
    ((TauCeti.toeplitz (TauCeti.atomicSingularInner a))†).InCaradusClass :=
  inCaradusClass_adjoint_toeplitz_of_isUnit
    (mem_hardyMultiplierAlgebra_atomicSingularInner ha.le)
    (isUnit_atomicSingularInner ha.le)
    (not_finiteDimensional_ker_adjoint_toeplitz_atomicSingularInner ha)

/-- For every $a > 0$, the adjoint Toeplitz operator $T_{S_a}^\dagger$ of the atomic singular inner
function $S_a$ is a universal operator on $H^2(\mathbb{T})$. -/
theorem isUniversal_adjoint_toeplitz_atomicSingularInner {a : ℝ} (ha : 0 < a) :
    ((TauCeti.toeplitz (TauCeti.atomicSingularInner a))†).IsUniversal :=
  isUniversal_adjoint_toeplitz_of_isUnit
    (mem_hardyMultiplierAlgebra_atomicSingularInner ha.le)
    (isUnit_atomicSingularInner ha.le)
    (not_finiteDimensional_ker_adjoint_toeplitz_atomicSingularInner ha)

end OneDimToeplitz

/-! ### 6. One-Dimensional Unilateral Shift Contrast -/

section HardyShiftContrast

/-- The range $z H^2(\mathbb{T})$ of the unilateral forward shift `TauCeti.hardyShift` is a proper
nonzero closed invariant subspace for `TauCeti.hardyShift`. -/
theorem isProperNonzeroClosedInvariant_range_hardyShift :
    TauCeti.hardyShift.IsProperNonzeroClosedInvariant TauCeti.hardyShift.range := by
  rw [ContinuousLinearMap.isProperNonzeroClosedInvariant_iff,
    ContinuousLinearMap.isClosedInvariantSubspace_iff]
  refine ⟨⟨?_, fun f _ ↦ ⟨f, rfl⟩⟩, fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · rw [LinearMap.coe_range]
    exact TauCeti.isometry_hardyShift.isClosedEmbedding.isClosed_range
  · have hmem : TauCeti.hardyBasis 1 ∈ TauCeti.hardyShift.range :=
      ⟨TauCeti.hardyBasis 0, TauCeti.hardyShift_hardyBasis 0⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact TauCeti.hardyBasis.orthonormal.ne_zero 1 hmem
  · have he0 : TauCeti.hardyBasis 0 ∈ (Submodule.span ℂ {TauCeti.hardyBasis 0})ᗮ := by
      rw [← TauCeti.range_toeplitz_fourierLp_one, ← TauCeti.hardyShift_def]
      change TauCeti.hardyBasis 0 ∈ TauCeti.hardyShift.range
      rw [htop]; exact Submodule.mem_top
    have h0 := (Submodule.mem_orthogonal _ _).mp he0 (TauCeti.hardyBasis 0)
      (Submodule.mem_span_singleton_self _)
    exact TauCeti.hardyBasis.orthonormal.ne_zero 0 (inner_self_eq_zero.mp h0)

/-- The kernel of the backward shift `TauCeti.hardyShift†` on $H^2(\mathbb{T})$ is spanned by the
zeroth Fourier mode `TauCeti.hardyBasis 0`. -/
theorem ker_adjoint_hardyShift_eq_span :
    ((TauCeti.hardyShift)†).ker = Submodule.span ℂ {TauCeti.hardyBasis 0} := by
  let E₀ : Submodule ℂ TauCeti.HardySpace := Submodule.span ℂ {TauCeti.hardyBasis 0}
  have : CompleteSpace E₀ := (Submodule.isClosed_of_finiteDimensional E₀).completeSpace_coe
  have hrange : TauCeti.hardyShift.range = E₀ᗮ := by
    rw [TauCeti.hardyShift_def]; exact TauCeti.range_toeplitz_fourierLp_one
  have hker_orth : ((TauCeti.hardyShift)†).ker = (TauCeti.hardyShift.range)ᗮ := by
    ext g
    rw [LinearMap.mem_ker, Submodule.mem_orthogonal]
    constructor
    · intro hg y hy
      rcases hy with ⟨f, rfl⟩
      rw [ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.adjoint_inner_right,
        show ((TauCeti.hardyShift)†) g = 0 from hg, inner_zero_right]
    · intro hg
      rw [ContinuousLinearMap.coe_coe]
      refine ext_inner_right ℂ fun f ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      exact inner_eq_zero_symm.mp (hg (TauCeti.hardyShift f) ⟨f, rfl⟩)
  rw [hker_orth, hrange, Submodule.orthogonal_orthogonal]

/-- The kernel of the backward shift `TauCeti.hardyShift†` on $H^2(\mathbb{T})$ has complex
dimension $1$. -/
theorem finrank_ker_adjoint_hardyShift :
    Module.finrank ℂ ((TauCeti.hardyShift)†).ker = 1 := by
  rw [ker_adjoint_hardyShift_eq_span,
    finrank_span_singleton (TauCeti.hardyBasis.orthonormal.ne_zero 0)]

/-- The backward shift `TauCeti.hardyShift†` on $H^2(\mathbb{T})$ does not belong to the Caradus
class, since its kernel is $1$-dimensional. -/
theorem not_inCaradusClass_adjoint_hardyShift :
    ¬ ((TauCeti.hardyShift)†).InCaradusClass := fun h ↦ by
  have hfin : FiniteDimensional ℂ ((TauCeti.hardyShift)†).ker :=
    Module.finite_of_finrank_pos (by rw [finrank_ker_adjoint_hardyShift]; exact zero_lt_one)
  exact (((TauCeti.hardyShift)†).inCaradusClass_iff.mp h).2 hfin

/-- The backward shift `TauCeti.hardyShift†` on $H^2(\mathbb{T})$ is not universal, since its
kernel is $1$-dimensional. -/
theorem not_isUniversal_adjoint_hardyShift :
    ¬ ((TauCeti.hardyShift)†).IsUniversal := fun hU ↦ by
  have hfin : FiniteDimensional ℂ ((TauCeti.hardyShift)†).ker :=
    Module.finite_of_finrank_pos (by rw [finrank_ker_adjoint_hardyShift]; exact zero_lt_one)
  exact hU.not_finiteDimensional_ker not_finiteDimensional_hardySpace hfin

end HardyShiftContrast

end
end Papers.arxiv_2309_03427
