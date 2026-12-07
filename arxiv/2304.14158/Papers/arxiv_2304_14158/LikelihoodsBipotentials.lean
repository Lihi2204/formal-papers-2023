module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Dissipation and the
   information content of the deviation from hamiltonian dynamics", arXiv:2304.14158,
   https://arxiv.org/abs/2304.14158, DOI: https://doi.org/10.56082/annalsarscimath.2023.1-2.366.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14158.HamiltonianDuality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Likelihoods, Symplectic Fenchel Polars, and Bipotentials

This module formalizes Section 2 of Marius Buliga, *Dissipation and the information content of the
deviation from hamiltonian dynamics* (`arXiv:2304.14158v2`, Version: 27.04.2023), building on the
shared definitions in `Papers.arxiv_2304_14158.Defs`:

* Maximal likelihood `π_max`, three-variable likelihoods, information content `I = -ln π`, and
  tempered likelihoods.
* Left/right subgradients (`∂_d^L f`, `∂_d^R f`), polars (`f^{*L}_d`, `f^{*R}_d`), Fenchel
  inequalities, equality–subgradient equivalences, and locally convex and canonical symplectic
  Fenchel–Moreau reciprocity.
* Separable likelihoods (`π^R_f`, `π^L_f`), separable bipotentials `b_f`, and their canonical
  symplectic specializations.
* Likelihood–bipotential equivalence, duality shifts, and tempered symplectic bipotentials.

## Source correspondence

Read against `main.tex` (`arXiv:2304.14158`, Version: 27.04.2023):

* Eq. (3) (`main.tex:211-216`): `maxLikelihood_def`, `maxLikelihood_mem_Ioc`,
  `maxLikelihood_smul_right`, `maxLikelihood_smul_left`, `maxLikelihood_eq_one_of_pos`.
* Definition 2.1 (`main.tex:218-235`): `infoContent3_def`, `isLikelihood_def`,
  `isTemperedLikelihood_maxLikelihood`.
* Definition 2.2 and Theorem 2.3 (`main.tex:238-270`): subgradient/polar `_def`/`_apply`
  lemmas, `fenchel_{right,left}_ineq`, `fenchel_{right,left}_eq_iff`,
  `{leftPolar_rightPolar,rightPolar_leftPolar}_{eq,symp_eq}`.
* Theorem 2.4 (`main.tex:273-296`): `separableBipotential_def`,
  `infoContent3_sep{Right,Left}Likelihood`, `isBipotential_separableBipotential`,
  `isLikelihood_sep{Right,Left}Likelihood{,_symp}`, `sepRightLikelihood_eq_sepLeftLikelihood`.
* Definition 2.5, Theorem 2.6, Definition 2.7 (`main.tex:301-339`): `bipotentialOf_def`,
  `isLikelihood_iff_isBipotential`, `sympBipotential_def`, `minSympBipotential_def`,
  `isTemperedLikelihood_iff_{sympBipotential_nonneg,minSympBipotential_le}`.

## Formalization notes

* Definition 2.5 (`main.tex:301-308`) leaves slice convexity and lower semicontinuity implicit
  (required by Theorem 2.6, `main.tex:313-318`); formalized with
  `PaperLib.Bipotential.IsBipotential`.
* Theorems 2.3–2.4 (`main.tex:253-292`) require `f` to be proper (`∀ z, f z ≠ ⊥` and
  `∃ z₀, f z₀ ≠ ⊤`) so `f^{*R}_d` and `f^{*L}_d` remain `ℝ ∪ {+∞}`-valued per Definition 2.2.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_14158

open TauCeti

/-! ### Maximal likelihood, likelihood functions, and temperedness -/

section Likelihoods

variable {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]

/-- Defining formula for `maxLikelihood`. -/
theorem maxLikelihood_def {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate) (z' z'' : Q × P) :
    maxLikelihood hB z' z'' = Real.exp (min 0 (dualitySymplecticForm hB z' z'')) :=
  SymplecticForm.maxSymplecticLikelihood_def (dualitySymplecticForm hB) z' z''

/-- `maxLikelihood` takes values in `(0, 1]`. -/
theorem maxLikelihood_mem_Ioc {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate) (z' z'' : Q × P) :
    maxLikelihood hB z' z'' ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨SymplecticForm.maxSymplecticLikelihood_pos _ z' z'',
    SymplecticForm.maxSymplecticLikelihood_le_one _ z' z''⟩

/-- `maxLikelihood` equals `1` if and only if `0 ≤ ω(z', z'')`. -/
@[simp, grind =]
theorem maxLikelihood_eq_one_iff {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (z' z'' : Q × P) :
    maxLikelihood hB z' z'' = 1 ↔ 0 ≤ dualitySymplecticForm hB z' z'' :=
  SymplecticForm.maxSymplecticLikelihood_eq_one_iff _ z' z''

/-- Collinear vectors `(z', c • z')` have maximal likelihood `1`. -/
theorem maxLikelihood_smul_right {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (z' : Q × P) (c : ℝ) :
    maxLikelihood hB z' (c • z') = 1 :=
  SymplecticForm.maxSymplecticLikelihood_smul_right _ z' c

/-- Collinear vectors `(c • z'', z'')` have maximal likelihood `1`. -/
theorem maxLikelihood_smul_left {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (z'' : Q × P) (c : ℝ) :
    maxLikelihood hB (c • z'') z'' = 1 :=
  SymplecticForm.maxSymplecticLikelihood_smul_left _ z'' c

/-- Whenever `ω(z', z'') > 0`, the maximal likelihood equals `1`. -/
theorem maxLikelihood_eq_one_of_pos {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    {z' z'' : Q × P} (hpos : 0 < dualitySymplecticForm hB z' z'') :
    maxLikelihood hB z' z'' = 1 :=
  (maxLikelihood_eq_one_iff hB z' z'').2 hpos.le

omit [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P] in
/-- Defining formula for `infoContent3`. -/
theorem infoContent3_def (π : (Q × P) → (Q × P) → (Q × P) → ℝ) (z z' z'' : Q × P) :
    infoContent3 π z z' z'' = infoContent (π z) z' z'' :=
  rfl

/-- Defining equivalence for `IsLikelihood`. -/
theorem isLikelihood_def [TopologicalSpace Q] [TopologicalSpace P]
    (π : (Q × P) → (Q × P) → (Q × P) → ℝ) :
    IsLikelihood π ↔ ∀ z : Q × P, IsLikelihoodPair (π z) :=
  Iff.rfl

/-- Every likelihood function takes values in `[0, 1]`. -/
theorem IsLikelihood.mem_Icc [TopologicalSpace Q] [TopologicalSpace P]
    {π : (Q × P) → (Q × P) → (Q × P) → ℝ} (hπ : IsLikelihood π) (z z' z'' : Q × P) :
    π z z' z'' ∈ Set.Icc (0 : ℝ) 1 :=
  ((isLikelihoodPair_def (π z)).1 (hπ z)).1 z' z''

/-- Every tempered likelihood is a likelihood function. -/
theorem IsTemperedLikelihood.toIsLikelihood [TopologicalSpace Q] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} {hB : B.Nondegenerate}
    {π : (Q × P) → (Q × P) → (Q × P) → ℝ} (hπ : IsTemperedLikelihood hB π) :
    IsLikelihood π :=
  hπ.1

/-- The maximal likelihood `(z, z', z'') ↦ π_max(z', z'')` is a tempered likelihood function. -/
theorem isTemperedLikelihood_maxLikelihood [TopologicalSpace Q] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : IsTopDualPair B) :
    IsTemperedLikelihood hB.nondegenerate (fun _ z' z'' ↦ maxLikelihood hB.nondegenerate z' z'') :=
  ⟨fun _ ↦ SymplecticForm.isLikelihoodPair_maxSymplecticLikelihood _
      (dualitySymplecticForm_continuous_right hB),
    fun _ _ _ ↦ le_rfl⟩

end Likelihoods

/-! ### Left and right subgradients, polars, and Fenchel inequalities -/

section SubgradientsAndPolars

variable {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]

/-- Defining formula for `leftSubgradient`. -/
theorem leftSubgradient_def (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (f : (Q × P) → EReal) (z : Q × P) :
    leftSubgradient d f z = subdifferential d.flip f z :=
  rfl

/-- Membership in `leftSubgradient`. -/
@[simp, grind =]
theorem mem_leftSubgradient_iff (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    {f : (Q × P) → EReal} {z z' : Q × P} :
    z' ∈ leftSubgradient d f z ↔
      f z ≠ ⊥ ∧ f z ≠ ⊤ ∧ ∀ z'' : Q × P, f z + (d z' (z'' - z) : EReal) ≤ f z'' :=
  mem_subdifferential_iff d.flip

/-- Evaluation formula for `leftPolar`. -/
theorem leftPolar_apply (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (f : (Q × P) → EReal) (z'' : Q × P) :
    leftPolar d f z'' = ⨆ z' : Q × P, ((d z'' z' : EReal) - f z') :=
  fenchelConjugate_apply d.flip f z''

/-- Defining formula for `rightSubgradient`. -/
theorem rightSubgradient_def (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (f : (Q × P) → EReal) (z : Q × P) :
    rightSubgradient d f z = subdifferential d f z :=
  rfl

/-- Membership in `rightSubgradient`. -/
@[simp, grind =]
theorem mem_rightSubgradient_iff (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    {f : (Q × P) → EReal} {z z' : Q × P} :
    z' ∈ rightSubgradient d f z ↔
      f z ≠ ⊥ ∧ f z ≠ ⊤ ∧ ∀ z'' : Q × P, f z + (d (z'' - z) z' : EReal) ≤ f z'' :=
  mem_subdifferential_iff d

/-- Defining formula for `rightPolar`. -/
theorem rightPolar_def (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (f : (Q × P) → EReal) (z'' : Q × P) :
    rightPolar d f z'' = fenchelConjugate d f z'' :=
  rfl

/-- Evaluation formula for `rightPolar`. -/
theorem rightPolar_apply (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (f : (Q × P) → EReal) (z'' : Q × P) :
    rightPolar d f z'' = ⨆ z' : Q × P, ((d z' z'' : EReal) - f z') :=
  fenchelConjugate_apply d f z''

/-- **Right Fenchel inequality**: `d(z', z'') ≤ f(z') + f^{*R}_d(z'')`. -/
theorem fenchel_right_ineq (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    {f : (Q × P) → EReal} (hf_bot : ∀ z, f z ≠ ⊥) {z₀ : Q × P} (hf_top : f z₀ ≠ ⊤)
    (z' z'' : Q × P) :
    (d z' z'' : EReal) ≤ f z' + rightPolar d f z'' :=
  le_add_fenchelConjugate d (hf_bot z') (fenchelConjugate_ne_bot d hf_top z'')

/-- Right polar is convex on its real epigraph. -/
theorem convex_epigraph_rightPolar (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ) (f : (Q × P) → EReal) :
    Convex ℝ {p : (Q × P) × ℝ | rightPolar d f p.1 ≤ (p.2 : EReal)} :=
  convex_epigraph_fenchelConjugate d f

/-- Right polar is lower semicontinuous when left slices `d z'` are continuous. -/
theorem lowerSemicontinuous_rightPolar [TopologicalSpace Q] [TopologicalSpace P]
    {d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ} (hd : ∀ z', Continuous (d z')) (f : (Q × P) → EReal) :
    LowerSemicontinuous (rightPolar d f) :=
  lowerSemicontinuous_fenchelConjugate d hd f

/-- **Right Fenchel equality equivalence**:
`f(z') + f^{*R}_d(z'') = d(z', z'') ↔ z'' ∈ ∂_d^R f(z')`. -/
theorem fenchel_right_eq_iff (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    {f : (Q × P) → EReal} {z' z'' : Q × P} :
    f z' + rightPolar d f z'' = (d z' z'' : EReal) ↔ z'' ∈ rightSubgradient d f z' :=
  (mem_subdifferential_iff_add_fenchelConjugate_eq d).symm

/-- **Left Fenchel inequality**: `d(z', z'') ≤ f^{*L}_d(z') + f(z'')`. -/
theorem fenchel_left_ineq (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    {f : (Q × P) → EReal} (hf_bot : ∀ z, f z ≠ ⊥) {z₀ : Q × P} (hf_top : f z₀ ≠ ⊤)
    (z' z'' : Q × P) :
    (d z' z'' : EReal) ≤ leftPolar d f z' + f z'' := by
  have h := le_add_fenchelConjugate d.flip (hf_bot z'')
    (fenchelConjugate_ne_bot d.flip hf_top z')
  rw [add_comm] at h
  exact h

/-- Left polar is convex on its real epigraph. -/
theorem convex_epigraph_leftPolar (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ) (f : (Q × P) → EReal) :
    Convex ℝ {p : (Q × P) × ℝ | leftPolar d f p.1 ≤ (p.2 : EReal)} :=
  convex_epigraph_fenchelConjugate d.flip f

/-- Left polar is lower semicontinuous when right slices `d.flip z''` are continuous. -/
theorem lowerSemicontinuous_leftPolar [TopologicalSpace Q] [TopologicalSpace P]
    {d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ} (hd : ∀ z'', Continuous (d.flip z''))
    (f : (Q × P) → EReal) :
    LowerSemicontinuous (leftPolar d f) :=
  lowerSemicontinuous_fenchelConjugate d.flip hd f

/-- **Left Fenchel equality equivalence**:
`f^{*L}_d(z') + f(z'') = d(z', z'') ↔ z' ∈ ∂_d^L f(z'')`. -/
theorem fenchel_left_eq_iff (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    {f : (Q × P) → EReal} {z' z'' : Q × P} :
    leftPolar d f z' + f z'' = (d z' z'' : EReal) ↔ z' ∈ leftSubgradient d f z'' := by
  rw [add_comm]
  exact (mem_subdifferential_iff_add_fenchelConjugate_eq d.flip).symm

/-- **Fenchel–Moreau reciprocity (right-to-left)**: on locally convex `Q × P` with self-duality
`d` representing `(Q × P) →L[ℝ] ℝ`, `g = f^{*R}_d` implies `f = g^{*L}_d` for convex lsc `f`
avoiding `⊥`. -/
theorem leftPolar_rightPolar_eq [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [ContinuousSMul ℝ Q] [LocallyConvexSpace ℝ Q]
    [TopologicalSpace P] [IsTopologicalAddGroup P]
    [ContinuousSMul ℝ P] [LocallyConvexSpace ℝ P]
    {d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ}
    (hdRep : ∀ ℓ : (Q × P) →L[ℝ] ℝ, ∃ z'', ∀ z', d z' z'' = ℓ z')
    {f : (Q × P) → EReal}
    (hf_conv : Convex ℝ {p : (Q × P) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z, f z ≠ ⊥) :
    leftPolar d (rightPolar d f) = f :=
  fenchelConjugate_flip_fenchelConjugate_eq hdRep hf_conv hf_lsc hf_bot

/-- **Fenchel–Moreau reciprocity (left-to-right)**: on locally convex `Q × P` with self-duality
`d.flip` representing `(Q × P) →L[ℝ] ℝ`, `g = f^{*L}_d` implies `f = g^{*R}_d` for convex lsc `f`
avoiding `⊥`. -/
theorem rightPolar_leftPolar_eq [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [ContinuousSMul ℝ Q] [LocallyConvexSpace ℝ Q]
    [TopologicalSpace P] [IsTopologicalAddGroup P]
    [ContinuousSMul ℝ P] [LocallyConvexSpace ℝ P]
    {d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ}
    (hdRep : ∀ ℓ : (Q × P) →L[ℝ] ℝ, ∃ z', ∀ z'', d z' z'' = ℓ z'')
    {f : (Q × P) → EReal}
    (hf_conv : Convex ℝ {p : (Q × P) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z, f z ≠ ⊥) :
    rightPolar d (leftPolar d f) = f :=
  fenchelConjugate_flip_fenchelConjugate_eq (B := d.flip) hdRep hf_conv hf_lsc hf_bot

/-- **Symplectic Fenchel–Moreau reciprocity (right-to-left)** for the canonical symplectic form
induced by a topological dual pair `(Q, P, B)`. -/
theorem leftPolar_rightPolar_symp_eq [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [ContinuousSMul ℝ Q] [LocallyConvexSpace ℝ Q]
    [TopologicalSpace P] [IsTopologicalAddGroup P]
    [ContinuousSMul ℝ P] [LocallyConvexSpace ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {f : (Q × P) → EReal}
    (hf_conv : Convex ℝ {p : (Q × P) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z, f z ≠ ⊥) :
    leftPolar (dualitySymplecticForm hPair.nondegenerate).toBilinForm
      (rightPolar (dualitySymplecticForm hPair.nondegenerate).toBilinForm f) = f :=
  leftPolar_rightPolar_eq (dualitySymplecticForm_represents_dual_right hPair)
    hf_conv hf_lsc hf_bot

/-- **Symplectic Fenchel–Moreau reciprocity (left-to-right)** for the canonical symplectic form
induced by a topological dual pair `(Q, P, B)`. -/
theorem rightPolar_leftPolar_symp_eq [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [ContinuousSMul ℝ Q] [LocallyConvexSpace ℝ Q]
    [TopologicalSpace P] [IsTopologicalAddGroup P]
    [ContinuousSMul ℝ P] [LocallyConvexSpace ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {f : (Q × P) → EReal}
    (hf_conv : Convex ℝ {p : (Q × P) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z, f z ≠ ⊥) :
    rightPolar (dualitySymplecticForm hPair.nondegenerate).toBilinForm
      (leftPolar (dualitySymplecticForm hPair.nondegenerate).toBilinForm f) = f :=
  rightPolar_leftPolar_eq (dualitySymplecticForm_represents_dual_left hPair)
    hf_conv hf_lsc hf_bot

end SubgradientsAndPolars

/-! ### Separable likelihoods and separable bipotentials -/

section SeparableLikelihoods

variable {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]

private lemma expNegGap_nonneg (r : ℝ) (a b : EReal) : 0 ≤ expNegGap r a b := by
  rw [expNegGap_def]
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · exact (Real.exp_pos _).le

private lemma expNegGap_le_one {r : ℝ} {a b : EReal}
    (ha_bot : a ≠ ⊥) (hb_bot : b ≠ ⊥) (hle : (r : EReal) ≤ a + b) :
    expNegGap r a b ≤ 1 := by
  rw [expNegGap_def]
  split_ifs with ha hb
  · exact zero_le_one
  · exact zero_le_one
  · rw [Real.exp_le_one_iff]
    rw [← EReal.coe_toReal ha ha_bot, ← EReal.coe_toReal hb hb_bot, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle
    linarith

omit [Module ℝ Q] [Module ℝ P] in
private lemma infoContent_expNegGap {r : ℝ} {a b : EReal}
    (ha_bot : a ≠ ⊥) (hb_bot : b ≠ ⊥) :
    infoContent (fun _ _ ↦ expNegGap r a b) (0 : Q × P) (0 : Q × P) = a + b - (r : EReal) := by
  rw [expNegGap_def]
  split_ifs with ha hb
  · rw [ha, EReal.top_add_of_ne_bot hb_bot, infoContent_of_nonpos le_rfl]
    exact (EReal.top_sub_coe r).symm
  · rw [hb, EReal.add_top_of_ne_bot ha_bot, infoContent_of_nonpos le_rfl]
    exact (EReal.top_sub_coe r).symm
  · obtain ⟨ra, rfl⟩ : ∃ ra : ℝ, a = ra := ⟨a.toReal, (EReal.coe_toReal ha ha_bot).symm⟩
    obtain ⟨rb, rfl⟩ : ∃ rb : ℝ, b = rb := ⟨b.toReal, (EReal.coe_toReal hb hb_bot).symm⟩
    rw [infoContent_of_pos (Real.exp_pos _), Real.log_exp,
      ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    simp only [EReal.toReal_coe]
    ring

/-- Defining formula for `separableBipotential`. -/
theorem separableBipotential_def (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (f : (Q × P) → EReal) (z' z'' : Q × P) :
    separableBipotential d f z' z'' = f z' + rightPolar d f z'' :=
  fenchelBipotential_def d f z' z''

/-- Information content of `sepRightLikelihood` equals `f(z') + f^{*R}_d(z'') - d(z', z'')`. -/
theorem infoContent3_sepRightLikelihood (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    {f : (Q × P) → EReal} (hf_bot : ∀ z, f z ≠ ⊥) {z₀ : Q × P} (hf_top : f z₀ ≠ ⊤)
    (z z' z'' : Q × P) :
    infoContent3 (sepRightLikelihood d f) z z' z'' =
      f z' + rightPolar d f z'' - (d z' z'' : EReal) := by
  have heq : infoContent3 (sepRightLikelihood d f) z z' z'' =
      infoContent (fun _ _ ↦ expNegGap (d z' z'') (f z') (rightPolar d f z''))
        (0 : Q × P) (0 : Q × P) := by
    rw [infoContent3_def, infoContent_def, infoContent_def]; rfl
  rw [heq]
  exact infoContent_expNegGap (hf_bot z') (fenchelConjugate_ne_bot d hf_top z'')

/-- Information content of `sepLeftLikelihood` equals `f^{*L}_d(z') + f(z'') - d(z', z'')`. -/
theorem infoContent3_sepLeftLikelihood (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    {f : (Q × P) → EReal} (hf_bot : ∀ z, f z ≠ ⊥) {z₀ : Q × P} (hf_top : f z₀ ≠ ⊤)
    (z z' z'' : Q × P) :
    infoContent3 (sepLeftLikelihood d f) z z' z'' =
      leftPolar d f z' + f z'' - (d z' z'' : EReal) := by
  have heq : infoContent3 (sepLeftLikelihood d f) z z' z'' =
      infoContent (fun _ _ ↦ expNegGap (d z' z'') (leftPolar d f z') (f z''))
        (0 : Q × P) (0 : Q × P) := by
    rw [infoContent3_def, infoContent_def, infoContent_def]; rfl
  rw [heq]
  exact infoContent_expNegGap (fenchelConjugate_ne_bot d.flip hf_top z') (hf_bot z'')

/-- `separableBipotential d f` is a bipotential with respect to `d` whenever `f` is proper,
convex, and lower semicontinuous on locally convex `Q × P` whose dual is represented by `d`. -/
theorem isBipotential_separableBipotential [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [ContinuousSMul ℝ Q] [LocallyConvexSpace ℝ Q]
    [TopologicalSpace P] [IsTopologicalAddGroup P]
    [ContinuousSMul ℝ P] [LocallyConvexSpace ℝ P]
    {d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ} (hdR : ∀ z', Continuous (d z'))
    (hdRep : ∀ ℓ : (Q × P) →L[ℝ] ℝ, ∃ z'', ∀ z', d z' z'' = ℓ z')
    {f : (Q × P) → EReal}
    (hf_conv : Convex ℝ {p : (Q × P) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z, f z ≠ ⊥) {z₀ : Q × P} (hf_top : f z₀ ≠ ⊤) :
    IsBipotential d (separableBipotential d f) :=
  isBipotential_fenchelBipotential hdR hdRep hf_conv hf_lsc hf_bot ⟨z₀, hf_top⟩

/-- `sepRightLikelihood d f` is a likelihood function whenever `f` is proper, convex, and lower
semicontinuous on a locally convex space `Q × P` whose continuous dual is represented by `d`. -/
theorem isLikelihood_sepRightLikelihood [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [ContinuousSMul ℝ Q] [LocallyConvexSpace ℝ Q]
    [TopologicalSpace P] [IsTopologicalAddGroup P]
    [ContinuousSMul ℝ P] [LocallyConvexSpace ℝ P]
    {d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ}
    (hdL : ∀ z'', Continuous (d.flip z'')) (hdR : ∀ z', Continuous (d z'))
    (hdRep : ∀ ℓ : (Q × P) →L[ℝ] ℝ, ∃ z'', ∀ z', d z' z'' = ℓ z')
    {f : (Q × P) → EReal}
    (hf_conv : Convex ℝ {p : (Q × P) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z, f z ≠ ⊥) {z₀ : Q × P} (hf_top : f z₀ ≠ ⊤) :
    IsLikelihood (sepRightLikelihood d f) := by
  intro z
  have hmem : ∀ z' z'', sepRightLikelihood d f z z' z'' ∈ Set.Icc (0 : ℝ) 1 := fun z' z'' ↦
    ⟨expNegGap_nonneg _ _ _, expNegGap_le_one (hf_bot z')
      (fenchelConjugate_ne_bot d hf_top z'') (fenchel_right_ineq d hf_bot hf_top z' z'')⟩
  refine (isLikelihoodPair_iff_isBipotential hdL hdR hmem).2 ?_
  have hb_eq : likelihoodBipotential d (sepRightLikelihood d f z) = separableBipotential d f := by
    funext z' z''
    rw [likelihoodBipotential_def, ← infoContent3_def,
      infoContent3_sepRightLikelihood d hf_bot hf_top z z' z'', separableBipotential_def]
    exact EReal.sub_add_cancel
  rw [hb_eq]
  exact isBipotential_separableBipotential hdR hdRep hf_conv hf_lsc hf_bot hf_top

/-- Identity `π^R_f = π^L_g` where `g = f^{*R}_d`. -/
theorem sepRightLikelihood_eq_sepLeftLikelihood [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [ContinuousSMul ℝ Q] [LocallyConvexSpace ℝ Q]
    [TopologicalSpace P] [IsTopologicalAddGroup P]
    [ContinuousSMul ℝ P] [LocallyConvexSpace ℝ P]
    {d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ}
    (hdRep : ∀ ℓ : (Q × P) →L[ℝ] ℝ, ∃ z'', ∀ z', d z' z'' = ℓ z')
    {f : (Q × P) → EReal}
    (hf_conv : Convex ℝ {p : (Q × P) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z, f z ≠ ⊥) :
    sepRightLikelihood d f = sepLeftLikelihood d (rightPolar d f) := by
  have hbic := leftPolar_rightPolar_eq hdRep hf_conv hf_lsc hf_bot
  funext z z' z''
  exact congrArg (fun g ↦ expNegGap (d z' z'') (g z') (rightPolar d f z'')) hbic.symm

/-- `sepLeftLikelihood d f` is a likelihood function whenever `f` is proper, convex, and lower
semicontinuous on locally convex `Q × P` whose continuous dual is represented by `d` and
`d.flip`. -/
theorem isLikelihood_sepLeftLikelihood [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [ContinuousSMul ℝ Q] [LocallyConvexSpace ℝ Q]
    [TopologicalSpace P] [IsTopologicalAddGroup P]
    [ContinuousSMul ℝ P] [LocallyConvexSpace ℝ P]
    {d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ}
    (hdL : ∀ z'', Continuous (d.flip z'')) (hdR : ∀ z', Continuous (d z'))
    (hdRep : ∀ ℓ : (Q × P) →L[ℝ] ℝ, ∃ z'', ∀ z', d z' z'' = ℓ z')
    (hdRepFlip : ∀ ℓ : (Q × P) →L[ℝ] ℝ, ∃ z', ∀ z'', d z' z'' = ℓ z'')
    {f : (Q × P) → EReal}
    (hf_conv : Convex ℝ {p : (Q × P) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z, f z ≠ ⊥) {z₀ : Q × P} (hf_top : f z₀ ≠ ⊤) :
    IsLikelihood (sepLeftLikelihood d f) := by
  have hg_conv : Convex ℝ {p : (Q × P) × ℝ | leftPolar d f p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_leftPolar d f
  have hg_lsc : LowerSemicontinuous (leftPolar d f) := lowerSemicontinuous_leftPolar hdL f
  have hg_bot : ∀ z, leftPolar d f z ≠ ⊥ := fun z ↦ fenchelConjugate_ne_bot d.flip hf_top z
  have hg_top : ∃ z₁, leftPolar d f z₁ ≠ ⊤ := by
    obtain ⟨ℓ, c, hle, _⟩ := exists_affine_le_of_lt hf_conv hf_lsc hf_bot
      (t := (f z₀).toReal - 1)
      ((EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq (EReal.coe_toReal hf_top (hf_bot z₀)))
    obtain ⟨z₁, hz₁⟩ := hdRepFlip ℓ
    refine ⟨z₁, ?_⟩
    have hbd : leftPolar d f z₁ ≤ ((-c : ℝ) : EReal) := fenchelConjugate_le d.flip fun z' ↦ by
      rw [EReal.coe_sub_le_comm, ← EReal.coe_sub, sub_neg_eq_add, LinearMap.flip_apply, hz₁]
      exact hle z'
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hbd
  obtain ⟨z₁, hz₁⟩ := hg_top
  have hbic : rightPolar d (leftPolar d f) = f :=
    rightPolar_leftPolar_eq hdRepFlip hf_conv hf_lsc hf_bot
  have heq : sepLeftLikelihood d f = sepRightLikelihood d (leftPolar d f) := by
    funext z z' z''
    exact congrArg (fun g ↦ expNegGap (d z' z'') (leftPolar d f z') (g z'')) hbic.symm
  rw [heq]
  exact isLikelihood_sepRightLikelihood hdL hdR hdRep hg_conv hg_lsc hg_bot hz₁

/-- `sepRightLikelihood` with respect to the canonical symplectic form of a topological dual pair
`hPair : IsTopDualPair B` is a likelihood function for proper, convex, lsc `f`. -/
theorem isLikelihood_sepRightLikelihood_symp
    [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [ContinuousSMul ℝ Q] [LocallyConvexSpace ℝ Q]
    [TopologicalSpace P] [IsTopologicalAddGroup P]
    [ContinuousSMul ℝ P] [LocallyConvexSpace ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {f : (Q × P) → EReal}
    (hf_conv : Convex ℝ {p : (Q × P) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z, f z ≠ ⊥) {z₀ : Q × P} (hf_top : f z₀ ≠ ⊤) :
    IsLikelihood
      (sepRightLikelihood (dualitySymplecticForm hPair.nondegenerate).toBilinForm f) :=
  isLikelihood_sepRightLikelihood
    (dualitySymplecticForm_continuous_left hPair)
    (dualitySymplecticForm_continuous_right hPair)
    (dualitySymplecticForm_represents_dual_right hPair)
    hf_conv hf_lsc hf_bot hf_top

/-- `sepLeftLikelihood` with respect to the canonical symplectic form of a topological dual pair
`hPair : IsTopDualPair B` is a likelihood function for proper, convex, lsc `f`. -/
theorem isLikelihood_sepLeftLikelihood_symp
    [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [ContinuousSMul ℝ Q] [LocallyConvexSpace ℝ Q]
    [TopologicalSpace P] [IsTopologicalAddGroup P]
    [ContinuousSMul ℝ P] [LocallyConvexSpace ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {f : (Q × P) → EReal}
    (hf_conv : Convex ℝ {p : (Q × P) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z, f z ≠ ⊥) {z₀ : Q × P} (hf_top : f z₀ ≠ ⊤) :
    IsLikelihood
      (sepLeftLikelihood (dualitySymplecticForm hPair.nondegenerate).toBilinForm f) :=
  isLikelihood_sepLeftLikelihood
    (dualitySymplecticForm_continuous_left hPair)
    (dualitySymplecticForm_continuous_right hPair)
    (dualitySymplecticForm_represents_dual_right hPair)
    (dualitySymplecticForm_represents_dual_left hPair)
    hf_conv hf_lsc hf_bot hf_top

end SeparableLikelihoods

/-! ### Likelihood–bipotential equivalence and tempered symplectic bipotentials -/

section BipotentialEquivalence

variable {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]

/-- Defining formula for `bipotentialOf`. -/
theorem bipotentialOf_def (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (π : (Q × P) → (Q × P) → (Q × P) → ℝ) (z z' z'' : Q × P) :
    bipotentialOf d π z z' z'' = infoContent3 π z z' z'' + (d z' z'' : EReal) :=
  likelihoodBipotential_def d (π z) z' z''

/-- **Likelihood–bipotential equivalence**: `π : (Q × P)³ → [0, 1]` is a likelihood function if and
only if `b_d(z, ·, ·)` is a bipotential with respect to `d` for every `z ∈ Q × P`. -/
theorem isLikelihood_iff_isBipotential [TopologicalSpace Q] [TopologicalSpace P]
    {d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ}
    (hdL : ∀ z'', Continuous (d.flip z'')) (hdR : ∀ z', Continuous (d z'))
    {π : (Q × P) → (Q × P) → (Q × P) → ℝ}
    (hπ : ∀ z z' z'', π z z' z'' ∈ Set.Icc (0 : ℝ) 1) :
    IsLikelihood π ↔ ∀ z : Q × P, IsBipotential d (bipotentialOf d π z) :=
  forall_congr' fun z ↦ isLikelihoodPair_iff_isBipotential hdL hdR (hπ z)

/-- Shifting `bipotentialOf d π z` to another self-duality `d'` yields `bipotentialOf d' π z`. -/
@[simp, grind =]
theorem bipotentialShift_bipotentialOf (d d' : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (π : (Q × P) → (Q × P) → (Q × P) → ℝ) (z : Q × P) :
    bipotentialShift d d' (bipotentialOf d π z) = bipotentialOf d' π z := by
  funext z' z''
  rw [bipotentialShift_eq_add, bipotentialOf_def, bipotentialOf_def, add_assoc, ← EReal.coe_add]
  congr 2
  ring

/-- Defining formula for `sympBipotential`. -/
theorem sympBipotential_def {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (π : (Q × P) → (Q × P) → (Q × P) → ℝ) (z z' z'' : Q × P) :
    sympBipotential hB π z z' z'' =
      infoContent3 π z z' z'' + (dualitySymplecticForm hB z' z'' : EReal) :=
  bipotentialOf_def (dualitySymplecticForm hB).toBilinForm π z z' z''

/-- Defining formula for `minSympBipotential`. -/
theorem minSympBipotential_def {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (z' z'' : Q × P) :
    minSympBipotential hB z' z'' = max 0 (dualitySymplecticForm hB z' z'') :=
  SymplecticForm.minimalSymplecticBipotential_def (dualitySymplecticForm hB) z' z''

/-- A likelihood `π` is tempered if and only if its symplectic bipotential is everywhere
nonnegative (`0 ≤ b_ω^π(z, z', z'')`). -/
theorem isTemperedLikelihood_iff_sympBipotential_nonneg [TopologicalSpace Q] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    {π : (Q × P) → (Q × P) → (Q × P) → ℝ} (hπ : IsLikelihood π) :
    IsTemperedLikelihood hB π ↔ ∀ z z' z'' : Q × P, 0 ≤ sympBipotential hB π z z' z'' := by
  refine ⟨fun ⟨_, ht⟩ z ↦ ?_, fun hnn ↦ ⟨hπ, fun z ↦ ?_⟩⟩
  · exact ((SymplecticForm.tempered_bipotential_tfae
      (dualitySymplecticForm hB) (hπ.mem_Icc z)).out 1 2).1 (ht z)
  · exact ((SymplecticForm.tempered_bipotential_tfae
      (dualitySymplecticForm hB) (hπ.mem_Icc z)).out 1 2).2 (hnn z)

/-- A likelihood `π` is tempered if and only if its symplectic bipotential bounds the minimal
symplectic bipotential from above (`b_ω^{min}(z', z'') ≤ b_ω^π(z, z', z'')`). -/
theorem isTemperedLikelihood_iff_minSympBipotential_le [TopologicalSpace Q] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    {π : (Q × P) → (Q × P) → (Q × P) → ℝ} (hπ : IsLikelihood π) :
    IsTemperedLikelihood hB π ↔
      ∀ z z' z'' : Q × P,
        (minSympBipotential hB z' z'' : EReal) ≤ sympBipotential hB π z z' z'' := by
  refine ⟨fun ⟨_, ht⟩ z ↦ ?_, fun hle ↦ ⟨hπ, fun z ↦ ?_⟩⟩
  · exact ((SymplecticForm.tempered_bipotential_tfae
      (dualitySymplecticForm hB) (hπ.mem_Icc z)).out 1 3).1 (ht z)
  · exact ((SymplecticForm.tempered_bipotential_tfae
      (dualitySymplecticForm hB) (hπ.mem_Icc z)).out 1 3).2 (hle z)

end BipotentialEquivalence

end Papers.arxiv_2304_14158

end
