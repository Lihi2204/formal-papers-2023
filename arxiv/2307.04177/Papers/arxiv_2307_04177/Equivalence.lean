module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bravetti, S. Grillo, J. C. Marrero, E.
   Padron, "Kirillov structures and reduction of Hamiltonian systems by scaling and standard
   symmetries", arXiv:2307.04177 (v3), https://arxiv.org/abs/2307.04177. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04177.ScalingThenStandard

/-!
# Equivalence of Standard-Then-Scaling and Scaling-Then-Standard Reductions

This module formalizes Section 6 (Theorem 6.1) of Bravetti, Grillo, Marrero, and Padrón,
*"Kirillov structures and reduction of Hamiltonian systems by scaling and standard symmetries"*
(`arXiv:2307.04177v3`).

## Mathematical overview

Given a symplectic Hamiltonian system `(S, sig, H)` equipped with compatible scaling (`S_grp`) and
standard (`G`) principal quotient symmetries forming a `CommutingDoubleQuotient` diagram:
1. **Base diffeomorphism (`baseDiffeomorph`)**: smooth diffeomorphism
   `ψ : (S / G) / S_grp ≃ₘ (S / S_grp) / G` characterized by
   `ψ(q_P(q_std x)) = q_C(q_S x)` (`baseDiffeomorph_proj`).
2. **Smooth primal and dual line-bundle equivalences** (`primalLineBundleEquiv`,
   `dualLineBundleEquiv`):
   - `primalLineBundleEquiv` (`Ψ : L → 𝒟⁰ / G`) covering `ψ`, scaling local coordinates by
     `(χ(fiberScaleRatio k₁))⁻¹`.
   - `dualLineBundleEquiv` (`Ψ*`) covering `ψ`, proved to be the exact dual isomorphism of `Ψ`
     with respect to `associatedDualPairing` and `iterQuotientPairing`
     (`iterQuotientPairing_dual_primal`, `associatedDualPairing_pullbackSection_eq`).
3. **Compatibility of reduced Hamiltonian sections (`pullback_reducedSection_eq`)**:
   `h_{H^G} = Ψ*(h_H^G ∘ ψ)`.
4. **Isomorphism of reduced Kirillov brackets (`isKirillovEquiv_paperBrackets`)**:
   `[Ψ*(s₁ ∘ ψ), Ψ*(s₂ ∘ ψ)]_{L*} = Ψ*([s₁, s₂]_{(𝒟⁰)*/G} ∘ ψ)`.
5. **`ψ`-relatedness of twice-reduced Hamiltonian dynamics
   (`mfderiv_baseDiffeomorph_reducedHamiltonian`)**:
   `dψ(X_{h_{H^G}}) = X_{h_H^G} ∘ ψ`.

## Main declarations

- `Papers.«arxiv-2307.04177».CommutingDoubleQuotient`
- `Papers.«arxiv-2307.04177».CommutingDoubleQuotient.baseDiffeomorph`
- `Papers.«arxiv-2307.04177».CommutingDoubleQuotient.fiberScaleRatio`
- `Papers.«arxiv-2307.04177».CommutingDoubleQuotient.primalLineBundleEquiv`
- `Papers.«arxiv-2307.04177».CommutingDoubleQuotient.dualLineBundleEquiv`
- `Papers.«arxiv-2307.04177».CommutingDoubleQuotient.iterQuotientPairing_dual_primal`
- `Papers.«arxiv-2307.04177».CommutingDoubleQuotient.associatedDualPairing_pullbackSection_eq`
- `Papers.«arxiv-2307.04177».CommutingDoubleQuotient.pullback_reducedSection_eq`
- `Papers.«arxiv-2307.04177».CommutingDoubleQuotient.isKirillovEquiv_paperBrackets`
- `Papers.«arxiv-2307.04177».CommutingDoubleQuotient.mfderiv_baseDiffeomorph_reducedHamiltonian`

## Source correspondence

- `arXiv:2307.04177v3`, Section 6 (Theorem 6.1, Eqs. (50)–(53)).

## Formalization notes

- Consistent with `ScalingReduction.lean`, `StandardThenScaling.lean`, and
  `ScalingThenStandard.lean`, Theorem 6.1 is stated for `paperKirillovBracket` (and applies
  equally to `-paperKirillovBracket` = `scalingKirillovBracket`).
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Function Kirillov Manifold Set TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2307_04177

/-- Commuting double principal quotient diagram for compatible scaling (`S_grp`) and standard
(`G`) symmetries on `S`. -/
structure CommutingDoubleQuotient
    {ES HS S_grp : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
    {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S_grp] [ChartedSpace HS S_grp] [Group S_grp]
    {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S]
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
    [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C]
    {EK₁ HK₁ K₁ : Type*} [NormedAddCommGroup EK₁] [NormedSpace ℝ EK₁]
    [TopologicalSpace HK₁] {IK₁ : ModelWithCorners ℝ EK₁ HK₁} [TopologicalSpace K₁]
    [ChartedSpace HK₁ K₁]
    {EK₂ HK₂ K₂ : Type*} [NormedAddCommGroup EK₂] [NormedSpace ℝ EK₂]
    [TopologicalSpace HK₂] {IK₂ : ModelWithCorners ℝ EK₂ HK₂} [TopologicalSpace K₂]
    [ChartedSpace HK₂ K₂]
    [MulAction S_grp S] [MulAction G S] [MulAction S_grp P] [MulAction G C]
    (q_std : SmoothPrincipalQuotient IG G IM S IP P)
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (_q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁)
    (_q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂) : Prop where
  /-- Induced scaling action on `P = S / G`: `℘_S(s • x) = s • ℘_S(x)`. -/
  proj_std_smul_scale : ∀ (s : S_grp) (x : S), q_std.proj (s • x) = s • q_std.proj x
  /-- Induced standard `G`-action on `C = S / S_grp`: `p_S(g • x) = g • p_S(x)`. -/
  proj_scale_smul_std : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x

namespace CommutingDoubleQuotient

section BaseEquiv

variable {ES HS S_grp : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S_grp] [ChartedSpace HS S_grp] [Group S_grp]
  {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C]
  {EK₁ HK₁ K₁ : Type*} [NormedAddCommGroup EK₁] [NormedSpace ℝ EK₁]
  [TopologicalSpace HK₁] {IK₁ : ModelWithCorners ℝ EK₁ HK₁} [TopologicalSpace K₁]
  [ChartedSpace HK₁ K₁]
  {EK₂ HK₂ K₂ : Type*} [NormedAddCommGroup EK₂] [NormedSpace ℝ EK₂]
  [TopologicalSpace HK₂] {IK₂ : ModelWithCorners ℝ EK₂ HK₂} [TopologicalSpace K₂]
  [ChartedSpace HK₂ K₂]
  [MulAction S_grp S] [MulAction G S] [MulAction S_grp P] [MulAction G C]

/-- Forward map `ψ : (S / G) / S_grp → (S / S_grp) / G` characterized by
`ψ(q_P(q_std x)) = q_C(q_S x)`. -/
def baseForward
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (_dq : CommutingDoubleQuotient q_std q_S q_P q_C) (k₁ : K₁) : K₂ :=
  q_C.proj (q_S.proj (q_std.localSection (q_P.localSection k₁ k₁) (q_P.localSection k₁ k₁)))

/-- Inverse map `ψ⁻¹ : (S / S_grp) / G → (S / G) / S_grp` characterized by
`ψ⁻¹(q_C(q_S x)) = q_P(q_std x)`. -/
def baseInverse
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (_dq : CommutingDoubleQuotient q_std q_S q_P q_C) (k₂ : K₂) : K₁ :=
  q_P.proj (q_std.proj (q_S.localSection (q_C.localSection k₂ k₂) (q_C.localSection k₂ k₂)))

/-- Two points `x, y ∈ S` map to the same point in `K₁ = (S/G)/S_grp` iff they lie in the same
`(G × S_grp)`-orbit. -/
theorem proj_P_std_eq_iff
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C) {x y : S} :
    q_P.proj (q_std.proj x) = q_P.proj (q_std.proj y) ↔
      ∃ (g : G) (s : S_grp), g • (s • x) = y := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := q_P.exists_smul_eq h
    rw [← dq.proj_std_smul_scale] at hs
    obtain ⟨g, hg⟩ := q_std.exists_smul_eq hs
    exact ⟨g, s, hg⟩
  · rintro ⟨g, s, rfl⟩
    rw [q_std.proj_smul, dq.proj_std_smul_scale, q_P.proj_smul]

/-- Two points `x, y ∈ S` map to the same point in `K₂ = (S/S_grp)/G` iff they lie in the same
`(G × S_grp)`-orbit. -/
theorem proj_C_scale_eq_iff [SMulCommClass G S_grp S]
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C) {x y : S} :
    q_C.proj (q_S.proj x) = q_C.proj (q_S.proj y) ↔
      ∃ (g : G) (s : S_grp), g • (s • x) = y := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := q_C.exists_smul_eq h
    rw [← dq.proj_scale_smul_std] at hg
    obtain ⟨s, hs⟩ := q_S.exists_smul_eq hg
    refine ⟨g, s, ?_⟩
    rw [smul_comm, hs]
  · rintro ⟨g, s, rfl⟩
    rw [dq.proj_scale_smul_std, q_C.proj_smul, q_S.proj_smul]

variable [SMulCommClass G S_grp S]

@[simp] theorem baseForward_proj
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C) (x : S) :
    dq.baseForward (q_P.proj (q_std.proj x)) = q_C.proj (q_S.proj x) := by
  let k₁ := q_P.proj (q_std.proj x)
  let p₀ := q_P.localSection k₁ k₁
  let x₀ := q_std.localSection p₀ p₀
  change q_C.proj (q_S.proj x₀) = q_C.proj (q_S.proj x)
  rw [dq.proj_C_scale_eq_iff, ← dq.proj_P_std_eq_iff]
  have hp₀ : q_std.proj x₀ = p₀ := q_std.proj_localSection (q_std.mem_trivOpen_self p₀)
  have hk₁ : q_P.proj p₀ = k₁ := q_P.proj_localSection (q_P.mem_trivOpen_self k₁)
  rw [hp₀, hk₁]

theorem contMDiff_baseForward
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C) :
    ContMDiff IK₁ IK₂ ∞ dq.baseForward := by
  rw [← q_P.contMDiff_comp_proj_iff]
  rw [← q_std.contMDiff_comp_proj_iff]
  have hsmooth : ContMDiff IM IK₂ ∞ (fun x : S ↦ q_C.proj (q_S.proj x)) :=
    q_C.contMDiff_proj.comp q_S.contMDiff_proj
  exact hsmooth.congr fun x ↦ dq.baseForward_proj x

@[simp] theorem baseInverse_proj
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C) (x : S) :
    dq.baseInverse (q_C.proj (q_S.proj x)) = q_P.proj (q_std.proj x) := by
  let k₂ := q_C.proj (q_S.proj x)
  let c₀ := q_C.localSection k₂ k₂
  let x₀ := q_S.localSection c₀ c₀
  change q_P.proj (q_std.proj x₀) = q_P.proj (q_std.proj x)
  rw [dq.proj_P_std_eq_iff, ← dq.proj_C_scale_eq_iff]
  have hc₀ : q_S.proj x₀ = c₀ := q_S.proj_localSection (q_S.mem_trivOpen_self c₀)
  have hk₂ : q_C.proj c₀ = k₂ := q_C.proj_localSection (q_C.mem_trivOpen_self k₂)
  rw [hc₀, hk₂]

theorem contMDiff_baseInverse
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C) :
    ContMDiff IK₂ IK₁ ∞ dq.baseInverse := by
  rw [← q_C.contMDiff_comp_proj_iff]
  rw [← q_S.contMDiff_comp_proj_iff]
  have hsmooth : ContMDiff IM IK₁ ∞ (fun x : S ↦ q_P.proj (q_std.proj x)) :=
    q_P.contMDiff_proj.comp q_std.contMDiff_proj
  exact hsmooth.congr fun x ↦ dq.baseInverse_proj x

/-- Canonical base diffeomorphism `ψ : (S / G) / S_grp ≃ₘ (S / S_grp) / G`. -/
def baseDiffeomorph
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C) : K₁ ≃ₘ⟮IK₁, IK₂⟯ K₂ where
  toFun := dq.baseForward
  invFun := dq.baseInverse
  left_inv k₁ := by
    obtain ⟨p, rfl⟩ := q_P.surjective_proj k₁
    obtain ⟨x, rfl⟩ := q_std.surjective_proj p
    rw [dq.baseForward_proj, dq.baseInverse_proj]
  right_inv k₂ := by
    obtain ⟨c, rfl⟩ := q_C.surjective_proj k₂
    obtain ⟨x, rfl⟩ := q_S.surjective_proj c
    rw [dq.baseInverse_proj, dq.baseForward_proj]
  contMDiff_toFun := dq.contMDiff_baseForward
  contMDiff_invFun := dq.contMDiff_baseInverse

@[simp] theorem baseDiffeomorph_proj
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C) (x : S) :
    dq.baseDiffeomorph (q_P.proj (q_std.proj x)) = q_C.proj (q_S.proj x) :=
  dq.baseForward_proj x

@[simp] theorem baseDiffeomorph_symm_proj
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C) (x : S) :
    dq.baseDiffeomorph.symm (q_C.proj (q_S.proj x)) = q_P.proj (q_std.proj x) :=
  dq.baseInverse_proj x

/-- Fiberwise scaling ratio comparing the canonical reference point over `k₁ ∈ K₁` with
`iterLocalSection (ψ k₁) (ψ k₁)` over `ψ k₁ ∈ K₂`:
`q_std(iterLocalSection (ψ k₁) (ψ k₁)) = fiberScaleRatio k₁ • q_P.localSection k₁ k₁`. -/
def fiberScaleRatio
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C) (k₁ : K₁) : S_grp :=
  q_P.localCoord k₁
    (q_std.proj (iterLocalSection q_S q_C (dq.baseDiffeomorph k₁) (dq.baseDiffeomorph k₁)))

theorem fiberScaleRatio_smul_localSection
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C) (k₁ : K₁) :
    dq.fiberScaleRatio k₁ • q_P.localSection k₁ k₁ =
      q_std.proj (iterLocalSection q_S q_C (dq.baseDiffeomorph k₁) (dq.baseDiffeomorph k₁)) := by
  let k₂ := dq.baseDiffeomorph k₁
  let x₂ := iterLocalSection q_S q_C k₂ k₂
  have hk₂ : k₂ ∈ iterTrivOpen q_S q_C k₂ := mem_iterTrivOpen_self q_S q_C k₂
  have hproj_k₂ : q_C.proj (q_S.proj x₂) = k₂ := proj_C_proj_S_iterLocalSection q_S q_C hk₂
  have hproj_k₁ : q_P.proj (q_std.proj x₂) = k₁ := by
    rw [← dq.baseDiffeomorph_symm_proj x₂, hproj_k₂]
    exact dq.baseDiffeomorph.symm_apply_apply k₁
  have hmem : q_P.proj (q_std.proj x₂) ∈ q_P.trivOpen k₁ := by
    rw [hproj_k₁]; exact q_P.mem_trivOpen_self k₁
  have hcoord := q_P.localCoord_smul_localSection k₁ hmem
  rw [hproj_k₁] at hcoord
  exact hcoord

end BaseEquiv

section LineBundleAndKirillovEquiv

variable {ES HS S_grp : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S_grp] [ChartedSpace HS S_grp]
  [Group S_grp] [LieGroup IS ∞ S_grp]
  {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G]
  [Group G] [LieGroup IG ∞ G]
  {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C]
  {EK₁ HK₁ K₁ : Type*} [NormedAddCommGroup EK₁] [NormedSpace ℝ EK₁]
  [TopologicalSpace HK₁] {IK₁ : ModelWithCorners ℝ EK₁ HK₁} [TopologicalSpace K₁]
  [ChartedSpace HK₁ K₁]
  {EK₂ HK₂ K₂ : Type*} [NormedAddCommGroup EK₂] [NormedSpace ℝ EK₂]
  [TopologicalSpace HK₂] {IK₂ : ModelWithCorners ℝ EK₂ HK₂} [TopologicalSpace K₂]
  [ChartedSpace HK₂ K₂]
  [MulAction S_grp S] [ContMDiffConstSMul IM ∞ S_grp S]
  [MulAction G S] [ContMDiffConstSMul IM ∞ G S] [ContMDiffSMul IG IM ∞ G S]
  [SMulCommClass G S_grp S]
  [MulAction S_grp P]
  [MulAction G C]

/-! #### Primal line bundle isomorphism `Ψ : L → 𝒟⁰ / G` -/

/-- Pullback of a smooth section of `IterQuotientLine → K₂` along `dq.baseDiffeomorph` to a smooth
section of the primal associated line bundle `q_P.AssociatedLine χ → K₁`. -/
def pullbackPrimalSection
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C)
    (χ : SmoothRealCharacter IS S_grp)
    (sec : Cₛ^∞⟮IK₂; ℝ, IterQuotientLine q_S q_C dq.proj_scale_smul_std χ⟯) :
    Cₛ^∞⟮IK₁; ℝ, q_P.AssociatedLine χ⟯ where
  toFun k₁ :=
    let core₁ := q_P.associatedLineCore χ
    let core₂ := iterQuotientLineCore q_S q_C dq.proj_scale_smul_std χ
    let k₂ := dq.baseDiffeomorph k₁
    (core₁.localTriv k₁).symmₗ ℝ k₁
      (χ.eval (dq.fiberScaleRatio k₁) * ((core₂.localTriv k₂) ⟨k₂, sec k₂⟩).2)
  contMDiff_toFun k₁ := by
    let core₁ := q_P.associatedLineCore χ
    let core₂ := iterQuotientLineCore q_S q_C dq.proj_scale_smul_std χ
    let k₂ := dq.baseDiffeomorph k₁
    rw [Bundle.contMDiffAt_section_iff, SmoothPrincipalQuotient.trivializationAt_associatedLine]
    let U : Set K₁ := q_P.trivOpen k₁ ∩ dq.baseDiffeomorph ⁻¹' iterTrivOpen q_S q_C k₂
    have hU_open : IsOpen U :=
      (q_P.isOpen_trivOpen k₁).inter
        ((isOpen_iterTrivOpen q_S q_C k₂).preimage dq.baseDiffeomorph.contMDiff.continuous)
    have hk₁U : k₁ ∈ U := ⟨q_P.mem_trivOpen_self k₁, mem_iterTrivOpen_self q_S q_C k₂⟩
    have hU_nhds : U ∈ 𝓝 k₁ := hU_open.mem_nhds hk₁U
    have hsec_triv : ContMDiffAt IK₂ 𝓘(ℝ, ℝ) ∞
        (fun k' ↦ ((core₂.localTriv k₂) ⟨k', sec k'⟩).2) k₂ := by
      have hs := sec.contMDiff k₂
      rw [Bundle.contMDiffAt_section_iff, trivializationAt_iterQuotientLine] at hs
      exact hs
    have hsec_comp : ContMDiffAt IK₁ 𝓘(ℝ, ℝ) ∞
        (fun k ↦ ((core₂.localTriv k₂) ⟨dq.baseDiffeomorph k, sec (dq.baseDiffeomorph k)⟩).2)
        k₁ := by
      change ContMDiffAt IK₁ 𝓘(ℝ, ℝ) ∞
        ((fun k' : K₂ ↦ ((core₂.localTriv k₂) ⟨k', sec k'⟩).2) ∘
          fun k : K₁ ↦ dq.baseDiffeomorph k) k₁
      exact hsec_triv.comp k₁ (dq.baseDiffeomorph.contMDiff k₁)
    have hy₂_smooth : ContMDiffAt IK₁ IP ∞
        (fun k ↦ q_std.proj (iterLocalSection q_S q_C k₂ (dq.baseDiffeomorph k))) k₁ := by
      have hloc : ContMDiffAt IK₂ IM ∞ (iterLocalSection q_S q_C k₂) k₂ :=
        (contMDiffOn_iterLocalSection q_S q_C k₂).contMDiffAt
          ((isOpen_iterTrivOpen q_S q_C k₂).mem_nhds (mem_iterTrivOpen_self q_S q_C k₂))
      exact (q_std.contMDiff_proj _).comp k₁ (hloc.comp k₁ (dq.baseDiffeomorph.contMDiff k₁))
    have hproj_y₂ : ∀ k ∈ U,
        q_P.proj (q_std.proj (iterLocalSection q_S q_C k₂ (dq.baseDiffeomorph k))) = k :=
      fun k hk ↦ by
        rw [← dq.baseDiffeomorph_symm_proj, proj_C_proj_S_iterLocalSection q_S q_C hk.2]
        exact dq.baseDiffeomorph.symm_apply_apply k
    have hcoord_nhds : q_P.proj ⁻¹' q_P.trivOpen k₁ ∈
        𝓝 (q_std.proj (iterLocalSection q_S q_C k₂ (dq.baseDiffeomorph k₁))) :=
      ((q_P.isOpen_trivOpen k₁).preimage q_P.contMDiff_proj.continuous).mem_nhds
        (by
          change q_P.proj (q_std.proj (iterLocalSection q_S q_C k₂ (dq.baseDiffeomorph k₁))) ∈
            q_P.trivOpen k₁
          rw [hproj_y₂ k₁ hk₁U]
          exact q_P.mem_trivOpen_self k₁)
    have hχ : ContMDiff IS 𝓘(ℝ, ℝ) ∞ χ.eval :=
      χ.contMDiff_val.congr fun s ↦ χ.eval_def s
    have hscale_smooth : ContMDiffAt IK₁ 𝓘(ℝ, ℝ) ∞
        (fun k ↦ χ.eval (q_P.localCoord k₁
          (q_std.proj (iterLocalSection q_S q_C k₂ (dq.baseDiffeomorph k))))) k₁ :=
      hχ.contMDiffAt.comp k₁ (((q_P.contMDiffOn_localCoord k₁).contMDiffAt hcoord_nhds).comp k₁
        hy₂_smooth)
    refine (hscale_smooth.mul hsec_comp).congr_of_eventuallyEq ?_
    filter_upwards [hU_nhds] with k hk
    let k' := dq.baseDiffeomorph k
    have hk_self : k ∈ q_P.trivOpen k := q_P.mem_trivOpen_self k
    have hk'_self : k' ∈ iterTrivOpen q_S q_C k' := mem_iterTrivOpen_self q_S q_C k'
    have htriv₁ : ((core₁.localTriv k₁) ⟨k, (core₁.localTriv k).symmₗ ℝ k
        (χ.eval (dq.fiberScaleRatio k) * ((core₂.localTriv k') ⟨k', sec k'⟩).2)⟩).2 =
        (χ.eval (q_P.transition k k₁ k))⁻¹ *
          (χ.eval (dq.fiberScaleRatio k) * ((core₂.localTriv k') ⟨k', sec k'⟩).2) :=
      q_P.localTriv_associatedLineCore_symmₗ χ k₁ k _
    have htriv₂ : ((core₂.localTriv k₂) ⟨k', sec k'⟩).2 =
        (χ.eval (iterScaleTransition q_S q_C k₂ k' k'))⁻¹ * ((core₂.localTriv k') ⟨k', sec k'⟩).2 :=
      localTriv_iterQuotientLineCore_eq_mul q_S q_C dq.proj_scale_smul_std χ k₂ k' (sec k')
    have hcoord_eq : q_P.localCoord k₁ (q_std.proj (iterLocalSection q_S q_C k₂ k')) =
        iterScaleTransition q_S q_C k₂ k' k' * (dq.fiberScaleRatio k * q_P.transition k₁ k k) := by
      apply q_P.smul_injective (x := q_P.localSection k₁ k)
      have hmem_p : q_P.proj (q_std.proj (iterLocalSection q_S q_C k₂ k')) ∈ q_P.trivOpen k₁ := by
        rw [hproj_y₂ k hk]; exact hk.1
      have hlhs := q_P.localCoord_smul_localSection k₁ hmem_p
      rw [hproj_y₂ k hk] at hlhs
      rw [hlhs, mul_smul, mul_smul, q_P.transition_smul_localSection hk.1 hk_self,
        dq.fiberScaleRatio_smul_localSection k, ← dq.proj_std_smul_scale,
        iterScaleTransition_smul_eq q_S q_C dq.proj_scale_smul_std hk.2 hk'_self,
        q_std.proj_smul]
    dsimp only [Pi.mul_apply]
    rw [htriv₁, htriv₂, hcoord_eq, SmoothRealCharacter.eval_mul, SmoothRealCharacter.eval_mul,
      q_P.transition_symm hk.1 hk_self, SmoothRealCharacter.eval_inv, inv_inv]
    have hne : χ.eval (iterScaleTransition q_S q_C k₂ k' k') ≠ 0 := χ.eval_ne_zero _
    field_simp [hne]

/-- Pushforward of a smooth section of `q_P.AssociatedLine χ → K₁` along `dq.baseDiffeomorph`
to a smooth section of `IterQuotientLine → K₂`. -/
def pushforwardPrimalSection
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C)
    (χ : SmoothRealCharacter IS S_grp)
    (sec : Cₛ^∞⟮IK₁; ℝ, q_P.AssociatedLine χ⟯) :
    Cₛ^∞⟮IK₂; ℝ, IterQuotientLine q_S q_C dq.proj_scale_smul_std χ⟯ where
  toFun k₂ :=
    let core₁ := q_P.associatedLineCore χ
    let core₂ := iterQuotientLineCore q_S q_C dq.proj_scale_smul_std χ
    let k₁ := dq.baseDiffeomorph.symm k₂
    (core₂.localTriv k₂).symmₗ ℝ k₂
      ((χ.eval (dq.fiberScaleRatio k₁))⁻¹ * ((core₁.localTriv k₁) ⟨k₁, sec k₁⟩).2)
  contMDiff_toFun k₂ := by
    let core₁ := q_P.associatedLineCore χ
    let core₂ := iterQuotientLineCore q_S q_C dq.proj_scale_smul_std χ
    let k₁ := dq.baseDiffeomorph.symm k₂
    rw [Bundle.contMDiffAt_section_iff, trivializationAt_iterQuotientLine]
    let V : Set K₂ := iterTrivOpen q_S q_C k₂ ∩ dq.baseDiffeomorph.symm ⁻¹' q_P.trivOpen k₁
    have hV_open : IsOpen V :=
      (isOpen_iterTrivOpen q_S q_C k₂).inter
        ((q_P.isOpen_trivOpen k₁).preimage dq.baseDiffeomorph.symm.contMDiff.continuous)
    have hk₂V : k₂ ∈ V := ⟨mem_iterTrivOpen_self q_S q_C k₂, q_P.mem_trivOpen_self k₁⟩
    have hV_nhds : V ∈ 𝓝 k₂ := hV_open.mem_nhds hk₂V
    have hsec_triv : ContMDiffAt IK₁ 𝓘(ℝ, ℝ) ∞
        (fun k ↦ ((core₁.localTriv k₁) ⟨k, sec k⟩).2) k₁ := by
      have hs := sec.contMDiff k₁
      rw [Bundle.contMDiffAt_section_iff,
        SmoothPrincipalQuotient.trivializationAt_associatedLine] at hs
      exact hs
    have hsec_comp : ContMDiffAt IK₂ 𝓘(ℝ, ℝ) ∞
        (fun k' ↦ ((core₁.localTriv k₁)
          ⟨dq.baseDiffeomorph.symm k', sec (dq.baseDiffeomorph.symm k')⟩).2) k₂ := by
      change ContMDiffAt IK₂ 𝓘(ℝ, ℝ) ∞
        ((fun k : K₁ ↦ ((core₁.localTriv k₁) ⟨k, sec k⟩).2) ∘
          fun k' : K₂ ↦ dq.baseDiffeomorph.symm k') k₂
      exact hsec_triv.comp k₂ (dq.baseDiffeomorph.symm.contMDiff k₂)
    have hy₂_smooth : ContMDiffAt IK₂ IP ∞
        (fun k' ↦ q_std.proj (iterLocalSection q_S q_C k₂ k')) k₂ :=
      (q_std.contMDiff_proj _).comp k₂ ((contMDiffOn_iterLocalSection q_S q_C k₂).contMDiffAt
        ((isOpen_iterTrivOpen q_S q_C k₂).mem_nhds (mem_iterTrivOpen_self q_S q_C k₂)))
    have hproj_y₂ : ∀ k' ∈ V,
        q_P.proj (q_std.proj (iterLocalSection q_S q_C k₂ k')) = dq.baseDiffeomorph.symm k' :=
      fun k' hk' ↦ by
        rw [← dq.baseDiffeomorph_symm_proj, proj_C_proj_S_iterLocalSection q_S q_C hk'.1]
    have hcoord_nhds : q_P.proj ⁻¹' q_P.trivOpen k₁ ∈
        𝓝 (q_std.proj (iterLocalSection q_S q_C k₂ k₂)) :=
      ((q_P.isOpen_trivOpen k₁).preimage q_P.contMDiff_proj.continuous).mem_nhds
        (by
          change q_P.proj (q_std.proj (iterLocalSection q_S q_C k₂ k₂)) ∈ q_P.trivOpen k₁
          rw [hproj_y₂ k₂ hk₂V]
          exact q_P.mem_trivOpen_self k₁)
    have hχinv : ContMDiff IS 𝓘(ℝ, ℝ) ∞ χ.inv.eval :=
      χ.inv.contMDiff_val.congr fun s ↦ χ.inv.eval_def s
    have hscale_smooth : ContMDiffAt IK₂ 𝓘(ℝ, ℝ) ∞
        (fun k' ↦ (χ.eval (q_P.localCoord k₁
          (q_std.proj (iterLocalSection q_S q_C k₂ k'))))⁻¹) k₂ := by
      have h := hχinv.contMDiffAt.comp k₂
        (((q_P.contMDiffOn_localCoord k₁).contMDiffAt hcoord_nhds).comp k₂ hy₂_smooth)
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun k' ↦ by simp)
    refine (hscale_smooth.mul hsec_comp).congr_of_eventuallyEq ?_
    filter_upwards [hV_nhds] with k' hk'
    let k := dq.baseDiffeomorph.symm k'
    have hk_self : k ∈ q_P.trivOpen k := q_P.mem_trivOpen_self k
    have hk'_self : k' ∈ iterTrivOpen q_S q_C k' := mem_iterTrivOpen_self q_S q_C k'
    have htriv₂ : ((core₂.localTriv k₂) ⟨k', (core₂.localTriv k').symmₗ ℝ k'
        ((χ.eval (dq.fiberScaleRatio k))⁻¹ * ((core₁.localTriv k) ⟨k, sec k⟩).2)⟩).2 =
        (χ.eval (iterScaleTransition q_S q_C k₂ k' k'))⁻¹ *
          ((χ.eval (dq.fiberScaleRatio k))⁻¹ * ((core₁.localTriv k) ⟨k, sec k⟩).2) :=
      localTriv_iterQuotientLineCore_symmₗ q_S q_C dq.proj_scale_smul_std χ k₂ k' _
    have htriv₁ : ((core₁.localTriv k₁) ⟨k, sec k⟩).2 =
        (χ.eval (q_P.transition k k₁ k))⁻¹ * ((core₁.localTriv k) ⟨k, sec k⟩).2 :=
      q_P.localTriv_associatedLineCore_eq_mul χ k₁ k (sec k)
    have hcoord_eq : q_P.localCoord k₁ (q_std.proj (iterLocalSection q_S q_C k₂ k')) =
        iterScaleTransition q_S q_C k₂ k' k' * (dq.fiberScaleRatio k * q_P.transition k₁ k k) := by
      apply q_P.smul_injective (x := q_P.localSection k₁ k)
      have hmem_p : q_P.proj (q_std.proj (iterLocalSection q_S q_C k₂ k')) ∈ q_P.trivOpen k₁ := by
        rw [hproj_y₂ k' hk']; exact hk'.2
      have hlhs := q_P.localCoord_smul_localSection k₁ hmem_p
      rw [hproj_y₂ k' hk'] at hlhs
      have hfsr := dq.fiberScaleRatio_smul_localSection k
      have hk'_eq : dq.baseDiffeomorph k = k' := dq.baseDiffeomorph.apply_symm_apply k'
      rw [hk'_eq] at hfsr
      rw [hlhs, mul_smul, mul_smul, q_P.transition_smul_localSection hk'.2 hk_self,
        hfsr, ← dq.proj_std_smul_scale,
        iterScaleTransition_smul_eq q_S q_C dq.proj_scale_smul_std hk'.1 hk'_self,
        q_std.proj_smul]
    dsimp only [Pi.mul_apply]
    rw [htriv₂, htriv₁, hcoord_eq, SmoothRealCharacter.eval_mul, SmoothRealCharacter.eval_mul,
      q_P.transition_symm hk'.2 hk_self, SmoothRealCharacter.eval_inv, inv_inv]
    have hne1 : χ.eval (iterScaleTransition q_S q_C k₂ k' k') ≠ 0 := χ.eval_ne_zero _
    have hne2 : χ.eval (dq.fiberScaleRatio k) ≠ 0 := χ.eval_ne_zero _
    have hne3 : χ.eval (q_P.transition k₁ k k) ≠ 0 := χ.eval_ne_zero _
    field_simp [hne1, hne2, hne3]
    rfl

/-- Primal smooth real line-bundle equivalence `Ψ : L → 𝒟⁰ / G` covering
`dq.baseDiffeomorph : K₁ ≃ₘ K₂` between `q_P.AssociatedLine χ → K₁` and
`IterQuotientLine → K₂`. -/
def primalLineBundleEquiv
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C)
    (χ : SmoothRealCharacter IS S_grp) :
    SmoothLineBundleEquiv IK₁ (q_P.AssociatedLine χ)
      IK₂ (IterQuotientLine q_S q_C dq.proj_scale_smul_std χ) where
  baseDiffeomorph := dq.baseDiffeomorph
  fiberEquiv k₁ :=
    let core₁ := q_P.associatedLineCore χ
    let core₂ := iterQuotientLineCore q_S q_C dq.proj_scale_smul_std χ
    let k₂ := dq.baseDiffeomorph k₁
    have hk₁ : k₁ ∈ (core₁.localTriv k₁).baseSet := by
      rw [SmoothPrincipalQuotient.baseSet_localTriv_associatedLineCore]
      exact q_P.mem_trivOpen_self k₁
    have hk₂ : k₂ ∈ (core₂.localTriv k₂).baseSet := by
      rw [baseSet_localTriv_iterQuotientLineCore]
      exact mem_iterTrivOpen_self q_S q_C k₂
    let e₁ : q_P.AssociatedLine χ k₁ ≃ₗ[ℝ] ℝ :=
      { toLinearMap := (core₁.localTriv k₁).linearMapAt ℝ k₁
        invFun := (core₁.localTriv k₁).symmₗ ℝ k₁
        left_inv := fun v ↦ Trivialization.symmₗ_linearMapAt (core₁.localTriv k₁) hk₁ v
        right_inv := fun r ↦ Trivialization.linearMapAt_symmₗ (core₁.localTriv k₁) hk₁ r }
    let e₂ : IterQuotientLine q_S q_C dq.proj_scale_smul_std χ k₂ ≃ₗ[ℝ] ℝ :=
      { toLinearMap := (core₂.localTriv k₂).linearMapAt ℝ k₂
        invFun := (core₂.localTriv k₂).symmₗ ℝ k₂
        left_inv := fun v ↦ Trivialization.symmₗ_linearMapAt (core₂.localTriv k₂) hk₂ v
        right_inv := fun r ↦ Trivialization.linearMapAt_symmₗ (core₂.localTriv k₂) hk₂ r }
    let mulScale : ℝ ≃ₗ[ℝ] ℝ :=
      Units.mulLeftLinearEquiv ℝ ℝ (χ.toMonoidHom (dq.fiberScaleRatio k₁))⁻¹
    e₁.trans (mulScale.trans e₂.symm)
  pullbackSectionEquiv :=
    { toFun := dq.pullbackPrimalSection χ
      invFun := dq.pushforwardPrimalSection χ
      left_inv := fun sec ↦ ContMDiffSection.ext fun k₂ ↦ by
        let core₁ := q_P.associatedLineCore χ
        let core₂ := iterQuotientLineCore q_S q_C dq.proj_scale_smul_std χ
        let k₁ := dq.baseDiffeomorph.symm k₂
        have hk₁ : k₁ ∈ (core₁.localTriv k₁).baseSet := by
          rw [SmoothPrincipalQuotient.baseSet_localTriv_associatedLineCore]
          exact q_P.mem_trivOpen_self k₁
        have hk₂ : k₂ ∈ (core₂.localTriv k₂).baseSet := by
          rw [baseSet_localTriv_iterQuotientLineCore]
          exact mem_iterTrivOpen_self q_S q_C k₂
        have hk₂_eq : dq.baseDiffeomorph k₁ = k₂ := dq.baseDiffeomorph.apply_symm_apply k₂
        change (core₂.localTriv k₂).symmₗ ℝ k₂
          ((χ.eval (dq.fiberScaleRatio k₁))⁻¹ *
            ((core₁.localTriv k₁) ⟨k₁, (core₁.localTriv k₁).symmₗ ℝ k₁
              (χ.eval (dq.fiberScaleRatio k₁) *
                ((core₂.localTriv (dq.baseDiffeomorph k₁))
                  ⟨dq.baseDiffeomorph k₁, sec (dq.baseDiffeomorph k₁)⟩).2)⟩).2) = sec k₂
        have hlin₁ := congrFun
          (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (core₁.localTriv k₁) hk₁)
          ((core₁.localTriv k₁).symmₗ ℝ k₁
            (χ.eval (dq.fiberScaleRatio k₁) *
              ((core₂.localTriv (dq.baseDiffeomorph k₁))
                ⟨dq.baseDiffeomorph k₁, sec (dq.baseDiffeomorph k₁)⟩).2))
        rw [← hlin₁, Trivialization.linearMapAt_symmₗ _ hk₁, ← mul_assoc,
          inv_mul_cancel₀ (χ.eval_ne_zero _), one_mul]
        have hsec_eq : ((core₂.localTriv (dq.baseDiffeomorph k₁))
            ⟨dq.baseDiffeomorph k₁, sec (dq.baseDiffeomorph k₁)⟩).2 =
            ((core₂.localTriv k₂) ⟨k₂, sec k₂⟩).2 :=
          congrArg (fun z ↦ ((core₂.localTriv z) ⟨z, sec z⟩).2) hk₂_eq
        rw [hsec_eq]
        have hlin₂ := congrFun
          (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (core₂.localTriv k₂) hk₂) (sec k₂)
        rw [← hlin₂]
        exact Trivialization.symmₗ_linearMapAt (core₂.localTriv k₂) hk₂ (sec k₂)
      right_inv := fun sec ↦ ContMDiffSection.ext fun k₁ ↦ by
        let core₁ := q_P.associatedLineCore χ
        let core₂ := iterQuotientLineCore q_S q_C dq.proj_scale_smul_std χ
        let k₂ := dq.baseDiffeomorph k₁
        have hk₁ : k₁ ∈ (core₁.localTriv k₁).baseSet := by
          rw [SmoothPrincipalQuotient.baseSet_localTriv_associatedLineCore]
          exact q_P.mem_trivOpen_self k₁
        have hk₂ : k₂ ∈ (core₂.localTriv k₂).baseSet := by
          rw [baseSet_localTriv_iterQuotientLineCore]
          exact mem_iterTrivOpen_self q_S q_C k₂
        have hk₁_eq : dq.baseDiffeomorph.symm k₂ = k₁ := dq.baseDiffeomorph.symm_apply_apply k₁
        change (core₁.localTriv k₁).symmₗ ℝ k₁
          (χ.eval (dq.fiberScaleRatio k₁) *
            ((core₂.localTriv k₂) ⟨k₂, (core₂.localTriv k₂).symmₗ ℝ k₂
              ((χ.eval (dq.fiberScaleRatio (dq.baseDiffeomorph.symm k₂)))⁻¹ *
                ((core₁.localTriv (dq.baseDiffeomorph.symm k₂))
                  ⟨dq.baseDiffeomorph.symm k₂, sec (dq.baseDiffeomorph.symm k₂)⟩).2)⟩).2) =
          sec k₁
        have hlin₂ := congrFun
          (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (core₂.localTriv k₂) hk₂)
          ((core₂.localTriv k₂).symmₗ ℝ k₂
            ((χ.eval (dq.fiberScaleRatio (dq.baseDiffeomorph.symm k₂)))⁻¹ *
              ((core₁.localTriv (dq.baseDiffeomorph.symm k₂))
                ⟨dq.baseDiffeomorph.symm k₂, sec (dq.baseDiffeomorph.symm k₂)⟩).2))
        rw [← hlin₂, Trivialization.linearMapAt_symmₗ _ hk₂]
        have hsec_eq : (χ.eval (dq.fiberScaleRatio (dq.baseDiffeomorph.symm k₂)))⁻¹ *
            ((core₁.localTriv (dq.baseDiffeomorph.symm k₂))
              ⟨dq.baseDiffeomorph.symm k₂, sec (dq.baseDiffeomorph.symm k₂)⟩).2 =
            (χ.eval (dq.fiberScaleRatio k₁))⁻¹ * ((core₁.localTriv k₁) ⟨k₁, sec k₁⟩).2 :=
          congrArg (fun z ↦ (χ.eval (dq.fiberScaleRatio z))⁻¹ *
            ((core₁.localTriv z) ⟨z, sec z⟩).2) hk₁_eq
        rw [hsec_eq, ← mul_assoc, mul_inv_cancel₀ (χ.eval_ne_zero _), one_mul]
        have hlin₁ := congrFun
          (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (core₁.localTriv k₁) hk₁) (sec k₁)
        rw [← hlin₁]
        exact Trivialization.symmₗ_linearMapAt (core₁.localTriv k₁) hk₁ (sec k₁)
      map_add' := fun sec₁ sec₂ ↦ ContMDiffSection.ext fun k₁ ↦ by
        let core₁ := q_P.associatedLineCore χ
        let core₂ := iterQuotientLineCore q_S q_C dq.proj_scale_smul_std χ
        let k₂ := dq.baseDiffeomorph k₁
        have hk₂ : k₂ ∈ (core₂.localTriv k₂).baseSet := by
          rw [baseSet_localTriv_iterQuotientLineCore]
          exact mem_iterTrivOpen_self q_S q_C k₂
        have hadd : ((core₂.localTriv k₂) ⟨k₂, (sec₁ + sec₂) k₂⟩).2 =
            ((core₂.localTriv k₂) ⟨k₂, sec₁ k₂⟩).2 + ((core₂.localTriv k₂) ⟨k₂, sec₂ k₂⟩).2 := by
          have h0 := congrFun
            (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (core₂.localTriv k₂) hk₂)
            ((sec₁ + sec₂) k₂)
          have h1 := congrFun
            (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (core₂.localTriv k₂) hk₂) (sec₁ k₂)
          have h2 := congrFun
            (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (core₂.localTriv k₂) hk₂) (sec₂ k₂)
          rw [← h0, ← h1, ← h2]
          exact map_add _ (sec₁ k₂) (sec₂ k₂)
        change (core₁.localTriv k₁).symmₗ ℝ k₁
            (χ.eval (dq.fiberScaleRatio k₁) * ((core₂.localTriv k₂) ⟨k₂, (sec₁ + sec₂) k₂⟩).2) =
          (core₁.localTriv k₁).symmₗ ℝ k₁
            (χ.eval (dq.fiberScaleRatio k₁) * ((core₂.localTriv k₂) ⟨k₂, sec₁ k₂⟩).2) +
          (core₁.localTriv k₁).symmₗ ℝ k₁
            (χ.eval (dq.fiberScaleRatio k₁) * ((core₂.localTriv k₂) ⟨k₂, sec₂ k₂⟩).2)
        rw [hadd, mul_add, map_add]
      map_smul' := fun r sec ↦ ContMDiffSection.ext fun k₁ ↦ by
        let core₁ := q_P.associatedLineCore χ
        let core₂ := iterQuotientLineCore q_S q_C dq.proj_scale_smul_std χ
        let k₂ := dq.baseDiffeomorph k₁
        have hk₂ : k₂ ∈ (core₂.localTriv k₂).baseSet := by
          rw [baseSet_localTriv_iterQuotientLineCore]
          exact mem_iterTrivOpen_self q_S q_C k₂
        have hsmul : ((core₂.localTriv k₂) ⟨k₂, (r • sec) k₂⟩).2 =
            r * ((core₂.localTriv k₂) ⟨k₂, sec k₂⟩).2 := by
          have h0 := congrFun
            (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (core₂.localTriv k₂) hk₂)
            ((r • sec) k₂)
          have h1 := congrFun
            (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (core₂.localTriv k₂) hk₂) (sec k₂)
          rw [← h0, ← h1]
          exact map_smul _ r (sec k₂)
        change (core₁.localTriv k₁).symmₗ ℝ k₁
            (χ.eval (dq.fiberScaleRatio k₁) * ((core₂.localTriv k₂) ⟨k₂, (r • sec) k₂⟩).2) =
          r • (core₁.localTriv k₁).symmₗ ℝ k₁
            (χ.eval (dq.fiberScaleRatio k₁) * ((core₂.localTriv k₂) ⟨k₂, sec k₂⟩).2)
        rw [hsmul, mul_left_comm, ← smul_eq_mul, map_smul] }
  pullbackSectionEquiv_apply sec k₁ := by
    let core₁ := q_P.associatedLineCore χ
    let core₂ := iterQuotientLineCore q_S q_C dq.proj_scale_smul_std χ
    let k₂ := dq.baseDiffeomorph k₁
    have hk₂ : k₂ ∈ (core₂.localTriv k₂).baseSet := by
      rw [baseSet_localTriv_iterQuotientLineCore]
      exact mem_iterTrivOpen_self q_S q_C k₂
    change (core₁.localTriv k₁).symmₗ ℝ k₁
        (χ.eval (dq.fiberScaleRatio k₁) * ((core₂.localTriv k₂) ⟨k₂, sec k₂⟩).2) =
      (core₁.localTriv k₁).symmₗ ℝ k₁
        ((Units.mulLeftLinearEquiv ℝ ℝ (χ.toMonoidHom (dq.fiberScaleRatio k₁))⁻¹).symm
          (((core₂.localTriv k₂).linearMapAt ℝ k₂) (sec k₂)))
    have hlin₂ := congrFun
      (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (core₂.localTriv k₂) hk₂) (sec k₂)
    rw [hlin₂]
    congr 1
    rw [LinearEquiv.eq_symm_apply, Units.mulLeftLinearEquiv_apply, Units.val_inv_eq_inv_val,
      ← χ.eval_def, ← mul_assoc, inv_mul_cancel₀ (χ.eval_ne_zero _), one_mul]

omit [LieGroup IG ∞ G] [ContMDiffConstSMul IM ∞ S_grp S] [ContMDiffConstSMul IM ∞ G S] in
@[simp] theorem baseDiffeomorph_primalLineBundleEquiv
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C)
    (χ : SmoothRealCharacter IS S_grp) :
    (dq.primalLineBundleEquiv χ).baseDiffeomorph = dq.baseDiffeomorph := by
  change dq.baseDiffeomorph = dq.baseDiffeomorph
  rfl

/-! #### Dual line bundle isomorphism `Ψ*` and duality with `Ψ` -/

/-- Pullback of a smooth section `sec` of `IterQuotientDualLine → K₂` to a smooth section of
`q_P.AssociatedDualLine χ → K₁`. -/
def pullbackIterSection
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C)
    (χ : SmoothRealCharacter IS S_grp)
    (sec : Cₛ^∞⟮IK₂; ℝ, IterQuotientDualLine q_S q_C dq.proj_scale_smul_std χ⟯) :
    Cₛ^∞⟮IK₁; ℝ, q_P.AssociatedDualLine χ⟯ :=
  let H_S := iterSectionToHomogeneous q_S q_C dq.proj_scale_smul_std χ sec
  let H_P : SmoothPrincipalQuotient.homogeneousFunctions (IP := IP) (P := P) χ :=
    ⟨descendInvariantFun q_std H_S.1
      (iterSectionToHomogeneous_std_invariant q_S q_C dq.proj_scale_smul_std χ sec), by
        rw [SmoothPrincipalQuotient.mem_homogeneousFunctions]
        intro s p
        obtain ⟨x, rfl⟩ := q_std.surjective_proj p
        have hH := H_S.2
        rw [SmoothPrincipalQuotient.mem_homogeneousFunctions] at hH
        rw [← dq.proj_std_smul_scale, descendInvariantFun_proj, descendInvariantFun_proj,
          hH s x]⟩
  q_P.homogeneousToSectionFun χ H_P

/-- Pushforward of a smooth section `h₁` of `q_P.AssociatedDualLine χ → K₁` to a smooth section of
`IterQuotientDualLine → K₂`. -/
def pushforwardDualSection
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C)
    (χ : SmoothRealCharacter IS S_grp)
    (h₁ : Cₛ^∞⟮IK₁; ℝ, q_P.AssociatedDualLine χ⟯) :
    Cₛ^∞⟮IK₂; ℝ, IterQuotientDualLine q_S q_C dq.proj_scale_smul_std χ⟯ :=
  let H_P := q_P.sectionToHomogeneousFun χ h₁
  invHomogeneousToIterSection q_S q_C dq.proj_scale_smul_std χ
    (H_P.1.comp q_std.projMap)
    (fun s x ↦ by
      have hH := H_P.2
      rw [SmoothPrincipalQuotient.mem_homogeneousFunctions] at hH
      simp only [ContMDiffMap.comp_apply, SmoothPrincipalQuotient.projMap_apply,
        dq.proj_std_smul_scale, hH s (q_std.proj x)])
    (fun g x ↦ by simp [q_std.proj_smul])

/-- Dual smooth real line-bundle equivalence `Ψ*` covering `dq.baseDiffeomorph : K₁ ≃ₘ K₂`
between `q_P.AssociatedDualLine χ → K₁` and `IterQuotientDualLine → K₂`, dual to
`primalLineBundleEquiv`. -/
def dualLineBundleEquiv
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C)
    (χ : SmoothRealCharacter IS S_grp) :
    SmoothLineBundleEquiv IK₁ (q_P.AssociatedDualLine χ)
      IK₂ (IterQuotientDualLine q_S q_C dq.proj_scale_smul_std χ) where
  baseDiffeomorph := dq.baseDiffeomorph
  fiberEquiv k₁ :=
    let core₁ := q_P.associatedDualLineCore χ
    let core₂ := iterQuotientDualLineCore q_S q_C dq.proj_scale_smul_std χ
    let k₂ := dq.baseDiffeomorph k₁
    let e₁ : q_P.AssociatedDualLine χ k₁ ≃ₗ[ℝ] ℝ :=
      { toLinearMap := (core₁.localTriv k₁).linearMapAt ℝ k₁
        invFun := (core₁.localTriv k₁).symmₗ ℝ k₁
        left_inv := fun v ↦ by
          have hk₁ : k₁ ∈ (core₁.localTriv k₁).baseSet := by
            rw [SmoothPrincipalQuotient.baseSet_localTriv_associatedDualLineCore]
            exact q_P.mem_trivOpen_self k₁
          exact Trivialization.symmₗ_linearMapAt (core₁.localTriv k₁) hk₁ v
        right_inv := fun r ↦ by
          have hk₁ : k₁ ∈ (core₁.localTriv k₁).baseSet := by
            rw [SmoothPrincipalQuotient.baseSet_localTriv_associatedDualLineCore]
            exact q_P.mem_trivOpen_self k₁
          exact Trivialization.linearMapAt_symmₗ (core₁.localTriv k₁) hk₁ r }
    let e₂ : IterQuotientDualLine q_S q_C dq.proj_scale_smul_std χ k₂ ≃ₗ[ℝ] ℝ :=
      { toLinearMap := (core₂.localTriv k₂).linearMapAt ℝ k₂
        invFun := (core₂.localTriv k₂).symmₗ ℝ k₂
        left_inv := fun v ↦ by
          have hk₂ : k₂ ∈ (core₂.localTriv k₂).baseSet := by
            rw [baseSet_localTriv_iterQuotientDualLineCore]
            exact mem_iterTrivOpen_self q_S q_C k₂
          exact Trivialization.symmₗ_linearMapAt (core₂.localTriv k₂) hk₂ v
        right_inv := fun r ↦ by
          have hk₂ : k₂ ∈ (core₂.localTriv k₂).baseSet := by
            rw [baseSet_localTriv_iterQuotientDualLineCore]
            exact mem_iterTrivOpen_self q_S q_C k₂
          exact Trivialization.linearMapAt_symmₗ (core₂.localTriv k₂) hk₂ r }
    let mulScale : ℝ ≃ₗ[ℝ] ℝ :=
      Units.mulLeftLinearEquiv ℝ ℝ (χ.toMonoidHom (dq.fiberScaleRatio k₁))
    e₁.trans (mulScale.trans e₂.symm)
  pullbackSectionEquiv :=
    { toFun := dq.pullbackIterSection χ
      invFun := dq.pushforwardDualSection χ
      left_inv := fun sec ↦ by
        let H_S := iterSectionToHomogeneous q_S q_C dq.proj_scale_smul_std χ sec
        have hcomp_eq : (q_P.sectionToHomogeneousFun χ (dq.pullbackIterSection χ sec)).1.comp
            q_std.projMap = H_S.1 := by
          unfold pullbackIterSection
          rw [q_P.sectionToHomogeneousFun_homogeneousToSectionFun, descendInvariantFun_comp_projMap]
        ext k
        let core₂ := iterQuotientDualLineCore q_S q_C dq.proj_scale_smul_std χ
        have hk₂ : k ∈ (core₂.localTriv k).baseSet := by
          rw [baseSet_localTriv_iterQuotientDualLineCore]
          exact mem_iterTrivOpen_self q_S q_C k
        rw [pushforwardDualSection, invHomogeneousToIterSection_apply, hcomp_eq,
          iterSectionToHomogeneous_apply_iterLocalSection]
        have hlin := congrFun
          (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (core₂.localTriv k) hk₂) (sec k)
        rw [← hlin]
        exact Trivialization.symmₗ_linearMapAt (core₂.localTriv k) hk₂ (sec k)
      right_inv := fun h₁ ↦ by
        apply (q_P.homogeneousFunctionsEquivSections χ).symm.injective
        apply Subtype.ext; ext p
        obtain ⟨x, rfl⟩ := q_std.surjective_proj p
        rw [q_P.homogeneousFunctionsEquivSections_symm_apply,
          q_P.homogeneousFunctionsEquivSections_symm_apply]
        unfold pullbackIterSection
        rw [q_P.sectionToHomogeneousFun_homogeneousToSectionFun, descendInvariantFun_proj]
        let H_P := q_P.sectionToHomogeneousFun χ h₁
        let F_S : SmoothPrincipalQuotient.homogeneousFunctions (IP := IM) (P := S) χ :=
          ⟨H_P.1.comp q_std.projMap, by
            rw [SmoothPrincipalQuotient.mem_homogeneousFunctions]
            intro s y
            have hH := H_P.2
            rw [SmoothPrincipalQuotient.mem_homogeneousFunctions] at hH
            simp only [ContMDiffMap.comp_apply, SmoothPrincipalQuotient.projMap_apply,
              dq.proj_std_smul_scale, hH s (q_std.proj y)]⟩
        let h_C := q_S.homogeneousToSectionFun χ F_S
        have hh_C :
            (equivariantContactQuotient q_S q_C dq.proj_scale_smul_std χ).IsEquivariantSection
              h_C := by
          rw [EquivariantLineBundleQuotient.isEquivariantSection_iff,
            equivariantContactQuotient_sectionAction, contactDualSectionAction_fixed_iff,
            q_S.sectionToHomogeneousFun_homogeneousToSectionFun]
          intro g y
          simp [F_S, q_std.proj_smul]
        have hpush_eq : dq.pushforwardDualSection χ h₁ =
            (equivariantContactQuotient q_S q_C dq.proj_scale_smul_std χ).descendSection
              h_C hh_C := by
          ext k
          rw [pushforwardDualSection, invHomogeneousToIterSection_apply,
            descendSection_equivariantContactQuotient_apply]
          have hF : (q_S.sectionToHomogeneousFun χ h_C).1 = H_P.1.comp q_std.projMap := by
            have := q_S.sectionToHomogeneousFun_homogeneousToSectionFun χ F_S
            exact congrArg Subtype.val this
          rw [hF]
        rw [hpush_eq, ← sectionToHomogeneousFun_liftSection_equivariantContactQuotient,
          EquivariantLineBundleQuotient.liftSection_descendSection]
        have hF : (q_S.sectionToHomogeneousFun χ h_C).1 = H_P.1.comp q_std.projMap := by
          have := q_S.sectionToHomogeneousFun_homogeneousToSectionFun χ F_S
          exact congrArg Subtype.val this
        rw [hF, ContMDiffMap.comp_apply, SmoothPrincipalQuotient.projMap_apply]
      map_add' := fun sec₁ sec₂ ↦ by
        apply (q_P.homogeneousFunctionsEquivSections χ).symm.injective
        apply Subtype.ext; ext p
        obtain ⟨x, rfl⟩ := q_std.surjective_proj p
        rw [q_P.homogeneousFunctionsEquivSections_symm_apply, map_add, Submodule.coe_add]
        simp only [ContMDiffMap.coe_add, Pi.add_apply,
          q_P.homogeneousFunctionsEquivSections_symm_apply]
        unfold pullbackIterSection
        rw [q_P.sectionToHomogeneousFun_homogeneousToSectionFun,
          q_P.sectionToHomogeneousFun_homogeneousToSectionFun,
          q_P.sectionToHomogeneousFun_homogeneousToSectionFun,
          descendInvariantFun_proj, descendInvariantFun_proj, descendInvariantFun_proj]
        have hadd := congrArg (fun h ↦ (q_S.sectionToHomogeneousFun χ h).1 x)
          ((equivariantContactQuotient q_S q_C dq.proj_scale_smul_std χ).liftSection_add sec₁ sec₂)
        rw [sectionToHomogeneousFun_liftSection_equivariantContactQuotient,
          q_S.sectionToHomogeneousFun_add χ, ContMDiffMap.coe_add, Pi.add_apply,
          sectionToHomogeneousFun_liftSection_equivariantContactQuotient,
          sectionToHomogeneousFun_liftSection_equivariantContactQuotient] at hadd
        exact hadd
      map_smul' := fun r sec ↦ by
        apply (q_P.homogeneousFunctionsEquivSections χ).symm.injective
        apply Subtype.ext; ext p
        obtain ⟨x, rfl⟩ := q_std.surjective_proj p
        rw [RingHom.id_apply, q_P.homogeneousFunctionsEquivSections_symm_apply, map_smul,
          Submodule.coe_smul_of_tower]
        simp only [ContMDiffMap.coe_smul, Pi.smul_apply,
          q_P.homogeneousFunctionsEquivSections_symm_apply]
        unfold pullbackIterSection
        rw [q_P.sectionToHomogeneousFun_homogeneousToSectionFun,
          q_P.sectionToHomogeneousFun_homogeneousToSectionFun,
          descendInvariantFun_proj, descendInvariantFun_proj]
        have hsmul := congrArg (fun h ↦ (q_S.sectionToHomogeneousFun χ h).1 x)
          ((equivariantContactQuotient q_S q_C dq.proj_scale_smul_std χ).liftSection_smul_real
            r sec)
        rw [sectionToHomogeneousFun_liftSection_equivariantContactQuotient,
          q_S.sectionToHomogeneousFun_smul_real χ, ContMDiffMap.coe_smul, Pi.smul_apply,
          sectionToHomogeneousFun_liftSection_equivariantContactQuotient] at hsmul
        exact hsmul }
  pullbackSectionEquiv_apply sec k₁ := by
    let core₁ := q_P.associatedDualLineCore χ
    let core₂ := iterQuotientDualLineCore q_S q_C dq.proj_scale_smul_std χ
    let k₂ := dq.baseDiffeomorph k₁
    have hk₂ : k₂ ∈ (core₂.localTriv k₂).baseSet := by
      rw [baseSet_localTriv_iterQuotientDualLineCore]
      exact mem_iterTrivOpen_self q_S q_C k₂
    let H_S := iterSectionToHomogeneous q_S q_C dq.proj_scale_smul_std χ sec
    let H_P : SmoothPrincipalQuotient.homogeneousFunctions (IP := IP) (P := P) χ :=
      ⟨descendInvariantFun q_std H_S.1
        (iterSectionToHomogeneous_std_invariant q_S q_C dq.proj_scale_smul_std χ sec), by
          rw [SmoothPrincipalQuotient.mem_homogeneousFunctions]
          intro s p
          obtain ⟨x, rfl⟩ := q_std.surjective_proj p
          have hH := H_S.2
          rw [SmoothPrincipalQuotient.mem_homogeneousFunctions] at hH
          rw [← dq.proj_std_smul_scale, descendInvariantFun_proj, descendInvariantFun_proj,
            hH s x]⟩
    have hk₁_triv : k₁ ∈ q_P.trivOpen k₁ := q_P.mem_trivOpen_self k₁
    have hk₁ : k₁ ∈ (core₁.localTriv k₁).baseSet := by
      rw [SmoothPrincipalQuotient.baseSet_localTriv_associatedDualLineCore]
      exact hk₁_triv
    have hlhs_coord :
        ((core₁.localTriv k₁) ⟨k₁, q_P.homogeneousToSectionFun χ H_P k₁⟩).2 =
          H_P.1 (q_P.localSection k₁ k₁) := by
      have hp := q_P.associatedDualPairing_homogeneousToSectionFun χ H_P
        (q_P.localSection k₁ k₁) 1
      have hpy : q_P.proj (q_P.localSection k₁ k₁) = k₁ := q_P.proj_localSection hk₁_triv
      have hmem_y : q_P.proj (q_P.localSection k₁ k₁) ∈ q_P.trivOpen k₁ := by
        rw [hpy]; exact hk₁_triv
      rw [q_P.associatedDualPairing_eq_localTriv χ k₁,
        q_P.associatedLineCore_localTriv_mk χ hmem_y 1,
        q_P.localCoord_localSection k₁ hk₁_triv,
        SmoothRealCharacter.eval_one, mul_one, mul_one, one_mul] at hp
      have hpair : (⟨q_P.proj (q_P.localSection k₁ k₁),
          q_P.homogeneousToSectionFun χ H_P (q_P.proj (q_P.localSection k₁ k₁))⟩ :
          TotalSpace ℝ (q_P.AssociatedDualLine χ)) =
          ⟨k₁, q_P.homogeneousToSectionFun χ H_P k₁⟩ :=
        congrArg (fun z ↦ (⟨z, q_P.homogeneousToSectionFun χ H_P z⟩ :
          TotalSpace ℝ (q_P.AssociatedDualLine χ))) hpy
      rwa [hpair] at hp
    have hlhs_eq : dq.pullbackIterSection χ sec k₁ =
        (core₁.localTriv k₁).symmₗ ℝ k₁ (H_P.1 (q_P.localSection k₁ k₁)) := by
      change q_P.homogeneousToSectionFun χ H_P k₁ = _
      have hlin := congrFun
        (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (core₁.localTriv k₁) hk₁)
        (q_P.homogeneousToSectionFun χ H_P k₁)
      rw [← hlhs_coord, ← hlin]
      exact (Trivialization.symmₗ_linearMapAt (core₁.localTriv k₁) hk₁ _).symm
    change dq.pullbackIterSection χ sec k₁ =
      (core₁.localTriv k₁).symmₗ ℝ k₁
        ((Units.mulLeftLinearEquiv ℝ ℝ (χ.toMonoidHom (dq.fiberScaleRatio k₁))).symm
          (((core₂.localTriv k₂).linearMapAt ℝ k₂) (sec k₂)))
    rw [hlhs_eq]
    congr 1
    have hlin₂ := congrFun
      (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (core₂.localTriv k₂) hk₂) (sec k₂)
    rw [hlin₂,
      ← iterSectionToHomogeneous_apply_iterLocalSection q_S q_C dq.proj_scale_smul_std χ sec k₂]
    have hHP_val : H_S.1 (iterLocalSection q_S q_C k₂ k₂) =
        H_P.1 (q_std.proj (iterLocalSection q_S q_C k₂ k₂)) :=
      (descendInvariantFun_proj q_std H_S.1 _ _).symm
    have hHP_scale : H_P.1 (dq.fiberScaleRatio k₁ • q_P.localSection k₁ k₁) =
        χ.eval (dq.fiberScaleRatio k₁) * H_P.1 (q_P.localSection k₁ k₁) := by
      have hH := H_P.2
      rw [SmoothPrincipalQuotient.mem_homogeneousFunctions] at hH
      exact hH _ _
    rw [hHP_val, ← dq.fiberScaleRatio_smul_localSection k₁, hHP_scale,
      LinearEquiv.eq_symm_apply, Units.mulLeftLinearEquiv_apply, ← χ.eval_def]

omit [ContMDiffConstSMul IM ∞ S_grp S] in
@[simp] theorem baseDiffeomorph_dualLineBundleEquiv
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C)
    (χ : SmoothRealCharacter IS S_grp) :
    (dq.dualLineBundleEquiv χ).baseDiffeomorph = dq.baseDiffeomorph := by
  change dq.baseDiffeomorph = dq.baseDiffeomorph
  rfl

omit [ContMDiffConstSMul IM ∞ S_grp S] in
/-- Duality between `dualLineBundleEquiv` and `primalLineBundleEquiv`: pairing
`(dualLineBundleEquiv χ).fiberEquiv k₁ α` with `(primalLineBundleEquiv χ).fiberEquiv k₁ v`
recovers the canonical pairing `q_P.associatedDualPairing χ k₁ α v`. -/
theorem iterQuotientPairing_dual_primal
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C)
    (χ : SmoothRealCharacter IS S_grp) (k₁ : K₁)
    (α : q_P.AssociatedDualLine χ k₁) (v : q_P.AssociatedLine χ k₁) :
    iterQuotientPairing q_S q_C dq.proj_scale_smul_std χ (dq.baseDiffeomorph k₁)
        ((dq.dualLineBundleEquiv χ).fiberEquiv k₁ α)
        ((dq.primalLineBundleEquiv χ).fiberEquiv k₁ v) =
      q_P.associatedDualPairing χ k₁ α v := by
  let k₂ := dq.baseDiffeomorph k₁
  have hk₁ : k₁ ∈ q_P.trivOpen k₁ := q_P.mem_trivOpen_self k₁
  have hk₂ : k₂ ∈ iterTrivOpen q_S q_C k₂ := mem_iterTrivOpen_self q_S q_C k₂
  have hk₁D : k₁ ∈ ((q_P.associatedDualLineCore χ).localTriv k₁).baseSet := by
    rw [SmoothPrincipalQuotient.baseSet_localTriv_associatedDualLineCore]; exact hk₁
  have hk₁L : k₁ ∈ ((q_P.associatedLineCore χ).localTriv k₁).baseSet := by
    rw [SmoothPrincipalQuotient.baseSet_localTriv_associatedLineCore]; exact hk₁
  let core₂D := iterQuotientDualLineCore q_S q_C dq.proj_scale_smul_std χ
  let core₂L := iterQuotientLineCore q_S q_C dq.proj_scale_smul_std χ
  have hk₂D : k₂ ∈ (core₂D.localTriv k₂).baseSet := by
    rw [baseSet_localTriv_iterQuotientDualLineCore]; exact hk₂
  have hk₂L : k₂ ∈ (core₂L.localTriv k₂).baseSet := by
    rw [baseSet_localTriv_iterQuotientLineCore]; exact hk₂
  let α' : IterQuotientDualLine q_S q_C dq.proj_scale_smul_std χ k₂ :=
    (dq.dualLineBundleEquiv χ).fiberEquiv k₁ α
  let v' : IterQuotientLine q_S q_C dq.proj_scale_smul_std χ k₂ :=
    (dq.primalLineBundleEquiv χ).fiberEquiv k₁ v
  change iterQuotientPairing q_S q_C dq.proj_scale_smul_std χ k₂ α' v' = _
  rw [iterQuotientPairing_eq_localTriv q_S q_C dq.proj_scale_smul_std χ k₂,
    q_P.associatedDualPairing_eq_localTriv χ k₁]
  have hD : ((core₂D.localTriv k₂) ⟨k₂, α'⟩).2 =
      χ.eval (dq.fiberScaleRatio k₁) *
        (((q_P.associatedDualLineCore χ).localTriv k₁) ⟨k₁, α⟩).2 := by
    have hlin₂ := congrFun
      (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (core₂D.localTriv k₂) hk₂D) α'
    have hlin₁ := congrFun
      (Trivialization.coe_linearMapAt_of_mem (R := ℝ)
        ((q_P.associatedDualLineCore χ).localTriv k₁) hk₁D) α
    rw [← hlin₂, ← hlin₁]
    change (core₂D.localTriv k₂).linearMapAt ℝ k₂
      ((core₂D.localTriv k₂).symmₗ ℝ k₂
        (Units.mulLeftLinearEquiv ℝ ℝ (χ.toMonoidHom (dq.fiberScaleRatio k₁))
          (((q_P.associatedDualLineCore χ).localTriv k₁).linearMapAt ℝ k₁ α))) = _
    rw [Trivialization.linearMapAt_symmₗ _ hk₂D, Units.mulLeftLinearEquiv_apply, ← χ.eval_def]
  have hL : ((core₂L.localTriv k₂) ⟨k₂, v'⟩).2 =
      (χ.eval (dq.fiberScaleRatio k₁))⁻¹ *
        (((q_P.associatedLineCore χ).localTriv k₁) ⟨k₁, v⟩).2 := by
    have hlin₂ := congrFun
      (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (core₂L.localTriv k₂) hk₂L) v'
    have hlin₁ := congrFun
      (Trivialization.coe_linearMapAt_of_mem (R := ℝ)
        ((q_P.associatedLineCore χ).localTriv k₁) hk₁L) v
    rw [← hlin₂, ← hlin₁]
    change (core₂L.localTriv k₂).linearMapAt ℝ k₂
      ((core₂L.localTriv k₂).symmₗ ℝ k₂
        (Units.mulLeftLinearEquiv ℝ ℝ (χ.toMonoidHom (dq.fiberScaleRatio k₁))⁻¹
          (((q_P.associatedLineCore χ).localTriv k₁).linearMapAt ℝ k₁ v))) = _
    rw [Trivialization.linearMapAt_symmₗ _ hk₂L, Units.mulLeftLinearEquiv_apply,
      Units.val_inv_eq_inv_val, ← χ.eval_def]
  rw [hD, hL]
  have hne : χ.eval (dq.fiberScaleRatio k₁) ≠ 0 := χ.eval_ne_zero _
  field_simp [hne]

omit [ContMDiffConstSMul IM ∞ S_grp S] in
/-- Section-level duality `⟨(Ψ* ∘ sec ∘ ψ)(k₁), v⟩ = ⟨sec(ψ k₁), Ψ(v)⟩`:
confirms that `(dualLineBundleEquiv χ).pullbackSectionEquiv` is the transpose of
`primalLineBundleEquiv χ`. -/
theorem associatedDualPairing_pullbackSection_eq
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C)
    (χ : SmoothRealCharacter IS S_grp)
    (sec : Cₛ^∞⟮IK₂; ℝ, IterQuotientDualLine q_S q_C dq.proj_scale_smul_std χ⟯)
    (k₁ : K₁) (v : q_P.AssociatedLine χ k₁) :
    q_P.associatedDualPairing χ k₁
        (((dq.dualLineBundleEquiv χ).pullbackSectionEquiv sec) k₁) v =
      iterQuotientPairing q_S q_C dq.proj_scale_smul_std χ (dq.baseDiffeomorph k₁)
        (sec (dq.baseDiffeomorph k₁)) ((dq.primalLineBundleEquiv χ).fiberEquiv k₁ v) := by
  rw [← dq.iterQuotientPairing_dual_primal χ k₁,
    (dq.dualLineBundleEquiv χ).pullbackSectionEquiv_apply sec k₁, LinearEquiv.apply_symm_apply]
  rfl

omit [ContMDiffConstSMul IM ∞ S_grp S] in
/-- Helper linking
`(q_P.sectionToHomogeneousFun χ ((dualLineBundleEquiv χ).pullbackSectionEquiv sec)).1`
with `(iterSectionToHomogeneous sec).1`: precomposing with `q_std.proj` recovers the homogeneous
function on `S`. -/
theorem sectionToHomogeneousFun_pullback_dualLineBundleEquiv
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C)
    (χ : SmoothRealCharacter IS S_grp)
    (sec : Cₛ^∞⟮IK₂; ℝ, IterQuotientDualLine q_S q_C dq.proj_scale_smul_std χ⟯) (x : S) :
    (q_P.sectionToHomogeneousFun χ
      ((dq.dualLineBundleEquiv χ).pullbackSectionEquiv sec)).1 (q_std.proj x) =
      (q_S.sectionToHomogeneousFun χ
        ((equivariantContactQuotient q_S q_C dq.proj_scale_smul_std χ).liftSection sec)).1 x := by
  change (q_P.sectionToHomogeneousFun χ (dq.pullbackIterSection χ sec)).1 (q_std.proj x) = _
  unfold pullbackIterSection
  rw [q_P.sectionToHomogeneousFun_homogeneousToSectionFun, descendInvariantFun_proj,
    sectionToHomogeneousFun_liftSection_equivariantContactQuotient]

/-- Compatibility of reduced Hamiltonian sections: `h_{H^G} = Ψ*(h_H^G ∘ ψ)`. -/
theorem pullback_reducedSection_eq
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ S] [T2Space S]
    [ContMDiffConstSMul IP ∞ S_grp P]
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C)
    {χ : SmoothRealCharacter IS S_grp} {sig : SmoothTwoForm IM S} {H : C^∞⟮IM, S; ℝ⟯}
    (hComp : CompatibleSymmetries q_std q_S χ sig H) :
    (dq.dualLineBundleEquiv χ).pullbackSectionEquiv
      ((equivariantContactQuotient q_S q_C dq.proj_scale_smul_std χ).descendSection
        hComp.symplecticScaling.isPoissonScalingAction.reducedSection
        (isEquivariantSection_contactReduced q_C dq.proj_scale_smul_std hComp)) =
      (isPoissonScalingAction_reducedP q_P dq.proj_std_smul_scale hComp).reducedSection := by
  apply (q_P.homogeneousFunctionsEquivSections χ).symm.injective
  apply Subtype.ext; ext p
  obtain ⟨x, rfl⟩ := q_std.surjective_proj p
  rw [q_P.homogeneousFunctionsEquivSections_symm_apply,
    q_P.homogeneousFunctionsEquivSections_symm_apply,
    dq.sectionToHomogeneousFun_pullback_dualLineBundleEquiv,
    EquivariantLineBundleQuotient.liftSection_descendSection,
    IsPoissonScalingAction.sectionToHomogeneousFun_reducedSection,
    IsPoissonScalingAction.sectionToHomogeneousFun_reducedSection,
    reducedHamiltonianP_proj]

/-- Isomorphism of reduced Kirillov structures: `dq.dualLineBundleEquiv χ` is a Kirillov
isomorphism between the standard-then-scaling Kirillov bracket `[·, ·]_{L*}` and the
scaling-then-standard Kirillov bracket `[·, ·]_{(𝒟⁰)*/G}`. -/
theorem isKirillovEquiv_paperBrackets
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ S] [T2Space S] [BoundarylessManifold IM S]
    [FiniteDimensional ℝ EC] [IsManifold IC ∞ C] [T2Space C] [BoundarylessManifold IC C]
    [ContMDiffConstSMul IP ∞ S_grp P]
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C)
    {χ : SmoothRealCharacter IS S_grp} {sig : SmoothTwoForm IM S} {H : C^∞⟮IM, S; ℝ⟯}
    (hComp : CompatibleSymmetries q_std q_S χ sig H) :
    (dq.dualLineBundleEquiv χ).IsKirillovEquiv
      (isPoissonScalingAction_reducedP q_P dq.proj_std_smul_scale hComp).paperKirillovBracket
      ((equivariantContactQuotient q_S q_C dq.proj_scale_smul_std χ).reducedKirillovBracket
        (isCompatibleKirillov_contact q_C dq.proj_scale_smul_std hComp)) := by
  rw [SmoothLineBundleEquiv.isKirillovEquiv_iff]
  intro s₁ s₂
  apply (q_P.homogeneousFunctionsEquivSections χ).symm.injective
  apply Subtype.ext; ext p
  obtain ⟨x, rfl⟩ := q_std.surjective_proj p
  rw [q_P.homogeneousFunctionsEquivSections_symm_apply,
    q_P.homogeneousFunctionsEquivSections_symm_apply,
    IsPoissonScalingAction.sectionToHomogeneousFun_paperKirillovBracket
      (isPoissonScalingAction_reducedP q_P dq.proj_std_smul_scale hComp),
    dq.sectionToHomogeneousFun_pullback_dualLineBundleEquiv,
    EquivariantLineBundleQuotient.liftSection_reducedKirillovBracket,
    hComp.symplecticScaling.isPoissonScalingAction.sectionToHomogeneousFun_paperKirillovBracket,
    reducedBracketP_proj]
  have e₁ : ((q_P.sectionToHomogeneousFun χ
      ((dq.dualLineBundleEquiv χ).pullbackSectionEquiv s₁)).1).comp q_std.projMap =
      (q_S.sectionToHomogeneousFun χ
        ((equivariantContactQuotient q_S q_C dq.proj_scale_smul_std χ).liftSection s₁)).1 :=
    ContMDiffMap.ext fun y ↦ by
      simp only [ContMDiffMap.comp_apply, SmoothPrincipalQuotient.projMap_apply,
        dq.sectionToHomogeneousFun_pullback_dualLineBundleEquiv]
  have e₂ : ((q_P.sectionToHomogeneousFun χ
      ((dq.dualLineBundleEquiv χ).pullbackSectionEquiv s₂)).1).comp q_std.projMap =
      (q_S.sectionToHomogeneousFun χ
        ((equivariantContactQuotient q_S q_C dq.proj_scale_smul_std χ).liftSection s₂)).1 :=
    ContMDiffMap.ext fun y ↦ by
      simp only [ContMDiffMap.comp_apply, SmoothPrincipalQuotient.projMap_apply,
        dq.sectionToHomogeneousFun_pullback_dualLineBundleEquiv]
  rw [e₁, e₂]

/-- `ψ`-relatedness of twice-reduced Hamiltonian vector fields: the reduced Hamiltonian vector
fields `X_{h_{H^G}}` on `(S / G) / S_grp` and `X_{h_H^G}` on `(S / S_grp) / G` are
`dq.baseDiffeomorph`-related. -/
theorem mfderiv_baseDiffeomorph_reducedHamiltonian
    [FiniteDimensional ℝ EM] [IsManifold IM ∞ S] [T2Space S] [BoundarylessManifold IM S]
    [FiniteDimensional ℝ EP] [IsManifold IP ∞ P] [T2Space P] [BoundarylessManifold IP P]
    [FiniteDimensional ℝ EC] [IsManifold IC ∞ C] [T2Space C] [BoundarylessManifold IC C]
    [FiniteDimensional ℝ EK₁] [IsManifold IK₁ ∞ K₁] [T2Space K₁] [BoundarylessManifold IK₁ K₁]
    [FiniteDimensional ℝ EK₂] [IsManifold IK₂ ∞ K₂] [T2Space K₂] [BoundarylessManifold IK₂ K₂]
    [ContMDiffConstSMul IP ∞ S_grp P] [ContMDiffConstSMul IC ∞ G C]
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁}
    {q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂}
    (dq : CommutingDoubleQuotient q_std q_S q_P q_C)
    {χ : SmoothRealCharacter IS S_grp} {sig : SmoothTwoForm IM S} {H : C^∞⟮IM, S; ℝ⟯}
    (hComp : CompatibleSymmetries q_std q_S χ sig H) (k₁ : K₁) :
    mfderiv IK₁ IK₂ dq.baseDiffeomorph k₁
      (IsKirillovBracket.symbolVectorField
        (IsPoissonScalingAction.isKirillovBracket_paperKirillovBracket
          (isPoissonScalingAction_reducedP q_P dq.proj_std_smul_scale hComp))
        (isPoissonScalingAction_reducedP q_P dq.proj_std_smul_scale hComp).reducedSection k₁) =
      (IsKirillovBracket.symbolVectorField
        (EquivariantLineBundleQuotient.isKirillovBracket_reducedKirillovBracket
          (equivariantContactQuotient q_S q_C dq.proj_scale_smul_std χ)
          (isCompatibleKirillov_contact q_C dq.proj_scale_smul_std hComp))
        ((equivariantContactQuotient q_S q_C dq.proj_scale_smul_std χ).descendSection
          hComp.symplecticScaling.isPoissonScalingAction.reducedSection
          (isEquivariantSection_contactReduced q_C dq.proj_scale_smul_std hComp))
        (dq.baseDiffeomorph k₁)) := by
  rw [← dq.pullback_reducedSection_eq hComp]
  exact (dq.dualLineBundleEquiv χ).mfderiv_symbolVectorField
    (IsPoissonScalingAction.isKirillovBracket_paperKirillovBracket
      (isPoissonScalingAction_reducedP q_P dq.proj_std_smul_scale hComp))
    (EquivariantLineBundleQuotient.isKirillovBracket_reducedKirillovBracket
      (equivariantContactQuotient q_S q_C dq.proj_scale_smul_std χ)
      (isCompatibleKirillov_contact q_C dq.proj_scale_smul_std hComp))
    (dq.isKirillovEquiv_paperBrackets hComp) _ k₁

end LineBundleAndKirillovEquiv

end CommutingDoubleQuotient

end Papers.arxiv_2307_04177
