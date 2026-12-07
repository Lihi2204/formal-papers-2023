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

public import Papers.arxiv_2307_04177.ScalingReduction

/-!
# Intrinsic Iterated Quotient Line Bundles `(𝒟⁰) / G` and `(𝒟⁰)* / G` over `C / G`

This module constructs the intrinsic primal and dual smooth real line bundles over the iterated
quotient `K₂ = (S / S_grp) / G` together with their canonical fiberwise duality pairing and the
`EquivariantLineBundleQuotient` structure connecting `q_S.AssociatedDualLine χ → C` to
`IterQuotientDualLine → K₂` (Sections 5.1–5.3 and Section 6 of `arXiv:2307.04177v3`).

## Main declarations

- `Papers.«arxiv-2307.04177».iterTrivOpen`, `Papers.«arxiv-2307.04177».iterLocalSection`,
  `Papers.«arxiv-2307.04177».iterScaleTransition`.
- `Papers.«arxiv-2307.04177».iterQuotientLineCore`,
  `Papers.«arxiv-2307.04177».IterQuotientLine` (primal quotient line bundle `𝒟⁰ / G → C / G`).
- `Papers.«arxiv-2307.04177».iterQuotientDualLineCore`,
  `Papers.«arxiv-2307.04177».IterQuotientDualLine` (dual quotient line bundle `(𝒟⁰)* / G → C / G`).
- `Papers.«arxiv-2307.04177».iterQuotientPairing`,
  `Papers.«arxiv-2307.04177».iterQuotientPairing_eq_localTriv`.
- `Papers.«arxiv-2307.04177».homogeneousStdAction`,
  `Papers.«arxiv-2307.04177».contactDualSectionAction`,
  `Papers.«arxiv-2307.04177».contactDualSectionAction_fixed_iff`.
- `Papers.«arxiv-2307.04177».invHomogeneousToIterSection`,
  `Papers.«arxiv-2307.04177».iterSectionToHomogeneous`,
  `Papers.«arxiv-2307.04177».equivariantContactQuotient`.

## Source correspondence

- `arXiv:2307.04177v3`, Sections 5.1–5.3 (Theorem 5.4) and Section 6 (Theorem 6.1).
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Function Kirillov Manifold Set TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2307_04177

/-! ### 1. Iterated quotient trivializations, primal & dual bundles, and duality pairing -/

section IteratedBundleCore

variable {ES HS S_grp : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S_grp] [ChartedSpace HS S_grp]
  [Group S_grp]
  {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S]
  {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C]
  {EK₂ HK₂ K₂ : Type*} [NormedAddCommGroup EK₂] [NormedSpace ℝ EK₂]
  [TopologicalSpace HK₂] {IK₂ : ModelWithCorners ℝ EK₂ HK₂} [TopologicalSpace K₂]
  [ChartedSpace HK₂ K₂]
  [MulAction S_grp S]
  [MulAction G C]

/-- Open trivialization chart around `i ∈ K₂ = C / G` for the iterated quotient `S → C → K₂`:
`k ∈ q_C.trivOpen i` whose `q_C.localSection i k` lies in `q_S.trivOpen (q_C.localSection i i)`. -/
def iterTrivOpen
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂) (i : K₂) : Set K₂ :=
  q_C.trivOpen i ∩ q_C.localSection i ⁻¹' q_S.trivOpen (q_C.localSection i i)

theorem isOpen_iterTrivOpen
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂) (i : K₂) :
    IsOpen (iterTrivOpen q_S q_C i) :=
  ContinuousOn.isOpen_inter_preimage
    (q_C.contMDiffOn_localSection i).continuousOn
    (q_C.isOpen_trivOpen i) (q_S.isOpen_trivOpen _)

theorem mem_iterTrivOpen_self
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂) (i : K₂) :
    i ∈ iterTrivOpen q_S q_C i :=
  ⟨q_C.mem_trivOpen_self i, q_S.mem_trivOpen_self (q_C.localSection i i)⟩

/-- Composite smooth local section `σ_i : iterTrivOpen i → S` lifting `k ∈ K₂` to `S`. -/
def iterLocalSection
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂) (i k : K₂) : S :=
  q_S.localSection (q_C.localSection i i) (q_C.localSection i k)

@[simp] theorem iterLocalSection_eq
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂) (i k : K₂) :
    iterLocalSection q_S q_C i k =
      q_S.localSection (q_C.localSection i i) (q_C.localSection i k) := by
  rfl

theorem proj_S_iterLocalSection
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂) {i k : K₂}
    (hk : k ∈ iterTrivOpen q_S q_C i) :
    q_S.proj (iterLocalSection q_S q_C i k) = q_C.localSection i k :=
  q_S.proj_localSection hk.2

theorem proj_C_proj_S_iterLocalSection
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂) {i k : K₂}
    (hk : k ∈ iterTrivOpen q_S q_C i) :
    q_C.proj (q_S.proj (iterLocalSection q_S q_C i k)) = k := by
  rw [proj_S_iterLocalSection q_S q_C hk, q_C.proj_localSection hk.1]

theorem contMDiffOn_iterLocalSection
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂) (i : K₂) :
    ContMDiffOn IK₂ IM ∞ (iterLocalSection q_S q_C i) (iterTrivOpen q_S q_C i) :=
  (q_S.contMDiffOn_localSection (q_C.localSection i i)).comp
    ((q_C.contMDiffOn_localSection i).mono inter_subset_left)
    (fun _ hk ↦ hk.2)

/-- `S_grp`-transition element `s_{ij}(k)` on `iterTrivOpen i ∩ iterTrivOpen j` characterized by
`s_{ij}(k) • iterLocalSection j k = q_C.transition i j k • iterLocalSection i k`. -/
def iterScaleTransition [MulAction G S]
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂) (i j k : K₂) : S_grp :=
  q_S.localCoord (q_C.localSection j j) (q_C.transition i j k • iterLocalSection q_S q_C i k)

theorem iterScaleTransition_smul_eq [MulAction G S]
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    {i j k : K₂} (hi : k ∈ iterTrivOpen q_S q_C i) (hj : k ∈ iterTrivOpen q_S q_C j) :
    iterScaleTransition q_S q_C i j k • iterLocalSection q_S q_C j k =
      q_C.transition i j k • iterLocalSection q_S q_C i k := by
  have hproj_eq : q_S.proj (q_C.transition i j k • iterLocalSection q_S q_C i k) =
      q_C.localSection j k := by
    rw [hcomm, proj_S_iterLocalSection q_S q_C hi, q_C.transition_smul_localSection hi.1 hj.1]
  have hmem : q_S.proj (q_C.transition i j k • iterLocalSection q_S q_C i k) ∈
      q_S.trivOpen (q_C.localSection j j) := by
    rw [hproj_eq]; exact hj.2
  have hcoord := q_S.localCoord_smul_localSection (q_C.localSection j j) hmem
  rw [hproj_eq] at hcoord
  exact hcoord

theorem iterScaleTransition_self [MulAction G S]
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    {i k : K₂} (hi : k ∈ iterTrivOpen q_S q_C i) :
    iterScaleTransition q_S q_C i i k = 1 := by
  apply q_S.smul_injective (x := iterLocalSection q_S q_C i k)
  rw [iterScaleTransition_smul_eq q_S q_C hcomm hi hi, q_C.transition_self hi.1,
    one_smul, one_smul]

theorem iterScaleTransition_mul_comp [MulAction G S] [SMulCommClass G S_grp S]
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    {i j l k : K₂}
    (hi : k ∈ iterTrivOpen q_S q_C i) (hj : k ∈ iterTrivOpen q_S q_C j)
    (hl : k ∈ iterTrivOpen q_S q_C l) :
    iterScaleTransition q_S q_C i j k * iterScaleTransition q_S q_C j l k =
      iterScaleTransition q_S q_C i l k := by
  apply q_S.smul_injective (x := iterLocalSection q_S q_C l k)
  rw [mul_smul, iterScaleTransition_smul_eq q_S q_C hcomm hj hl,
    ← smul_comm (q_C.transition j l k) (iterScaleTransition q_S q_C i j k),
    iterScaleTransition_smul_eq q_S q_C hcomm hi hj,
    ← mul_smul, q_C.transition_mul_transition hi.1 hj.1 hl.1,
    ← iterScaleTransition_smul_eq q_S q_C hcomm hi hl]

theorem contMDiffOn_iterScaleTransition [MulAction G S] [ContMDiffSMul IG IM ∞ G S]
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (i j : K₂) :
    ContMDiffOn IK₂ IS ∞ (iterScaleTransition q_S q_C i j)
      (iterTrivOpen q_S q_C i ∩ iterTrivOpen q_S q_C j) := by
  have htr : ContMDiffOn IK₂ IG ∞ (q_C.transition i j)
      (iterTrivOpen q_S q_C i ∩ iterTrivOpen q_S q_C j) :=
    (q_C.contMDiffOn_transition i j).mono fun _ hk ↦ ⟨hk.1.1, hk.2.1⟩
  have hsec : ContMDiffOn IK₂ IM ∞ (iterLocalSection q_S q_C i)
      (iterTrivOpen q_S q_C i ∩ iterTrivOpen q_S q_C j) :=
    (contMDiffOn_iterLocalSection q_S q_C i).mono inter_subset_left
  have hact : ContMDiffOn IK₂ IM ∞
      (fun k ↦ q_C.transition i j k • iterLocalSection q_S q_C i k)
      (iterTrivOpen q_S q_C i ∩ iterTrivOpen q_S q_C j) :=
    contMDiff_smul.comp_contMDiffOn (htr.prodMk hsec)
  refine (q_S.contMDiffOn_localCoord (q_C.localSection j j)).comp hact fun k hk ↦ ?_
  change q_S.proj (q_C.transition i j k • iterLocalSection q_S q_C i k) ∈
    q_S.trivOpen (q_C.localSection j j)
  rw [hcomm, proj_S_iterLocalSection q_S q_C hk.1, q_C.transition_smul_localSection hk.1.1 hk.2.1]
  exact hk.2.2

/-- **Intrinsic `VectorBundleCore` for the primal quotient line bundle `𝒟⁰ / G → C / G = K₂`**,
dual to `iterQuotientDualLineCore`, with transition cocycle `(χ(iterScaleTransition j i k))⁻¹`. -/
def iterQuotientLineCore [MulAction G S] [ContMDiffSMul IG IM ∞ G S] [SMulCommClass G S_grp S]
    [LieGroup IS ∞ S_grp]
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp) :
    VectorBundleCore ℝ K₂ ℝ K₂ where
  baseSet := iterTrivOpen q_S q_C
  isOpen_baseSet := isOpen_iterTrivOpen q_S q_C
  indexAt := id
  mem_baseSet_at := mem_iterTrivOpen_self q_S q_C
  coordChange i j k := (χ.eval (iterScaleTransition q_S q_C j i k))⁻¹ • ContinuousLinearMap.id ℝ ℝ
  coordChange_self i k hk v := by
    simp only [ContinuousLinearMap.id_apply,
      iterScaleTransition_self q_S q_C hcomm hk, SmoothRealCharacter.eval_one, inv_one, one_smul]
  continuousOn_coordChange i j := by
    have hχ : ContMDiff IS 𝓘(ℝ, ℝ) ∞ χ.inv.eval :=
      χ.inv.contMDiff_val.congr fun s ↦ χ.inv.eval_def s
    have htr : ContMDiffOn IK₂ IS ∞ (iterScaleTransition q_S q_C j i)
        (iterTrivOpen q_S q_C i ∩ iterTrivOpen q_S q_C j) :=
      (contMDiffOn_iterScaleTransition q_S q_C hcomm j i).mono fun _ hk ↦ ⟨hk.2, hk.1⟩
    have h1 : ContinuousOn (fun k ↦ χ.inv.eval (iterScaleTransition q_S q_C j i k))
        (iterTrivOpen q_S q_C i ∩ iterTrivOpen q_S q_C j) :=
      hχ.continuous.comp_continuousOn htr.continuousOn
    have h2 : ContinuousOn (fun k ↦ (χ.eval (iterScaleTransition q_S q_C j i k))⁻¹)
        (iterTrivOpen q_S q_C i ∩ iterTrivOpen q_S q_C j) :=
      h1.congr fun k _ ↦ by simp
    exact h2.smul continuousOn_const
  coordChange_comp i j l k hk v := by
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, ← SmoothRealCharacter.eval_mul,
      iterScaleTransition_mul_comp q_S q_C hcomm hk.2 hk.1.2 hk.1.1]

/-- Smooth vector bundle instance on `iterQuotientLineCore`. -/
instance isContMDiff_iterQuotientLineCore
    [MulAction G S] [ContMDiffSMul IG IM ∞ G S] [SMulCommClass G S_grp S] [LieGroup IS ∞ S_grp]
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp) :
    (iterQuotientLineCore q_S q_C hcomm χ).IsContMDiff IK₂ ∞ where
  contMDiffOn_coordChange i j := by
    have hχ : ContMDiff IS 𝓘(ℝ, ℝ) ∞ χ.inv.eval :=
      χ.inv.contMDiff_val.congr fun s ↦ χ.inv.eval_def s
    have htr : ContMDiffOn IK₂ IS ∞ (iterScaleTransition q_S q_C j i)
        (iterTrivOpen q_S q_C i ∩ iterTrivOpen q_S q_C j) :=
      (contMDiffOn_iterScaleTransition q_S q_C hcomm j i).mono fun _ hk ↦ ⟨hk.2, hk.1⟩
    have h1 : ContMDiffOn IK₂ 𝓘(ℝ, ℝ) ∞ (fun k ↦ χ.inv.eval (iterScaleTransition q_S q_C j i k))
        (iterTrivOpen q_S q_C i ∩ iterTrivOpen q_S q_C j) :=
      hχ.comp_contMDiffOn htr
    have h2 : ContMDiffOn IK₂ 𝓘(ℝ, ℝ) ∞ (fun k ↦ (χ.eval (iterScaleTransition q_S q_C j i k))⁻¹)
        (iterTrivOpen q_S q_C i ∩ iterTrivOpen q_S q_C j) :=
      h1.congr fun k _ ↦ by simp
    exact h2.smul contMDiffOn_const

/-- Fiber type of the intrinsic primal quotient line bundle `𝒟⁰ / G → C / G = K₂`. -/
abbrev IterQuotientLine
    [MulAction G S] [ContMDiffSMul IG IM ∞ G S] [SMulCommClass G S_grp S] [LieGroup IS ∞ S_grp]
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp) (k : K₂) : Type _ :=
  (iterQuotientLineCore q_S q_C hcomm χ).Fiber k

/-- **Intrinsic `VectorBundleCore` for the quotient dual line bundle `(𝒟⁰)* / G → C / G = K₂`**,
constructed purely from `q_S : S → C` and `q_C : C → K₂`. Over `iterTrivOpen i`, a section
corresponding to a `G`-invariant `χ`-homogeneous function `H : S → ℝ` has coordinate
`H(iterLocalSection i k)`, which transforms from chart `i` to chart `j` by multiplication by
`χ(iterScaleTransition j i k)`. -/
def iterQuotientDualLineCore [MulAction G S] [ContMDiffSMul IG IM ∞ G S] [SMulCommClass G S_grp S]
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp) :
    VectorBundleCore ℝ K₂ ℝ K₂ where
  baseSet := iterTrivOpen q_S q_C
  isOpen_baseSet := isOpen_iterTrivOpen q_S q_C
  indexAt := id
  mem_baseSet_at := mem_iterTrivOpen_self q_S q_C
  coordChange i j k := χ.eval (iterScaleTransition q_S q_C j i k) • ContinuousLinearMap.id ℝ ℝ
  coordChange_self i k hk v := by
    simp only [ContinuousLinearMap.id_apply,
      iterScaleTransition_self q_S q_C hcomm hk, SmoothRealCharacter.eval_one, one_smul]
  continuousOn_coordChange i j := by
    have hχ : ContMDiff IS 𝓘(ℝ, ℝ) ∞ χ.eval :=
      χ.contMDiff_val.congr fun s ↦ χ.eval_def s
    have htr : ContMDiffOn IK₂ IS ∞ (iterScaleTransition q_S q_C j i)
        (iterTrivOpen q_S q_C i ∩ iterTrivOpen q_S q_C j) :=
      (contMDiffOn_iterScaleTransition q_S q_C hcomm j i).mono fun _ hk ↦ ⟨hk.2, hk.1⟩
    exact (hχ.continuous.comp_continuousOn htr.continuousOn).smul continuousOn_const
  coordChange_comp i j l k hk v := by
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [← mul_assoc, ← SmoothRealCharacter.eval_mul,
      iterScaleTransition_mul_comp q_S q_C hcomm hk.2 hk.1.2 hk.1.1]

/-- Smooth vector bundle instance on `iterQuotientDualLineCore`. -/
instance isContMDiff_iterQuotientDualLineCore
    [MulAction G S] [ContMDiffSMul IG IM ∞ G S] [SMulCommClass G S_grp S]
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp) :
    (iterQuotientDualLineCore q_S q_C hcomm χ).IsContMDiff IK₂ ∞ where
  contMDiffOn_coordChange i j := by
    have hχ : ContMDiff IS 𝓘(ℝ, ℝ) ∞ χ.eval :=
      χ.contMDiff_val.congr fun s ↦ χ.eval_def s
    have htr : ContMDiffOn IK₂ IS ∞ (iterScaleTransition q_S q_C j i)
        (iterTrivOpen q_S q_C i ∩ iterTrivOpen q_S q_C j) :=
      (contMDiffOn_iterScaleTransition q_S q_C hcomm j i).mono fun _ hk ↦ ⟨hk.2, hk.1⟩
    exact (hχ.comp_contMDiffOn htr).smul contMDiffOn_const

/-- Fiber type of the intrinsic quotient dual line bundle `(𝒟⁰)* / G → C / G = K₂`. -/
abbrev IterQuotientDualLine
    [MulAction G S] [ContMDiffSMul IG IM ∞ G S] [SMulCommClass G S_grp S]
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp) (k : K₂) : Type _ :=
  (iterQuotientDualLineCore q_S q_C hcomm χ).Fiber k

@[simp] theorem baseSet_localTriv_iterQuotientLineCore
    [MulAction G S] [ContMDiffSMul IG IM ∞ G S] [SMulCommClass G S_grp S] [LieGroup IS ∞ S_grp]
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp) (i : K₂) :
    ((iterQuotientLineCore q_S q_C hcomm χ).localTriv i).baseSet = iterTrivOpen q_S q_C i := by
  rfl

@[simp] theorem baseSet_localTriv_iterQuotientDualLineCore
    [MulAction G S] [ContMDiffSMul IG IM ∞ G S] [SMulCommClass G S_grp S]
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp) (i : K₂) :
    ((iterQuotientDualLineCore q_S q_C hcomm χ).localTriv i).baseSet = iterTrivOpen q_S q_C i := by
  rfl

@[simp] theorem trivializationAt_iterQuotientLine
    [MulAction G S] [ContMDiffSMul IG IM ∞ G S] [SMulCommClass G S_grp S] [LieGroup IS ∞ S_grp]
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp) (k : K₂) :
    trivializationAt ℝ (IterQuotientLine q_S q_C hcomm χ) k =
      (iterQuotientLineCore q_S q_C hcomm χ).localTriv k := by
  rfl

/-- Local chart transition for `iterQuotientLineCore`. -/
theorem localTriv_iterQuotientLineCore_eq_mul
    [MulAction G S] [ContMDiffSMul IG IM ∞ G S] [SMulCommClass G S_grp S] [LieGroup IS ∞ S_grp]
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp) (i k : K₂)
    (v : IterQuotientLine q_S q_C hcomm χ k) :
    (((iterQuotientLineCore q_S q_C hcomm χ).localTriv i) ⟨k, v⟩).2 =
      (χ.eval (iterScaleTransition q_S q_C i k k))⁻¹ *
        (((iterQuotientLineCore q_S q_C hcomm χ).localTriv k) ⟨k, v⟩).2 := by
  have hk : k ∈ iterTrivOpen q_S q_C k := mem_iterTrivOpen_self q_S q_C k
  rw [VectorBundleCore.localTriv_apply, VectorBundleCore.localTriv_apply]
  let a : ℝ := v
  change ((χ.eval (iterScaleTransition q_S q_C i k k))⁻¹ • ContinuousLinearMap.id ℝ ℝ) a =
    (χ.eval (iterScaleTransition q_S q_C i k k))⁻¹ *
      ((χ.eval (iterScaleTransition q_S q_C k k k))⁻¹ • ContinuousLinearMap.id ℝ ℝ) a
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    iterScaleTransition_self q_S q_C hcomm hk, SmoothRealCharacter.eval_one, inv_one, one_mul]

/-- Evaluating `localTriv i` of `iterQuotientLineCore` on `(localTriv k).symmₗ ℝ k a`. -/
theorem localTriv_iterQuotientLineCore_symmₗ
    [MulAction G S] [ContMDiffSMul IG IM ∞ G S] [SMulCommClass G S_grp S] [LieGroup IS ∞ S_grp]
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp) (i k : K₂) (a : ℝ) :
    (((iterQuotientLineCore q_S q_C hcomm χ).localTriv i)
        ⟨k, ((iterQuotientLineCore q_S q_C hcomm χ).localTriv k).symmₗ ℝ k a⟩).2 =
      (χ.eval (iterScaleTransition q_S q_C i k k))⁻¹ * a := by
  have hk : k ∈ ((iterQuotientLineCore q_S q_C hcomm χ).localTriv k).baseSet :=
    mem_iterTrivOpen_self q_S q_C k
  rw [localTriv_iterQuotientLineCore_eq_mul q_S q_C hcomm χ i k]
  have hlin := congrFun
    (Trivialization.coe_linearMapAt_of_mem (R := ℝ)
      ((iterQuotientLineCore q_S q_C hcomm χ).localTriv k) hk)
    (((iterQuotientLineCore q_S q_C hcomm χ).localTriv k).symmₗ ℝ k a)
  rw [← hlin, Trivialization.linearMapAt_symmₗ _ hk]

/-- Canonical fiberwise bilinear duality pairing between `IterQuotientDualLine` (`(𝒟⁰)* / G`)
and `IterQuotientLine` (`𝒟⁰ / G`). -/
def iterQuotientPairing
    [MulAction G S] [ContMDiffSMul IG IM ∞ G S] [SMulCommClass G S_grp S] [LieGroup IS ∞ S_grp]
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp) (k : K₂) :
    IterQuotientDualLine q_S q_C hcomm χ k →ₗ[ℝ]
      IterQuotientLine q_S q_C hcomm χ k →ₗ[ℝ] ℝ :=
  let eD : IterQuotientDualLine q_S q_C hcomm χ k →ₗ[ℝ] ℝ :=
    ((iterQuotientDualLineCore q_S q_C hcomm χ).localTriv k).linearMapAt ℝ k
  let eL : IterQuotientLine q_S q_C hcomm χ k →ₗ[ℝ] ℝ :=
    ((iterQuotientLineCore q_S q_C hcomm χ).localTriv k).linearMapAt ℝ k
  (LinearMap.mul ℝ ℝ).compl₁₂ eD eL

/-- Chart-independence of `iterQuotientPairing`: in any chart `i`, the pairing is
the product of the dual coordinate and the primal line coordinate. -/
theorem iterQuotientPairing_eq_localTriv
    [MulAction G S] [ContMDiffSMul IG IM ∞ G S] [SMulCommClass G S_grp S] [LieGroup IS ∞ S_grp]
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp) (i : K₂) {k : K₂}
    (α : IterQuotientDualLine q_S q_C hcomm χ k) (v : IterQuotientLine q_S q_C hcomm χ k) :
    iterQuotientPairing q_S q_C hcomm χ k α v =
      (((iterQuotientDualLineCore q_S q_C hcomm χ).localTriv i) ⟨k, α⟩).2 *
        (((iterQuotientLineCore q_S q_C hcomm χ).localTriv i) ⟨k, v⟩).2 := by
  have hk : k ∈ iterTrivOpen q_S q_C k := mem_iterTrivOpen_self q_S q_C k
  have hkD : k ∈ ((iterQuotientDualLineCore q_S q_C hcomm χ).localTriv k).baseSet := hk
  have hkL : k ∈ ((iterQuotientLineCore q_S q_C hcomm χ).localTriv k).baseSet := hk
  have hlhs : iterQuotientPairing q_S q_C hcomm χ k α v =
      (((iterQuotientDualLineCore q_S q_C hcomm χ).localTriv k) ⟨k, α⟩).2 *
        (((iterQuotientLineCore q_S q_C hcomm χ).localTriv k) ⟨k, v⟩).2 := by
    dsimp only [iterQuotientPairing]
    rw [LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      Trivialization.coe_linearMapAt_of_mem _ hkD,
      Trivialization.coe_linearMapAt_of_mem _ hkL]
  rw [hlhs, VectorBundleCore.localTriv_apply, VectorBundleCore.localTriv_apply,
    VectorBundleCore.localTriv_apply, VectorBundleCore.localTriv_apply]
  let a : ℝ := α
  let b : ℝ := v
  change (χ.eval (iterScaleTransition q_S q_C k k k) • ContinuousLinearMap.id ℝ ℝ) a *
      ((χ.eval (iterScaleTransition q_S q_C k k k))⁻¹ • ContinuousLinearMap.id ℝ ℝ) b =
    (χ.eval (iterScaleTransition q_S q_C i k k) • ContinuousLinearMap.id ℝ ℝ) a *
      ((χ.eval (iterScaleTransition q_S q_C i k k))⁻¹ • ContinuousLinearMap.id ℝ ℝ) b
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    iterScaleTransition_self q_S q_C hcomm hk, SmoothRealCharacter.eval_one, inv_one, one_mul]
  have hne : χ.eval (iterScaleTransition q_S q_C i k k) ≠ 0 := χ.eval_ne_zero _
  field_simp [hne]

end IteratedBundleCore

/-! ### 2. `G`-representation on contact dual sections and `EquivariantLineBundleQuotient` -/

section EquivariantContactBundleQuotient

variable {ES HS S_grp : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S_grp] [ChartedSpace HS S_grp]
  [Group S_grp] [LieGroup IS ∞ S_grp]
  {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G]
  [Group G] [LieGroup IG ∞ G]
  {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S]
  {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C]
  {EK₂ HK₂ K₂ : Type*} [NormedAddCommGroup EK₂] [NormedSpace ℝ EK₂]
  [TopologicalSpace HK₂] {IK₂ : ModelWithCorners ℝ EK₂ HK₂} [TopologicalSpace K₂]
  [ChartedSpace HK₂ K₂]
  [MulAction S_grp S] [ContMDiffConstSMul IM ∞ S_grp S]
  [MulAction G S] [ContMDiffConstSMul IM ∞ G S] [ContMDiffSMul IG IM ∞ G S]
  [SMulCommClass G S_grp S]

/-- Induced `G`-action on `χ`-homogeneous functions on `S`: `(g • H)(x) = H(g⁻¹ • x)`. -/
def homogeneousStdAction (χ : SmoothRealCharacter IS S_grp) (g : G) :
    SmoothPrincipalQuotient.homogeneousFunctions (IP := IM) (P := S) χ →ₗ[ℝ]
      SmoothPrincipalQuotient.homogeneousFunctions (IP := IM) (P := S) χ where
  toFun H := ⟨H.1.comp (smulMap g⁻¹), by
    rw [SmoothPrincipalQuotient.mem_homogeneousFunctions]
    intro s x
    have hH := H.2
    rw [SmoothPrincipalQuotient.mem_homogeneousFunctions] at hH
    simp only [ContMDiffMap.comp_apply, smulMap_apply]
    rw [smul_comm g⁻¹ s x, hH s (g⁻¹ • x)]⟩
  map_add' _ _ := Subtype.ext <| ContMDiffMap.ext fun _ ↦ rfl
  map_smul' _ _ := Subtype.ext <| ContMDiffMap.ext fun _ ↦ rfl

omit [LieGroup IS ∞ S_grp] [TopologicalSpace G] [ContMDiffConstSMul IM ∞ S_grp S] in
@[simp] theorem homogeneousStdAction_apply (χ : SmoothRealCharacter IS S_grp) (g : G)
    (H : SmoothPrincipalQuotient.homogeneousFunctions (IP := IM) (P := S) χ) (x : S) :
    (homogeneousStdAction χ g H).1 x = H.1 (g⁻¹ • x) := by
  simp [homogeneousStdAction]

/-- Induced `G`-representation `G →* (Γ(L_C*) →ₗ[ℝ] Γ(L_C*))ˣ` on smooth sections of the contact
dual line bundle `q_S.AssociatedDualLine χ → C`. -/
def contactDualSectionAction
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (χ : SmoothRealCharacter IS S_grp) :
    G →* (Cₛ^∞⟮IC; ℝ, q_S.AssociatedDualLine χ⟯ →ₗ[ℝ]
      Cₛ^∞⟮IC; ℝ, q_S.AssociatedDualLine χ⟯)ˣ where
  toFun g :=
    let e := q_S.homogeneousFunctionsEquivSections χ
    let L_g : Cₛ^∞⟮IC; ℝ, q_S.AssociatedDualLine χ⟯ →ₗ[ℝ] Cₛ^∞⟮IC; ℝ, q_S.AssociatedDualLine χ⟯ :=
      e.toLinearMap.comp ((homogeneousStdAction (IM := IM) (S := S) χ g).comp e.symm.toLinearMap)
    let L_ginv : Cₛ^∞⟮IC; ℝ, q_S.AssociatedDualLine χ⟯ →ₗ[ℝ]
        Cₛ^∞⟮IC; ℝ, q_S.AssociatedDualLine χ⟯ :=
      e.toLinearMap.comp ((homogeneousStdAction (IM := IM) (S := S) χ g⁻¹).comp e.symm.toLinearMap)
    { val := L_g
      inv := L_ginv
      val_inv := LinearMap.ext fun h ↦ by
        apply e.symm.injective; apply Subtype.ext; ext x
        simp [L_g, L_ginv]
      inv_val := LinearMap.ext fun h ↦ by
        apply e.symm.injective; apply Subtype.ext; ext x
        simp [L_g, L_ginv] }
  map_one' := by
    apply Units.ext; ext h c
    apply congrArg (fun t : Cₛ^∞⟮IC; ℝ, q_S.AssociatedDualLine χ⟯ ↦ t c)
    apply (q_S.homogeneousFunctionsEquivSections χ).symm.injective
    apply Subtype.ext; ext x
    simp
  map_mul' g₁ g₂ := by
    apply Units.ext; ext h c
    apply congrArg (fun t : Cₛ^∞⟮IC; ℝ, q_S.AssociatedDualLine χ⟯ ↦ t c)
    apply (q_S.homogeneousFunctionsEquivSections χ).symm.injective
    apply Subtype.ext; ext x
    simp [mul_inv_rev, mul_smul]

omit [TopologicalSpace G] [ContMDiffConstSMul IM ∞ S_grp S] in
theorem sectionToHomogeneousFun_contactDualSectionAction
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (χ : SmoothRealCharacter IS S_grp) (g : G)
    (h : Cₛ^∞⟮IC; ℝ, q_S.AssociatedDualLine χ⟯) (x : S) :
    (q_S.sectionToHomogeneousFun χ
      ((contactDualSectionAction q_S χ g :
        Cₛ^∞⟮IC; ℝ, q_S.AssociatedDualLine χ⟯ →ₗ[ℝ]
          Cₛ^∞⟮IC; ℝ, q_S.AssociatedDualLine χ⟯) h)).1 x =
      (q_S.sectionToHomogeneousFun χ h).1 (g⁻¹ • x) := by
  have heq : q_S.sectionToHomogeneousFun χ
      ((contactDualSectionAction q_S χ g :
        Cₛ^∞⟮IC; ℝ, q_S.AssociatedDualLine χ⟯ →ₗ[ℝ]
          Cₛ^∞⟮IC; ℝ, q_S.AssociatedDualLine χ⟯) h) =
      homogeneousStdAction χ g (q_S.sectionToHomogeneousFun χ h) := by
    rw [← q_S.homogeneousFunctionsEquivSections_symm_apply χ]
    dsimp only [contactDualSectionAction, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [LinearEquiv.symm_apply_apply, q_S.homogeneousFunctionsEquivSections_symm_apply]
  rw [heq, homogeneousStdAction_apply]

omit [TopologicalSpace G] [ContMDiffConstSMul IM ∞ S_grp S] in
/-- Characterization of `G`-equivariant sections of `q_S.AssociatedDualLine χ → C`:
`h` is `G`-equivariant iff `H_h` is `G`-invariant. -/
theorem contactDualSectionAction_fixed_iff
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (χ : SmoothRealCharacter IS S_grp) (h : Cₛ^∞⟮IC; ℝ, q_S.AssociatedDualLine χ⟯) :
    (∀ g : G, (contactDualSectionAction q_S χ g :
      Cₛ^∞⟮IC; ℝ, q_S.AssociatedDualLine χ⟯ →ₗ[ℝ]
        Cₛ^∞⟮IC; ℝ, q_S.AssociatedDualLine χ⟯) h = h) ↔
      ∀ (g : G) (x : S),
        (q_S.sectionToHomogeneousFun χ h).1 (g • x) =
          (q_S.sectionToHomogeneousFun χ h).1 x := by
  constructor
  · intro hh g x
    have hginv := congrArg (fun t ↦ (q_S.sectionToHomogeneousFun χ t).1 x) (hh g⁻¹)
    simpa only [sectionToHomogeneousFun_contactDualSectionAction, inv_inv] using hginv
  · intro hinv g
    apply (q_S.homogeneousFunctionsEquivSections χ).symm.injective
    apply Subtype.ext; ext x
    rw [q_S.homogeneousFunctionsEquivSections_symm_apply,
      q_S.homogeneousFunctionsEquivSections_symm_apply,
      sectionToHomogeneousFun_contactDualSectionAction, hinv g⁻¹ x]

variable [MulAction G C]

/-- Forward map sending a `G`-invariant `χ`-homogeneous function `H : S → ℝ` to its descended
smooth section of `IterQuotientDualLine → K₂`. -/
def invHomogeneousToIterSection
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp)
    (H : C^∞⟮IM, S; ℝ⟯)
    (hH_scale : ∀ (s : S_grp) (x : S), H (s • x) = χ.eval s * H x)
    (hH_std : ∀ (g : G) (x : S), H (g • x) = H x) :
    Cₛ^∞⟮IK₂; ℝ, IterQuotientDualLine q_S q_C hcomm χ⟯ where
  toFun k :=
    ((iterQuotientDualLineCore q_S q_C hcomm χ).localTriv k).symmₗ ℝ k
      (H (iterLocalSection q_S q_C k k))
  contMDiff_toFun k₀ := by
    rw [Bundle.contMDiffAt_section_iff]
    have hk₀ : k₀ ∈ iterTrivOpen q_S q_C k₀ := mem_iterTrivOpen_self q_S q_C k₀
    have hU : iterTrivOpen q_S q_C k₀ ∈ 𝓝 k₀ := (isOpen_iterTrivOpen q_S q_C k₀).mem_nhds hk₀
    have hsmooth : ContMDiffAt IK₂ 𝓘(ℝ, ℝ) ∞
        (fun k ↦ H (iterLocalSection q_S q_C k₀ k)) k₀ :=
      (H.contMDiff _).comp k₀ ((contMDiffOn_iterLocalSection q_S q_C k₀).contMDiffAt hU)
    refine hsmooth.congr_of_eventuallyEq ?_
    filter_upwards [hU] with k hk
    let core := iterQuotientDualLineCore q_S q_C hcomm χ
    change ((core.localTriv k₀) ⟨k, (core.localTriv k).symmₗ ℝ k
        (H (iterLocalSection q_S q_C k k))⟩).2 = H (iterLocalSection q_S q_C k₀ k)
    have hk_self : k ∈ iterTrivOpen q_S q_C k := mem_iterTrivOpen_self q_S q_C k
    have hk_base : k ∈ (core.localTriv k).baseSet := hk_self
    rw [Trivialization.symmₗ_apply _ hk_base,
      VectorBundleCore.localTriv_symm_apply core k hk_base,
      VectorBundleCore.localTriv_apply]
    dsimp only [core, iterQuotientDualLineCore, id_eq]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      iterScaleTransition_self q_S q_C hcomm hk_self, SmoothRealCharacter.eval_one, one_mul]
    rw [← hH_scale, iterScaleTransition_smul_eq q_S q_C hcomm hk hk_self, hH_std]

/-- Underlying function `H_sec : S → ℝ` lifting a section `sec` of `IterQuotientDualLine → K₂`. -/
def iterSectionToHomogeneousRaw
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp)
    (sec : Cₛ^∞⟮IK₂; ℝ, IterQuotientDualLine q_S q_C hcomm χ⟯) (x : S) : ℝ :=
  let core := iterQuotientDualLineCore q_S q_C hcomm χ
  let c := q_S.proj x
  let k := q_C.proj c
  let g := q_C.localCoord k c
  (((core.localTriv k) ⟨k, sec k⟩).2) *
    χ.eval (q_S.localCoord (q_C.localSection k k) (g⁻¹ • x))

omit [LieGroup IS ∞ S_grp] [ContMDiffConstSMul IM ∞ S_grp S]
  [ContMDiffConstSMul IM ∞ G S] in
private theorem contMDiff_iterSectionToHomogeneousRaw
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp)
    (sec : Cₛ^∞⟮IK₂; ℝ, IterQuotientDualLine q_S q_C hcomm χ⟯) :
    ContMDiff IM 𝓘(ℝ, ℝ) ∞ (iterSectionToHomogeneousRaw q_S q_C hcomm χ sec) := by
  intro x₀
  let core := iterQuotientDualLineCore q_S q_C hcomm χ
  let c₀ := q_S.proj x₀
  let i := q_C.proj c₀
  have hi : i ∈ iterTrivOpen q_S q_C i := mem_iterTrivOpen_self q_S q_C i
  let V : Set S := {x : S | q_C.proj (q_S.proj x) ∈ iterTrivOpen q_S q_C i}
  have hV_open : IsOpen V :=
    (isOpen_iterTrivOpen q_S q_C i).preimage
      (q_C.contMDiff_proj.continuous.comp q_S.contMDiff_proj.continuous)
  have hx₀V : x₀ ∈ V := hi
  have hV_nhds : V ∈ 𝓝 x₀ := hV_open.mem_nhds hx₀V
  have hsec_triv : ContMDiffAt IK₂ 𝓘(ℝ, ℝ) ∞
      (fun k ↦ ((core.localTriv i) ⟨k, sec k⟩).2) i := by
    have hs := sec.contMDiff i
    rw [Bundle.contMDiffAt_section_iff] at hs
    exact hs
  have hproj_comp : ContMDiffAt IM IK₂ ∞ (fun x ↦ q_C.proj (q_S.proj x)) x₀ :=
    (q_C.contMDiff_proj (q_S.proj x₀)).comp x₀ (q_S.contMDiff_proj x₀)
  have h1 : ContMDiffAt IM 𝓘(ℝ, ℝ) ∞
      (fun x ↦ ((core.localTriv i) ⟨q_C.proj (q_S.proj x), sec (q_C.proj (q_S.proj x))⟩).2) x₀ := by
    change ContMDiffAt IM 𝓘(ℝ, ℝ) ∞
      ((fun k : K₂ ↦ ((core.localTriv i) ⟨k, sec k⟩).2) ∘ fun x : S ↦ q_C.proj (q_S.proj x)) x₀
    exact hsec_triv.comp x₀ hproj_comp
  have hg_smooth : ContMDiffAt IM IG ∞
      (fun x ↦ (q_C.localCoord i (q_S.proj x))⁻¹) x₀ := by
    have hloc : ContMDiffAt IM IG ∞ (q_C.localCoord i ∘ q_S.proj) x₀ :=
      ((q_C.contMDiffOn_localCoord i).contMDiffAt
        (((q_C.isOpen_trivOpen i).preimage q_C.contMDiff_proj.continuous).mem_nhds hi.1)).comp x₀
        (q_S.contMDiff_proj x₀)
    exact ((contMDiff_inv (I := IG) (G := G) (n := ∞)).contMDiffAt).comp x₀ hloc
  have hact_smooth : ContMDiffAt IM IM ∞
      (fun x ↦ (q_C.localCoord i (q_S.proj x))⁻¹ • x) x₀ :=
    ((contMDiff_smul (I := IG) (I' := IM) (G := G) (M := S) (n := ∞)).contMDiffAt).comp x₀
      (hg_smooth.prodMk (contMDiff_id.contMDiffAt))
  have hmem_S : ∀ x ∈ V,
      q_S.proj ((q_C.localCoord i (q_S.proj x))⁻¹ • x) ∈
        q_S.trivOpen (q_C.localSection i i) := fun x hx ↦ by
    have hgx : q_C.localCoord i (q_S.proj x) • q_C.localSection i (q_C.proj (q_S.proj x)) =
        q_S.proj x :=
      q_C.localCoord_smul_localSection i hx.1
    have hproj : q_S.proj ((q_C.localCoord i (q_S.proj x))⁻¹ • x) =
        q_C.localSection i (q_C.proj (q_S.proj x)) := by
      rw [hcomm, inv_smul_eq_iff, eq_comm]
      exact hgx
    rw [hproj]
    exact hx.2
  have hW_nhds : (q_S.proj ⁻¹' q_S.trivOpen (q_C.localSection i i)) ∈
      𝓝 ((q_C.localCoord i (q_S.proj x₀))⁻¹ • x₀) :=
    ((q_S.isOpen_trivOpen _).preimage q_S.contMDiff_proj.continuous).mem_nhds (hmem_S x₀ hx₀V)
  have hs_smooth : ContMDiffAt IM IS ∞
      ((q_S.localCoord (q_C.localSection i i)) ∘
        fun x ↦ (q_C.localCoord i (q_S.proj x))⁻¹ • x) x₀ := by
    have hloc_S : ContMDiffAt IM IS ∞ (q_S.localCoord (q_C.localSection i i))
        ((fun x : S ↦ (q_C.localCoord i (q_S.proj x))⁻¹ • x) x₀) :=
      (q_S.contMDiffOn_localCoord _).contMDiffAt hW_nhds
    exact ContMDiffAt.comp (g := q_S.localCoord (q_C.localSection i i))
      (f := fun x : S ↦ (q_C.localCoord i (q_S.proj x))⁻¹ • x) x₀ hloc_S hact_smooth
  have hχ : ContMDiff IS 𝓘(ℝ, ℝ) ∞ χ.eval :=
    χ.contMDiff_val.congr fun s ↦ χ.eval_def s
  have h2 : ContMDiffAt IM 𝓘(ℝ, ℝ) ∞
      (fun x ↦ χ.eval (q_S.localCoord (q_C.localSection i i)
        ((q_C.localCoord i (q_S.proj x))⁻¹ • x))) x₀ :=
    hχ.contMDiffAt.comp x₀ hs_smooth
  refine (h1.mul h2).congr_of_eventuallyEq ?_
  filter_upwards [hV_nhds] with x hx
  let c := q_S.proj x
  let k := q_C.proj c
  have hk_i : k ∈ iterTrivOpen q_S q_C i := hx
  have hk_k : k ∈ iterTrivOpen q_S q_C k := mem_iterTrivOpen_self q_S q_C k
  have htriv_rel : ((core.localTriv i) ⟨k, sec k⟩).2 =
      χ.eval (iterScaleTransition q_S q_C i k k) * ((core.localTriv k) ⟨k, sec k⟩).2 := by
    rw [VectorBundleCore.localTriv_apply, VectorBundleCore.localTriv_apply]
    let a : ℝ := sec k
    change (χ.eval (iterScaleTransition q_S q_C i k k) • ContinuousLinearMap.id ℝ ℝ) a =
      χ.eval (iterScaleTransition q_S q_C i k k) *
        (χ.eval (iterScaleTransition q_S q_C k k k) • ContinuousLinearMap.id ℝ ℝ) a
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      iterScaleTransition_self q_S q_C hcomm hk_k, SmoothRealCharacter.eval_one, one_mul]
  let s_k := q_S.localCoord (q_C.localSection k k) ((q_C.localCoord k c)⁻¹ • x)
  let s_i := q_S.localCoord (q_C.localSection i i) ((q_C.localCoord i c)⁻¹ • x)
  have hs_rel : s_k = s_i * iterScaleTransition q_S q_C i k k := by
    apply q_S.smul_injective (x := iterLocalSection q_S q_C k k)
    have hc_k : q_S.proj ((q_C.localCoord k c)⁻¹ • x) = q_C.localSection k k := by
      have hgk := q_C.localCoord_smul_localSection k hk_k.1
      rw [hcomm, inv_smul_eq_iff, eq_comm]
      exact hgk
    have hmem_k : q_S.proj ((q_C.localCoord k c)⁻¹ • x) ∈
        q_S.trivOpen (q_C.localSection k k) := by rw [hc_k]; exact hk_k.2
    have eq_k : s_k • iterLocalSection q_S q_C k k = (q_C.localCoord k c)⁻¹ • x := by
      have h := q_S.localCoord_smul_localSection (q_C.localSection k k) hmem_k
      simpa only [hc_k, iterLocalSection] using h
    have hc_i : q_S.proj ((q_C.localCoord i c)⁻¹ • x) = q_C.localSection i k := by
      have hgi := q_C.localCoord_smul_localSection i hk_i.1
      rw [hcomm, inv_smul_eq_iff, eq_comm]
      exact hgi
    have hmem_i : q_S.proj ((q_C.localCoord i c)⁻¹ • x) ∈
        q_S.trivOpen (q_C.localSection i i) := by rw [hc_i]; exact hk_i.2
    have eq_i : s_i • iterLocalSection q_S q_C i k = (q_C.localCoord i c)⁻¹ • x := by
      have h := q_S.localCoord_smul_localSection (q_C.localSection i i) hmem_i
      simpa only [hc_i, iterLocalSection] using h
    have htrans_C : q_C.localCoord i c = q_C.localCoord k c * q_C.transition i k k :=
      q_C.localCoord_eq_mul_transition hk_i.1 hk_k.1
    rw [eq_k, mul_smul, iterScaleTransition_smul_eq q_S q_C hcomm hk_i hk_k,
      ← smul_comm (q_C.transition i k k) s_i, eq_i, htrans_C, mul_inv_rev,
      mul_smul, smul_inv_smul]
  change ((core.localTriv k) ⟨k, sec k⟩).2 * χ.eval s_k =
    ((core.localTriv i) ⟨k, sec k⟩).2 * χ.eval s_i
  rw [htriv_rel, hs_rel, SmoothRealCharacter.eval_mul]
  ring

/-- Inverse map sending a smooth section `sec` of `IterQuotientDualLine → K₂` to its `G`-invariant
`χ`-homogeneous smooth function `H_sec : S → ℝ`. -/
def iterSectionToHomogeneous
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp)
    (sec : Cₛ^∞⟮IK₂; ℝ, IterQuotientDualLine q_S q_C hcomm χ⟯) :
    SmoothPrincipalQuotient.homogeneousFunctions (IP := IM) (P := S) χ :=
  let H : C^∞⟮IM, S; ℝ⟯ :=
    ⟨iterSectionToHomogeneousRaw q_S q_C hcomm χ sec,
      contMDiff_iterSectionToHomogeneousRaw q_S q_C hcomm χ sec⟩
  ⟨H, (SmoothPrincipalQuotient.mem_homogeneousFunctions χ H).mpr fun s x ↦ by
    change iterSectionToHomogeneousRaw q_S q_C hcomm χ sec (s • x) =
      χ.eval s * iterSectionToHomogeneousRaw q_S q_C hcomm χ sec x
    unfold iterSectionToHomogeneousRaw
    have hcs : q_S.proj (s • x) = q_S.proj x := q_S.proj_smul s x
    have hk_eq : q_C.proj (q_S.proj (s • x)) = q_C.proj (q_S.proj x) := by rw [hcs]
    let c := q_S.proj x
    let k := q_C.proj c
    let g := q_C.localCoord k c
    have hc_k : q_S.proj (g⁻¹ • x) = q_C.localSection k k := by
      have hk_k : k ∈ q_C.trivOpen k := q_C.mem_trivOpen_self k
      have hgk := q_C.localCoord_smul_localSection k hk_k
      rw [hcomm, inv_smul_eq_iff, eq_comm]
      exact hgk
    have hmem_k : q_S.proj (g⁻¹ • x) ∈ q_S.trivOpen (q_C.localSection k k) := by
      rw [hc_k]; exact q_S.mem_trivOpen_self _
    have hpair : (⟨q_C.proj (q_S.proj (s • x)), sec (q_C.proj (q_S.proj (s • x)))⟩ :
        TotalSpace ℝ (IterQuotientDualLine q_S q_C hcomm χ)) = ⟨k, sec k⟩ :=
      congrArg (fun z ↦ (⟨z, sec z⟩ : TotalSpace ℝ (IterQuotientDualLine q_S q_C hcomm χ))) hk_eq
    dsimp only
    rw [hpair, hcs, smul_comm (q_C.localCoord k c)⁻¹ s x,
      q_S.localCoord_smul (q_C.localSection k k) s hmem_k, SmoothRealCharacter.eval_mul]
    ring⟩

omit [LieGroup IS ∞ S_grp] [ContMDiffConstSMul IM ∞ S_grp S]
  [ContMDiffConstSMul IM ∞ G S] in
@[simp] theorem iterSectionToHomogeneous_apply
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp)
    (sec : Cₛ^∞⟮IK₂; ℝ, IterQuotientDualLine q_S q_C hcomm χ⟯) (x : S) :
    (iterSectionToHomogeneous q_S q_C hcomm χ sec).1 x =
      iterSectionToHomogeneousRaw q_S q_C hcomm χ sec x := by
  rfl

omit [LieGroup IS ∞ S_grp] [ContMDiffConstSMul IM ∞ S_grp S]
  [ContMDiffConstSMul IM ∞ G S] in
/-- `iterSectionToHomogeneous` produces a `G`-invariant function on `S`. -/
theorem iterSectionToHomogeneous_std_invariant
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp)
    (sec : Cₛ^∞⟮IK₂; ℝ, IterQuotientDualLine q_S q_C hcomm χ⟯)
    (g₀ : G) (x : S) :
    (iterSectionToHomogeneous q_S q_C hcomm χ sec).1 (g₀ • x) =
      (iterSectionToHomogeneous q_S q_C hcomm χ sec).1 x := by
  rw [iterSectionToHomogeneous_apply, iterSectionToHomogeneous_apply]
  unfold iterSectionToHomogeneousRaw
  let c := q_S.proj x
  let k := q_C.proj c
  have hcg : q_S.proj (g₀ • x) = g₀ • c := hcomm g₀ x
  have hkg : q_C.proj (q_S.proj (g₀ • x)) = k := by rw [hcg, q_C.proj_smul]
  have hk_k : k ∈ q_C.trivOpen k := q_C.mem_trivOpen_self k
  have hcoord_g : q_C.localCoord k (g₀ • c) = g₀ * q_C.localCoord k c :=
    q_C.localCoord_smul k g₀ hk_k
  have hpair : (⟨q_C.proj (q_S.proj (g₀ • x)), sec (q_C.proj (q_S.proj (g₀ • x)))⟩ :
      TotalSpace ℝ (IterQuotientDualLine q_S q_C hcomm χ)) = ⟨k, sec k⟩ :=
    congrArg (fun z ↦ (⟨z, sec z⟩ : TotalSpace ℝ (IterQuotientDualLine q_S q_C hcomm χ))) hkg
  dsimp only
  rw [hpair, hkg, hcg, hcoord_g, mul_inv_rev, mul_smul, inv_smul_smul]

omit [LieGroup IS ∞ S_grp] [ContMDiffConstSMul IM ∞ S_grp S]
  [ContMDiffConstSMul IM ∞ G S] in
/-- Evaluating `iterSectionToHomogeneous` at `iterLocalSection k k` recovers the local coordinate
of `sec` at `k`. -/
theorem iterSectionToHomogeneous_apply_iterLocalSection
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp)
    (sec : Cₛ^∞⟮IK₂; ℝ, IterQuotientDualLine q_S q_C hcomm χ⟯) (k : K₂) :
    (iterSectionToHomogeneous q_S q_C hcomm χ sec).1 (iterLocalSection q_S q_C k k) =
      (((iterQuotientDualLineCore q_S q_C hcomm χ).localTriv k) ⟨k, sec k⟩).2 := by
  rw [iterSectionToHomogeneous_apply]
  unfold iterSectionToHomogeneousRaw
  have hk : k ∈ iterTrivOpen q_S q_C k := mem_iterTrivOpen_self q_S q_C k
  have hc : q_S.proj (iterLocalSection q_S q_C k k) = q_C.localSection k k :=
    proj_S_iterLocalSection q_S q_C hk
  have hkc : q_C.proj (q_S.proj (iterLocalSection q_S q_C k k)) = k :=
    proj_C_proj_S_iterLocalSection q_S q_C hk
  have hg1 : q_C.localCoord k (q_C.localSection k k) = 1 :=
    q_C.localCoord_localSection k hk.1
  have hs1 : q_S.localCoord (q_C.localSection k k) (iterLocalSection q_S q_C k k) = 1 :=
    q_S.localCoord_localSection (q_C.localSection k k) hk.2
  have hpair : (⟨q_C.proj (q_S.proj (iterLocalSection q_S q_C k k)),
      sec (q_C.proj (q_S.proj (iterLocalSection q_S q_C k k)))⟩ :
      TotalSpace ℝ (IterQuotientDualLine q_S q_C hcomm χ)) = ⟨k, sec k⟩ :=
    congrArg (fun z ↦ (⟨z, sec z⟩ : TotalSpace ℝ (IterQuotientDualLine q_S q_C hcomm χ))) hkc
  dsimp only
  rw [hpair, hkc, hc, hg1, inv_one, one_smul, hs1, SmoothRealCharacter.eval_one, mul_one]

omit [LieGroup IS ∞ S_grp] [ContMDiffConstSMul IM ∞ S_grp S]
  [ContMDiffConstSMul IM ∞ G S] in
private theorem iterSectionToHomogeneous_smul_basic
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp)
    (f : C^∞⟮IK₂, K₂; ℝ⟯)
    (sec : Cₛ^∞⟮IK₂; ℝ, IterQuotientDualLine q_S q_C hcomm χ⟯) :
    (iterSectionToHomogeneous q_S q_C hcomm χ (f • sec)).1 =
      f.comp (q_C.projMap.comp q_S.projMap) *
        (iterSectionToHomogeneous q_S q_C hcomm χ sec).1 := by
  ext x
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.comp_apply,
    SmoothPrincipalQuotient.projMap_apply, iterSectionToHomogeneous_apply]
  unfold iterSectionToHomogeneousRaw
  let core := iterQuotientDualLineCore q_S q_C hcomm χ
  let k := q_C.proj (q_S.proj x)
  have hk_base : k ∈ (core.localTriv k).baseSet := mem_iterTrivOpen_self q_S q_C k
  have hsmul_triv : ((core.localTriv k) ⟨k, (f • sec) k⟩).2 =
      f k * ((core.localTriv k) ⟨k, sec k⟩).2 := by
    rw [ContMDiffSection.smul_apply]
    have h1 := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (core.localTriv k) hk_base)
      (f k • sec k)
    have h2 := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (core.localTriv k) hk_base)
      (sec k)
    rw [← h1, map_smul, smul_eq_mul, h2]
  dsimp only
  rw [hsmul_triv, mul_assoc]

omit [ContMDiffConstSMul IM ∞ S_grp S] [ContMDiffConstSMul IM ∞ G S] in
private theorem iterSectionToHomogeneous_eq_zero_iff
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp)
    (sec : Cₛ^∞⟮IK₂; ℝ, IterQuotientDualLine q_S q_C hcomm χ⟯) (c : C) :
    q_S.homogeneousToSectionFun χ (iterSectionToHomogeneous q_S q_C hcomm χ sec) c = 0 ↔
      sec (q_C.proj c) = 0 := by
  let core := iterQuotientDualLineCore q_S q_C hcomm χ
  obtain ⟨x, rfl⟩ := q_S.surjective_proj c
  let k := q_C.proj (q_S.proj x)
  let H := iterSectionToHomogeneous q_S q_C hcomm χ sec
  have hc_base : q_S.proj x ∈ ((q_S.associatedDualLineCore χ).localTriv (q_S.proj x)).baseSet := by
    rw [SmoothPrincipalQuotient.baseSet_localTriv_associatedDualLineCore]
    exact q_S.mem_trivOpen_self (q_S.proj x)
  have hk_base : k ∈ (core.localTriv k).baseSet := mem_iterTrivOpen_self q_S q_C k
  have hcoord : (((q_S.associatedDualLineCore χ).localTriv (q_S.proj x))
      ⟨q_S.proj x, q_S.homogeneousToSectionFun χ H (q_S.proj x)⟩).2 =
      H.1 (q_S.localSection (q_S.proj x) (q_S.proj x)) := by
    have hp := q_S.associatedDualPairing_homogeneousToSectionFun χ H
      (q_S.localSection (q_S.proj x) (q_S.proj x)) 1
    have hpy : q_S.proj (q_S.localSection (q_S.proj x) (q_S.proj x)) = q_S.proj x :=
      q_S.proj_localSection (q_S.mem_trivOpen_self (q_S.proj x))
    have hmem_y : q_S.proj (q_S.localSection (q_S.proj x) (q_S.proj x)) ∈
        q_S.trivOpen (q_S.proj x) := by
      rw [hpy]; exact q_S.mem_trivOpen_self (q_S.proj x)
    rw [q_S.associatedDualPairing_eq_localTriv χ (q_S.proj x),
      q_S.associatedLineCore_localTriv_mk χ hmem_y 1,
      q_S.localCoord_localSection (q_S.proj x) (q_S.mem_trivOpen_self (q_S.proj x)),
      SmoothRealCharacter.eval_one, mul_one, mul_one, one_mul] at hp
    have hpair : (⟨q_S.proj (q_S.localSection (q_S.proj x) (q_S.proj x)),
        q_S.homogeneousToSectionFun χ H
          (q_S.proj (q_S.localSection (q_S.proj x) (q_S.proj x)))⟩ :
        TotalSpace ℝ (q_S.AssociatedDualLine χ)) =
        ⟨q_S.proj x, q_S.homogeneousToSectionFun χ H (q_S.proj x)⟩ :=
      congrArg (fun z ↦ (⟨z, q_S.homogeneousToSectionFun χ H z⟩ :
        TotalSpace ℝ (q_S.AssociatedDualLine χ))) hpy
    rwa [hpair] at hp
  have hlhs : q_S.homogeneousToSectionFun χ H (q_S.proj x) = 0 ↔
      H.1 (q_S.localSection (q_S.proj x) (q_S.proj x)) = 0 := by
    constructor
    · intro h0
      have hlin := congrFun
        (Trivialization.coe_linearMapAt_of_mem (R := ℝ)
          ((q_S.associatedDualLineCore χ).localTriv (q_S.proj x)) hc_base)
        (0 : q_S.AssociatedDualLine χ (q_S.proj x))
      rw [map_zero] at hlin
      rw [← hcoord, h0, ← hlin]
    · intro h0
      have hlin := congrFun
        (Trivialization.coe_linearMapAt_of_mem (R := ℝ)
          ((q_S.associatedDualLineCore χ).localTriv (q_S.proj x)) hc_base)
        (q_S.homogeneousToSectionFun χ H (q_S.proj x))
      have hinv := Trivialization.symmₗ_linearMapAt (R := ℝ)
        ((q_S.associatedDualLineCore χ).localTriv (q_S.proj x)) hc_base
        (q_S.homogeneousToSectionFun χ H (q_S.proj x))
      rw [hlin, hcoord, h0, map_zero] at hinv
      exact hinv.symm
  have hrhs : sec k = 0 ↔ ((core.localTriv k) ⟨k, sec k⟩).2 = 0 := by
    constructor
    · intro h0
      have hlin := congrFun
        (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (core.localTriv k) hk_base)
        (0 : IterQuotientDualLine q_S q_C hcomm χ k)
      rw [map_zero] at hlin
      rw [h0, ← hlin]
    · intro h0
      have hlin := congrFun
        (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (core.localTriv k) hk_base) (sec k)
      have hinv := Trivialization.symmₗ_linearMapAt (R := ℝ) (core.localTriv k) hk_base (sec k)
      rw [hlin, h0, map_zero] at hinv
      exact hinv.symm
  rw [hlhs, hrhs]
  let y := q_S.localSection (q_S.proj x) (q_S.proj x)
  have hy_proj : q_S.proj y = q_S.proj x :=
    q_S.proj_localSection (q_S.mem_trivOpen_self (q_S.proj x))
  have hky : q_C.proj (q_S.proj y) = k := by rw [hy_proj]
  have hy_eval : H.1 y = ((core.localTriv k) ⟨k, sec k⟩).2 *
      χ.eval (q_S.localCoord (q_C.localSection k k)
        ((q_C.localCoord k (q_S.proj y))⁻¹ • y)) := by
    change iterSectionToHomogeneousRaw q_S q_C hcomm χ sec y = _
    unfold iterSectionToHomogeneousRaw
    have hpair : (⟨q_C.proj (q_S.proj y), sec (q_C.proj (q_S.proj y))⟩ :
        TotalSpace ℝ (IterQuotientDualLine q_S q_C hcomm χ)) = ⟨k, sec k⟩ :=
      congrArg (fun z ↦ (⟨z, sec z⟩ : TotalSpace ℝ (IterQuotientDualLine q_S q_C hcomm χ))) hky
    dsimp only
    rw [hpair, hky]
  rw [hy_eval, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_right (χ.eval_ne_zero _), fun h ↦ Or.inl h⟩

private def equivariantContactSectionsEquiv
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp) :
    fixedSectionSubmodule (contactDualSectionAction (G := G) q_S χ) ≃ₗ[ℝ]
      Cₛ^∞⟮IK₂; ℝ, IterQuotientDualLine q_S q_C hcomm χ⟯ where
  toFun hh :=
    invHomogeneousToIterSection q_S q_C hcomm χ
      (q_S.sectionToHomogeneousFun χ hh.1).1
      (by
        have hmem := (q_S.sectionToHomogeneousFun χ hh.1).2
        rwa [SmoothPrincipalQuotient.mem_homogeneousFunctions] at hmem)
      ((contactDualSectionAction_fixed_iff q_S χ hh.1).mp
        ((mem_fixedSectionSubmodule _ _).mp hh.2))
  invFun sec :=
    ⟨q_S.homogeneousToSectionFun χ (iterSectionToHomogeneous q_S q_C hcomm χ sec), by
      rw [mem_fixedSectionSubmodule, contactDualSectionAction_fixed_iff,
        q_S.sectionToHomogeneousFun_homogeneousToSectionFun]
      exact iterSectionToHomogeneous_std_invariant q_S q_C hcomm χ sec⟩
  left_inv hh := Subtype.ext <| by
    apply (q_S.homogeneousFunctionsEquivSections χ).symm.injective
    apply Subtype.ext; ext x
    rw [q_S.homogeneousFunctionsEquivSections_symm_apply,
      q_S.homogeneousFunctionsEquivSections_symm_apply,
      q_S.sectionToHomogeneousFun_homogeneousToSectionFun,
      iterSectionToHomogeneous_apply]
    unfold iterSectionToHomogeneousRaw
    let H := (q_S.sectionToHomogeneousFun χ hh.1).1
    have hH_scale : ∀ (s : S_grp) (y : S), H (s • y) = χ.eval s * H y := by
      have hm := (q_S.sectionToHomogeneousFun χ hh.1).2
      rwa [SmoothPrincipalQuotient.mem_homogeneousFunctions] at hm
    have hH_std : ∀ (g : G) (y : S), H (g • y) = H y :=
      (contactDualSectionAction_fixed_iff q_S χ hh.1).mp
        ((mem_fixedSectionSubmodule _ _).mp hh.2)
    let sec := invHomogeneousToIterSection q_S q_C hcomm χ H hH_scale hH_std
    let core := iterQuotientDualLineCore q_S q_C hcomm χ
    let k := q_C.proj (q_S.proj x)
    have hk_k : k ∈ iterTrivOpen q_S q_C k := mem_iterTrivOpen_self q_S q_C k
    have hk_base : k ∈ (core.localTriv k).baseSet := hk_k
    have hsec_coord : ((core.localTriv k) ⟨k, sec k⟩).2 =
        H (iterLocalSection q_S q_C k k) := by
      change ((core.localTriv k) ⟨k, (core.localTriv k).symmₗ ℝ k
          (H (iterLocalSection q_S q_C k k))⟩).2 = _
      rw [Trivialization.symmₗ_apply _ hk_base,
        VectorBundleCore.localTriv_symm_apply core k hk_base,
        VectorBundleCore.localTriv_apply]
      dsimp only [core, iterQuotientDualLineCore, id_eq]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        iterScaleTransition_self q_S q_C hcomm hk_k, SmoothRealCharacter.eval_one, one_mul]
    dsimp only
    rw [hsec_coord, mul_comm, ← hH_scale]
    have hc_k : q_S.proj ((q_C.localCoord k (q_S.proj x))⁻¹ • x) = q_C.localSection k k := by
      have hgk := q_C.localCoord_smul_localSection k hk_k.1
      rw [hcomm, inv_smul_eq_iff, eq_comm]
      exact hgk
    have hmem_k : q_S.proj ((q_C.localCoord k (q_S.proj x))⁻¹ • x) ∈
        q_S.trivOpen (q_C.localSection k k) := by
      rw [hc_k]; exact hk_k.2
    have hsx : q_S.localCoord (q_C.localSection k k)
        ((q_C.localCoord k (q_S.proj x))⁻¹ • x) •
        iterLocalSection q_S q_C k k = (q_C.localCoord k (q_S.proj x))⁻¹ • x := by
      have h := q_S.localCoord_smul_localSection (q_C.localSection k k) hmem_k
      simpa only [hc_k, iterLocalSection] using h
    rw [hsx, hH_std]
  right_inv sec := ContMDiffSection.ext fun k ↦ by
    let core := iterQuotientDualLineCore q_S q_C hcomm χ
    have hk_k : k ∈ iterTrivOpen q_S q_C k := mem_iterTrivOpen_self q_S q_C k
    have hk_base : k ∈ (core.localTriv k).baseSet := hk_k
    change (core.localTriv k).symmₗ ℝ k
      ((q_S.sectionToHomogeneousFun χ
        (q_S.homogeneousToSectionFun χ
          (iterSectionToHomogeneous q_S q_C hcomm χ sec))).1
        (iterLocalSection q_S q_C k k)) = sec k
    rw [q_S.sectionToHomogeneousFun_homogeneousToSectionFun,
      iterSectionToHomogeneous_apply_iterLocalSection]
    have hlin := congrFun
      (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (core.localTriv k) hk_base) (sec k)
    rw [← hlin]
    exact Trivialization.symmₗ_linearMapAt (R := ℝ) (core.localTriv k) hk_base (sec k)
  map_add' hh₁ hh₂ := ContMDiffSection.ext fun k ↦ by
    let core := iterQuotientDualLineCore q_S q_C hcomm χ
    have hadd : (q_S.sectionToHomogeneousFun χ (hh₁.1 + hh₂.1)).1 =
        (q_S.sectionToHomogeneousFun χ hh₁.1).1 +
          (q_S.sectionToHomogeneousFun χ hh₂.1).1 :=
      q_S.sectionToHomogeneousFun_add χ hh₁.1 hh₂.1
    change (core.localTriv k).symmₗ ℝ k
      ((q_S.sectionToHomogeneousFun χ (hh₁.1 + hh₂.1)).1
        (iterLocalSection q_S q_C k k)) = _
    rw [hadd, ContMDiffMap.coe_add, Pi.add_apply, map_add]
    rfl
  map_smul' r hh := ContMDiffSection.ext fun k ↦ by
    let core := iterQuotientDualLineCore q_S q_C hcomm χ
    have hsmul : (q_S.sectionToHomogeneousFun χ (r • hh.1)).1 =
        r • (q_S.sectionToHomogeneousFun χ hh.1).1 :=
      q_S.sectionToHomogeneousFun_smul_real χ r hh.1
    change (core.localTriv k).symmₗ ℝ k
      ((q_S.sectionToHomogeneousFun χ (r • hh.1)).1
        (iterLocalSection q_S q_C k k)) = _
    rw [hsmul, ContMDiffMap.coe_smul, Pi.smul_apply, map_smul]
    rfl

omit [ContMDiffConstSMul IM ∞ S_grp S] in
private theorem equivariantContactSectionsEquiv_symm_val
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp)
    (sec : Cₛ^∞⟮IK₂; ℝ, IterQuotientDualLine q_S q_C hcomm χ⟯) :
    ((equivariantContactSectionsEquiv q_S q_C hcomm χ).symm sec).1 =
      q_S.homogeneousToSectionFun χ (iterSectionToHomogeneous q_S q_C hcomm χ sec) :=
  rfl

/-- **Canonical `EquivariantLineBundleQuotient`** for `q_S.AssociatedDualLine χ → C` over
`q_C : C → K₂` onto `IterQuotientDualLine → K₂`. -/
def equivariantContactQuotient
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp) :
    EquivariantLineBundleQuotient q_C
      (q_S.AssociatedDualLine χ) (IterQuotientDualLine q_S q_C hcomm χ) where
  sectionAction := contactDualSectionAction q_S χ
  sectionAction_smul_function g F F_g h hFg := by
    apply (q_S.homogeneousFunctionsEquivSections χ).symm.injective
    apply Subtype.ext; ext x
    rw [q_S.homogeneousFunctionsEquivSections_symm_apply,
      q_S.homogeneousFunctionsEquivSections_symm_apply,
      q_S.sectionToHomogeneousFun_smul χ,
      sectionToHomogeneousFun_contactDualSectionAction,
      q_S.sectionToHomogeneousFun_smul χ]
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.comp_apply,
      SmoothPrincipalQuotient.projMap_apply, sectionToHomogeneousFun_contactDualSectionAction,
      hcomm]
    have hFgx : F_g (q_S.proj x) = F (g⁻¹ • q_S.proj x) := by
      simpa only [smul_inv_smul] using hFg (g⁻¹ • q_S.proj x)
    rw [hFgx]
  equivariantSectionsEquiv := equivariantContactSectionsEquiv q_S q_C hcomm χ
  symm_smul_basic f sec := by
    rw [equivariantContactSectionsEquiv_symm_val, equivariantContactSectionsEquiv_symm_val]
    apply (q_S.homogeneousFunctionsEquivSections χ).symm.injective
    apply Subtype.ext
    rw [q_S.homogeneousFunctionsEquivSections_symm_apply,
      q_S.homogeneousFunctionsEquivSections_symm_apply,
      q_S.sectionToHomogeneousFun_homogeneousToSectionFun,
      q_S.sectionToHomogeneousFun_smul χ,
      q_S.sectionToHomogeneousFun_homogeneousToSectionFun]
    exact iterSectionToHomogeneous_smul_basic q_S q_C hcomm χ f sec
  symm_apply_eq_zero_iff sec c := by
    rw [equivariantContactSectionsEquiv_symm_val]
    exact iterSectionToHomogeneous_eq_zero_iff q_S q_C hcomm χ sec c

omit [ContMDiffConstSMul IM ∞ S_grp S] in
@[simp] theorem equivariantContactQuotient_sectionAction
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp) :
    (equivariantContactQuotient q_S q_C hcomm χ).sectionAction =
      contactDualSectionAction q_S χ := by
  rfl

omit [ContMDiffConstSMul IM ∞ S_grp S] in
@[simp] theorem sectionToHomogeneousFun_liftSection_equivariantContactQuotient
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp)
    (sec : Cₛ^∞⟮IK₂; ℝ, IterQuotientDualLine q_S q_C hcomm χ⟯) :
    q_S.sectionToHomogeneousFun χ
      ((equivariantContactQuotient q_S q_C hcomm χ).liftSection sec) =
      iterSectionToHomogeneous q_S q_C hcomm χ sec := by
  rw [EquivariantLineBundleQuotient.liftSection_def]
  change q_S.sectionToHomogeneousFun χ
    (((equivariantContactSectionsEquiv q_S q_C hcomm χ).symm sec).1) = _
  rw [equivariantContactSectionsEquiv_symm_val]
  exact q_S.sectionToHomogeneousFun_homogeneousToSectionFun χ _

omit [LieGroup IS ∞ S_grp] [LieGroup IG ∞ G] [ContMDiffConstSMul IM ∞ S_grp S]
  [ContMDiffConstSMul IM ∞ G S] in
@[simp] theorem invHomogeneousToIterSection_apply
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp)
    (H : C^∞⟮IM, S; ℝ⟯)
    (hH_scale : ∀ (s : S_grp) (x : S), H (s • x) = χ.eval s * H x)
    (hH_std : ∀ (g : G) (x : S), H (g • x) = H x) (k : K₂) :
    invHomogeneousToIterSection q_S q_C hcomm χ H hH_scale hH_std k =
      ((iterQuotientDualLineCore q_S q_C hcomm χ).localTriv k).symmₗ ℝ k
        (H (iterLocalSection q_S q_C k k)) := by
  rfl

omit [ContMDiffConstSMul IM ∞ S_grp S] in
@[simp] theorem descendSection_equivariantContactQuotient_apply
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (q_C : SmoothPrincipalQuotient IG G IC C IK₂ K₂)
    (hcomm : ∀ (g : G) (x : S), q_S.proj (g • x) = g • q_S.proj x)
    (χ : SmoothRealCharacter IS S_grp)
    (h : Cₛ^∞⟮IC; ℝ, q_S.AssociatedDualLine χ⟯)
    (hh : (equivariantContactQuotient q_S q_C hcomm χ).IsEquivariantSection h) (k : K₂) :
    (equivariantContactQuotient q_S q_C hcomm χ).descendSection h hh k =
      ((iterQuotientDualLineCore q_S q_C hcomm χ).localTriv k).symmₗ ℝ k
        ((q_S.sectionToHomogeneousFun χ h).1 (iterLocalSection q_S q_C k k)) := by
  let sec := (equivariantContactQuotient q_S q_C hcomm χ).descendSection h hh
  have hlift : q_S.sectionToHomogeneousFun χ h = iterSectionToHomogeneous q_S q_C hcomm χ sec := by
    rw [← sectionToHomogeneousFun_liftSection_equivariantContactQuotient,
      EquivariantLineBundleQuotient.liftSection_descendSection]
  have heval := congrArg (fun F ↦ F.1 (iterLocalSection q_S q_C k k)) hlift
  rw [iterSectionToHomogeneous_apply_iterLocalSection] at heval
  rw [heval]
  have hk : k ∈ ((iterQuotientDualLineCore q_S q_C hcomm χ).localTriv k).baseSet :=
    mem_iterTrivOpen_self q_S q_C k
  have hlin := congrFun
    (Trivialization.coe_linearMapAt_of_mem (R := ℝ)
      ((iterQuotientDualLineCore q_S q_C hcomm χ).localTriv k) hk) (sec k)
  rw [← hlin]
  exact (Trivialization.symmₗ_linearMapAt _ hk (sec k)).symm

end EquivariantContactBundleQuotient

end Papers.arxiv_2307_04177
