module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bravetti, S. Grillo, J. C. Marrero, E.
   Padron, "Kirillov structures and reduction of Hamiltonian systems by scaling and standard
   symmetries", arXiv:2307.04177 (v1), https://arxiv.org/abs/2307.04177. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04177.ScalingReduction

/-!
# Standard-Then-Scaling Reduction of Symplectic Hamiltonian Systems

This module formalizes Section 4 of Bravetti, Grillo, Marrero, and Padrón,
*"Kirillov structures and reduction of Hamiltonian systems by scaling and standard symmetries"*
(`arXiv:2307.04177v1`).

## Mathematical overview

1. **Marsden–Ratiu symplectic-to-Poisson reduction** (Section 4.1, eqs. `(pc=cp)`, `(spPI)`):
   - `descendInvariantFun`: descent `H^G ∘ ℘_S = H` of a smooth `G`-invariant function.
   - `reducedSymplecticPoissonBracket`: reduced Poisson bracket `{·, ·}_P` on `P = S / G`.
   - `isPoissonBracket_reducedSymplecticPoissonBracket` and `isPoissonSmoothMap_projMap`
     (encoding both bracket pullback `(pc=cp)` and bivector relatedness `(spPI)`).
   - `mfderiv_proj_symplecticHamiltonian_eq_reduced`: projection of `X_H^sig` onto
     `X_{H^G}^{\{·,·\}_P}`.
2. **Compatible scaling and standard symmetries** (Section 4, first Definition and eq. `(sp)`):
   - `CompatibleSymmetries`: bundles `(S, sig, H)` with a scaling symmetry `q_S` and a
     `G`-symplectic principal symmetry `q_std`.
   - Infinitesimal `G`-invariance (`mvfderiv_fundamental_std_hamiltonian` for `ℒ_{ξ_S} H = 0`,
     and `bivector_std_invariant` for `∧² TΦ_g ∘ Π_sig = Π_sig ∘ Φ_g`).
3. **Standard-then-scaling reduction** (Proposition 4.2 and Theorem 4.3 `2reduccion`):
   - **Proposition 4.2** (`isPoissonScalingAction_reducedP`): the induced scaling action on
     `P = S / G` is a Poisson scaling symmetry for `(P, {·, ·}_P, H^G)`.
   - **Theorem 4.3** (`mfderiv_comp_stdThenScaling`): `X_H^sig` projects along `q_P ∘ q_std`
     onto the Kirillov symbol `X_{h_{H^G}}` on `K₁ = (S / G) / S_grp`.

## Main declarations

- `Papers.«arxiv-2307.04177».descendInvariantFun`
- `Papers.«arxiv-2307.04177».reducedSymplecticPoissonBracket`
- `Papers.«arxiv-2307.04177».isPoissonBracket_reducedSymplecticPoissonBracket`
- `Papers.«arxiv-2307.04177».isPoissonSmoothMap_projMap`
- `Papers.«arxiv-2307.04177».mfderiv_proj_symplecticHamiltonian_eq_reduced`
- `Papers.«arxiv-2307.04177».CompatibleSymmetries`
- `Papers.«arxiv-2307.04177».reducedHamiltonianP`, `Papers.«arxiv-2307.04177».reducedBracketP`
- `Papers.«arxiv-2307.04177».isPoissonScalingAction_reducedP`
- `Papers.«arxiv-2307.04177».mfderiv_comp_stdThenScaling`

## Source correspondence

- `arXiv:2307.04177v1`, Section 4 (`\label{sp}`, `\label{pc=cp}`, `\label{spPI}`, `\label{HG1}`,
  `\label{aP}`, Proposition 4.2, Theorem 4.3 `\label{2reduccion}`).

## Formalization notes

- Consistent with `ScalingReduction.lean`, Theorem 4.3 uses `paperKirillovBracket`
  (`H_{[h₁, h₂]} = +\{H_{h₁}, H_{h₂}\}_P`), whose symbol projects `+X_H^sig`; see
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Function Kirillov Manifold Set TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2307_04177

/-! ### 1. Smooth Poisson quotient by a standard Lie group symmetry (Section 4.1) -/

section SymplecticQuotientToPoisson

section DescentFun

variable {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [MulAction G S]

/-- Descend a `G`-invariant smooth function `F : C^∞(S, ℝ)` along `q_std : S → P`. -/
def descendInvariantFun
    (q_std : SmoothPrincipalQuotient IG G IM S IP P)
    (F : C^∞⟮IM, S; ℝ⟯) (hF : ∀ (g : G) (x : S), F (g • x) = F x) :
    C^∞⟮IP, P; ℝ⟯ :=
  ⟨fun p ↦ F (q_std.localSection p p),
    (q_std.contMDiff_comp_proj_iff (f := fun p ↦ F (q_std.localSection p p))).mp <| by
      refine F.contMDiff.congr fun x ↦ ?_
      have hx : q_std.proj x ∈ q_std.trivOpen (q_std.proj x) :=
        q_std.mem_trivOpen_self (q_std.proj x)
      have hcoord := q_std.localCoord_smul_localSection (q_std.proj x) hx
      exact (hF (q_std.localCoord (q_std.proj x) x) _).symm.trans (congrArg F hcoord)⟩

@[simp] theorem descendInvariantFun_proj
    (q_std : SmoothPrincipalQuotient IG G IM S IP P)
    (F : C^∞⟮IM, S; ℝ⟯) (hF : ∀ (g : G) (x : S), F (g • x) = F x) (x : S) :
    descendInvariantFun q_std F hF (q_std.proj x) = F x := by
  change F (q_std.localSection (q_std.proj x) (q_std.proj x)) = F x
  have hx : q_std.proj x ∈ q_std.trivOpen (q_std.proj x) :=
    q_std.mem_trivOpen_self (q_std.proj x)
  have hcoord := q_std.localCoord_smul_localSection (q_std.proj x) hx
  exact (hF (q_std.localCoord (q_std.proj x) x) _).symm.trans (congrArg F hcoord)

@[simp] theorem descendInvariantFun_comp_projMap
    (q_std : SmoothPrincipalQuotient IG G IM S IP P)
    (F : C^∞⟮IM, S; ℝ⟯) (hF : ∀ (g : G) (x : S), F (g • x) = F x) :
    (descendInvariantFun q_std F hF).comp q_std.projMap = F :=
  ContMDiffMap.ext fun x ↦ by
    simp only [ContMDiffMap.comp_apply, SmoothPrincipalQuotient.projMap_apply,
      descendInvariantFun_proj]

end DescentFun

section MarsdenRatiuPoisson

variable {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S]
  [IsManifold IM ∞ S]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [MulAction G S] [ContMDiffConstSMul IM ∞ G S]

/-- Invariance of the symplectic Poisson bracket `{f₁ ∘ ℘_S, f₂ ∘ ℘_S}_S` under a symplectic
`G`-action (`Φ_g^* sig = sig`). -/
theorem poissonBracket_invariant_of_symplectic_action
    (q_std : SmoothPrincipalQuotient IG G IM S IP P)
    (sig : SmoothTwoForm IM S) (hsig_nd : sig.IsNondegenerate)
    (hsig_inv : ∀ g : G,
      SmoothForm.mpullback (fun x : S ↦ g • x) (contMDiff_const_smul g) sig = sig)
    (f₁ f₂ : C^∞⟮IP, P; ℝ⟯) (g : G) (x : S) :
    SmoothTwoForm.symplecticPoissonBracket sig hsig_nd
        (f₁.comp q_std.projMap) (f₂.comp q_std.projMap) (g • x) =
      SmoothTwoForm.symplecticPoissonBracket sig hsig_nd
        (f₁.comp q_std.projMap) (f₂.comp q_std.projMap) x := by
  have h1 : (f₁.comp q_std.projMap).comp (smulMap g) = f₁.comp q_std.projMap :=
    ContMDiffMap.ext fun y ↦ by simp [q_std.proj_smul]
  have h2 : (f₂.comp q_std.projMap).comp (smulMap g) = f₂.comp q_std.projMap :=
    ContMDiffMap.ext fun y ↦ by simp [q_std.proj_smul]
  have hscale : SmoothForm.mpullback (fun y : S ↦ g • y) (contMDiff_const_smul g) sig =
      (1 : ℝ) • sig := by rw [one_smul]; exact hsig_inv g
  have hX := mfderiv_smul_hamiltonianVectorField_comp sig hsig_nd g 1 hscale
    (f₂.comp q_std.projMap) x
  rw [h2, one_smul] at hX
  simp only [SmoothTwoForm.symplecticPoissonBracket_apply,
    hsig_nd.poissonBracket_eq_mvfderiv]
  have hchain := mvfderiv_comp_apply x
    ((f₁.comp q_std.projMap).contMDiff.mdifferentiableAt (by simp))
    (((contMDiff_const_smul (I := IM) (n := ∞) g) x).mdifferentiableAt (by simp))
    (sig.hamiltonianVectorField (f₂.comp q_std.projMap) x)
  have hf1_eq : ⇑(f₁.comp q_std.projMap) ∘ (fun y : S ↦ g • y) =
      ⇑((f₁.comp q_std.projMap).comp (smulMap g)) := by funext y; simp
  rw [← hX, ← hchain, hf1_eq, h1]

/-- **Marsden–Ratiu Poisson quotient bracket `{·, ·}_P` on `P = S / G`**:
characterized by `{f₁, f₂}_P ∘ ℘_S = {f₁ ∘ ℘_S, f₂ ∘ ℘_S}_S`. -/
def reducedSymplecticPoissonBracket
    (q_std : SmoothPrincipalQuotient IG G IM S IP P)
    (sig : SmoothTwoForm IM S) (hsig_nd : sig.IsNondegenerate)
    (hsig_inv : ∀ g : G,
      SmoothForm.mpullback (fun x : S ↦ g • x) (contMDiff_const_smul g) sig = sig) :
    C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ where
  toFun f₁ :=
    { toFun := fun f₂ ↦
        descendInvariantFun q_std
          (SmoothTwoForm.symplecticPoissonBracket sig hsig_nd
            (f₁.comp q_std.projMap) (f₂.comp q_std.projMap))
          (poissonBracket_invariant_of_symplectic_action q_std sig hsig_nd hsig_inv f₁ f₂)
      map_add' := fun f₂ f₃ ↦ ContMDiffMap.ext fun p ↦ by
        obtain ⟨x, rfl⟩ := q_std.surjective_proj p
        have hcomp : (f₂ + f₃).comp q_std.projMap =
            f₂.comp q_std.projMap + f₃.comp q_std.projMap := by ext y; simp
        simp only [ContMDiffMap.coe_add, Pi.add_apply, descendInvariantFun_proj, hcomp, map_add]
      map_smul' := fun c f₂ ↦ ContMDiffMap.ext fun p ↦ by
        obtain ⟨x, rfl⟩ := q_std.surjective_proj p
        have hcomp : (c • f₂).comp q_std.projMap = c • (f₂.comp q_std.projMap) := by ext y; simp
        simp only [ContMDiffMap.coe_smul, Pi.smul_apply, RingHom.id_apply,
          descendInvariantFun_proj, hcomp, map_smul] }
  map_add' f₁ f₂ := LinearMap.ext fun f₃ ↦ ContMDiffMap.ext fun p ↦ by
    obtain ⟨x, rfl⟩ := q_std.surjective_proj p
    have hcomp : (f₁ + f₂).comp q_std.projMap =
        f₁.comp q_std.projMap + f₂.comp q_std.projMap := by ext y; simp
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, ContMDiffMap.coe_add,
      Pi.add_apply, descendInvariantFun_proj, hcomp, map_add]
  map_smul' c f₁ := LinearMap.ext fun f₂ ↦ ContMDiffMap.ext fun p ↦ by
    obtain ⟨x, rfl⟩ := q_std.surjective_proj p
    have hcomp : (c • f₁).comp q_std.projMap = c • (f₁.comp q_std.projMap) := by ext y; simp
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, ContMDiffMap.coe_smul,
      Pi.smul_apply, RingHom.id_apply, descendInvariantFun_proj, hcomp, map_smul]

/-- **Pullback characterization** of `reducedSymplecticPoissonBracket`:
`{f₁, f₂}_P (℘_S x) = {f₁ ∘ ℘_S, f₂ ∘ ℘_S}_S (x)`. -/
@[simp] theorem reducedSymplecticPoissonBracket_proj
    (q_std : SmoothPrincipalQuotient IG G IM S IP P)
    (sig : SmoothTwoForm IM S) (hsig_nd : sig.IsNondegenerate)
    (hsig_inv : ∀ g : G,
      SmoothForm.mpullback (fun x : S ↦ g • x) (contMDiff_const_smul g) sig = sig)
    (f₁ f₂ : C^∞⟮IP, P; ℝ⟯) (x : S) :
    reducedSymplecticPoissonBracket q_std sig hsig_nd hsig_inv f₁ f₂ (q_std.proj x) =
      SmoothTwoForm.symplecticPoissonBracket sig hsig_nd
        (f₁.comp q_std.projMap) (f₂.comp q_std.projMap) x :=
  descendInvariantFun_proj q_std _
    (poissonBracket_invariant_of_symplectic_action q_std sig hsig_nd hsig_inv f₁ f₂) x

/-- `reducedSymplecticPoissonBracket` is a genuine Poisson bracket on `C^∞(P, ℝ)`. -/
theorem isPoissonBracket_reducedSymplecticPoissonBracket
    (q_std : SmoothPrincipalQuotient IG G IM S IP P)
    (sig : SmoothTwoForm IM S) (hsig : sig.IsSymplectic)
    (hsig_inv : ∀ g : G,
      SmoothForm.mpullback (fun x : S ↦ g • x) (contMDiff_const_smul g) sig = sig) :
    (reducedSymplecticPoissonBracket q_std sig hsig.isNondegenerate hsig_inv).IsPoissonBracket := by
  have hBS := SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket sig hsig.isClosed
    hsig.isNondegenerate
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun f ↦ ContMDiffMap.ext fun p ↦ ?_, fun f₁ f₂ f₃ ↦ ContMDiffMap.ext fun p ↦ ?_,
    fun f₁ f₂ f₃ ↦ ContMDiffMap.ext fun p ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := q_std.surjective_proj p
    rw [reducedSymplecticPoissonBracket_proj, hBS.apply_self]
    rfl
  · obtain ⟨x, rfl⟩ := q_std.surjective_proj p
    have e23 : (reducedSymplecticPoissonBracket q_std sig hsig.isNondegenerate hsig_inv f₂ f₃).comp
        q_std.projMap =
        SmoothTwoForm.symplecticPoissonBracket sig hsig.isNondegenerate
          (f₂.comp q_std.projMap) (f₃.comp q_std.projMap) :=
      descendInvariantFun_comp_projMap _ _
        (poissonBracket_invariant_of_symplectic_action q_std sig hsig.isNondegenerate
          hsig_inv f₂ f₃)
    have e31 : (reducedSymplecticPoissonBracket q_std sig hsig.isNondegenerate hsig_inv f₃ f₁).comp
        q_std.projMap =
        SmoothTwoForm.symplecticPoissonBracket sig hsig.isNondegenerate
          (f₃.comp q_std.projMap) (f₁.comp q_std.projMap) :=
      descendInvariantFun_comp_projMap _ _
        (poissonBracket_invariant_of_symplectic_action q_std sig hsig.isNondegenerate
          hsig_inv f₃ f₁)
    have e12 : (reducedSymplecticPoissonBracket q_std sig hsig.isNondegenerate hsig_inv f₁ f₂).comp
        q_std.projMap =
        SmoothTwoForm.symplecticPoissonBracket sig hsig.isNondegenerate
          (f₁.comp q_std.projMap) (f₂.comp q_std.projMap) :=
      descendInvariantFun_comp_projMap _ _
        (poissonBracket_invariant_of_symplectic_action q_std sig hsig.isNondegenerate
          hsig_inv f₁ f₂)
    simp only [ContMDiffMap.coe_add, Pi.add_apply, reducedSymplecticPoissonBracket_proj,
      e23, e31, e12, ContMDiffMap.coe_zero, Pi.zero_apply]
    exact congrArg (fun h : C^∞⟮IM, S; ℝ⟯ ↦ h x)
      (hBS.jacobi (f₁.comp q_std.projMap) (f₂.comp q_std.projMap) (f₃.comp q_std.projMap))
  · obtain ⟨x, rfl⟩ := q_std.surjective_proj p
    have hm : (f₂ * f₃).comp q_std.projMap = f₂.comp q_std.projMap * f₃.comp q_std.projMap := rfl
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply,
      reducedSymplecticPoissonBracket_proj, hm, hBS.leibniz_right, ContMDiffMap.comp_apply,
      SmoothPrincipalQuotient.projMap_apply]

/-- `q_std.projMap : S → P` is a smooth Poisson map (`LinearMap.IsPoissonSmoothMap`), encoding
bracket pullback and bivector relatedness `∧² T℘_S ∘ Π_sig = Π_P ∘ ℘_S`. -/
theorem isPoissonSmoothMap_projMap
    (q_std : SmoothPrincipalQuotient IG G IM S IP P)
    (sig : SmoothTwoForm IM S) (hsig_nd : sig.IsNondegenerate)
    (hsig_inv : ∀ g : G,
      SmoothForm.mpullback (fun x : S ↦ g • x) (contMDiff_const_smul g) sig = sig) :
    LinearMap.IsPoissonSmoothMap
      (reducedSymplecticPoissonBracket q_std sig hsig_nd hsig_inv)
      (SmoothTwoForm.symplecticPoissonBracket sig hsig_nd)
      q_std.projMap := by
  rw [LinearMap.isPoissonSmoothMap_iff]
  intro f₁ f₂
  ext x
  simp only [ContMDiffMap.comp_apply, SmoothPrincipalQuotient.projMap_apply,
    reducedSymplecticPoissonBracket_proj]

/-- For any `G`-invariant Hamiltonian `H ∈ C^∞(S, ℝ)`, the symplectic Hamiltonian vector field
`sig.hamiltonianVectorField H` projects along `q_std.proj` onto `X_{H^G}^{\{·,·\}_P}`. -/
theorem mfderiv_proj_symplecticHamiltonian_eq_reduced
    [T2Space S] [BoundarylessManifold IM S]
    [FiniteDimensional ℝ EP] [IsManifold IP ∞ P] [T2Space P] [BoundarylessManifold IP P]
    (q_std : SmoothPrincipalQuotient IG G IM S IP P)
    (sig : SmoothTwoForm IM S) (hsig : sig.IsSymplectic)
    (hsig_inv : ∀ g : G,
      SmoothForm.mpullback (fun x : S ↦ g • x) (contMDiff_const_smul g) sig = sig)
    (H : C^∞⟮IM, S; ℝ⟯) (hH : ∀ (g : G) (x : S), H (g • x) = H x) (x : S) :
    mfderiv IM IP q_std.proj x (sig.hamiltonianVectorField H x) =
      poissonHamiltonianRight
        (isPoissonBracket_reducedSymplecticPoissonBracket q_std sig hsig hsig_inv)
        (descendInvariantFun q_std H hH) (q_std.proj x) := by
  have hBS := SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket sig hsig.isClosed
    hsig.isNondegenerate
  have hBP := isPoissonBracket_reducedSymplecticPoissonBracket q_std sig hsig hsig_inv
  have hpm := isPoissonSmoothMap_projMap q_std sig hsig.isNondegenerate hsig_inv
  have hrel := (hBP.isPoissonSmoothMap_iff_mfderiv_hamiltonianVectorField hBS q_std.projMap).mp hpm
    (descendInvariantFun q_std H hH) x
  have hprojMap : (q_std.projMap : S → P) = q_std.proj := funext q_std.projMap_apply
  rw [descendInvariantFun_comp_projMap, hprojMap] at hrel
  rw [← poissonHamiltonianRight_symplecticPoissonBracket sig hsig.isClosed hsig.isNondegenerate H x,
    poissonHamiltonianRight_apply, poissonHamiltonianRight_apply, map_neg]
  exact congrArg Neg.neg hrel

end MarsdenRatiuPoisson

end SymplecticQuotientToPoisson

/-! ### 2. Compatible symmetries, Proposition 4.2, and Theorem 4.3 -/

section CompatibleSymmetriesDef

variable {ES HS S_grp : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S_grp] [ChartedSpace HS S_grp] [Group S_grp]
  {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S]
  [IsManifold IM ∞ S] [T2Space S]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C]
  [MulAction S_grp S] [ContMDiffConstSMul IM ∞ S_grp S]
  [MulAction G S] [ContMDiffConstSMul IM ∞ G S]

/-- **Compatible scaling and symplectic `G`-symmetries**: bundles `(S, sig, H)` with commuting
`S_grp`-scaling and `G`-symplectic principal actions. -/
structure CompatibleSymmetries
    (_q_std : SmoothPrincipalQuotient IG G IM S IP P)
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (χ : SmoothRealCharacter IS S_grp)
    (sig : SmoothTwoForm IM S)
    (H : C^∞⟮IM, S; ℝ⟯) : Prop where
  /-- `q_S` is a scaling symmetry of `(S, sig, H)` with character `χ`. -/
  symplecticScaling : IsSymplecticScalingAction q_S χ sig H
  /-- Condition (i): the `G`-action preserves `sig` (`(Φ_g^S)^* sig = sig`). -/
  mpullback_std_symplectic : ∀ g : G,
    SmoothForm.mpullback (fun x : S ↦ g • x) (contMDiff_const_smul g) sig = sig
  /-- Condition (ii): `H` is `G`-invariant (`H(g • x) = H(x)`). -/
  hamiltonian_std_invariant : ∀ (g : G) (x : S), H (g • x) = H x
  /-- Condition (iii): the standard `G`-action and scaling `S_grp`-action commute
  (`g • (s • x) = s • (g • x)`). -/
  smul_comm : ∀ (g : G) (s : S_grp) (x : S), g • (s • x) = s • (g • x)

omit [FiniteDimensional ℝ EM] [T2Space S] in
/-- **Infinitesimal `G`-invariance of `H`** (`ℒ_{ξ_S} H = 0`): every fundamental vector field
`ξ_S` of the `G`-action annihilates `H`. -/
theorem CompatibleSymmetries.mvfderiv_fundamental_std_hamiltonian
    [ContMDiffSMul IG IM ∞ G S]
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {χ : SmoothRealCharacter IS S_grp} {sig : SmoothTwoForm IM S} {H : C^∞⟮IM, S; ℝ⟯}
    (hComp : CompatibleSymmetries q_std q_S χ sig H)
    (ξ : GroupLieAlgebra IG G) (x : S) :
    mvfderiv IM H x (fundamentalVectorField IM ξ x) = 0 := by
  have horb : ContMDiff IG IM ∞ (fun g : G ↦ g • x) :=
    contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)
  have hcomp : (H : S → ℝ) ∘ (fun g : G ↦ g • x) = fun _ : G ↦ H x :=
    funext fun g ↦ hComp.hamiltonian_std_invariant g x
  have hchain := mvfderiv_comp_apply (1 : G)
    (H.contMDiff.mdifferentiableAt (by simp)) (horb.mdifferentiableAt (by simp)) ξ
  have hlhs : mvfderiv IG ((H : S → ℝ) ∘ fun g : G ↦ g • x) 1 ξ =
      mvfderiv IM H x (fundamentalVectorField IM ξ x) := by
    have hx : (1 : G) • x = x := one_smul G x
    rw [fundamentalVectorField_apply]
    exact Eq.ndrec (motive := fun y ↦
      mvfderiv IG ((H : S → ℝ) ∘ fun g : G ↦ g • x) 1 ξ =
        mvfderiv IM H y (mfderiv IG IM (fun g : G ↦ g • x) 1 ξ)) hchain hx
  rw [← hlhs, hcomp, mvfderiv_const, zero_apply]

/-- **`G`-invariance of the symplectic Poisson bivector**: `∧² TΦ_g ∘ Π_sig = Π_sig ∘ Φ_g` for
every `g ∈ G`. -/
theorem CompatibleSymmetries.bivector_std_invariant [BoundarylessManifold IM S]
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {χ : SmoothRealCharacter IS S_grp} {sig : SmoothTwoForm IM S} {H : C^∞⟮IM, S; ℝ⟯}
    (hComp : CompatibleSymmetries q_std q_S χ sig H)
    (g : G) (x : S) (α β : TangentSpace IM (g • x) →L[ℝ] ℝ) :
    (SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket sig
        hComp.symplecticScaling.isSymplectic.isClosed
        hComp.symplecticScaling.isSymplectic.isNondegenerate).bivectorAt x
        (α.comp (mfderiv IM IM (fun y : S ↦ g • y) x))
        (β.comp (mfderiv IM IM (fun y : S ↦ g • y) x)) =
      (SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket sig
        hComp.symplecticScaling.isSymplectic.isClosed
        hComp.symplecticScaling.isSymplectic.isNondegenerate).bivectorAt (g • x) α β := by
  let trivChar : SmoothRealCharacter IG G :=
    { toMonoidHom := 1
      contMDiff_val := contMDiff_const }
  have htriv : ∀ g' : G, trivChar.eval g' = 1 := fun g' ↦ by
    rw [SmoothRealCharacter.eval_def]; rfl
  have hhom : IsHomogeneousPoissonBracket trivChar
      (SmoothTwoForm.symplecticPoissonBracket sig
        hComp.symplecticScaling.isSymplectic.isNondegenerate) :=
    (mpullback_symplectic_eq_smul_iff_isHomogeneousPoissonBracket trivChar sig
      hComp.symplecticScaling.isSymplectic).mp fun g' ↦ by
        rw [htriv g', one_smul]; exact hComp.mpullback_std_symplectic g'
  have hbiv := (isBivectorScaling_iff trivChar
    (SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket sig
      hComp.symplecticScaling.isSymplectic.isClosed
      hComp.symplecticScaling.isSymplectic.isNondegenerate)).mp
    ((isBivectorScaling_iff_isHomogeneousPoissonBracket trivChar
      (SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket sig
        hComp.symplecticScaling.isSymplectic.isClosed
        hComp.symplecticScaling.isSymplectic.isNondegenerate)).mpr hhom) g x α β
  rwa [htriv g, one_mul] at hbiv

/-- Descended Hamiltonian `H^G : P → ℝ` on `P = S / G`. -/
def reducedHamiltonianP
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {χ : SmoothRealCharacter IS S_grp} {sig : SmoothTwoForm IM S} {H : C^∞⟮IM, S; ℝ⟯}
    (hComp : CompatibleSymmetries q_std q_S χ sig H) :
    C^∞⟮IP, P; ℝ⟯ :=
  descendInvariantFun q_std H hComp.hamiltonian_std_invariant

omit [FiniteDimensional ℝ EM] [T2Space S] in
@[simp] theorem reducedHamiltonianP_proj
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {χ : SmoothRealCharacter IS S_grp} {sig : SmoothTwoForm IM S} {H : C^∞⟮IM, S; ℝ⟯}
    (hComp : CompatibleSymmetries q_std q_S χ sig H) (x : S) :
    reducedHamiltonianP hComp (q_std.proj x) = H x :=
  descendInvariantFun_proj q_std H hComp.hamiltonian_std_invariant x

/-- Reduced Poisson bracket `{·, ·}_P` on `P = S / G`. -/
def reducedBracketP
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {χ : SmoothRealCharacter IS S_grp} {sig : SmoothTwoForm IM S} {H : C^∞⟮IM, S; ℝ⟯}
    (hComp : CompatibleSymmetries q_std q_S χ sig H) :
    C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ :=
  reducedSymplecticPoissonBracket q_std sig hComp.symplecticScaling.isSymplectic.isNondegenerate
    hComp.mpullback_std_symplectic

omit [T2Space S] in
theorem reducedBracketP_def
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {χ : SmoothRealCharacter IS S_grp} {sig : SmoothTwoForm IM S} {H : C^∞⟮IM, S; ℝ⟯}
    (hComp : CompatibleSymmetries q_std q_S χ sig H) :
    reducedBracketP hComp =
      reducedSymplecticPoissonBracket q_std sig hComp.symplecticScaling.isSymplectic.isNondegenerate
        hComp.mpullback_std_symplectic := by
  rfl

omit [T2Space S] in
@[simp] theorem reducedBracketP_proj
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {χ : SmoothRealCharacter IS S_grp} {sig : SmoothTwoForm IM S} {H : C^∞⟮IM, S; ℝ⟯}
    (hComp : CompatibleSymmetries q_std q_S χ sig H)
    (f₁ f₂ : C^∞⟮IP, P; ℝ⟯) (x : S) :
    reducedBracketP hComp f₁ f₂ (q_std.proj x) =
      SmoothTwoForm.symplecticPoissonBracket sig
        hComp.symplecticScaling.isSymplectic.isNondegenerate
        (f₁.comp q_std.projMap) (f₂.comp q_std.projMap) x := by
  rw [reducedBracketP_def, reducedSymplecticPoissonBracket_proj]

end CompatibleSymmetriesDef

section StandardThenScalingTheorem

variable {ES HS S_grp : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S_grp] [ChartedSpace HS S_grp]
  [Group S_grp] [LieGroup IS ∞ S_grp]
  {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S]
  [IsManifold IM ∞ S] [T2Space S] [BoundarylessManifold IM S]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C]
  [MulAction S_grp S] [ContMDiffConstSMul IM ∞ S_grp S]
  [MulAction G S] [ContMDiffConstSMul IM ∞ G S]

omit [LieGroup IS ∞ S_grp] [BoundarylessManifold IM S] in
/-- **Induced scaling symmetry on `P = S / G`**: the descended `S_grp`-action on `P = S / G` is a
Poisson scaling symmetry for `(P, {·, ·}_P, H^G)`. -/
theorem isPoissonScalingAction_reducedP
    {EK₁ HK₁ K₁ : Type*} [NormedAddCommGroup EK₁] [NormedSpace ℝ EK₁]
    [TopologicalSpace HK₁] {IK₁ : ModelWithCorners ℝ EK₁ HK₁} [TopologicalSpace K₁]
    [ChartedSpace HK₁ K₁]
    [MulAction S_grp P] [ContMDiffConstSMul IP ∞ S_grp P]
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    (q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁)
    (hcomm_P : ∀ (s : S_grp) (x : S), q_std.proj (s • x) = s • q_std.proj x)
    {χ : SmoothRealCharacter IS S_grp} {sig : SmoothTwoForm IM S} {H : C^∞⟮IM, S; ℝ⟯}
    (hComp : CompatibleSymmetries q_std q_S χ sig H) :
    IsPoissonScalingAction q_P χ (reducedBracketP hComp) (reducedHamiltonianP hComp) where
  isHomogeneousBracket := by
    rw [isHomogeneousPoissonBracket_iff]
    refine ⟨isPoissonBracket_reducedSymplecticPoissonBracket q_std sig
      hComp.symplecticScaling.isSymplectic hComp.mpullback_std_symplectic,
      fun s f₁ f₂ ↦ ContMDiffMap.ext fun p ↦ ?_⟩
    obtain ⟨x, rfl⟩ := q_std.surjective_proj p
    have hc1 : (f₁.comp (smulMap s)).comp q_std.projMap =
        (f₁.comp q_std.projMap).comp (smulMap s) :=
      ContMDiffMap.ext fun y ↦ by simp [hcomm_P]
    have hc2 : (f₂.comp (smulMap s)).comp q_std.projMap =
        (f₂.comp q_std.projMap).comp (smulMap s) :=
      ContMDiffMap.ext fun y ↦ by simp [hcomm_P]
    have hBS_hom := hComp.symplecticScaling.isPoissonScalingAction.isHomogeneousBracket
    have hscale := congrArg (fun k : C^∞⟮IM, S; ℝ⟯ ↦ k x)
      (hBS_hom.bracket_comp_smulMap s (f₁.comp q_std.projMap) (f₂.comp q_std.projMap))
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, ContMDiffMap.comp_apply,
      smulMap_apply] at hscale ⊢
    rw [← hcomm_P, reducedBracketP_proj, reducedBracketP_proj, hc1, hc2]
    exact hscale
  hamiltonian_mem := by
    rw [SmoothPrincipalQuotient.mem_homogeneousFunctions]
    intro s p
    obtain ⟨x, rfl⟩ := q_std.surjective_proj p
    have hH := hComp.symplecticScaling.hamiltonian_mem
    rw [SmoothPrincipalQuotient.mem_homogeneousFunctions] at hH
    rw [← hcomm_P, reducedHamiltonianP_proj, reducedHamiltonianP_proj, hH s x]

/-- **Standard-then-scaling projection of Hamiltonian dynamics**: `X_H^sig` projects along
`q_P.proj ∘ q_std.proj` onto the Kirillov symbol `X_{h_{H^G}}` on `K₁ = (S / G) / S_grp`. -/
theorem mfderiv_comp_stdThenScaling
    [FiniteDimensional ℝ EP] [IsManifold IP ∞ P] [T2Space P] [BoundarylessManifold IP P]
    {EK₁ HK₁ K₁ : Type*} [NormedAddCommGroup EK₁] [NormedSpace ℝ EK₁] [FiniteDimensional ℝ EK₁]
    [TopologicalSpace HK₁] {IK₁ : ModelWithCorners ℝ EK₁ HK₁} [TopologicalSpace K₁]
    [ChartedSpace HK₁ K₁] [IsManifold IK₁ ∞ K₁] [T2Space K₁] [BoundarylessManifold IK₁ K₁]
    [MulAction S_grp P] [ContMDiffConstSMul IP ∞ S_grp P]
    {q_std : SmoothPrincipalQuotient IG G IM S IP P}
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    (q_P : SmoothPrincipalQuotient IS S_grp IP P IK₁ K₁)
    (hcomm_P : ∀ (s : S_grp) (x : S), q_std.proj (s • x) = s • q_std.proj x)
    {χ : SmoothRealCharacter IS S_grp} {sig : SmoothTwoForm IM S} {H : C^∞⟮IM, S; ℝ⟯}
    (hComp : CompatibleSymmetries q_std q_S χ sig H) (x : S) :
    mfderiv IM IK₁ (q_P.proj ∘ q_std.proj) x (sig.hamiltonianVectorField H x) =
      IsKirillovBracket.symbolVectorField
        (IsPoissonScalingAction.isKirillovBracket_paperKirillovBracket
          (isPoissonScalingAction_reducedP q_P hcomm_P hComp))
        (isPoissonScalingAction_reducedP q_P hcomm_P hComp).reducedSection
        (q_P.proj (q_std.proj x)) := by
  have hchain := mfderiv_comp_apply x
    ((q_P.contMDiff_proj (q_std.proj x)).mdifferentiableAt (by simp))
    ((q_std.contMDiff_proj x).mdifferentiableAt (by simp))
    (sig.hamiltonianVectorField H x)
  rw [hchain, mfderiv_proj_symplecticHamiltonian_eq_reduced q_std sig
    hComp.symplecticScaling.isSymplectic hComp.mpullback_std_symplectic H
    hComp.hamiltonian_std_invariant x]
  exact (isPoissonScalingAction_reducedP q_P hcomm_P hComp).mfderiv_proj_systemHamiltonian
    (q_std.proj x)

end StandardThenScalingTheorem

end Papers.arxiv_2307_04177
