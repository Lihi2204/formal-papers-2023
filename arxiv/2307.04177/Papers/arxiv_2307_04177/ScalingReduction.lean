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

public import PaperLib.Geometry.Manifold.Kirillov.Basic
public import PaperLib.Geometry.Manifold.Kirillov.PrincipalLine
public import PaperLib.Geometry.Manifold.Kirillov.Reduction
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Geometry.Contact.Jacobi
public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Symplectic.Liouville.VectorField

import TauCeti.Geometry.Manifold.DifferentialForm.Flow
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Scaling Symmetries of Symplectic and Poisson Hamiltonian Systems

This module formalizes Sections 2–3 and Appendix A of Bravetti, Grillo, Marrero, and Padrón,
*"Kirillov structures and reduction of Hamiltonian systems by scaling and standard symmetries"*
(`arXiv:2307.04177v1`).

## Mathematical overview

1. **Standard scaling characters, unit generators, and exponential curves**:
   - `unitsRealCharacter` and `unitsLieOne` / `unitsExpHom` on `ℝˣ` (`ℝ \ {0}`), and
     `posRealCharacter` and `posLieOne` / `PosRealGroup.exp` on `PosRealGroup` (`ℝ⁺`).
   - `scalingGenerator`: packages `fundamentalVectorField IM ξ` as a smooth vector field section.
   - Commuting invariance (`mfderiv_smul_fundamental_eq`, `mfderiv_smul_fundamental_of_comm`),
     verticality (`mfderiv_proj_fundamental_eq_zero`), 1D vertical kernel span
     (`ker_mfderiv_proj_span_fundamental`), and Euler homogeneity
     (`mvfderiv_homogeneous_fundamental_one_units`, `mvfderiv_homogeneous_fundamental_one_pos`).
2. **Bivector pushforward scaling vs Poisson bracket scaling** (Section 3):
   `IsBivectorScaling` (`∧² Tφ_s ∘ Π = χ(s) • (Π ∘ φ_s)`) and its equivalence
   `isBivectorScaling_iff_isHomogeneousPoissonBracket` with
   `{F ∘ φ_s, G ∘ φ_s}_P = χ(s) • ({F, G}_P ∘ φ_s)` (`IsHomogeneousPoissonBracket χ B_P`).
3. **Poisson scaling symmetries and scaling reduction** (Section 3 and Appendix A):
   - `IsPoissonScalingAction`: a smooth principal quotient `q : P → K` with character `χ`,
     `χ`-homogeneous Poisson bracket `B_P`, and `χ`-homogeneous Hamiltonian `H`.
   - Infinitesimal homogeneity `Δ(H) = (dχ_1 ξ) H` and `Δ({H₁, H₂}_P) = (dχ_1 ξ) {H₁, H₂}_P`.
   - Complete proof of the four-part Poisson scaling reduction theorem and Appendix A's
     correspondence, providing both `q.scalingKirillovBracket`
     (`H_{[h₁, h₂]} = -{H_{h₁}, H_{h₂}}_P`, projecting `{H, ·}_P`) and `paperKirillovBracket`
     (`H_{[h₁, h₂]} = +{H_{h₁}, H_{h₂}}_P`, projecting `X_H^{\{·,·\}_P} = {·, H}_P`).
4. **Symplectic scaling symmetries** (Section 3):
   - `IsSymplecticScalingAction`: `φ_s^* sig = χ(s) • sig` and `H ∘ φ_s = χ(s) • H`.
   - Derivation of `IsLiouvilleVectorField sig.1 (fundamentalVectorField IM ξ)` directly from
     `φ_s^* sig = χ(s) • sig` (`isLiouvilleVectorField_of_mpullback_scale`,
     `isLiouvilleVectorField_units`, `isLiouvilleVectorField_pos`), yielding exactness `sig = -dλ`
     with `λ = -ι_Δ sig` directly from `IsSymplecticScalingAction` without external Liouville
     assumptions (`symplecticForm_eq_neg_mextDeriv_neg_interior_units`,
     `symplecticForm_eq_neg_mextDeriv_neg_interior_pos`), and homogeneity `φ_s^* λ = χ(s) • λ`.
   - Equivalence `mpullback_symplectic_eq_smul_iff_isHomogeneousPoissonBracket`:
     `φ_s^* sig = χ(s) • sig` holds for all `s ∈ S_grp` iff `{F, G}_S = sig(X_F, X_G)`
     satisfies `IsHomogeneousPoissonBracket χ` (equivalently `IsBivectorScaling χ`), so every
     `IsSymplecticScalingAction` canonically induces an `IsPoissonScalingAction`.
   - Projectability of the kernel distribution `𝒟̃ = ker λ` to `𝒟_c = d p_S(ker λ_x)` on `C`, and
     projection of `X_H^sig` onto the Kirillov symbol vector field on `C`.

## Main declarations

- `Papers.«arxiv-2307.04177».unitsRealCharacter`, `Papers.«arxiv-2307.04177».unitsLieOne`,
  `Papers.«arxiv-2307.04177».unitsExpHom`, `Papers.«arxiv-2307.04177».PosRealGroup`,
  `Papers.«arxiv-2307.04177».posRealCharacter`, `Papers.«arxiv-2307.04177».posLieOne`,
  `Papers.«arxiv-2307.04177».scalingGenerator`.
- `Papers.«arxiv-2307.04177».mfderiv_smul_fundamental_eq`,
  `Papers.«arxiv-2307.04177».mfderiv_smul_fundamental_of_comm`,
  `Papers.«arxiv-2307.04177».mfderiv_proj_fundamental_eq_zero`,
  `Papers.«arxiv-2307.04177».ker_mfderiv_proj_span_fundamental`,
  `Papers.«arxiv-2307.04177».mvfderiv_homogeneous_fundamental_one_units`,
  `Papers.«arxiv-2307.04177».mvfderiv_homogeneous_fundamental_one_pos`.
- `Papers.«arxiv-2307.04177».IsBivectorScaling`,
  `Papers.«arxiv-2307.04177».isBivectorScaling_iff_isHomogeneousPoissonBracket`,
  `Papers.«arxiv-2307.04177».poissonHamiltonianRight`,
  `Papers.«arxiv-2307.04177».IsPoissonScalingAction`,
  `Papers.«arxiv-2307.04177».IsPoissonScalingAction.paperKirillovBracket`.
- `Papers.«arxiv-2307.04177».isLiouvilleVectorField_of_mpullback_scale`,
  `Papers.«arxiv-2307.04177».isLiouvilleVectorField_units`,
  `Papers.«arxiv-2307.04177».isLiouvilleVectorField_pos`,
  `Papers.«arxiv-2307.04177».symplecticForm_eq_neg_mextDeriv_neg_interior`,
  `Papers.«arxiv-2307.04177».mpullback_neg_interior_eq_smul`,
  `Papers.«arxiv-2307.04177».mpullback_symplectic_eq_smul_iff_isHomogeneousPoissonBracket`,
  `Papers.«arxiv-2307.04177».IsSymplecticScalingAction`,
  `Papers.«arxiv-2307.04177».IsSymplecticScalingAction.isLiouvilleVectorField_units`,
  `Papers.«arxiv-2307.04177».IsSymplecticScalingAction.isLiouvilleVectorField_pos`,
  `Papers.«arxiv-2307.04177».projectedKerDistribution`,
  `Papers.«arxiv-2307.04177».projectedKerDistribution_proj_eq`.

## Source correspondence

- `arXiv:2307.04177v1`, Section 2 (`\label{v-h}`, `\label{jacobi}`, `\label{JK}`, `\label{fh}`,
  `\label{KS}`), Section 3 (`\label{Pw}`, `\label{def:scalingPoisson}`, `\label{Ps}`, `\label{Ps2}`,
  `\label{reductionPoisson}`, exactness `\omega = -d\lambda` from `\phi_s^*\omega = s\omega`),
  and Appendix A (`\label{1-1}`, `\label{Hh}`, `\label{hH}`).

## Formalization notes

- **Sign convention in Section 3 (`\label{charac}`, `\label{D1}`, `\label{reductionPoisson}`)**:
  Under the conventions `X_H^{\{·,·\}_P} = \{·, H\}_P` (`\label{JK}`) and
  `[f h₁, h₂]_{L*} = f [h₁, h₂]_{L*} + X_{h₂}(f) h₁` (`\label{fh}`), defining
  `H_{[h₁, h₂]_{L*}} = -\{H_{h₁}, H_{h₂}\}_P` (`\label{charac}`) yields symbol `-p_{P*}(X_H)`
  rather than `+p_{P*}(X_H)`. Defining `H_{[h₁, h₂]_{L*}} = +\{H_{h₁}, H_{h₂}\}_P` (matching
  Examples `ex:STQho` and `ex:2dho1`) yields symbol `+p_{P*}(X_H)`. Both brackets are formalized
  (`q.scalingKirillovBracket` and `paperKirillovBracket`); see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Bundle Filter Function Kirillov Manifold Set TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2307_04177

/-! ### 1. Standard smooth scaling characters (`ℝ \ {0}` and `ℝ⁺`) -/

/-- The canonical smooth real character `ℝˣ →* ℝˣ` (`s ↦ s`) modeling scaling actions of the
disconnected multiplicative Lie group `ℝ \ {0}`. -/
def unitsRealCharacter : SmoothRealCharacter 𝓘(ℝ, ℝ) ℝˣ where
  toMonoidHom := MonoidHom.id ℝˣ
  contMDiff_val := Units.contMDiff_val

@[simp] theorem unitsRealCharacter_eval (s : ℝˣ) :
    unitsRealCharacter.eval s = (s : ℝ) := by
  rw [SmoothRealCharacter.eval_def]; rfl

/-- The connected positive real multiplicative Lie group `ℝ⁺ = {x : ℝ | 0 < x}`, structured as
a smooth open Lie group over `ℝ`. -/
@[ext]
structure PosRealGroup where
  /-- Underlying positive real scalar. -/
  val : ℝ
  /-- Positivity of `val`. -/
  pos : 0 < val

namespace PosRealGroup

/-- Multiplicative commutative group structure on `PosRealGroup`. -/
instance instCommGroup : CommGroup PosRealGroup where
  mul a b := ⟨a.val * b.val, mul_pos a.pos b.pos⟩
  one := ⟨1, zero_lt_one⟩
  inv a := ⟨a.val⁻¹, inv_pos.mpr a.pos⟩
  mul_assoc a b c := PosRealGroup.ext (mul_assoc a.val b.val c.val)
  one_mul a := PosRealGroup.ext (one_mul a.val)
  mul_one a := PosRealGroup.ext (mul_one a.val)
  inv_mul_cancel a := PosRealGroup.ext (inv_mul_cancel₀ a.pos.ne')
  mul_comm a b := PosRealGroup.ext (mul_comm a.val b.val)

@[simp] theorem val_one : (1 : PosRealGroup).val = 1 := by rfl
@[simp] theorem val_mul (a b : PosRealGroup) : (a * b).val = a.val * b.val := by rfl
@[simp] theorem val_inv (a : PosRealGroup) : a⁻¹.val = a.val⁻¹ := by rfl

/-- Subspace topology on `PosRealGroup` induced by `PosRealGroup.val`. -/
instance instTopologicalSpace : TopologicalSpace PosRealGroup :=
  TopologicalSpace.induced PosRealGroup.val inferInstance

private def equivSubtype : PosRealGroup ≃ₜ {x : ℝ // 0 < x} where
  toFun a := ⟨a.val, a.pos⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.mpr continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_induced_dom

/-- `PosRealGroup.val : PosRealGroup → ℝ` is an open embedding. -/
theorem isOpenEmbedding_val : Topology.IsOpenEmbedding PosRealGroup.val := by
  have heq : PosRealGroup.val = Subtype.val ∘ equivSubtype := rfl
  rw [heq]
  exact ((isOpen_lt continuous_const continuous_id).isOpenEmbedding_subtypeVal).comp
    equivSubtype.isOpenEmbedding

/-- Global `ℝ`-chart on `PosRealGroup` induced by `isOpenEmbedding_val`. -/
instance instChartedSpace : ChartedSpace ℝ PosRealGroup :=
  isOpenEmbedding_val.singletonChartedSpace

/-- Smooth manifold structure on `PosRealGroup`. -/
instance instIsManifold : IsManifold 𝓘(ℝ, ℝ) ∞ PosRealGroup :=
  isOpenEmbedding_val.isManifold_singleton

/-- Hausdorff separation on `PosRealGroup`. -/
instance instT2Space : T2Space PosRealGroup :=
  isOpenEmbedding_val.t2Space

/-- Smoothness of `PosRealGroup.val`. -/
theorem contMDiff_val : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ PosRealGroup.val :=
  contMDiff_isOpenEmbedding isOpenEmbedding_val

/-- Smooth Lie group structure on `PosRealGroup`. -/
instance instLieGroup : LieGroup 𝓘(ℝ, ℝ) ∞ PosRealGroup where
  contMDiff_mul := by
    apply ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_val
    have heq : PosRealGroup.val ∘ (fun p : PosRealGroup × PosRealGroup ↦ p.1 * p.2) =
        (fun p : ℝ × ℝ ↦ p.1 * p.2) ∘ (fun p : PosRealGroup × PosRealGroup ↦ (p.1.val, p.2.val)) :=
      rfl
    rw [heq]
    have hpair : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun p : PosRealGroup × PosRealGroup ↦ (p.1.val, p.2.val)) :=
      (contMDiff_val.comp contMDiff_fst).prodMk_space (contMDiff_val.comp contMDiff_snd)
    exact contDiff_mul.contMDiff.comp hpair
  contMDiff_inv := by
    apply ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_val
    have heq : PosRealGroup.val ∘ (fun a : PosRealGroup ↦ a⁻¹) =
        Ring.inverse ∘ PosRealGroup.val := by
      funext a
      simp only [Function.comp_apply, val_inv, Ring.inverse_eq_inv]
    rw [heq]
    intro x
    refine ContMDiffAt.comp x ?_ (contMDiff_val x)
    rw [contMDiffAt_iff_contDiffAt]
    exact contDiffAt_ringInverse ℝ (Units.mk0 x.val x.pos.ne')

/-- Exponential map `ℝ → PosRealGroup` (`t ↦ exp t`). -/
def exp (t : ℝ) : PosRealGroup :=
  ⟨Real.exp t, Real.exp_pos t⟩

@[simp] theorem val_exp (t : ℝ) : (exp t).val = Real.exp t := by rfl

@[simp] theorem exp_zero : exp 0 = 1 := by
  ext; simp

theorem exp_add (s t : ℝ) : exp (s + t) = exp s * exp t := by
  ext; simp [Real.exp_add]

theorem exp_neg (t : ℝ) : exp (-t) = (exp t)⁻¹ := by
  ext; simp [Real.exp_neg]

theorem hasDerivAt_val_exp (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (exp u).val) (Real.exp t) t :=
  Real.hasDerivAt_exp t

/-- Smoothness of `PosRealGroup.exp : ℝ → PosRealGroup`. -/
theorem contMDiff_exp : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ exp :=
  ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_val Real.contDiff_exp.contMDiff

end PosRealGroup

/-- Canonical smooth real character `PosRealGroup →* ℝˣ` (`s ↦ s`). -/
def posRealCharacter : SmoothRealCharacter 𝓘(ℝ, ℝ) PosRealGroup where
  toMonoidHom :=
    { toFun := fun s ↦ Units.mk0 s.val s.pos.ne'
      map_one' := by ext; simp
      map_mul' := fun a b ↦ by ext; simp }
  contMDiff_val := PosRealGroup.contMDiff_val

@[simp] theorem posRealCharacter_eval (s : PosRealGroup) :
    posRealCharacter.eval s = s.val := by
  rw [SmoothRealCharacter.eval_def]; rfl

/-- Canonical unit generator `1 ∈ Lie(ℝˣ) = GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ`. -/
@[expose] def unitsLieOne : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ := (1 : ℝ)

/-- Canonical unit generator `1 ∈ Lie(PosRealGroup) = GroupLieAlgebra 𝓘(ℝ, ℝ) PosRealGroup`. -/
@[expose] def posLieOne : GroupLieAlgebra 𝓘(ℝ, ℝ) PosRealGroup := (1 : ℝ)

/-- Exponential one-parameter subgroup `ℝ → ℝˣ` (`t ↦ exp t`). -/
def unitsExpHom (t : ℝ) : ℝˣ :=
  Units.mk0 (Real.exp t) (Real.exp_ne_zero t)

@[simp] theorem unitsExpHom_val (t : ℝ) : (unitsExpHom t : ℝ) = Real.exp t := by rfl

@[simp] theorem unitsExpHom_zero : unitsExpHom 0 = 1 := by
  ext; simp

theorem unitsExpHom_add (s t : ℝ) : unitsExpHom (s + t) = unitsExpHom s * unitsExpHom t := by
  ext; simp [Real.exp_add]

theorem unitsExpHom_neg (t : ℝ) : unitsExpHom (-t) = (unitsExpHom t)⁻¹ := by
  ext; simp [Real.exp_neg]

theorem unitsRealCharacter_eval_unitsExpHom (t : ℝ) :
    unitsRealCharacter.eval (unitsExpHom t) = Real.exp t := by
  rw [unitsRealCharacter_eval, unitsExpHom_val]

/-- Smoothness of `unitsExpHom : ℝ → ℝˣ`. -/
theorem contMDiff_unitsExpHom : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ unitsExpHom :=
  ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val Real.contDiff_exp.contMDiff

private theorem hasMFDerivAt_exp_openEmbedding_zero {G : Type*} [TopologicalSpace G] [Nonempty G]
    [ChartedSpace ℝ G] {e : G → ℝ} (he : Topology.IsOpenEmbedding e)
    (γ : ℝ → G) (hγ_cont : ContinuousAt γ 0)
    (hchart : chartAt ℝ (γ 0) = he.toOpenPartialHomeomorph e)
    (heγ : ∀ t : ℝ, e (γ t) = Real.exp t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ 0 (ContinuousLinearMap.id ℝ ℝ) := by
  refine ⟨hγ_cont, ?_⟩
  have hwr : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 0 γ = Real.exp := by
    funext t; change (chartAt ℝ (γ 0)) (γ t) = Real.exp t; rw [hchart]; exact heγ t
  rw [hwr]
  have hd : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
  have hf : HasFDerivAt Real.exp (ContinuousLinearMap.id ℝ ℝ) 0 := by
    convert hd.hasFDerivAt using 1; ext; simp
  exact hf.hasFDerivWithinAt

/-- Derivative of `unitsExpHom : ℝ → ℝˣ` at `0` is the identity on `ℝ`. -/
theorem hasMFDerivAt_unitsExpHom_zero :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) unitsExpHom 0 (ContinuousLinearMap.id ℝ ℝ) :=
  hasMFDerivAt_exp_openEmbedding_zero Units.isOpenEmbedding_val unitsExpHom
    (contMDiff_unitsExpHom.continuous.continuousAt) rfl unitsExpHom_val

/-- Derivative of `PosRealGroup.exp : ℝ → PosRealGroup` at `0` is the identity on `ℝ`. -/
theorem hasMFDerivAt_posRealExp_zero :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) PosRealGroup.exp 0 (ContinuousLinearMap.id ℝ ℝ) :=
  hasMFDerivAt_exp_openEmbedding_zero PosRealGroup.isOpenEmbedding_val PosRealGroup.exp
    (PosRealGroup.contMDiff_exp.continuous.continuousAt) rfl PosRealGroup.val_exp

section ScalingGeneratorBasic

variable {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S]

section GeneralGroup
variable {ES HS S_grp : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S_grp] [ChartedSpace HS S_grp] [Group S_grp]
  [MulAction S_grp S]

/-- Smooth vector field section `scalingGenerator IM ξ` wrapping `fundamentalVectorField IM ξ`. -/
def scalingGenerator (IM : ModelWithCorners ℝ EM HM) [IsManifold IS 1 S_grp] [IsManifold IM 1 S]
    [ContMDiffSMul IS IM ∞ S_grp S] (ξ : GroupLieAlgebra IS S_grp) :
    Cₛ^∞⟮IM; EM, (TangentSpace IM : S → Type _)⟯ where
  toFun := fundamentalVectorField IM ξ
  contMDiff_toFun := TauCeti.contMDiff_fundamentalVectorField (m := ∞) (n := ∞) (by simp) ξ

@[simp] theorem scalingGenerator_apply [IsManifold IS 1 S_grp] [IsManifold IM 1 S]
    [ContMDiffSMul IS IM ∞ S_grp S] (ξ : GroupLieAlgebra IS S_grp) (x : S) :
    scalingGenerator IM ξ x = fundamentalVectorField IM ξ x := by rfl

/-- Commuting left action invariance of a fundamental vector field: if `G` acts smoothly on `S`
and commutes with the `S_grp`-action, then `d(g • ·)_x (ξ_S(x)) = ξ_S(g • x)`. -/
theorem mfderiv_smul_fundamental_of_comm
    {G : Type*} [Group G] [MulAction G S] [ContMDiffConstSMul IM ∞ G S] [SMulCommClass G S_grp S]
    [ContMDiffSMul IS IM ∞ S_grp S]
    (g : G) (ξ : GroupLieAlgebra IS S_grp) (x : S) :
    mfderiv IM IM (fun y : S ↦ g • y) x (fundamentalVectorField IM ξ x) =
      fundamentalVectorField IM ξ (g • x) :=
  TauCeti.mfderiv_fundamentalVectorField_of_map_smul
    (((contMDiff_const_smul (I := IM) (n := ∞) g) x).mdifferentiableAt (by simp))
    ((ContMDiffSMul.contMDiff_smul_const (I := IS) (I' := IM) (n := ∞) x).mdifferentiableAt
      (by simp))
    (fun s ↦ smul_comm g s x) ξ

/-- Verticality of fundamental vector fields along a principal quotient projection:
`d(q.proj)_x (ξ_S(x)) = 0`. -/
theorem mfderiv_proj_fundamental_eq_zero
    {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
    {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C]
    [ContMDiffSMul IS IM ∞ S_grp S]
    (q : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (ξ : GroupLieAlgebra IS S_grp) (x : S) :
    mfderiv IM IC q.proj x (fundamentalVectorField IM ξ x) = 0 := by
  have hc := mfderiv_comp_apply_of_eq (1 : S_grp)
    ((q.contMDiff_proj x).mdifferentiableAt (by simp))
    ((ContMDiffSMul.contMDiff_smul_const (I := IS) (I' := IM) (n := ∞) x).mdifferentiableAt
      (by simp))
    (one_smul S_grp x) ξ
  rw [show q.proj ∘ (fun g : S_grp ↦ g • x) = fun _ : S_grp ↦ q.proj x from
    funext fun g ↦ q.proj_smul g x, mfderiv_const, zero_apply] at hc
  rw [fundamentalVectorField_apply]; exact hc.symm

private theorem exists_fundamental_eq_of_mfderiv_proj_eq_zero
    {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
    {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C]
    [LieGroup IS ∞ S_grp] [ContMDiffSMul IS IM ∞ S_grp S]
    (q : SmoothPrincipalQuotient IS S_grp IM S IC C) (x : S) {v : TangentSpace IM x}
    (hv : mfderiv IM IC q.proj x v = 0) :
    ∃ η : GroupLieAlgebra IS S_grp, v = fundamentalVectorField IM η x := by
  let k₀ := q.proj x; have hk₀ := q.mem_trivOpen_self k₀
  have hUx := (q.contMDiff_proj.continuous.isOpen_preimage _ (q.isOpen_trivOpen k₀)).mem_nhds hk₀
  let g₀ : S_grp := q.localCoord k₀ x; let τ : S → S_grp := fun y ↦ q.localCoord k₀ y * g₀⁻¹
  let σ_loc : S → S := fun y ↦ g₀ • q.localSection k₀ (q.proj y)
  have hτ : ContMDiffAt IM IS ∞ τ x :=
    ((q.contMDiffOn_localCoord k₀).contMDiffAt hUx).mul contMDiffAt_const
  have hsec_k : ContMDiffAt IC IM ∞ (fun k ↦ g₀ • q.localSection k₀ k) k₀ :=
    (ContMDiffSMul.contMDiff_const_smul (I := IS) (I' := IM) (n := ∞) g₀).contMDiffAt.comp k₀
      ((q.contMDiffOn_localSection k₀).contMDiffAt ((q.isOpen_trivOpen k₀).mem_nhds hk₀))
  have hsec : ContMDiffAt IM IM ∞ σ_loc x := hsec_k.comp x q.contMDiff_proj.contMDiffAt
  have hρ_ev : (fun y ↦ τ y • σ_loc y) =ᶠ[𝓝 x] id := by
    filter_upwards [hUx] with y hy
    simp only [τ, σ_loc, mul_smul, inv_smul_smul, q.localCoord_smul_localSection k₀ hy, id_eq]
  have hsmul_at : MDifferentiableAt (IS.prod IM) IM (fun p : S_grp × S ↦ p.1 • p.2) (1, x) :=
    (ContMDiffSMul.contMDiff_smul (I := IS) (I' := IM) (n := ∞)).contMDiffAt.mdifferentiableAt
      (by simp)
  have hτ1 : τ x = 1 := mul_inv_cancel g₀
  have hcomp := mfderiv_comp_apply_of_eq x hsmul_at ((hτ.prodMk hsec).mdifferentiableAt (by simp))
    (Prod.ext hτ1 (q.localCoord_smul_localSection k₀ hk₀)) v
  have hsec0 : mfderiv IM IM σ_loc x v = 0 := by
    change mfderiv IM IM ((fun k ↦ g₀ • q.localSection k₀ k) ∘ q.proj) x v = 0
    rw [mfderiv_comp_apply x (hsec_k.mdifferentiableAt (by simp))
      (q.contMDiff_proj.contMDiffAt.mdifferentiableAt (by simp)), hv, map_zero]
  let η : TangentSpace IS (1 : S_grp) := hτ1 ▸ mfderiv IM IS τ x v
  have hη_es : (η : ES) = (mfderiv IM IS τ x v : ES) := by
    have hcast : ∀ {a b : S_grp} (hab : a = b) (u : TangentSpace IS a),
        ((hab ▸ u : TangentSpace IS b) : ES) = (u : ES) := by rintro a _ rfl u; rfl
    exact hcast hτ1 (mfderiv IM IS τ x v)
  have hp := mfderiv_prod_eq_add_apply (p := ((1 : S_grp), x))
    (v := ((η, (0 : TangentSpace IM x)) : TangentSpace (IS.prod IM) ((1 : S_grp), x))) hsmul_at
  dsimp only at hp; rw [ContinuousLinearMap.map_zero, add_zero] at hp
  have hpair_em : (mfderiv IM (IS.prod IM) (fun y ↦ (τ y, σ_loc y)) x v :
      TangentSpace (IS.prod IM) ((1 : S_grp), x)) = (η, (0 : TangentSpace IM x)) := by
    rw [DFunLike.congr_fun (mfderiv_prodMk (hτ.mdifferentiableAt (by simp))
      (hsec.mdifferentiableAt (by simp))) v]
    exact Prod.ext hη_es.symm hsec0
  have hraw : (mfderiv IM IM (fun y ↦ τ y • σ_loc y) x v : EM) =
      (mfderiv IS IM (fun z : S_grp ↦ z • x) 1 η : EM) :=
    (congrArg (fun w ↦ (w : EM)) hcomp).trans
      ((congrArg (fun w ↦ (mfderiv (IS.prod IM) IM (fun p : S_grp × S ↦ p.1 • p.2) (1, x) w : EM))
        hpair_em).trans (congrArg (fun w ↦ (w : EM)) hp))
  have hid : (mfderiv IM IM (fun y ↦ τ y • σ_loc y) x v : EM) = (v : EM) := by
    have h := congrArg (fun w ↦ (w : EM))
      (DFunLike.congr_fun (hρ_ev.mfderiv_eq (I := IM) (I' := IM)) v)
    rw [mfderiv_id] at h; exact h
  exact ⟨η, by rw [fundamentalVectorField_apply]; exact hid.symm.trans hraw⟩
end GeneralGroup

/-- Self-invariance of fundamental vector fields of a commutative Lie group action:
`d(s • ·)_x (ξ_S(x)) = ξ_S(s • x)`. -/
theorem mfderiv_smul_fundamental_eq
    {ES HS S_grp : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
    {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S_grp] [ChartedSpace HS S_grp]
    [CommGroup S_grp] [MulAction S_grp S] [ContMDiffSMul IS IM ∞ S_grp S]
    [ContMDiffConstSMul IM ∞ S_grp S]
    (s : S_grp) (ξ : GroupLieAlgebra IS S_grp) (x : S) :
    mfderiv IM IM (fun y : S ↦ s • y) x (fundamentalVectorField IM ξ x) =
      fundamentalVectorField IM ξ (s • x) :=
  TauCeti.mfderiv_fundamentalVectorField_of_map_smul
    (((contMDiff_const_smul (I := IM) (n := ∞) s) x).mdifferentiableAt (by simp))
    ((ContMDiffSMul.contMDiff_smul_const (I := IS) (I' := IM) (n := ∞) x).mdifferentiableAt
      (by simp))
    (fun g ↦ by rw [← mul_smul, mul_comm s g, mul_smul]) ξ

/-- One-dimensional vertical kernel span: for a smooth principal quotient by a 1D Lie group
modeled on `𝓘(ℝ, ℝ)` and any nonzero generator `ξ ∈ Lie(S_grp)`, every vertical tangent vector
`v ∈ ker(d q.proj_x)` is a scalar multiple of `fundamentalVectorField IM ξ x`. -/
theorem ker_mfderiv_proj_span_fundamental
    {S_grp : Type*} [TopologicalSpace S_grp] [ChartedSpace ℝ S_grp] [Group S_grp]
    [LieGroup 𝓘(ℝ, ℝ) ∞ S_grp] [MulAction S_grp S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ S_grp S]
    {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
    {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C]
    (q : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) S_grp IM S IC C)
    {ξ : GroupLieAlgebra 𝓘(ℝ, ℝ) S_grp} (hξ : (ξ : ℝ) ≠ 0) (x : S) {v : TangentSpace IM x}
    (hv : mfderiv IM IC q.proj x v = 0) :
    ∃ c : ℝ, v = c • fundamentalVectorField IM ξ x := by
  obtain ⟨η, rfl⟩ := exists_fundamental_eq_of_mfderiv_proj_eq_zero q x hv
  let η' : ℝ := η; let ξ' : ℝ := ξ
  refine ⟨η' / ξ', ?_⟩
  have hη : η = (η' / ξ') • ξ := by
    change η' = (η' / ξ') * ξ'; exact (div_mul_cancel₀ η' hξ).symm
  conv_lhs => rw [hη]
  rw [TauCeti.fundamentalVectorField_smul, Pi.smul_apply]

private theorem mvfderiv_homogeneous_of_exp
    {S_grp : Type*} [TopologicalSpace S_grp] [ChartedSpace ℝ S_grp] [Group S_grp]
    [MulAction S_grp S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ S_grp S]
    (χ : SmoothRealCharacter 𝓘(ℝ, ℝ) S_grp)
    (γ : ℝ → S_grp) (hγ0 : γ 0 = 1)
    (hγ_deriv : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ 0 (ContinuousLinearMap.id ℝ ℝ))
    (hχ_exp : ∀ t : ℝ, χ.eval (γ t) = Real.exp t)
    (one : GroupLieAlgebra 𝓘(ℝ, ℝ) S_grp) (hone : Eq (α := ℝ) one 1)
    {F : C^∞⟮IM, S; ℝ⟯}
    (hF : F ∈ SmoothPrincipalQuotient.homogeneousFunctions (IP := IM) (P := S) χ) (x : S) :
    mvfderiv IM F x (fundamentalVectorField IM one x) = F x := by
  have hm := (SmoothPrincipalQuotient.mem_homogeneousFunctions χ F).mp hF
  have horb : MDifferentiableAt 𝓘(ℝ, ℝ) IM (fun s : S_grp ↦ s • x) (γ 0) := by
    rw [hγ0]
    exact ((ContMDiffSMul.contMDiff_smul_const (I := 𝓘(ℝ, ℝ)) (I' := IM) (n := ∞) x).contMDiffAt
      ).mdifferentiableAt (by simp)
  let L : ℝ →L[ℝ] ℝ := (mfderiv IM 𝓘(ℝ, ℝ) F (γ 0 • x)).comp
    ((mfderiv 𝓘(ℝ, ℝ) IM (fun s : S_grp ↦ s • x) (γ 0)).comp (ContinuousLinearMap.id ℝ ℝ))
  have hcomp_F : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ F (γ t • x)) 0 L :=
    ((F.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0
      (horb.hasMFDerivAt.comp 0 hγ_deriv)
  have hfd_lhs : HasFDerivAt (fun t : ℝ ↦ F (γ t • x)) L 0 :=
    hasMFDerivAt_iff_hasFDerivAt.mp hcomp_F
  rw [show (fun t : ℝ ↦ F (γ t • x)) = fun t : ℝ ↦ Real.exp t * F x from
    funext fun t ↦ by rw [hm (γ t) x, hχ_exp t]] at hfd_lhs
  have hd_rhs : HasDerivAt (fun t : ℝ ↦ Real.exp t * F x) (F x) 0 := by
    simpa using (Real.hasDerivAt_exp 0).mul_const (F x)
  have heq : L 1 = F x := by
    have h := congrArg (fun M : ℝ →L[ℝ] ℝ ↦ M 1) (hfd_lhs.unique hd_rhs.hasFDerivAt)
    simpa using h
  have hcast : ∀ (g : S_grp) (hg : g = 1) (u : TangentSpace 𝓘(ℝ, ℝ) g), Eq (α := ℝ) u one →
      mfderiv IM 𝓘(ℝ, ℝ) F (g • x) (mfderiv 𝓘(ℝ, ℝ) IM (fun s : S_grp ↦ s • x) g u) =
        mvfderiv IM F x (fundamentalVectorField IM one x) := by
    rintro _ rfl u hu
    rw [one_smul, mvfderiv_apply_eq_mfderiv_apply, fundamentalVectorField_apply]
    exact congrArg (fun z : TangentSpace 𝓘(ℝ, ℝ) (1 : S_grp) ↦
      mfderiv IM 𝓘(ℝ, ℝ) F x (mfderiv 𝓘(ℝ, ℝ) IM (fun s : S_grp ↦ s • x) 1 z)) hu
  exact (hcast (γ 0) hγ0 (1 : ℝ) hone.symm).symm.trans heq

/-- Euler homogeneity for `ℝˣ`: for any `unitsRealCharacter`-homogeneous smooth function `F`,
`Δ(F) = F` along `Δ = fundamentalVectorField IM unitsLieOne`. -/
theorem mvfderiv_homogeneous_fundamental_one_units
    [MulAction ℝˣ S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ ℝˣ S] {F : C^∞⟮IM, S; ℝ⟯}
    (hF : F ∈ SmoothPrincipalQuotient.homogeneousFunctions (IP := IM) (P := S) unitsRealCharacter)
    (x : S) : mvfderiv IM F x (fundamentalVectorField IM unitsLieOne x) = F x :=
  mvfderiv_homogeneous_of_exp unitsRealCharacter unitsExpHom unitsExpHom_zero
    hasMFDerivAt_unitsExpHom_zero unitsRealCharacter_eval_unitsExpHom unitsLieOne rfl hF x

/-- Euler homogeneity for `PosRealGroup`: for any `posRealCharacter`-homogeneous smooth
function `F`, `Δ(F) = F` along `Δ = fundamentalVectorField IM posLieOne`. -/
theorem mvfderiv_homogeneous_fundamental_one_pos
    [MulAction PosRealGroup S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ PosRealGroup S] {F : C^∞⟮IM, S; ℝ⟯}
    (hF : F ∈ SmoothPrincipalQuotient.homogeneousFunctions (IP := IM) (P := S) posRealCharacter)
    (x : S) : mvfderiv IM F x (fundamentalVectorField IM posLieOne x) = F x :=
  mvfderiv_homogeneous_of_exp posRealCharacter PosRealGroup.exp PosRealGroup.exp_zero
    hasMFDerivAt_posRealExp_zero (fun t ↦ by rw [posRealCharacter_eval, PosRealGroup.val_exp])
    posLieOne rfl hF x

end ScalingGeneratorBasic

/-! ### 2. Bivector pushforward scaling vs Poisson bracket scaling -/

section BivectorScaling

variable {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} {S_grp : Type*} [TopologicalSpace S_grp] [ChartedSpace HS S_grp]
  [Group S_grp]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP ∞ P] [T2Space P] [BoundarylessManifold IP P]
  [MulAction S_grp P] [ContMDiffConstSMul IP ∞ S_grp P]

/-- **Pointwise bivector pushforward scaling** `∧² Tφ_s ∘ Π = χ(s) • (Π ∘ φ_s)`:
evaluated on covectors `α, β ∈ T*_{s • x} P`, pushing `Π_x` forward by `d(φ_s)_x` gives
`Π_x(α ∘ d(φ_s)_x, β ∘ d(φ_s)_x) = χ(s) * Π_{s • x}(α, β)`. -/
def IsBivectorScaling
    (χ : SmoothRealCharacter IS S_grp)
    {B_P : C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯}
    (hB : B_P.IsPoissonBracket) : Prop :=
  ∀ (s : S_grp) (x : P) (α β : TangentSpace IP (s • x) →L[ℝ] ℝ),
    hB.bivectorAt x (α.comp (mfderiv IP IP (fun y : P ↦ s • y) x))
        (β.comp (mfderiv IP IP (fun y : P ↦ s • y) x)) =
      χ.eval s * hB.bivectorAt (s • x) α β

omit [ContMDiffConstSMul IP ∞ S_grp P] in
theorem isBivectorScaling_iff
    (χ : SmoothRealCharacter IS S_grp)
    {B_P : C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯}
    (hB : B_P.IsPoissonBracket) :
    IsBivectorScaling χ hB ↔
      ∀ (s : S_grp) (x : P) (α β : TangentSpace IP (s • x) →L[ℝ] ℝ),
        hB.bivectorAt x (α.comp (mfderiv IP IP (fun y : P ↦ s • y) x))
            (β.comp (mfderiv IP IP (fun y : P ↦ s • y) x)) =
          χ.eval s * hB.bivectorAt (s • x) α β := by
  rfl

/-- **Equivalence of bivector scaling and Poisson bracket scaling**:
`∧² Tφ_s ∘ Π = χ(s) • (Π ∘ φ_s)` holds for all `s ∈ S_grp` if and only if
`B_P (F ∘ φ_s) (G ∘ φ_s) = χ(s) • ((B_P F G) ∘ φ_s)` holds for all smooth `F, G ∈ C^∞(P, ℝ)`. -/
theorem isBivectorScaling_iff_isHomogeneousPoissonBracket
    (χ : SmoothRealCharacter IS S_grp)
    {B_P : C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯}
    (hB : B_P.IsPoissonBracket) :
    IsBivectorScaling χ hB ↔ IsHomogeneousPoissonBracket χ B_P := by
  have hcomp_deriv : ∀ (s : S_grp) (x : P) (F : C^∞⟮IP, P; ℝ⟯),
      mvfderiv IP (F.comp (smulMap s)) x =
        (mvfderiv IP F (s • x)).comp (mfderiv IP IP (fun y : P ↦ s • y) x) := fun s x F ↦ by
    have hFc : ⇑(F.comp (smulMap s)) = ⇑F ∘ (fun y : P ↦ s • y) := by funext y; simp
    rw [hFc]
    exact mvfderiv_comp x (F.contMDiff.mdifferentiableAt (by simp))
      (((contMDiff_const_smul (I := IP) (n := ∞) s) x).mdifferentiableAt (by simp))
  rw [isHomogeneousPoissonBracket_iff]
  constructor
  · intro hBiv
    refine ⟨hB, fun s F G ↦ ContMDiffMap.ext fun x ↦ ?_⟩
    rw [← hB.bivectorAt_mvfderiv (F.comp (smulMap s)) (G.comp (smulMap s)) x,
      hcomp_deriv s x F, hcomp_deriv s x G,
      hBiv s x (mvfderiv IP F (s • x)) (mvfderiv IP G (s • x)),
      hB.bivectorAt_mvfderiv F G (s • x)]
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, ContMDiffMap.comp_apply,
      smulMap_apply]
  · rintro ⟨-, hHom⟩ s x α β
    obtain ⟨F, -, rfl⟩ := exists_contMDiffMap_mvfderiv_eq (I := IP) (s • x) (0 : ℝ) α
    obtain ⟨G, -, rfl⟩ := exists_contMDiffMap_mvfderiv_eq (I := IP) (s • x) (0 : ℝ) β
    rw [← hcomp_deriv s x F, ← hcomp_deriv s x G, hB.bivectorAt_mvfderiv, hB.bivectorAt_mvfderiv,
      congrArg (fun f : C^∞⟮IP, P; ℝ⟯ ↦ f x) (hHom s F G)]
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, ContMDiffMap.comp_apply,
      smulMap_apply]

end BivectorScaling

/-! ### 3. Right-slot Poisson Hamiltonian convention and Poisson scaling reduction -/

section PoissonScaling

/-- **Right-slot Poisson Hamiltonian vector field** `X_H^{\{·,·\}_P} = {·, H}_P`:
`poissonHamiltonianRight hB H` acts on smooth functions by `f ↦ B_P f H`. Since
`hB.hamiltonianVectorField H` acts by `f ↦ B_P H f = -B_P f H`, we have
`poissonHamiltonianRight hB H = -hB.hamiltonianVectorField H`. -/
def poissonHamiltonianRight
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
    [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    [IsManifold IP ∞ P] [T2Space P] [BoundarylessManifold IP P]
    {B_P : C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯}
    (hB : B_P.IsPoissonBracket) (H : C^∞⟮IP, P; ℝ⟯) :
    Cₛ^∞⟮IP; EP, (TangentSpace IP : P → Type _)⟯ :=
  -hB.hamiltonianVectorField H

@[simp] theorem poissonHamiltonianRight_apply
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
    [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    [IsManifold IP ∞ P] [T2Space P] [BoundarylessManifold IP P]
    {B_P : C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯}
    (hB : B_P.IsPoissonBracket) (H : C^∞⟮IP, P; ℝ⟯) (x : P) :
    poissonHamiltonianRight hB H x = -hB.hamiltonianVectorField H x := by
  rfl

/-- Directional derivative along `poissonHamiltonianRight hB H` computes `B_P f H`. -/
theorem mvfderiv_poissonHamiltonianRight
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
    [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    [IsManifold IP ∞ P] [T2Space P] [BoundarylessManifold IP P]
    {B_P : C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯}
    (hB : B_P.IsPoissonBracket) (H f : C^∞⟮IP, P; ℝ⟯) (x : P) :
    mvfderiv IP f x (poissonHamiltonianRight hB H x) = B_P f H x := by
  rw [poissonHamiltonianRight, ContMDiffSection.coe_neg, Pi.neg_apply, map_neg,
    hB.mvfderiv_hamiltonianVectorField, hB.skew H f, ContMDiffMap.coe_neg, Pi.neg_apply, neg_neg]

/-- On a symplectic manifold `(S, sig)`, `poissonHamiltonianRight` of `symplecticPoissonBracket`
agrees pointwise with `sig.hamiltonianVectorField H` (`ι_{X_H^sig} sig = dH`). -/
theorem poissonHamiltonianRight_symplecticPoissonBracket
    {ES HS S : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
    [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S] [ChartedSpace HS S]
    [IsManifold IS ∞ S] [T2Space S] [BoundarylessManifold IS S]
    (sig : SmoothTwoForm IS S) (hsig_cl : sig.IsClosed) (hsig_nd : sig.IsNondegenerate)
    (H : C^∞⟮IS, S; ℝ⟯) (x : S) :
    poissonHamiltonianRight
        (SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket sig hsig_cl hsig_nd) H x =
      sig.hamiltonianVectorField H x := by
  rw [poissonHamiltonianRight, ContMDiffSection.coe_neg, Pi.neg_apply,
    SmoothTwoForm.hamiltonianVectorField_symplecticPoissonBracket sig hsig_cl hsig_nd, neg_neg]

/-- Negating a Poisson bracket yields a Poisson bracket (the opposite Poisson structure). -/
theorem isPoissonBracket_neg
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsPoissonBracket) :
    (-B).IsPoissonBracket := by
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun f ↦ by simp [hB.apply_self], fun f g h ↦ ?_, fun f g h ↦ ?_⟩
  · simp only [LinearMap.neg_apply, map_neg, neg_neg]
    exact hB.jacobi f g h
  · simp only [LinearMap.neg_apply, hB.leibniz_right]
    ring

/-- Negating a `χ`-homogeneous Poisson bracket preserves `χ`-homogeneity. -/
theorem isHomogeneousPoissonBracket_neg
    {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
    {IS : ModelWithCorners ℝ ES HS} {S_grp : Type*} [TopologicalSpace S_grp] [ChartedSpace HS S_grp]
    [Group S_grp]
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    [MulAction S_grp P] [ContMDiffConstSMul IP ∞ S_grp P]
    {χ : SmoothRealCharacter IS S_grp}
    {B_P : C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯}
    (hBP : IsHomogeneousPoissonBracket χ B_P) :
    IsHomogeneousPoissonBracket χ (-B_P) := by
  rw [isHomogeneousPoissonBracket_iff]
  refine ⟨isPoissonBracket_neg hBP.isPoissonBracket, fun s F G ↦ ContMDiffMap.ext fun x ↦ ?_⟩
  have h := congrArg (fun f : C^∞⟮IP, P; ℝ⟯ ↦ -f x) (hBP.bracket_comp_smulMap s F G)
  simpa only [LinearMap.neg_apply, ContMDiffMap.coe_neg, ContMDiffMap.coe_smul,
    ContMDiffMap.comp_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_neg] using h

/-- **Scaling symmetry of a Poisson Hamiltonian system**: a smooth principal quotient `q : P → K`
with character `χ : S_grp →* ℝˣ` is a scaling symmetry of `(P, B_P, H)` when `B_P` is a
`χ`-homogeneous Poisson bracket and `H` is `χ`-homogeneous. -/
structure IsPoissonScalingAction
    {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
    {IS : ModelWithCorners ℝ ES HS} {S_grp : Type*} [TopologicalSpace S_grp]
    [ChartedSpace HS S_grp] [Group S_grp]
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
    [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K]
    [MulAction S_grp P] [ContMDiffConstSMul IP ∞ S_grp P]
    (_q : SmoothPrincipalQuotient IS S_grp IP P IK K)
    (χ : SmoothRealCharacter IS S_grp)
    (B_P : C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯)
    (H : C^∞⟮IP, P; ℝ⟯) : Prop where
  /-- `B_P` is a `χ`-homogeneous Poisson bracket. -/
  isHomogeneousBracket : IsHomogeneousPoissonBracket χ B_P
  /-- `H` is `χ`-homogeneous of degree `1`: `H(s • x) = χ(s) * H(x)`. -/
  hamiltonian_mem : H ∈ SmoothPrincipalQuotient.homogeneousFunctions (IP := IP) (P := P) χ

namespace IsPoissonScalingAction

section Infinitesimal

variable {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} {S_grp : Type*} [TopologicalSpace S_grp]
  [ChartedSpace HS S_grp] [Group S_grp]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K]
  [MulAction S_grp P] [ContMDiffSMul IS IP ∞ S_grp P]

private theorem mvfderiv_homogeneous_fundamental
    (χ : SmoothRealCharacter IS S_grp)
    {F : C^∞⟮IP, P; ℝ⟯}
    (hF : ∀ (s : S_grp) (x : P), F (s • x) = χ.eval s * F x)
    (ξ : GroupLieAlgebra IS S_grp) (x : P) :
    mvfderiv IP F x (fundamentalVectorField IP ξ x) =
      mvfderiv IS χ.eval 1 ξ * F x := by
  have horb : ContMDiff IS IP ∞ (fun s : S_grp ↦ s • x) :=
    contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)
  have hcomp : (F : P → ℝ) ∘ (fun s : S_grp ↦ s • x) = (χ.eval * fun _ : S_grp ↦ F x) :=
    funext fun s ↦ hF s x
  have hchain := mvfderiv_comp_apply (1 : S_grp)
    (F.contMDiff.mdifferentiableAt (by simp)) (horb.mdifferentiableAt (by simp)) ξ
  have hlhs : mvfderiv IS ((F : P → ℝ) ∘ fun s : S_grp ↦ s • x) 1 ξ =
      mvfderiv IP F x (fundamentalVectorField IP ξ x) := by
    have hx : (1 : S_grp) • x = x := one_smul S_grp x
    rw [fundamentalVectorField_apply]
    exact Eq.ndrec (motive := fun y ↦
      mvfderiv IS ((F : P → ℝ) ∘ fun s : S_grp ↦ s • x) 1 ξ =
        mvfderiv IP F y (mfderiv IS IP (fun s : S_grp ↦ s • x) 1 ξ)) hchain hx
  rw [← hlhs, hcomp]
  have hχ_smooth : ContMDiff IS 𝓘(ℝ, ℝ) ∞ χ.eval :=
    χ.contMDiff_val.congr fun s ↦ χ.eval_def s
  have hmul := mvfderiv_mul (I := IS) (f := χ.eval) (g := fun _ : S_grp ↦ F x) (x := (1 : S_grp))
    (hχ_smooth.mdifferentiableAt (by simp)) mdifferentiableAt_const
  have happ := congrArg (fun L : TangentSpace IS (1 : S_grp) →L[ℝ] ℝ ↦ L ξ) hmul
  simp only [mvfderiv_const, smul_zero, zero_add, smul_apply, smul_eq_mul] at happ
  rw [happ, mul_comm]

/-- **Infinitesimal homogeneity of the Hamiltonian** (`ℒ_Δ H = H` when `dχ_1(ξ) = 1`):
along any fundamental vector field `Δ = fundamentalVectorField IP ξ`, `Δ(H) = (dχ_1 ξ) • H`. -/
theorem mvfderiv_fundamental_hamiltonian [ContMDiffConstSMul IP ∞ S_grp P]
    {q : SmoothPrincipalQuotient IS S_grp IP P IK K}
    {χ : SmoothRealCharacter IS S_grp}
    {B_P : C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯}
    {H : C^∞⟮IP, P; ℝ⟯}
    (hScale : IsPoissonScalingAction q χ B_P H)
    (ξ : GroupLieAlgebra IS S_grp) (x : P) :
    mvfderiv IP H x (fundamentalVectorField IP ξ x) =
      mvfderiv IS χ.eval 1 ξ * H x := by
  have hmem := hScale.hamiltonian_mem
  rw [SmoothPrincipalQuotient.mem_homogeneousFunctions] at hmem
  exact mvfderiv_homogeneous_fundamental χ hmem ξ x

/-- **Infinitesimal homogeneity of the Poisson bracket on homogeneous functions**:
`Δ({H₁, H₂}_P) = (dχ_1 ξ) • {H₁, H₂}_P`. -/
theorem mvfderiv_fundamental_bracket [ContMDiffConstSMul IP ∞ S_grp P]
    {q : SmoothPrincipalQuotient IS S_grp IP P IK K}
    {χ : SmoothRealCharacter IS S_grp}
    {B_P : C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯}
    {H : C^∞⟮IP, P; ℝ⟯}
    (hScale : IsPoissonScalingAction q χ B_P H)
    (ξ : GroupLieAlgebra IS S_grp)
    {H₁ H₂ : C^∞⟮IP, P; ℝ⟯}
    (h₁ : H₁ ∈ SmoothPrincipalQuotient.homogeneousFunctions (IP := IP) (P := P) χ)
    (h₂ : H₂ ∈ SmoothPrincipalQuotient.homogeneousFunctions (IP := IP) (P := P) χ)
    (x : P) :
    mvfderiv IP (B_P H₁ H₂) x (fundamentalVectorField IP ξ x) =
      mvfderiv IS χ.eval 1 ξ * B_P H₁ H₂ x := by
  have h12 := hScale.isHomogeneousBracket.bracket_mem_homogeneousFunctions h₁ h₂
  rw [SmoothPrincipalQuotient.mem_homogeneousFunctions] at h12
  exact mvfderiv_homogeneous_fundamental χ h12 ξ x

end Infinitesimal

section ReductionDefs

variable {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} {S_grp : Type*} [TopologicalSpace S_grp]
  [ChartedSpace HS S_grp] [Group S_grp] [LieGroup IS ∞ S_grp]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K]
  [MulAction S_grp P] [ContMDiffConstSMul IP ∞ S_grp P]

variable {q : SmoothPrincipalQuotient IS S_grp IP P IK K}
  {χ : SmoothRealCharacter IS S_grp}
  {B_P : C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯}
  {H : C^∞⟮IP, P; ℝ⟯}

/-- The reduced Hamiltonian section `h_H ∈ Γ(L*)` associated with `H` under the canonical
correspondence between `χ`-homogeneous functions and dual line-bundle sections. -/
def reducedSection (hScale : IsPoissonScalingAction q χ B_P H) :
    Cₛ^∞⟮IK; ℝ, q.AssociatedDualLine χ⟯ :=
  q.homogeneousToSectionFun χ ⟨H, hScale.hamiltonian_mem⟩

omit [LieGroup IS ∞ S_grp] in
theorem reducedSection_def (hScale : IsPoissonScalingAction q χ B_P H) :
    hScale.reducedSection = q.homogeneousToSectionFun χ ⟨H, hScale.hamiltonian_mem⟩ := by
  rfl

@[simp] theorem sectionToHomogeneousFun_reducedSection
    (hScale : IsPoissonScalingAction q χ B_P H) :
    (q.sectionToHomogeneousFun χ hScale.reducedSection).1 = H := by
  rw [reducedSection_def, q.sectionToHomogeneousFun_homogeneousToSectionFun]

/-- **Kirillov bracket `[·, ·]_{L*}` on `Γ(L*)`** compatible with the right-slot Hamiltonian
convention `X_H^{\{·,·\}_P} = {·, H}_P`: `H_{[h₁, h₂]_{L*}} = {H_{h₁}, H_{h₂}}_P`, with symbol
projecting `+X_H^{\{·,·\}_P}`. -/
def paperKirillovBracket (hScale : IsPoissonScalingAction q χ B_P H) :
    Cₛ^∞⟮IK; ℝ, q.AssociatedDualLine χ⟯ →ₗ[ℝ]
      Cₛ^∞⟮IK; ℝ, q.AssociatedDualLine χ⟯ →ₗ[ℝ]
        Cₛ^∞⟮IK; ℝ, q.AssociatedDualLine χ⟯ :=
  q.scalingKirillovBracket χ (isHomogeneousPoissonBracket_neg hScale.isHomogeneousBracket)

theorem paperKirillovBracket_def (hScale : IsPoissonScalingAction q χ B_P H) :
    hScale.paperKirillovBracket =
      q.scalingKirillovBracket χ (isHomogeneousPoissonBracket_neg hScale.isHomogeneousBracket) := by
  rfl

/-- Characteristic identity of `paperKirillovBracket`:
`H_{[h₁, h₂]_{L*}} = B_P H_{h₁} H_{h₂}`. -/
@[simp] theorem sectionToHomogeneousFun_paperKirillovBracket
    (hScale : IsPoissonScalingAction q χ B_P H)
    (h₁ h₂ : Cₛ^∞⟮IK; ℝ, q.AssociatedDualLine χ⟯) :
    (q.sectionToHomogeneousFun χ (hScale.paperKirillovBracket h₁ h₂)).1 =
      B_P (q.sectionToHomogeneousFun χ h₁).1 (q.sectionToHomogeneousFun χ h₂).1 := by
  rw [paperKirillovBracket_def, q.sectionToHomogeneousFun_scalingKirillovBracket]
  simp

/-- Dual form of the characteristic identity on `χ`-homogeneous functions `H₁, H₂`:
`[h_{H₁}, h_{H₂}]_{L*} = h_{B_P H₁ H₂}`. -/
theorem paperKirillovBracket_homogeneousToSectionFun
    (hScale : IsPoissonScalingAction q χ B_P H)
    (H₁ H₂ : SmoothPrincipalQuotient.homogeneousFunctions (IP := IP) (P := P) χ) :
    hScale.paperKirillovBracket (q.homogeneousToSectionFun χ H₁)
        (q.homogeneousToSectionFun χ H₂) =
      q.homogeneousToSectionFun χ
        ⟨B_P H₁.1 H₂.1,
          hScale.isHomogeneousBracket.bracket_mem_homogeneousFunctions H₁.2 H₂.2⟩ := by
  apply (q.homogeneousFunctionsEquivSections χ).symm.injective
  apply Subtype.ext
  rw [q.homogeneousFunctionsEquivSections_symm_apply,
    q.homogeneousFunctionsEquivSections_symm_apply,
    hScale.sectionToHomogeneousFun_paperKirillovBracket,
    q.sectionToHomogeneousFun_homogeneousToSectionFun,
    q.sectionToHomogeneousFun_homogeneousToSectionFun,
    q.sectionToHomogeneousFun_homogeneousToSectionFun]

end ReductionDefs

section ReductionTheorem

variable {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} {S_grp : Type*} [TopologicalSpace S_grp]
  [ChartedSpace HS S_grp] [Group S_grp] [LieGroup IS ∞ S_grp]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP ∞ P] [T2Space P] [BoundarylessManifold IP P]
  {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K]
  [IsManifold IK ∞ K] [T2Space K] [BoundarylessManifold IK K]
  [MulAction S_grp P] [ContMDiffConstSMul IP ∞ S_grp P]

variable {q : SmoothPrincipalQuotient IS S_grp IP P IK K}
  {χ : SmoothRealCharacter IS S_grp}
  {B_P : C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯}
  {H : C^∞⟮IP, P; ℝ⟯}

/-- **Kirillov structure of `paperKirillovBracket`**: `paperKirillovBracket` is a Kirillov
bracket on smooth sections of `L* → K`. -/
theorem isKirillovBracket_paperKirillovBracket (hScale : IsPoissonScalingAction q χ B_P H) :
    IsKirillovBracket hScale.paperKirillovBracket :=
  q.isKirillovBracket_scalingKirillovBracket χ
    (isHomogeneousPoissonBracket_neg hScale.isHomogeneousBracket)

/-- **Projection of Poisson Hamiltonian dynamics**: for every `χ`-homogeneous function `F` on `P`,
the right-slot Poisson Hamiltonian vector field `X_F^{\{·,·\}_P} = {·, F}_P` is `q.proj`-projectable
and projects onto the Kirillov symbol vector field `X_{h_F}` of `paperKirillovBracket`. -/
theorem mfderiv_proj_poissonHamiltonianRight
    (hScale : IsPoissonScalingAction q χ B_P H)
    (F : SmoothPrincipalQuotient.homogeneousFunctions (IP := IP) (P := P) χ) (x : P) :
    mfderiv IP IK q.proj x
        (poissonHamiltonianRight hScale.isHomogeneousBracket.isPoissonBracket F.1 x) =
      hScale.isKirillovBracket_paperKirillovBracket.symbolVectorField
        (q.homogeneousToSectionFun χ F) (q.proj x) := by
  have hneg : (-B_P).IsPoissonBracket :=
    (isHomogeneousPoissonBracket_neg hScale.isHomogeneousBracket).isPoissonBracket
  have heq : poissonHamiltonianRight hScale.isHomogeneousBracket.isPoissonBracket F.1 x =
      hneg.hamiltonianVectorField F.1 x := by
    apply tangentToPointDerivation_injective x
    ext (g : C^∞⟮IP, P; ℝ⟯)
    rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
      mvfderiv_poissonHamiltonianRight, hneg.mvfderiv_hamiltonianVectorField,
      LinearMap.neg_apply, LinearMap.neg_apply, hScale.isHomogeneousBracket.isPoissonBracket.skew]
  rw [heq]
  exact q.mfderiv_proj_poissonHamiltonian_eq_symbol χ
    (isHomogeneousPoissonBracket_neg hScale.isHomogeneousBracket) F x

/-- Specialization to the system's Hamiltonian `H`: `X_H^{\{·,·\}_P}` projects along `q.proj`
onto the Kirillov symbol `X_{h_H}` of `hScale.reducedSection`. -/
theorem mfderiv_proj_systemHamiltonian
    (hScale : IsPoissonScalingAction q χ B_P H) (x : P) :
    mfderiv IP IK q.proj x
        (poissonHamiltonianRight hScale.isHomogeneousBracket.isPoissonBracket H x) =
      hScale.isKirillovBracket_paperKirillovBracket.symbolVectorField
        hScale.reducedSection (q.proj x) :=
  hScale.mfderiv_proj_poissonHamiltonianRight ⟨H, hScale.hamiltonian_mem⟩ x

/-- **Lie anti-homomorphism of Kirillov symbols**:
`[X_{h₁}, X_{h₂}] = -X_{[h₁, h₂]_{L*}}` for all `h₁, h₂ ∈ Γ(L*)`. -/
theorem mlieBracket_paperKirillovSymbol
    (hScale : IsPoissonScalingAction q χ B_P H)
    (h₁ h₂ : Cₛ^∞⟮IK; ℝ, q.AssociatedDualLine χ⟯) (k : K) :
    mlieBracket IK (hScale.isKirillovBracket_paperKirillovBracket.symbolVectorField h₁)
        (hScale.isKirillovBracket_paperKirillovBracket.symbolVectorField h₂) k =
      -hScale.isKirillovBracket_paperKirillovBracket.symbolVectorField
        (hScale.paperKirillovBracket h₁ h₂) k :=
  hScale.isKirillovBracket_paperKirillovBracket.mlieBracket_symbolVectorField h₁ h₂ k

end ReductionTheorem

end IsPoissonScalingAction

end PoissonScaling

/-! ### 4. Symplectic scaling symmetries, exactness `sig = -dλ`, and contact distribution -/

section SymplecticScaling

section ExactAndLiouville

variable {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S]
  [IsManifold IM ∞ S]

/-- **Liouville vector field from a symplectic scaling action**: if a smooth curve `γ : ℝ → S_grp`
with `γ 0 = 1`, velocity `ξ ∈ Lie(S_grp)`, and `(χ ∘ γ)'(0) = 1` rescales a smooth two-form `sig`
by `φ_s^* sig = χ(s) • sig`, then `fundamentalVectorField IM ξ` is a Liouville vector field of
`sig`. -/
theorem isLiouvilleVectorField_of_mpullback_scale
    {ES HS S_grp : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
    {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S_grp] [ChartedSpace HS S_grp] [Group S_grp]
    [IM.Boundaryless] [MulAction S_grp S] [ContMDiffSMul IS IM ∞ S_grp S]
    [ContMDiffConstSMul IM ∞ S_grp S]
    (χ : SmoothRealCharacter IS S_grp) (sig : SmoothTwoForm IM S)
    (hsig : ∀ s : S_grp,
      SmoothForm.mpullback (fun x : S ↦ s • x) (contMDiff_const_smul s) sig = χ.eval s • sig)
    {γ : ℝ → S_grp} (hγ : ContMDiff 𝓘(ℝ, ℝ) IS ∞ γ) (hγ0 : γ 0 = 1)
    {ξ : GroupLieAlgebra IS S_grp}
    (hγ_deriv : HasMFDerivAt 𝓘(ℝ, ℝ) IS γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight ξ))
    (hχ_deriv : HasDerivAt (fun t : ℝ ↦ χ.eval (γ t)) 1 0) :
    IsLiouvilleVectorField sig.1 (fundamentalVectorField IM ξ) := by
  rw [isLiouvilleVectorField_iff]; funext y
  let ψ : ℝ → S → S := fun t x ↦ γ t • x
  have h1 : HasDerivAt (F := EM [⋀^Fin 2]→L[ℝ] ℝ)
      (fun u ↦ TauCeti.mpullback IM IM (ψ u) sig.1 y)
      (mlieDerivForm (fundamentalVectorField IM ξ) sig.1 y) 0 := by
    refine TauCeti.hasDerivAt_mpullback_of_eq_id (ψ := ψ) (V := fundamentalVectorField IM ξ) y
      (Eventually.of_forall fun x ↦ by simp [ψ, hγ0])
      ((ContMDiffSMul.contMDiff_smul.comp
        ((hγ.comp contMDiff_fst).prodMk contMDiff_snd)).of_le (by simp)).contMDiffAt
      (Eventually.of_forall fun x ↦ ?_) (sig.mdifferentiable y)
    have horb : MDifferentiableAt IS IM (fun s : S_grp ↦ s • x) (γ 0) := by
      rw [hγ0]
      exact (ContMDiffSMul.contMDiff_smul_const (I := IS) (I' := IM) (n := ∞) x).mdifferentiableAt
        (by simp)
    have hL : ∀ (g : S_grp) (hg : g = 1) (v : TangentSpace IS g), (v : ES) = (ξ : ES) →
        (mfderiv IS IM (fun s : S_grp ↦ s • x) g).comp ((1 : ℝ →L[ℝ] ℝ).smulRight v) =
          (1 : ℝ →L[ℝ] ℝ).smulRight (fundamentalVectorField IM ξ (g • x)) := by
      rintro _ rfl v hv; ext
      have hv' : v = ξ := hv; rw [hv', one_smul, fundamentalVectorField_apply]
      change mfderiv IS IM (fun s : S_grp ↦ s • x) 1 ((1 : ℝ →L[ℝ] ℝ) 1 • ξ) =
        (1 : ℝ →L[ℝ] ℝ) 1 • mfderiv IS IM (fun s : S_grp ↦ s • x) 1 ξ
      simp
    rw [← hL (γ 0) hγ0 ξ rfl]
    exact horb.hasMFDerivAt.comp 0 hγ_deriv
  let ωy : EM [⋀^Fin 2]→L[ℝ] ℝ := sig.1 y
  have hfun : (fun u : ℝ ↦ (TauCeti.mpullback IM IM (ψ u) sig.1 y : EM [⋀^Fin 2]→L[ℝ] ℝ)) =
      fun u : ℝ ↦ χ.eval (γ u) • ωy := by
    funext u; ext v; rw [TauCeti.mpullback_apply]
    have hu := congrArg (fun η : SmoothTwoForm IM S ↦ η.1 y v) (hsig (γ u))
    rw [SmoothForm.mpullback_apply] at hu; exact hu
  rw [hfun] at h1
  have h2 : HasDerivAt (F := EM [⋀^Fin 2]→L[ℝ] ℝ) (fun u ↦ χ.eval (γ u) • ωy) ωy 0 := by
    simpa only [one_smul] using hχ_deriv.smul_const ωy
  exact h1.unique h2

/-- **Liouville scaling generator for `ℝˣ`**: any `unitsRealCharacter`-scaling smooth two-form
satisfies `L_Δ sig = sig` for `Δ = fundamentalVectorField IM unitsLieOne`. -/
theorem isLiouvilleVectorField_units [IM.Boundaryless]
    [MulAction ℝˣ S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ ℝˣ S] [ContMDiffConstSMul IM ∞ ℝˣ S]
    (sig : SmoothTwoForm IM S)
    (hsig : ∀ s : ℝˣ, SmoothForm.mpullback (fun x : S ↦ s • x) (contMDiff_const_smul s) sig =
      unitsRealCharacter.eval s • sig) :
    IsLiouvilleVectorField sig.1 (fundamentalVectorField IM unitsLieOne) := by
  have h1 : (1 : ℝ →L[ℝ] ℝ).smulRight unitsLieOne = ContinuousLinearMap.id ℝ ℝ := by
    ext; change (1 : ℝ →L[ℝ] ℝ) 1 • (1 : ℝ) = (1 : ℝ); simp
  refine isLiouvilleVectorField_of_mpullback_scale unitsRealCharacter sig hsig contMDiff_unitsExpHom
    unitsExpHom_zero (h1.symm ▸ hasMFDerivAt_unitsExpHom_zero)
    (by simpa [unitsRealCharacter_eval_unitsExpHom] using Real.hasDerivAt_exp 0)

/-- **Liouville scaling generator for `PosRealGroup`**: any `posRealCharacter`-scaling smooth
two-form satisfies `L_Δ sig = sig` for `Δ = fundamentalVectorField IM posLieOne`. -/
theorem isLiouvilleVectorField_pos [IM.Boundaryless]
    [MulAction PosRealGroup S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ PosRealGroup S]
    [ContMDiffConstSMul IM ∞ PosRealGroup S]
    (sig : SmoothTwoForm IM S)
    (hsig : ∀ s : PosRealGroup,
      SmoothForm.mpullback (fun x : S ↦ s • x) (contMDiff_const_smul s) sig =
        posRealCharacter.eval s • sig) :
    IsLiouvilleVectorField sig.1 (fundamentalVectorField IM posLieOne) := by
  have h1 : (1 : ℝ →L[ℝ] ℝ).smulRight posLieOne = ContinuousLinearMap.id ℝ ℝ := by
    ext; change (1 : ℝ →L[ℝ] ℝ) 1 • (1 : ℝ) = (1 : ℝ); simp
  refine isLiouvilleVectorField_of_mpullback_scale posRealCharacter sig hsig
    PosRealGroup.contMDiff_exp PosRealGroup.exp_zero (h1.symm ▸ hasMFDerivAt_posRealExp_zero) ?_
  have h : (fun t : ℝ ↦ posRealCharacter.eval (PosRealGroup.exp t)) = Real.exp := by
    funext t; rw [posRealCharacter_eval, PosRealGroup.val_exp]
  rw [h]; simpa using Real.hasDerivAt_exp 0

/-- **Exactness from a Liouville scaling generator**: for any closed smooth two-form `sig` and
differentiable vector field `Δ` satisfying `L_Δ sig = sig`, the one-form `λ = -ι_Δ sig` satisfies
`sig = -dλ`. -/
theorem symplecticForm_eq_neg_mextDeriv_neg_interior
    (sig : SmoothTwoForm IM S) (hsig_closed : sig.IsClosed)
    {Δ : (x : S) → TangentSpace IM x}
    (hΔ_diff : MDifferentiable IM IM.tangent (fun x ↦ (Δ x : TangentBundle IM S)))
    (hLiouville : IsLiouvilleVectorField sig.1 Δ) :
    sig.1 = -mextDeriv (-RoughForm.interior Δ sig.1) := by
  have hd : mextDeriv (RoughForm.interior Δ sig.1) = sig.1 :=
    (isLiouvilleVectorField_iff_mextDeriv_interior_eq sig.mdifferentiable hΔ_diff
      ((SmoothForm.isClosed_def sig).mp hsig_closed)).mp hLiouville
  rw [mextDeriv_neg, neg_neg, hd]

/-- **Homogeneity of `λ = -ι_Δ sig`**: if `φ : S → S` pulls `sig` back to `c • sig` and preserves
`Δ` (`mfderiv φ x (Δ x) = Δ (φ x)`), then `φ` pulls `λ = -ι_Δ sig` back to `c • λ`. -/
theorem mpullback_neg_interior_eq_smul
    (sig : SmoothTwoForm IM S) {φ : S → S} (hφ : ContMDiff IM IM ∞ φ) {c : ℝ}
    (hsig : SmoothForm.mpullback φ hφ sig = c • sig)
    {Δ : (x : S) → TangentSpace IM x}
    (hΔ : ∀ x : S, mfderiv IM IM φ x (Δ x) = Δ (φ x)) :
    TauCeti.mpullback IM IM φ (-RoughForm.interior Δ sig.1) =
      c • (-RoughForm.interior Δ sig.1) := by
  funext x; ext v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv, TauCeti.mpullback_apply, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
    RoughForm.interior_apply, Pi.smul_apply, Pi.neg_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.neg_apply, RoughForm.interior_apply]
  have hsigx := congrArg (fun η : SmoothTwoForm IM S ↦ η.1 x ![Δ x, v 0]) hsig
  rw [SmoothForm.mpullback_apply] at hsigx
  have hsmul : (c • sig).1 x ![Δ x, v 0] = c * sig.1 x ![Δ x, v 0] := rfl
  have hvec : (fun i : Fin 2 ↦ mfderiv IM IM φ x (![Δ x, v 0] i)) =
      ![Δ (φ x), mfderiv IM IM φ x (v 0)] := by
    ext i; fin_cases i
    · exact hΔ x
    · rfl
  have heq : (Matrix.vecCons (Δ (φ x)) fun i : Fin 1 ↦ mfderiv IM IM φ x (![v 0] i)) =
      ![Δ (φ x), mfderiv IM IM φ x (v 0)] := by ext i; fin_cases i <;> rfl
  have heq2 : Matrix.vecCons (Δ x) ![v 0] = ![Δ x, v 0] := by ext i; fin_cases i <;> rfl
  rw [hsmul, hvec] at hsigx
  rw [heq, heq2, hsigx, smul_eq_mul]; ring

end ExactAndLiouville

section SmulDiffeoBasic

variable {S_grp : Type*} [Group S_grp]
  {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S]
  [MulAction S_grp S] [ContMDiffConstSMul IM ∞ S_grp S]

private theorem mdifferentiableAt_const_smul (s : S_grp) (x : S) :
    MDifferentiableAt IM IM (fun y : S ↦ s • y) x :=
  ((contMDiff_const_smul (I := IM) (n := ∞) s) x).mdifferentiableAt (by simp)

/-- Applying `mfderiv (s • ·)` after `mfderiv (s⁻¹ • ·)` at `s • x` is the identity, generalized
to an arbitrary point `z` with `h : s • x = z`. -/
private theorem mfderiv_smul_comp_inv_smul {s : S_grp} {x z : S} (h : s • x = z)
    (w : TangentSpace IM z) :
    mfderiv IM IM (fun y : S ↦ s • y) x (mfderiv IM IM (fun y : S ↦ s⁻¹ • y) z w) = w := by
  subst h
  have hx : s⁻¹ • (s • x) = x := inv_smul_smul s x
  have hcomp := mfderiv_comp_apply (s • x)
    (mdifferentiableAt_const_smul s (s⁻¹ • (s • x)))
    (mdifferentiableAt_const_smul s⁻¹ (s • x)) w
  have hid : (fun y : S ↦ s • y) ∘ (fun y : S ↦ s⁻¹ • y) = id := by
    funext y; simp
  rw [hid, mfderiv_id, ContinuousLinearMap.id_apply] at hcomp
  exact Eq.ndrec (motive := fun y ↦
    mfderiv IM IM (fun u : S ↦ s • u) y
      (mfderiv IM IM (fun u : S ↦ s⁻¹ • u) (s • x) w) = w) hcomp.symm hx

/-- Surjectivity of the differential of a smooth group action map `y ↦ s • y`. -/
theorem surjective_mfderiv_const_smul (s : S_grp) (x : S) :
    Surjective (mfderiv IM IM (fun y : S ↦ s • y) x) := fun w ↦
  ⟨mfderiv IM IM (fun y : S ↦ s⁻¹ • y) (s • x) w, mfderiv_smul_comp_inv_smul rfl w⟩

/-- Injectivity of the differential of a smooth group action map `y ↦ s • y`. -/
theorem injective_mfderiv_const_smul (s : S_grp) (x : S) :
    Injective (mfderiv IM IM (fun y : S ↦ s • y) x) := by
  have hc : ∀ u : TangentSpace IM x,
      mfderiv IM IM (fun y : S ↦ s⁻¹ • y) (s • x) (mfderiv IM IM (fun y : S ↦ s • y) x u) = u :=
    fun u ↦ by
      have h := mfderiv_comp_apply x (mdifferentiableAt_const_smul s⁻¹ (s • x))
        (mdifferentiableAt_const_smul s x) u
      have hid : (fun y : S ↦ s⁻¹ • y) ∘ (fun y : S ↦ s • y) = id := by funext y; simp
      rw [hid, mfderiv_id, ContinuousLinearMap.id_apply] at h; exact h.symm
  intro u₁ u₂ hu
  rw [← hc u₁, ← hc u₂, hu]

end SmulDiffeoBasic

section SymplecticVsPoisson

variable {S_grp : Type*} [Group S_grp]
  {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S]
  [IsManifold IM ∞ S] [MulAction S_grp S] [ContMDiffConstSMul IM ∞ S_grp S]

/-- Under a diffeomorphism `φ_s : x ↦ s • x` that scales a nondegenerate two-form `sig` by `c`
(`φ_s^* sig = c • sig`), Hamiltonian vector fields transform by
`d(φ_s)_x (X_{G ∘ φ_s}^sig (x)) = c • X_G^sig (s • x)`. -/
theorem mfderiv_smul_hamiltonianVectorField_comp
    (sig : SmoothTwoForm IM S) (hsig_nd : sig.IsNondegenerate)
    (s : S_grp) (c : ℝ)
    (hsig_scale : SmoothForm.mpullback (fun x : S ↦ s • x) (contMDiff_const_smul s) sig = c • sig)
    (G : C^∞⟮IM, S; ℝ⟯) (x : S) :
    mfderiv IM IM (fun y : S ↦ s • y) x (sig.hamiltonianVectorField (G.comp (smulMap s)) x) =
      c • sig.hamiltonianVectorField G (s • x) := by
  refine (hsig_nd.isInvertible_flat (s • x)).injective (ContinuousLinearMap.ext fun w ↦ ?_)
  obtain ⟨v, rfl⟩ := surjective_mfderiv_const_smul (IM := IM) s x w
  rw [map_smul, smul_apply, smul_eq_mul, SmoothTwoForm.flat_apply,
    SmoothTwoForm.flat_apply, hsig_nd.eval₂_hamiltonianVectorField]
  have hpull := congrArg (fun η : SmoothTwoForm IM S ↦
    η.1 x ![sig.hamiltonianVectorField (G.comp (smulMap s)) x, v]) hsig_scale
  rw [SmoothForm.mpullback_apply] at hpull
  have hsmul : (c • sig).1 x ![sig.hamiltonianVectorField (G.comp (smulMap s)) x, v] =
      c * sig.1 x ![sig.hamiltonianVectorField (G.comp (smulMap s)) x, v] := rfl
  rw [hsmul] at hpull
  have hvec : (fun i : Fin 2 ↦
      mfderiv IM IM (fun y : S ↦ s • y) x
        (![sig.hamiltonianVectorField (G.comp (smulMap s)) x, v] i)) =
      ![mfderiv IM IM (fun y : S ↦ s • y) x
        (sig.hamiltonianVectorField (G.comp (smulMap s)) x),
        mfderiv IM IM (fun y : S ↦ s • y) x v] := by
    ext i; fin_cases i <;> rfl
  rw [hvec] at hpull
  rw [SmoothBundleForm.eval₂_apply, hpull]
  have heval : sig.1 x ![sig.hamiltonianVectorField (G.comp (smulMap s)) x, v] =
      mvfderiv IM (G.comp (smulMap s)) x v := by
    rw [← SmoothBundleForm.eval₂_apply]
    exact hsig_nd.eval₂_hamiltonianVectorField (f := G.comp (smulMap s)) x v
  rw [heval]
  have hchain := mvfderiv_comp_apply x
    (G.contMDiff.mdifferentiableAt (by simp))
    (mdifferentiableAt_const_smul s x) v
  have hGcomp : ⇑(G.comp (smulMap s)) = ⇑G ∘ (fun y : S ↦ s • y) := by
    funext y; simp
  rw [hGcomp, hchain]

/-- **Equivalence of symplectic form scaling `φ_s^* sig = χ(s) • sig` and Poisson bracket scaling**:
for a symplectic form `sig` on a Hausdorff manifold `S`, `φ_s^* sig = χ(s) • sig` holds for all
`s ∈ S_grp` if and only if the symplectic Poisson bracket `symplecticPoissonBracket sig` is
`χ`-homogeneous. -/
theorem mpullback_symplectic_eq_smul_iff_isHomogeneousPoissonBracket
    {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
    {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S_grp] [ChartedSpace HS S_grp]
    [T2Space S]
    (χ : SmoothRealCharacter IS S_grp)
    (sig : SmoothTwoForm IM S) (hsig : sig.IsSymplectic) :
    (∀ s : S_grp, SmoothForm.mpullback (fun x : S ↦ s • x) (contMDiff_const_smul s) sig =
      χ.eval s • sig) ↔
      IsHomogeneousPoissonBracket χ
        (SmoothTwoForm.symplecticPoissonBracket sig hsig.isNondegenerate) := by
  constructor
  · intro hscale
    rw [isHomogeneousPoissonBracket_iff]
    refine ⟨SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket sig hsig.isClosed
      hsig.isNondegenerate, fun s F G ↦ ContMDiffMap.ext fun x ↦ ?_⟩
    simp only [SmoothTwoForm.symplecticPoissonBracket_apply,
      hsig.isNondegenerate.poissonBracket_eq_mvfderiv,
      ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, ContMDiffMap.comp_apply, smulMap_apply]
    have hchain := mvfderiv_comp_apply x (F.contMDiff.mdifferentiableAt (by simp))
      (mdifferentiableAt_const_smul s x)
      (sig.hamiltonianVectorField (G.comp (smulMap s)) x)
    have hFcomp : ⇑(F.comp (smulMap s)) = ⇑F ∘ (fun y : S ↦ s • y) := by funext y; simp
    rw [hFcomp, hchain,
      mfderiv_smul_hamiltonianVectorField_comp sig hsig.isNondegenerate s (χ.eval s) (hscale s) G x,
      map_smul, smul_eq_mul]
  · intro hHom s
    apply Subtype.ext
    funext x
    ext v
    obtain ⟨F, -, hF⟩ := exists_contMDiffMap_mvfderiv_eq (I := IM) (s • x) (0 : ℝ)
      (sig.flat (s • x) (mfderiv IM IM (fun y : S ↦ s • y) x (v 0)))
    obtain ⟨G, -, hG⟩ := exists_contMDiffMap_mvfderiv_eq (I := IM) (s • x) (0 : ℝ)
      (sig.flat (s • x) (mfderiv IM IM (fun y : S ↦ s • y) x (v 1)))
    have hXF : sig.hamiltonianVectorField F (s • x) =
        mfderiv IM IM (fun y : S ↦ s • y) x (v 0) := by
      apply (hsig.isNondegenerate.isInvertible_flat (s • x)).injective
      rw [hsig.isNondegenerate.flat_hamiltonianVectorField, hF]
    have hXG : sig.hamiltonianVectorField G (s • x) =
        mfderiv IM IM (fun y : S ↦ s • y) x (v 1) := by
      apply (hsig.isNondegenerate.isInvertible_flat (s • x)).injective
      rw [hsig.isNondegenerate.flat_hamiltonianVectorField, hG]
    have hXcomp : ∀ H : C^∞⟮IM, S; ℝ⟯,
        mfderiv IM IM (fun y : S ↦ s • y) x (sig.hamiltonianVectorField (H.comp (smulMap s)) x) =
          χ.eval s • sig.hamiltonianVectorField H (s • x) := fun H ↦ by
      apply tangentToPointDerivation_injective (s • x)
      ext (K : C^∞⟮IM, S; ℝ⟯)
      rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply]
      have hchain := mvfderiv_comp_apply x (K.contMDiff.mdifferentiableAt (by simp))
        (mdifferentiableAt_const_smul s x)
        (sig.hamiltonianVectorField (H.comp (smulMap s)) x)
      have hKcomp : ⇑(K.comp (smulMap s)) = ⇑K ∘ (fun y : S ↦ s • y) := by funext y; simp
      rw [← hchain, ← hKcomp,
        ← hsig.isNondegenerate.poissonBracket_eq_mvfderiv, map_smul, smul_eq_mul,
        ← hsig.isNondegenerate.poissonBracket_eq_mvfderiv]
      have hbr := congrArg (fun f : C^∞⟮IM, S; ℝ⟯ ↦ f x) (hHom.bracket_comp_smulMap s K H)
      simpa only [SmoothTwoForm.symplecticPoissonBracket_apply, ContMDiffMap.coe_smul,
        Pi.smul_apply, smul_eq_mul, ContMDiffMap.comp_apply, smulMap_apply] using hbr
    have hv0 : sig.hamiltonianVectorField (F.comp (smulMap s)) x = χ.eval s • v 0 := by
      apply injective_mfderiv_const_smul (IM := IM) s x
      rw [hXcomp F, map_smul, hXF]
    have hv1 : sig.hamiltonianVectorField (G.comp (smulMap s)) x = χ.eval s • v 1 := by
      apply injective_mfderiv_const_smul (IM := IM) s x
      rw [hXcomp G, map_smul, hXG]
    have hbr := congrArg (fun f : C^∞⟮IM, S; ℝ⟯ ↦ f x) (hHom.bracket_comp_smulMap s F G)
    simp only [SmoothTwoForm.symplecticPoissonBracket_apply, SmoothTwoForm.poissonBracket_def,
      ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      ContMDiffMap.comp_apply, smulMap_apply] at hbr
    rw [hv0, hv1, hXF, hXG, SmoothBundleForm.eval₂_smul_left, SmoothBundleForm.eval₂_smul_right,
      SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply] at hbr
    simp only [smul_eq_mul] at hbr
    have hcancel := mul_left_cancel₀ (χ.eval_ne_zero s) hbr
    rw [SmoothForm.mpullback_apply]
    have hv_eq : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    have hfv_eq : (fun i : Fin 2 ↦ mfderiv IM IM (fun y : S ↦ s • y) x (v i)) =
        ![mfderiv IM IM (fun y : S ↦ s • y) x (v 0),
          mfderiv IM IM (fun y : S ↦ s • y) x (v 1)] := by
      ext i; fin_cases i <;> rfl
    have hsmul_rhs : (χ.eval s • sig).1 x v = χ.eval s * sig.1 x ![v 0, v 1] := by
      conv_lhs => rw [hv_eq]
      rfl
    rw [hfv_eq, hsmul_rhs, hcancel]

end SymplecticVsPoisson

section ProjectedDistribution

variable {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} {S_grp : Type*} [TopologicalSpace S_grp]
  [ChartedSpace HS S_grp] [Group S_grp]
  {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S]
  {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C]
  [MulAction S_grp S] [ContMDiffConstSMul IM ∞ S_grp S]

/-- **Projectable kernel distribution** `𝒟_c = d p_S (ker λ_x)` on `C = S / S_grp` induced by a
rough 1-form `λ` on `S` whose kernel is `S_grp`-invariant. -/
def projectedKerDistribution
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (lam : RoughForm IM S ℝ 1) (c : C) : Submodule ℝ (TangentSpace IC c) :=
  Submodule.map (mfderiv IM IC q_S.proj (q_S.localSection c c)).toLinearMap
    (lam.ker (q_S.localSection c c))

omit [ContMDiffConstSMul IM ∞ S_grp S] in
theorem projectedKerDistribution_def
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (lam : RoughForm IM S ℝ 1) (c : C) :
    projectedKerDistribution q_S lam c =
      Submodule.map (mfderiv IM IC q_S.proj (q_S.localSection c c)).toLinearMap
        (lam.ker (q_S.localSection c c)) := by
  rfl

/-- Independence of `projectedKerDistribution` from the choice of point in the fiber:
whenever `λ` rescales by `χ(s) ≠ 0` under `s • ·` (`φ_s^* λ = χ(s) • λ`), for every `x ∈ S`,
`projectedKerDistribution q_S lam (q_S.proj x)` equals
`Submodule.map (mfderiv q_S.proj x) (ker λ_x)`. -/
theorem projectedKerDistribution_proj_eq
    (q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (χ : SmoothRealCharacter IS S_grp)
    (lam : RoughForm IM S ℝ 1)
    (hlam : ∀ s : S_grp, TauCeti.mpullback IM IM (fun y : S ↦ s • y) lam = χ.eval s • lam)
    (x : S) :
    projectedKerDistribution q_S lam (q_S.proj x) =
      Submodule.map (mfderiv IM IC q_S.proj x).toLinearMap (lam.ker x) := by
  suffices hgen : ∀ (s : S_grp) (x₀ y : S), s • x₀ = y →
      (Submodule.map (mfderiv IM IC q_S.proj x₀).toLinearMap (lam.ker x₀) :
        Submodule ℝ EC) =
      (Submodule.map (mfderiv IM IC q_S.proj y).toLinearMap (lam.ker y) :
        Submodule ℝ EC) by
    exact hgen (q_S.localCoord (q_S.proj x) x)
      (q_S.localSection (q_S.proj x) (q_S.proj x)) x
      (q_S.localCoord_smul_localSection (q_S.proj x) (q_S.mem_trivOpen_self (q_S.proj x)))
  rintro s x₀ _ rfl
  have hproj_comp : q_S.proj ∘ (fun y : S ↦ s • y) = q_S.proj :=
    funext fun y ↦ q_S.proj_smul s y
  have hchain_apply : ∀ v : TangentSpace IM x₀,
      (mfderiv IM IC q_S.proj x₀ v : EC) =
        (mfderiv IM IC q_S.proj (s • x₀) (mfderiv IM IM (fun y : S ↦ s • y) x₀ v) : EC) :=
    fun v ↦ by
      have hc1 := mfderiv_comp_apply x₀
        ((q_S.contMDiff_proj (s • x₀)).mdifferentiableAt (by simp))
        (mdifferentiableAt_const_smul s x₀) v
      rw [hproj_comp] at hc1; exact hc1
  have hpull : ∀ v : TangentSpace IM x₀,
      lam (s • x₀) ![mfderiv IM IM (fun y : S ↦ s • y) x₀ v] = χ.eval s * lam x₀ ![v] := fun v ↦ by
    have hp := congrArg (fun η : RoughForm IM S ℝ 1 ↦ η x₀ ![v]) (hlam s)
    simp only [TauCeti.mpullback_apply, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul] at hp
    have hvec : (fun i : Fin 1 ↦ mfderiv IM IM (fun y : S ↦ s • y) x₀ (![v] i)) =
        ![mfderiv IM IM (fun y : S ↦ s • y) x₀ v] := by ext i; fin_cases i; rfl
    rwa [hvec] at hp
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨mfderiv IM IM (fun y : S ↦ s • y) x₀ v, ?_, (hchain_apply v).symm⟩
    exact RoughForm.mem_ker.mpr (by rw [hpull v, RoughForm.mem_ker.mp hv, mul_zero])
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨v, rfl⟩ := surjective_mfderiv_const_smul (IM := IM) s x₀ w
    refine ⟨v, ?_, hchain_apply v⟩
    have h0 := (hpull v).symm.trans (RoughForm.mem_ker.mp hw)
    exact RoughForm.mem_ker.mpr ((mul_eq_zero.mp h0).resolve_left (χ.eval_ne_zero s))

end ProjectedDistribution

section SymplecticScalingActionDef

variable {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} {S_grp : Type*} [TopologicalSpace S_grp]
  [ChartedSpace HS S_grp] [Group S_grp]
  {EM HM S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace S] [ChartedSpace HM S]
  [IsManifold IM ∞ S] [T2Space S]
  {EC HC C : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C]
  [MulAction S_grp S] [ContMDiffConstSMul IM ∞ S_grp S]

/-- **Scaling symmetry of a symplectic Hamiltonian system**: a smooth principal quotient
`q_S : S → C` with character `χ : S_grp →* ℝˣ` is a scaling symmetry of `(S, sig, H)` when `sig`
is symplectic, `φ_s^* sig = χ(s) • sig` for all `s ∈ S_grp`, and `H` is `χ`-homogeneous of
degree `1`. -/
structure IsSymplecticScalingAction
    (_q_S : SmoothPrincipalQuotient IS S_grp IM S IC C)
    (χ : SmoothRealCharacter IS S_grp)
    (sig : SmoothTwoForm IM S)
    (H : C^∞⟮IM, S; ℝ⟯) : Prop where
  /-- `sig` is a symplectic two-form on `S`. -/
  isSymplectic : sig.IsSymplectic
  /-- Symplectic scaling law `φ_s^* sig = χ(s) • sig`. -/
  mpullback_symplectic : ∀ s : S_grp,
    SmoothForm.mpullback (fun x : S ↦ s • x) (contMDiff_const_smul s) sig = χ.eval s • sig
  /-- Homogeneity `H(s • x) = χ(s) * H(x)` of the Hamiltonian. -/
  hamiltonian_mem : H ∈ SmoothPrincipalQuotient.homogeneousFunctions (IP := IM) (P := S) χ

namespace IsSymplecticScalingAction

/-- Every `IsSymplecticScalingAction` canonically induces an `IsPoissonScalingAction` on
`(S, symplecticPoissonBracket sig, H)`. -/
theorem isPoissonScalingAction
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {χ : SmoothRealCharacter IS S_grp}
    {sig : SmoothTwoForm IM S}
    {H : C^∞⟮IM, S; ℝ⟯}
    (hSymp : IsSymplecticScalingAction q_S χ sig H) :
    IsPoissonScalingAction q_S χ
      (SmoothTwoForm.symplecticPoissonBracket sig hSymp.isSymplectic.isNondegenerate) H where
  isHomogeneousBracket :=
    (mpullback_symplectic_eq_smul_iff_isHomogeneousPoissonBracket χ sig hSymp.isSymplectic).mp
      hSymp.mpullback_symplectic
  hamiltonian_mem := hSymp.hamiltonian_mem

omit [FiniteDimensional ℝ EM] [T2Space S] in
/-- **Liouville generator for an `ℝˣ` symplectic scaling action**: `L_Δ sig = sig` for
`Δ = fundamentalVectorField IM unitsLieOne`. -/
theorem isLiouvilleVectorField_units [IM.Boundaryless]
    [MulAction ℝˣ S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ ℝˣ S] [ContMDiffConstSMul IM ∞ ℝˣ S]
    {q_S : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ IM S IC C}
    {sig : SmoothTwoForm IM S} {H : C^∞⟮IM, S; ℝ⟯}
    (hSymp : IsSymplecticScalingAction q_S unitsRealCharacter sig H) :
    IsLiouvilleVectorField sig.1 (fundamentalVectorField IM unitsLieOne) :=
  Papers.arxiv_2307_04177.isLiouvilleVectorField_units sig hSymp.mpullback_symplectic

omit [FiniteDimensional ℝ EM] [T2Space S] in
/-- **Liouville generator for a `PosRealGroup` symplectic scaling action**: `L_Δ sig = sig` for
`Δ = fundamentalVectorField IM posLieOne`. -/
theorem isLiouvilleVectorField_pos [IM.Boundaryless]
    [MulAction PosRealGroup S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ PosRealGroup S]
    [ContMDiffConstSMul IM ∞ PosRealGroup S]
    {q_S : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) PosRealGroup IM S IC C}
    {sig : SmoothTwoForm IM S} {H : C^∞⟮IM, S; ℝ⟯}
    (hSymp : IsSymplecticScalingAction q_S posRealCharacter sig H) :
    IsLiouvilleVectorField sig.1 (fundamentalVectorField IM posLieOne) :=
  Papers.arxiv_2307_04177.isLiouvilleVectorField_pos sig hSymp.mpullback_symplectic

omit [FiniteDimensional ℝ EM] [T2Space S] in
/-- **Exactness `sig = -dλ` for an `ℝˣ` symplectic scaling action**, with
`λ = -ι_Δ sig` and `Δ = fundamentalVectorField IM unitsLieOne`. -/
theorem symplecticForm_eq_neg_mextDeriv_neg_interior_units [IM.Boundaryless]
    [MulAction ℝˣ S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ ℝˣ S] [ContMDiffConstSMul IM ∞ ℝˣ S]
    {q_S : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) ℝˣ IM S IC C}
    {sig : SmoothTwoForm IM S} {H : C^∞⟮IM, S; ℝ⟯}
    (hSymp : IsSymplecticScalingAction q_S unitsRealCharacter sig H) :
    sig.1 = -mextDeriv (-RoughForm.interior (fundamentalVectorField IM unitsLieOne) sig.1) :=
  symplecticForm_eq_neg_mextDeriv_neg_interior sig hSymp.isSymplectic.isClosed
    ((TauCeti.contMDiff_fundamentalVectorField (m := ∞) (n := ∞) (by simp)
      unitsLieOne).mdifferentiable (by simp))
    hSymp.isLiouvilleVectorField_units

omit [FiniteDimensional ℝ EM] [T2Space S] in
/-- **Exactness `sig = -dλ` for a `PosRealGroup` symplectic scaling action**, with
`λ = -ι_Δ sig` and `Δ = fundamentalVectorField IM posLieOne`. -/
theorem symplecticForm_eq_neg_mextDeriv_neg_interior_pos [IM.Boundaryless]
    [MulAction PosRealGroup S] [ContMDiffSMul 𝓘(ℝ, ℝ) IM ∞ PosRealGroup S]
    [ContMDiffConstSMul IM ∞ PosRealGroup S]
    {q_S : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) PosRealGroup IM S IC C}
    {sig : SmoothTwoForm IM S} {H : C^∞⟮IM, S; ℝ⟯}
    (hSymp : IsSymplecticScalingAction q_S posRealCharacter sig H) :
    sig.1 = -mextDeriv (-RoughForm.interior (fundamentalVectorField IM posLieOne) sig.1) :=
  symplecticForm_eq_neg_mextDeriv_neg_interior sig hSymp.isSymplectic.isClosed
    ((TauCeti.contMDiff_fundamentalVectorField (m := ∞) (n := ∞) (by simp)
      posLieOne).mdifferentiable (by simp))
    hSymp.isLiouvilleVectorField_pos

/-- **Projection of symplectic Hamiltonian dynamics to the contact Kirillov symbol**: the
symplectic Hamiltonian vector field `sig.hamiltonianVectorField H` is `q_S.proj`-projectable and
projects onto the Kirillov symbol vector field `X_{h_H}` on `C`. -/
theorem mfderiv_proj_hamiltonianVectorField
    [BoundarylessManifold IM S] [LieGroup IS ∞ S_grp] [FiniteDimensional ℝ EC]
    [IsManifold IC ∞ C] [T2Space C] [BoundarylessManifold IC C]
    {q_S : SmoothPrincipalQuotient IS S_grp IM S IC C}
    {χ : SmoothRealCharacter IS S_grp}
    {sig : SmoothTwoForm IM S}
    {H : C^∞⟮IM, S; ℝ⟯}
    (hSymp : IsSymplecticScalingAction q_S χ sig H) (x : S) :
    mfderiv IM IC q_S.proj x (sig.hamiltonianVectorField H x) =
      hSymp.isPoissonScalingAction.isKirillovBracket_paperKirillovBracket.symbolVectorField
        hSymp.isPoissonScalingAction.reducedSection (q_S.proj x) := by
  rw [← poissonHamiltonianRight_symplecticPoissonBracket sig hSymp.isSymplectic.isClosed
    hSymp.isSymplectic.isNondegenerate H x]
  exact hSymp.isPoissonScalingAction.mfderiv_proj_systemHamiltonian x

end IsSymplecticScalingAction

end SymplecticScalingActionDef

end SymplecticScaling

end Papers.arxiv_2307_04177
