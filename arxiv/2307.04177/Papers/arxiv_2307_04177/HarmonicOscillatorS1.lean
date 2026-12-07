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

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Papers.arxiv_2307_04177.HarmonicOscillatorReduction

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.Circle
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Symplectic.Liouville.Radial
import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Symplectic.StandardCompatible

/-!
# The 2D Harmonic Oscillator on Genuine `Circle` (`S¹`) Manifolds

Global `S¹` (`Circle`) phase space, symplectic form, symmetries, and double quotient diagram for
the 2D harmonic oscillator in Bravetti, Grillo, Marrero, and Padrón (`arXiv:2307.04177v3`), under
standard Lean axioms, complementing `HarmonicOscillator.lean` and
`HarmonicOscillatorReduction.lean`:

1. **Global `Circle` manifolds and covering maps**: `HO4S1`, `HOPS1`, `HOCS1`, `HOKS1`, with
   surjective smooth local diffeomorphisms `ho4Cover`, `hoPCover`, `hoCCover`, `hoKCover`.
2. **Symplectic structure and Hamiltonian (Example 3.2)**: `polarMapS1`, `hoSymplecticFormS1`,
   Poisson bracket (Eq. (13)), `hoHamiltonianS1`, `circle_div_re`, and `circle_div_im`.
3. **Symmetries and double quotient (Examples 4.4, 5.5, Theorem 6.1)**: `Circle` and
   `PosRealGroup` actions, `hoStdQuotientS1`, `hoScaleQuotientS1`, `hoScaleQuotientPS1`,
   `hoStdQuotientCS1`, `hoSymplecticScalingActionS1`, `hoCompatibleSymmetriesS1`, and
   `hoDoubleQuotientS1`.

Contact reduction, Jacobi brackets, and Section 7.2 reconstruction on `HO4S1` and `HOCS1` are
developed in `HarmonicOscillatorS1Reduction.lean`.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Function Kirillov Manifold Set TauCeti VectorField
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2307_04177

attribute [local instance] ContMDiffMul.boundarylessManifold finrank_real_complex_fact'

private lemma cmd_md {E H M E' H' M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] {f : M → M'} (hf : ContMDiff I J ∞ f) (x : M) :
    MDifferentiableAt I J f x :=
  (hf.mdifferentiable (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)) x

/-! ### 1. Genuine `Circle` manifolds, tangent frame, and covering maps -/

/-- Model with corners for `HO4S1 = ℝ⁺ × S¹ × ℝ⁺ × S¹`. -/
abbrev IHO4S1 := 𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓘(ℝ, ℝ).prod (𝓡 1)))
/-- Global polar phase space `Q = ℝ⁺ × S¹ × ℝ⁺ × S¹`. -/
abbrev HO4S1 := PosRealGroup × Circle × PosRealGroup × Circle
/-- Model with corners for `HOPS1 = ℝ⁺ × ℝ⁺ × S¹`. -/
abbrev IHOPS1 := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 1))
/-- Standard-reduced Poisson manifold `P = ℝ⁺ × ℝ⁺ × S¹`. -/
abbrev HOPS1 := PosRealGroup × PosRealGroup × Circle
/-- Model with corners for `HOCS1 = ℝ⁺ × S¹ × S¹`. -/
abbrev IHOCS1 := 𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))
/-- Scaling-reduced contact manifold `C = ℝ⁺ × S¹ × S¹`. -/
abbrev HOCS1 := PosRealGroup × Circle × Circle
/-- Model with corners for `HOKS1 = ℝ⁺ × S¹`. -/
abbrev IHOKS1 := 𝓘(ℝ, ℝ).prod (𝓡 1)
/-- Twice-reduced Kirillov manifold `K = ℝ⁺ × S¹`. -/
abbrev HOKS1 := PosRealGroup × Circle

/-- Canonical unit tangent generator `∂_θ` at `z ∈ Circle`, pushed forward from `Circle.exp`. -/
def circleBasis (z : Circle) : TangentSpace (𝓡 1) z :=
  mfderiv (𝓡 1) (𝓡 1) (fun w : Circle ↦ z * w) 1 (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ))

private def circleCoe (z : Circle) : ℂ := z
private lemma contMDiff_circleLeftMul (z : Circle) :
    ContMDiff (𝓡 1) (𝓡 1) ∞ (fun w : Circle ↦ z * w) := contMDiff_const.mul contMDiff_id
private lemma contMDiff_circleInv : ContMDiff (𝓡 1) (𝓡 1) ∞ (Inv.inv : Circle → Circle) :=
  contMDiff_inv (I := 𝓡 1) (n := ∞)
private lemma contMDiff_circleCoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ circleCoe := contMDiff_coe_sphere

/-- Derivative of `Circle.exp` at `t` applied to `1` equals `circleBasis (Circle.exp t)`. -/
theorem mfderiv_circleExp_one (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ) = circleBasis (Circle.exp t) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ ↦ t + s) := contMDiff_const.add contMDiff_id
  let e0 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
  have hcL := ContinuousLinearMap.ext_iff.mp
    (mfderiv_comp (0 : ℝ) (cmd_md contMDiff_circleExp (t + 0)) (cmd_md h1 0)) e0
  have hid : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ t + s) 0 e0 =
      ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (t + 0)) := by
    rw [mfderiv_eq_fderiv, fderiv_const_add, fderiv_fun_id]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_symm_apply]; rfl
  have hadd : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (t + 0)
        ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (t + 0)) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t) := by
    have hcongr : ∀ a b : ℝ, a = b →
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp a ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) a) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp b ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) b) := by
      rintro a _ rfl; rfl
    exact hcongr (t + 0) t (add_zero t)
  have hL : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ ↦ Circle.exp (t + s)) 0 e0 =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t) := by
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Circle.exp ∘ fun s : ℝ ↦ t + s) 0 e0 = _
    rw [hcL, ContinuousLinearMap.comp_apply, hid, hadd]
  have hcR := ContinuousLinearMap.ext_iff.mp (mfderiv_comp (0 : ℝ)
    (cmd_md (contMDiff_circleLeftMul (Circle.exp t)) (Circle.exp 0))
    (cmd_md contMDiff_circleExp 0)) e0
  have hR : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ ↦ Circle.exp t * Circle.exp s) 0 e0 =
      circleBasis (Circle.exp t) := by
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 1) ((fun w : Circle ↦ Circle.exp t * w) ∘ Circle.exp) 0 e0 = _
    rw [hcR, ContinuousLinearMap.comp_apply]
    have hexp : Circle.exp 0 = (1 : Circle) := Circle.exp_zero
    rw [hexp]; rfl
  change _ = circleBasis (Circle.exp t)
  rw [← hL, ← hR, show (fun s : ℝ ↦ Circle.exp (t + s)) = fun s ↦ Circle.exp t * Circle.exp s
    from funext (Circle.exp_add t)]
  rfl

/-- Ambient `ℂ`-derivative of `circleBasis z` is `i * z`. -/
theorem mvfderiv_coe_circleBasis (z : Circle) :
    mvfderiv (𝓡 1) (fun w : Circle ↦ (w : ℂ)) z (circleBasis z) = Complex.I * (z : ℂ) := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z; rw [← mfderiv_circleExp_one t]
  have hc := mvfderiv_comp_apply t (cmd_md contMDiff_circleCoe (Circle.exp t))
    (cmd_md contMDiff_circleExp t) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t)
  refine hc.symm.trans ((TauCeti.mvfderiv_eq_fderiv_apply
    (fun s : ℝ ↦ ((Circle.exp s : Circle) : ℂ)) t (1 : ℝ)).trans ?_)
  rw [(TauCeti.hasDerivAt_coe_circleExp t).hasFDerivAt.fderiv]
  refine (ContinuousLinearMap.toSpanSingleton_apply ℝ _ 1).trans ?_
  simp

/-- Linear coordinate functional on `TangentSpace (𝓡 1) z` dual to `circleBasis z`. -/
def circleCoordL (z : Circle) : TangentSpace (𝓡 1) z →L[ℝ] ℝ :=
  (innerSL ℝ (Complex.I * (z : ℂ))).comp (mvfderiv (𝓡 1) circleCoe z)
/-- Coordinate of `v ∈ TangentSpace (𝓡 1) z` along `circleBasis z`. -/
def circleCoord (z : Circle) (v : TangentSpace (𝓡 1) z) : ℝ := circleCoordL z v
@[simp] theorem circleCoord_zero (z : Circle) : circleCoord z 0 = 0 := map_zero _
@[simp] theorem circleCoord_add (z : Circle) (v w : TangentSpace (𝓡 1) z) :
    circleCoord z (v + w) = circleCoord z v + circleCoord z w := (circleCoordL z).map_add v w
@[simp] theorem circleCoord_sub (z : Circle) (v w : TangentSpace (𝓡 1) z) :
    circleCoord z (v - w) = circleCoord z v - circleCoord z w := (circleCoordL z).map_sub v w
@[simp] theorem circleCoord_neg (z : Circle) (v : TangentSpace (𝓡 1) z) :
    circleCoord z (-v) = -circleCoord z v := (circleCoordL z).map_neg v
@[simp] theorem circleCoord_smul (z : Circle) (c : ℝ) (v : TangentSpace (𝓡 1) z) :
    circleCoord z (c • v) = c * circleCoord z v := (circleCoordL z).map_smul c v
@[simp] theorem circleCoord_basis (z : Circle) : circleCoord z (circleBasis z) = 1 := by
  rw [circleCoord, circleCoordL, ContinuousLinearMap.comp_apply,
    show mvfderiv (𝓡 1) circleCoe z (circleBasis z) = Complex.I * (z : ℂ) from
      mvfderiv_coe_circleBasis z, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  simp [Circle.norm_coe]
/-- `circleBasis z` is nonzero for every `z ∈ Circle`. -/
theorem circleBasis_ne_zero (z : Circle) : circleBasis z ≠ 0 := fun h ↦ by
  have h1 := circleCoord_basis z; rw [h, circleCoord_zero] at h1; exact zero_ne_one h1
/-- Expansion of a tangent vector to `Circle` in terms of `circleBasis z`. -/
theorem eq_circleCoord_smul_basis (z : Circle) (v : TangentSpace (𝓡 1) z) :
    v = circleCoord z v • circleBasis z := by
  have hfin : Module.finrank ℝ (TangentSpace (𝓡 1) z) = 1 := finrank_euclideanSpace_fin
  have hspan : Submodule.span ℝ {circleBasis z} = ⊤ := Submodule.eq_top_of_finrank_eq
    ((finrank_span_singleton (circleBasis_ne_zero z)).trans hfin.symm)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : v ∈ _); simp
/-- Derivative of `Circle.exp` at `t` applied to `a : ℝ`. -/
theorem mfderiv_circleExp (t a : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t a = a • circleBasis (Circle.exp t) := by
  let e1 : TangentSpace 𝓘(ℝ, ℝ) t := (1 : ℝ)
  have ha : (a : TangentSpace 𝓘(ℝ, ℝ) t) = a • e1 := by change a = a * 1; ring
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (a : TangentSpace 𝓘(ℝ, ℝ) t) = _
  conv_lhs => rw [ha, map_smul, mfderiv_circleExp_one t]

private lemma circleCoord_eq_of_mvfderiv_coe {z : Circle} {v : TangentSpace (𝓡 1) z} {c : ℝ}
    (hv : mvfderiv (𝓡 1) circleCoe z v = c • (Complex.I * (z : ℂ))) : circleCoord z v = c := by
  rw [circleCoord, circleCoordL, ContinuousLinearMap.comp_apply, hv, innerSL_apply_apply,
    real_inner_smul_right, real_inner_self_eq_norm_sq]; simp [Circle.norm_coe]

/-- Derivative of left multiplication by `g` on `Circle`. -/
theorem mfderiv_circleLeftMul (g z : Circle) (v : TangentSpace (𝓡 1) z) :
    mfderiv (𝓡 1) (𝓡 1) (fun w : Circle ↦ g * w) z v = circleCoord z v • circleBasis (g * z) := by
  rw [eq_circleCoord_smul_basis (g * z) (mfderiv (𝓡 1) (𝓡 1) (fun w : Circle ↦ g * w) z v)]
  congr 1; refine circleCoord_eq_of_mvfderiv_coe ?_
  have hc := mvfderiv_comp_apply z (cmd_md contMDiff_circleCoe (g * z))
    (cmd_md (contMDiff_circleLeftMul g) z) v
  let mL : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (g : ℂ)
  have hc2 := mvfderiv_comp_apply z (cmd_md mL.contDiff.contMDiff (circleCoe z))
    (cmd_md contMDiff_circleCoe z) v
  rw [← hc, show circleCoe ∘ (fun w : Circle ↦ g * w) = mL ∘ circleCoe from funext fun w ↦ by
    simp [circleCoe, mL, Circle.coe_mul], hc2, mvfderiv_eq_fderiv, mL.fderiv]
  change (g : ℂ) * mvfderiv (𝓡 1) circleCoe z v = _
  conv_lhs => rw [eq_circleCoord_smul_basis z v, map_smul]
  have hb : mvfderiv (𝓡 1) circleCoe z (circleBasis z) = Complex.I * (z : ℂ) :=
    mvfderiv_coe_circleBasis z
  rw [hb]; simp only [Complex.real_smul, Circle.coe_mul]; ring

/-- Derivative of group inversion on `Circle`. -/
theorem mfderiv_circleInv (z : Circle) (v : TangentSpace (𝓡 1) z) :
    mfderiv (𝓡 1) (𝓡 1) Inv.inv z v = -circleCoord z v • circleBasis z⁻¹ := by
  rw [eq_circleCoord_smul_basis z⁻¹ (mfderiv (𝓡 1) (𝓡 1) Inv.inv z v)]
  congr 1; refine circleCoord_eq_of_mvfderiv_coe ?_
  have hc := mvfderiv_comp_apply z (cmd_md contMDiff_circleCoe z⁻¹) (cmd_md contMDiff_circleInv z) v
  have hc2 := mvfderiv_comp_apply z (cmd_md Complex.conjCLE.contDiff.contMDiff (circleCoe z))
    (cmd_md contMDiff_circleCoe z) v
  rw [← hc, show circleCoe ∘ (Inv.inv : Circle → Circle) = Complex.conjCLE ∘ circleCoe from
    funext fun w ↦ by simp only [Function.comp_apply, circleCoe, Circle.coe_inv_eq_conj,
      Complex.conjCLE_apply],
    hc2, mvfderiv_eq_fderiv, Complex.conjCLE.fderiv]
  change (starRingEnd ℂ) (mvfderiv (𝓡 1) circleCoe z v) = _
  conv_lhs => rw [eq_circleCoord_smul_basis z v, map_smul]
  have hb : mvfderiv (𝓡 1) circleCoe z (circleBasis z) = Complex.I * (z : ℂ) :=
    mvfderiv_coe_circleBasis z
  rw [hb]; simp only [Complex.real_smul, Complex.ofReal_neg, Circle.coe_inv_eq_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]; ring

private lemma mvfderiv_prodMk_space' {EM HM M E₁ E₂ : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f : M → E₁} {g : M → E₂} {x : M}
    (hf : MDifferentiableAt IM 𝓘(ℝ, E₁) f x) (hg : MDifferentiableAt IM 𝓘(ℝ, E₂) g x)
    (v : TangentSpace IM x) :
    mvfderiv IM (fun y ↦ (f y, g y)) x v = (mvfderiv IM f x v, mvfderiv IM g x v) := by
  have h1 := mvfderiv_comp_apply x
    (ContinuousLinearMap.fst ℝ E₁ E₂).differentiable.differentiableAt.mdifferentiableAt
    (hf.prodMk_space hg) v
  have h2 := mvfderiv_comp_apply x
    (ContinuousLinearMap.snd ℝ E₁ E₂).differentiable.differentiableAt.mdifferentiableAt
    (hf.prodMk_space hg) v
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv, ← mvfderiv_apply_eq_mfderiv_apply] at h1 h2
  exact Prod.ext h1.symm h2.symm

/-- Derivative of division `(q.1, q.2) ↦ q.1 * q.2⁻¹` on `Circle × Circle`. -/
theorem mfderiv_circleDiv (p : Circle × Circle) (v : TangentSpace ((𝓡 1).prod (𝓡 1)) p) :
    mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 1) (fun q : Circle × Circle ↦ q.1 * q.2⁻¹) p v =
      (circleCoord p.1 v.1 - circleCoord p.2 v.2) • circleBasis (p.1 * p.2⁻¹) := by
  rw [eq_circleCoord_smul_basis (p.1 * p.2⁻¹)
    (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 1) (fun q : Circle × Circle ↦ q.1 * q.2⁻¹) p v)]
  congr 1; refine circleCoord_eq_of_mvfderiv_coe ?_
  have hm : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ (fun q : Circle × Circle ↦ q.1 * q.2⁻¹) :=
    contMDiff_fst.mul (contMDiff_circleInv.comp contMDiff_snd)
  have hc := mvfderiv_comp_apply p (cmd_md contMDiff_circleCoe (p.1 * p.2⁻¹)) (cmd_md hm p) v
  let f1 : Circle × Circle → ℂ := fun q ↦ (q.1 : ℂ)
  let f2 : Circle × Circle → ℂ := fun q ↦ (q.2⁻¹ : ℂ)
  have hf1 : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) f1 p :=
    cmd_md (contMDiff_circleCoe.comp contMDiff_fst) p
  have hf2 : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) f2 p :=
    cmd_md (contMDiff_circleCoe.comp (contMDiff_circleInv.comp contMDiff_snd)) p
  let mulC : ℂ × ℂ → ℂ := fun z ↦ z.1 * z.2
  have hmulC : DifferentiableAt ℝ mulC (f1 p, f2 p) :=
    differentiableAt_fst.mul differentiableAt_snd
  have hmul : mvfderiv ((𝓡 1).prod (𝓡 1)) (f1 * f2) p v =
      f1 p * mvfderiv ((𝓡 1).prod (𝓡 1)) f2 p v +
        f2 p * mvfderiv ((𝓡 1).prod (𝓡 1)) f1 p v := by
    change mvfderiv ((𝓡 1).prod (𝓡 1)) (mulC ∘ fun q ↦ (f1 q, f2 q)) p v = _
    rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt (g := fun q ↦ (f1 q, f2 q)) (x := p)
        hmulC (hf1.prodMk_space hf2) v,
      mvfderiv_prodMk_space' hf1 hf2 v]
    have hf := fderiv_mul (𝕜 := ℝ) (x := (f1 p, f2 p)) differentiableAt_fst differentiableAt_snd
    change fderiv ℝ (Prod.fst * Prod.snd : ℂ × ℂ → ℂ) (f1 p, f2 p) _ = _
    rw [hf]; simp only [add_apply, smul_apply, fderiv_fst, fderiv_snd, smul_eq_mul]; rfl
  rw [← hc, show circleCoe ∘ (fun q : Circle × Circle ↦ q.1 * q.2⁻¹) = f1 * f2 from
    funext fun q ↦ by simp [circleCoe, f1, f2, Circle.coe_mul], hmul]
  have hbCoe : ∀ z : Circle, mvfderiv (𝓡 1) circleCoe z (circleBasis z) = Complex.I * (z : ℂ) :=
    mvfderiv_coe_circleBasis
  have hd1 : mvfderiv ((𝓡 1).prod (𝓡 1)) f1 p v =
      circleCoord p.1 v.1 • (Complex.I * (p.1 : ℂ)) := by
    let v₁ : TangentSpace (𝓡 1) p.1 := v.1
    change mvfderiv ((𝓡 1).prod (𝓡 1)) (circleCoe ∘ Prod.fst) p v =
      circleCoord p.1 v₁ • (Complex.I * (p.1 : ℂ))
    rw [TauCeti.mvfderiv_comp_fst_apply circleCoe p v]
    change mvfderiv (𝓡 1) circleCoe p.1 v₁ = _
    conv_lhs => rw [eq_circleCoord_smul_basis p.1 v₁, map_smul, hbCoe]
  have hd2 : mvfderiv ((𝓡 1).prod (𝓡 1)) f2 p v =
      (-circleCoord p.2 v.2) • (Complex.I * (p.2⁻¹ : ℂ)) := by
    let v₂ : TangentSpace (𝓡 1) p.2 := v.2
    change mvfderiv ((𝓡 1).prod (𝓡 1)) ((circleCoe ∘ Inv.inv) ∘ Prod.snd) p v =
      (-circleCoord p.2 v₂) • (Complex.I * (p.2⁻¹ : ℂ))
    rw [TauCeti.mvfderiv_comp_snd_apply (circleCoe ∘ Inv.inv) p v]
    change mvfderiv (𝓡 1) (circleCoe ∘ Inv.inv) p.2 v₂ = _
    rw [mvfderiv_comp_apply p.2 (cmd_md contMDiff_circleCoe p.2⁻¹) (cmd_md contMDiff_circleInv p.2)
        v₂, mfderiv_circleInv, map_smul, hbCoe]
    simp [Circle.coe_inv]
  rw [hd1, hd2, Complex.real_smul, Complex.real_smul, Complex.real_smul]
  simp only [f1, f2, Circle.coe_mul, Circle.coe_inv, Complex.ofReal_sub, Complex.ofReal_neg]; ring

/-- `Circle.exp : ℝ → Circle` is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_circleExp : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp := by
  refine TauCeti.isLocalDiffeomorph_of_mfderiv_eq contMDiff_circleExp (by simp) fun t ↦ ?_
  let f' : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace (𝓡 1) (Circle.exp t) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t
  let eL : TangentSpace 𝓘(ℝ, ℝ) t ≃ₗ[ℝ] TangentSpace (𝓡 1) (Circle.exp t) :=
    LinearEquiv.ofBijective (f' : TangentSpace 𝓘(ℝ, ℝ) t →ₗ[ℝ] TangentSpace (𝓡 1) (Circle.exp t))
      ⟨TauCeti.injective_mfderiv_circleExp t, TauCeti.surjective_mfderiv_circleExp t⟩
  exact ⟨eL.toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ ↦ rfl⟩

/-- Covering map `HO4 → HO4S1`. -/
def ho4Cover (p : HO4) : HO4S1 := (p.1, Circle.exp p.2.1, p.2.2.1, Circle.exp p.2.2.2)
/-- Covering map `HOP → HOPS1`. -/
def hoPCover (p : HOP) : HOPS1 := (p.1, p.2.1, Circle.exp p.2.2)
/-- Covering map `HOC → HOCS1`. -/
def hoCCover (c : HOC) : HOCS1 := (c.1, Circle.exp c.2.1, Circle.exp c.2.2)
/-- Pointwise evaluation of `hoCCover`. -/
@[simp] theorem hoCCover_apply (c : HOC) :
    hoCCover c = (c.1, Circle.exp c.2.1, Circle.exp c.2.2) := by rfl
/-- Covering map `HOK → HOKS1`. -/
def hoKCover (k : HOK) : HOKS1 := (k.1, Circle.exp k.2)

/-- Surjectivity of `ho4Cover`. -/
theorem surjective_ho4Cover : Function.Surjective ho4Cover := fun ⟨r, θ, r', θ'⟩ ↦ by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective θ; obtain ⟨t', rfl⟩ := Circle.exp_surjective θ'
  exact ⟨(r, t, r', t'), rfl⟩
/-- Surjectivity of `hoPCover`. -/
theorem surjective_hoPCover : Function.Surjective hoPCover := fun ⟨r, r', α⟩ ↦ by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective α; exact ⟨(r, r', a), rfl⟩
/-- Surjectivity of `hoCCover`. -/
theorem surjective_hoCCover : Function.Surjective hoCCover := fun ⟨ρ', θ, θ'⟩ ↦ by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective θ; obtain ⟨t', rfl⟩ := Circle.exp_surjective θ'
  exact ⟨(ρ', t, t'), rfl⟩
/-- Surjectivity of `hoKCover`. -/
theorem surjective_hoKCover : Function.Surjective hoKCover := fun ⟨ρ', σ⟩ ↦ by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective σ; exact ⟨(ρ', s), rfl⟩

private lemma isLocalDiffeomorph_id_posReal :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (id : PosRealGroup → PosRealGroup) :=
  (Diffeomorph.refl 𝓘(ℝ, ℝ) PosRealGroup ∞).isLocalDiffeomorph
/-- `ho4Cover` is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_ho4Cover : IsLocalDiffeomorph IHO4 IHO4S1 ∞ ho4Cover :=
  isLocalDiffeomorph_id_posReal.prodMap (isLocalDiffeomorph_circleExp.prodMap
    (isLocalDiffeomorph_id_posReal.prodMap isLocalDiffeomorph_circleExp))
/-- `hoPCover` is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_hoPCover : IsLocalDiffeomorph IHO3 IHOPS1 ∞ hoPCover :=
  isLocalDiffeomorph_id_posReal.prodMap
    (isLocalDiffeomorph_id_posReal.prodMap isLocalDiffeomorph_circleExp)
/-- `hoCCover` is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_hoCCover : IsLocalDiffeomorph IHO3 IHOCS1 ∞ hoCCover :=
  isLocalDiffeomorph_id_posReal.prodMap
    (isLocalDiffeomorph_circleExp.prodMap isLocalDiffeomorph_circleExp)
/-- `hoKCover` is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_hoKCover : IsLocalDiffeomorph IHO2 IHOKS1 ∞ hoKCover :=
  isLocalDiffeomorph_id_posReal.prodMap isLocalDiffeomorph_circleExp
/-- Smoothness of `ho4Cover`. -/
theorem contMDiff_ho4Cover : ContMDiff IHO4 IHO4S1 ∞ ho4Cover :=
  isLocalDiffeomorph_ho4Cover.contMDiff
/-- Smoothness of `hoPCover`. -/
theorem contMDiff_hoPCover : ContMDiff IHO3 IHOPS1 ∞ hoPCover :=
  isLocalDiffeomorph_hoPCover.contMDiff
/-- Smoothness of `hoCCover`. -/
theorem contMDiff_hoCCover : ContMDiff IHO3 IHOCS1 ∞ hoCCover :=
  isLocalDiffeomorph_hoCCover.contMDiff
/-- Smoothness of `hoKCover`. -/
theorem contMDiff_hoKCover : ContMDiff IHO2 IHOKS1 ∞ hoKCover :=
  isLocalDiffeomorph_hoKCover.contMDiff

/-- Standard basis vector `∂_r` on `HO4S1`. -/
def ho4S1Basis₁ (p : HO4S1) : TangentSpace IHO4S1 p := ((1 : ℝ), (0, (0, 0)))
/-- Standard basis vector `∂_θ` on `HO4S1`. -/
def ho4S1Basis₂ (p : HO4S1) : TangentSpace IHO4S1 p := (0, (circleBasis p.2.1, (0, 0)))
/-- Standard basis vector `∂_{r'}` on `HO4S1`. -/
def ho4S1Basis₃ (p : HO4S1) : TangentSpace IHO4S1 p := (0, (0, ((1 : ℝ), 0)))
/-- Standard basis vector `∂_{θ'}` on `HO4S1`. -/
def ho4S1Basis₄ (p : HO4S1) : TangentSpace IHO4S1 p := (0, (0, (0, circleBasis p.2.2.2)))

/-- Linear equivalence `TangentSpace IHO4S1 p ≃ₗ[ℝ] ℝ × ℝ × ℝ × ℝ`. -/
def ho4S1TangentEquiv (p : HO4S1) : TangentSpace IHO4S1 p ≃ₗ[ℝ] ℝ × ℝ × ℝ × ℝ where
  toFun v := (v.1, circleCoord p.2.1 v.2.1, v.2.2.1, circleCoord p.2.2.2 v.2.2.2)
  invFun u := (u.1, u.2.1 • circleBasis p.2.1, u.2.2.1, u.2.2.2 • circleBasis p.2.2.2)
  left_inv v := Prod.ext rfl (Prod.ext (eq_circleCoord_smul_basis p.2.1 v.2.1).symm
    (Prod.ext rfl (eq_circleCoord_smul_basis p.2.2.2 v.2.2.2).symm))
  right_inv u := by simp
  map_add' _ _ := Prod.ext rfl (Prod.ext (circleCoord_add _ _ _)
    (Prod.ext rfl (circleCoord_add _ _ _)))
  map_smul' _ _ := Prod.ext rfl (Prod.ext (circleCoord_smul _ _ _)
    (Prod.ext rfl (circleCoord_smul _ _ _)))

/-- Coordinate tuple of `v ∈ TangentSpace IHO4S1 p` in the frame `ho4S1Basis₁..₄`. -/
def ho4S1TangentCoords {p : HO4S1} (v : TangentSpace IHO4S1 p) : ℝ × ℝ × ℝ × ℝ :=
  ho4S1TangentEquiv p v

@[simp] theorem ho4S1TangentCoords_basis₁ (p : HO4S1) :
    ho4S1TangentCoords (ho4S1Basis₁ p) = (1, 0, 0, 0) := by
  change ((1 : ℝ), circleCoord p.2.1 0, (0 : ℝ), circleCoord p.2.2.2 0) = _; simp
@[simp] theorem ho4S1TangentCoords_basis₂ (p : HO4S1) :
    ho4S1TangentCoords (ho4S1Basis₂ p) = (0, 1, 0, 0) := by
  change ((0 : ℝ), circleCoord p.2.1 (circleBasis p.2.1), (0 : ℝ), circleCoord p.2.2.2 0) = _
  simp
@[simp] theorem ho4S1TangentCoords_basis₃ (p : HO4S1) :
    ho4S1TangentCoords (ho4S1Basis₃ p) = (0, 0, 1, 0) := by
  change ((0 : ℝ), circleCoord p.2.1 0, (1 : ℝ), circleCoord p.2.2.2 0) = _; simp
@[simp] theorem ho4S1TangentCoords_basis₄ (p : HO4S1) :
    ho4S1TangentCoords (ho4S1Basis₄ p) = (0, 0, 0, 1) := by
  change ((0 : ℝ), circleCoord p.2.1 0, (0 : ℝ), circleCoord p.2.2.2 (circleBasis p.2.2.2)) = _
  simp
@[simp] theorem ho4S1TangentCoords_add {p : HO4S1} (v w : TangentSpace IHO4S1 p) :
    ho4S1TangentCoords (v + w) = ho4S1TangentCoords v + ho4S1TangentCoords w :=
  (ho4S1TangentEquiv p).map_add v w
@[simp] theorem ho4S1TangentCoords_sub {p : HO4S1} (v w : TangentSpace IHO4S1 p) :
    ho4S1TangentCoords (v - w) = ho4S1TangentCoords v - ho4S1TangentCoords w :=
  (ho4S1TangentEquiv p).map_sub v w
@[simp] theorem ho4S1TangentCoords_neg {p : HO4S1} (v : TangentSpace IHO4S1 p) :
    ho4S1TangentCoords (-v) = -ho4S1TangentCoords v := (ho4S1TangentEquiv p).map_neg v
@[simp] theorem ho4S1TangentCoords_smul {p : HO4S1} (c : ℝ) (v : TangentSpace IHO4S1 p) :
    ho4S1TangentCoords (c • v) = c • ho4S1TangentCoords v := (ho4S1TangentEquiv p).map_smul c v
@[simp] theorem ho4S1TangentCoords_mk (p : HO4S1) (v₁ : ℝ) (v₂ : TangentSpace (𝓡 1) p.2.1)
    (v₃ : ℝ) (v₄ : TangentSpace (𝓡 1) p.2.2.2) :
    ho4S1TangentCoords (p := p) (v₁, v₂, v₃, v₄) =
      (v₁, circleCoord p.2.1 v₂, v₃, circleCoord p.2.2.2 v₄) := by rfl

/-- Injectivity of `ho4S1TangentCoords`. -/
theorem ho4S1TangentCoords_injective {p : HO4S1} :
    Function.Injective (ho4S1TangentCoords (p := p)) :=
  (ho4S1TangentEquiv p).injective

/-- Tangent map of `ho4Cover` at `p₀ : HO4`. -/
theorem mfderiv_ho4Cover (p₀ : HO4) (u : TangentSpace IHO4 p₀) :
    mfderiv IHO4 IHO4S1 ho4Cover p₀ u =
      (u.1, u.2.1 • circleBasis (Circle.exp p₀.2.1),
        u.2.2.1, u.2.2.2 • circleBasis (Circle.exp p₀.2.2.2)) := by
  have h1 : ContMDiff IHO4 𝓘(ℝ, ℝ) ∞ (fun q : HO4 ↦ q.1) := contMDiff_fst
  have h2 := contMDiff_circleExp.comp contMDiff_ho4_θ
  have h3 : ContMDiff IHO4 𝓘(ℝ, ℝ) ∞ (fun q : HO4 ↦ q.2.2.1) :=
    contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)
  have h4 := contMDiff_circleExp.comp contMDiff_ho4_θ'
  refine (mfderiv_prod2 (cmd_md h1 p₀) (cmd_md (h2.prodMk (h3.prodMk h4)) p₀) u).trans
    (Prod.ext (by rw [mfderiv_fst]; rfl)
      ((mfderiv_prod3 (cmd_md h2 p₀) (cmd_md h3 p₀) (cmd_md h4 p₀) u).trans (Prod.ext ?_
        (Prod.ext ?_ ?_))))
  · have hc := ContinuousLinearMap.ext_iff.mp (mfderiv_comp p₀
      (cmd_md contMDiff_circleExp p₀.2.1) (cmd_md contMDiff_ho4_θ p₀)) u
    have hc2 := ContinuousLinearMap.ext_iff.mp
      (mfderiv_comp p₀ mdifferentiableAt_fst mdifferentiableAt_snd) u
    change mfderiv IHO4 (𝓡 1) (Circle.exp ∘ fun q : HO4 ↦ q.2.1) p₀ u = _
    rw [hc, ContinuousLinearMap.comp_apply]
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp p₀.2.1
      (mfderiv IHO4 𝓘(ℝ, ℝ) (Prod.fst ∘ Prod.snd) p₀ u) = _
    rw [hc2, ContinuousLinearMap.comp_apply, mfderiv_fst, mfderiv_snd]; exact mfderiv_circleExp _ _
  · have hc1 := ContinuousLinearMap.ext_iff.mp
      (mfderiv_comp p₀ mdifferentiableAt_fst (cmd_md (contMDiff_snd.comp contMDiff_snd) p₀)) u
    have hc2 := ContinuousLinearMap.ext_iff.mp
      (mfderiv_comp p₀ mdifferentiableAt_snd mdifferentiableAt_snd) u
    change mfderiv IHO4 𝓘(ℝ, ℝ) (Prod.fst ∘ (Prod.snd ∘ Prod.snd)) p₀ u = u.2.2.1
    rw [hc1, ContinuousLinearMap.comp_apply, mfderiv_fst]
    change (mfderiv IHO4 (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (Prod.snd ∘ Prod.snd) p₀ u).1 = u.2.2.1
    rw [hc2, ContinuousLinearMap.comp_apply, mfderiv_snd, mfderiv_snd]; rfl
  · have hc := ContinuousLinearMap.ext_iff.mp (mfderiv_comp p₀
      (cmd_md contMDiff_circleExp p₀.2.2.2) (cmd_md contMDiff_ho4_θ' p₀)) u
    have hc2 := ContinuousLinearMap.ext_iff.mp
      (mfderiv_comp p₀ mdifferentiableAt_snd (cmd_md (contMDiff_snd.comp contMDiff_snd) p₀)) u
    have hc3 := ContinuousLinearMap.ext_iff.mp
      (mfderiv_comp p₀ mdifferentiableAt_snd mdifferentiableAt_snd) u
    change mfderiv IHO4 (𝓡 1) (Circle.exp ∘ fun q : HO4 ↦ q.2.2.2) p₀ u = _
    rw [hc, ContinuousLinearMap.comp_apply]
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp p₀.2.2.2
      (mfderiv IHO4 𝓘(ℝ, ℝ) (Prod.snd ∘ (Prod.snd ∘ Prod.snd)) p₀ u) = _
    rw [hc2, ContinuousLinearMap.comp_apply, mfderiv_snd]
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp p₀.2.2.2
      ((mfderiv IHO4 (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (Prod.snd ∘ Prod.snd) p₀ u).2) = _
    rw [hc3, ContinuousLinearMap.comp_apply, mfderiv_snd, mfderiv_snd]; exact mfderiv_circleExp _ _

/-! ### 2. Polar symplectic form `ω_Q` and Hamiltonian on `HO4S1` (Example 3.2) -/

private def polarPairS1 (q : PosRealGroup × Circle) : ℝ × ℝ :=
  (q.1.val * (q.2 : ℂ).re, q.1.val * (q.2 : ℂ).im)
private lemma contMDiff_circleRe : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun z : Circle ↦ (z : ℂ).re) :=
  Complex.reCLM.contDiff.contMDiff.comp contMDiff_circleCoe
private lemma contMDiff_circleIm : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun z : Circle ↦ (z : ℂ).im) :=
  Complex.imCLM.contDiff.contMDiff.comp contMDiff_circleCoe
private lemma contMDiff_polarPairS1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℝ) ∞ polarPairS1 :=
  ((PosRealGroup.contMDiff_val.comp contMDiff_fst).mul
      (contMDiff_circleRe.comp contMDiff_snd)).prodMk_space
    ((PosRealGroup.contMDiff_val.comp contMDiff_fst).mul
      (contMDiff_circleIm.comp contMDiff_snd))

private lemma mvfderiv_polarPairS1 (q : PosRealGroup × Circle)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 1)) q) :
    mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) polarPairS1 q v =
      ((q.2 : ℂ).re * (v.1 : ℝ) - q.1.val * (q.2 : ℂ).im * circleCoord q.2 v.2,
       (q.2 : ℂ).im * (v.1 : ℝ) + q.1.val * (q.2 : ℂ).re * circleCoord q.2 v.2) := by
  have hfst : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (Prod.fst : PosRealGroup × Circle → PosRealGroup) := contMDiff_fst
  have hr : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ)
      (fun u : PosRealGroup × Circle ↦ u.1.val) q :=
    cmd_md (PosRealGroup.contMDiff_val.comp hfst) q
  have hsnd : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
      (Prod.snd : PosRealGroup × Circle → Circle) := contMDiff_snd
  have hre : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ)
      (fun u : PosRealGroup × Circle ↦ (u.2 : ℂ).re) q :=
    cmd_md (contMDiff_circleRe.comp hsnd) q
  have him : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ)
      (fun u : PosRealGroup × Circle ↦ (u.2 : ℂ).im) q :=
    cmd_md (contMDiff_circleIm.comp hsnd) q
  have hvr : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) (fun u : PosRealGroup × Circle ↦ u.1.val) q v = v.1 :=
    (TauCeti.mvfderiv_comp_fst_apply (J := 𝓡 1) PosRealGroup.val q v).trans
      (mvfderiv_posRealVal q.1 v.1)
  have hvre : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) (fun u : PosRealGroup × Circle ↦ (u.2 : ℂ).re) q v =
      -(q.2 : ℂ).im * circleCoord q.2 v.2 := by
    let v₂ : TangentSpace (𝓡 1) q.2 := v.2
    have hs := mvfderiv_comp_apply q (cmd_md contMDiff_circleRe q.2) mdifferentiableAt_snd v
    change mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) ((fun w : Circle ↦ (w : ℂ).re) ∘ Prod.snd) q v =
      -(q.2 : ℂ).im * circleCoord q.2 v₂
    rw [hs, mfderiv_snd]
    change mvfderiv (𝓡 1) (Complex.reCLM ∘ circleCoe) q.2 v₂ = _
    conv_lhs => rw [eq_circleCoord_smul_basis q.2 v₂, map_smul]
    rw [Complex.reCLM.mvfderiv_comp_apply (cmd_md contMDiff_circleCoe q.2) (circleBasis q.2),
      show mvfderiv (𝓡 1) circleCoe q.2 (circleBasis q.2) = Complex.I * (q.2 : ℂ) from
        mvfderiv_coe_circleBasis q.2]
    simp [smul_eq_mul]; ring
  have hvim : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) (fun u : PosRealGroup × Circle ↦ (u.2 : ℂ).im) q v =
      (q.2 : ℂ).re * circleCoord q.2 v.2 := by
    let v₂ : TangentSpace (𝓡 1) q.2 := v.2
    have hs := mvfderiv_comp_apply q (cmd_md contMDiff_circleIm q.2) mdifferentiableAt_snd v
    change mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) ((fun w : Circle ↦ (w : ℂ).im) ∘ Prod.snd) q v =
      (q.2 : ℂ).re * circleCoord q.2 v₂
    rw [hs, mfderiv_snd]
    change mvfderiv (𝓡 1) (Complex.imCLM ∘ circleCoe) q.2 v₂ = _
    conv_lhs => rw [eq_circleCoord_smul_basis q.2 v₂, map_smul]
    rw [Complex.imCLM.mvfderiv_comp_apply (cmd_md contMDiff_circleCoe q.2) (circleBasis q.2),
      show mvfderiv (𝓡 1) circleCoe q.2 (circleBasis q.2) = Complex.I * (q.2 : ℂ) from
        mvfderiv_coe_circleBasis q.2]
    simp [smul_eq_mul]; ring
  change mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) (fun y : PosRealGroup × Circle ↦
    (((fun u : PosRealGroup × Circle ↦ u.1.val) *
        fun u : PosRealGroup × Circle ↦ (u.2 : ℂ).re) y,
     ((fun u : PosRealGroup × Circle ↦ u.1.val) *
        fun u : PosRealGroup × Circle ↦ (u.2 : ℂ).im) y)) q v = _
  rw [mvfderiv_prodMk_space' (hr.mul hre) (hr.mul him) v]
  refine Prod.ext ?_ ?_
  · have hm := congrArg (fun L : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 1)) q →L[ℝ] ℝ ↦ L v)
      (mvfderiv_mul hr hre)
    simp only [add_apply, smul_apply, smul_eq_mul] at hm; rw [hm, hvr, hvre]; ring
  · have hm := congrArg (fun L : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 1)) q →L[ℝ] ℝ ↦ L v)
      (mvfderiv_mul hr him)
    simp only [add_apply, smul_apply, smul_eq_mul] at hm; rw [hm, hvr, hvim]; ring

/-- Polar-to-Cartesian map `HO4S1 → ℝ⁴`. -/
def polarMapS1 (p : HO4S1) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (polarPairS1 (p.1, p.2.1), polarPairS1 (p.2.2.1, p.2.2.2))
/-- Unfolded formula for `polarMapS1`. -/
theorem polarMapS1_def (p : HO4S1) :
    polarMapS1 p = ((p.1.val * (p.2.1 : ℂ).re, p.1.val * (p.2.1 : ℂ).im),
      (p.2.2.1.val * (p.2.2.2 : ℂ).re, p.2.2.1.val * (p.2.2.2 : ℂ).im)) := by rfl
/-- `polarMapS1` lifts along `ho4Cover` to `polarMap`. -/
@[simp] theorem polarMapS1_comp_ho4Cover : polarMapS1 ∘ ho4Cover = polarMap := by
  funext p; simp [polarMapS1, polarPairS1, ho4Cover, polarMap_def, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Smoothness of the first radial coordinate on `HO4S1`. -/
theorem contMDiff_ho4S1_r : ContMDiff IHO4S1 𝓘(ℝ, ℝ) ∞ (fun p : HO4S1 ↦ p.1.val) :=
  PosRealGroup.contMDiff_val.comp contMDiff_fst
/-- Smoothness of the first angular coordinate on `HO4S1`. -/
theorem contMDiff_ho4S1_θ : ContMDiff IHO4S1 (𝓡 1) ∞ (fun p : HO4S1 ↦ p.2.1) :=
  contMDiff_fst.comp contMDiff_snd
/-- Smoothness of the second radial coordinate on `HO4S1`. -/
theorem contMDiff_ho4S1_r' : ContMDiff IHO4S1 𝓘(ℝ, ℝ) ∞ (fun p : HO4S1 ↦ p.2.2.1.val) :=
  PosRealGroup.contMDiff_val.comp (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd))
/-- Smoothness of the second angular coordinate on `HO4S1`. -/
theorem contMDiff_ho4S1_θ' : ContMDiff IHO4S1 (𝓡 1) ∞ (fun p : HO4S1 ↦ p.2.2.2) :=
  contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd)
/-- Smoothness of `polarMapS1`. -/
theorem contMDiff_polarMapS1 : ContMDiff IHO4S1 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) ∞ polarMapS1 :=
  (contMDiff_polarPairS1.comp (contMDiff_fst.prodMk contMDiff_ho4S1_θ)).prodMk_space
    (contMDiff_polarPairS1.comp (contMDiff_snd.comp contMDiff_snd))

/-- Differential of `polarMapS1` in the global frame `ho4S1TangentCoords`. -/
theorem mvfderiv_polarMapS1 (p : HO4S1) (v : TangentSpace IHO4S1 p) :
    mvfderiv IHO4S1 polarMapS1 p v =
      (((p.2.1 : ℂ).re * (ho4S1TangentCoords v).1 -
          p.1.val * (p.2.1 : ℂ).im * (ho4S1TangentCoords v).2.1,
        (p.2.1 : ℂ).im * (ho4S1TangentCoords v).1 +
          p.1.val * (p.2.1 : ℂ).re * (ho4S1TangentCoords v).2.1),
       ((p.2.2.2 : ℂ).re * (ho4S1TangentCoords v).2.2.1 -
          p.2.2.1.val * (p.2.2.2 : ℂ).im * (ho4S1TangentCoords v).2.2.2,
        (p.2.2.2 : ℂ).im * (ho4S1TangentCoords v).2.2.1 +
          p.2.2.1.val * (p.2.2.2 : ℂ).re * (ho4S1TangentCoords v).2.2.2)) := by
  have h1 : ContMDiff IHO4S1 (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ (fun q : HO4S1 ↦ (q.1, q.2.1)) :=
    contMDiff_fst.prodMk contMDiff_ho4S1_θ
  have h2 : ContMDiff IHO4S1 (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ (fun q : HO4S1 ↦ q.2.2) :=
    contMDiff_snd.comp contMDiff_snd
  have hc1 := mvfderiv_comp_apply p (cmd_md contMDiff_polarPairS1 (p.1, p.2.1)) (cmd_md h1 p) v
  have hc2 := mvfderiv_comp_apply p (cmd_md contMDiff_polarPairS1 p.2.2) (cmd_md h2 p) v
  have hd1 : mfderiv IHO4S1 (𝓘(ℝ, ℝ).prod (𝓡 1)) (fun q : HO4S1 ↦ (q.1, q.2.1)) p v =
      (v.1, v.2.1) := by
    refine (mfderiv_prod2 mdifferentiableAt_fst (cmd_md contMDiff_ho4S1_θ p) v).trans
      (Prod.ext (by rw [mfderiv_fst]; rfl) ?_)
    change mfderiv IHO4S1 (𝓡 1) (Prod.fst ∘ Prod.snd) p v = v.2.1
    rw [mfderiv_comp p mdifferentiableAt_fst mdifferentiableAt_snd,
      ContinuousLinearMap.comp_apply, mfderiv_fst, mfderiv_snd]; rfl
  have hd2 : mfderiv IHO4S1 (𝓘(ℝ, ℝ).prod (𝓡 1)) (fun q : HO4S1 ↦ q.2.2) p v = v.2.2 := by
    change mfderiv IHO4S1 (𝓘(ℝ, ℝ).prod (𝓡 1)) (Prod.snd ∘ Prod.snd) p v = v.2.2
    rw [mfderiv_comp p mdifferentiableAt_snd mdifferentiableAt_snd,
      ContinuousLinearMap.comp_apply, mfderiv_snd, mfderiv_snd]; rfl
  change mvfderiv IHO4S1 (fun q : HO4S1 ↦ ((polarPairS1 ∘ fun q : HO4S1 ↦ (q.1, q.2.1)) q,
    (polarPairS1 ∘ fun q : HO4S1 ↦ q.2.2) q)) p v = _
  rw [mvfderiv_prodMk_space' (cmd_md (contMDiff_polarPairS1.comp h1) p)
    (cmd_md (contMDiff_polarPairS1.comp h2) p) v]
  exact Prod.ext
    (hc1.trans ((congrArg (mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) polarPairS1 (p.1, p.2.1)) hd1).trans
      (mvfderiv_polarPairS1 (p.1, p.2.1) (v.1, v.2.1))))
    (hc2.trans ((congrArg (mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) polarPairS1 p.2.2) hd2).trans
      (mvfderiv_polarPairS1 p.2.2 v.2.2)))

/-- **Global polar symplectic two-form `ω_Q` on `HO4S1`** (Example 3.2). -/
def hoSymplecticFormS1 : SmoothTwoForm IHO4S1 HO4S1 :=
  SmoothForm.mpullback polarMapS1 contMDiff_polarMapS1 canonicalSymplecticR4.constSmooth
/-- Definitional equality for `hoSymplecticFormS1`. -/
theorem hoSymplecticFormS1_def :
    hoSymplecticFormS1 = SmoothForm.mpullback polarMapS1 contMDiff_polarMapS1
      canonicalSymplecticR4.constSmooth := by rfl
/-- Pullback of `hoSymplecticFormS1` along `ho4Cover` is `hoSymplecticForm`. -/
theorem mpullback_ho4Cover_hoSymplecticFormS1 :
    SmoothForm.mpullback ho4Cover contMDiff_ho4Cover hoSymplecticFormS1 = hoSymplecticForm := by
  have hc := LinearMap.ext_iff.mp (SmoothForm.mpullback_comp (F := ℝ) (k := 2) ho4Cover polarMapS1
    contMDiff_ho4Cover contMDiff_polarMapS1) canonicalSymplecticR4.constSmooth
  simp only [LinearMap.comp_apply] at hc
  rw [hoSymplecticFormS1_def, ← hc, hoSymplecticForm_def]
  ext p v; simp only [SmoothForm.mpullback_apply, polarMapS1_comp_ho4Cover]
/-- Closedness of `hoSymplecticFormS1`. -/
theorem isClosed_hoSymplecticFormS1 : hoSymplecticFormS1.IsClosed :=
  (SymplecticForm.isClosed_constSmooth canonicalSymplecticR4).mpullback
    polarMapS1 contMDiff_polarMapS1
/-- `hoSymplecticFormS1` is a global symplectic form on `HO4S1`. -/
theorem isSymplectic_hoSymplecticFormS1 : hoSymplecticFormS1.IsSymplectic :=
  (isLocalDiffeomorph_ho4Cover.isSymplectic_mpullback_iff surjective_ho4Cover).mp <| by
    convert isSymplectic_hoSymplecticForm; exact mpullback_ho4Cover_hoSymplecticFormS1
/-- Nondegeneracy of `hoSymplecticFormS1`. -/
theorem isNondegenerate_hoSymplecticFormS1 : hoSymplecticFormS1.IsNondegenerate :=
  isSymplectic_hoSymplecticFormS1.isNondegenerate

/-- Real part of `a * b⁻¹` in `ℂ` for `a, b ∈ Circle`. -/
theorem circle_div_re (a b : Circle) :
    (a * b⁻¹ : ℂ).re = (a : ℂ).re * (b : ℂ).re + (a : ℂ).im * (b : ℂ).im := by
  simp only [Circle.coe_inv_eq_conj, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
/-- Imaginary part of `a * b⁻¹` in `ℂ` for `a, b ∈ Circle`. -/
theorem circle_div_im (a b : Circle) :
    (a * b⁻¹ : ℂ).im = (a : ℂ).im * (b : ℂ).re - (a : ℂ).re * (b : ℂ).im := by
  simp only [Circle.coe_inv_eq_conj, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
/-- Real part of `Circle.exp a * (Circle.exp b)⁻¹` in `ℂ` equals `Real.cos (a - b)`. -/
theorem circle_exp_div_re (a b : ℝ) :
    ((Circle.exp a : ℂ) * ((Circle.exp b)⁻¹ : Circle)).re = Real.cos (a - b) := by
  rw [← Circle.coe_mul, ← div_eq_mul_inv, ← Circle.exp_sub, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re]
/-- Imaginary part of `Circle.exp a * (Circle.exp b)⁻¹` in `ℂ` equals `Real.sin (a - b)`. -/
theorem circle_exp_div_im (a b : ℝ) :
    ((Circle.exp a : ℂ) * ((Circle.exp b)⁻¹ : Circle)).im = Real.sin (a - b) := by
  rw [← Circle.coe_mul, ← div_eq_mul_inv, ← Circle.exp_sub, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im]

/-- Coordinate pairing formula for `hoSymplecticFormS1` (Example 3.2). -/
theorem eval₂_hoSymplecticFormS1 (p : HO4S1) (v w : TangentSpace IHO4S1 p) :
    hoSymplecticFormS1.eval₂ p v w =
      (p.2.1 * p.2.2.2⁻¹ : ℂ).re * ((ho4S1TangentCoords v).1 * (ho4S1TangentCoords w).2.2.1 -
         (ho4S1TangentCoords w).1 * (ho4S1TangentCoords v).2.2.1) +
      p.2.2.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).im *
        ((ho4S1TangentCoords v).1 * (ho4S1TangentCoords w).2.2.2 -
         (ho4S1TangentCoords w).1 * (ho4S1TangentCoords v).2.2.2) -
      p.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).im *
        ((ho4S1TangentCoords v).2.1 * (ho4S1TangentCoords w).2.2.1 -
         (ho4S1TangentCoords w).2.1 * (ho4S1TangentCoords v).2.2.1) +
      p.1.val * p.2.2.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).re *
        ((ho4S1TangentCoords v).2.1 * (ho4S1TangentCoords w).2.2.2 -
         (ho4S1TangentCoords w).2.1 * (ho4S1TangentCoords v).2.2.2) := by
  rw [hoSymplecticFormS1_def, SmoothForm.eval₂_mpullback,
    canonicalSymplecticR4.eval₂_constSmooth_mfderiv_eq, mvfderiv_polarMapS1, mvfderiv_polarMapS1,
    canonicalSymplecticR4_apply, circle_div_re, circle_div_im]; ring

/-- 2D harmonic oscillator Hamiltonian `H = (r² + r'²)/2` on `HO4S1`. -/
def hoHamiltonianS1 : C^∞⟮IHO4S1, HO4S1; ℝ⟯ :=
  ⟨fun p ↦ (p.1.val ^ 2 + p.2.2.1.val ^ 2) / 2,
    ((contMDiff_ho4S1_r.pow 2).add (contMDiff_ho4S1_r'.pow 2)).div_const 2⟩
@[simp] theorem hoHamiltonianS1_apply (p : HO4S1) :
    hoHamiltonianS1 p = (p.1.val ^ 2 + p.2.2.1.val ^ 2) / 2 := by rfl
@[simp] theorem hoHamiltonianS1_comp_ho4Cover :
    (hoHamiltonianS1 : HO4S1 → ℝ) ∘ ho4Cover = hoHamiltonian := by funext p; simp [ho4Cover]

/-- Lifting of `hoSymplecticForm`'s Hamiltonian vector fields along `ho4Cover`. -/
theorem mfderiv_ho4Cover_hamiltonianVectorField (F : C^∞⟮IHO4S1, HO4S1; ℝ⟯) (p₀ : HO4) :
    mfderiv IHO4 IHO4S1 ho4Cover p₀
        (hoSymplecticForm.hamiltonianVectorField (F.comp ⟨ho4Cover, contMDiff_ho4Cover⟩) p₀) =
      hoSymplecticFormS1.hamiltonianVectorField F (ho4Cover p₀) := by
  symm; refine (isNondegenerate_hoSymplecticFormS1.isInvertible_flat (ho4Cover p₀)).injective
    (ContinuousLinearMap.ext fun w ↦ ?_)
  obtain ⟨e, he⟩ := isLocalDiffeomorph_ho4Cover.isInvertible_mfderiv (by simp) p₀
  let u : TangentSpace IHO4 p₀ := e.symm w
  have hu : mfderiv IHO4 IHO4S1 ho4Cover p₀ u = w := by simp [← he, u]
  rw [isNondegenerate_hoSymplecticFormS1.flat_hamiltonianVectorField, SmoothTwoForm.flat_apply,
    ← hu]
  have hmp : hoSymplecticFormS1.eval₂ (ho4Cover p₀) (mfderiv IHO4 IHO4S1 ho4Cover p₀
        (hoSymplecticForm.hamiltonianVectorField (F.comp ⟨ho4Cover, contMDiff_ho4Cover⟩) p₀))
      (mfderiv IHO4 IHO4S1 ho4Cover p₀ u) =
      (SmoothForm.mpullback ho4Cover contMDiff_ho4Cover hoSymplecticFormS1).eval₂ p₀
        (hoSymplecticForm.hamiltonianVectorField (F.comp ⟨ho4Cover, contMDiff_ho4Cover⟩) p₀) u :=
    (SmoothForm.eval₂_mpullback _ _ _ _ _ _).symm
  rw [hmp, mpullback_ho4Cover_hoSymplecticFormS1, ← SmoothTwoForm.flat_apply,
    isNondegenerate_hoSymplecticForm.flat_hamiltonianVectorField]
  have hc := mvfderiv_comp_apply p₀ (cmd_md F.contMDiff (ho4Cover p₀))
    (cmd_md contMDiff_ho4Cover p₀) u
  have hfn : (F.comp ⟨ho4Cover, contMDiff_ho4Cover⟩ : HO4 → ℝ) = F ∘ ho4Cover := rfl
  rw [hfn, hc, hu]

private lemma mfderiv_ho4Cover_coords (p₀ : HO4) (u : TangentSpace IHO4 p₀) :
    ho4S1TangentCoords (mfderiv IHO4 IHO4S1 ho4Cover p₀ u) = ho4TangentCoords u := by
  rw [mfderiv_ho4Cover]
  change (u.1, circleCoord (Circle.exp p₀.2.1) (u.2.1 • circleBasis (Circle.exp p₀.2.1)),
      u.2.2.1, circleCoord (Circle.exp p₀.2.2.2) (u.2.2.2 • circleBasis (Circle.exp p₀.2.2.2))) =
    ho4TangentCoords u
  rw [ho4TangentCoords_eq]
  simp only [circleCoord_smul, circleCoord_basis, mul_one]
  exact Prod.ext rfl rfl

private lemma mfderiv_ho4Cover_basis₁ (p₀ : HO4) :
    mfderiv IHO4 IHO4S1 ho4Cover p₀ (ho4Basis₁ p₀) = ho4S1Basis₁ (ho4Cover p₀) := by
  apply (ho4S1TangentEquiv _).injective
  change ho4S1TangentCoords _ = ho4S1TangentCoords _
  rw [mfderiv_ho4Cover_coords, ho4TangentCoords_basis₁, ho4S1TangentCoords_basis₁]

private lemma mfderiv_ho4Cover_basis₂ (p₀ : HO4) :
    mfderiv IHO4 IHO4S1 ho4Cover p₀ (ho4Basis₂ p₀) = ho4S1Basis₂ (ho4Cover p₀) := by
  apply (ho4S1TangentEquiv _).injective
  change ho4S1TangentCoords _ = ho4S1TangentCoords _
  rw [mfderiv_ho4Cover_coords, ho4TangentCoords_basis₂, ho4S1TangentCoords_basis₂]

private lemma mfderiv_ho4Cover_basis₃ (p₀ : HO4) :
    mfderiv IHO4 IHO4S1 ho4Cover p₀ (ho4Basis₃ p₀) = ho4S1Basis₃ (ho4Cover p₀) := by
  apply (ho4S1TangentEquiv _).injective
  change ho4S1TangentCoords _ = ho4S1TangentCoords _
  rw [mfderiv_ho4Cover_coords, ho4TangentCoords_basis₃, ho4S1TangentCoords_basis₃]

private lemma mfderiv_ho4Cover_basis₄ (p₀ : HO4) :
    mfderiv IHO4 IHO4S1 ho4Cover p₀ (ho4Basis₄ p₀) = ho4S1Basis₄ (ho4Cover p₀) := by
  apply (ho4S1TangentEquiv _).injective
  change ho4S1TangentCoords _ = ho4S1TangentCoords _
  rw [mfderiv_ho4Cover_coords, ho4TangentCoords_basis₄, ho4S1TangentCoords_basis₄]

/-- **Exact formula for `hoSymplecticFormS1.hamiltonianVectorField`** (Eq. (13)). -/
theorem hamiltonianVectorField_hoSymplecticFormS1_apply (F : C^∞⟮IHO4S1, HO4S1; ℝ⟯) (p : HO4S1) :
    hoSymplecticFormS1.hamiltonianVectorField F p =
      ((p.2.1 * p.2.2.2⁻¹ : ℂ).re * mvfderiv IHO4S1 F p (ho4S1Basis₃ p) +
         (p.2.1 * p.2.2.2⁻¹ : ℂ).im / p.2.2.1.val * mvfderiv IHO4S1 F p (ho4S1Basis₄ p)) •
        ho4S1Basis₁ p +
      (-((p.2.1 * p.2.2.2⁻¹ : ℂ).im / p.1.val) * mvfderiv IHO4S1 F p (ho4S1Basis₃ p) +
         (p.2.1 * p.2.2.2⁻¹ : ℂ).re / (p.1.val * p.2.2.1.val) *
           mvfderiv IHO4S1 F p (ho4S1Basis₄ p)) •
        ho4S1Basis₂ p +
      (-(p.2.1 * p.2.2.2⁻¹ : ℂ).re * mvfderiv IHO4S1 F p (ho4S1Basis₁ p) +
         (p.2.1 * p.2.2.2⁻¹ : ℂ).im / p.1.val * mvfderiv IHO4S1 F p (ho4S1Basis₂ p)) •
        ho4S1Basis₃ p +
      (-((p.2.1 * p.2.2.2⁻¹ : ℂ).im / p.2.2.1.val) * mvfderiv IHO4S1 F p (ho4S1Basis₁ p) -
         (p.2.1 * p.2.2.2⁻¹ : ℂ).re / (p.1.val * p.2.2.1.val) *
           mvfderiv IHO4S1 F p (ho4S1Basis₂ p)) •
        ho4S1Basis₄ p := by
  obtain ⟨p₀, rfl⟩ := surjective_ho4Cover p
  rw [← mfderiv_ho4Cover_hamiltonianVectorField F p₀, hamiltonianVectorField_hoSymplecticForm_apply]
  have hd : ∀ v : TangentSpace IHO4 p₀,
      mvfderiv IHO4 (F.comp ⟨ho4Cover, contMDiff_ho4Cover⟩) p₀ v =
        mvfderiv IHO4S1 F (ho4Cover p₀) (mfderiv IHO4 IHO4S1 ho4Cover p₀ v) := fun v ↦ by
    have hfn : (F.comp ⟨ho4Cover, contMDiff_ho4Cover⟩ : HO4 → ℝ) = F ∘ ho4Cover := rfl
    rw [hfn]; exact mvfderiv_comp_apply p₀ (cmd_md F.contMDiff (ho4Cover p₀))
      (cmd_md contMDiff_ho4Cover p₀) v
  rw [hd, hd, hd, hd, mfderiv_ho4Cover_basis₁, mfderiv_ho4Cover_basis₂, mfderiv_ho4Cover_basis₃,
    mfderiv_ho4Cover_basis₄]
  apply (ho4S1TangentEquiv _).injective
  change ho4S1TangentCoords _ = ho4S1TangentCoords _
  rw [mfderiv_ho4Cover_coords]
  simp only [ho4TangentCoords_add, ho4TangentCoords_smul, ho4TangentCoords_basis₁,
    ho4TangentCoords_basis₂, ho4TangentCoords_basis₃, ho4TangentCoords_basis₄]
  simp only [ho4S1TangentCoords_add, ho4S1TangentCoords_smul, ho4S1TangentCoords_basis₁,
    ho4S1TangentCoords_basis₂, ho4S1TangentCoords_basis₃, ho4S1TangentCoords_basis₄]
  have hc1 : (ho4Cover p₀).1 = p₀.1 := rfl
  have hc2 : (ho4Cover p₀).2.1 = Circle.exp p₀.2.1 := rfl
  have hc3 : (ho4Cover p₀).2.2.1 = p₀.2.2.1 := rfl
  have hc4 : (ho4Cover p₀).2.2.2 = Circle.exp p₀.2.2.2 := rfl
  rw [hc1, hc2, hc3, hc4, circle_exp_div_re, circle_exp_div_im]

/-- Exact coordinate formula for `hoSymplecticFormS1.hamiltonianVectorField hoHamiltonianS1`. -/
theorem hamiltonianVectorField_hoHamiltonianS1 (p : HO4S1) :
    hoSymplecticFormS1.hamiltonianVectorField hoHamiltonianS1 p =
      (p.2.2.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).re) • ho4S1Basis₁ p -
      (p.2.2.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).im / p.1.val) • ho4S1Basis₂ p -
      (p.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).re) • ho4S1Basis₃ p -
      (p.1.val * (p.2.1 * p.2.2.2⁻¹ : ℂ).im / p.2.2.1.val) • ho4S1Basis₄ p := by
  obtain ⟨p₀, rfl⟩ := surjective_ho4Cover p
  have heq : hoHamiltonianS1.comp ⟨ho4Cover, contMDiff_ho4Cover⟩ = hoHamiltonian :=
    ContMDiffMap.ext fun q ↦ by dsimp [ContMDiffMap.comp]; simp [ho4Cover]
  have h1 := mfderiv_ho4Cover_hamiltonianVectorField hoHamiltonianS1 p₀
  rw [heq, hamiltonianVectorField_hoHamiltonian] at h1
  rw [← h1]
  apply (ho4S1TangentEquiv _).injective
  change ho4S1TangentCoords _ = ho4S1TangentCoords _
  rw [mfderiv_ho4Cover_coords]
  simp only [ho4TangentCoords_sub, ho4TangentCoords_smul, ho4TangentCoords_basis₁,
    ho4TangentCoords_basis₂, ho4TangentCoords_basis₃, ho4TangentCoords_basis₄]
  simp only [ho4S1TangentCoords_sub, ho4S1TangentCoords_smul, ho4S1TangentCoords_basis₁,
    ho4S1TangentCoords_basis₂, ho4S1TangentCoords_basis₃, ho4S1TangentCoords_basis₄]
  have hc1 : (ho4Cover p₀).1 = p₀.1 := rfl
  have hc2 : (ho4Cover p₀).2.1 = Circle.exp p₀.2.1 := rfl
  have hc3 : (ho4Cover p₀).2.2.1 = p₀.2.2.1 := rfl
  have hc4 : (ho4Cover p₀).2.2.2 = Circle.exp p₀.2.2.2 := rfl
  rw [hc1, hc2, hc3, hc4, circle_exp_div_re, circle_exp_div_im]

/-- **Symplectic Poisson bracket `{F, G}_{ω_Q}` on `HO4S1`** (Eq. (13)). -/
theorem symplecticPoissonBracket_hoSymplecticFormS1_apply (F G : C^∞⟮IHO4S1, HO4S1; ℝ⟯)
    (p : HO4S1) :
    SmoothTwoForm.symplecticPoissonBracket hoSymplecticFormS1 isNondegenerate_hoSymplecticFormS1
        F G p =
      (p.2.1 * p.2.2.2⁻¹ : ℂ).re * (mvfderiv IHO4S1 F p (ho4S1Basis₁ p) *
         mvfderiv IHO4S1 G p (ho4S1Basis₃ p) - mvfderiv IHO4S1 F p (ho4S1Basis₃ p) *
         mvfderiv IHO4S1 G p (ho4S1Basis₁ p)) +
      ((p.2.1 * p.2.2.2⁻¹ : ℂ).im / p.2.2.1.val) * (mvfderiv IHO4S1 F p (ho4S1Basis₁ p) *
         mvfderiv IHO4S1 G p (ho4S1Basis₄ p) - mvfderiv IHO4S1 F p (ho4S1Basis₄ p) *
         mvfderiv IHO4S1 G p (ho4S1Basis₁ p)) -
      ((p.2.1 * p.2.2.2⁻¹ : ℂ).im / p.1.val) * (mvfderiv IHO4S1 F p (ho4S1Basis₂ p) *
         mvfderiv IHO4S1 G p (ho4S1Basis₃ p) - mvfderiv IHO4S1 F p (ho4S1Basis₃ p) *
         mvfderiv IHO4S1 G p (ho4S1Basis₂ p)) +
      ((p.2.1 * p.2.2.2⁻¹ : ℂ).re / (p.1.val * p.2.2.1.val)) *
        (mvfderiv IHO4S1 F p (ho4S1Basis₂ p) * mvfderiv IHO4S1 G p (ho4S1Basis₄ p) -
         mvfderiv IHO4S1 F p (ho4S1Basis₄ p) * mvfderiv IHO4S1 G p (ho4S1Basis₂ p)) := by
  rw [SmoothTwoForm.symplecticPoissonBracket_apply,
    isNondegenerate_hoSymplecticFormS1.poissonBracket_eq_mvfderiv,
    hamiltonianVectorField_hoSymplecticFormS1_apply]
  simp only [map_add, map_smul, smul_eq_mul]; ring

/-! ### 3. Scaling & `Circle` symmetries and double quotient diagram -/

private lemma circle_conj_div (g a b : Circle) : g * a * (g * b)⁻¹ = a * b⁻¹ := by
  rw [mul_inv, mul_assoc, mul_left_comm a g⁻¹ b⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Scaling action `s • (r, θ, r', θ') = (√s · r, θ, √s · r', θ')` on `HO4S1`. -/
instance instMulActionPosRealHO4S1 : MulAction PosRealGroup HO4S1 where
  smul s p := (PosRealGroup.sqrtHom s * p.1, p.2.1, PosRealGroup.sqrtHom s * p.2.2.1, p.2.2.2)
  one_smul p := by obtain ⟨r, θ, r', θ'⟩ := p; simp [HSMul.hSMul]
  mul_smul a b p := by obtain ⟨r, θ, r', θ'⟩ := p; simp [HSMul.hSMul, map_mul, mul_assoc]
@[simp] theorem posReal_smul_ho4S1 (s : PosRealGroup) (p : HO4S1) :
    s • p = (PosRealGroup.sqrtHom s * p.1, p.2.1, PosRealGroup.sqrtHom s * p.2.2.1, p.2.2.2) := rfl
instance instContMDiffSMulPosRealHO4S1 : ContMDiffSMul 𝓘(ℝ, ℝ) IHO4S1 ∞ PosRealGroup HO4S1 :=
  ⟨have hsq := PosRealGroup.contMDiff_sqrtHom.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := IHO4S1))
  (ContMDiff.mul hsq (contMDiff_fst.comp contMDiff_snd)).prodMk
    ((contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)).prodMk ((ContMDiff.mul hsq
      (contMDiff_fst.comp (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd)))).prodMk
        (contMDiff_snd.comp (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd)))))⟩
instance instContMDiffConstSMulPosRealHO4S1 : ContMDiffConstSMul IHO4S1 ∞ PosRealGroup HO4S1 :=
  ⟨fun s ↦ ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, ℝ)) s⟩

/-- Scaling action `s • (r, r', α) = (√s · r, √s · r', α)` on `HOPS1`. -/
instance instMulActionPosRealHOPS1 : MulAction PosRealGroup HOPS1 where
  smul s p := (PosRealGroup.sqrtHom s * p.1, PosRealGroup.sqrtHom s * p.2.1, p.2.2)
  one_smul p := by obtain ⟨r, r', α⟩ := p; simp [HSMul.hSMul]
  mul_smul a b p := by obtain ⟨r, r', α⟩ := p; simp [HSMul.hSMul, map_mul, mul_assoc]
@[simp] theorem posReal_smul_hopS1 (s : PosRealGroup) (p : HOPS1) :
    s • p = (PosRealGroup.sqrtHom s * p.1, PosRealGroup.sqrtHom s * p.2.1, p.2.2) := rfl
instance instContMDiffSMulPosRealHOPS1 : ContMDiffSMul 𝓘(ℝ, ℝ) IHOPS1 ∞ PosRealGroup HOPS1 :=
  ⟨have hsq := PosRealGroup.contMDiff_sqrtHom.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := IHOPS1))
  (ContMDiff.mul hsq (contMDiff_fst.comp contMDiff_snd)).prodMk
    ((ContMDiff.mul hsq (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd)))⟩
instance instContMDiffConstSMulPosRealHOPS1 : ContMDiffConstSMul IHOPS1 ∞ PosRealGroup HOPS1 :=
  ⟨fun s ↦ ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, ℝ)) s⟩

/-- Standard `S¹` rotational action `g • (r, θ, r', θ') = (r, g θ, r', g θ')` on `HO4S1`. -/
instance instMulActionCircleHO4S1 : MulAction Circle HO4S1 where
  smul g p := (p.1, g * p.2.1, p.2.2.1, g * p.2.2.2)
  one_smul p := by obtain ⟨r, θ, r', θ'⟩ := p; simp [HSMul.hSMul]
  mul_smul a b p := by obtain ⟨r, θ, r', θ'⟩ := p; simp [HSMul.hSMul, mul_assoc]
@[simp] theorem circle_smul_ho4S1 (g : Circle) (p : HO4S1) :
    g • p = (p.1, g * p.2.1, p.2.2.1, g * p.2.2.2) := rfl
instance instContMDiffSMulCircleHO4S1 : ContMDiffSMul (𝓡 1) IHO4S1 ∞ Circle HO4S1 :=
  ⟨have hg := contMDiff_fst (I := 𝓡 1) (J := IHO4S1)
  (contMDiff_fst.comp contMDiff_snd).prodMk
    ((hg.mul (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd))).prodMk
      ((contMDiff_fst.comp (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd))).prodMk
        (hg.mul (contMDiff_snd.comp (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd))))))⟩
instance instContMDiffConstSMulCircleHO4S1 : ContMDiffConstSMul IHO4S1 ∞ Circle HO4S1 :=
  ⟨fun g ↦ ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g⟩
instance instSMulCommClassCirclePosRealHO4S1 : SMulCommClass Circle PosRealGroup HO4S1 :=
  ⟨fun _ _ _ ↦ rfl⟩

/-- Induced `S¹` rotational action `g • (ρ', θ, θ') = (ρ', g θ, g θ')` on `HOCS1`. -/
instance instMulActionCircleHOCS1 : MulAction Circle HOCS1 where
  smul g c := (c.1, g * c.2.1, g * c.2.2)
  one_smul c := by obtain ⟨ρ', θ, θ'⟩ := c; simp [HSMul.hSMul]
  mul_smul a b c := by obtain ⟨ρ', θ, θ'⟩ := c; simp [HSMul.hSMul, mul_assoc]
@[simp] theorem circle_smul_hocS1 (g : Circle) (c : HOCS1) :
    g • c = (c.1, g * c.2.1, g * c.2.2) := rfl
instance instContMDiffSMulCircleHOCS1 : ContMDiffSMul (𝓡 1) IHOCS1 ∞ Circle HOCS1 :=
  ⟨have hg := contMDiff_fst (I := 𝓡 1) (J := IHOCS1)
  (contMDiff_fst.comp contMDiff_snd).prodMk
    ((hg.mul (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd))).prodMk
      (hg.mul (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd))))⟩
instance instContMDiffConstSMulCircleHOCS1 : ContMDiffConstSMul IHOCS1 ∞ Circle HOCS1 :=
  ⟨fun g ↦ ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g⟩

private lemma posReal_sqrt_sq_self' (x : PosRealGroup) : PosRealGroup.sqrtHom (x * x) = x :=
  PosRealGroup.ext (by simp [PosRealGroup.val_sqrtHom, Real.mul_self_sqrt x.pos.le])
private lemma posReal_sqrt_div_sq_mul' (x y : PosRealGroup) :
    PosRealGroup.sqrtHom ((y * x⁻¹) * (y * x⁻¹)) * x = y := by
  rw [posReal_sqrt_sq_self', mul_assoc, inv_mul_cancel, mul_one]
private lemma posReal_sqrt_eq_iff {s₁ s₂ x : PosRealGroup}
    (h : PosRealGroup.sqrtHom s₁ * x = PosRealGroup.sqrtHom s₂ * x) : s₁ = s₂ := by
  have h1 := congrArg PosRealGroup.val h
  simp only [PosRealGroup.val_mul, PosRealGroup.val_sqrtHom] at h1
  ext; rw [← Real.mul_self_sqrt s₁.pos.le, ← Real.mul_self_sqrt s₂.pos.le,
    mul_right_cancel₀ x.pos.ne' h1]

/-- Smooth principal quotient `hoStdQuotientS1 : HO4S1 → HOPS1` (Example 4.4). -/
def hoStdQuotientS1 : SmoothPrincipalQuotient (𝓡 1) Circle IHO4S1 HO4S1 IHOPS1 HOPS1 where
  proj p := (p.1, p.2.2.1, p.2.1 * p.2.2.2⁻¹)
  contMDiff_proj := contMDiff_fst.prodMk ((contMDiff_fst.comp (contMDiff_snd.comp
    contMDiff_snd)).prodMk (contMDiff_ho4S1_θ.mul (contMDiff_circleInv.comp contMDiff_ho4S1_θ')))
  surjective_proj q := ⟨(q.1, q.2.2, q.2.1, 1), by simp⟩
  proj_smul g p := Prod.ext rfl (Prod.ext rfl (circle_conj_div g p.2.1 p.2.2.2))
  exists_smul_eq {x y} h := ⟨y.2.2.2 * x.2.2.2⁻¹, Prod.ext (Prod.mk.inj h).1 (Prod.ext (by
    calc (y.2.2.2 * x.2.2.2⁻¹) * x.2.1 = y.2.2.2 * (x.2.1 * x.2.2.2⁻¹) := by
          rw [mul_assoc, mul_comm x.2.2.2⁻¹]
      _ = y.2.2.2 * (y.2.1 * y.2.2.2⁻¹) := by rw [(Prod.mk.inj (Prod.mk.inj h).2).2]
      _ = y.2.1 := by rw [mul_comm y.2.1, ← mul_assoc, mul_inv_cancel, one_mul])
    (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (by simp [mul_assoc])))⟩
  smul_injective h := mul_right_cancel (congrArg (fun z : HO4S1 ↦ z.2.2.2) h)
  exists_local_section _ := ⟨Set.univ, fun q ↦ (q.1, q.2.2, q.2.1, 1), isOpen_univ, mem_univ _,
    (contMDiff_fst.prodMk ((contMDiff_snd.comp contMDiff_snd).prodMk
      ((contMDiff_fst.comp contMDiff_snd).prodMk contMDiff_const))).contMDiffOn,
    fun q _ ↦ by simp, fun p ↦ p.2.2.2, contMDiff_ho4S1_θ'.contMDiffOn,
    fun p _ ↦ by simp [circle_smul_ho4S1, mul_comm p.2.1 p.2.2.2⁻¹, ← mul_assoc]⟩
@[simp] theorem hoStdQuotientS1_proj (p : HO4S1) :
    hoStdQuotientS1.proj p = (p.1, p.2.2.1, p.2.1 * p.2.2.2⁻¹) := by rfl
theorem hoStdQuotientS1_proj_ho4Cover (p : HO4) :
    hoStdQuotientS1.proj (ho4Cover p) = hoPCover (hoStdQuotient.proj p) := by
  simp [ho4Cover, hoPCover, Circle.exp_sub, div_eq_mul_inv]

/-- Smooth principal quotient `hoScaleQuotientS1 : HO4S1 → HOCS1` (Example 3.2). -/
def hoScaleQuotientS1 : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) PosRealGroup IHO4S1 HO4S1 IHOCS1 HOCS1 where
  proj p := (p.2.2.1 * p.1⁻¹, p.2.1, p.2.2.2)
  contMDiff_proj := (ContMDiff.mul (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd))
    contMDiff_fst.inv).prodMk (contMDiff_ho4S1_θ.prodMk contMDiff_ho4S1_θ')
  surjective_proj c := ⟨(1, c.2.1, c.1, c.2.2), by simp⟩
  proj_smul s p := Prod.ext (PosRealGroup.ext (by
    simp only [posReal_smul_ho4S1, PosRealGroup.val_mul, PosRealGroup.val_inv,
      PosRealGroup.val_sqrtHom]; field_simp [(Real.sqrt_pos.mpr s.pos).ne'])) (Prod.ext rfl rfl)
  exists_smul_eq {x y} h := ⟨(y.1 * x.1⁻¹) * (y.1 * x.1⁻¹), by
    have h1 : y.2.2.1 * y.1⁻¹ = x.2.2.1 * x.1⁻¹ := (Prod.mk.inj h.symm).1
    have h3' : PosRealGroup.sqrtHom ((y.1 * x.1⁻¹) * (y.1 * x.1⁻¹)) * x.2.2.1 = y.2.2.1 := by
      rw [posReal_sqrt_sq_self', mul_comm (y.1 * x.1⁻¹), mul_left_comm x.2.2.1, ← h1,
        mul_comm y.2.2.1, mul_inv_cancel_left]
    exact Prod.ext (posReal_sqrt_div_sq_mul' x.1 y.1) (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1
      (Prod.ext h3' (Prod.mk.inj (Prod.mk.inj h).2).2))⟩
  smul_injective h := posReal_sqrt_eq_iff (congrArg (fun z : HO4S1 ↦ z.1) h)
  exists_local_section _ := ⟨Set.univ, fun c ↦ (1, c.2.1, c.1, c.2.2), isOpen_univ, mem_univ _,
    (contMDiff_const.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
      (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)))).contMDiffOn,
    fun c _ ↦ by simp, fun p ↦ p.1 * p.1, (ContMDiff.mul contMDiff_fst contMDiff_fst).contMDiffOn,
    fun p _ ↦ by simp [posReal_smul_ho4S1, posReal_sqrt_sq_self', mul_comm p.2.2.1,
      mul_inv_cancel_left]⟩
@[simp] theorem hoScaleQuotientS1_proj (p : HO4S1) :
    hoScaleQuotientS1.proj p = (p.2.2.1 * p.1⁻¹, p.2.1, p.2.2.2) := by rfl
theorem hoScaleQuotientS1_proj_ho4Cover (p : HO4) :
    hoScaleQuotientS1.proj (ho4Cover p) = hoCCover (hoScaleQuotient.proj p) := by
  simp [ho4Cover, hoCCover]

/-- Smooth principal quotient `hoScaleQuotientPS1 : HOPS1 → HOKS1` (Example 4.4). -/
def hoScaleQuotientPS1 :
    SmoothPrincipalQuotient 𝓘(ℝ, ℝ) PosRealGroup IHOPS1 HOPS1 IHOKS1 HOKS1 where
  proj p := (p.2.1 * p.1⁻¹, p.2.2)
  contMDiff_proj := (ContMDiff.mul (contMDiff_fst.comp contMDiff_snd) contMDiff_fst.inv).prodMk
    (contMDiff_snd.comp contMDiff_snd)
  surjective_proj k := ⟨(1, k.1, k.2), by simp⟩
  proj_smul s p := Prod.ext (PosRealGroup.ext (by
    simp only [posReal_smul_hopS1, PosRealGroup.val_mul, PosRealGroup.val_inv,
      PosRealGroup.val_sqrtHom]; field_simp [(Real.sqrt_pos.mpr s.pos).ne'])) rfl
  exists_smul_eq {x y} h := ⟨(y.1 * x.1⁻¹) * (y.1 * x.1⁻¹), by
    have h1 : y.2.1 * y.1⁻¹ = x.2.1 * x.1⁻¹ := (Prod.mk.inj h.symm).1
    have h2' : PosRealGroup.sqrtHom ((y.1 * x.1⁻¹) * (y.1 * x.1⁻¹)) * x.2.1 = y.2.1 := by
      rw [posReal_sqrt_sq_self', mul_comm (y.1 * x.1⁻¹), mul_left_comm x.2.1, ← h1,
        mul_comm y.2.1, mul_inv_cancel_left]
    exact Prod.ext (posReal_sqrt_div_sq_mul' x.1 y.1) (Prod.ext h2' (Prod.mk.inj h).2)⟩
  smul_injective h := posReal_sqrt_eq_iff (congrArg (fun z : HOPS1 ↦ z.1) h)
  exists_local_section _ := ⟨Set.univ, fun k ↦ (1, k.1, k.2), isOpen_univ, mem_univ _,
    (contMDiff_const.prodMk (contMDiff_fst.prodMk contMDiff_snd)).contMDiffOn,
    fun k _ ↦ by simp, fun p ↦ p.1 * p.1, (ContMDiff.mul contMDiff_fst contMDiff_fst).contMDiffOn,
    fun p _ ↦ by simp [posReal_smul_hopS1, posReal_sqrt_sq_self', mul_comm p.2.1,
      mul_inv_cancel_left]⟩
@[simp] theorem hoScaleQuotientPS1_proj (p : HOPS1) :
    hoScaleQuotientPS1.proj p = (p.2.1 * p.1⁻¹, p.2.2) := by rfl

/-- Smooth principal quotient `hoStdQuotientCS1 : HOCS1 → HOKS1` (Example 5.5). -/
def hoStdQuotientCS1 : SmoothPrincipalQuotient (𝓡 1) Circle IHOCS1 HOCS1 IHOKS1 HOKS1 where
  proj c := (c.1, c.2.1 * c.2.2⁻¹)
  contMDiff_proj := contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).mul
    (contMDiff_circleInv.comp (contMDiff_snd.comp contMDiff_snd)))
  surjective_proj k := ⟨(k.1, k.2, 1), by simp⟩
  proj_smul g c := Prod.ext rfl (circle_conj_div g c.2.1 c.2.2)
  exists_smul_eq {x y} h := ⟨y.2.2 * x.2.2⁻¹, Prod.ext (Prod.mk.inj h).1 (Prod.ext (by
    calc (y.2.2 * x.2.2⁻¹) * x.2.1 = y.2.2 * (x.2.1 * x.2.2⁻¹) := by
          rw [mul_assoc, mul_comm x.2.2⁻¹]
      _ = y.2.2 * (y.2.1 * y.2.2⁻¹) := by rw [(Prod.mk.inj h).2]
      _ = y.2.1 := by rw [mul_comm y.2.1, ← mul_assoc, mul_inv_cancel, one_mul])
    (by simp [mul_assoc]))⟩
  smul_injective h := mul_right_cancel (congrArg (fun c : HOCS1 ↦ c.2.2) h)
  exists_local_section _ := ⟨Set.univ, fun k ↦ (k.1, k.2, 1), isOpen_univ, mem_univ _,
    (contMDiff_fst.prodMk (contMDiff_snd.prodMk contMDiff_const)).contMDiffOn,
    fun k _ ↦ by simp, fun c ↦ c.2.2, (contMDiff_snd.comp contMDiff_snd).contMDiffOn,
    fun c _ ↦ by simp [circle_smul_hocS1, mul_comm c.2.1 c.2.2⁻¹, ← mul_assoc]⟩
@[simp] theorem hoStdQuotientCS1_proj (c : HOCS1) :
    hoStdQuotientCS1.proj c = (c.1, c.2.1 * c.2.2⁻¹) := by rfl
/-- Function equality for `hoStdQuotientCS1.proj`. -/
theorem hoStdQuotientCS1_proj_def :
    hoStdQuotientCS1.proj = fun c : HOCS1 ↦ (c.1, c.2.1 * c.2.2⁻¹) := by rfl
theorem hoStdQuotientCS1_proj_hoCCover (c : HOC) :
    hoStdQuotientCS1.proj (hoCCover c) = hoKCover (hoStdQuotientC.proj c) := by
  simp [hoCCover, hoKCover, Circle.exp_sub, div_eq_mul_inv]

private lemma polarMapS1_posReal_smul (s : PosRealGroup) (p : HO4S1) :
    polarMapS1 (s • p) = Real.sqrt s.val • polarMapS1 p := by
  ext <;> simp [polarMapS1, polarPairS1, mul_assoc]
private lemma polarMapS1_circle_smul (g : Circle) (p : HO4S1) :
    polarMapS1 (g • p) =
      (((g : ℂ).re * (polarMapS1 p).1.1 - (g : ℂ).im * (polarMapS1 p).1.2,
        (g : ℂ).im * (polarMapS1 p).1.1 + (g : ℂ).re * (polarMapS1 p).1.2),
       ((g : ℂ).re * (polarMapS1 p).2.1 - (g : ℂ).im * (polarMapS1 p).2.2,
        (g : ℂ).im * (polarMapS1 p).2.1 + (g : ℂ).re * (polarMapS1 p).2.2)) := by
  ext <;> simp [polarMapS1, polarPairS1] <;> ring

private lemma mpullback_polarMapS1_linear {φ : HO4S1 → HO4S1} (hφ : ContMDiff IHO4S1 IHO4S1 ∞ φ)
    (L : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ)) (hcomp : polarMapS1 ∘ φ = L ∘ polarMapS1)
    (p : HO4S1) (v w : TangentSpace IHO4S1 p) :
    (SmoothForm.mpullback φ hφ hoSymplecticFormS1).eval₂ p v w =
      canonicalSymplecticR4 (L (mvfderiv IHO4S1 polarMapS1 p v))
        (L (mvfderiv IHO4S1 polarMapS1 p w)) := by
  rw [SmoothForm.eval₂_mpullback, hoSymplecticFormS1_def, SmoothForm.eval₂_mpullback,
    canonicalSymplecticR4.eval₂_constSmooth_mfderiv_eq]
  have h1 := (mvfderiv_comp_apply p (cmd_md contMDiff_polarMapS1 (φ p)) (cmd_md hφ p) v).symm
  have h2 := (mvfderiv_comp_apply p (cmd_md contMDiff_polarMapS1 (φ p)) (cmd_md hφ p) w).symm
  have h3 := mvfderiv_comp_apply p (cmd_md L.contDiff.contMDiff (polarMapS1 p))
    (cmd_md contMDiff_polarMapS1 p) v
  have h4 := mvfderiv_comp_apply p (cmd_md L.contDiff.contMDiff (polarMapS1 p))
    (cmd_md contMDiff_polarMapS1 p) w
  rw [hcomp] at h1 h2; rw [h1, h2, h3, h4, mvfderiv_eq_fderiv, L.fderiv]; rfl

/-- `PosRealGroup` scales `hoSymplecticFormS1` by `posRealCharacter`. -/
theorem mpullback_posReal_hoSymplecticFormS1 (s : PosRealGroup) :
    SmoothForm.mpullback (fun p : HO4S1 ↦ s • p) (contMDiff_const_smul s) hoSymplecticFormS1 =
      posRealCharacter.eval s • hoSymplecticFormS1 := by
  let scaleL : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
    Real.sqrt s.val • ContinuousLinearMap.id ℝ ((ℝ × ℝ) × (ℝ × ℝ))
  apply SmoothBundleForm.ext_eval₂ fun p v w ↦ ?_
  rw [mpullback_polarMapS1_linear (contMDiff_const_smul s) scaleL
    (funext fun q ↦ polarMapS1_posReal_smul s q) p v w]
  conv_rhs => rw [SmoothBundleForm.eval₂_apply]
  change canonicalSymplecticR4 (Real.sqrt s.val • mvfderiv IHO4S1 polarMapS1 p v)
      (Real.sqrt s.val • mvfderiv IHO4S1 polarMapS1 p w) =
    posRealCharacter.eval s * (hoSymplecticFormS1.1 p) ![v, w]
  rw [posRealCharacter_eval, ← SmoothBundleForm.eval₂_apply, hoSymplecticFormS1_def,
    SmoothForm.eval₂_mpullback, canonicalSymplecticR4.eval₂_constSmooth_mfderiv_eq,
    canonicalSymplecticR4_apply, canonicalSymplecticR4_apply]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hsq : Real.sqrt s.val * Real.sqrt s.val = s.val := Real.mul_self_sqrt s.pos.le
  linear_combination
    (((mvfderiv IHO4S1 polarMapS1 p v).1.1 * (mvfderiv IHO4S1 polarMapS1 p w).2.1 -
      (mvfderiv IHO4S1 polarMapS1 p v).2.1 * (mvfderiv IHO4S1 polarMapS1 p w).1.1 +
      (mvfderiv IHO4S1 polarMapS1 p v).1.2 * (mvfderiv IHO4S1 polarMapS1 p w).2.2 -
      (mvfderiv IHO4S1 polarMapS1 p v).2.2 * (mvfderiv IHO4S1 polarMapS1 p w).1.2)) * hsq

/-- Symplectic scaling action of `PosRealGroup` on `(HO4S1, ω_Q, H)`. -/
theorem hoSymplecticScalingActionS1 :
    IsSymplecticScalingAction hoScaleQuotientS1 posRealCharacter
      hoSymplecticFormS1 hoHamiltonianS1 where
  isSymplectic := isSymplectic_hoSymplecticFormS1
  mpullback_symplectic := mpullback_posReal_hoSymplecticFormS1
  hamiltonian_mem := by
    rw [SmoothPrincipalQuotient.mem_homogeneousFunctions]; intro s p
    simp only [posReal_smul_ho4S1, hoHamiltonianS1_apply, PosRealGroup.val_mul,
      PosRealGroup.val_sqrtHom, posRealCharacter_eval]
    have hsq : Real.sqrt s.val ^ 2 = s.val := Real.sq_sqrt s.pos.le
    calc ((Real.sqrt s.val * p.1.val) ^ 2 + (Real.sqrt s.val * p.2.2.1.val) ^ 2) / 2
        = Real.sqrt s.val ^ 2 * ((p.1.val ^ 2 + p.2.2.1.val ^ 2) / 2) := by ring
      _ = s.val * ((p.1.val ^ 2 + p.2.2.1.val ^ 2) / 2) := by rw [hsq]

/-- `Circle` preserves `hoSymplecticFormS1`. -/
theorem mpullback_circle_hoSymplecticFormS1 (g : Circle) :
    SmoothForm.mpullback (fun p : HO4S1 ↦ g • p) (contMDiff_const_smul g) hoSymplecticFormS1 =
      hoSymplecticFormS1 := by
  let rotBlock : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    ((g : ℂ).re • LinearMap.fst ℝ ℝ ℝ - (g : ℂ).im • LinearMap.snd ℝ ℝ ℝ).prod
      ((g : ℂ).im • LinearMap.fst ℝ ℝ ℝ + (g : ℂ).re • LinearMap.snd ℝ ℝ ℝ)
  let rotL : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
    LinearMap.toContinuousLinearMap (rotBlock.prodMap rotBlock)
  apply SmoothBundleForm.ext_eval₂ fun p v w ↦ ?_
  rw [mpullback_polarMapS1_linear (contMDiff_const_smul g) rotL
    (funext fun q ↦ polarMapS1_circle_smul g q) p v w,
    hoSymplecticFormS1_def, SmoothForm.eval₂_mpullback,
    canonicalSymplecticR4.eval₂_constSmooth_mfderiv_eq,
    canonicalSymplecticR4_apply, canonicalSymplecticR4_apply]
  set u1 := mvfderiv IHO4S1 polarMapS1 p v; set u2 := mvfderiv IHO4S1 polarMapS1 p w
  simp only [rotL, rotBlock, LinearMap.coe_toContinuousLinearMap', LinearMap.prodMap_apply,
    LinearMap.prod_apply, Function.prod, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul]
  have hcs : (g : ℂ).re ^ 2 + (g : ℂ).im ^ 2 = 1 := Circle.re_sq_add_im_sq g
  linear_combination (u1.1.1 * u2.2.1 - u1.2.1 * u2.1.1 + u1.1.2 * u2.2.2 - u1.2.2 * u2.1.2) * hcs

/-- Compatible `Circle` and `PosRealGroup` symmetries on `(HO4S1, ω_Q, H)`. -/
theorem hoCompatibleSymmetriesS1 :
    CompatibleSymmetries hoStdQuotientS1 hoScaleQuotientS1 posRealCharacter
      hoSymplecticFormS1 hoHamiltonianS1 where
  symplecticScaling := hoSymplecticScalingActionS1
  mpullback_std_symplectic := mpullback_circle_hoSymplecticFormS1
  hamiltonian_std_invariant _ _ := rfl
  smul_comm _ _ _ := rfl

/-- Commuting double quotient diagram for the `Circle`-phase 2D harmonic oscillator (Example 4.4,
Example 5.5, Theorem 6.1). -/
theorem hoDoubleQuotientS1 :
    CommutingDoubleQuotient hoStdQuotientS1 hoScaleQuotientS1
      hoScaleQuotientPS1 hoStdQuotientCS1 where
  proj_std_smul_scale _ _ := rfl
  proj_scale_smul_std _ _ := Prod.ext rfl (Prod.ext rfl rfl)

end Papers.arxiv_2307_04177
