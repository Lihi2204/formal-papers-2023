module
/-
Source paper attribution (adapted work):
Authors: M. G. Cabrera-Padilla, A. Jiménez-Vargas, D. Ruiz-Casternado.
Title: "p-Summing Bloch mappings on the complex unit disc", arXiv:2308.03491 (v2),
https://arxiv.org/abs/2308.03491. Copyright © 2023 the authors; licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Adapted: AI-generated Lean 4 formalization; no author endorsement implied.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Bloch
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Group

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Vector-Valued Bloch Spaces, Normalized Bloch Spaces, and the Bloch-Free Space

Constructs the vector-valued Bloch space $\mathcal{B}(\mathbb{D}, X)$ (`VectorBlochSpace`),
the normalized Bloch Banach space $\widehat{\mathcal{B}}(\mathbb{D}, X)$ (`NormBlochSpace`),
extremal Bloch test functions $f_z$, composition and tensor operations, (weakly) compact Bloch
range predicates, and the Bloch-free Banach space $\mathcal{G}(\mathbb{D})$
(`BlochFreeSpace`) together with its isometric predual and linearization equivalences
$\widehat{\mathcal{B}}(\mathbb{D}) \simeq \mathcal{G}(\mathbb{D})^*$ and
$\widehat{\mathcal{B}}(\mathbb{D}, X) \simeq \mathcal{L}(\mathcal{G}(\mathbb{D}), X)$.

## Main declarations

* `SatisfiesVectorBlochBound`, `VectorBlochSpace`,
  `VectorBlochSpace.blochSeminorm`, `VectorBlochSpace.blochSeminormSeminorm`,
  `VectorBlochSpace.norm_sub_zero_le_log_mul_blochSeminorm`,
  `VectorBlochSpace.blochSeminorm_eq_zero_iff`.
* `NormBlochSpace`, `NormBlochSpace.ofBoundedDeriv`,
  `normBlochSpaceEquivDiskBlochKer`.
* `blochTestFun`, `sSup_norm_deriv_unitBall_eq`,
  `NormBlochSpace.smulVec`, `VectorBlochSpace.postcompCLM`,
  `NormBlochSpace.postcompCLM`, `VectorBlochSpace.precompHolomorphic`,
  `NormBlochSpace.precompHolomorphicZero`, `VectorBlochSpace.compUnitDiscAut`,
  `blochRange`, `IsCompactBloch`, `IsWeaklyCompactBloch`.
* `NormBlochSpace.derivEvalCLM`, `blochMoleculeSubmodule`,
  `BlochFreeSpace`, `blochAtom`, `blochAtomSubmodule`,
  `dense_span_blochAtom`, `linearIndependent_blochAtom`,
  `blochAtomCurve`, `differentiableOn_blochAtomCurve`,
  `normBlochDualFreeEquiv`, `normBlochLinearizeEquiv`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.03491v2`) Introduction
(lines 117–125), Section 1.1 (lines 169–173), Section 1.5 (lines 501–505), and Section 2
introduction (lines 625–629).

## Formalization notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2308_03491
open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate NNReal Real

/-! ### 1. Vector-valued Bloch predicate and space $\mathcal{B}(\mathbb{D}, X)$ -/
section VectorBlochPred
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma one_sub_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

/-- `f : ℂ → X` satisfies a vector-valued Bloch bound if `(1 - ‖z‖ ^ 2) * ‖deriv f z‖` is bounded
on `Metric.ball (0 : ℂ) 1`. -/
def SatisfiesVectorBlochBound (f : ℂ → X) : Prop :=
  ∃ c : ℝ, ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ c
@[simp, grind =] lemma satisfiesVectorBlochBound_iff {f : ℂ → X} :
    SatisfiesVectorBlochBound f ↔
      ∃ c : ℝ, ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ c := Iff.rfl
/-- Bounded-weight characterization of `SatisfiesVectorBlochBound`. -/
lemma satisfiesVectorBlochBound_iff_bddAbove {f : ℂ → X} : SatisfiesVectorBlochBound f ↔
    BddAbove (Set.range fun z : ball (0 : ℂ) 1 ↦ (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f z‖) :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c, by rintro _ ⟨z, rfl⟩; exact hc z.1 z.2⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, fun z hz ↦ hc ⟨⟨z, hz⟩, rfl⟩⟩⟩
/-- Congruence of `SatisfiesVectorBlochBound` under equality on `Metric.ball (0 : ℂ) 1`. -/
lemma SatisfiesVectorBlochBound.congr {f g : ℂ → X} (hf : SatisfiesVectorBlochBound f)
    (heq : EqOn f g (ball (0 : ℂ) 1)) : SatisfiesVectorBlochBound g := by
  rcases hf with ⟨c, hc⟩; refine ⟨c, fun z hz ↦ ?_⟩
  rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, fun _ hw ↦ (heq hw).symm⟩)]; exact hc z hz
end VectorBlochPred

/-- The vector-valued Bloch space $\mathcal{B}(\mathbb{D}, X)$ of holomorphic mappings on
`Metric.ball (0 : ℂ) 1` with bounded hyperbolic derivative, normalized to `0` outside the disc. -/
structure VectorBlochSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  /-- The underlying function `ℂ → X`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → X
  /-- Complex differentiability on `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (ball (0 : ℂ) 1)
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ z, z ∉ ball (0 : ℂ) 1 → toFun z = 0
  /-- Existence of a finite Bloch bound on `Metric.ball (0 : ℂ) 1`. -/
  satisfiesVectorBlochBound' : SatisfiesVectorBlochBound toFun

section VectorBlochAPI
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
namespace VectorBlochSpace

/-- Function-like coercion evaluating `f : VectorBlochSpace X` on `ℂ`. -/
instance instFunLike : FunLike (VectorBlochSpace X) ℂ X where
  coe := toFun; coe_injective f g h := by cases f; cases g; cases h; rfl
@[simp, grind =] lemma toFun_eq_coe (f : VectorBlochSpace X) : f.toFun = (f : ℂ → X) := rfl
@[ext] theorem ext {f g : VectorBlochSpace X} (h : ∀ z : ℂ, f z = g z) : f = g := DFunLike.ext f g h
@[simp, grind =] lemma apply_eq_zero_of_notMem (f : VectorBlochSpace X) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : f z = 0 := f.eq_zero_of_notMem' z hz
/-- Extensionality for `VectorBlochSpace X` from equality on `Metric.ball (0 : ℂ) 1`. -/
theorem ext_on_ball {f g : VectorBlochSpace X} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  ext z; by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz]
/-- Holomorphicity of `f : VectorBlochSpace X` on `Metric.ball (0 : ℂ) 1`. -/
lemma differentiableOn (f : VectorBlochSpace X) : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn'
/-- Complex differentiability of `f : VectorBlochSpace X` at `z ∈ Metric.ball (0 : ℂ) 1`. -/
lemma differentiableAt (f : VectorBlochSpace X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    DifferentiableAt ℂ f z := f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
/-- Every `f : VectorBlochSpace X` satisfies `SatisfiesVectorBlochBound`. -/
lemma satisfiesVectorBlochBound (f : VectorBlochSpace X) : SatisfiesVectorBlochBound f :=
  f.satisfiesVectorBlochBound'
/-- Upper boundedness of `(1 - ‖z‖ ^ 2) * ‖deriv f z‖` on `Metric.ball (0 : ℂ) 1`. -/
lemma bddAbove_weight (f : VectorBlochSpace X) :
    BddAbove (Set.range fun z : ball (0 : ℂ) 1 ↦ (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f z‖) :=
  satisfiesVectorBlochBound_iff_bddAbove.mp f.satisfiesVectorBlochBound

/-- Construct an element of `VectorBlochSpace X` from a holomorphic function on `ball (0 : ℂ) 1`
satisfying `SatisfiesVectorBlochBound`, normalizing it to `0` outside the open unit disc. -/
noncomputable def mkOfDifferentiableOn (g : ℂ → X) (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_bloch : SatisfiesVectorBlochBound g) : VectorBlochSpace X where
  toFun z := by classical exact if z ∈ ball (0 : ℂ) 1 then g z else 0
  differentiableOn' := by refine hg_diff.congr fun _ hz ↦ ?_; classical simp [hz]
  eq_zero_of_notMem' _ hz := by classical simp [hz]
  satisfiesVectorBlochBound' := by refine hg_bloch.congr fun _ hz ↦ ?_; classical simp [hz]
/-- Definitional unfolding of `VectorBlochSpace.mkOfDifferentiableOn`. -/
lemma mkOfDifferentiableOn_def (g : ℂ → X) (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_bloch : SatisfiesVectorBlochBound g) (z : ℂ) : mkOfDifferentiableOn g hg_diff hg_bloch z =
      by classical exact if z ∈ ball (0 : ℂ) 1 then g z else 0 := rfl
@[simp, grind =] lemma mkOfDifferentiableOn_of_mem (g : ℂ → X)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hg_bloch : SatisfiesVectorBlochBound g)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : mkOfDifferentiableOn g hg_diff hg_bloch z = g z := by
  classical simp [mkOfDifferentiableOn_def, hz]
@[simp] lemma deriv_mkOfDifferentiableOn_of_mem (g : ℂ → X)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hg_bloch : SatisfiesVectorBlochBound g)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (mkOfDifferentiableOn g hg_diff hg_bloch) z = deriv g z :=
  Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1,
    isOpen_ball.mem_nhds hz, fun _ hw ↦ mkOfDifferentiableOn_of_mem g hg_diff hg_bloch hw⟩)

/-- The Bloch seminorm $p_{\mathcal{B}}(f) = \sup_{z \in \mathbb{D}} (1 - |z|^2) \|f'(z)\|$. -/
noncomputable def blochSeminorm (f : VectorBlochSpace X) : ℝ :=
  ⨆ z : ball (0 : ℂ) 1, (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f z‖
/-- Definitional unfolding of `VectorBlochSpace.blochSeminorm`. -/
lemma blochSeminorm_def (f : VectorBlochSpace X) :
    f.blochSeminorm = ⨆ z : ball (0 : ℂ) 1, (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f z‖ := rfl
/-- Nonnegativity of the Bloch seminorm. -/
lemma blochSeminorm_nonneg (f : VectorBlochSpace X) : 0 ≤ f.blochSeminorm :=
  (by simp : 0 ≤ (1 - ‖(0 : ℂ)‖ ^ 2) * ‖deriv f 0‖).trans
    (le_ciSup f.bddAbove_weight ⟨0, mem_ball_self one_pos⟩)
/-- Pointwise weighted derivative bound `(1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ f.blochSeminorm`. -/
lemma one_sub_sq_mul_norm_deriv_le (f : VectorBlochSpace X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ f.blochSeminorm := le_ciSup f.bddAbove_weight ⟨z, hz⟩
/-- Characterization of `f.blochSeminorm ≤ c` via uniform weighted derivative bounds. -/
lemma blochSeminorm_le_iff (f : VectorBlochSpace X) {c : ℝ} :
    f.blochSeminorm ≤ c ↔ ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ c :=
  ⟨fun h z hz ↦ (f.one_sub_sq_mul_norm_deriv_le hz).trans h, fun h ↦ by
    have : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
    exact ciSup_le fun z ↦ h z.1 z.2⟩

private lemma linear_comb_weight_bound (a b : ℂ) (f g : VectorBlochSpace X) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : (1 - ‖z‖ ^ 2) * ‖deriv (fun w ↦ a • f w + b • g w) z‖ ≤
      ‖a‖ * f.blochSeminorm + ‖b‖ * g.blochSeminorm := by
  have hd : HasDerivAt (fun w ↦ a • f w + b • g w) (a • deriv f z + b • deriv g z) z :=
    ((f.differentiableAt hz).hasDerivAt.const_smul a).add
      ((g.differentiableAt hz).hasDerivAt.const_smul b)
  rw [hd.deriv]
  have htri : ‖a • deriv f z + b • deriv g z‖ ≤ ‖a‖ * ‖deriv f z‖ + ‖b‖ * ‖deriv g z‖ := by
    simpa [norm_smul] using norm_add_le (a • deriv f z) (b • deriv g z)
  nlinarith [mul_le_mul_of_nonneg_left htri (one_sub_sq_pos hz).le,
    mul_le_mul_of_nonneg_left (f.one_sub_sq_mul_norm_deriv_le hz) (norm_nonneg a),
    mul_le_mul_of_nonneg_left (g.one_sub_sq_mul_norm_deriv_le hz) (norm_nonneg b)]

/-- Zero element of `VectorBlochSpace X`. -/
noncomputable instance instZero : Zero (VectorBlochSpace X) where
  zero := ⟨0, differentiableOn_const 0, fun _ _ ↦ rfl, ⟨0, fun _ _ ↦ by simp⟩⟩
/-- Pointwise addition on `VectorBlochSpace X`. -/
noncomputable instance instAdd : Add (VectorBlochSpace X) where
  add f g := ⟨fun z ↦ f z + g z, f.differentiableOn.add g.differentiableOn,
    fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz],
    ⟨f.blochSeminorm + g.blochSeminorm, fun _ hz ↦ by
      simpa using linear_comb_weight_bound 1 1 f g hz⟩⟩
/-- Pointwise negation on `VectorBlochSpace X`. -/
noncomputable instance instNeg : Neg (VectorBlochSpace X) where
  neg f := ⟨fun z ↦ -f z, f.differentiableOn.neg, fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz],
    ⟨f.blochSeminorm, fun _ hz ↦ by
      rw [deriv.fun_neg, norm_neg]; exact f.one_sub_sq_mul_norm_deriv_le hz⟩⟩
/-- Pointwise subtraction on `VectorBlochSpace X`. -/
noncomputable instance instSub : Sub (VectorBlochSpace X) where
  sub f g := ⟨fun z ↦ f z - g z, f.differentiableOn.sub g.differentiableOn,
    fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz, g.apply_eq_zero_of_notMem hz],
    ⟨f.blochSeminorm + g.blochSeminorm, fun _ hz ↦ by
      simpa [sub_eq_add_neg] using linear_comb_weight_bound 1 (-1) f g hz⟩⟩
/-- Pointwise `ℂ`-scalar multiplication on `VectorBlochSpace X`. -/
noncomputable instance instSMulComplex : SMul ℂ (VectorBlochSpace X) where
  smul c f := ⟨fun z ↦ c • f z, f.differentiableOn.const_smul c,
    fun _ hz ↦ by simp [f.apply_eq_zero_of_notMem hz],
    ⟨‖c‖ * f.blochSeminorm, fun _ hz ↦ by simpa using linear_comb_weight_bound c 0 f f hz⟩⟩
/-- Pointwise `ℝ`-scalar multiplication on `VectorBlochSpace X`. -/
noncomputable instance instSMulReal : SMul ℝ (VectorBlochSpace X) where smul r f := (r : ℂ) • f
@[simp, grind =] lemma zero_apply (z : ℂ) : (0 : VectorBlochSpace X) z = 0 := rfl
@[simp, grind =] lemma add_apply (f g : VectorBlochSpace X) (z : ℂ) : (f + g) z = f z + g z := rfl
@[simp, grind =] lemma neg_apply (f : VectorBlochSpace X) (z : ℂ) : (-f) z = -f z := rfl
@[simp, grind =] lemma sub_apply (f g : VectorBlochSpace X) (z : ℂ) : (f - g) z = f z - g z := rfl
@[simp, grind =] lemma smul_apply (c : ℂ) (f : VectorBlochSpace X) (z : ℂ) :
    (c • f) z = c • f z := rfl
@[simp, grind =] lemma real_smul_apply (r : ℝ) (f : VectorBlochSpace X) (z : ℂ) :
    (r • f) z = (r : ℂ) • f z := rfl
@[simp] lemma coe_zero : ((0 : VectorBlochSpace X) : ℂ → X) = 0 := rfl
/-- Derivative of `0 : VectorBlochSpace X` vanishes everywhere. -/
lemma deriv_zero (z : ℂ) : deriv (0 : VectorBlochSpace X) z = 0 := by simp [coe_zero]
@[simp] lemma deriv_add_of_mem (f g : VectorBlochSpace X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (f + g) z = deriv f z + deriv g z :=
  (((f.differentiableAt hz).hasDerivAt).add ((g.differentiableAt hz).hasDerivAt)).deriv
@[simp] lemma deriv_neg (f : VectorBlochSpace X) (z : ℂ) : deriv (-f) z = -deriv f z :=
  deriv.fun_neg
@[simp] lemma deriv_sub_of_mem (f g : VectorBlochSpace X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (f - g) z = deriv f z - deriv g z :=
  (((f.differentiableAt hz).hasDerivAt).sub ((g.differentiableAt hz).hasDerivAt)).deriv
@[simp] lemma deriv_smul_of_mem (c : ℂ) (f : VectorBlochSpace X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (c • f) z = c • deriv f z := ((f.differentiableAt hz).hasDerivAt.const_smul c).deriv

/-- Additive commutative group structure on `VectorBlochSpace X`. -/
noncomputable instance instAddCommGroup : AddCommGroup (VectorBlochSpace X) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext; exact add_comm _ _
/-- Complex module structure on `VectorBlochSpace X`. -/
noncomputable instance instModuleComplex : Module ℂ (VectorBlochSpace X) where
  one_smul _ := by ext; exact one_smul ℂ _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul ℂ _
/-- Compatibility of real and complex scalar multiplication on `VectorBlochSpace X`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (VectorBlochSpace X) where
  smul_assoc _ _ _ := by ext; simp [Complex.real_smul, mul_smul]
/-- Real module structure on `VectorBlochSpace X`. -/
noncomputable instance instModuleReal : Module ℝ (VectorBlochSpace X) :=
  Module.compHom (VectorBlochSpace X) (algebraMap ℝ ℂ)

@[simp] lemma blochSeminorm_zero : (0 : VectorBlochSpace X).blochSeminorm = 0 :=
  le_antisymm ((blochSeminorm_le_iff _).mpr fun _ _ ↦ by simp) (blochSeminorm_nonneg _)
@[simp] lemma blochSeminorm_neg (f : VectorBlochSpace X) :
    (-f).blochSeminorm = f.blochSeminorm := by
  simp only [blochSeminorm_def]; congr 1; ext z
  change (1 - _ ^ 2) * ‖deriv (fun w ↦ -f w) z‖ = _; rw [deriv.fun_neg, norm_neg]
/-- Subadditivity of `VectorBlochSpace.blochSeminorm`. -/
lemma blochSeminorm_add_le (f g : VectorBlochSpace X) :
    (f + g).blochSeminorm ≤ f.blochSeminorm + g.blochSeminorm :=
  (blochSeminorm_le_iff _).mpr fun z hz ↦ by
    have hbd := linear_comb_weight_bound 1 1 f g hz
    rw [show (fun w ↦ (1 : ℂ) • f w + (1 : ℂ) • g w) = (f + g : ℂ → X) from
      funext fun _ ↦ by simp, norm_one, one_mul, one_mul] at hbd; exact hbd
/-- Absolute homogeneity `(c • f).blochSeminorm = ‖c‖ * f.blochSeminorm`. -/
lemma blochSeminorm_smul (c : ℂ) (f : VectorBlochSpace X) :
    (c • f).blochSeminorm = ‖c‖ * f.blochSeminorm := by
  refine le_antisymm ((blochSeminorm_le_iff _).mpr fun z hz ↦ by
    have hbd := linear_comb_weight_bound c 0 f f hz
    rw [show (fun w ↦ c • f w + (0 : ℂ) • f w) = (c • f : ℂ → X) from
      funext fun _ ↦ by simp, norm_zero, zero_mul, add_zero] at hbd; exact hbd) ?_
  by_cases hc : c = 0; · simp [hc]
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [← le_div_iff₀' hcpos, blochSeminorm_le_iff]; intro z hz; rw [le_div_iff₀' hcpos]
  exact (show ‖c‖ * ((1 - ‖z‖ ^ 2) * ‖deriv f z‖) = (1 - ‖z‖ ^ 2) * ‖deriv (c • f) z‖ by
    rw [deriv_smul_of_mem c f hz, norm_smul]; ring).trans_le
    ((c • f).one_sub_sq_mul_norm_deriv_le hz)
/-- The Bloch seminorm $p_{\mathcal{B}}$ bundled as a `Seminorm ℂ (VectorBlochSpace X)`. -/
noncomputable def blochSeminormSeminorm : Seminorm ℂ (VectorBlochSpace X) :=
  Seminorm.of blochSeminorm blochSeminorm_add_le blochSeminorm_smul
/-- Definitional unfolding of `VectorBlochSpace.blochSeminormSeminorm`. -/
lemma blochSeminormSeminorm_def (f : VectorBlochSpace X) :
    blochSeminormSeminorm f = f.blochSeminorm := rfl
@[simp, grind =] lemma blochSeminormSeminorm_apply (f : VectorBlochSpace X) :
    blochSeminormSeminorm f = f.blochSeminorm := rfl

private lemma deriv_dual_comp_of_mem (ℓ : StrongDual ℂ X) (f : VectorBlochSpace X) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : deriv (fun w ↦ ℓ (f w)) z = ℓ (deriv f z) :=
  (ℓ.hasFDerivAt.comp_hasDerivAt z (f.differentiableAt hz).hasDerivAt).deriv

private noncomputable def dualDiskBloch (ℓ : StrongDual ℂ X) (f : VectorBlochSpace X) :
    DiskBlochSpace :=
  DiskBlochSpace.mkOfDifferentiableOn (fun w ↦ ℓ (f w))
    (ℓ.differentiable.comp_differentiableOn f.differentiableOn)
    (satisfiesBlochBound_iff.mpr ⟨‖ℓ‖ * f.blochSeminorm, fun z hz ↦ by
      rw [deriv_dual_comp_of_mem ℓ f hz]
      nlinarith [ℓ.le_opNorm (deriv f z), one_sub_sq_pos hz,
        f.one_sub_sq_mul_norm_deriv_le hz, norm_nonneg ℓ]⟩)

/-- Sharp logarithmic interior growth bound on `Metric.ball (0 : ℂ) 1`:
`‖f z - f 0‖ ≤ (1 / 2) * log ((1 + ‖z‖) / (1 - ‖z‖)) * f.blochSeminorm`. -/
theorem norm_sub_zero_le_log_mul_blochSeminorm (f : VectorBlochSpace X) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z - f 0‖ ≤ (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) * f.blochSeminorm := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hlog : 0 ≤ (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := mul_nonneg (by positivity)
    (Real.log_nonneg (by rw [one_le_div (by linarith)]; linarith [norm_nonneg z]))
  refine NormedSpace.norm_le_dual_bound ℂ (f z - f 0) (mul_nonneg hlog f.blochSeminorm_nonneg)
    fun ℓ ↦ ?_
  have hsem : (dualDiskBloch ℓ f).seminorm ≤ ‖ℓ‖ * f.blochSeminorm :=
    ((dualDiskBloch ℓ f).seminorm_le_iff).mpr fun w hw ↦ by
      rw [dualDiskBloch, DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ hw,
        deriv_dual_comp_of_mem ℓ f hw]
      nlinarith [ℓ.le_opNorm (deriv f w), one_sub_sq_pos hw,
        f.one_sub_sq_mul_norm_deriv_le hw, norm_nonneg ℓ]
  have hscalar := (dualDiskBloch ℓ f).norm_sub_zero_le_log_mul_seminorm hz
  rw [dualDiskBloch, DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hz,
    DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ (mem_ball_self one_pos), ← map_sub] at hscalar
  exact hscalar.trans ((mul_le_mul_of_nonneg_left hsem hlog).trans_eq (by ring))

/-- A vector-valued Bloch mapping has zero Bloch seminorm iff it is constant on `ball (0 : ℂ) 1`. -/
theorem blochSeminorm_eq_zero_iff (f : VectorBlochSpace X) :
    f.blochSeminorm = 0 ↔ ∀ z ∈ ball (0 : ℂ) 1, f z = f 0 := by
  refine ⟨fun h0 z hz ↦ sub_eq_zero.mp <| norm_le_zero_iff.mp ?_, fun hconst ↦ ?_⟩
  · simpa [h0] using f.norm_sub_zero_le_log_mul_blochSeminorm hz
  · refine le_antisymm ((f.blochSeminorm_le_iff).mpr fun z hz ↦ ?_) f.blochSeminorm_nonneg
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, fun _ hw ↦ hconst _ hw⟩), deriv_const]; simp
end VectorBlochSpace
end VectorBlochAPI

/-! ### 2. Normalized Bloch Banach space $\widehat{\mathcal{B}}(\mathbb{D}, X)$ -/

/-- The normalized Bloch Banach space $\widehat{\mathcal{B}}(\mathbb{D}, X)$ of Bloch mappings
`f : ℂ → X` on `ball (0 : ℂ) 1` satisfying `f 0 = 0`, equipped with norm $p_{\mathcal{B}}$. -/
structure NormBlochSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] extends
    VectorBlochSpace X where
  /-- Basepoint normalization `f 0 = 0`. -/
  map_zero' : toFun 0 = 0

section NormBlochAPI
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
namespace NormBlochSpace

/-- Function-like coercion evaluating `f : NormBlochSpace X` on `ℂ`. -/
instance instFunLike : FunLike (NormBlochSpace X) ℂ X where
  coe f := f.toVectorBlochSpace
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
@[simp, grind =] lemma coe_toVectorBlochSpace (f : NormBlochSpace X) :
    (f.toVectorBlochSpace : ℂ → X) = f := rfl
@[simp, grind =] lemma toVectorBlochSpace_apply (f : NormBlochSpace X) (z : ℂ) :
    f.toVectorBlochSpace z = f z := rfl
@[ext] theorem ext {f g : NormBlochSpace X} (h : ∀ z : ℂ, f z = g z) : f = g := DFunLike.ext f g h
/-- Extensionality for `NormBlochSpace X` from equality on `Metric.ball (0 : ℂ) 1`. -/
theorem ext_on_ball {f g : NormBlochSpace X} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  ext z; exact DFunLike.congr_fun (VectorBlochSpace.ext_on_ball h) z
@[simp, grind =] lemma apply_zero (f : NormBlochSpace X) : f 0 = 0 := f.map_zero'
@[simp, grind =] lemma apply_eq_zero_of_notMem (f : NormBlochSpace X) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : f z = 0 := f.toVectorBlochSpace.apply_eq_zero_of_notMem hz
/-- Holomorphicity of `f : NormBlochSpace X` on `Metric.ball (0 : ℂ) 1`. -/
lemma differentiableOn (f : NormBlochSpace X) : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
  f.toVectorBlochSpace.differentiableOn
/-- Complex differentiability of `f : NormBlochSpace X` at `z ∈ Metric.ball (0 : ℂ) 1`. -/
lemma differentiableAt (f : NormBlochSpace X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    DifferentiableAt ℂ f z := f.toVectorBlochSpace.differentiableAt hz
/-- Every `f : NormBlochSpace X` satisfies `SatisfiesVectorBlochBound`. -/
lemma satisfiesVectorBlochBound (f : NormBlochSpace X) : SatisfiesVectorBlochBound f :=
  f.toVectorBlochSpace.satisfiesVectorBlochBound

/-- Construct an element of `NormBlochSpace X` from a holomorphic function `g : ℂ → X` on
`Metric.ball (0 : ℂ) 1` satisfying `g 0 = 0` and `SatisfiesVectorBlochBound g`. -/
noncomputable def mkOfDifferentiableOn (g : ℂ → X) (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_zero : g 0 = 0) (hg_bloch : SatisfiesVectorBlochBound g) : NormBlochSpace X where
  toVectorBlochSpace := VectorBlochSpace.mkOfDifferentiableOn g hg_diff hg_bloch
  map_zero' := by
    change VectorBlochSpace.mkOfDifferentiableOn g hg_diff hg_bloch 0 = 0
    rw [VectorBlochSpace.mkOfDifferentiableOn_of_mem g hg_diff hg_bloch (mem_ball_self one_pos)]
    exact hg_zero
/-- Definitional unfolding of `NormBlochSpace.mkOfDifferentiableOn`. -/
lemma mkOfDifferentiableOn_def (g : ℂ → X) (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_zero : g 0 = 0) (hg_bloch : SatisfiesVectorBlochBound g) (z : ℂ) :
    mkOfDifferentiableOn g hg_diff hg_zero hg_bloch z =
      by classical exact if z ∈ ball (0 : ℂ) 1 then g z else 0 := rfl
@[simp, grind =] lemma mkOfDifferentiableOn_of_mem (g : ℂ → X)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hg_zero : g 0 = 0)
    (hg_bloch : SatisfiesVectorBlochBound g) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn g hg_diff hg_zero hg_bloch z = g z :=
  VectorBlochSpace.mkOfDifferentiableOn_of_mem g hg_diff hg_bloch hz
@[simp] lemma deriv_mkOfDifferentiableOn_of_mem (g : ℂ → X)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hg_zero : g 0 = 0)
    (hg_bloch : SatisfiesVectorBlochBound g) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (mkOfDifferentiableOn g hg_diff hg_zero hg_bloch) z = deriv g z :=
  VectorBlochSpace.deriv_mkOfDifferentiableOn_of_mem g hg_diff hg_bloch hz

/-- Zero element of `NormBlochSpace X`. -/
noncomputable instance instZero : Zero (NormBlochSpace X) where zero := ⟨0, rfl⟩
/-- Pointwise addition on `NormBlochSpace X`. -/
noncomputable instance instAdd : Add (NormBlochSpace X) where
  add f g := ⟨f.toVectorBlochSpace + g.toVectorBlochSpace, by change f 0 + g 0 = 0; simp⟩
/-- Pointwise negation on `NormBlochSpace X`. -/
noncomputable instance instNeg : Neg (NormBlochSpace X) where
  neg f := ⟨-f.toVectorBlochSpace, by change -f 0 = 0; simp⟩
/-- Pointwise subtraction on `NormBlochSpace X`. -/
noncomputable instance instSub : Sub (NormBlochSpace X) where
  sub f g := ⟨f.toVectorBlochSpace - g.toVectorBlochSpace, by change f 0 - g 0 = 0; simp⟩
/-- Pointwise `ℂ`-scalar multiplication on `NormBlochSpace X`. -/
noncomputable instance instSMulComplex : SMul ℂ (NormBlochSpace X) where
  smul c f := ⟨c • f.toVectorBlochSpace, by change c • f 0 = 0; simp⟩
/-- Pointwise `ℝ`-scalar multiplication on `NormBlochSpace X`. -/
noncomputable instance instSMulReal : SMul ℝ (NormBlochSpace X) where smul r f := (r : ℂ) • f
@[simp, grind =] lemma zero_apply (z : ℂ) : (0 : NormBlochSpace X) z = 0 := rfl
@[simp, grind =] lemma add_apply (f g : NormBlochSpace X) (z : ℂ) : (f + g) z = f z + g z := rfl
@[simp, grind =] lemma neg_apply (f : NormBlochSpace X) (z : ℂ) : (-f) z = -f z := rfl
@[simp, grind =] lemma sub_apply (f g : NormBlochSpace X) (z : ℂ) : (f - g) z = f z - g z := rfl
@[simp, grind =] lemma smul_apply (c : ℂ) (f : NormBlochSpace X) (z : ℂ) :
    (c • f) z = c • f z := rfl
@[simp, grind =] lemma real_smul_apply (r : ℝ) (f : NormBlochSpace X) (z : ℂ) :
    (r • f) z = (r : ℂ) • f z := rfl
@[simp] lemma toVectorBlochSpace_zero : (0 : NormBlochSpace X).toVectorBlochSpace = 0 := rfl
@[simp] lemma toVectorBlochSpace_add (f g : NormBlochSpace X) :
    (f + g).toVectorBlochSpace = f.toVectorBlochSpace + g.toVectorBlochSpace := rfl
@[simp] lemma toVectorBlochSpace_neg (f : NormBlochSpace X) :
    (-f).toVectorBlochSpace = -f.toVectorBlochSpace := rfl
@[simp] lemma toVectorBlochSpace_sub (f g : NormBlochSpace X) :
    (f - g).toVectorBlochSpace = f.toVectorBlochSpace - g.toVectorBlochSpace := rfl
@[simp] lemma toVectorBlochSpace_smul (c : ℂ) (f : NormBlochSpace X) :
    (c • f).toVectorBlochSpace = c • f.toVectorBlochSpace := rfl
@[simp] lemma coe_zero : ((0 : NormBlochSpace X) : ℂ → X) = 0 := rfl
/-- Derivative of `0 : NormBlochSpace X` vanishes everywhere. -/
lemma deriv_zero (z : ℂ) : deriv (0 : NormBlochSpace X) z = 0 := by simp [coe_zero]
@[simp] lemma deriv_add_of_mem (f g : NormBlochSpace X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (f + g) z = deriv f z + deriv g z :=
  f.toVectorBlochSpace.deriv_add_of_mem g.toVectorBlochSpace hz
@[simp] lemma deriv_neg (f : NormBlochSpace X) (z : ℂ) : deriv (-f) z = -deriv f z := deriv.fun_neg
@[simp] lemma deriv_sub_of_mem (f g : NormBlochSpace X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (f - g) z = deriv f z - deriv g z :=
  f.toVectorBlochSpace.deriv_sub_of_mem g.toVectorBlochSpace hz
@[simp] lemma deriv_smul_of_mem (c : ℂ) (f : NormBlochSpace X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (c • f) z = c • deriv f z := f.toVectorBlochSpace.deriv_smul_of_mem c hz

/-- Additive commutative group structure on `NormBlochSpace X`. -/
noncomputable instance instAddCommGroup : AddCommGroup (NormBlochSpace X) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext; exact add_comm _ _
/-- Normed additive commutative group structure on `NormBlochSpace X` with Bloch norm. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (NormBlochSpace X) where
  toAddCommGroup := instAddCommGroup
  norm f := f.toVectorBlochSpace.blochSeminorm
  dist f g := (-f + g).toVectorBlochSpace.blochSeminorm
  dist_self f := by simp
  dist_comm f g := by
    rw [show -f + g = -(-g + f) by abel, toVectorBlochSpace_neg, VectorBlochSpace.blochSeminorm_neg]
  dist_triangle f g h := by
    rw [show -f + h = (-f + g) + (-g + h) by abel, toVectorBlochSpace_add]
    exact VectorBlochSpace.blochSeminorm_add_le _ _
  eq_of_dist_eq_zero {f g} h := by
    have hconst := (VectorBlochSpace.blochSeminorm_eq_zero_iff (-f + g).toVectorBlochSpace).mp h
    exact neg_add_eq_zero.mp <| ext_on_ball fun z hz ↦ by
      simpa [f.apply_zero, g.apply_zero] using hconst z hz
  dist_eq _ _ := rfl
/-- Complex normed vector space structure on `NormBlochSpace X`. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (NormBlochSpace X) where
  one_smul _ := by ext; exact one_smul ℂ _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [smul_add]
  add_smul _ _ _ := by ext; simp [add_smul]
  zero_smul _ := by ext; simp
  norm_smul_le c f := (VectorBlochSpace.blochSeminorm_smul c f.toVectorBlochSpace).le
/-- Compatibility of real and complex scalar multiplication on `NormBlochSpace X`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (NormBlochSpace X) where
  smul_assoc _ _ _ := by ext; simp [Complex.real_smul, mul_smul]
/-- Real normed vector space structure on `NormBlochSpace X`. -/
noncomputable instance instNormedSpaceReal : NormedSpace ℝ (NormBlochSpace X) :=
  NormedSpace.restrictScalars ℝ ℂ (NormBlochSpace X)

/-- Linear inclusion of `NormBlochSpace X` into `VectorBlochSpace X`. -/
noncomputable def toVectorBlochSpaceLM : NormBlochSpace X →ₗ[ℂ] VectorBlochSpace X where
  toFun := toVectorBlochSpace; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] lemma toVectorBlochSpaceLM_apply (f : NormBlochSpace X) :
    toVectorBlochSpaceLM f = f.toVectorBlochSpace := rfl
/-- Definitional unfolding of the Bloch norm on `NormBlochSpace X`. -/
lemma norm_def (f : NormBlochSpace X) :
    ‖f‖ = ⨆ z : ball (0 : ℂ) 1, (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f z‖ := rfl
/-- The norm on `NormBlochSpace X` equals `f.toVectorBlochSpace.blochSeminorm`. -/
lemma norm_eq_blochSeminorm (f : NormBlochSpace X) : ‖f‖ = f.toVectorBlochSpace.blochSeminorm := rfl
/-- Characterization of `‖f‖ ≤ c` on `NormBlochSpace X` via weighted derivatives. -/
theorem norm_le_iff (f : NormBlochSpace X) {c : ℝ} :
    ‖f‖ ≤ c ↔ ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ c :=
  f.toVectorBlochSpace.blochSeminorm_le_iff
/-- Pointwise weighted derivative bound `(1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ ‖f‖`. -/
theorem one_sub_sq_mul_norm_deriv_le_norm (f : NormBlochSpace X) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ ‖f‖ :=
  f.toVectorBlochSpace.one_sub_sq_mul_norm_deriv_le hz
/-- Sharp interior logarithmic bound `‖f z‖ ≤ (1 / 2) * log ((1 + ‖z‖) / (1 - ‖z‖)) * ‖f‖`. -/
theorem norm_apply_le_log_mul_norm (f : NormBlochSpace X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) * ‖f‖ := by
  simpa [f.apply_zero, norm_eq_blochSeminorm] using
    f.toVectorBlochSpace.norm_sub_zero_le_log_mul_blochSeminorm hz
/-- Two normalized Bloch mappings with equal derivatives on `Metric.ball (0 : ℂ) 1` are equal. -/
theorem ext_of_deriv_eq {f g : NormBlochSpace X}
    (h : ∀ z ∈ ball (0 : ℂ) 1, deriv f z = deriv g z) : f = g := by
  refine sub_eq_zero.mp <| norm_le_zero_iff.mp <| ((f - g).norm_le_iff).mpr fun z hz ↦ ?_
  rw [deriv_sub_of_mem f g hz, h z hz, sub_self, norm_zero, mul_zero]

/-- Construct an element of `NormBlochSpace X` (`[CompleteSpace X]`) with prescribed derivative `F`
on `Metric.ball (0 : ℂ) 1` when `F` is holomorphic and satisfies `(1 - ‖z‖ ^ 2) * ‖F z‖ ≤ C`. -/
noncomputable def ofBoundedDeriv [CompleteSpace X] (F : ℂ → X)
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖F z‖ ≤ C) : NormBlochSpace X :=
  let hex := hF.isExactOn_ball.with_val_at 0 0; let B : ℝ≥0 := ⟨C, hC⟩
  mkOfDifferentiableOn hex.choose
    (show DifferentiableOn ℂ hex.choose (ball (0 : ℂ) 1) from
      fun z hz ↦ (hex.choose_spec.2 z hz).differentiableAt.differentiableWithinAt) hex.choose_spec.1
    (show SatisfiesVectorBlochBound hex.choose from
      ⟨B, fun z hz ↦ by rw [(hex.choose_spec.2 z hz).deriv]; exact hbdd z hz⟩)
@[simp] lemma deriv_ofBoundedDeriv_of_mem [CompleteSpace X] (F : ℂ → X)
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖F z‖ ≤ C) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (ofBoundedDeriv F hF hC hbdd) z = F z := by
  rw [ofBoundedDeriv, deriv_mkOfDifferentiableOn_of_mem _ _ _ _ hz]
  exact ((hF.isExactOn_ball.with_val_at 0 0).choose_spec.2 z hz).deriv
/-- Norm bound `‖ofBoundedDeriv F hF hC hbdd‖ ≤ C`. -/
theorem norm_ofBoundedDeriv_le [CompleteSpace X] (F : ℂ → X)
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖F z‖ ≤ C) :
    ‖ofBoundedDeriv F hF hC hbdd‖ ≤ C :=
  ((ofBoundedDeriv F hF hC hbdd).norm_le_iff).mpr fun z hz ↦ by
    rw [deriv_ofBoundedDeriv_of_mem F hF hC hbdd hz]; exact hbdd z hz

/-- `NormBlochSpace X` is a Banach space whenever `X` is complete. -/
instance instCompleteSpace [CompleteSpace X] : CompleteSpace (NormBlochSpace X) := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let d : ℕ → ℂ → X := fun n z ↦ if z ∈ ball (0 : ℂ) 1 then deriv (u n) z else 0
  have hpt : ∀ z : ℂ, CauchySeq (fun n ↦ d n z) := fun z ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε; by_cases hz : z ∈ ball (0 : ℂ) 1
    · have hpos : 0 < 1 - ‖z‖ ^ 2 := one_sub_sq_pos hz
      obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu) ((1 - ‖z‖ ^ 2) * ε) (mul_pos hpos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      simp only [d, hz, ↓reduceIte, dist_eq_norm, ← deriv_sub_of_mem (u m) (u n) hz]
      exact (mul_lt_mul_iff_right₀ hpos).mp <| ((u m - u n).one_sub_sq_mul_norm_deriv_le_norm hz
        ).trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)
    · refine ⟨0, fun m _ n _ ↦ ?_⟩; simp only [d, hz, ↓reduceIte, dist_self]; exact hε
  choose F hF using fun z ↦ cauchySeq_tendsto_of_complete (hpt z)
  have hloc : TendstoLocallyUniformlyOn d F atTop (ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]; intro K hKsub hKcomp
    rcases K.eq_empty_or_nonempty with rfl | hKne; · simp [TendstoUniformlyOn]
    obtain ⟨z₀, hz₀, hmax⟩ := hKcomp.exists_isMaxOn hKne continuous_norm.continuousOn
    have hpos : 0 < 1 - ‖z₀‖ ^ 2 := one_sub_sq_pos (hKsub hz₀)
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu) ((1 - ‖z₀‖ ^ 2) * (ε / 2)) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn z hz
    have hz_ball : z ∈ ball (0 : ℂ) 1 := hKsub hz; have hzz₀ : ‖z‖ ≤ ‖z₀‖ := hmax hz
    have h1z : 1 - ‖z₀‖ ^ 2 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hle : ∀ m ≥ N, dist (d m z) (d n z) ≤ ε / 2 := fun m hm ↦ by
      simp only [d, hz_ball, ↓reduceIte, dist_eq_norm, ← deriv_sub_of_mem (u m) (u n) hz_ball]
      exact (mul_le_mul_iff_right₀ hpos).mp <| (mul_le_mul_of_nonneg_right h1z (norm_nonneg _)
        ).trans <| ((u m - u n).one_sub_sq_mul_norm_deriv_le_norm hz_ball).trans
          (by simpa [dist_eq_norm] using (hN m hm n hn).le)
    exact (le_of_tendsto ((hF z).dist tendsto_const_nhds)
      (Filter.eventually_atTop.mpr ⟨N, hle⟩)).trans_lt (half_lt_self hε)
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) := hloc.differentiableOn
    (Eventually.of_forall fun n ↦ ((u n).differentiableOn.deriv isOpen_ball).congr
      fun z hz ↦ by simp only [d, hz, ↓reduceIte]) isOpen_ball
  have htail : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N,
      ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖F z - deriv (u m) z‖ ≤ ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu) (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm z hz ↦ (le_of_tendsto
      (tendsto_const_nhds.mul (((hF z).sub tendsto_const_nhds).norm))
      (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)).trans (half_lt_self hε).le⟩
    simp only [d, hz, ↓reduceIte, ← deriv_sub_of_mem (u n) (u m) hz]
    exact ((u n - u m).one_sub_sq_mul_norm_deriv_le_norm hz).trans
      (by simpa [dist_eq_norm] using (hN n hn m hm).le)
  obtain ⟨N₀, hN₀⟩ := htail 1 one_pos
  let f := ofBoundedDeriv F hF_diff (show 0 ≤ 1 + ‖u N₀‖ by positivity) fun z hz ↦ by
    have htri : ‖F z‖ ≤ ‖F z - deriv (u N₀) z‖ + ‖deriv (u N₀) z‖ := by
      simpa using norm_add_le (F z - deriv (u N₀) z) (deriv (u N₀) z)
    nlinarith [mul_le_mul_of_nonneg_left htri (one_sub_sq_pos hz).le,
      hN₀ N₀ le_rfl z hz, (u N₀).one_sub_sq_mul_norm_deriv_le_norm hz]
  refine ⟨f, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε); refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]; refine (((f - u n).norm_le_iff).mpr fun z hz ↦ ?_).trans_lt
    (half_lt_self hε)
  rw [deriv_sub_of_mem f (u n) hz, deriv_ofBoundedDeriv_of_mem _ _ _ _ hz]; exact hN n hn z hz
end NormBlochSpace

/-- Isometric linear equivalence between `NormBlochSpace ℂ` and the origin-vanishing kernel
`LinearMap.ker (DiskBlochSpace.evalCLM (mem_ball_self one_pos)).toLinearMap`. -/
noncomputable def normBlochSpaceEquivDiskBlochKer :
    NormBlochSpace ℂ ≃ₗᵢ[ℂ]
      LinearMap.ker (DiskBlochSpace.evalCLM (mem_ball_self one_pos)).toLinearMap where
  toFun f := ⟨⟨f, f.differentiableOn, fun _ hz ↦ f.apply_eq_zero_of_notMem hz,
    satisfiesBlochBound_iff.mpr f.satisfiesVectorBlochBound⟩, by
      rw [LinearMap.mem_ker]; exact f.apply_zero⟩
  invFun g := ⟨⟨g.1, g.1.differentiableOn, fun _ hz ↦ g.1.apply_eq_zero_of_notMem hz,
    satisfiesVectorBlochBound_iff.mpr g.1.satisfiesBlochBound⟩, g.2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl
  norm_map' f := by
    change ‖(⟨f, f.differentiableOn, fun _ hz ↦ f.apply_eq_zero_of_notMem hz,
      satisfiesBlochBound_iff.mpr f.satisfiesVectorBlochBound⟩ : DiskBlochSpace)‖ = ‖f‖
    rw [DiskBlochSpace.norm_eq_norm_zero_add_seminorm, DiskBlochSpace.seminorm_def,
      NormBlochSpace.norm_def]
    have h0 : (⟨f, f.differentiableOn, fun _ hz ↦ f.apply_eq_zero_of_notMem hz,
        satisfiesBlochBound_iff.mpr f.satisfiesVectorBlochBound⟩ : DiskBlochSpace) 0 = 0 :=
      f.apply_zero
    rw [h0, norm_zero, zero_add]; rfl
@[simp, grind =] lemma normBlochSpaceEquivDiskBlochKer_apply (f : NormBlochSpace ℂ) (z : ℂ) :
    (normBlochSpaceEquivDiskBlochKer f : DiskBlochSpace) z = f z := rfl
@[simp, grind =] lemma normBlochSpaceEquivDiskBlochKer_symm_apply
    (g : LinearMap.ker (DiskBlochSpace.evalCLM (mem_ball_self one_pos)).toLinearMap) (z : ℂ) :
    normBlochSpaceEquivDiskBlochKer.symm g z = (g : DiskBlochSpace) z := rfl

/-! ### 3. Extremal Bloch functions $f_z$, composition/tensor operations, and Bloch range -/

private lemma one_sub_conj_mul_ne_zero {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) : 1 - starRingEnd ℂ z * w ≠ 0 := by
  intro h; have h1 : ‖starRingEnd ℂ z * w‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
  rw [norm_mul, RCLike.norm_conj] at h1
  nlinarith [mem_ball_zero_iff.mp hz, mem_ball_zero_iff.mp hw, norm_nonneg z, norm_nonneg w]

/-- Derivative formula for the scalar formula of `blochTestFun` on `Metric.ball (0 : ℂ) 1`. -/
lemma hasDerivAt_blochTestFormula {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun ξ : ℂ ↦ ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * ξ / (1 - starRingEnd ℂ z * ξ))
      (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ z * w) ^ 2) w := by
  let c : ℂ := ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)
  have hnum : HasDerivAt (fun ξ : ℂ ↦ c * ξ) c w := by simpa using (hasDerivAt_id w).const_mul c
  have hden : HasDerivAt (fun ξ : ℂ ↦ 1 - starRingEnd ℂ z * ξ) (-starRingEnd ℂ z) w := by
    simpa using ((hasDerivAt_id w).const_mul (starRingEnd ℂ z)).const_sub 1
  convert hnum.div hden (one_sub_conj_mul_ne_zero hz hw) using 1; ring

private lemma blochTestFormula_weight_le_one {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) :
    (1 - ‖w‖ ^ 2) * ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ z * w) ^ 2‖ ≤ 1 := by
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_sq_pos hz
  have hden_pos : 0 < ‖1 - starRingEnd ℂ z * w‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (one_sub_conj_mul_ne_zero hz hw))
  rw [norm_div, Complex.norm_of_nonneg hz_pos.le, norm_pow, mul_div_assoc', div_le_one hden_pos,
    Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, sub_re, one_re, mul_re, conj_re, conj_im, neg_mul,
    sub_neg_eq_add, sub_im, one_im, mul_im, zero_sub]
  nlinarith [sq_nonneg (z.re - w.re), sq_nonneg (z.im - w.im)]

/-- The extremal normalized Bloch test function $f_z(w) = \frac{(1 - |z|^2) w}{1 - \overline{z} w}$
in `NormBlochSpace ℂ` for `z ∈ Metric.ball (0 : ℂ) 1`. -/
noncomputable def blochTestFun {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : NormBlochSpace ℂ :=
  NormBlochSpace.mkOfDifferentiableOn
    (fun w ↦ ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * w / (1 - starRingEnd ℂ z * w))
    (show DifferentiableOn ℂ (fun w ↦ ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * w / (1 - starRingEnd ℂ z * w))
      (ball (0 : ℂ) 1) from fun w hw ↦
        (hasDerivAt_blochTestFormula hz hw).differentiableAt.differentiableWithinAt) (by simp)
    (show SatisfiesVectorBlochBound
      (fun w ↦ ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * w / (1 - starRingEnd ℂ z * w)) from
      ⟨1, fun w hw ↦ by
        rw [(hasDerivAt_blochTestFormula hz hw).deriv]; exact blochTestFormula_weight_le_one hz hw⟩)
/-- Definitional formula for `blochTestFun` on `ℂ`. -/
lemma blochTestFun_def {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (w : ℂ) : blochTestFun hz w =
    by classical exact if w ∈ ball (0 : ℂ) 1
      then ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * w / (1 - starRingEnd ℂ z * w) else 0 := rfl
@[simp, grind =] lemma blochTestFun_apply_of_mem {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) :
    blochTestFun hz w = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * w / (1 - starRingEnd ℂ z * w) :=
  NormBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ _ hw
/-- Derivative formula `f_z'(w) = (1 - ‖z‖ ^ 2) / (1 - conj z * w) ^ 2` on `ball (0 : ℂ) 1`. -/
theorem deriv_blochTestFun_of_mem {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    deriv (blochTestFun hz) w = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ z * w) ^ 2 := by
  rw [blochTestFun, NormBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ _ hw,
    (hasDerivAt_blochTestFormula hz hw).deriv]
/-- At `w = z`, the derivative of `blochTestFun hz` equals `((1 - ‖z‖ ^ 2)⁻¹ : ℂ)`. -/
theorem deriv_blochTestFun_self {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (blochTestFun hz) z = ((1 - ‖z‖ ^ 2 : ℝ)⁻¹ : ℂ) := by
  have hz_ne : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (one_sub_sq_pos hz).ne'
  have hconj : 1 - starRingEnd ℂ z * z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]
  rw [deriv_blochTestFun_of_mem hz hz, hconj]; field_simp [hz_ne]
/-- Extremality `(1 - ‖z‖ ^ 2) * deriv (blochTestFun hz) z = 1`. -/
theorem one_sub_sq_mul_deriv_blochTestFun_self {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * deriv (blochTestFun hz) z = 1 := by
  rw [deriv_blochTestFun_self hz]
  exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (one_sub_sq_pos hz).ne')
@[simp] theorem norm_blochTestFun {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖blochTestFun hz‖ = 1 := by
  refine le_antisymm (((blochTestFun hz).norm_le_iff).mpr fun w hw ↦ ?_) ?_
  · rw [deriv_blochTestFun_of_mem hz hw]; exact blochTestFormula_weight_le_one hz hw
  · have h := (blochTestFun hz).one_sub_sq_mul_norm_deriv_le_norm hz
    rwa [deriv_blochTestFun_self hz, norm_inv, Complex.norm_of_nonneg (one_sub_sq_pos hz).le,
      mul_inv_cancel₀ (one_sub_sq_pos hz).ne'] at h

/-- Supremum of `‖deriv g z‖` on `closedBall (0 : NormBlochSpace ℂ) 1` is `(1 - ‖z‖ ^ 2)⁻¹`. -/
theorem sSup_norm_deriv_unitBall_eq {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (⨆ g : closedBall (0 : NormBlochSpace ℂ) 1, ‖deriv g.1 z‖) = (1 - ‖z‖ ^ 2)⁻¹ := by
  have hpos : 0 < 1 - ‖z‖ ^ 2 := one_sub_sq_pos hz
  have : Nonempty (closedBall (0 : NormBlochSpace ℂ) 1) := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  have hbd : ∀ g : closedBall (0 : NormBlochSpace ℂ) 1, ‖deriv g.1 z‖ ≤ (1 - ‖z‖ ^ 2)⁻¹ := fun g ↦
    (le_div_iff₀' hpos).mpr ((g.1.one_sub_sq_mul_norm_deriv_le_norm hz).trans
      (mem_closedBall_zero_iff.mp g.2)) |>.trans_eq (one_div _)
  have hbdd : BddAbove (Set.range fun g : closedBall (0 : NormBlochSpace ℂ) 1 ↦ ‖deriv g.1 z‖) :=
    ⟨(1 - ‖z‖ ^ 2)⁻¹, by rintro _ ⟨g, rfl⟩; exact hbd g⟩
  refine le_antisymm (ciSup_le hbd) ?_
  have hmem : blochTestFun hz ∈ closedBall (0 : NormBlochSpace ℂ) 1 := by
    simp [norm_blochTestFun hz]
  have hval : ‖deriv (blochTestFun hz) z‖ = (1 - ‖z‖ ^ 2)⁻¹ := by
    rw [deriv_blochTestFun_self hz, norm_inv, Complex.norm_of_nonneg hpos.le]
  exact hval ▸ le_ciSup hbdd ⟨blochTestFun hz, hmem⟩

namespace NormBlochSpace
/-- Rank-one tensor `g · x : z ↦ g z • x` in `NormBlochSpace X`. -/
noncomputable def smulVec (g : NormBlochSpace ℂ) (x : X) : NormBlochSpace X where
  toFun z := g z • x
  differentiableOn' := g.differentiableOn.smul_const x
  eq_zero_of_notMem' z hz := by simp [g.apply_eq_zero_of_notMem hz]
  satisfiesVectorBlochBound' := ⟨‖g‖ * ‖x‖, fun z hz ↦ by
    rw [((g.differentiableAt hz).hasDerivAt.smul_const x).deriv, norm_smul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (g.one_sub_sq_mul_norm_deriv_le_norm hz) (norm_nonneg x)⟩
  map_zero' := by simp
/-- Definitional unfolding of `NormBlochSpace.smulVec`. -/
lemma smulVec_def (g : NormBlochSpace ℂ) (x : X) (z : ℂ) : smulVec g x z = g z • x := rfl
@[simp, grind =] lemma smulVec_apply (g : NormBlochSpace ℂ) (x : X) (z : ℂ) :
    smulVec g x z = g z • x := rfl
/-- Derivative formula `deriv (smulVec g x) z = deriv g z • x` for `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem deriv_smulVec_of_mem (g : NormBlochSpace ℂ) (x : X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (smulVec g x) z = deriv g z • x := ((g.differentiableAt hz).hasDerivAt.smul_const x).deriv
@[simp] theorem norm_smulVec (g : NormBlochSpace ℂ) (x : X) : ‖smulVec g x‖ = ‖g‖ * ‖x‖ := by
  refine le_antisymm (((smulVec g x).norm_le_iff).mpr fun z hz ↦ ?_) ?_
  · rw [deriv_smulVec_of_mem g x hz, norm_smul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (g.one_sub_sq_mul_norm_deriv_le_norm hz) (norm_nonneg x)
  · by_cases hx : x = 0; · simp [hx]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [← le_div_iff₀ hxpos, g.norm_le_iff]; intro z hz; rw [le_div_iff₀ hxpos]
    have h := (smulVec g x).one_sub_sq_mul_norm_deriv_le_norm hz
    rwa [deriv_smulVec_of_mem g x hz, norm_smul, ← mul_assoc] at h
end NormBlochSpace

namespace VectorBlochSpace
/-- Postcomposition `f ↦ T ∘ f` of a vector-valued Bloch mapping with `T : X →L[ℂ] Y`. -/
noncomputable def postcompCLM (T : X →L[ℂ] Y) : VectorBlochSpace X →ₗ[ℂ] VectorBlochSpace Y where
  toFun f := ⟨T ∘ f, T.differentiable.comp_differentiableOn f.differentiableOn,
    fun z hz ↦ by simp [f.apply_eq_zero_of_notMem hz],
    ⟨‖T‖ * f.blochSeminorm, fun z hz ↦ by
      rw [(T.hasFDerivAt.comp_hasDerivAt z (f.differentiableAt hz).hasDerivAt).deriv]
      nlinarith [T.le_opNorm (deriv f z), one_sub_sq_pos hz,
        f.one_sub_sq_mul_norm_deriv_le hz, norm_nonneg T]⟩⟩
  map_add' f g := by ext z; exact map_add T (f z) (g z)
  map_smul' c f := by ext z; exact map_smul T c (f z)
@[simp, grind =] lemma postcompCLM_apply (T : X →L[ℂ] Y) (f : VectorBlochSpace X) (z : ℂ) :
    postcompCLM T f z = T (f z) := rfl
/-- Derivative formula `deriv (postcompCLM T f) z = T (deriv f z)` on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_postcompCLM_of_mem (T : X →L[ℂ] Y) (f : VectorBlochSpace X) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : deriv (postcompCLM T f) z = T (deriv f z) :=
  (T.hasFDerivAt.comp_hasDerivAt z (f.differentiableAt hz).hasDerivAt).deriv
/-- Bloch seminorm contraction `(postcompCLM T f).blochSeminorm ≤ ‖T‖ * f.blochSeminorm`. -/
theorem blochSeminorm_postcompCLM_le (T : X →L[ℂ] Y) (f : VectorBlochSpace X) :
    (postcompCLM T f).blochSeminorm ≤ ‖T‖ * f.blochSeminorm :=
  ((postcompCLM T f).blochSeminorm_le_iff).mpr fun z hz ↦ by
    rw [deriv_postcompCLM_of_mem T f hz]
    nlinarith [T.le_opNorm (deriv f z), one_sub_sq_pos hz,
      f.one_sub_sq_mul_norm_deriv_le hz, norm_nonneg T]

/-- Precomposition `f ∘ h` of `f : VectorBlochSpace X` with a holomorphic unit-disc self-map `h`. -/
noncomputable def precompHolomorphic (f : VectorBlochSpace X) (h : ℂ → ℂ)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) : VectorBlochSpace X :=
  mkOfDifferentiableOn (f ∘ h) (f.differentiableOn.comp hh hmaps)
    (show SatisfiesVectorBlochBound (f ∘ h) from ⟨f.blochSeminorm, fun z hz ↦ by
      have hhz : h z ∈ ball (0 : ℂ) 1 := hmaps hz
      rw [((f.differentiableAt hhz).hasDerivAt.scomp z
        (hh.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).deriv, norm_smul, ← mul_assoc]
      have hsp := (div_le_div_iff₀ (one_sub_sq_pos hhz) (one_sub_sq_pos hz)).mp
        (TauCeti.norm_deriv_div_one_sub_norm_sq_le hh hmaps hz)
      rw [one_mul, mul_comm] at hsp
      exact (mul_le_mul_of_nonneg_right hsp (norm_nonneg _)).trans
        (f.one_sub_sq_mul_norm_deriv_le hhz)⟩)
/-- Definitional formula for `VectorBlochSpace.precompHolomorphic`. -/
lemma precompHolomorphic_def (f : VectorBlochSpace X) (h : ℂ → ℂ)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (z : ℂ) : precompHolomorphic f h hh hmaps z
      = by classical exact if z ∈ ball (0 : ℂ) 1 then f (h z) else 0 := rfl
@[simp, grind =] lemma precompHolomorphic_apply_of_mem (f : VectorBlochSpace X) (h : ℂ → ℂ)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    precompHolomorphic f h hh hmaps z = f (h z) := mkOfDifferentiableOn_of_mem _ _ _ hz
/-- Chain-rule derivative formula for `VectorBlochSpace.precompHolomorphic` on `ball (0 : ℂ) 1`. -/
theorem deriv_precompHolomorphic_of_mem (f : VectorBlochSpace X) (h : ℂ → ℂ)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (precompHolomorphic f h hh hmaps) z = deriv h z • deriv f (h z) := by
  rw [precompHolomorphic, deriv_mkOfDifferentiableOn_of_mem _ _ _ hz]
  exact ((f.differentiableAt (hmaps hz)).hasDerivAt.scomp z
    (hh.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).deriv
/-- Schwarz–Pick contraction `(precompHolomorphic f h hh hmaps).blochSeminorm ≤ f.blochSeminorm`. -/
theorem blochSeminorm_precompHolomorphic_le (f : VectorBlochSpace X) (h : ℂ → ℂ)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    (precompHolomorphic f h hh hmaps).blochSeminorm ≤ f.blochSeminorm :=
  ((precompHolomorphic f h hh hmaps).blochSeminorm_le_iff).mpr fun z hz ↦ by
    have hhz : h z ∈ ball (0 : ℂ) 1 := hmaps hz
    rw [deriv_precompHolomorphic_of_mem f h hh hmaps hz, norm_smul, ← mul_assoc]
    have hsp := (div_le_div_iff₀ (one_sub_sq_pos hhz) (one_sub_sq_pos hz)).mp
      (TauCeti.norm_deriv_div_one_sub_norm_sq_le hh hmaps hz)
    rw [one_mul, mul_comm] at hsp
    exact (mul_le_mul_of_nonneg_right hsp (norm_nonneg _)).trans
      (f.one_sub_sq_mul_norm_deriv_le hhz)

/-- Precomposition `f ∘ φ` of `f : VectorBlochSpace X` with `φ : TauCeti.unitDiscAut`. -/
noncomputable def compUnitDiscAut (f : VectorBlochSpace X) (φ : TauCeti.unitDiscAut) :
    VectorBlochSpace X :=
  precompHolomorphic f
    (fun z : ℂ ↦ if hz : ‖z‖ < 1 then (φ.1 (Complex.UnitDisc.mk z hz) : ℂ) else 0)
    (show DifferentiableOn ℂ
      (fun z : ℂ ↦ if hz : ‖z‖ < 1 then (φ.1 (Complex.UnitDisc.mk z hz) : ℂ) else 0)
      (ball (0 : ℂ) 1) from by
        obtain ⟨u, a, he⟩ := TauCeti.mem_unitDiscAut_iff.mp φ.2
        refine (TauCeti.differentiableOn_unitDiscStandardAutomorphismFormula u a).congr
          fun z hz ↦ ?_
        have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        simp only [hzn, ↓reduceDIte, he,
          TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, Complex.UnitDisc.coe_mk])
    (show MapsTo (fun z : ℂ ↦ if hz : ‖z‖ < 1 then (φ.1 (Complex.UnitDisc.mk z hz) : ℂ) else 0)
      (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) from fun z hz ↦ by
        have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        simp only [hzn, ↓reduceDIte, mem_ball_zero_iff]
        exact (φ.1 (Complex.UnitDisc.mk z hzn)).norm_lt_one)
@[simp, grind =] lemma compUnitDiscAut_apply_of_mem (f : VectorBlochSpace X)
    (φ : TauCeti.unitDiscAut) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    compUnitDiscAut f φ z = f (φ.1 (Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)) : ℂ) := by
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [compUnitDiscAut, precompHolomorphic_apply_of_mem _ _ _ _ hz]; simp only [hzn, ↓reduceDIte]
/-- Möbius invariance `(compUnitDiscAut f φ).blochSeminorm = f.blochSeminorm`. -/
@[simp] theorem blochSeminorm_compUnitDiscAut (f : VectorBlochSpace X) (φ : TauCeti.unitDiscAut) :
    (compUnitDiscAut f φ).blochSeminorm = f.blochSeminorm := by
  refine le_antisymm (blochSeminorm_precompHolomorphic_le f _ _ _) ?_
  have hinv : compUnitDiscAut (compUnitDiscAut f φ) φ⁻¹ = f := ext_on_ball fun z hz ↦ by
    have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let w : Complex.UnitDisc := φ⁻¹.1 (Complex.UnitDisc.mk z hzn)
    have hw : (w : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr w.norm_lt_one
    rw [compUnitDiscAut_apply_of_mem _ _ hz, compUnitDiscAut_apply_of_mem _ _ hw,
      show Complex.UnitDisc.mk (w : ℂ) (mem_ball_zero_iff.mp hw) = w by ext; rfl]
    change f ((φ.1 * φ⁻¹.1) (Complex.UnitDisc.mk z hzn) : ℂ) = f z; simp
  calc f.blochSeminorm = (compUnitDiscAut (compUnitDiscAut f φ) φ⁻¹).blochSeminorm := by rw [hinv]
    _ ≤ (compUnitDiscAut f φ).blochSeminorm := blochSeminorm_precompHolomorphic_le _ _ _ _
end VectorBlochSpace

namespace NormBlochSpace
/-- Bundled continuous bilinear postcomposition operator `(T, f) ↦ T ∘ f` on `NormBlochSpace`. -/
noncomputable def postcompCLM : (X →L[ℂ] Y) →L[ℂ] (NormBlochSpace X →L[ℂ] NormBlochSpace Y) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ LinearMap.mkContinuous
        { toFun := fun f ↦ ⟨VectorBlochSpace.postcompCLM T f.toVectorBlochSpace, by
            change T (f 0) = 0; simp⟩
          map_add' := fun f g ↦ by ext z; exact map_add T (f z) (g z)
          map_smul' := fun c f ↦ by ext z; exact map_smul T c (f z) }
        ‖T‖ (fun f ↦ VectorBlochSpace.blochSeminorm_postcompCLM_le T f.toVectorBlochSpace)
      map_add' := fun _ _ ↦ by ext _ _; rfl
      map_smul' := fun _ _ ↦ by ext _ _; rfl }
    1 fun T ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [one_mul]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _
@[simp, grind =] lemma postcompCLM_apply (T : X →L[ℂ] Y) (f : NormBlochSpace X) (z : ℂ) :
    postcompCLM T f z = T (f z) := rfl
/-- Derivative formula `deriv (postcompCLM T f) z = T (deriv f z)` on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_postcompCLM_of_mem (T : X →L[ℂ] Y) (f : NormBlochSpace X) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : deriv (postcompCLM T f) z = T (deriv f z) :=
  VectorBlochSpace.deriv_postcompCLM_of_mem T f.toVectorBlochSpace hz
/-- Norm bound `‖postcompCLM T f‖ ≤ ‖T‖ * ‖f‖` on `NormBlochSpace`. -/
theorem norm_postcompCLM_apply_le (T : X →L[ℂ] Y) (f : NormBlochSpace X) :
    ‖postcompCLM T f‖ ≤ ‖T‖ * ‖f‖ :=
  VectorBlochSpace.blochSeminorm_postcompCLM_le T f.toVectorBlochSpace
/-- Operator norm bound `‖postcompCLM T‖ ≤ ‖T‖`. -/
theorem norm_postcompCLM_le (T : X →L[ℂ] Y) : ‖postcompCLM T‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) (norm_postcompCLM_apply_le T)

/-- Precomposition `f ∘ h` in `NormBlochSpace X` for holomorphic `h : ball 0 1 → ball 0 1` with
`h 0 = 0`. -/
noncomputable def precompHolomorphicZero (f : NormBlochSpace X) (h : ℂ → ℂ)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (h0 : h 0 = 0) : NormBlochSpace X where
  toVectorBlochSpace := f.toVectorBlochSpace.precompHolomorphic h hh hmaps
  map_zero' := by
    change f.toVectorBlochSpace.precompHolomorphic h hh hmaps 0 = 0
    rw [VectorBlochSpace.precompHolomorphic_apply_of_mem _ _ _ _ (mem_ball_self one_pos), h0]
    exact f.apply_zero
@[simp, grind =] lemma precompHolomorphicZero_apply_of_mem (f : NormBlochSpace X) (h : ℂ → ℂ)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (h0 : h 0 = 0) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : precompHolomorphicZero f h hh hmaps h0 z = f (h z) :=
  VectorBlochSpace.precompHolomorphic_apply_of_mem f.toVectorBlochSpace h hh hmaps hz
/-- Chain-rule derivative formula for `NormBlochSpace.precompHolomorphicZero` on `ball 0 1`. -/
theorem deriv_precompHolomorphicZero_of_mem (f : NormBlochSpace X) (h : ℂ → ℂ)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (h0 : h 0 = 0) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (precompHolomorphicZero f h hh hmaps h0) z = deriv h z • deriv f (h z) :=
  VectorBlochSpace.deriv_precompHolomorphic_of_mem f.toVectorBlochSpace h hh hmaps hz
/-- Schwarz–Pick contraction `‖precompHolomorphicZero f h hh hmaps h0‖ ≤ ‖f‖`. -/
theorem norm_precompHolomorphicZero_le (f : NormBlochSpace X) (h : ℂ → ℂ)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (h0 : h 0 = 0) :
    ‖precompHolomorphicZero f h hh hmaps h0‖ ≤ ‖f‖ :=
  VectorBlochSpace.blochSeminorm_precompHolomorphic_le f.toVectorBlochSpace h hh hmaps
end NormBlochSpace

/-- The Bloch range $\mathrm{rang}_{\mathcal{B}}(f) = \{(1 - |z|^2) f'(z) : z \in \mathbb{D}\}$. -/
def blochRange (f : ℂ → X) : Set X :=
  {x | ∃ z ∈ ball (0 : ℂ) 1, ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) • deriv f z = x}
/-- Definitional unfolding of `blochRange`. -/
lemma blochRange_def (f : ℂ → X) :
    blochRange f = {x | ∃ z ∈ ball (0 : ℂ) 1, ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) • deriv f z = x} := rfl
@[simp, grind =] lemma mem_blochRange_iff {f : ℂ → X} {x : X} :
    x ∈ blochRange f ↔ ∃ z ∈ ball (0 : ℂ) 1, ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) • deriv f z = x := Iff.rfl
/-- `f : ℂ → X` is *compact Bloch* if holomorphic on `ball 0 1` with compact Bloch range
closure. -/
def IsCompactBloch (f : ℂ → X) : Prop :=
  DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ IsCompact (closure (blochRange f))
@[simp, grind =] lemma isCompactBloch_iff {f : ℂ → X} :
    IsCompactBloch f ↔ DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ IsCompact (closure (blochRange f)) :=
  Iff.rfl
/-- `f : ℂ → X` is *weakly compact Bloch* if holomorphic on `ball 0 1` with weakly relatively
compact Bloch range in `WeakSpace ℂ X`. -/
def IsWeaklyCompactBloch (f : ℂ → X) : Prop :=
  DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ IsCompact (closure (toWeakSpace ℂ X '' blochRange f))
@[simp, grind =] lemma isWeaklyCompactBloch_iff {f : ℂ → X} : IsWeaklyCompactBloch f ↔
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ IsCompact (closure (toWeakSpace ℂ X '' blochRange f)) :=
  Iff.rfl
end NormBlochAPI

/-! ### 4. Bloch-free Banach space $\mathcal{G}(\mathbb{D})$ and linearization -/
section BlochFree
namespace NormBlochSpace
/-- The Bloch evaluation atom $\gamma_z \in \widehat{\mathcal{B}}(\mathbb{D})^*$ sending
`g ↦ deriv g z`. -/
noncomputable def derivEvalCLM {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    StrongDual ℂ (NormBlochSpace ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ deriv g z, map_add' := fun f g ↦ deriv_add_of_mem f g hz,
      map_smul' := fun c g ↦ deriv_smul_of_mem c g hz }
    (1 - ‖z‖ ^ 2)⁻¹ fun g ↦ by
      rw [inv_mul_eq_div, le_div_iff₀' (one_sub_sq_pos hz)]
      exact g.one_sub_sq_mul_norm_deriv_le_norm hz
/-- Definitional unfolding of `NormBlochSpace.derivEvalCLM`. -/
lemma derivEvalCLM_def {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (g : NormBlochSpace ℂ) :
    derivEvalCLM hz g = deriv g z := rfl
@[simp, grind =] lemma derivEvalCLM_apply {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (g : NormBlochSpace ℂ) :
    derivEvalCLM hz g = deriv g z := rfl
@[simp] theorem norm_derivEvalCLM {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖derivEvalCLM hz‖ = (1 - ‖z‖ ^ 2)⁻¹ := by
  have hpos : 0 < 1 - ‖z‖ ^ 2 := one_sub_sq_pos hz
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr hpos.le) _) ?_
  have hval := (derivEvalCLM hz).le_opNorm (blochTestFun hz)
  rwa [derivEvalCLM_apply, deriv_blochTestFun_self hz, norm_inv, Complex.norm_of_nonneg hpos.le,
    norm_blochTestFun hz, mul_one] at hval
end NormBlochSpace

/-- Submodule $\mathrm{lin}\{\gamma_z : z \in \mathbb{D}\} \subseteq
\widehat{\mathcal{B}}(\mathbb{D})^*$ of scalar Bloch molecules on the open unit disc. -/
noncomputable def blochMoleculeSubmodule : Submodule ℂ (StrongDual ℂ (NormBlochSpace ℂ)) :=
  Submodule.span ℂ {γ | ∃ (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1), NormBlochSpace.derivEvalCLM hz = γ}
/-- Definitional unfolding of `blochMoleculeSubmodule`. -/
lemma blochMoleculeSubmodule_def : blochMoleculeSubmodule =
    Submodule.span ℂ
      {γ | ∃ (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1), NormBlochSpace.derivEvalCLM hz = γ} := rfl
/-- The Bloch-free Banach space $\mathcal{G}(\mathbb{D})$, defined as the norm-closed linear span
of `{derivEvalCLM hz | z ∈ ball 0 1}` inside `StrongDual ℂ (NormBlochSpace ℂ)`. -/
def BlochFreeSpace : Type := blochMoleculeSubmodule.topologicalClosure
/-- Normed additive commutative group structure on `BlochFreeSpace`. -/
noncomputable instance BlochFreeSpace.instNormedAddCommGroup :
    NormedAddCommGroup BlochFreeSpace :=
  inferInstanceAs (NormedAddCommGroup blochMoleculeSubmodule.topologicalClosure)
/-- Complex normed vector space structure on `BlochFreeSpace`. -/
noncomputable instance BlochFreeSpace.instNormedSpaceComplex : NormedSpace ℂ BlochFreeSpace :=
  inferInstanceAs (NormedSpace ℂ blochMoleculeSubmodule.topologicalClosure)
/-- Real normed vector space structure on `BlochFreeSpace`. -/
noncomputable instance BlochFreeSpace.instNormedSpaceReal : NormedSpace ℝ BlochFreeSpace :=
  inferInstanceAs (NormedSpace ℝ blochMoleculeSubmodule.topologicalClosure)
/-- Compatibility of real and complex scalar actions on `BlochFreeSpace`. -/
instance BlochFreeSpace.instIsScalarTower : IsScalarTower ℝ ℂ BlochFreeSpace :=
  inferInstanceAs (IsScalarTower ℝ ℂ blochMoleculeSubmodule.topologicalClosure)
/-- Completeness of `BlochFreeSpace` as a closed subspace of `StrongDual ℂ (NormBlochSpace ℂ)`. -/
instance BlochFreeSpace.instCompleteSpace : CompleteSpace BlochFreeSpace :=
  inferInstanceAs (CompleteSpace blochMoleculeSubmodule.topologicalClosure)
/-- Coercion from `BlochFreeSpace` to the ambient dual `StrongDual ℂ (NormBlochSpace ℂ)`. -/
instance BlochFreeSpace.instCoeOut :
    CoeOut BlochFreeSpace (StrongDual ℂ (NormBlochSpace ℂ)) := ⟨Subtype.val⟩
@[ext] theorem BlochFreeSpace.ext {γ₁ γ₂ : BlochFreeSpace}
    (h : (γ₁ : StrongDual ℂ (NormBlochSpace ℂ)) = γ₂) : γ₁ = γ₂ := Subtype.ext h
@[simp] lemma BlochFreeSpace.coe_zero :
    ((0 : BlochFreeSpace) : StrongDual ℂ (NormBlochSpace ℂ)) = 0 := rfl
@[simp] lemma BlochFreeSpace.coe_add (γ₁ γ₂ : BlochFreeSpace) :
    ((γ₁ + γ₂ : BlochFreeSpace) : StrongDual ℂ (NormBlochSpace ℂ)) = γ₁ + γ₂ := rfl
@[simp] lemma BlochFreeSpace.coe_smul (c : ℂ) (γ : BlochFreeSpace) :
    ((c • γ : BlochFreeSpace) : StrongDual ℂ (NormBlochSpace ℂ)) = c • (γ : StrongDual ℂ _) := rfl
@[simp] lemma BlochFreeSpace.norm_coe (γ : BlochFreeSpace) :
    ‖(γ : StrongDual ℂ (NormBlochSpace ℂ))‖ = ‖γ‖ := rfl

/-- The Bloch atom $\gamma_z \in \mathcal{G}(\mathbb{D})$ associated to `z ∈ ball (0 : ℂ) 1`. -/
noncomputable def blochAtom {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : BlochFreeSpace :=
  ⟨NormBlochSpace.derivEvalCLM hz,
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨z, hz, rfl⟩)⟩
/-- Definitional unfolding of `blochAtom`. -/
lemma blochAtom_def {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (blochAtom hz : StrongDual ℂ (NormBlochSpace ℂ)) = NormBlochSpace.derivEvalCLM hz := rfl
@[simp, grind =] lemma coe_blochAtom {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (blochAtom hz : StrongDual ℂ (NormBlochSpace ℂ)) = NormBlochSpace.derivEvalCLM hz := rfl
@[simp] theorem norm_blochAtom {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖blochAtom hz‖ = (1 - ‖z‖ ^ 2)⁻¹ := NormBlochSpace.norm_derivEvalCLM hz
/-- Linear inclusion of `BlochFreeSpace` into `StrongDual ℂ (NormBlochSpace ℂ)`. -/
noncomputable def BlochFreeSpace.subtypeLM :
    BlochFreeSpace →ₗ[ℂ] StrongDual ℂ (NormBlochSpace ℂ) :=
  blochMoleculeSubmodule.topologicalClosure.subtype
@[simp, grind =] lemma BlochFreeSpace.subtypeLM_apply (γ : BlochFreeSpace) :
    BlochFreeSpace.subtypeLM γ = (γ : StrongDual ℂ (NormBlochSpace ℂ)) := rfl

/-- The dense subspace $\mathrm{lin}(\Gamma(\mathbb{D})) \subseteq \mathcal{G}(\mathbb{D})$ spanned
by all Bloch atoms `blochAtom hz`. -/
noncomputable def blochAtomSubmodule : Submodule ℂ BlochFreeSpace :=
  Submodule.span ℂ (Set.range fun z : ball (0 : ℂ) 1 ↦ blochAtom z.2)
/-- Definitional unfolding of `blochAtomSubmodule`. -/
lemma blochAtomSubmodule_def :
    blochAtomSubmodule = Submodule.span ℂ (Set.range fun z : ball (0 : ℂ) 1 ↦ blochAtom z.2) := rfl
/-- The linear span `blochAtomSubmodule` of Bloch atoms is norm-dense in `BlochFreeSpace`. -/
theorem dense_span_blochAtom : Dense (blochAtomSubmodule : Set BlochFreeSpace) := by
  have himg :
      Submodule.map BlochFreeSpace.subtypeLM blochAtomSubmodule = blochMoleculeSubmodule := by
    rw [blochAtomSubmodule_def, Submodule.map_span, ← Set.range_comp]; congr 1; ext γ
    simp only [Set.mem_range, Function.comp_apply, Subtype.exists, BlochFreeSpace.subtypeLM_apply,
      coe_blochAtom]; rfl
  intro x; rw [Metric.mem_closure_iff]; intro ε hε
  have hx : (x : StrongDual ℂ (NormBlochSpace ℂ)) ∈ closure (blochMoleculeSubmodule : Set _) := by
    rw [← Submodule.topologicalClosure_coe]; exact x.2
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hx ε hε
  rw [← himg] at hy_mem; rcases hy_mem with ⟨u, hu_mem, rfl⟩; exact ⟨u, hu_mem, hy_dist⟩

/-- Two continuous linear maps out of `BlochFreeSpace` agreeing on all `blochAtom hz` are equal. -/
theorem BlochFreeSpace.ext_clm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {S T : BlochFreeSpace →L[ℂ] Y}
    (h : ∀ (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1), S (blochAtom hz) = T (blochAtom hz)) : S = T := by
  have hsub : (blochAtomSubmodule : Set BlochFreeSpace) ⊆ {u | S u = T u} := fun u hu ↦ by
    refine Submodule.span_induction (p := fun u _ ↦ S u = T u) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
      (fun c x _ hx ↦ by rw [map_smul, map_smul, hx]) hu
    rintro _ ⟨z, rfl⟩; exact h z.1 z.2
  ext x; exact ((closure_mono hsub).trans
    (isClosed_eq S.continuous T.continuous).closure_eq.subset) (dense_span_blochAtom x)

private lemma coe_sum_blochFreeSpace_apply {ι : Type*} (s : Finset ι) (v : ι → BlochFreeSpace)
    (g : NormBlochSpace ℂ) : (∑ i ∈ s, v i : BlochFreeSpace).1 g = ∑ i ∈ s, (v i).1 g := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-- The family of Bloch atoms `z ↦ blochAtom z.2` (`z : Metric.ball (0 : ℂ) 1`) is linearly
independent over `ℂ` in `BlochFreeSpace`. -/
theorem linearIndependent_blochAtom :
    LinearIndependent ℂ (fun z : ball (0 : ℂ) 1 ↦ blochAtom z.2) := by
  rw [linearIndependent_iff_injective_finsuppLinearCombination]; intro l₁ l₂ hl₁₂
  suffices hzero : ∀ l : ball (0 : ℂ) 1 →₀ ℂ,
      Finsupp.linearCombination ℂ (fun z : ball (0 : ℂ) 1 ↦ blochAtom z.2) l = 0 → l = 0 from
    sub_eq_zero.mp (hzero (l₁ - l₂) (by rw [map_sub, hl₁₂, sub_self]))
  intro l hl; ext j; classical
  by_cases hj : j ∈ l.support
  · have hsum : ∑ i ∈ l.support, l i • blochAtom i.2 = 0 := by
      rwa [Finsupp.linearCombination_apply, Finsupp.sum] at hl
    let P : ℂ → ℂ := fun w ↦ ∏ k ∈ l.support.erase j, (w - (k : ℂ))
    have hP_diff : Differentiable ℂ P := fun w ↦ by
      have hprod : ∀ t : Finset (ball (0 : ℂ) 1),
          ∃ d : ℂ, HasDerivAt (fun ξ ↦ ∏ k ∈ t, (ξ - (k : ℂ))) d w := fun t ↦
        Finset.induction_on t ⟨0, by simpa using hasDerivAt_const w (1 : ℂ)⟩
          fun a t hat ⟨d, hd⟩ ↦ ⟨_, by
            simp_rw [Finset.prod_insert hat]
            exact ((hasDerivAt_id w).sub_const (a : ℂ)).mul hd⟩
      exact (hprod (l.support.erase j)).choose_spec.differentiableAt
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hP_diff.continuous.continuousOn
    let C : ℝ := max M 0
    have hP_bdd : ∀ w ∈ ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) * ‖P w‖ ≤ C := fun w hw ↦
      (mul_le_mul (by nlinarith [norm_nonneg w])
        ((hM w (ball_subset_closedBall hw)).trans (le_max_left M 0))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul C)
    let g := NormBlochSpace.ofBoundedDeriv P hP_diff.differentiableOn (le_max_right M 0) hP_bdd
    have heval : ∑ i ∈ l.support, l i * deriv g (i : ℂ) = 0 := by
      have h0 : (∑ i ∈ l.support, l i • blochAtom i.2 : BlochFreeSpace).1 g = 0 := by rw [hsum]; rfl
      rw [coe_sum_blochFreeSpace_apply] at h0
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h0
      change l i * deriv g (i : ℂ) = (l i • NormBlochSpace.derivEvalCLM i.2) g; rfl
    have hterm : ∀ i ∈ l.support, l i * deriv g (i : ℂ) = if i = j then l j * P (j : ℂ) else 0 :=
      fun i hi ↦ by
        rw [NormBlochSpace.deriv_ofBoundedDeriv_of_mem _ _ _ _ i.2]; split_ifs with hij
        · subst hij; rfl
        · rw [show P (i : ℂ) = 0 from
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, hi⟩) (sub_self _), mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' l.support j] at heval
    simp only [hj, ↓reduceIte] at heval
    exact (mul_eq_zero.mp heval).resolve_right <| Finset.prod_ne_zero_iff.mpr fun k hk ↦
      sub_ne_zero.mpr fun hjk ↦ (Finset.mem_erase.mp hk).1 (Subtype.ext hjk.symm)
  · exact Finsupp.notMem_support_iff.mp hj

/-- Canonical curve $\Gamma : \mathbb{C} \to \mathcal{G}(\mathbb{D})$ equal to `blochAtom hz` on
`z ∈ Metric.ball (0 : ℂ) 1` and `0` outside. -/
noncomputable def blochAtomCurve (z : ℂ) : BlochFreeSpace := by
  classical exact if hz : z ∈ ball (0 : ℂ) 1 then blochAtom hz else 0
/-- Definitional unfolding of `blochAtomCurve`. -/
lemma blochAtomCurve_def (z : ℂ) :
    blochAtomCurve z = by classical exact if hz : z ∈ ball (0 : ℂ) 1 then blochAtom hz else 0 := rfl
@[simp, grind =] lemma blochAtomCurve_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    blochAtomCurve z = blochAtom hz := by classical simp [blochAtomCurve_def, hz]
@[simp, grind =] lemma blochAtomCurve_of_notMem {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    blochAtomCurve z = 0 := by classical simp [blochAtomCurve_def, hz]

/-- The Bloch atom curve $\Gamma : \mathbb{D} \to \mathcal{G}(\mathbb{D})$ (`blochAtomCurve`) is
holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_blochAtomCurve : DifferentiableOn ℂ blochAtomCurve (ball (0 : ℂ) 1) := by
  intro a ha; let r : ℝ := (1 - ‖a‖) / 2; let R : ℝ := (1 + ‖a‖) / 2; let K : ℝ := (1 - R ^ 2)⁻¹
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hr : 0 < r := by dsimp [r]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have h1R : 0 < 1 - R ^ 2 := by dsimp [R]; nlinarith [norm_nonneg a]
  have hK : 0 < K := inv_pos.mpr h1R
  have hsub_R : closedBall a r ⊆ closedBall (0 : ℂ) R := fun ζ hζ ↦ by
    rw [mem_closedBall_zero_iff]; have hζa := mem_closedBall_iff_norm.mp hζ
    have htri : ‖ζ‖ ≤ ‖ζ - a‖ + ‖a‖ := by simpa using norm_add_le (ζ - a) a
    dsimp [r, R] at hζa ⊢; linarith
  have hsub_ball : closedBall a r ⊆ ball (0 : ℂ) 1 := hsub_R.trans (closedBall_subset_ball hR1)
  have hG_diff : ∀ g : NormBlochSpace ℂ, DifferentiableOn ℂ (deriv g) (closedBall a r) :=
    fun g ↦ (g.differentiableOn.deriv isOpen_ball).mono hsub_ball
  have hG_bdd : ∀ g : NormBlochSpace ℂ, ∀ ζ ∈ closedBall a r, ‖deriv g ζ‖ ≤ K * ‖g‖ :=
    fun g ζ hζ ↦ by
      have h1ζ : 1 - R ^ 2 ≤ 1 - ‖ζ‖ ^ 2 := by
        nlinarith [mem_closedBall_zero_iff.mp (hsub_R hζ), norm_nonneg ζ]
      rw [show K * ‖g‖ = ‖g‖ / (1 - R ^ 2) by dsimp [K]; ring, le_div_iff₀' h1R]
      exact (mul_le_mul_of_nonneg_right h1ζ (norm_nonneg _)).trans
        (g.one_sub_sq_mul_norm_deriv_le_norm (hsub_ball hζ))
  have h2pi_ne : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h2pi_norm : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hd2_bdd : ∀ g : NormBlochSpace ℂ, ‖deriv (deriv g) a‖ ≤ (K / r) * ‖g‖ := fun g ↦ by
    have hci := (hG_diff g).deriv_eq_smul_circleIntegral hr; simp only [smul_eq_mul] at hci
    rw [show deriv (deriv g) a =
        (2 * π * I : ℂ)⁻¹ * ∮ ζ in C(a, r), (1 / (ζ - a) ^ 2) * deriv g ζ by
      rw [hci, inv_mul_cancel_left₀ h2pi_ne], norm_mul, h2pi_norm]
    have hbd_sph : ∀ ζ ∈ sphere a r, ‖(1 / (ζ - a) ^ 2) * deriv g ζ‖ ≤ (K * ‖g‖) / r ^ 2 := by
      intro ζ hζ; rw [norm_mul, one_div, norm_inv, norm_pow, mem_sphere_iff_norm.mp hζ,
        inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hG_bdd g ζ (sphere_subset_closedBall hζ)) (sq_nonneg r)
    exact (mul_le_mul_of_nonneg_left
      (circleIntegral.norm_integral_le_of_norm_le_const hr.le hbd_sph)
      (by positivity)).trans_eq (by field_simp [Real.pi_pos.ne', hr.ne'])
  have hrem : ∀ w ∈ ball a (r / 2), ∀ g : NormBlochSpace ℂ,
      ‖deriv g w - deriv g a - (w - a) * deriv (deriv g) a‖ ≤
        (2 * K / r ^ 2) * ‖w - a‖ ^ 2 * ‖g‖ := fun w hw g ↦ by
    have hci_w := (hG_diff g).circleIntegral_sub_inv_smul (ball_subset_ball (by linarith) hw)
    have hci_a := (hG_diff g).circleIntegral_sub_inv_smul (mem_ball_self hr)
    have hci_d := (hG_diff g).deriv_eq_smul_circleIntegral hr
    simp only [smul_eq_mul] at hci_w hci_a hci_d
    have hne_a : ∀ ζ ∈ sphere a r, ζ - a ≠ 0 := fun ζ hζ h0 ↦ by
      have := mem_sphere_iff_norm.mp hζ; rw [h0, norm_zero] at this; linarith
    have hne_w : ∀ ζ ∈ sphere a r, ζ - w ≠ 0 := fun ζ hζ h0 ↦ by
      have h1 := mem_sphere_iff_norm.mp hζ; have h2 := mem_ball_iff_norm.mp hw
      rw [sub_eq_zero.mp h0] at h1; linarith
    have hG_cont : ContinuousOn (deriv g) (sphere a r) :=
      (hG_diff g).continuousOn.mono sphere_subset_closedBall
    let f₁ : ℂ → ℂ := fun ζ ↦ (ζ - w)⁻¹ * deriv g ζ
    let f₂ : ℂ → ℂ := fun ζ ↦ (ζ - a)⁻¹ * deriv g ζ
    let f₃ : ℂ → ℂ := fun ζ ↦ (w - a) * ((1 / (ζ - a) ^ 2) * deriv g ζ)
    have hint_w : CircleIntegrable f₁ a r :=
      (((continuousOn_id.sub continuousOn_const).inv₀ hne_w).mul hG_cont).circleIntegrable hr.le
    have hint_a : CircleIntegrable f₂ a r :=
      (((continuousOn_id.sub continuousOn_const).inv₀ hne_a).mul hG_cont).circleIntegrable hr.le
    have hint_wd : CircleIntegrable f₃ a r :=
      (continuousOn_const.mul ((continuousOn_const.div
        ((continuousOn_id.sub continuousOn_const).pow 2)
        fun ζ hζ ↦ pow_ne_zero 2 (hne_a ζ hζ)).mul hG_cont)).circleIntegrable hr.le
    have hlhs : (2 * π * I : ℂ) * (deriv g w - deriv g a - (w - a) * deriv (deriv g) a) =
        ∮ ζ in C(a, r), ((w - a) ^ 2 / ((ζ - w) * (ζ - a) ^ 2)) * deriv g ζ := by
      calc (2 * π * I : ℂ) * (deriv g w - deriv g a - (w - a) * deriv (deriv g) a)
          = (∮ ζ in C(a, r), f₁ ζ) - (∮ ζ in C(a, r), f₂ ζ) - (∮ ζ in C(a, r), f₃ ζ) := by
            dsimp only [f₁, f₂, f₃]
            rw [circleIntegral.integral_const_mul, hci_w, hci_a, hci_d]; ring
        _ = ∮ ζ in C(a, r), ((f₁ - f₂) ζ - f₃ ζ) := by
            rw [← circleIntegral.integral_sub hint_w hint_a]
            exact (circleIntegral.integral_sub (hint_w.sub hint_a) hint_wd).symm
        _ = ∮ ζ in C(a, r), ((w - a) ^ 2 / ((ζ - w) * (ζ - a) ^ 2)) * deriv g ζ :=
            circleIntegral.integral_congr hr.le fun ζ hζ ↦ by
              dsimp only [Pi.sub_apply, f₁, f₂, f₃]
              have h1 := hne_a ζ hζ; have h2 := hne_w ζ hζ; field_simp [h1, h2]; ring
    rw [show deriv g w - deriv g a - (w - a) * deriv (deriv g) a =
        (2 * π * I : ℂ)⁻¹ * ∮ ζ in C(a, r),
          ((w - a) ^ 2 / ((ζ - w) * (ζ - a) ^ 2)) * deriv g ζ by
      rw [← hlhs, inv_mul_cancel_left₀ h2pi_ne], norm_mul, h2pi_norm]
    have hbd_sph : ∀ ζ ∈ sphere a r,
        ‖((w - a) ^ 2 / ((ζ - w) * (ζ - a) ^ 2)) * deriv g ζ‖ ≤
          (‖w - a‖ ^ 2 / ((r / 2) * r ^ 2)) * (K * ‖g‖) := fun ζ hζ ↦ by
      have hζr : ‖ζ - a‖ = r := mem_sphere_iff_norm.mp hζ
      have hζw : r / 2 ≤ ‖ζ - w‖ := by
        have htri : ‖ζ - a‖ ≤ ‖ζ - w‖ + ‖w - a‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (ζ - w) (w - a)
        linarith [mem_ball_iff_norm.mp hw]
      rw [norm_mul, norm_div, norm_pow, norm_mul, norm_pow, hζr]
      exact mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_right hζw (sq_nonneg r)))
        (hG_bdd g ζ (sphere_subset_closedBall hζ)) (norm_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_left
      (circleIntegral.norm_integral_le_of_norm_le_const hr.le hbd_sph)
      (by positivity)).trans_eq (by field_simp [Real.pi_pos.ne', hr.ne'])
  let d2 : StrongDual ℂ (NormBlochSpace ℂ) := LinearMap.mkContinuous
    { toFun := fun g ↦ deriv (deriv g) a
      map_add' := fun f g ↦ by
        rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds ha, fun w hw ↦ f.deriv_add_of_mem g hw⟩)]
        exact (((f.differentiableOn.deriv isOpen_ball).differentiableAt
            (isOpen_ball.mem_nhds ha)).hasDerivAt.add
          ((g.differentiableOn.deriv isOpen_ball).differentiableAt
            (isOpen_ball.mem_nhds ha)).hasDerivAt).deriv
      map_smul' := fun c g ↦ by
        rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds ha, fun w hw ↦ g.deriv_smul_of_mem c hw⟩)]
        exact (((g.differentiableOn.deriv isOpen_ball).differentiableAt
          (isOpen_ball.mem_nhds ha)).hasDerivAt.const_smul c).deriv } (K / r) hd2_bdd
  have hd2_mem : d2 ∈ blochMoleculeSubmodule.topologicalClosure := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε; have hCpos : 0 < 2 * K / r ^ 2 := by positivity
    let δ : ℝ := min (r / 4) (ε / (2 * (2 * K / r ^ 2)))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_r : δ < r / 2 := (min_le_left _ _).trans_lt (by linarith)
    let w : ℂ := a + (δ : ℂ); have hwa_sub : w - a = (δ : ℂ) := by simp [w]
    have hwa_norm : ‖w - a‖ = δ := by rw [hwa_sub, Complex.norm_of_nonneg hδ_pos.le]
    have hw_ball : w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      have htri : ‖w‖ ≤ ‖w - a‖ + ‖a‖ := by simpa using norm_add_le (w - a) a
      dsimp [r] at hδ_r; linarith
    let γ :=
      ((w - a)⁻¹ : ℂ) • (NormBlochSpace.derivEvalCLM hw_ball - NormBlochSpace.derivEvalCLM ha)
    refine ⟨γ, Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.subset_span ⟨w, hw_ball, rfl⟩) (Submodule.subset_span ⟨a, ha, rfl⟩)), ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hop : ‖γ - d2‖ ≤ (2 * K / r ^ 2) * δ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ by
        have hwa_ne : w - a ≠ 0 := by rw [hwa_sub]; exact Complex.ofReal_ne_zero.mpr hδ_pos.ne'
        have hval :
            (γ - d2) g = (w - a)⁻¹ * (deriv g w - deriv g a - (w - a) * deriv (deriv g) a) := by
          change (w - a)⁻¹ * (deriv g w - deriv g a) - deriv (deriv g) a = _; field_simp [hwa_ne]
        have hr_w := hrem w (by rw [mem_ball_iff_norm, hwa_norm]; exact hδ_r) g
        rw [hwa_norm] at hr_w; rw [hval, norm_mul, norm_inv, hwa_norm]
        exact (mul_le_mul_of_nonneg_left hr_w (inv_nonneg.mpr hδ_pos.le)).trans_eq
          (by field_simp [hδ_pos.ne'])
    exact (hop.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hCpos.le).trans_eq
      (by field_simp [hCpos.ne']))).trans_lt (half_lt_self hε)
  let γ' : BlochFreeSpace := ⟨d2, hd2_mem⟩
  suffices HasDerivAt blochAtomCurve γ' a from this.differentiableAt.differentiableWithinAt
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun w : ℂ ↦ ‖w - a‖ ^ 2) ?_ (by
    rw [Asymptotics.isLittleO_iff]; intro c hc; filter_upwards [Metric.ball_mem_nhds a hc] with w hw
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (mem_ball_iff_norm.mp hw).le (norm_nonneg _))
  rw [Asymptotics.isBigO_iff]; refine ⟨2 * K / r ^ 2, ?_⟩
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hr))] with w hw
  have hw_ball : w ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; have h1 := mem_ball_iff_norm.mp hw
    have htri : ‖w‖ ≤ ‖w - a‖ + ‖a‖ := by simpa using norm_add_le (w - a) a
    dsimp [r] at h1; linarith
  rw [blochAtomCurve_of_mem hw_ball, blochAtomCurve_of_mem ha, Real.norm_of_nonneg (sq_nonneg _)]
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ hrem w hw g

/-- Canonical isometric linear equivalence $\widehat{\mathcal{B}}(\mathbb{D}) \simeq
\mathcal{G}(\mathbb{D})^*$ identifying `NormBlochSpace ℂ` with `StrongDual ℂ BlochFreeSpace`. -/
noncomputable def normBlochDualFreeEquiv :
    NormBlochSpace ℂ ≃ₗᵢ[ℂ] StrongDual ℂ BlochFreeSpace where
  toFun g := LinearMap.mkContinuous
    ({ toFun := fun γ : BlochFreeSpace ↦ γ.1 g, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : BlochFreeSpace →ₗ[ℂ] ℂ)
    ‖g‖ fun γ ↦ by have h := γ.1.le_opNorm g; change ‖γ.1 g‖ ≤ ‖g‖ * ‖γ.1‖; linarith
  invFun ψ := NormBlochSpace.ofBoundedDeriv (fun z ↦ ψ (blochAtomCurve z))
    (ψ.differentiable.comp_differentiableOn differentiableOn_blochAtomCurve) (norm_nonneg ψ)
    fun z hz ↦ by
      rw [blochAtomCurve_of_mem hz]
      have h := ψ.le_opNorm (blochAtom hz); rw [norm_blochAtom hz] at h
      exact (mul_le_mul_of_nonneg_left h (one_sub_sq_pos hz).le).trans_eq
        (by field_simp [(one_sub_sq_pos hz).ne'])
  map_add' f g := by ext γ; exact map_add γ.1 f g
  map_smul' c g := by ext γ; exact map_smul γ.1 c g
  left_inv g := NormBlochSpace.ext_of_deriv_eq fun z hz ↦ by
    rw [NormBlochSpace.deriv_ofBoundedDeriv_of_mem _ _ _ _ hz, blochAtomCurve_of_mem hz]; rfl
  right_inv ψ := BlochFreeSpace.ext_clm fun z hz ↦ by
    change deriv (NormBlochSpace.ofBoundedDeriv _ _ _ _) z = ψ (blochAtom hz)
    rw [NormBlochSpace.deriv_ofBoundedDeriv_of_mem _ _ _ _ hz, blochAtomCurve_of_mem hz]
  norm_map' g := by
    dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg g) _) <|
      (g.norm_le_iff).mpr fun z hz ↦ ?_
    let ev : StrongDual ℂ BlochFreeSpace := LinearMap.mkContinuous
      ({ toFun := fun γ : BlochFreeSpace ↦ γ.1 g, map_add' := fun _ _ ↦ rfl,
         map_smul' := fun _ _ ↦ rfl } : BlochFreeSpace →ₗ[ℂ] ℂ) ‖g‖
      (fun γ ↦ by have h := γ.1.le_opNorm g; change ‖γ.1 g‖ ≤ ‖g‖ * ‖γ.1‖; linarith)
    have h := ev.le_opNorm (blochAtom hz); rw [norm_blochAtom hz] at h
    exact (mul_le_mul_of_nonneg_left h (one_sub_sq_pos hz).le).trans_eq
      (by dsimp only [ev]; field_simp [(one_sub_sq_pos hz).ne'])
/-- Evaluation of `normBlochDualFreeEquiv g` at `γ : BlochFreeSpace` is `γ.1 g`. -/
lemma normBlochDualFreeEquiv_apply (g : NormBlochSpace ℂ) (γ : BlochFreeSpace) :
    normBlochDualFreeEquiv g γ = γ.1 g := rfl
@[simp, grind =] lemma normBlochDualFreeEquiv_apply_blochAtom (g : NormBlochSpace ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : normBlochDualFreeEquiv g (blochAtom hz) = deriv g z := rfl
@[simp] lemma deriv_normBlochDualFreeEquiv_symm_of_mem (ψ : StrongDual ℂ BlochFreeSpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : deriv (normBlochDualFreeEquiv.symm ψ) z = ψ (blochAtom hz) := by
  rw [← normBlochDualFreeEquiv_apply_blochAtom (normBlochDualFreeEquiv.symm ψ) hz,
    LinearIsometryEquiv.apply_symm_apply]

section Linearization
private lemma denseRange_blochAtomLinearComb :
    DenseRange (Finsupp.linearCombination ℂ (fun z : ball (0 : ℂ) 1 ↦ blochAtom z.2)) := by
  have hrange : Set.range (Finsupp.linearCombination ℂ (fun z : ball (0 : ℂ) 1 ↦ blochAtom z.2)) =
      (blochAtomSubmodule : Set BlochFreeSpace) := by
    rw [← LinearMap.coe_range, Finsupp.range_linearCombination, blochAtomSubmodule_def]
  rw [DenseRange, hrange]; exact dense_span_blochAtom

private lemma norm_blochDerivLinearComb_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : NormBlochSpace X) (m : ball (0 : ℂ) 1 →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (fun z : ball (0 : ℂ) 1 ↦ deriv f z.1) m‖ ≤
      ‖f‖ * ‖Finsupp.linearCombination ℂ (fun z : ball (0 : ℂ) 1 ↦ blochAtom z.2) m‖ := by
  let u := Finsupp.linearCombination ℂ (fun z : ball (0 : ℂ) 1 ↦ blochAtom z.2) m
  refine NormedSpace.norm_le_dual_bound ℂ _ (mul_nonneg (norm_nonneg f) (norm_nonneg u)) fun ℓ ↦ ?_
  let g : NormBlochSpace ℂ := NormBlochSpace.postcompCLM ℓ f
  have hpair :
      ℓ (Finsupp.linearCombination ℂ (fun z : ball (0 : ℂ) 1 ↦ deriv f z.1) m) = u.1 g := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    change ∑ z ∈ m.support, ℓ (m z • deriv f z.1) =
      (∑ z ∈ m.support, m z • blochAtom z.2 : BlochFreeSpace).1 g
    rw [coe_sum_blochFreeSpace_apply]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    change m z * ℓ (deriv f z.1) = (m z • NormBlochSpace.derivEvalCLM z.2) g
    change m z * ℓ (deriv f z.1) = m z * NormBlochSpace.derivEvalCLM z.2 g
    rw [NormBlochSpace.derivEvalCLM_apply, NormBlochSpace.deriv_postcompCLM_of_mem ℓ f z.2]
  rw [hpair]
  calc ‖u.1 g‖ ≤ ‖u.1‖ * ‖g‖ := u.1.le_opNorm g
    _ ≤ ‖u‖ * (‖ℓ‖ * ‖f‖) := mul_le_mul_of_nonneg_left
        (NormBlochSpace.norm_postcompCLM_apply_le ℓ f) (norm_nonneg u)
    _ = ‖f‖ * ‖u‖ * ‖ℓ‖ := by ring

/-- Continuous linear operator `BlochFreeSpace →L[ℂ] X` linearizing `f : NormBlochSpace X` on
Bloch atoms (`blochAtom hz ↦ deriv f z`). -/
noncomputable def NormBlochSpace.linearizeCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (f : NormBlochSpace X) : BlochFreeSpace →L[ℂ] X :=
  (Finsupp.linearCombination ℂ (fun w : ball (0 : ℂ) 1 ↦ deriv f w.1)).extendOfNorm
    (Finsupp.linearCombination ℂ (fun w : ball (0 : ℂ) 1 ↦ blochAtom w.2))

private lemma linearizeCLM_apply_blochAtom {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (f : NormBlochSpace X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f.linearizeCLM (blochAtom hz) = deriv f z := by
  have heq : blochAtom hz = Finsupp.linearCombination ℂ (fun w : ball (0 : ℂ) 1 ↦ blochAtom w.2)
      (Finsupp.single ⟨z, hz⟩ 1) := by simp
  rw [NormBlochSpace.linearizeCLM, heq, LinearMap.extendOfNorm_eq denseRange_blochAtomLinearComb
    ⟨‖f‖, norm_blochDerivLinearComb_le f⟩]; simp

/-- Canonical isometric linearization equivalence $\widehat{\mathcal{B}}(\mathbb{D}, X) \simeq
\mathcal{L}(\mathcal{G}(\mathbb{D}), X)$ sending `f : NormBlochSpace X` to the unique operator
`S_f : BlochFreeSpace →L[ℂ] X` with `S_f (blochAtom hz) = deriv f z` for `z ∈ ball (0 : ℂ) 1`. -/
noncomputable def normBlochLinearizeEquiv (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] : NormBlochSpace X ≃ₗᵢ[ℂ] (BlochFreeSpace →L[ℂ] X) where
  toFun := NormBlochSpace.linearizeCLM
  invFun T := NormBlochSpace.ofBoundedDeriv (fun z ↦ T (blochAtomCurve z))
    (T.differentiable.comp_differentiableOn differentiableOn_blochAtomCurve) (norm_nonneg T)
    fun z hz ↦ by
      rw [blochAtomCurve_of_mem hz]
      have h := T.le_opNorm (blochAtom hz); rw [norm_blochAtom hz] at h
      exact (mul_le_mul_of_nonneg_left h (one_sub_sq_pos hz).le).trans_eq
        (by field_simp [(one_sub_sq_pos hz).ne'])
  map_add' f g := BlochFreeSpace.ext_clm fun z hz ↦ by
    change (f + g).linearizeCLM (blochAtom hz) =
      f.linearizeCLM (blochAtom hz) + g.linearizeCLM (blochAtom hz)
    rw [linearizeCLM_apply_blochAtom, linearizeCLM_apply_blochAtom,
      linearizeCLM_apply_blochAtom, f.deriv_add_of_mem g hz]
  map_smul' c f := BlochFreeSpace.ext_clm fun z hz ↦ by
    change (c • f).linearizeCLM (blochAtom hz) = c • f.linearizeCLM (blochAtom hz)
    rw [linearizeCLM_apply_blochAtom, linearizeCLM_apply_blochAtom, f.deriv_smul_of_mem c hz]
  left_inv f := NormBlochSpace.ext_of_deriv_eq fun z hz ↦ by
    rw [NormBlochSpace.deriv_ofBoundedDeriv_of_mem _ _ _ _ hz, blochAtomCurve_of_mem hz,
      linearizeCLM_apply_blochAtom f hz]
  right_inv T := BlochFreeSpace.ext_clm fun z hz ↦ by
    rw [linearizeCLM_apply_blochAtom _ hz, NormBlochSpace.deriv_ofBoundedDeriv_of_mem _ _ _ _ hz,
      blochAtomCurve_of_mem hz]
  norm_map' f := by
    dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    refine le_antisymm (LinearMap.opNorm_extendOfNorm_le denseRange_blochAtomLinearComb
      (norm_nonneg f) (norm_blochDerivLinearComb_le f)) <| (f.norm_le_iff).mpr fun z hz ↦ ?_
    have h := f.linearizeCLM.le_opNorm (blochAtom hz)
    rw [linearizeCLM_apply_blochAtom f hz, norm_blochAtom hz] at h
    exact (mul_le_mul_of_nonneg_left h (one_sub_sq_pos hz).le).trans_eq
      (by field_simp [(one_sub_sq_pos hz).ne'])
@[simp, grind =] lemma normBlochLinearizeEquiv_apply_blochAtom {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (f : NormBlochSpace X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    normBlochLinearizeEquiv X f (blochAtom hz) = deriv f z := linearizeCLM_apply_blochAtom f hz
@[simp] lemma deriv_normBlochLinearizeEquiv_symm_of_mem {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (T : BlochFreeSpace →L[ℂ] X) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv ((normBlochLinearizeEquiv X).symm T) z = T (blochAtom hz) := by
  rw [← normBlochLinearizeEquiv_apply_blochAtom ((normBlochLinearizeEquiv X).symm T) hz,
    LinearIsometryEquiv.apply_symm_apply]
end Linearization
end BlochFree
end Papers.arxiv_2308_03491
