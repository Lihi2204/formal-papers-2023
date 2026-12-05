module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Taimur Rahman,
   "Generalized weighted composition-differentiation operators on weighted Bergman spaces",
   arXiv:2308.13197 (v1), https://arxiv.org/abs/2308.13197. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.BergmanProjection
public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman
public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Basic

import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanComposition
import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanDensity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Weighted Bergman Hilbert Spaces, Reproducing Kernels, Conjugations, and Adjoint Formulas

Constructs the weighted Bergman Hilbert space $\mathcal{A}^2_\alpha(\mathbb{D})$
(`WeightedBergmanHilbert α`, $\alpha > -1$) on `Metric.ball (0 : ℂ) 1` with probability measure
$\mathrm{d}A_\alpha(z) = (\alpha + 1)(1 - |z|^2)^\alpha\,\mathrm{d}A(z)$
(`normalizedBergmanMeasure α`), Pochhammer weights $p_n$, monomial Hilbert basis
(`orthonormalBasis α`), reproducing kernels $K_w$ (`reproducingKernel`) and $K^{[n]}_w$
(`derivReproducingKernel`), conjugations $\mathcal{C}_{\mu,\eta}$ (`weightedBergmanConj`), and
operators $D_{n,\psi,\phi}$ and $L_{n,\psi,\phi} = \sum_{k=1}^n c_k D_{k,\psi_k,\phi}$ with their
adjoint formulas and boundedness criteria under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_13197.normalizedBergmanMeasure`,
  `Papers.arxiv_2308_13197.WeightedBergmanHilbert`, `Papers.arxiv_2308_13197.monomial`,
  `Papers.arxiv_2308_13197.orthonormalBasis`: measure, Hilbert space, and monomial basis.
* `Papers.arxiv_2308_13197.one_sub_mem_slitPlane_of_norm_lt_one`,
  `Papers.arxiv_2308_13197.one_sub_ne_zero_of_norm_lt_one`,
  `Papers.arxiv_2308_13197.iteratedDeriv_one_sub_mul_cpow_neg`,
  `Papers.arxiv_2308_13197.reproducingKernel`, `Papers.arxiv_2308_13197.derivReproducingKernel`,
  `Papers.arxiv_2308_13197.inner_reproducingKernel`,
  `Papers.arxiv_2308_13197.inner_derivReproducingKernel`,
  `Papers.arxiv_2308_13197.eq_of_eq_on_reproducingKernel`: kernels $K_w$, $K^{[n]}_w$, density.
* `Papers.arxiv_2308_13197.weightedBergmanConj`,
  `Papers.arxiv_2308_13197.weightedCompDiffOp`, `Papers.arxiv_2308_13197.genWeightedCompDiffOp`,
  `Papers.arxiv_2308_13197.adjoint_weightedCompDiffOp_reproducingKernel`,
  `Papers.arxiv_2308_13197.adjoint_genWeightedCompDiffOp_reproducingKernel`: conjugations,
  operators, and reproducing-kernel adjoint formulas.

## Source correspondence

* Section 1 (`main.tex`, lines 260--299): $\mathcal{A}^2_\alpha$,
  $K_w$, $D_{n,\phi}$, $D_{n,\psi,\phi}$, Remark 1.1, and $L_{n,\psi,\phi}$.
* Section 2 (`main.tex`, lines 306--350): $K^{[n]}_w$, $\gamma_n$,
  $\mathcal{C}_{\mu,\eta}$, Lemma 2.1, and Lemma 2.2.

## Formalization Notes

None in this module (the typographical $\frac{1}{2\pi}\int_0^{2\pi}$ on line 262 of `main.tex` is
superseded by $\langle f, g \rangle = \int_{\mathbb{D}} f(w)\overline{g(w)}\,\mathrm{d}A_\alpha(w)$
on line 266).
-/

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open PaperLib
open scoped ComplexConjugate ComplexInnerProductSpace ENNReal InnerProductSpace Real

namespace Papers.arxiv_2308_13197

@[expose] public section
noncomputable section

/-! ### 1. Probability-Normalized Weighted Bergman Measure and Hilbert Space -/

/-- The probability-normalized weighted area measure
$\mathrm{d}A_\alpha(z) = (\alpha + 1)(1 - |z|^2)^\alpha\,\mathrm{d}A(z)$ on the unit disc. -/
def normalizedBergmanMeasure (α : ℝ) : Measure ℂ :=
  ENNReal.ofReal (α + 1) • Complex.weightedDiskAreaMeasure α
/-- Definitional expansion of `normalizedBergmanMeasure`. -/
theorem normalizedBergmanMeasure_def (α : ℝ) :
    normalizedBergmanMeasure α = ENNReal.ofReal (α + 1) • Complex.weightedDiskAreaMeasure α := rfl

/-- For `-1 < α`, `normalizedBergmanMeasure α` is a probability measure on `ℂ`. -/
instance instIsProbabilityMeasureNormalizedBergmanMeasure (α : ℝ) [Fact (-1 < α)] :
    IsProbabilityMeasure (normalizedBergmanMeasure α) :=
  ⟨by
    have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
    rw [normalizedBergmanMeasure_def, smul_apply, smul_eq_mul,
      Complex.weightedDiskAreaMeasure_univ, ← ENNReal.ofReal_mul hα1.le,
      mul_one_div_cancel hα1.ne', ENNReal.ofReal_one]⟩

/-- Bochner integration against `normalizedBergmanMeasure α` scales integration against
`Complex.weightedDiskAreaMeasure α` by `α + 1` for `-1 < α`. -/
theorem integral_normalizedBergmanMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) [Fact (-1 < α)] (g : ℂ → E) :
    ∫ z, g z ∂normalizedBergmanMeasure α =
      (α + 1) • ∫ z, g z ∂Complex.weightedDiskAreaMeasure α := by
  rw [normalizedBergmanMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith [(Fact.out : -1 < α)])]

/-- Almost every point under `normalizedBergmanMeasure α` lies in `Metric.ball (0 : ℂ) 1`. -/
theorem ae_mem_ball_normalizedBergmanMeasure (α : ℝ) :
    ∀ᵐ z ∂normalizedBergmanMeasure α, z ∈ ball (0 : ℂ) 1 := by
  rw [ae_iff, normalizedBergmanMeasure_def, smul_apply,
    ae_iff.mp (Complex.ae_mem_ball_weightedDiskAreaMeasure α), smul_zero]

private lemma aestronglyMeasurable_normalizedBergmanMeasure_of_continuousOn {α : ℝ} {g : ℂ → ℂ}
    (hg : ContinuousOn g (ball (0 : ℂ) 1)) :
    AEStronglyMeasurable g (normalizedBergmanMeasure α) :=
  (Complex.aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn hg).smul_measure _

/-- The probability-normalized weighted Bergman Hilbert space $\mathcal{A}^2_\alpha(\mathbb{D})$ of
holomorphic functions on `Metric.ball (0 : ℂ) 1` (extended by `0` outside the open unit disc) that
are square-integrable with respect to `normalizedBergmanMeasure α`. -/
structure WeightedBergmanHilbert (α : ℝ) where
  /-- Wrap an element of `Complex.DiskWeightedBergmanSpace 2 α` into `WeightedBergmanHilbert α`. -/
  ofDiskSpace ::
  /-- Underlying element of `Complex.DiskWeightedBergmanSpace 2 α`. -/
  toDiskSpace : Complex.DiskWeightedBergmanSpace 2 α

namespace WeightedBergmanHilbert
section BasicAPI
variable {α : ℝ}

/-- `FunLike` instance viewing an element of `WeightedBergmanHilbert α` as a function `ℂ → ℂ`. -/
instance instFunLike : FunLike (WeightedBergmanHilbert α) ℂ ℂ where
  coe f := f.toDiskSpace
  coe_injective f g h := by cases f; cases g; congr 1; exact DFunLike.coe_injective h

@[simp, grind =] theorem coe_ofDiskSpace (f : Complex.DiskWeightedBergmanSpace 2 α) (z : ℂ) :
    (ofDiskSpace f) z = f z := rfl
@[simp, grind =] theorem toDiskSpace_apply (f : WeightedBergmanHilbert α) (z : ℂ) :
    f.toDiskSpace z = f z := rfl
/-- `toDiskSpace` is injective. -/
theorem toDiskSpace_injective : Function.Injective (@toDiskSpace α) :=
  fun f g h ↦ by cases f; cases g; cases h; rfl
/-- Two elements of `WeightedBergmanHilbert α` agree iff they agree on `Metric.ball (0 : ℂ) 1`. -/
@[ext] theorem ext {f g : WeightedBergmanHilbert α} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g :=
  toDiskSpace_injective (Complex.DiskWeightedBergmanSpace.ext h)
/-- Every element of `WeightedBergmanHilbert α` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : WeightedBergmanHilbert α) : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
  f.toDiskSpace.differentiableOn
/-- Every element of `WeightedBergmanHilbert α` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : WeightedBergmanHilbert α) : ContinuousOn f (ball (0 : ℂ) 1) :=
  f.toDiskSpace.continuousOn
/-- Every element of `WeightedBergmanHilbert α` is analytic at any `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem analyticAt (f : WeightedBergmanHilbert α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    AnalyticAt ℂ f z := f.toDiskSpace.analyticAt hz
/-- Every element of `WeightedBergmanHilbert α` is analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd (f : WeightedBergmanHilbert α) : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) :=
  f.toDiskSpace.analyticOnNhd
/-- Every element of `WeightedBergmanHilbert α` vanishes outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] theorem eq_zero_of_notMem (f : WeightedBergmanHilbert α) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : f z = 0 := f.toDiskSpace.eq_zero_of_notMem hz

/-- Zero element of `WeightedBergmanHilbert α`. -/
instance instZero : Zero (WeightedBergmanHilbert α) := ⟨ofDiskSpace 0⟩
/-- Addition on `WeightedBergmanHilbert α`. -/
instance instAdd : Add (WeightedBergmanHilbert α) :=
  ⟨fun f g ↦ ofDiskSpace (f.toDiskSpace + g.toDiskSpace)⟩
/-- Negation on `WeightedBergmanHilbert α`. -/
instance instNeg : Neg (WeightedBergmanHilbert α) := ⟨fun f ↦ ofDiskSpace (-f.toDiskSpace)⟩
/-- Subtraction on `WeightedBergmanHilbert α`. -/
instance instSub : Sub (WeightedBergmanHilbert α) :=
  ⟨fun f g ↦ ofDiskSpace (f.toDiskSpace - g.toDiskSpace)⟩
/-- Complex scalar multiplication on `WeightedBergmanHilbert α`. -/
instance instSMulComplex : SMul ℂ (WeightedBergmanHilbert α) :=
  ⟨fun c f ↦ ofDiskSpace (c • f.toDiskSpace)⟩
@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : WeightedBergmanHilbert α) z = 0 := rfl
@[simp, grind =] theorem add_apply (f g : WeightedBergmanHilbert α) (z : ℂ) :
    (f + g) z = f z + g z := rfl
@[simp, grind =] theorem neg_apply (f : WeightedBergmanHilbert α) (z : ℂ) : (-f) z = -f z := rfl
@[simp, grind =] theorem sub_apply (f g : WeightedBergmanHilbert α) (z : ℂ) :
    (f - g) z = f z - g z := rfl
@[simp, grind =] theorem smul_apply (c : ℂ) (f : WeightedBergmanHilbert α) (z : ℂ) :
    (c • f) z = c * f z := rfl
@[simp] theorem toDiskSpace_zero : (0 : WeightedBergmanHilbert α).toDiskSpace = 0 := rfl
@[simp] theorem toDiskSpace_add (f g : WeightedBergmanHilbert α) :
    (f + g).toDiskSpace = f.toDiskSpace + g.toDiskSpace := rfl
@[simp] theorem toDiskSpace_neg (f : WeightedBergmanHilbert α) :
    (-f).toDiskSpace = -f.toDiskSpace := rfl
@[simp] theorem toDiskSpace_sub (f g : WeightedBergmanHilbert α) :
    (f - g).toDiskSpace = f.toDiskSpace - g.toDiskSpace := rfl
@[simp] theorem toDiskSpace_smul (c : ℂ) (f : WeightedBergmanHilbert α) :
    (c • f).toDiskSpace = c • f.toDiskSpace := rfl
/-- `AddCommGroup` structure on `WeightedBergmanHilbert α`. -/
instance instAddCommGroup : AddCommGroup (WeightedBergmanHilbert α) where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
/-- Complex `Module` structure on `WeightedBergmanHilbert α`. -/
instance instModuleComplex : Module ℂ (WeightedBergmanHilbert α) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [mul_add]
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp
end BasicAPI
section HilbertStructure
/-- Every element of `WeightedBergmanHilbert α` lies in `MemLp _ 2 (normalizedBergmanMeasure α)`. -/
theorem memLp {α : ℝ} (f : WeightedBergmanHilbert α) :
    MemLp (f : ℂ → ℂ) 2 (normalizedBergmanMeasure α) := by
  have hm : MemLp (f : ℂ → ℂ) 2 (Complex.weightedDiskAreaMeasure α) := by
    change MemLp (f.toDiskSpace : ℂ → ℂ) 2 (Complex.weightedDiskAreaMeasure α)
    simpa [ENNReal.ofReal_ofNat] using f.toDiskSpace.memLp
  exact hm.smul_measure ENNReal.ofReal_ne_top
private lemma memLp_weightedDiskAreaMeasure_of_memLp {α : ℝ} [Fact (-1 < α)] {f : ℂ → ℂ}
    (hm : MemLp f 2 (normalizedBergmanMeasure α)) :
    MemLp f (ENNReal.ofReal 2) (Complex.weightedDiskAreaMeasure α) := by
  have hc : ENNReal.ofReal (α + 1) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by linarith [(Fact.out : -1 < α)])).ne'
  have heq : Complex.weightedDiskAreaMeasure α =
      (ENNReal.ofReal (α + 1))⁻¹ • normalizedBergmanMeasure α := by
    rw [normalizedBergmanMeasure_def, smul_smul,
      ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top, one_smul]
  rw [ENNReal.ofReal_ofNat, heq]; exact hm.smul_measure (ENNReal.inv_ne_top.mpr hc)
/-- Construct an element of `WeightedBergmanHilbert α` from a holomorphic `L^2` function on
`Metric.ball (0 : ℂ) 1`. -/
def mkOfDifferentiableOn (α : ℝ) [Fact (-1 < α)] (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f 2 (normalizedBergmanMeasure α)) : WeightedBergmanHilbert α :=
  ofDiskSpace (Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn 2 α f hf
    (by exact memLp_weightedDiskAreaMeasure_of_memLp hm))
/-- Definitional expansion of `WeightedBergmanHilbert.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (α : ℝ) [Fact (-1 < α)] (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f 2 (normalizedBergmanMeasure α)) (z : ℂ) :
    mkOfDifferentiableOn α f hf hm z = (ball (0 : ℂ) 1).indicator f z := rfl
@[simp, grind =] theorem mkOfDifferentiableOn_apply_of_mem (α : ℝ) [Fact (-1 < α)] (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f 2 (normalizedBergmanMeasure α)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn α f hf hm z = f z := indicator_of_mem hz f
/-- Underlying linear embedding into `Lp ℂ 2 (normalizedBergmanMeasure α)`. -/
def toLpLinearMap (α : ℝ) :
    WeightedBergmanHilbert α →ₗ[ℂ] Lp ℂ 2 (normalizedBergmanMeasure α) where
  toFun f := f.memLp.toLp f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (f + g).memLp,
      Lp.coeFn_add (f.memLp.toLp f) (g.memLp.toLp g),
      MemLp.coeFn_toLp f.memLp, MemLp.coeFn_toLp g.memLp] with z hfg hadd hf hg
    rw [hfg, hadd, Pi.add_apply, hf, hg]; rfl
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (c • f).memLp,
      Lp.coeFn_smul c (f.memLp.toLp f), MemLp.coeFn_toLp f.memLp] with z hcf hsmul hf
    rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf]; rfl
private theorem toLpLinearMap_injective (α : ℝ) [Fact (-1 < α)] :
    Function.Injective (toLpLinearMap α) := by
  intro f g hfg
  have hc : ENNReal.ofReal (α + 1) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by linarith [(Fact.out : -1 < α)])).ne'
  have hcoe := congrArg (fun u : Lp ℂ 2 (normalizedBergmanMeasure α) ↦ (u : ℂ → ℂ)) hfg
  have hae_norm : (f : ℂ → ℂ) =ᵐ[normalizedBergmanMeasure α] (g : ℂ → ℂ) := by
    filter_upwards [MemLp.coeFn_toLp f.memLp, MemLp.coeFn_toLp g.memLp] with z hf hg
    rw [← hf, ← hg]; exact congrFun hcoe z
  have hae_w : (f : ℂ → ℂ) =ᵐ[Complex.weightedDiskAreaMeasure α] (g : ℂ → ℂ) := by
    rw [Filter.EventuallyEq, ae_iff] at hae_norm ⊢
    rw [normalizedBergmanMeasure_def, _root_.smul_apply, smul_eq_mul, mul_eq_zero] at hae_norm
    exact hae_norm.resolve_left hc
  apply toDiskSpace_injective
  apply Complex.DiskWeightedBergmanSpace.toLpLinearMap_injective 2 α
  apply Lp.ext
  filter_upwards [f.toDiskSpace.toLp_coeFn_ae, g.toDiskSpace.toLp_coeFn_ae, hae_w]
    with z hf hg hfg_z
  change ((Complex.DiskWeightedBergmanSpace.toLp 2 α f.toDiskSpace :
      Lp ℂ (ENNReal.ofReal 2) (Complex.weightedDiskAreaMeasure α)) : ℂ → ℂ) z =
    ((Complex.DiskWeightedBergmanSpace.toLp 2 α g.toDiskSpace :
      Lp ℂ (ENNReal.ofReal 2) (Complex.weightedDiskAreaMeasure α)) : ℂ → ℂ) z
  rw [hf, hg]; exact hfg_z
/-- `NormedAddCommGroup` structure on `WeightedBergmanHilbert α` induced by `Lp ℂ 2`. -/
instance instNormedAddCommGroup (α : ℝ) [Fact (-1 < α)] :
    NormedAddCommGroup (WeightedBergmanHilbert α) :=
  NormedAddCommGroup.induced (WeightedBergmanHilbert α) (Lp ℂ 2 (normalizedBergmanMeasure α))
    (toLpLinearMap α).toAddMonoidHom (by exact toLpLinearMap_injective α)
/-- Complex `NormedSpace` structure on `WeightedBergmanHilbert α`. -/
instance instNormedSpace (α : ℝ) [Fact (-1 < α)] : NormedSpace ℂ (WeightedBergmanHilbert α) :=
  NormedSpace.induced ℂ (WeightedBergmanHilbert α)
    (Lp ℂ 2 (normalizedBergmanMeasure α)) (toLpLinearMap α)
/-- Canonical linear isometric embedding into `Lp ℂ 2 (normalizedBergmanMeasure α)`. -/
def toLp (α : ℝ) [Fact (-1 < α)] :
    WeightedBergmanHilbert α →ₗᵢ[ℂ] Lp ℂ 2 (normalizedBergmanMeasure α) where
  toLinearMap := toLpLinearMap α
  norm_map' _ := rfl
/-- Definitional expansion of `WeightedBergmanHilbert.toLp`. -/
theorem toLp_def {α : ℝ} [Fact (-1 < α)] (f : WeightedBergmanHilbert α) :
    toLp α f = f.memLp.toLp f := rfl
/-- `toLp α f` agrees almost everywhere with `f` under `normalizedBergmanMeasure α`. -/
theorem toLp_coeFn_ae {α : ℝ} [Fact (-1 < α)] (f : WeightedBergmanHilbert α) :
    (toLp α f : ℂ → ℂ) =ᵐ[normalizedBergmanMeasure α] f := f.memLp.coeFn_toLp
/-- Inner product on `WeightedBergmanHilbert α` induced by `Lp ℂ 2 (normalizedBergmanMeasure α)`. -/
instance instInner (α : ℝ) [Fact (-1 < α)] : Inner ℂ (WeightedBergmanHilbert α) where
  inner f g := ⟪toLp α f, toLp α g⟫_ℂ
/-- Diamond-free `InnerProductSpace ℂ` structure on `WeightedBergmanHilbert α`. -/
instance instInnerProductSpace (α : ℝ) [Fact (-1 < α)] :
    InnerProductSpace ℂ (WeightedBergmanHilbert α) where
  norm_sq_eq_re_inner f := by
    change ‖f‖ ^ 2 = RCLike.re ⟪toLp α f, toLp α f⟫_ℂ
    rw [← (toLp α).norm_map f]; exact InnerProductSpace.norm_sq_eq_re_inner (toLp α f)
  conj_inner_symm f g := @inner_conj_symm ℂ _ _ _ _ (toLp α f) (toLp α g)
  add_left f₁ f₂ g := by
    change ⟪toLp α (f₁ + f₂), toLp α g⟫_ℂ = ⟪toLp α f₁, toLp α g⟫_ℂ + ⟪toLp α f₂, toLp α g⟫_ℂ
    rw [map_add, inner_add_left]
  smul_left f g r := by
    change ⟪toLp α (r • f), toLp α g⟫_ℂ = (starRingEnd ℂ) r * ⟪toLp α f, toLp α g⟫_ℂ
    rw [map_smul, inner_smul_left]
/-- Definitional expansion of the inner product on `WeightedBergmanHilbert α`. -/
theorem inner_def {α : ℝ} [Fact (-1 < α)] (f g : WeightedBergmanHilbert α) :
    ⟪f, g⟫_ℂ = ⟪toLp α f, toLp α g⟫_ℂ := rfl
/-- Integral representation of the inner product on `WeightedBergmanHilbert α`:
$\langle f, g \rangle = \int_{\mathbb{D}} \overline{f(z)}\,g(z)\,\mathrm{d}A_\alpha(z)$. -/
theorem inner_eq_integral {α : ℝ} [Fact (-1 < α)] (f g : WeightedBergmanHilbert α) :
    ⟪f, g⟫_ℂ = ∫ z, star (f z) * g z ∂normalizedBergmanMeasure α := by
  rw [inner_def, MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [toLp_coeFn_ae f, toLp_coeFn_ae g] with z hf hg
  rw [hf, hg, RCLike.inner_apply, mul_comm, Complex.star_def]
/-- Integral formula $\|f\|^2 = \int_{\mathbb{D}} \|f(z)\|^2\,\mathrm{d}A_\alpha(z)$. -/
theorem norm_sq_eq_integral {α : ℝ} [Fact (-1 < α)] (f : WeightedBergmanHilbert α) :
    ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂normalizedBergmanMeasure α := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_eq_integral]
  have hint : Integrable (fun z : ℂ ↦ ‖f z‖ ^ 2) (normalizedBergmanMeasure α) :=
    f.memLp.integrable_norm_pow (by norm_num)
  have hfun : (fun z : ℂ ↦ star (f z) * f z) = fun z : ℂ ↦ Complex.ofRealCLM (‖f z‖ ^ 2) := by
    ext z; simp [Complex.conj_mul']
  rw [hfun, Complex.ofRealCLM.integral_comp_comm hint]; simp
/-- Squared norm comparison `‖f‖ ^ 2 = (α + 1) * ‖f.toDiskSpace‖ ^ 2`. -/
theorem norm_sq_eq_mul_norm_toDiskSpace_sq {α : ℝ} [Fact (-1 < α)]
    (f : WeightedBergmanHilbert α) : ‖f‖ ^ 2 = (α + 1) * ‖f.toDiskSpace‖ ^ 2 := by
  rw [norm_sq_eq_integral, integral_normalizedBergmanMeasure_eq, smul_eq_mul]
  congr 1; simpa [Real.rpow_two] using (f.toDiskSpace.norm_rpow_eq_integral).symm
/-- Norm comparison `‖f‖ = Real.sqrt (α + 1) * ‖f.toDiskSpace‖`. -/
theorem norm_eq_sqrt_mul_norm_toDiskSpace {α : ℝ} [Fact (-1 < α)]
    (f : WeightedBergmanHilbert α) : ‖f‖ = Real.sqrt (α + 1) * ‖f.toDiskSpace‖ := by
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_eq_mul_norm_toDiskSpace_sq, mul_pow, Real.sq_sqrt hα1.le]
/-- Canonical continuous linear equivalence with `Complex.DiskWeightedBergmanSpace 2 α`. -/
def equivDiskWeightedBergmanSpace (α : ℝ) [Fact (-1 < α)] :
    WeightedBergmanHilbert α ≃L[ℂ] Complex.DiskWeightedBergmanSpace 2 α where
  toFun := toDiskSpace
  invFun := ofDiskSpace
  map_add' := toDiskSpace_add
  map_smul' := toDiskSpace_smul
  left_inv f := by cases f; rfl
  right_inv _ := rfl
  continuous_toFun := by
    have hsqrt : 0 < Real.sqrt (α + 1) := Real.sqrt_pos.mpr (by linarith [(Fact.out : -1 < α)])
    exact (LinearMap.mkContinuous
      ({ toFun := toDiskSpace, map_add' := toDiskSpace_add, map_smul' := toDiskSpace_smul } :
        WeightedBergmanHilbert α →ₗ[ℂ] Complex.DiskWeightedBergmanSpace 2 α)
      (Real.sqrt (α + 1))⁻¹ fun f ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, norm_eq_sqrt_mul_norm_toDiskSpace,
          inv_mul_cancel_left₀ hsqrt.ne']).continuous
  continuous_invFun := (LinearMap.mkContinuous
    ({ toFun := ofDiskSpace, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      Complex.DiskWeightedBergmanSpace 2 α →ₗ[ℂ] WeightedBergmanHilbert α)
    (Real.sqrt (α + 1)) fun g ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, norm_eq_sqrt_mul_norm_toDiskSpace]).continuous
@[simp, grind =] theorem equivDiskWeightedBergmanSpace_apply {α : ℝ} [Fact (-1 < α)]
    (f : WeightedBergmanHilbert α) : equivDiskWeightedBergmanSpace α f = f.toDiskSpace := rfl
@[simp, grind =] theorem equivDiskWeightedBergmanSpace_symm_apply {α : ℝ} [Fact (-1 < α)]
    (g : Complex.DiskWeightedBergmanSpace 2 α) :
    (equivDiskWeightedBergmanSpace α).symm g = ofDiskSpace g := rfl
/-- `WeightedBergmanHilbert α` is a complete Hilbert space for `-1 < α`. -/
instance instCompleteSpace (α : ℝ) [Fact (-1 < α)] : CompleteSpace (WeightedBergmanHilbert α) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let e := equivDiskWeightedBergmanSpace α
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete
    (e.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu)
  exact ⟨e.symm g, ((e.symm.continuous.tendsto g).comp hg).congr fun n ↦ e.symm_apply_apply (u n)⟩
end HilbertStructure
end WeightedBergmanHilbert

end
end

public section
noncomputable section

namespace WeightedBergmanHilbert

/-- Uniform bound on `Metric.ball (0 : ℂ) 1` bounds the norm in `WeightedBergmanHilbert α`. -/
theorem norm_le_of_forall_mem_ball_norm_le {α : ℝ} [Fact (-1 < α)]
    {f : WeightedBergmanHilbert α} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C) : ‖f‖ ≤ C := by
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  have h1 := Complex.DiskWeightedBergmanSpace.norm_le_of_forall_mem_ball_norm_le (p := 2)
    hC (fun z hz ↦ h z hz) (f := f.toDiskSpace)
  rw [norm_eq_sqrt_mul_norm_toDiskSpace, Real.sqrt_eq_rpow]
  calc (α + 1) ^ (1 / (2 : ℝ)) * ‖f.toDiskSpace‖
      ≤ (α + 1) ^ (1 / (2 : ℝ)) * ((α + 1) ^ (-(1 / (2 : ℝ))) * C) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hα1.le _)
    _ = C := by rw [← mul_assoc, ← Real.rpow_add hα1, add_neg_cancel, Real.rpow_zero, one_mul]
/-- Sharp interior point-evaluation bound `‖f z‖ ≤ (1 - ‖z‖ ^ 2) ^ (-(α + 2) / 2) * ‖f‖`. -/
theorem norm_eval_le {α : ℝ} [Fact (-1 < α)] (f : WeightedBergmanHilbert α)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (1 - ‖z‖ ^ 2) ^ (-(α + 2) / 2) * ‖f‖ := by
  have h := f.toDiskSpace.norm_eval_le hz
  rw [norm_eq_sqrt_mul_norm_toDiskSpace, Real.sqrt_eq_rpow, neg_div]; exact h.trans_eq (by ring)
/-- Uniform pointwise bound on any compact subset `K ⊆ Metric.ball (0 : ℂ) 1`. -/
theorem exists_norm_eval_le_on_compact {α : ℝ} [Fact (-1 < α)] {K : Set ℂ}
    (hK : IsCompact K) (hKsub : K ⊆ ball (0 : ℂ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : WeightedBergmanHilbert α, ∀ z ∈ K, ‖f z‖ ≤ C * ‖f‖ := by
  obtain ⟨C₀, hC₀, hbound⟩ :=
    Complex.DiskWeightedBergmanSpace.exists_norm_eval_le_on_compact (p := 2) (α := α) hK hKsub
  have hsqrt : 0 < Real.sqrt (α + 1) := Real.sqrt_pos.mpr (by linarith [(Fact.out : -1 < α)])
  refine ⟨C₀ / Real.sqrt (α + 1), div_nonneg hC₀ hsqrt.le, fun f z hz ↦ ?_⟩
  have hbd := hbound f.toDiskSpace z hz
  rwa [norm_eq_sqrt_mul_norm_toDiskSpace,
    show C₀ / Real.sqrt (α + 1) * (Real.sqrt (α + 1) * ‖f.toDiskSpace‖) =
      C₀ * ‖f.toDiskSpace‖ by field_simp [hsqrt.ne']]

/-- Bounded point-evaluation functional `f ↦ f z` on `WeightedBergmanHilbert α`. -/
def evalCLM (α : ℝ) [Fact (-1 < α)] (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    WeightedBergmanHilbert α →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f z, map_add' := fun f g ↦ add_apply f g z,
      map_smul' := fun c f ↦ smul_apply c f z }
    ((1 - ‖z‖ ^ 2) ^ (-(α + 2) / 2)) (fun f ↦ f.norm_eval_le hz)
@[simp, grind =] theorem evalCLM_apply {α : ℝ} [Fact (-1 < α)] (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1)
    (f : WeightedBergmanHilbert α) : evalCLM α z hz f = f z := by rfl

/-- Bounded `n`-th Taylor coefficient functional `f ↦ (n!)⁻¹ * iteratedDeriv n f 0`. -/
def taylorCoeffCLM (α : ℝ) [Fact (-1 < α)] (n : ℕ) : WeightedBergmanHilbert α →L[ℂ] ℂ :=
  (Complex.DiskWeightedBergmanSpace.taylorCoeffCLM 2 α n).comp
    (equivDiskWeightedBergmanSpace α).toContinuousLinearMap
@[simp, grind =] theorem taylorCoeffCLM_apply {α : ℝ} [Fact (-1 < α)] (n : ℕ)
    (f : WeightedBergmanHilbert α) :
    taylorCoeffCLM α n f = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 := by
  have hcoe : (f.toDiskSpace : ℂ → ℂ) = (f : ℂ → ℂ) := rfl
  change (Complex.DiskWeightedBergmanSpace.taylorCoeffCLM 2 α n) f.toDiskSpace = _
  rw [Complex.DiskWeightedBergmanSpace.taylorCoeffCLM_apply, hcoe]
/-- Taylor series representation on `Metric.ball (0 : ℂ) 1` for `f : WeightedBergmanHilbert α`. -/
theorem hasSum_taylorCoeffCLM_mul_pow {α : ℝ} [Fact (-1 < α)] (f : WeightedBergmanHilbert α)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffCLM α n f * z ^ n) (f z) := by
  have hcoe : (f.toDiskSpace : ℂ → ℂ) = (f : ℂ → ℂ) := rfl
  convert f.toDiskSpace.hasSum_taylorCoeffCLM_mul_pow hz using 2 with n
  rw [taylorCoeffCLM_apply, Complex.DiskWeightedBergmanSpace.taylorCoeffCLM_apply, hcoe]
/-- Two elements of `WeightedBergmanHilbert α` with equal Taylor coefficients at `0` coincide. -/
theorem ext_of_taylorCoeffCLM_eq {α : ℝ} [Fact (-1 < α)] {f g : WeightedBergmanHilbert α}
    (h : ∀ n : ℕ, taylorCoeffCLM α n f = taylorCoeffCLM α n g) : f = g :=
  toDiskSpace_injective <| Complex.DiskWeightedBergmanSpace.ext_of_taylorCoeffCLM_eq fun n ↦ by
    simpa [taylorCoeffCLM] using h n

end WeightedBergmanHilbert

export WeightedBergmanHilbert
  (toLp norm_sq_eq_integral inner_eq_integral equivDiskWeightedBergmanSpace mkOfDifferentiableOn
   evalCLM evalCLM_apply exists_norm_eval_le_on_compact taylorCoeffCLM taylorCoeffCLM_apply
   hasSum_taylorCoeffCLM_mul_pow ext_of_taylorCoeffCLM_eq)

/-- The analytic monomial $z \mapsto z^n$ in `WeightedBergmanHilbert α` (`-1 < α`). -/
def monomial (α : ℝ) [Fact (-1 < α)] (n : ℕ) : WeightedBergmanHilbert α :=
  WeightedBergmanHilbert.ofDiskSpace (Complex.DiskWeightedBergmanSpace.monomial 2 α n)
/-- Definitional expansion of `monomial`. -/
theorem monomial_def (α : ℝ) [Fact (-1 < α)] (n : ℕ) (z : ℂ) :
    monomial α n z = (ball (0 : ℂ) 1).indicator (fun w ↦ w ^ n) z := by rfl
@[simp, grind =] theorem monomial_apply_of_mem (α : ℝ) [Fact (-1 < α)] (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : monomial α n z = z ^ n :=
  Complex.DiskWeightedBergmanSpace.monomial_apply_of_mem 2 α n hz
/-- `WeightedBergmanHilbert α` is nontrivial whenever `-1 < α`. -/
instance instNontrivialWeightedBergmanHilbert (α : ℝ) [Fact (-1 < α)] :
    Nontrivial (WeightedBergmanHilbert α) :=
  ⟨⟨monomial α 0, 0, fun h ↦ by
    have h0 := congrArg (fun f : WeightedBergmanHilbert α ↦ f 0) h
    simp [mem_ball_self zero_lt_one] at h0⟩⟩
/-- Taylor coefficients of `monomial α m`. -/
@[grind =] theorem taylorCoeffCLM_monomial (α : ℝ) [Fact (-1 < α)] (n m : ℕ) :
    taylorCoeffCLM α n (monomial α m) = if n = m then 1 else 0 := by
  simpa [WeightedBergmanHilbert.taylorCoeffCLM, monomial] using
    (Complex.DiskWeightedBergmanSpace.taylorCoeffCLM_monomial (p := 2) (α := α) n m)
/-- Analytic polynomials (the `ℂ`-linear span of `monomial α`) are dense in
`WeightedBergmanHilbert α`. -/
theorem dense_span_monomial (α : ℝ) [Fact (-1 < α)] :
    Dense (Submodule.span ℂ (Set.range (monomial α)) : Set (WeightedBergmanHilbert α)) := by
  let e := (equivDiskWeightedBergmanSpace α).symm
  refine (e.surjective.denseRange.dense_image e.continuous
    (Complex.DiskWeightedBergmanSpace.dense_span_monomial (p := 2) (α := α))).mono ?_
  rintro _ ⟨g, hg, rfl⟩
  refine Submodule.span_induction (p := fun x _ ↦ e x ∈ Submodule.span ℂ (Set.range (monomial α)))
    ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨n, rfl⟩; exact Submodule.subset_span ⟨n, rfl⟩
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
/-- Two continuous `ℂ`-linear maps out of `WeightedBergmanHilbert α` agreeing on all monomials
coincide. -/
theorem eq_of_eq_on_monomial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {α : ℝ} [Fact (-1 < α)] {T₁ T₂ : WeightedBergmanHilbert α →L[ℂ] E}
    (h : ∀ n : ℕ, T₁ (monomial α n) = T₂ (monomial α n)) : T₁ = T₂ := by
  have hspan : Set.EqOn T₁ T₂
      (Submodule.span ℂ (Set.range (monomial α)) : Set (WeightedBergmanHilbert α)) := by
    intro g hg; refine Submodule.span_induction (p := fun x _ ↦ T₁ x = T₂ x) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨n, rfl⟩; exact h n
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro c x _ hx; simp [hx]
  exact ContinuousLinearMap.ext fun g ↦
    congrFun (Continuous.ext_on (dense_span_monomial α) T₁.continuous T₂.continuous hspan) g

/-! ### 2. Pochhammer Weights $p_n$, Monomial Orthogonality, and Orthonormal Basis $\gamma_n$ -/

/-- The shifted Pochhammer weight $p_n = \prod_{j=0}^{n-1} (\alpha + 2 + j)$. -/
def pochhammerWeight (α : ℝ) (n : ℕ) : ℝ := ∏ j ∈ Finset.range n, (α + 2 + (j : ℝ))
/-- Definitional expansion of `pochhammerWeight`. -/
theorem pochhammerWeight_def (α : ℝ) (n : ℕ) :
    pochhammerWeight α n = ∏ j ∈ Finset.range n, (α + 2 + (j : ℝ)) := by rfl
@[simp, grind =] theorem pochhammerWeight_zero (α : ℝ) : pochhammerWeight α 0 = 1 :=
  Finset.prod_range_zero _
@[simp, grind =] theorem pochhammerWeight_succ (α : ℝ) (n : ℕ) :
    pochhammerWeight α (n + 1) = pochhammerWeight α n * (α + 2 + (n : ℝ)) :=
  Finset.prod_range_succ _ n
/-- At index `n = 1`, `pochhammerWeight α 1` equals `α + 2`. -/
theorem pochhammerWeight_one (α : ℝ) : pochhammerWeight α 1 = α + 2 := by simp
/-- Addition identity `pochhammerWeight α (n + k) = pochhammerWeight α n * ∏ j, (n + α + 2 + j)`. -/
theorem pochhammerWeight_add (α : ℝ) (n k : ℕ) :
    pochhammerWeight α (n + k) =
      pochhammerWeight α n * ∏ j ∈ Finset.range k, ((n : ℝ) + α + 2 + (j : ℝ)) := by
  rw [pochhammerWeight_def, pochhammerWeight_def, Finset.prod_range_add]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_; push_cast; ring
/-- For `-1 < α`, every Pochhammer weight `pochhammerWeight α n` is strictly positive. -/
theorem pochhammerWeight_pos {α : ℝ} (hα : -1 < α) (n : ℕ) : 0 < pochhammerWeight α n :=
  Finset.prod_pos fun j _ ↦ by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
/-- Gamma-function identity $\Gamma(n + \alpha + 2) = p_n\,\Gamma(\alpha + 2)$ for `-1 < α`. -/
theorem gamma_add_eq_pochhammerWeight_mul {α : ℝ} (hα : -1 < α) (n : ℕ) :
    Real.Gamma ((n : ℝ) + α + 2) = pochhammerWeight α n * Real.Gamma (α + 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hpos : (0 : ℝ) < (k : ℝ) + α + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [Nat.cast_add, Nat.cast_one, show (k : ℝ) + 1 + α + 2 = ((k : ℝ) + α + 2) + 1 by ring,
      Real.Gamma_add_one hpos.ne', ih, pochhammerWeight_succ]; ring

/-- Exact squared Hilbert norm of `monomial α n`: `‖monomial α n‖ ^ 2 = n! / p_n`. -/
theorem norm_monomial_sq (α : ℝ) [Fact (-1 < α)] (n : ℕ) :
    ‖monomial α n‖ ^ 2 = (n.factorial : ℝ) / pochhammerWeight α n := by
  have hα : -1 < α := Fact.out
  have hα1 : 0 < α + 1 := by linarith
  have hG2_ne : Real.Gamma (α + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [WeightedBergmanHilbert.norm_sq_eq_mul_norm_toDiskSpace_sq, ← Real.rpow_two]
  change (α + 1) * ‖Complex.DiskWeightedBergmanSpace.monomial 2 α n‖ ^ (2 : ℝ) = _
  rw [Complex.DiskWeightedBergmanSpace.norm_monomial_rpow (p := 2) (α := α) n,
    show (n : ℝ) * 2 / 2 = (n : ℝ) by ring, Real.Gamma_nat_eq_factorial n,
    gamma_add_eq_pochhammerWeight_mul hα n]
  have hG1 : (α + 1) * Real.Gamma (α + 1) = Real.Gamma (α + 2) := by
    rw [show α + 2 = (α + 1) + 1 by ring, Real.Gamma_add_one hα1.ne']
  calc (α + 1) * ((n.factorial : ℝ) * Real.Gamma (α + 1) /
          (pochhammerWeight α n * Real.Gamma (α + 2)))
      = (n.factorial : ℝ) * ((α + 1) * Real.Gamma (α + 1)) /
          (pochhammerWeight α n * Real.Gamma (α + 2)) := by ring
    _ = (n.factorial : ℝ) / pochhammerWeight α n := by rw [hG1]; exact mul_div_mul_right _ _ hG2_ne

private lemma circleAverage_star_pow_mul_pow_of_ne {r : ℝ} {m n : ℕ} (hmn : m ≠ n) :
    Real.circleAverage (fun z : ℂ ↦ star (z ^ m) * z ^ n) 0 r = 0 := by
  rw [Real.circleAverage_def]
  have hpt : ∀ θ : ℝ, star (circleMap 0 r θ ^ m) * circleMap 0 r θ ^ n =
      ((r ^ (m + n) : ℝ) : ℂ) * Complex.exp ((((n : ℤ) - (m : ℤ) : ℂ) * Complex.I) * θ) := by
    intro θ
    have hexp : star (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp
    simp only [circleMap, zero_add, mul_pow, star_mul', star_pow, Complex.star_def,
      Complex.conj_ofReal, hexp]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      show ((r : ℂ) ^ m * Complex.exp (m * -(θ * Complex.I))) *
            ((r : ℂ) ^ n * Complex.exp (n * (θ * Complex.I))) =
          ((r : ℂ) ^ m * (r : ℂ) ^ n) *
            (Complex.exp (m * -(θ * Complex.I)) * Complex.exp (n * (θ * Complex.I))) by ring,
      ← pow_add, ← Complex.ofReal_pow, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hpt, intervalIntegral.integral_const_mul]
  have hnm_z : (n : ℤ) ≠ (m : ℤ) := by exact_mod_cast Ne.symm hmn
  have hnm_c : ((n : ℤ) - (m : ℤ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hnm_z
  rw [integral_exp_mul_complex (mul_ne_zero hnm_c Complex.I_ne_zero),
    show (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ) =
      (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    sub_self, zero_div, mul_zero, smul_zero]

/-- Orthogonality and exact inner-product formula for monomials in `WeightedBergmanHilbert α`. -/
theorem inner_monomial_monomial (α : ℝ) [Fact (-1 < α)] (m n : ℕ) :
    ⟪monomial α m, monomial α n⟫_ℂ =
      if m = n then (((n.factorial : ℝ) / pochhammerWeight α n : ℝ) : ℂ) else 0 := by
  split_ifs with hmn
  · subst hmn; rw [inner_self_eq_norm_sq_to_K]
    change ((‖monomial α m‖ : ℂ) ^ 2) = _; rw [← Complex.ofReal_pow, norm_monomial_sq]
  · rw [inner_eq_integral, integral_normalizedBergmanMeasure_eq]
    let g : ℂ → ℂ := fun z ↦ star (monomial α m z) * monomial α n z
    have hg_int : Integrable g (Complex.weightedDiskAreaMeasure α) :=
      (integrable_const (1 : ℝ)).mono'
        (Complex.aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
          (((monomial α m).continuousOn.star).mul (monomial α n).continuousOn))
        ((Complex.ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by
          have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
          dsimp only [g]
          rw [monomial_apply_of_mem α m hz, monomial_apply_of_mem α n hz, norm_mul, norm_star,
            norm_pow, norm_pow]
          nlinarith [pow_le_one₀ (norm_nonneg z) hz1 (n := m),
            pow_le_one₀ (norm_nonneg z) hz1 (n := n),
            pow_nonneg (norm_nonneg z) m, pow_nonneg (norm_nonneg z) n])
    change (α + 1) • ∫ z, g z ∂Complex.weightedDiskAreaMeasure α = 0
    rw [Complex.integral_weightedDiskAreaMeasure_eq_integral_circleAverage hg_int]
    have havg0 : ∀ r ∈ Ioo (0 : ℝ) 1, Real.circleAverage g 0 r = 0 := fun r ⟨hr0, hr1⟩ ↦ by
      have hc : Real.circleAverage g 0 r =
          Real.circleAverage (fun z : ℂ ↦ star (z ^ m) * z ^ n) 0 r :=
        Real.circleAverage_congr_sphere fun z hz ↦ by
          have hzn : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr0] using hz
          simp [g, show z ∈ ball (0 : ℂ) 1 by rw [mem_ball_zero_iff, hzn]; exact hr1]
      rw [hc, circleAverage_star_pow_mul_pow_of_ne hmn]
    rw [setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by rw [havg0 r hr, smul_zero]]; simp

/-- Inner product with `monomial α n` extracts `(n! / p_n)` times `taylorCoeffCLM α n f`. -/
theorem inner_monomial_eq_taylorCoeffCLM (α : ℝ) [Fact (-1 < α)] (f : WeightedBergmanHilbert α)
    (n : ℕ) :
    ⟪monomial α n, f⟫_ℂ =
      (((n.factorial : ℝ) / pochhammerWeight α n : ℝ) : ℂ) * taylorCoeffCLM α n f := by
  let L₁ : WeightedBergmanHilbert α →L[ℂ] ℂ := innerSL ℂ (monomial α n)
  let L₂ : WeightedBergmanHilbert α →L[ℂ] ℂ :=
    ((((n.factorial : ℝ) / pochhammerWeight α n : ℝ) : ℂ)) • taylorCoeffCLM α n
  have hEq : L₁ = L₂ := eq_of_eq_on_monomial fun m ↦ by
    simp only [L₁, L₂, innerSL_apply_apply, smul_apply, smul_eq_mul, inner_monomial_monomial,
      taylorCoeffCLM_monomial]
    split_ifs with h <;> simp [h]
  simpa [L₁, L₂] using congrArg (fun L : WeightedBergmanHilbert α →L[ℂ] ℂ ↦ L f) hEq

private lemma gamma_ratio_eq_pochhammer_div_factorial {α : ℝ} (hα : -1 < α) (n : ℕ) :
    Real.Gamma ((n : ℝ) + α + 2) / ((n.factorial : ℝ) * Real.Gamma (2 + α)) =
      pochhammerWeight α n / (n.factorial : ℝ) := by
  have hG : Real.Gamma (α + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [show (2 + α : ℝ) = α + 2 by ring, gamma_add_eq_pochhammerWeight_mul hα n,
    mul_div_mul_right _ _ hG]

/-- Canonical orthonormal Hilbert basis
$\gamma_n(z) = \sqrt{\frac{\Gamma(n + \alpha + 2)}{n!\,\Gamma(2 + \alpha)}}\,z^n$ of
`WeightedBergmanHilbert α`. -/
def orthonormalBasis (α : ℝ) [Fact (-1 < α)] : HilbertBasis ℕ ℂ (WeightedBergmanHilbert α) :=
  let c : ℕ → ℝ := fun n ↦
    Real.sqrt (Real.Gamma ((n : ℝ) + α + 2) / ((n.factorial : ℝ) * Real.Gamma (2 + α)))
  HilbertBasis.mkOfOrthogonalEqBot (v := fun n : ℕ ↦ ((c n : ℝ) : ℂ) • monomial α n)
    (by
      have hα : -1 < α := Fact.out
      rw [orthonormal_iff_ite]; intro m n
      rw [inner_smul_left, inner_smul_right, inner_monomial_monomial, Complex.conj_ofReal]
      split_ifs with h
      · subst h
        have hp_pos : 0 < pochhammerWeight α m := pochhammerWeight_pos hα m
        have hf_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
        have hc_eq : c m = Real.sqrt (pochhammerWeight α m / (m.factorial : ℝ)) := by
          dsimp only [c]; rw [gamma_ratio_eq_pochhammer_div_factorial hα m]
        have h1 : pochhammerWeight α m / (m.factorial : ℝ) *
            ((m.factorial : ℝ) / pochhammerWeight α m) = 1 := by field_simp [hp_pos.ne', hf_pos.ne']
        rw [hc_eq, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_assoc,
          Real.mul_self_sqrt (div_nonneg hp_pos.le hf_pos.le), h1, Complex.ofReal_one]
      · simp)
    (by
      have hα : -1 < α := Fact.out
      rw [eq_bot_iff]; intro f hf
      have hzero_mon : ∀ n : ℕ, ⟪f, monomial α n⟫_ℂ = 0 := fun n ↦ by
        have h0 := (Submodule.mem_orthogonal' _ f).mp hf _ (Submodule.subset_span ⟨n, rfl⟩)
        rw [inner_smul_right] at h0
        have hc_pos : 0 < c n := by
          dsimp only [c]; rw [gamma_ratio_eq_pochhammer_div_factorial hα n]
          exact Real.sqrt_pos.mpr (div_pos (pochhammerWeight_pos hα n)
            (Nat.cast_pos.mpr (Nat.factorial_pos n)))
        exact (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hc_pos.ne')
      have hL : innerSL ℂ f = 0 := eq_of_eq_on_monomial fun n ↦ by
        rw [innerSL_apply_apply, hzero_mon n, zero_apply]
      simpa using congrArg (fun φ : WeightedBergmanHilbert α →L[ℂ] ℂ ↦ φ f) hL)
/-- Expansion of `orthonormalBasis α n` as a scalar multiple of `monomial α n`. -/
@[simp] theorem orthonormalBasis_apply (α : ℝ) [Fact (-1 < α)] (n : ℕ) :
    orthonormalBasis α n =
      ((Real.sqrt (Real.Gamma ((n : ℝ) + α + 2) /
        ((n.factorial : ℝ) * Real.Gamma (2 + α))) : ℝ) : ℂ) • monomial α n := by
  rw [orthonormalBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
/-- Pointwise formula for `orthonormalBasis α n` on `Metric.ball (0 : ℂ) 1`. -/
@[grind =] theorem orthonormalBasis_apply_of_mem (α : ℝ) [Fact (-1 < α)] (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    orthonormalBasis α n z =
      ((Real.sqrt (Real.Gamma ((n : ℝ) + α + 2) /
        ((n.factorial : ℝ) * Real.Gamma (2 + α))) : ℝ) : ℂ) * z ^ n := by
  rw [orthonormalBasis_apply, WeightedBergmanHilbert.smul_apply, monomial_apply_of_mem α n hz]
/-- Coordinate of `f : WeightedBergmanHilbert α` with respect to `orthonormalBasis α`. -/
theorem orthonormalBasis_repr_apply (α : ℝ) [Fact (-1 < α)] (f : WeightedBergmanHilbert α)
    (n : ℕ) :
    (orthonormalBasis α).repr f n =
      ((Real.sqrt (Real.Gamma ((n : ℝ) + α + 2) /
        ((n.factorial : ℝ) * Real.Gamma (2 + α))) : ℝ) : ℂ)⁻¹ * taylorCoeffCLM α n f := by
  have hα : -1 < α := Fact.out
  set c : ℝ :=
    Real.sqrt (Real.Gamma ((n : ℝ) + α + 2) / ((n.factorial : ℝ) * Real.Gamma (2 + α)))
  have hp_pos : 0 < pochhammerWeight α n := pochhammerWeight_pos hα n
  have hf_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hc_eq : c = Real.sqrt (pochhammerWeight α n / (n.factorial : ℝ)) := by
    dsimp only [c]; rw [gamma_ratio_eq_pochhammer_div_factorial hα n]
  have hc_pos : 0 < c := by rw [hc_eq]; exact Real.sqrt_pos.mpr (div_pos hp_pos hf_pos)
  have h1 : pochhammerWeight α n / (n.factorial : ℝ) *
      ((n.factorial : ℝ) / pochhammerWeight α n) = 1 := by field_simp [hp_pos.ne', hf_pos.ne']
  have hc_inv : c * ((n.factorial : ℝ) / pochhammerWeight α n) = c⁻¹ := by
    apply mul_left_cancel₀ hc_pos.ne'
    rw [mul_inv_cancel₀ hc_pos.ne', ← mul_assoc, hc_eq,
      Real.mul_self_sqrt (div_nonneg hp_pos.le hf_pos.le), h1]
  rw [(orthonormalBasis α).repr_apply_apply, orthonormalBasis_apply, inner_smul_left,
    Complex.conj_ofReal, inner_monomial_eq_taylorCoeffCLM, ← mul_assoc, ← Complex.ofReal_mul,
    hc_inv, Complex.ofReal_inv]

/-! ### 3. Slit-Plane Helpers, Binomial Power Derivatives, and Reproducing Kernels -/

/-- Whenever `‖u‖ < 1`, the real part of `1 - u` is strictly positive. -/
theorem re_one_sub_pos_of_norm_lt_one {u : ℂ} (hu : ‖u‖ < 1) : 0 < (1 - u).re := by
  have h := Complex.re_le_norm u; simp only [Complex.sub_re, Complex.one_re]; linarith
/-- Whenever `‖u‖ < 1`, `1 - u` lies in `Complex.slitPlane`. -/
theorem one_sub_mem_slitPlane_of_norm_lt_one {u : ℂ} (hu : ‖u‖ < 1) :
    1 - u ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (re_one_sub_pos_of_norm_lt_one hu))
/-- Whenever `‖u‖ < 1`, `1 - u ≠ 0`. -/
theorem one_sub_ne_zero_of_norm_lt_one {u : ℂ} (hu : ‖u‖ < 1) : 1 - u ≠ 0 :=
  Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one hu)

/-- Exact `k`-th complex derivative of `w ↦ (1 - a * w) ^ ((-s : ℝ) : ℂ)` when `‖a * z‖ < 1`. -/
theorem iteratedDeriv_one_sub_mul_cpow_neg_of_norm_mul_lt_one (k : ℕ) (a : ℂ) (s : ℝ) {z : ℂ}
    (haz : ‖a * z‖ < 1) :
    iteratedDeriv k (fun w : ℂ ↦ (1 - a * w) ^ ((-s : ℝ) : ℂ)) z =
      (∏ j ∈ Finset.range k, ((s + (j : ℝ) : ℝ) : ℂ)) * a ^ k *
        (1 - a * z) ^ ((-(s + (k : ℝ)) : ℝ) : ℂ) := by
  induction k generalizing z with
  | zero => simp
  | succ m ih =>
    have hopen : IsOpen {w : ℂ | ‖a * w‖ < 1} :=
      isOpen_lt (continuous_const.mul continuous_id).norm continuous_const
    have hev : iteratedDeriv m (fun w : ℂ ↦ (1 - a * w) ^ ((-s : ℝ) : ℂ)) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (∏ j ∈ Finset.range m, ((s + (j : ℝ) : ℝ) : ℂ)) * a ^ m *
          (1 - a * w) ^ ((-(s + (m : ℝ)) : ℝ) : ℂ) := by
      filter_upwards [hopen.mem_nhds haz] with w hw; exact ih hw
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 - a * w) (-a) z := by
      simpa using ((hasDerivAt_id z).const_mul a).const_sub (1 : ℂ)
    have hpow := (hlin.cpow_const (c := ((-(s + (m : ℝ)) : ℝ) : ℂ))
      (one_sub_mem_slitPlane_of_norm_lt_one haz)).const_mul
      ((∏ j ∈ Finset.range m, ((s + (j : ℝ) : ℝ) : ℂ)) * a ^ m)
    rw [hpow.deriv, Finset.prod_range_succ, pow_succ,
      show ((-(s + (m : ℝ)) : ℝ) : ℂ) - 1 = ((-(s + ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) by push_cast; ring]
    push_cast; ring
/-- Exact `k`-th complex derivative of `z ↦ (1 - a * z) ^ ((-s : ℝ) : ℂ)` on `Metric.ball (0 : ℂ) 1`
whenever `‖a‖ ≤ 1`. -/
theorem iteratedDeriv_one_sub_mul_cpow_neg (k : ℕ) {a : ℂ} (ha : ‖a‖ ≤ 1) (s : ℝ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv k (fun w : ℂ ↦ (1 - a * w) ^ ((-s : ℝ) : ℂ)) z =
      (∏ j ∈ Finset.range k, ((s + (j : ℝ) : ℝ) : ℂ)) * a ^ k *
        (1 - a * z) ^ ((-(s + (k : ℝ)) : ℝ) : ℂ) :=
  iteratedDeriv_one_sub_mul_cpow_neg_of_norm_mul_lt_one k a s <| by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) ha).trans_lt (mem_ball_zero_iff.mp hz)

private lemma one_div_cpow_eq_cpow_neg (u : ℂ) (s : ℝ) :
    1 / u ^ ((s : ℝ) : ℂ) = u ^ ((-s : ℝ) : ℂ) := by
  rw [one_div, Complex.ofReal_neg, Complex.cpow_neg]

private lemma differentiableOn_derivKernelFun (α : ℝ) (n : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ (pochhammerWeight α n : ℂ) * z ^ n /
        (1 - star w * z) ^ (((n : ℝ) + α + 2 : ℝ) : ℂ)) (ball (0 : ℂ) 1) := by
  have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ (pochhammerWeight α n : ℂ) * z ^ n) (ball (0 : ℂ) 1) :=
    (differentiableOn_const _).mul (differentiableOn_pow n)
  have hsub : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - star w * z) (ball (0 : ℂ) 1) :=
    (differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.const_mul (star w))
  have h2 := hsub.cpow_const (c := ((-((n : ℝ) + α + 2) : ℝ) : ℂ)) fun z hz ↦
    one_sub_mem_slitPlane_of_norm_lt_one (by
      rw [norm_mul, norm_star]
      exact (mul_le_of_le_one_right (norm_nonneg w) (mem_ball_zero_iff.mp hz).le).trans_lt
        (mem_ball_zero_iff.mp hw))
  refine (h1.mul h2).congr fun z _ ↦ ?_
  dsimp only [Pi.mul_apply]; rw [div_eq_mul_inv, ← one_div, one_div_cpow_eq_cpow_neg]

private lemma memLp_derivKernelFun (α : ℝ) [Fact (-1 < α)] (n : ℕ) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    MemLp (fun z : ℂ ↦ (pochhammerWeight α n : ℂ) * z ^ n /
        (1 - star w * z) ^ (((n : ℝ) + α + 2 : ℝ) : ℂ)) 2 (normalizedBergmanMeasure α) := by
  have hs_pos : 0 ≤ (n : ℝ) + α + 2 :=
    by linarith [(Fact.out : -1 < α), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw)
  refine MemLp.of_bound
    (aestronglyMeasurable_normalizedBergmanMeasure_of_continuousOn
      (differentiableOn_derivKernelFun α n hw).continuousOn)
    (‖(pochhammerWeight α n : ℂ)‖ * ((1 - ‖w‖) ^ ((n : ℝ) + α + 2))⁻¹) ?_
  filter_upwards [(ae_mem_ball_normalizedBergmanMeasure α).mono fun _ hz ↦ mem_ball_zero_iff.mp hz]
    with z hz
  have hge : 1 - ‖w‖ ≤ ‖1 - star w * z‖ := Complex.norm_one_sub_star_mul_ge (z := w) le_rfl hz
  rw [norm_div, norm_mul, norm_pow,
    Complex.norm_cpow_of_ne_zero (norm_pos_iff.mp (h1w.trans_le hge)), Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, Real.exp_zero, div_one, div_eq_mul_inv]
  have hden_le := inv_anti₀ (Real.rpow_pos_of_pos h1w _) (Real.rpow_le_rpow h1w.le hge hs_pos)
  calc ‖(pochhammerWeight α n : ℂ)‖ * ‖z‖ ^ n * (‖1 - star w * z‖ ^ ((n : ℝ) + α + 2))⁻¹
      ≤ ‖(pochhammerWeight α n : ℂ)‖ * 1 * ((1 - ‖w‖) ^ ((n : ℝ) + α + 2))⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz.le) (norm_nonneg _))
          hden_le (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity)
    _ = ‖(pochhammerWeight α n : ℂ)‖ * ((1 - ‖w‖) ^ ((n : ℝ) + α + 2))⁻¹ := by ring

/-- Derivative point-evaluation reproducing kernel
$K^{[n]}_w(z) = \frac{p_n z^n}{(1 - \overline{w} z)^{n + \alpha + 2}}$ in
`WeightedBergmanHilbert α` for `w ∈ Metric.ball (0 : ℂ) 1`. -/
def derivReproducingKernel (α : ℝ) [Fact (-1 < α)] (n : ℕ) (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
    WeightedBergmanHilbert α :=
  mkOfDifferentiableOn α
    (fun z : ℂ ↦ (pochhammerWeight α n : ℂ) * z ^ n /
      (1 - star w * z) ^ (((n : ℝ) + α + 2 : ℝ) : ℂ))
    (differentiableOn_derivKernelFun α n hw) (memLp_derivKernelFun α n hw)
/-- Definitional expansion of `derivReproducingKernel`. -/
theorem derivReproducingKernel_def (α : ℝ) [Fact (-1 < α)] (n : ℕ) (w : ℂ)
    (hw : w ∈ ball (0 : ℂ) 1) (z : ℂ) :
    derivReproducingKernel α n w hw z =
      (ball (0 : ℂ) 1).indicator (fun ζ : ℂ ↦ (pochhammerWeight α n : ℂ) * ζ ^ n /
        (1 - star w * ζ) ^ (((n : ℝ) + α + 2 : ℝ) : ℂ)) z := by rfl
@[simp, grind =] theorem derivReproducingKernel_apply_of_mem (α : ℝ) [Fact (-1 < α)] (n : ℕ)
    (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    derivReproducingKernel α n w hw z =
      (pochhammerWeight α n : ℂ) * z ^ n / (1 - star w * z) ^ (((n : ℝ) + α + 2 : ℝ) : ℂ) :=
  WeightedBergmanHilbert.mkOfDifferentiableOn_apply_of_mem α _ _ _ hz

/-- Point-evaluation reproducing kernel $K_w(z) = (1 - \overline{w} z)^{-(2 + \alpha)}$ in
`WeightedBergmanHilbert α` for `w ∈ Metric.ball (0 : ℂ) 1`. -/
def reproducingKernel (α : ℝ) [Fact (-1 < α)] (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
    WeightedBergmanHilbert α := derivReproducingKernel α 0 w hw
/-- At order `n = 0`, `derivReproducingKernel α 0 w hw = reproducingKernel α w hw`. -/
@[simp] theorem derivReproducingKernel_zero_eq (α : ℝ) [Fact (-1 < α)] (w : ℂ)
    (hw : w ∈ ball (0 : ℂ) 1) : derivReproducingKernel α 0 w hw = reproducingKernel α w hw := by rfl
@[simp, grind =] theorem reproducingKernel_apply_of_mem (α : ℝ) [Fact (-1 < α)] (w : ℂ)
    (hw : w ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    reproducingKernel α w hw z = 1 / (1 - star w * z) ^ ((2 + α : ℝ) : ℂ) := by
  rw [reproducingKernel, derivReproducingKernel_apply_of_mem α 0 w hw hz, pochhammerWeight_zero]
  have hexp : (((0 : ℕ) : ℝ) + α + 2 : ℝ) = 2 + α := by simp [add_comm]
  rw [hexp]; simp
/-- Expansion of `reproducingKernel` as an indicator on `Metric.ball (0 : ℂ) 1`. -/
theorem reproducingKernel_def (α : ℝ) [Fact (-1 < α)] (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) (z : ℂ) :
    reproducingKernel α w hw z =
      (ball (0 : ℂ) 1).indicator (fun ζ : ℂ ↦ 1 / (1 - star w * ζ) ^ ((2 + α : ℝ) : ℂ)) z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [indicator_of_mem hz, reproducingKernel_apply_of_mem α w hw hz]
  · rw [indicator_of_notMem hz, (reproducingKernel α w hw).eq_zero_of_notMem hz]

private lemma exists_norm_iteratedDeriv_le_on_closedBall (α : ℝ) [Fact (-1 < α)] (n : ℕ)
    {r : ℝ} (hr1 : r < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : WeightedBergmanHilbert α), ∀ w ∈ closedBall (0 : ℂ) r,
      ‖iteratedDeriv n f w‖ ≤ B * ‖f‖ := by
  let r' : ℝ := max r 0
  have hr'1 : r' < 1 := max_lt hr1 zero_lt_one
  let R : ℝ := (1 + r') / 2
  let δ : ℝ := (1 - r') / 2
  have hR1 : R < 1 := by dsimp only [R]; linarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨C, hC0, hC⟩ := exists_norm_eval_le_on_compact (α := α)
    (isCompact_closedBall (0 : ℂ) R) (closedBall_subset_ball hR1)
  refine ⟨(n.factorial : ℝ) * C / δ ^ n, by positivity, fun f w hw ↦ ?_⟩
  have hwr' : ‖w‖ ≤ r' := (mem_closedBall_zero_iff.mp hw).trans (le_max_left r 0)
  have hsub_R : closedBall w δ ⊆ closedBall (0 : ℂ) R := fun ζ hζ ↦ by
    rw [mem_closedBall, dist_eq_norm] at hζ; rw [mem_closedBall_zero_iff]
    calc ‖ζ‖ = ‖(ζ - w) + w‖ := by ring_nf
      _ ≤ ‖ζ - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ δ + r' := add_le_add hζ hwr'
      _ = R := by dsimp only [δ, R]; ring
  have hsub_ball : closedBall w δ ⊆ ball (0 : ℂ) 1 := hsub_R.trans (closedBall_subset_ball hR1)
  have hdiff : DiffContOnCl ℂ (f : ℂ → ℂ) (ball w δ) :=
    ⟨f.differentiableOn.mono (ball_subset_closedBall.trans hsub_ball),
      f.continuousOn.mono (closure_ball_subset_closedBall.trans hsub_ball)⟩
  exact (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hδ_pos hdiff
    (C := C * ‖f‖) fun ζ hζ ↦ hC f ζ (hsub_R (sphere_subset_closedBall hζ))).trans_eq (by ring)

private def iteratedDerivEvalCLM (α : ℝ) [Fact (-1 < α)] (n : ℕ) (w : ℂ)
    (hw : w ∈ ball (0 : ℂ) 1) : WeightedBergmanHilbert α →L[ℂ] ℂ :=
  let hb := exists_norm_iteratedDeriv_le_on_closedBall α n (mem_ball_zero_iff.mp hw)
  LinearMap.mkContinuous
    { toFun := fun f ↦ iteratedDeriv n f w
      map_add' := fun f g ↦ iteratedDeriv_add ((f.analyticAt hw).contDiffAt.of_le le_top)
        ((g.analyticAt hw).contDiffAt.of_le le_top)
      map_smul' := fun c f ↦ by
        change iteratedDeriv n (fun z ↦ c * f z) w = c * iteratedDeriv n f w
        exact iteratedDeriv_const_mul_field c f }
    hb.choose fun f ↦ hb.choose_spec.2 f w (mem_closedBall_zero_iff.mpr le_rfl)

private lemma taylorCoeffCLM_derivReproducingKernel (α : ℝ) [Fact (-1 < α)] (n m : ℕ) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    taylorCoeffCLM α m (derivReproducingKernel α n w hw) =
      if n ≤ m then
        (m.factorial : ℂ)⁻¹ * (m.descFactorial n : ℂ) *
          (pochhammerWeight α m : ℂ) * (star w) ^ (m - n)
      else 0 := by
  let h : ℂ → ℂ := fun z ↦ (1 - star w * z) ^ ((-((n : ℝ) + α + 2) : ℝ) : ℂ)
  have hh_an : AnalyticAt ℂ h 0 :=
    (((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.const_mul (star w))).cpow_const
      fun z hz ↦ one_sub_mem_slitPlane_of_norm_lt_one (by
        rw [norm_mul, norm_star]
        exact (mul_le_of_le_one_right (norm_nonneg w) (mem_ball_zero_iff.mp hz).le).trans_lt
          (mem_ball_zero_iff.mp hw))).analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hp_cd : ContDiffAt ℂ m (· ^ n) (0 : ℂ) := by
    simpa using (contDiffAt_id (𝕜 := ℂ) (x := (0 : ℂ))).pow n
  have hev : (derivReproducingKernel α n w hw : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)]
      fun z : ℂ ↦ (pochhammerWeight α n : ℂ) * ((z ^ n) * h z) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    rw [derivReproducingKernel_apply_of_mem α n w hw hz, div_eq_mul_inv, ← one_div,
      one_div_cpow_eq_cpow_neg, mul_assoc]
  rw [taylorCoeffCLM_apply, hev.iteratedDeriv_eq m,
    iteratedDeriv_const_mul_field (pochhammerWeight α n : ℂ),
    iteratedDeriv_fun_mul hp_cd (hh_an.contDiffAt.of_le le_top)]
  split_ifs with hnm
  · have hsum : (∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℂ) * iteratedDeriv i (· ^ n) (0 : ℂ) * iteratedDeriv (m - i) h 0) =
        (m.choose n : ℂ) * (n.factorial : ℂ) * iteratedDeriv (m - n) h 0 := by
      rw [Finset.sum_eq_single n]
      · rw [iteratedDeriv_fun_pow_zero]; simp
      · intro i _ hin; rw [iteratedDeriv_fun_pow_zero]; simp [hin]
      · intro hn_mem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hnm)) hn_mem
    have hderiv_h : iteratedDeriv (m - n) h 0 =
        (∏ j ∈ Finset.range (m - n), (((n : ℝ) + α + 2 + (j : ℝ) : ℝ) : ℂ)) *
          (star w) ^ (m - n) := by
      simpa [h] using iteratedDeriv_one_sub_mul_cpow_neg_of_norm_mul_lt_one (m - n) (star w)
        ((n : ℝ) + α + 2) (z := 0) (by simp)
    have hpoch : (pochhammerWeight α n : ℂ) *
        (∏ j ∈ Finset.range (m - n), (((n : ℝ) + α + 2 + (j : ℝ) : ℝ) : ℂ)) =
        (pochhammerWeight α m : ℂ) := by
      have hreal := pochhammerWeight_add α n (m - n)
      rw [Nat.add_sub_of_le hnm] at hreal; exact_mod_cast hreal.symm
    have hdesc : (m.choose n : ℂ) * (n.factorial : ℂ) = (m.descFactorial n : ℂ) := by
      exact_mod_cast (mul_comm (m.choose n) n.factorial).trans
        (Nat.descFactorial_eq_factorial_mul_choose m n).symm
    rw [hsum, hderiv_h]
    linear_combination ((m.factorial : ℂ)⁻¹ * (pochhammerWeight α m : ℂ) * (star w) ^ (m - n)) *
      hdesc + ((m.factorial : ℂ)⁻¹ * ((m.choose n : ℂ) * (n.factorial : ℂ)) * (star w) ^ (m - n)) *
      hpoch
  · have hlt : m < n := Nat.lt_of_not_ge hnm
    rw [Finset.sum_eq_zero fun i hi ↦ by
      rw [iteratedDeriv_fun_pow_zero]
      simp [ne_of_lt (Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) hlt)], mul_zero, mul_zero]
/-- Derivative reproducing property:
`⟪derivReproducingKernel α n w hw, f⟫_ℂ = iteratedDeriv n f w`. -/
theorem inner_derivReproducingKernel (α : ℝ) [Fact (-1 < α)] (n : ℕ) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (f : WeightedBergmanHilbert α) :
    ⟪derivReproducingKernel α n w hw, f⟫_ℂ = iteratedDeriv n f w := by
  have hα : -1 < α := Fact.out
  let L₁ : WeightedBergmanHilbert α →L[ℂ] ℂ := innerSL ℂ (derivReproducingKernel α n w hw)
  let L₂ : WeightedBergmanHilbert α →L[ℂ] ℂ := iteratedDerivEvalCLM α n w hw
  have hEq : L₁ = L₂ := eq_of_eq_on_monomial fun m ↦ by
    change ⟪derivReproducingKernel α n w hw, monomial α m⟫_ℂ = iteratedDeriv n (monomial α m) w
    have heq : Set.EqOn (monomial α m : ℂ → ℂ) (· ^ m) (ball (0 : ℂ) 1) :=
      fun z hz ↦ monomial_apply_of_mem α m hz
    rw [← inner_conj_symm, inner_monomial_eq_taylorCoeffCLM, taylorCoeffCLM_derivReproducingKernel,
      heq.iteratedDeriv_of_isOpen isOpen_ball n hw, iteratedDeriv_pow]
    split_ifs with hnm
    · have hp_ne : (pochhammerWeight α m : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pochhammerWeight_pos hα m).ne'
      have hf_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hcancel : (((m.factorial : ℝ) / pochhammerWeight α m : ℝ) : ℂ) *
          ((m.factorial : ℂ)⁻¹ * (m.descFactorial n : ℂ) *
            (pochhammerWeight α m : ℂ) * (star w) ^ (m - n)) =
          (m.descFactorial n : ℂ) * (star w) ^ (m - n) := by push_cast; field_simp [hp_ne, hf_ne]
      rw [hcancel, map_mul, map_natCast, map_pow, Complex.star_def, Complex.conj_conj]
    · rw [mul_zero, map_zero, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hnm),
        Nat.cast_zero, zero_mul]
  simpa [L₁, L₂, iteratedDerivEvalCLM] using congrArg (fun L ↦ L f) hEq
/-- Reproducing-kernel property `⟪reproducingKernel α w hw, f⟫_ℂ = f w`. -/
@[simp] theorem inner_reproducingKernel (α : ℝ) [Fact (-1 < α)] {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (f : WeightedBergmanHilbert α) : ⟪reproducingKernel α w hw, f⟫_ℂ = f w := by
  rw [← derivReproducingKernel_zero_eq α w hw, inner_derivReproducingKernel, iteratedDeriv_zero]
/-- Integral form of the reproducing property in the paper's conjugate-second order. -/
theorem integral_mul_star_reproducingKernel (α : ℝ) [Fact (-1 < α)] {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (f : WeightedBergmanHilbert α) :
    ∫ z, f z * star (reproducingKernel α w hw z) ∂normalizedBergmanMeasure α = f w := by
  rw [← inner_reproducingKernel α hw f, inner_eq_integral]; congr 1; ext z; exact mul_comm _ _
/-- An element of `WeightedBergmanHilbert α` orthogonal to all reproducing kernels vanishes. -/
theorem eq_zero_of_forall_inner_reproducingKernel {α : ℝ} [Fact (-1 < α)]
    {f : WeightedBergmanHilbert α}
    (h : ∀ (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1), ⟪reproducingKernel α w hw, f⟫_ℂ = 0) : f = 0 := by
  ext w hw; rw [← inner_reproducingKernel α hw f, h w hw, WeightedBergmanHilbert.zero_apply]
/-- The `ℂ`-linear span of `{reproducingKernel α w hw : w ∈ ball (0 : ℂ) 1}` is dense in
`WeightedBergmanHilbert α`. -/
theorem dense_span_reproducingKernel (α : ℝ) [Fact (-1 < α)] :
    Dense (Submodule.span ℂ (Set.range fun w : ball (0 : ℂ) 1 ↦ reproducingKernel α w.1 w.2) :
      Set (WeightedBergmanHilbert α)) := by
  let S := Submodule.span ℂ (Set.range fun w : ball (0 : ℂ) 1 ↦ reproducingKernel α w.1 w.2)
  have htop : S.topologicalClosure = ⊤ := S.topologicalClosure_eq_top_iff.mpr
    ((Submodule.eq_bot_iff _).mpr fun f hf ↦ eq_zero_of_forall_inner_reproducingKernel fun w hw ↦
      (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩))
  intro f
  have hmem : f ∈ (S.topologicalClosure : Set (WeightedBergmanHilbert α)) := by rw [htop]; trivial
  rwa [Submodule.topologicalClosure_coe] at hmem
/-- Two continuous `ℂ`-linear operators out of `WeightedBergmanHilbert α` agreeing on every
reproducing kernel `reproducingKernel α w hw` coincide. -/
theorem eq_of_eq_on_reproducingKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {α : ℝ} [Fact (-1 < α)] {T₁ T₂ : WeightedBergmanHilbert α →L[ℂ] E}
    (h : ∀ (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1),
      T₁ (reproducingKernel α w hw) = T₂ (reproducingKernel α w hw)) : T₁ = T₂ := by
  let Kset := Set.range fun w : ball (0 : ℂ) 1 ↦ reproducingKernel α w.1 w.2
  have hspan : Set.EqOn T₁ T₂ (Submodule.span ℂ Kset : Set (WeightedBergmanHilbert α)) := by
    intro g hg; refine Submodule.span_induction (p := fun x _ ↦ T₁ x = T₂ x) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨⟨w, hw⟩, rfl⟩; exact h w hw
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro c x _ hx; simp [hx]
  exact ContinuousLinearMap.ext fun g ↦
    congrFun (Continuous.ext_on (dense_span_reproducingKernel α)
      T₁.continuous T₂.continuous hspan) g
/-- Exact `k`-th complex derivative of `reproducingKernel α w hw` at `ζ ∈ Metric.ball (0 : ℂ) 1`. -/
theorem iteratedDeriv_reproducingKernel (α : ℝ) [Fact (-1 < α)] (k : ℕ) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    iteratedDeriv k (reproducingKernel α w hw) ζ =
      (pochhammerWeight α k : ℂ) * (star w) ^ k /
        (1 - star w * ζ) ^ (((k : ℝ) + α + 2 : ℝ) : ℂ) := by
  have heq : Set.EqOn (reproducingKernel α w hw : ℂ → ℂ)
      (fun z : ℂ ↦ (1 - star w * z) ^ ((-(α + 2) : ℝ) : ℂ)) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [reproducingKernel_apply_of_mem α w hw hz, one_div_cpow_eq_cpow_neg,
      show -(2 + α) = -(α + 2) by ring]
  have hw_le : ‖star w‖ ≤ 1 := by rw [norm_star]; exact (mem_ball_zero_iff.mp hw).le
  rw [heq.iteratedDeriv_of_isOpen isOpen_ball k hζ,
    iteratedDeriv_one_sub_mul_cpow_neg k hw_le (α + 2) hζ,
    div_eq_mul_inv, ← one_div, one_div_cpow_eq_cpow_neg, pochhammerWeight_def]
  push_cast; congr 2; ring

/-! ### 4. Antiunitary Conjugation $\mathcal{C}_{\mu, \eta}$ -/

private lemma mapsTo_mul_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) :
    Set.MapsTo (fun z : ℂ ↦ u * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff, norm_mul, hu, one_mul]; exact mem_ball_zero_iff.mp hz
private lemma norm_compOp_rot_eq {α : ℝ} [Fact (-1 < α)] {u : ℂ} (hu : ‖u‖ = 1)
    (g : Complex.DiskWeightedBergmanSpace 2 α) :
    ‖Complex.DiskWeightedBergmanSpace.compOp 2 α
        (differentiableOn_id.const_mul u) (mapsTo_mul_of_norm_eq_one hu) g‖ = ‖g‖ := by
  have hle : ∀ {v : ℂ} (hv : ‖v‖ = 1) (h : Complex.DiskWeightedBergmanSpace 2 α),
      ‖Complex.DiskWeightedBergmanSpace.compOp 2 α
          (differentiableOn_id.const_mul v) (mapsTo_mul_of_norm_eq_one hv) h‖ ≤ ‖h‖ :=
    fun {v} hv h ↦ by
      have hop := Complex.DiskWeightedBergmanSpace.norm_compOp_eq_one_of_apply_zero 2 α
        (differentiableOn_id.const_mul v) (mapsTo_mul_of_norm_eq_one hv) (mul_zero v)
      simpa [hop] using (Complex.DiskWeightedBergmanSpace.compOp 2 α
        (differentiableOn_id.const_mul v) (mapsTo_mul_of_norm_eq_one hv)).le_opNorm h
  have hsu : ‖star u‖ = 1 := by rw [norm_star, hu]
  let C₁ := Complex.DiskWeightedBergmanSpace.compOp 2 α
    (differentiableOn_id.const_mul u) (mapsTo_mul_of_norm_eq_one hu)
  let C₂ := Complex.DiskWeightedBergmanSpace.compOp 2 α
    (differentiableOn_id.const_mul (star u)) (mapsTo_mul_of_norm_eq_one hsu)
  have hinv : C₂ (C₁ g) = g := by
    ext z hz
    have hsz : star u * z ∈ ball (0 : ℂ) 1 := mapsTo_mul_of_norm_eq_one hsu hz
    simp only [C₁, C₂, Complex.DiskWeightedBergmanSpace.compOp_apply_of_mem _ _ _ _ _ hz,
      Complex.DiskWeightedBergmanSpace.compOp_apply_of_mem _ _ _ _ _ hsz]
    rw [← mul_assoc, mul_comm u (star u), Complex.star_def, Complex.conj_mul', hu]; norm_num
  exact le_antisymm (hle hu g) (calc
    ‖g‖ = ‖C₂ (C₁ g)‖ := by rw [hinv]
    _ ≤ ‖C₁ g‖ := hle hsu (C₁ g))
private def weightedBergmanConjLinear (α : ℝ) [Fact (-1 < α)] (μ η : ℂ) (hη : ‖η‖ = 1) :
    WeightedBergmanHilbert α →ₗ⋆[ℂ] WeightedBergmanHilbert α :=
  have hsη : ‖star η‖ = 1 := by rw [norm_star, hη]
  let rot := Complex.DiskWeightedBergmanSpace.compOp 2 α
    (differentiableOn_id.const_mul (star η)) (mapsTo_mul_of_norm_eq_one hsη)
  { toFun := fun f ↦ WeightedBergmanHilbert.ofDiskSpace
      (μ • Complex.DiskWeightedBergmanSpace.conjInvolution 2 α (rot f.toDiskSpace))
    map_add' := fun f g ↦ by ext z hz; simp [hz]
    map_smul' := fun c f ↦ by
      ext z _
      change μ * (Complex.DiskWeightedBergmanSpace.conjInvolution 2 α (rot (c • f.toDiskSpace))) z =
        (starRingEnd ℂ) c * (μ *
          (Complex.DiskWeightedBergmanSpace.conjInvolution 2 α (rot f.toDiskSpace)) z)
      rw [map_smul, map_smulₛₗ, Complex.DiskWeightedBergmanSpace.smul_apply]; ring }
private lemma weightedBergmanConjLinear_apply_of_mem (α : ℝ) [Fact (-1 < α)] (μ η : ℂ)
    (hη : ‖η‖ = 1) (f : WeightedBergmanHilbert α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    weightedBergmanConjLinear α μ η hη f z = μ * star (f (star (η * z))) := by
  have hsz : star z ∈ ball (0 : ℂ) 1 := by simpa using hz
  simp only [weightedBergmanConjLinear, LinearMap.coe_mk, AddHom.coe_mk,
    WeightedBergmanHilbert.coe_ofDiskSpace, Complex.DiskWeightedBergmanSpace.smul_apply,
    Complex.DiskWeightedBergmanSpace.conjInvolution_apply_of_mem _ hz,
    Complex.DiskWeightedBergmanSpace.compOp_apply_of_mem _ _ _ _ _ hsz,
    WeightedBergmanHilbert.toDiskSpace_apply, star_mul']
private lemma weightedBergmanConjLinear_involutive (α : ℝ) [Fact (-1 < α)] (μ η : ℂ)
    (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1) :
    Function.Involutive (weightedBergmanConjLinear α μ η hη) := fun f ↦ by
  ext z hz
  have hηz : star (η * z) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_star, norm_mul, hη, one_mul]; exact mem_ball_zero_iff.mp hz
  rw [weightedBergmanConjLinear_apply_of_mem α μ η hη _ hz,
    weightedBergmanConjLinear_apply_of_mem α μ η hη f hηz, star_mul', star_star, ← mul_assoc,
    mul_comm μ (star μ), Complex.star_def, Complex.conj_mul', hμ]
  have harg : (starRingEnd ℂ) (η * (starRingEnd ℂ) (η * z)) = z := by
    rw [map_mul, Complex.conj_conj, ← mul_assoc, mul_comm (starRingEnd ℂ η) η,
      Complex.mul_conj', hη]; norm_num
  rw [harg]; norm_num
private lemma norm_weightedBergmanConjLinear (α : ℝ) [Fact (-1 < α)] (μ η : ℂ)
    (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1) (f : WeightedBergmanHilbert α) :
    ‖weightedBergmanConjLinear α μ η hη f‖ = ‖f‖ := by
  have hsη : ‖star η‖ = 1 := by rw [norm_star, hη]
  dsimp only [weightedBergmanConjLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [WeightedBergmanHilbert.norm_eq_sqrt_mul_norm_toDiskSpace,
    WeightedBergmanHilbert.norm_eq_sqrt_mul_norm_toDiskSpace]
  congr 1
  rw [norm_smul, hμ, one_mul, (Complex.DiskWeightedBergmanSpace.conjInvolution 2 α).norm_map,
    norm_compOp_rot_eq hsη]
/-- The antiunitary involution $\mathcal{C}_{\mu, \eta} f(z) = \mu\,\overline{f(\overline{\eta z})}$
on `WeightedBergmanHilbert α` for unimodular parameters `‖μ‖ = 1` and `‖η‖ = 1`. -/
def weightedBergmanConj (α : ℝ) [Fact (-1 < α)] (μ η : ℂ) (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1) :
    WeightedBergmanHilbert α ≃ₗᵢ⋆[ℂ] WeightedBergmanHilbert α :=
  InnerProductSpace.conjugationOfInvolutiveIsometry (weightedBergmanConjLinear α μ η hη)
    (weightedBergmanConjLinear_involutive α μ η hμ hη)
    (norm_weightedBergmanConjLinear α μ η hμ hη)
/-- Pointwise evaluation of `weightedBergmanConj α μ η hμ hη f` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] theorem weightedBergmanConj_apply_of_mem (α : ℝ) [Fact (-1 < α)] (μ η : ℂ)
    (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1) (f : WeightedBergmanHilbert α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    weightedBergmanConj α μ η hμ hη f z = μ * star (f (star (η * z))) :=
  weightedBergmanConjLinear_apply_of_mem α μ η hη f hz
/-- `weightedBergmanConj α μ η hμ hη` is an antiunitary conjugation on
`WeightedBergmanHilbert α`. -/
theorem isConjugation_weightedBergmanConj (α : ℝ) [Fact (-1 < α)] (μ η : ℂ)
    (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1) :
    InnerProductSpace.IsConjugation (weightedBergmanConj α μ η hμ hη) :=
  InnerProductSpace.isConjugation_conjugationOfInvolutiveIsometry _ _ _
/-- Action of `weightedBergmanConj` on `monomial α n`:
$\mathcal{C}_{\mu,\eta}(z^n) = \mu \eta^n z^n$. -/
@[simp] theorem weightedBergmanConj_monomial (α : ℝ) [Fact (-1 < α)] (μ η : ℂ)
    (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1) (n : ℕ) :
    weightedBergmanConj α μ η hμ hη (monomial α n) = (μ * η ^ n) • monomial α n := by
  ext z hz
  have hηz : star (η * z) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_star, norm_mul, hη, one_mul]; exact mem_ball_zero_iff.mp hz
  rw [weightedBergmanConj_apply_of_mem α μ η hμ hη _ hz, monomial_apply_of_mem α n hηz,
    WeightedBergmanHilbert.smul_apply, monomial_apply_of_mem α n hz, star_pow, star_star, mul_pow]
  ring
private lemma star_cpow_ofReal_of_norm_lt_one {u : ℂ} (hu : ‖u‖ < 1) (s : ℝ) :
    star ((1 - star u) ^ ((s : ℝ) : ℂ)) = (1 - u) ^ ((s : ℝ) : ℂ) := by
  have hconj := Complex.conj_cpow (1 - u) ((s : ℝ) : ℂ)
    (Complex.slitPlane_arg_ne_pi (one_sub_mem_slitPlane_of_norm_lt_one hu))
  simp only [map_sub, map_one, Complex.conj_ofReal] at hconj
  exact (congrArg (starRingEnd ℂ) hconj).trans (Complex.conj_conj _)
/-- Pointwise evaluation of `weightedBergmanConj` on `reproducingKernel α w hw`:
$\mathcal{C}_{\mu,\eta} K_w(z) = \frac{\mu}{(1 - \eta w z)^{\alpha + 2}}$. -/
theorem weightedBergmanConj_reproducingKernel_apply_of_mem (α : ℝ) [Fact (-1 < α)] (μ η : ℂ)
    (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    weightedBergmanConj α μ η hμ hη (reproducingKernel α w hw) z =
      μ / (1 - η * w * z) ^ ((α + 2 : ℝ) : ℂ) := by
  have hηz : star (η * z) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_star, norm_mul, hη, one_mul]; exact mem_ball_zero_iff.mp hz
  have hu : ‖η * w * z‖ < 1 := by
    rw [norm_mul, norm_mul, hη, one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg w) (mem_ball_zero_iff.mp hz).le).trans_lt
      (mem_ball_zero_iff.mp hw)
  rw [weightedBergmanConj_apply_of_mem α μ η hμ hη _ hz,
    reproducingKernel_apply_of_mem α w hw hηz, one_div, star_inv₀,
    show star w * star (η * z) = star (η * w * z) by simp [star_mul', mul_assoc, mul_left_comm],
    show (2 + α : ℝ) = α + 2 by ring, star_cpow_ofReal_of_norm_lt_one hu (α + 2), div_eq_mul_inv]
/-- Pointwise evaluation of `weightedBergmanConj` on `derivReproducingKernel α n w hw`:
`μ * p_n * (η * z) ^ n / (1 - w * η * z) ^ (n + α + 2)` on `Metric.ball (0 : ℂ) 1`. -/
theorem weightedBergmanConj_derivReproducingKernel_apply_of_mem (α : ℝ) [Fact (-1 < α)] (μ η : ℂ)
    (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1) (n : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    weightedBergmanConj α μ η hμ hη (derivReproducingKernel α n w hw) z =
      μ * (pochhammerWeight α n : ℂ) * (η * z) ^ n /
        (1 - w * η * z) ^ (((n : ℝ) + α + 2 : ℝ) : ℂ) := by
  have hηz : star (η * z) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_star, norm_mul, hη, one_mul]; exact mem_ball_zero_iff.mp hz
  have hu : ‖w * η * z‖ < 1 := by
    rw [norm_mul, norm_mul, hη, mul_one]
    exact (mul_le_of_le_one_right (norm_nonneg w) (mem_ball_zero_iff.mp hz).le).trans_lt
      (mem_ball_zero_iff.mp hw)
  rw [weightedBergmanConj_apply_of_mem α μ η hμ hη _ hz,
    derivReproducingKernel_apply_of_mem α n w hw hηz, div_eq_mul_inv, star_mul', star_mul',
    Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_pow, star_star, star_inv₀,
    show star w * star (η * z) = star (w * η * z) by simp [star_mul', mul_assoc],
    star_cpow_ofReal_of_norm_lt_one hu ((n : ℝ) + α + 2), div_eq_mul_inv]; ring
/-- Exact `k`-th complex derivative of `weightedBergmanConj α μ η hμ hη (reproducingKernel α w hw)`
at any `ζ ∈ Metric.ball (0 : ℂ) 1`. -/
theorem iteratedDeriv_weightedBergmanConj_reproducingKernel (α : ℝ) [Fact (-1 < α)] (μ η : ℂ)
    (hμ : ‖μ‖ = 1) (hη : ‖η‖ = 1) (k : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) 1) :
    iteratedDeriv k (weightedBergmanConj α μ η hμ hη (reproducingKernel α w hw)) ζ =
      μ * (pochhammerWeight α k : ℂ) * (η * w) ^ k /
        (1 - η * w * ζ) ^ (((k : ℝ) + α + 2 : ℝ) : ℂ) := by
  have heq : Set.EqOn
      (weightedBergmanConj α μ η hμ hη (reproducingKernel α w hw) : ℂ → ℂ)
      (fun z : ℂ ↦ μ * (1 - (η * w) * z) ^ ((-(α + 2) : ℝ) : ℂ)) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [weightedBergmanConj_reproducingKernel_apply_of_mem α μ η hμ hη hw hz,
      div_eq_mul_inv, ← one_div, one_div_cpow_eq_cpow_neg]
  have hηw_le : ‖η * w‖ ≤ 1 := by rw [norm_mul, hη, one_mul]; exact (mem_ball_zero_iff.mp hw).le
  rw [heq.iteratedDeriv_of_isOpen isOpen_ball k hζ, iteratedDeriv_const_mul_field μ,
    iteratedDeriv_one_sub_mul_cpow_neg k hηw_le (α + 2) hζ,
    div_eq_mul_inv, ← one_div, one_div_cpow_eq_cpow_neg, pochhammerWeight_def,
    show (-(α + 2 + (k : ℝ)) : ℝ) = -((k : ℝ) + α + 2) by ring]
  push_cast; ring

/-! ### 5. Weighted and Generalized Composition-Differentiation Operators and Adjoint Lemmas -/

/-- Predicate expressing that `φ : ℂ → ℂ` is a holomorphic self-map of `Metric.ball (0 : ℂ) 1`. -/
def IsAnalyticSelfMap (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧ Set.MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
/-- Definitional expansion of `IsAnalyticSelfMap`. -/
theorem isAnalyticSelfMap_def (φ : ℂ → ℂ) :
    IsAnalyticSelfMap φ =
      (DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
        Set.MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) := by rfl
@[simp, grind =] theorem isAnalyticSelfMap_iff {φ : ℂ → ℂ} :
    IsAnalyticSelfMap φ ↔
      DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧
        Set.MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by rfl
/-- Extract holomorphicity on `Metric.ball (0 : ℂ) 1` from `IsAnalyticSelfMap`. -/
theorem IsAnalyticSelfMap.differentiableOn {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) :
    DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := hφ.1
/-- Extract disc self-mapping from `IsAnalyticSelfMap`. -/
theorem IsAnalyticSelfMap.mapsTo {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) :
    Set.MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := hφ.2
/-- Raw composition-differentiation action $(D_{n,\phi} f)(z) = f^{(n)}(\phi(z))$. -/
def compDiffFun (n : ℕ) (φ : ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := iteratedDeriv n f (φ z)
/-- Definitional expansion of `compDiffFun`. -/
theorem compDiffFun_def (n : ℕ) (φ f : ℂ → ℂ) (z : ℂ) :
    compDiffFun n φ f z = iteratedDeriv n f (φ z) := by rfl
@[simp, grind =] theorem compDiffFun_apply (n : ℕ) (φ f : ℂ → ℂ) (z : ℂ) :
    compDiffFun n φ f z = iteratedDeriv n f (φ z) := by rfl
/-- Raw weighted composition-differentiation action
$(D_{n,\psi,\phi} f)(z) = \psi(z)\,f^{(n)}(\phi(z))$. -/
def weightedCompDiffFun (n : ℕ) (ψ φ : ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ψ z * iteratedDeriv n f (φ z)
/-- Definitional expansion of `weightedCompDiffFun`. -/
theorem weightedCompDiffFun_def (n : ℕ) (ψ φ f : ℂ → ℂ) (z : ℂ) :
    weightedCompDiffFun n ψ φ f z = ψ z * iteratedDeriv n f (φ z) := by rfl
@[simp, grind =] theorem weightedCompDiffFun_apply (n : ℕ) (ψ φ f : ℂ → ℂ) (z : ℂ) :
    weightedCompDiffFun n ψ φ f z = ψ z * iteratedDeriv n f (φ z) := by rfl
/-- Raw generalized weighted composition-differentiation action
$(L_{n,\psi,\phi} f)(z) = \sum_{k=1}^n c_k\,\psi_k(z)\,f^{(k)}(\phi(z))$. -/
def genWeightedCompDiffFun (n : ℕ) (c : ℕ → ℂ) (ψ : ℕ → ℂ → ℂ) (φ : ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) :
    ℂ := ∑ k ∈ Finset.Icc 1 n, c k * weightedCompDiffFun k (ψ k) φ f z
/-- Definitional expansion of `genWeightedCompDiffFun`. -/
theorem genWeightedCompDiffFun_def (n : ℕ) (c : ℕ → ℂ) (ψ : ℕ → ℂ → ℂ) (φ f : ℂ → ℂ) (z : ℂ) :
    genWeightedCompDiffFun n c ψ φ f z =
      ∑ k ∈ Finset.Icc 1 n, c k * weightedCompDiffFun k (ψ k) φ f z := by rfl
@[simp, grind =]
theorem genWeightedCompDiffFun_apply (n : ℕ) (c : ℕ → ℂ) (ψ : ℕ → ℂ → ℂ) (φ f : ℂ → ℂ) (z : ℂ) :
    genWeightedCompDiffFun n c ψ φ f z =
      ∑ k ∈ Finset.Icc 1 n, c k * weightedCompDiffFun k (ψ k) φ f z := by rfl
-- Remark 1.1 (i)--(iii)
/-- At differentiation order `n = 0`, `weightedCompDiffFun 0 ψ φ f z` reduces to `ψ z * f (φ z)`. -/
theorem weightedCompDiffFun_zero (ψ φ f : ℂ → ℂ) (z : ℂ) :
    weightedCompDiffFun 0 ψ φ f z = ψ z * f (φ z) := by simp [weightedCompDiffFun]
/-- For `ψ = 1` and `n = 1`, `weightedCompDiffFun 1 (fun _ ↦ 1) φ f z = deriv f (φ z)`. -/
theorem weightedCompDiffFun_one_const_one (φ f : ℂ → ℂ) (z : ℂ) :
    weightedCompDiffFun 1 (fun _ ↦ 1) φ f z = deriv f (φ z) := by simp [weightedCompDiffFun]
/-- For `ψ = deriv φ` and `n = 1`, `weightedCompDiffFun 1 (deriv φ) φ f z = deriv (f ∘ φ) z` on
`Metric.ball (0 : ℂ) 1`. -/
theorem weightedCompDiffFun_one_deriv {φ f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hφ : IsAnalyticSelfMap φ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    weightedCompDiffFun 1 (deriv φ) φ f z = deriv (f ∘ φ) z := by
  rw [weightedCompDiffFun_apply, iteratedDeriv_one,
    deriv_comp z (hf.differentiableAt (isOpen_ball.mem_nhds (hφ.mapsTo hz)))
      (hφ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)), mul_comm]
/-- Boundedness of $D_{n,\psi,\phi}$ as a continuous linear operator on
`WeightedBergmanHilbert α`. -/
def IsBoundedWeightedCompDiff (α : ℝ) [Fact (-1 < α)] (n : ℕ) (ψ φ : ℂ → ℂ) : Prop :=
  ∃ T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α,
    ∀ (f : WeightedBergmanHilbert α), ∀ z ∈ ball (0 : ℂ) 1,
      T f z = weightedCompDiffFun n ψ φ f z
/-- Definitional expansion of `IsBoundedWeightedCompDiff`. -/
theorem isBoundedWeightedCompDiff_def (α : ℝ) [Fact (-1 < α)] (n : ℕ) (ψ φ : ℂ → ℂ) :
    IsBoundedWeightedCompDiff α n ψ φ =
      ∃ T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α,
        ∀ (f : WeightedBergmanHilbert α), ∀ z ∈ ball (0 : ℂ) 1,
          T f z = weightedCompDiffFun n ψ φ f z := by rfl
@[grind =] theorem isBoundedWeightedCompDiff_iff {α : ℝ} [Fact (-1 < α)] {n : ℕ} {ψ φ : ℂ → ℂ} :
    IsBoundedWeightedCompDiff α n ψ φ ↔
      ∃ T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α,
        ∀ (f : WeightedBergmanHilbert α), ∀ z ∈ ball (0 : ℂ) 1,
          T f z = weightedCompDiffFun n ψ φ f z := by rfl
/-- The bundled continuous linear operator $D_{n,\psi,\phi}$ on `WeightedBergmanHilbert α`. -/
def weightedCompDiffOp {α : ℝ} [Fact (-1 < α)] {n : ℕ} {ψ φ : ℂ → ℂ}
    (h : IsBoundedWeightedCompDiff α n ψ φ) :
    WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α := h.choose
@[simp, grind =] theorem weightedCompDiffOp_apply_of_mem {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {ψ φ : ℂ → ℂ} (h : IsBoundedWeightedCompDiff α n ψ φ) (f : WeightedBergmanHilbert α)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    weightedCompDiffOp h f z = weightedCompDiffFun n ψ φ f z := h.choose_spec f z hz
/-- Uniqueness of the bounded operator realizing `weightedCompDiffFun n ψ φ`. -/
theorem eq_weightedCompDiffOp {α : ℝ} [Fact (-1 < α)] {n : ℕ} {ψ φ : ℂ → ℂ}
    (h : IsBoundedWeightedCompDiff α n ψ φ)
    {T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α}
    (hT : ∀ (f : WeightedBergmanHilbert α), ∀ z ∈ ball (0 : ℂ) 1,
      T f z = weightedCompDiffFun n ψ φ f z) : T = weightedCompDiffOp h :=
  ContinuousLinearMap.ext fun f ↦ WeightedBergmanHilbert.ext fun z hz ↦ by
    rw [hT f z hz, weightedCompDiffOp_apply_of_mem h f hz]
/-- Boundedness of $L_{n,\psi,\phi} = \sum_{k=1}^n c_k D_{k,\psi_k,\phi}$ on
`WeightedBergmanHilbert α`. -/
def IsBoundedGenWeightedCompDiff (α : ℝ) [Fact (-1 < α)] (n : ℕ) (c : ℕ → ℂ)
    (ψ : ℕ → ℂ → ℂ) (φ : ℂ → ℂ) : Prop :=
  ∃ T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α,
    ∀ (f : WeightedBergmanHilbert α), ∀ z ∈ ball (0 : ℂ) 1,
      T f z = genWeightedCompDiffFun n c ψ φ f z
/-- Definitional expansion of `IsBoundedGenWeightedCompDiff`. -/
theorem isBoundedGenWeightedCompDiff_def (α : ℝ) [Fact (-1 < α)] (n : ℕ) (c : ℕ → ℂ)
    (ψ : ℕ → ℂ → ℂ) (φ : ℂ → ℂ) :
    IsBoundedGenWeightedCompDiff α n c ψ φ =
      ∃ T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α,
        ∀ (f : WeightedBergmanHilbert α), ∀ z ∈ ball (0 : ℂ) 1,
          T f z = genWeightedCompDiffFun n c ψ φ f z := by rfl
@[grind =] theorem isBoundedGenWeightedCompDiff_iff {α : ℝ} [Fact (-1 < α)] {n : ℕ} {c : ℕ → ℂ}
    {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} :
    IsBoundedGenWeightedCompDiff α n c ψ φ ↔
      ∃ T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α,
        ∀ (f : WeightedBergmanHilbert α), ∀ z ∈ ball (0 : ℂ) 1,
          T f z = genWeightedCompDiffFun n c ψ φ f z := by rfl
/-- The bundled continuous linear operator $L_{n,\psi,\phi}$ on `WeightedBergmanHilbert α`. -/
def genWeightedCompDiffOp {α : ℝ} [Fact (-1 < α)] {n : ℕ} {c : ℕ → ℂ}
    {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} (h : IsBoundedGenWeightedCompDiff α n c ψ φ) :
    WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α := h.choose
@[simp, grind =] theorem genWeightedCompDiffOp_apply_of_mem {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {c : ℕ → ℂ} {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} (h : IsBoundedGenWeightedCompDiff α n c ψ φ)
    (f : WeightedBergmanHilbert α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    genWeightedCompDiffOp h f z = genWeightedCompDiffFun n c ψ φ f z := h.choose_spec f z hz
/-- Uniqueness of the bounded operator realizing `genWeightedCompDiffFun n c ψ φ`. -/
theorem eq_genWeightedCompDiffOp {α : ℝ} [Fact (-1 < α)] {n : ℕ} {c : ℕ → ℂ}
    {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} (h : IsBoundedGenWeightedCompDiff α n c ψ φ)
    {T : WeightedBergmanHilbert α →L[ℂ] WeightedBergmanHilbert α}
    (hT : ∀ (f : WeightedBergmanHilbert α), ∀ z ∈ ball (0 : ℂ) 1,
      T f z = genWeightedCompDiffFun n c ψ φ f z) : T = genWeightedCompDiffOp h :=
  ContinuousLinearMap.ext fun f ↦ WeightedBergmanHilbert.ext fun z hz ↦ by
    rw [hT f z hz, genWeightedCompDiffOp_apply_of_mem h f hz]
private lemma sum_weightedBergmanHilbert_apply {α : ℝ} {ι : Type*} (s : Finset ι)
    (F : ι → WeightedBergmanHilbert α) (z : ℂ) : (∑ i ∈ s, F i) z = ∑ i ∈ s, F i z := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, WeightedBergmanHilbert.add_apply, ih]
private lemma sum_comp_apply_of_mem {α : ℝ} [Fact (-1 < α)] {n : ℕ} (c : ℕ → ℂ)
    {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ}
    (hD : ∀ k ∈ Finset.Icc 1 n, IsBoundedWeightedCompDiff α k (ψ k) φ)
    (f : WeightedBergmanHilbert α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (∑ k ∈ (Finset.Icc 1 n).attach, c k.1 • weightedCompDiffOp (hD k.1 k.2)) f z =
      genWeightedCompDiffFun n c ψ φ f z := by
  rw [sum_apply, sum_weightedBergmanHilbert_apply, genWeightedCompDiffFun_apply]
  simp_rw [smul_apply, WeightedBergmanHilbert.smul_apply, weightedCompDiffOp_apply_of_mem _ f hz]
  exact Finset.sum_attach (Finset.Icc 1 n) fun k ↦ c k * weightedCompDiffFun k (ψ k) φ f z
/-- Boundedness of each component $D_{k,\psi_k,\phi}$ (`1 ≤ k ≤ n`) implies boundedness of
$L_{n,\psi,\phi}$. -/
theorem isBoundedGenWeightedCompDiff_of_forall {α : ℝ} [Fact (-1 < α)] {n : ℕ} (c : ℕ → ℂ)
    {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ}
    (hD : ∀ k ∈ Finset.Icc 1 n, IsBoundedWeightedCompDiff α k (ψ k) φ) :
    IsBoundedGenWeightedCompDiff α n c ψ φ :=
  ⟨∑ k ∈ (Finset.Icc 1 n).attach, c k.1 • weightedCompDiffOp (hD k.1 k.2),
    fun f _ hz ↦ sum_comp_apply_of_mem c hD f hz⟩
/-- Operator decomposition `genWeightedCompDiffOp hL = ∑ k ∈ Icc 1 n, c_k • D_{k,ψ_k,φ}`. -/
theorem genWeightedCompDiffOp_eq_sum {α : ℝ} [Fact (-1 < α)] {n : ℕ} {c : ℕ → ℂ}
    {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ}
    (hD : ∀ k ∈ Finset.Icc 1 n, IsBoundedWeightedCompDiff α k (ψ k) φ)
    (hL : IsBoundedGenWeightedCompDiff α n c ψ φ) :
    genWeightedCompDiffOp hL =
      ∑ k ∈ (Finset.Icc 1 n).attach, c k.1 • weightedCompDiffOp (hD k.1 k.2) :=
  (eq_genWeightedCompDiffOp hL fun f _ hz ↦ sum_comp_apply_of_mem c hD f hz).symm
private lemma single_comp_apply_of_mem {α : ℝ} [Fact (-1 < α)] {n : ℕ} (hn : 1 ≤ n)
    {ψ φ : ℂ → ℂ} (hD : IsBoundedWeightedCompDiff α n ψ φ) (f : WeightedBergmanHilbert α)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    weightedCompDiffOp hD f z =
      genWeightedCompDiffFun n (fun k ↦ if k = n then 1 else 0) (fun _ ↦ ψ) φ f z := by
  rw [weightedCompDiffOp_apply_of_mem hD f hz, genWeightedCompDiffFun_apply,
    Finset.sum_eq_single n]
  · simp
  · intro k _ hkn; simp [hkn]
  · intro hn_mem; exact absurd (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) hn_mem
/-- Single-term specialization turning a bounded `D_{n,ψ,φ}` (`1 ≤ n`) into a bounded
`L_{n,ψ,φ}`. -/
theorem isBoundedGenWeightedCompDiff_single {α : ℝ} [Fact (-1 < α)] {n : ℕ} (hn : 1 ≤ n)
    {ψ φ : ℂ → ℂ} (hD : IsBoundedWeightedCompDiff α n ψ φ) :
    IsBoundedGenWeightedCompDiff α n (fun k ↦ if k = n then 1 else 0) (fun _ ↦ ψ) φ :=
  ⟨weightedCompDiffOp hD, fun f _ hz ↦ single_comp_apply_of_mem hn hD f hz⟩
/-- For `1 ≤ n`, the single-term generalized operator equals `weightedCompDiffOp hD`. -/
theorem genWeightedCompDiffOp_single_eq {α : ℝ} [Fact (-1 < α)] {n : ℕ} (hn : 1 ≤ n)
    {ψ φ : ℂ → ℂ} (hD : IsBoundedWeightedCompDiff α n ψ φ) :
    genWeightedCompDiffOp (isBoundedGenWeightedCompDiff_single hn hD) = weightedCompDiffOp hD :=
  (eq_genWeightedCompDiffOp (isBoundedGenWeightedCompDiff_single hn hD)
    fun f _ hz ↦ single_comp_apply_of_mem hn hD f hz).symm
-- Lemma 2.1
/-- Adjoint action of a bounded weighted composition-differentiation operator on a reproducing
kernel: $D^*_{n,\psi,\phi} K_w = \overline{\psi(w)}\,K^{[n]}_{\phi(w)}$. -/
theorem adjoint_weightedCompDiffOp_reproducingKernel {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {ψ φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) (hD : IsBoundedWeightedCompDiff α n ψ φ)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (weightedCompDiffOp hD).adjoint (reproducingKernel α w hw) =
      star (ψ w) • derivReproducingKernel α n (φ w) (hφ.mapsTo hw) := by
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_reproducingKernel,
    weightedCompDiffOp_apply_of_mem hD f hw, weightedCompDiffFun_apply,
    inner_smul_left, Complex.star_def, Complex.conj_conj,
    inner_derivReproducingKernel α n (hφ.mapsTo hw) f]
-- Lemma 2.2
/-- Adjoint action of a bounded generalized weighted composition-differentiation operator on a
reproducing kernel:
$L^*_{n,\psi,\phi} K_w = \sum_{k=1}^n \overline{c_k \psi_k(w)}\,K^{[k]}_{\phi(w)}$. -/
theorem adjoint_genWeightedCompDiffOp_reproducingKernel {α : ℝ} [Fact (-1 < α)] {n : ℕ}
    {c : ℕ → ℂ} {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ)
    (hL : IsBoundedGenWeightedCompDiff α n c ψ φ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (genWeightedCompDiffOp hL).adjoint (reproducingKernel α w hw) =
      ∑ k ∈ Finset.Icc 1 n,
        star (c k * ψ k w) • derivReproducingKernel α k (φ w) (hφ.mapsTo hw) := by
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_reproducingKernel,
    genWeightedCompDiffOp_apply_of_mem hL f hw, genWeightedCompDiffFun_apply, sum_inner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [weightedCompDiffFun_apply, inner_smul_left, Complex.star_def, Complex.conj_conj,
    inner_derivReproducingKernel α k (hφ.mapsTo hw) f, mul_assoc]
private lemma analyticOnNhd_iteratedDeriv (n : ℕ) {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (iteratedDeriv n f) U := by
  induction n generalizing f with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ']; exact ih fun z hz ↦ (hf z hz).deriv

/-- Concrete boundedness criterion: if `ψ` is holomorphic and bounded on `Metric.ball (0 : ℂ) 1`
and `φ` is holomorphic on `Metric.ball (0 : ℂ) 1` mapping into `Metric.closedBall (0 : ℂ) r`
(`0 ≤ r < 1`), then $D_{n,\psi,\phi}$ is bounded on `WeightedBergmanHilbert α` for every `n : ℕ`. -/
theorem isBoundedWeightedCompDiff_of_mapsTo_closedBall {α : ℝ} [Fact (-1 < α)] (n : ℕ)
    {ψ φ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1))
    (hψ_bdd : ∃ M ≥ 0, ∀ z ∈ ball (0 : ℂ) 1, ‖ψ z‖ ≤ M)
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : ∃ r < 1, 0 ≤ r ∧ Set.MapsTo φ (ball (0 : ℂ) 1) (closedBall (0 : ℂ) r)) :
    IsBoundedWeightedCompDiff α n ψ φ := by
  obtain ⟨M, hM0, hM⟩ := hψ_bdd
  obtain ⟨r, hr1, _, hmaps_r⟩ := hφ_maps
  have hφ_ball := hmaps_r.mono_right (closedBall_subset_ball hr1)
  obtain ⟨K, hK0, hK⟩ := exists_norm_iteratedDeriv_le_on_closedBall α n hr1
  have hpt_bound : ∀ (f : WeightedBergmanHilbert α), ∀ z ∈ ball (0 : ℂ) 1,
      ‖weightedCompDiffFun n ψ φ f z‖ ≤ (M * K) * ‖f‖ := fun f z hz ↦ by
    rw [weightedCompDiffFun_apply, norm_mul, mul_assoc]
    exact mul_le_mul (hM z hz) (hK f (φ z) (hmaps_r hz)) (norm_nonneg _) hM0
  have hdiff_act : ∀ f : WeightedBergmanHilbert α,
      DifferentiableOn ℂ (weightedCompDiffFun n ψ φ f) (ball (0 : ℂ) 1) := fun f ↦
    hψ.mul (((analyticOnNhd_iteratedDeriv n f.analyticOnNhd).differentiableOn).comp
      hφ_diff hφ_ball)
  have hmemLp_act : ∀ f : WeightedBergmanHilbert α,
      MemLp (weightedCompDiffFun n ψ φ f) 2 (normalizedBergmanMeasure α) := fun f ↦
    MemLp.of_bound
      (aestronglyMeasurable_normalizedBergmanMeasure_of_continuousOn (hdiff_act f).continuousOn)
      ((M * K) * ‖f‖) ((ae_mem_ball_normalizedBergmanMeasure α).mono fun z hz ↦ hpt_bound f z hz)
  refine ⟨LinearMap.mkContinuous
    { toFun := fun f ↦ mkOfDifferentiableOn α (weightedCompDiffFun n ψ φ f)
        (hdiff_act f) (hmemLp_act f)
      map_add' := fun f g ↦ WeightedBergmanHilbert.ext fun z hz ↦ by
        rw [WeightedBergmanHilbert.mkOfDifferentiableOn_apply_of_mem α _ (hdiff_act _)
          (hmemLp_act _) hz, WeightedBergmanHilbert.add_apply,
          WeightedBergmanHilbert.mkOfDifferentiableOn_apply_of_mem α _ (hdiff_act f)
          (hmemLp_act f) hz, WeightedBergmanHilbert.mkOfDifferentiableOn_apply_of_mem α _
          (hdiff_act g) (hmemLp_act g) hz]
        simp only [weightedCompDiffFun_apply]
        change ψ z * iteratedDeriv n ((f : ℂ → ℂ) + (g : ℂ → ℂ)) (φ z) = _
        rw [iteratedDeriv_add ((f.analyticAt (hφ_ball hz)).contDiffAt.of_le le_top)
          ((g.analyticAt (hφ_ball hz)).contDiffAt.of_le le_top), mul_add]
      map_smul' := fun c f ↦ WeightedBergmanHilbert.ext fun z hz ↦ by
        rw [WeightedBergmanHilbert.mkOfDifferentiableOn_apply_of_mem α _ (hdiff_act _)
          (hmemLp_act _) hz, RingHom.id_apply, WeightedBergmanHilbert.smul_apply,
          WeightedBergmanHilbert.mkOfDifferentiableOn_apply_of_mem α _ (hdiff_act f)
          (hmemLp_act f) hz]
        simp only [weightedCompDiffFun_apply]
        change ψ z * iteratedDeriv n (fun w ↦ c * f w) (φ z) = _
        rw [iteratedDeriv_const_mul_field c f]; ring }
    (M * K)
    (fun f ↦ WeightedBergmanHilbert.norm_le_of_forall_mem_ball_norm_le
      (mul_nonneg (mul_nonneg hM0 hK0) (norm_nonneg f)) fun z hz ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk,
          WeightedBergmanHilbert.mkOfDifferentiableOn_apply_of_mem α _ (hdiff_act f)
            (hmemLp_act f) hz]
        exact hpt_bound f z hz),
    fun f z hz ↦ WeightedBergmanHilbert.mkOfDifferentiableOn_apply_of_mem α _
      (hdiff_act f) (hmemLp_act f) hz⟩

/-- Concrete boundedness criterion for generalized weighted composition-differentiation operators
when every weight `ψ k` (`1 ≤ k ≤ n`) is holomorphic and bounded on `Metric.ball (0 : ℂ) 1` and `φ`
maps `Metric.ball (0 : ℂ) 1` into `Metric.closedBall (0 : ℂ) r` (`0 ≤ r < 1`). -/
theorem isBoundedGenWeightedCompDiff_of_mapsTo_closedBall {α : ℝ} [Fact (-1 < α)] (n : ℕ)
    (c : ℕ → ℂ) {ψ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ}
    (hψ : ∀ k ∈ Finset.Icc 1 n, DifferentiableOn ℂ (ψ k) (ball (0 : ℂ) 1))
    (hψ_bdd : ∀ k ∈ Finset.Icc 1 n, ∃ M ≥ 0, ∀ z ∈ ball (0 : ℂ) 1, ‖ψ k z‖ ≤ M)
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : ∃ r < 1, 0 ≤ r ∧ Set.MapsTo φ (ball (0 : ℂ) 1) (closedBall (0 : ℂ) r)) :
    IsBoundedGenWeightedCompDiff α n c ψ φ :=
  isBoundedGenWeightedCompDiff_of_forall c fun k hk ↦
    isBoundedWeightedCompDiff_of_mapsTo_closedBall k (hψ k hk) (hψ_bdd k hk) hφ_diff hφ_maps

end
end

end Papers.arxiv_2308_13197
