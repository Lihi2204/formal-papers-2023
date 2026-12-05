module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipta Sarkar, Niraj K. Shukla, "A
   characterization of MG Dual frames using infimum cosine angle", arXiv:2301.07448 (v1),
   https://arxiv.org/abs/2301.07448. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.InfimumCosineAngle
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Analysis.InnerProductSpace.Frame
public import TauCeti.MeasureTheory.Function.Lp.Multiplication
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Multiplication-Generated Systems, Continuous Frames, and Fiberwise Range-Function Bridges

Foundational definitions and fiberwise measure-theoretic bridges for multiplication-generated (MG)
systems in `Lp H 2 μX` from S. Sarkar and N. K. Shukla, *A characterization of MG Dual frames
using infimum cosine angle* (`arXiv:2301.07448v1`).

## Main declarations

* `Papers.«arxiv-2301.07448».IsMultiplicationInvariant`,
  `Papers.«arxiv-2301.07448».norm_multiplicationOperator_eq`,
  `Papers.«arxiv-2301.07448».IsParsevalDetermining`, `Papers.«arxiv-2301.07448».parsevalFourier`.
* `Papers.«arxiv-2301.07448».mgSystem`, `Papers.«arxiv-2301.07448».mgSpace`,
  `Papers.«arxiv-2301.07448».rangeFunction`, `Papers.«arxiv-2301.07448».mgSupport`,
  `Papers.«arxiv-2301.07448».IsContinuousBessel`, `Papers.«arxiv-2301.07448».IsContinuousFrame`,
  `Papers.«arxiv-2301.07448».IsContinuousFrame.canonicalDual`,
  `Papers.«arxiv-2301.07448».lintegral_prod_count`,
  `Papers.«arxiv-2301.07448».integrable_prod_count_iff`,
  `Papers.«arxiv-2301.07448».integral_prod_count`.
* `Papers.«arxiv-2301.07448».IsAlternateMGDual`, `Papers.«arxiv-2301.07448».IsObliqueMGDual`,
  `Papers.«arxiv-2301.07448».IsMGDualFrame`, `Papers.«arxiv-2301.07448».localAnalysis`,
  `Papers.«arxiv-2301.07448».gramOp`, `Papers.«arxiv-2301.07448».mixedGramOp`,
  `Papers.«arxiv-2301.07448».rangeProjLp`, `Papers.«arxiv-2301.07448».mem_mgSpace_iff_ae`,
  `Papers.«arxiv-2301.07448».isContinuousBessel_mgSystem_iff_ae`,
  `Papers.«arxiv-2301.07448».isContinuousFrame_mgSpace_iff_ae`,
  `Papers.«arxiv-2301.07448».infCosineAngle_mgSpace_eq_essInf`.

## Source correspondence & formalization notes

`main.tex` (`arXiv:2301.07448v1`): `\label{MIOpDefn}`,
`\label{Parsevaldeter}`, `\label{ED}`, `\label{framedefn}`, `\label{cont.canonical}`,
`\label{MG-dual}`, `\label{ft}`, `\label{FT}`, `\label{plancherel}`, `\label{Pointwise-Inf}`.
Formalization notes: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2301_07448

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

section LpHelpers
private lemma ofReal_norm_sq {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ENNReal.ofReal (‖x‖ ^ 2) = ‖x‖ₑ ^ 2 := by rw [ENNReal.ofReal_pow (norm_nonneg x), ofReal_norm]

private lemma lintegral_enorm_sq_eq_enorm_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E 2 μ) : (∫⁻ x : α, ‖(f : α → E) x‖ₑ ^ 2 ∂μ) = ‖f‖ₑ ^ 2 := by
  simpa [Lp.eNorm_def, ENNReal.rpow_natCast] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero (Lp.aestronglyMeasurable f)).symm

private lemma lintegral_ofReal_mul_norm_sq_lp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {c : ℝ} (hc : 0 ≤ c) (f : Lp E 2 μ) :
    (∫⁻ x : α, ENNReal.ofReal (c * ‖(f : α → E) x‖ ^ 2) ∂μ) = ENNReal.ofReal c * ‖f‖ₑ ^ 2 := by
  simp_rw [ENNReal.ofReal_mul hc, ofReal_norm_sq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_enorm_sq_eq_enorm_sq]

private lemma norm_sq_lp_two_eq_integral {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E 2 μ) : ‖f‖ ^ 2 = ∫ x : α, ‖(f : α → E) x‖ ^ 2 ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    ((Lp.memLp f).integrable_norm_pow two_ne_zero).aestronglyMeasurable]
  simp_rw [ofReal_norm_sq]
  rw [lintegral_enorm_sq_eq_enorm_sq]; simp [eNorm_eq_nnNorm, ENNReal.toReal_pow]

private lemma lintegral_enorm_sq_of_memLp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hf : MemLp f 2 μ) :
    (∫⁻ x : α, ‖f x‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (∫ x : α, ‖f x‖ ^ 2 ∂μ) := by
  have h1 : (∫⁻ x : α, ‖f x‖ₑ ^ 2 ∂μ) = ‖hf.toLp f‖ₑ ^ 2 := by
    rw [← lintegral_enorm_sq_eq_enorm_sq (hf.toLp f)]
    refine lintegral_congr_ae ?_; filter_upwards [hf.coeFn_toLp] with x hx; rw [hx]
  have h2 : (∫ x : α, ‖f x‖ ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
    rw [norm_sq_lp_two_eq_integral (hf.toLp f)]
    refine integral_congr_ae ?_; filter_upwards [hf.coeFn_toLp] with x hx; rw [hx]
  rw [h1, h2, ofReal_norm_sq]

private lemma memLp_two_of_lintegral_sq_lt_top {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hf : AEStronglyMeasurable f μ)
    (h : (∫⁻ x : α, ‖f x‖ₑ ^ 2 ∂μ) < ∞) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq_norm hf).2 ⟨hf.norm.pow 2,
    by simpa [HasFiniteIntegral, Real.eNorm_of_nonneg (sq_nonneg _), ofReal_norm_sq] using h⟩

private def mkLpLinearMap {α V E : Type*} [MeasurableSpace α] {μ : Measure α} [AddCommGroup V]
    [Module ℂ V] [NormedAddCommGroup E] [NormedSpace ℂ E] (T : V → α → E)
    (hmem : ∀ x, MemLp (T x) 2 μ) (hadd : ∀ x y, ∀ᵐ a ∂μ, T (x + y) a = T x a + T y a)
    (hsmul : ∀ (c : ℂ) x, ∀ᵐ a ∂μ, T (c • x) a = c • T x a) : V →ₗ[ℂ] Lp E 2 μ where
  toFun x := (hmem x).toLp (T x)
  map_add' x y := Lp.ext_iff.mpr <| by
    filter_upwards [(hmem (x + y)).coeFn_toLp, (hmem x).coeFn_toLp, (hmem y).coeFn_toLp,
      Lp.coeFn_add ((hmem x).toLp (T x)) ((hmem y).toLp (T y)), hadd x y] with a hxy hx hy hlp ha
    rw [hxy, hlp, Pi.add_apply, hx, hy, ha]
  map_smul' c x := Lp.ext_iff.mpr <| by
    filter_upwards [(hmem (c • x)).coeFn_toLp, (hmem x).coeFn_toLp,
      Lp.coeFn_smul c ((hmem x).toLp (T x)), hsmul c x] with a hcx hx hlp hs
    rw [hcx, RingHom.id_apply, hlp, Pi.smul_apply, hx, hs]
end LpHelpers

section MultiplicationInvariant
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μX : Measure X} {D : Set (Lp ℂ ∞ μX)} {V : Submodule ℂ (Lp H 2 μX)}

/-- Closed subspace of `Lp H 2 μX` invariant under `Lp.multiplicationOperator φ` for all `φ ∈ D`. -/
def IsMultiplicationInvariant (D : Set (Lp ℂ ∞ μX)) (V : Submodule ℂ (Lp H 2 μX)) : Prop :=
  IsClosed (V : Set (Lp H 2 μX)) ∧ ∀ φ ∈ D, ∀ f ∈ V, Lp.multiplicationOperator (E := H) φ f ∈ V
theorem isMultiplicationInvariant_def (D : Set (Lp ℂ ∞ μX)) (V : Submodule ℂ (Lp H 2 μX)) :
    IsMultiplicationInvariant D V = (IsClosed (V : Set (Lp H 2 μX)) ∧
      ∀ φ ∈ D, ∀ f ∈ V, Lp.multiplicationOperator (E := H) φ f ∈ V) := by rfl
@[simp, grind =] theorem isMultiplicationInvariant_iff :
    IsMultiplicationInvariant D V ↔ IsClosed (V : Set (Lp H 2 μX)) ∧
      ∀ φ ∈ D, ∀ f ∈ V, Lp.multiplicationOperator (E := H) φ f ∈ V := by rfl
theorem IsMultiplicationInvariant.isClosed (hV : IsMultiplicationInvariant D V) :
    IsClosed (V : Set (Lp H 2 μX)) := hV.1
theorem IsMultiplicationInvariant.mul_mem (hV : IsMultiplicationInvariant D V) {φ : Lp ℂ ∞ μX}
    (hφ : φ ∈ D) {f : Lp H 2 μX} (hf : f ∈ V) : Lp.multiplicationOperator (E := H) φ f ∈ V :=
  hV.2 φ hφ f hf
theorem IsMultiplicationInvariant.orthogonal [CompleteSpace H] (hV : IsMultiplicationInvariant D V)
    (hstar : ∀ φ ∈ D, star φ ∈ D) : IsMultiplicationInvariant D Vᗮ := by
  refine ⟨V.isClosed_orthogonal, fun φ hφ f hf ↦ (V.mem_orthogonal _).2 fun g hg ↦ ?_⟩
  rw [← (Lp.multiplicationOperator (E := H) φ).adjoint_inner_left f g,
    Lp.adjoint_multiplicationOperator]
  exact (V.mem_orthogonal f).1 hf _ (hV.mul_mem (hstar φ hφ) hg)
theorem norm_multiplicationOperator_eq [SigmaFinite μX] [Nontrivial H] (φ : Lp ℂ ∞ μX) :
    ‖Lp.multiplicationOperator (E := H) φ‖ = ‖φ‖ := Lp.norm_multiplicationOperator φ
end MultiplicationInvariant

section ParsevalFourier
private lemma integrable_mul_star_lpTop {X : Type*} [MeasurableSpace X] {μX : Measure X}
    {f : X → ℂ} (hf : Integrable f μX) (φ : Lp ℂ ∞ μX) :
    Integrable (fun x : X ↦ f x * star ((φ : X → ℂ) x)) μX :=
  (((Lp.memLp (star φ)).ae_eq (Lp.coeFn_star φ)).integrable_mul
    (memLp_one_iff_integrable.mpr hf)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)

variable {X M : Type*} [MeasurableSpace X] [MeasurableSpace M] {μX : Measure X} {μM : Measure M}

/-- Parseval determining condition on `g : M → Lp ℂ ∞ μX` for `L¹(X, μX)`. -/
def IsParsevalDetermining (μX : Measure X) (μM : Measure M) (g : M → Lp ℂ ∞ μX) : Prop :=
  ∀ f : X → ℂ, Integrable f μX →
    AEStronglyMeasurable (fun s : M ↦ ∫ x : X, f x * star ((g s : X → ℂ) x) ∂μX) μM ∧
      (∫⁻ s : M, ‖∫ x : X, f x * star ((g s : X → ℂ) x) ∂μX‖ₑ ^ 2 ∂μM) = ∫⁻ x : X, ‖f x‖ₑ ^ 2 ∂μX
theorem isParsevalDetermining_def (μX : Measure X) (μM : Measure M) (g : M → Lp ℂ ∞ μX) :
    IsParsevalDetermining μX μM g = (∀ f : X → ℂ, Integrable f μX →
      AEStronglyMeasurable (fun s : M ↦ ∫ x : X, f x * star ((g s : X → ℂ) x) ∂μX) μM ∧
        (∫⁻ s : M, ‖∫ x : X, f x * star ((g s : X → ℂ) x) ∂μX‖ₑ ^ 2 ∂μM) =
          ∫⁻ x : X, ‖f x‖ₑ ^ 2 ∂μX) := by rfl
@[simp, grind =] theorem isParsevalDetermining_iff {g : M → Lp ℂ ∞ μX} :
    IsParsevalDetermining μX μM g ↔ ∀ f : X → ℂ, Integrable f μX →
      AEStronglyMeasurable (fun s : M ↦ ∫ x : X, f x * star ((g s : X → ℂ) x) ∂μX) μM ∧
        (∫⁻ s : M, ‖∫ x : X, f x * star ((g s : X → ℂ) x) ∂μX‖ₑ ^ 2 ∂μM) =
          ∫⁻ x : X, ‖f x‖ₑ ^ 2 ∂μX := by rfl

theorem IsParsevalDetermining.ae_eq_zero_of_integral_eq_zero {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX μM g) {f : X → ℂ} (hf : Integrable f μX)
    (h0 : ∀ᵐ s ∂μM, (∫ x : X, f x * star ((g s : X → ℂ) x) ∂μX) = 0) : f =ᵐ[μX] 0 := by
  have hlin : (∫⁻ x : X, ‖f x‖ₑ ^ 2 ∂μX) = 0 := by
    rw [← (hg f hf).2]; refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h0] with s hs; rw [hs, eNorm_zero, zero_pow two_ne_zero]
  filter_upwards [(lintegral_eq_zero_iff' (hf.aestronglyMeasurable.eNorm.pow_const 2)).1 hlin]
    with x hx using eNorm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hx)

private def integrableLpSubmodule (μX : Measure X) : Submodule ℂ (Lp ℂ 2 μX) where
  carrier := {f : Lp ℂ 2 μX | Integrable (f : X → ℂ) μX}
  zero_mem' := (integrable_zero X ℂ μX).congr (Lp.coeFn_zero ℂ 2 μX).symm
  add_mem' {f h} hf hh := (hf.add hh).congr (Lp.coeFn_add f h).symm
  smul_mem' c {f} hf := (hf.smul c).congr (Lp.coeFn_smul c f).symm

private lemma denseRange_integrableLpSubmodule (μX : Measure X) :
    DenseRange (integrableLpSubmodule μX).subtype := by
  rw [Submodule.coe_subtype, denseRange_subtype_val]
  refine Dense.mono (fun f hf ↦ ?_) (Lp.simpleFunc.dense (E := ℂ) (p := 2) (μ := μX) (by norm_num))
  refine Lp.simpleFunc.induction (p := 2) two_ne_zero ENNReal.ofNat_ne_top
    (P := fun s : Lp.simpleFunc ℂ 2 μX ↦ Integrable ((s : Lp ℂ 2 μX) : X → ℂ) μX)
    (fun c s hs hμs ↦ by
      rw [Lp.simpleFunc.coe_indicatorConst]
      exact ((integrableOn_const hμs.ne).integrable_indicator hs).congr indicatorConstLp_coeFn.symm)
    (fun f₁ f₂ _ _ _ ih₁ ih₂ ↦ by
      rw [AddSubgroup.coe_add]; exact (ih₁.add ih₂).congr (Lp.coeFn_add _ _).symm) ⟨f, hf⟩

private lemma memLp_rawFourier {g : M → Lp ℂ ∞ μX} (hg : IsParsevalDetermining μX μM g)
    (f : integrableLpSubmodule μX) :
    MemLp (fun s : M ↦ ∫ x : X, (f.1 : X → ℂ) x * star ((g s : X → ℂ) x) ∂μX) 2 μM :=
  memLp_two_of_lintegral_sq_lt_top (hg _ f.2).1 <|
    ((hg _ f.2).2.trans (lintegral_enorm_sq_eq_enorm_sq f.1)).trans_lt
      (ENNReal.pow_lt_top eNorm_lt_top)

private def rawFourierLinear {g : M → Lp ℂ ∞ μX} (hg : IsParsevalDetermining μX μM g) :
    integrableLpSubmodule μX →ₗ[ℂ] Lp ℂ 2 μM :=
  mkLpLinearMap (fun f s ↦ ∫ x : X, (f.1 : X → ℂ) x * star ((g s : X → ℂ) x) ∂μX)
    (memLp_rawFourier hg)
    (fun f h ↦ Eventually.of_forall fun s ↦ by
      rw [← integral_add (integrable_mul_star_lpTop f.2 (g s))
        (integrable_mul_star_lpTop h.2 (g s))]
      refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_add f.1 h.1] with x hx
      change (((f.1 + h.1 : Lp ℂ 2 μX) : X → ℂ) x) * _ = _; rw [hx, Pi.add_apply, add_mul])
    (fun c f ↦ Eventually.of_forall fun s ↦ by
      rw [smul_eq_mul, ← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c f.1] with x hx
      change (((c • f.1 : Lp ℂ 2 μX) : X → ℂ) x) * _ = _
      rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc])

private lemma norm_rawFourierLinear {g : M → Lp ℂ ∞ μX} (hg : IsParsevalDetermining μX μM g)
    (f : integrableLpSubmodule μX) :
    ‖rawFourierLinear hg f‖ = ‖(integrableLpSubmodule μX).subtype f‖ := by
  have hsq : ‖rawFourierLinear hg f‖ₑ ^ 2 = ‖f.1‖ₑ ^ 2 := by
    rw [← lintegral_enorm_sq_eq_enorm_sq (rawFourierLinear hg f),
      ← lintegral_enorm_sq_eq_enorm_sq f.1, ← (hg (f.1 : X → ℂ) f.2).2]
    refine lintegral_congr_ae ?_; filter_upwards [(memLp_rawFourier hg f).coeFn_toLp] with s hs
    exact congrArg (· ^ 2) (congrArg ENorm.eNorm hs)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by simpa [eNorm_eq_nnNorm, ENNReal.toReal_pow] using congrArg ENNReal.toReal hsq)

/-- Isometric abstract Fourier transform `Lp ℂ 2 μX →ₗᵢ[ℂ] Lp ℂ 2 μM` induced by `g`. -/
def parsevalFourier {g : M → Lp ℂ ∞ μX} (hg : IsParsevalDetermining μX μM g) :
    Lp ℂ 2 μX →ₗᵢ[ℂ] Lp ℂ 2 μM :=
  (rawFourierLinear hg).extendOfIsometry (denseRange_integrableLpSubmodule μX)
    (norm_rawFourierLinear hg)

theorem parsevalFourier_coeFn_of_integrable {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX μM g) {F : Lp ℂ 2 μX} (hF : Integrable (F : X → ℂ) μX) :
    (parsevalFourier hg F : M → ℂ) =ᵐ[μM]
      fun s : M ↦ ∫ x : X, (F : X → ℂ) x * star ((g s : X → ℂ) x) ∂μX := by
  have heq : parsevalFourier hg F = rawFourierLinear hg ⟨F, hF⟩ :=
    (rawFourierLinear hg).extendOfIsometry_eq (denseRange_integrableLpSubmodule μX)
      (norm_rawFourierLinear hg) ⟨F, hF⟩
  rw [heq]; exact (memLp_rawFourier hg ⟨F, hF⟩).coeFn_toLp

theorem parsevalFourier_apply_of_integrable {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX μM g) {f : X → ℂ} (hf1 : Integrable f μX)
    (hf2 : MemLp f 2 μX) : (parsevalFourier hg (hf2.toLp f) : M → ℂ) =ᵐ[μM]
      fun s : M ↦ ∫ x : X, f x * star ((g s : X → ℂ) x) ∂μX := by
  filter_upwards [parsevalFourier_coeFn_of_integrable hg (hf1.congr hf2.coeFn_toLp.symm)] with s hs
  rw [hs]; refine integral_congr_ae ?_; filter_upwards [hf2.coeFn_toLp] with x hx; rw [hx]

theorem norm_parsevalFourier {g : M → Lp ℂ ∞ μX} (hg : IsParsevalDetermining μX μM g)
    (f : Lp ℂ 2 μX) : ‖parsevalFourier hg f‖ = ‖f‖ := (parsevalFourier hg).norm_map f
theorem inner_parsevalFourier {g : M → Lp ℂ ∞ μX} (hg : IsParsevalDetermining μX μM g)
    (f h : Lp ℂ 2 μX) : ⟪parsevalFourier hg f, parsevalFourier hg h⟫_ℂ = ⟪f, h⟫_ℂ :=
  (parsevalFourier hg).inner_map_map f h

/-- Uniqueness of the continuous linear extension of the abstract Fourier transform from
`L¹(μX) ∩ L²(μX)` to `Lp ℂ 2 μX`. -/
theorem parsevalFourier_unique_of_eq_on_integrable {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX μM g) (T : Lp ℂ 2 μX →L[ℂ] Lp ℂ 2 μM)
    (hT : ∀ F : Lp ℂ 2 μX, Integrable (F : X → ℂ) μX → T F = parsevalFourier hg F) :
    T = (parsevalFourier hg).toContinuousLinearMap := by
  have heq : (T : Lp ℂ 2 μX → Lp ℂ 2 μM) = (parsevalFourier hg : Lp ℂ 2 μX → Lp ℂ 2 μM) :=
    (denseRange_integrableLpSubmodule μX).equalizer T.continuous (parsevalFourier hg).continuous
      (funext fun f ↦ hT f.1 f.2)
  exact ContinuousLinearMap.ext fun F ↦ congrFun heq F

/-- Uniqueness of a continuous linear operator `Lp ℂ 2 μX →L[ℂ] Lp ℂ 2 μM` agreeing a.e. with
the integral Fourier formula on `L¹(μX) ∩ L²(μX)`. -/
theorem parsevalFourier_unique {g : M → Lp ℂ ∞ μX} (hg : IsParsevalDetermining μX μM g)
    (T : Lp ℂ 2 μX →L[ℂ] Lp ℂ 2 μM)
    (hT : ∀ F : Lp ℂ 2 μX, Integrable (F : X → ℂ) μX →
      (T F : M → ℂ) =ᵐ[μM] fun s : M ↦ ∫ x : X, (F : X → ℂ) x * star ((g s : X → ℂ) x) ∂μX) :
    T = (parsevalFourier hg).toContinuousLinearMap :=
  parsevalFourier_unique_of_eq_on_integrable hg T fun F hF ↦
    Lp.ext_iff.mpr ((hT F hF).trans (parsevalFourier_coeFn_of_integrable hg hF).symm)

/-- Pointwise equality on `Lp ℂ 2 μX` for a continuous linear operator agreeing a.e. with
`parsevalFourier hg` on `L¹(μX) ∩ L²(μX)`. -/
theorem eq_parsevalFourier_of_ae_eq {g : M → Lp ℂ ∞ μX} (hg : IsParsevalDetermining μX μM g)
    (T : Lp ℂ 2 μX →L[ℂ] Lp ℂ 2 μM)
    (hT : ∀ F : Lp ℂ 2 μX, Integrable (F : X → ℂ) μX →
      (T F : M → ℂ) =ᵐ[μM] (parsevalFourier hg F : M → ℂ)) (F : Lp ℂ 2 μX) :
    T F = parsevalFourier hg F :=
  DFunLike.congr_fun
    (parsevalFourier_unique_of_eq_on_integrable hg T fun G hG ↦ Lp.ext_iff.mpr (hT G hG)) F

/-- Uniqueness of the linear isometry `Lp ℂ 2 μX →ₗᵢ[ℂ] Lp ℂ 2 μM` agreeing a.e. with the
integral Fourier formula on `L¹(μX) ∩ L²(μX)`. -/
theorem parsevalFourier_isometry_unique {g : M → Lp ℂ ∞ μX} (hg : IsParsevalDetermining μX μM g)
    (T : Lp ℂ 2 μX →ₗᵢ[ℂ] Lp ℂ 2 μM)
    (hT : ∀ F : Lp ℂ 2 μX, Integrable (F : X → ℂ) μX →
      (T F : M → ℂ) =ᵐ[μM] fun s : M ↦ ∫ x : X, (F : X → ℂ) x * star ((g s : X → ℂ) x) ∂μX) :
    T = parsevalFourier hg :=
  LinearIsometry.toContinuousLinearMap_injective
    (parsevalFourier_unique hg T.toContinuousLinearMap hT)
end ParsevalFourier

section MGSystem
variable {X M H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μX : Measure X}

/-- Multiplication-generated (MG) system `(s, i) ↦ M_{g s} (A i)` in `Lp H 2 μX`. -/
def mgSystem (g : M → Lp ℂ ∞ μX) (A : ι → Lp H 2 μX) : M × ι → Lp H 2 μX :=
  fun p ↦ Lp.multiplicationOperator (E := H) (g p.1) (A p.2)
theorem mgSystem_def (g : M → Lp ℂ ∞ μX) (A : ι → Lp H 2 μX) :
    mgSystem g A = fun p ↦ Lp.multiplicationOperator (E := H) (g p.1) (A p.2) := by rfl
@[simp, grind =] theorem mgSystem_apply (g : M → Lp ℂ ∞ μX) (A : ι → Lp H 2 μX) (p : M × ι) :
    mgSystem g A p = Lp.multiplicationOperator (E := H) (g p.1) (A p.2) := by rfl
theorem mgSystem_ae (g : M → Lp ℂ ∞ μX) (A : ι → Lp H 2 μX) (p : M × ι) :
    (mgSystem g A p : X → H) =ᵐ[μX] fun x ↦ (g p.1 : X → ℂ) x • (A p.2 : X → H) x :=
  Lp.multiplicationOperator_ae (g p.1) (A p.2)

/-- Closed subspace `S_D(A) = closure (span (range (mgSystem g A)))` of `Lp H 2 μX`. -/
def mgSpace (g : M → Lp ℂ ∞ μX) (A : ι → Lp H 2 μX) : Submodule ℂ (Lp H 2 μX) :=
  (Submodule.span ℂ (Set.range (mgSystem g A))).topologicalClosure
theorem mgSpace_def (g : M → Lp ℂ ∞ μX) (A : ι → Lp H 2 μX) :
    mgSpace g A = (Submodule.span ℂ (Set.range (mgSystem g A))).topologicalClosure := by rfl
theorem isClosed_mgSpace (g : M → Lp ℂ ∞ μX) (A : ι → Lp H 2 μX) :
    IsClosed (mgSpace g A : Set (Lp H 2 μX)) := Submodule.isClosed_topologicalClosure _
instance instCompleteSpaceMgSpace [CompleteSpace H] (g : M → Lp ℂ ∞ μX) (A : ι → Lp H 2 μX) :
    CompleteSpace (mgSpace g A) := (isClosed_mgSpace g A).completeSpace_coe
theorem mgSystem_mem_mgSpace (g : M → Lp ℂ ∞ μX) (A : ι → Lp H 2 μX) (p : M × ι) :
    mgSystem g A p ∈ mgSpace g A :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p, rfl⟩)

/-- Pointwise range function `J_A(x) = span {(A i) x | i : ι}` in `H`. -/
def rangeFunction (A : ι → Lp H 2 μX) (x : X) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range fun i ↦ (A i : X → H) x)
theorem rangeFunction_def (A : ι → Lp H 2 μX) (x : X) :
    rangeFunction A x = Submodule.span ℂ (Set.range fun i ↦ (A i : X → H) x) := by rfl
theorem generator_mem_rangeFunction (A : ι → Lp H 2 μX) (x : X) (i : ι) :
    (A i : X → H) x ∈ rangeFunction A x := Submodule.subset_span ⟨i, rfl⟩
instance instFiniteDimensionalRangeFunction [Finite ι] (A : ι → Lp H 2 μX) (x : X) :
    FiniteDimensional ℂ (rangeFunction A x) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- Spectral support `{x : X | rangeFunction A x ≠ ⊥}` of a generator family `A`. -/
def mgSupport (A : ι → Lp H 2 μX) : Set X := {x : X | rangeFunction A x ≠ ⊥}
theorem mgSupport_def (A : ι → Lp H 2 μX) : mgSupport A = {x : X | rangeFunction A x ≠ ⊥} := by rfl
@[simp, grind =] theorem mem_mgSupport_iff (A : ι → Lp H 2 μX) (x : X) :
    x ∈ mgSupport A ↔ rangeFunction A x ≠ ⊥ := by rfl
theorem mem_mgSupport_iff_exists (A : ι → Lp H 2 μX) (x : X) :
    x ∈ mgSupport A ↔ ∃ i : ι, (A i : X → H) x ≠ 0 := by
  rw [mgSupport_def, Set.mem_ofPred_eq, ne_eq, rangeFunction_def, Submodule.span_eq_bot]
  push Not; simp
theorem measurableSet_mgSupport [Finite ι] (A : ι → Lp H 2 μX) : MeasurableSet (mgSupport A) := by
  have : Countable ι := Finite.to_countable
  have heq : mgSupport A = ⋃ i : ι, (fun x : X ↦ ‖(A i : X → H) x‖) ⁻¹' {(0 : ℝ)}ᶜ := by
    ext x; rw [mem_mgSupport_iff_exists]; simp
  rw [heq]; exact MeasurableSet.iUnion fun i ↦
    (Lp.stronglyMeasurable (A i)).norm.measurable (measurableSet_singleton (0 : ℝ)).compl
theorem nullMeasurableSet_mgSupport [Finite ι] (A : ι → Lp H 2 μX) :
    NullMeasurableSet (mgSupport A) μX := (measurableSet_mgSupport A).nullMeasurableSet
end MGSystem

section ContinuousFrames
variable {Ω K : Type*} [MeasurableSpace Ω] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {ν : Measure Ω} {v : Ω → K} {B : ℝ}

/-- Continuous `B`-Bessel family `v : Ω → K` with respect to `ν`. -/
def IsContinuousBessel (ν : Measure Ω) (v : Ω → K) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ x : K, MemLp (fun ω : Ω ↦ ⟪v ω, x⟫_ℂ) 2 ν ∧
    (∫⁻ ω : Ω, ‖⟪v ω, x⟫_ℂ‖ₑ ^ 2 ∂ν) ≤ ENNReal.ofReal B * ‖x‖ₑ ^ 2
theorem isContinuousBessel_def (ν : Measure Ω) (v : Ω → K) (B : ℝ) :
    IsContinuousBessel ν v B = (0 ≤ B ∧ ∀ x : K, MemLp (fun ω : Ω ↦ ⟪v ω, x⟫_ℂ) 2 ν ∧
      (∫⁻ ω : Ω, ‖⟪v ω, x⟫_ℂ‖ₑ ^ 2 ∂ν) ≤ ENNReal.ofReal B * ‖x‖ₑ ^ 2) := by rfl
@[simp, grind =] theorem isContinuousBessel_iff :
    IsContinuousBessel ν v B ↔ 0 ≤ B ∧ ∀ x : K, MemLp (fun ω : Ω ↦ ⟪v ω, x⟫_ℂ) 2 ν ∧
      (∫⁻ ω : Ω, ‖⟪v ω, x⟫_ℂ‖ₑ ^ 2 ∂ν) ≤ ENNReal.ofReal B * ‖x‖ₑ ^ 2 := by rfl
/-- Existential Bessel predicate `∃ B, IsContinuousBessel ν v B`. -/
def IsContinuousBesselSome (ν : Measure Ω) (v : Ω → K) : Prop := ∃ B : ℝ, IsContinuousBessel ν v B
theorem isContinuousBesselSome_def (ν : Measure Ω) (v : Ω → K) :
    IsContinuousBesselSome ν v = ∃ B : ℝ, IsContinuousBessel ν v B := by rfl
@[simp, grind =] theorem isContinuousBesselSome_iff :
    IsContinuousBesselSome ν v ↔ ∃ B : ℝ, IsContinuousBessel ν v B := by rfl
theorem IsContinuousBessel.nonneg (hv : IsContinuousBessel ν v B) : 0 ≤ B := hv.1
theorem IsContinuousBessel.memLp (hv : IsContinuousBessel ν v B) (x : K) :
    MemLp (fun ω : Ω ↦ ⟪v ω, x⟫_ℂ) 2 ν := (hv.2 x).1
theorem IsContinuousBessel.lintegral_le (hv : IsContinuousBessel ν v B) (x : K) :
    (∫⁻ ω : Ω, ‖⟪v ω, x⟫_ℂ‖ₑ ^ 2 ∂ν) ≤ ENNReal.ofReal B * ‖x‖ₑ ^ 2 := (hv.2 x).2
theorem IsContinuousBessel.toSome (hv : IsContinuousBessel ν v B) : IsContinuousBesselSome ν v :=
  ⟨B, hv⟩

theorem isContinuousBessel_iff_integral :
    IsContinuousBessel ν v B ↔ 0 ≤ B ∧ ∀ x : K, MemLp (fun ω : Ω ↦ ⟪v ω, x⟫_ℂ) 2 ν ∧
      (∫ ω : Ω, ‖⟪v ω, x⟫_ℂ‖ ^ 2 ∂ν) ≤ B * ‖x‖ ^ 2 := by
  rw [isContinuousBessel_iff]
  refine and_congr_right fun hB ↦ forall_congr' fun x ↦ and_congr_right fun hmem ↦ ?_
  rw [lintegral_enorm_sq_of_memLp hmem, ← ofReal_norm_sq, ← ENNReal.ofReal_mul hB,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB (sq_nonneg _))]
theorem IsContinuousBessel.integral_norm_sq_le (hv : IsContinuousBessel ν v B) (x : K) :
    (∫ ω : Ω, ‖⟪v ω, x⟫_ℂ‖ ^ 2 ∂ν) ≤ B * ‖x‖ ^ 2 := ((isContinuousBessel_iff_integral.1 hv).2 x).2

/-- Analysis operator `T_v : K →L[ℂ] Lp ℂ 2 ν` sending `x` to `ω ↦ ⟪v ω, x⟫_ℂ`. -/
def IsContinuousBessel.analysisCLM (hv : IsContinuousBessel ν v B) : K →L[ℂ] Lp ℂ 2 ν :=
  (mkLpLinearMap (fun (x : K) ω ↦ ⟪v ω, x⟫_ℂ) hv.memLp
    (fun x y ↦ Eventually.of_forall fun ω ↦ inner_add_right (v ω) x y)
    (fun c x ↦ Eventually.of_forall fun ω ↦ by simp [inner_smul_right])).mkContinuous √B fun x ↦ by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [norm_sq_lp_two_eq_integral, mul_pow, Real.sq_sqrt hv.nonneg]
    refine (integral_congr_ae ?_).trans_le (hv.integral_norm_sq_le x)
    filter_upwards [(hv.memLp x).coeFn_toLp] with ω hω; exact congrArg (fun z ↦ ‖z‖ ^ 2) hω
theorem IsContinuousBessel.analysisCLM_coeFn_ae (hv : IsContinuousBessel ν v B) (x : K) :
    (hv.analysisCLM x : Ω → ℂ) =ᵐ[ν] fun ω ↦ ⟪v ω, x⟫_ℂ := (hv.memLp x).coeFn_toLp
theorem IsContinuousBessel.analysisCLM_irrel {B₁ B₂ : ℝ} (hv₁ : IsContinuousBessel ν v B₁)
    (hv₂ : IsContinuousBessel ν v B₂) : hv₁.analysisCLM = hv₂.analysisCLM := by
  ext x : 1
  exact Lp.ext_iff.mpr ((hv₁.analysisCLM_coeFn_ae x).trans (hv₂.analysisCLM_coeFn_ae x).symm)
theorem IsContinuousBessel.norm_analysisCLM_sq_eq_integral (hv : IsContinuousBessel ν v B) (x : K) :
    ‖hv.analysisCLM x‖ ^ 2 = ∫ ω : Ω, ‖⟪v ω, x⟫_ℂ‖ ^ 2 ∂ν := by
  rw [norm_sq_lp_two_eq_integral]; refine integral_congr_ae ?_
  filter_upwards [hv.analysisCLM_coeFn_ae x] with ω hω; rw [hω]
theorem IsContinuousBessel.norm_analysisCLM_le (hv : IsContinuousBessel ν v B) :
    ‖hv.analysisCLM‖ ≤ √B := LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg B) _

section CompleteK
variable [CompleteSpace K]

/-- Synthesis operator `T_v^* : Lp ℂ 2 ν →L[ℂ] K` defined as `hv.analysisCLM.adjoint`. -/
def IsContinuousBessel.synthesisCLM (hv : IsContinuousBessel ν v B) : Lp ℂ 2 ν →L[ℂ] K :=
  hv.analysisCLM.adjoint
theorem IsContinuousBessel.synthesisCLM_def (hv : IsContinuousBessel ν v B) :
    hv.synthesisCLM = hv.analysisCLM.adjoint := by rfl
theorem IsContinuousBessel.synthesisCLM_irrel {B₁ B₂ : ℝ} (hv₁ : IsContinuousBessel ν v B₁)
    (hv₂ : IsContinuousBessel ν v B₂) : hv₁.synthesisCLM = hv₂.synthesisCLM := by
  rw [synthesisCLM_def, synthesisCLM_def, hv₁.analysisCLM_irrel hv₂]
@[simp] theorem IsContinuousBessel.adjoint_synthesisCLM (hv : IsContinuousBessel ν v B) :
    hv.synthesisCLM.adjoint = hv.analysisCLM := hv.analysisCLM.adjoint_adjoint

theorem IsContinuousBessel.inner_synthesisCLM_left (hv : IsContinuousBessel ν v B)
    (ψ : Lp ℂ 2 ν) (x : K) :
    ⟪hv.synthesisCLM ψ, x⟫_ℂ = ∫ ω : Ω, star ((ψ : Ω → ℂ) ω) * ⟪v ω, x⟫_ℂ ∂ν := by
  rw [hv.synthesisCLM_def, hv.analysisCLM.adjoint_inner_left, L2.inner_def]
  refine integral_congr_ae ?_; filter_upwards [hv.analysisCLM_coeFn_ae x] with ω hω
  change ⟪(ψ : Ω → ℂ) ω, (hv.analysisCLM x : Ω → ℂ) ω⟫_ℂ = _
  rw [hω, RCLike.inner_apply, starRingEnd_apply, mul_comm]
theorem IsContinuousBessel.inner_synthesisCLM_right (hv : IsContinuousBessel ν v B)
    (x : K) (ψ : Lp ℂ 2 ν) :
    ⟪x, hv.synthesisCLM ψ⟫_ℂ = ∫ ω : Ω, (ψ : Ω → ℂ) ω * ⟪x, v ω⟫_ℂ ∂ν := by
  simpa [inner_conj_symm, ← integral_conj] using congrArg star (hv.inner_synthesisCLM_left ψ x)

theorem IsContinuousBessel.synthesisCLM_mem (hv : IsContinuousBessel ν v B) {V : Submodule ℂ K}
    (hV : IsClosed (V : Set K)) (hmem : ∀ ω : Ω, v ω ∈ V) (ψ : Lp ℂ 2 ν) :
    hv.synthesisCLM ψ ∈ V := by
  have : CompleteSpace V := hV.completeSpace_coe
  rw [← V.orthogonal_orthogonal]; refine (Vᗮ.mem_orthogonal _).2 fun z hz ↦ ?_
  have hz0 : hv.analysisCLM z = 0 := Lp.ext_iff.mpr <| by
    filter_upwards [hv.analysisCLM_coeFn_ae z, Lp.coeFn_zero ℂ 2 ν] with ω hω h0
    rw [hω, h0, Pi.zero_apply]; exact (V.mem_orthogonal z).1 hz (v ω) (hmem ω)
  rw [← inner_conj_symm, hv.synthesisCLM_def, hv.analysisCLM.adjoint_inner_left, hz0,
    inner_zero_right, map_zero]

/-- Frame operator `S_v = T_v^* ∘ T_v : K →L[ℂ] K` of a continuous Bessel family. -/
def IsContinuousBessel.frameCLM (hv : IsContinuousBessel ν v B) : K →L[ℂ] K :=
  hv.synthesisCLM.comp hv.analysisCLM
theorem IsContinuousBessel.frameCLM_def (hv : IsContinuousBessel ν v B) :
    hv.frameCLM = hv.synthesisCLM.comp hv.analysisCLM := by rfl
@[simp, grind =] theorem IsContinuousBessel.frameCLM_apply (hv : IsContinuousBessel ν v B) (x : K) :
    hv.frameCLM x = hv.synthesisCLM (hv.analysisCLM x) := by rfl
theorem inner_synthesisCLM_analysisCLM_left {w : Ω → K} {B' : ℝ} (hv : IsContinuousBessel ν v B)
    (hw : IsContinuousBessel ν w B') (x y : K) :
    ⟪hv.synthesisCLM (hw.analysisCLM x), y⟫_ℂ = ∫ ω : Ω, ⟪x, w ω⟫_ℂ * ⟪v ω, y⟫_ℂ ∂ν := by
  rw [hv.synthesisCLM_def, hv.analysisCLM.adjoint_inner_left, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hw.analysisCLM_coeFn_ae x, hv.analysisCLM_coeFn_ae y] with ω hwω hvω
  change ⟪(hw.analysisCLM x : Ω → ℂ) ω, (hv.analysisCLM y : Ω → ℂ) ω⟫_ℂ = _
  rw [hwω, hvω, RCLike.inner_apply, inner_conj_symm, mul_comm]
theorem IsContinuousBessel.re_inner_frameCLM_self (hv : IsContinuousBessel ν v B) (x : K) :
    RCLike.re ⟪hv.frameCLM x, x⟫_ℂ = ∫ ω : Ω, ‖⟪v ω, x⟫_ℂ‖ ^ 2 ∂ν := by
  rw [hv.frameCLM_apply, hv.synthesisCLM_def, hv.analysisCLM.adjoint_inner_left,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re,
    hv.norm_analysisCLM_sq_eq_integral]
end CompleteK

section FramePredicates
variable {V : Submodule ℂ K} {A : ℝ}

/-- Continuous `(A, B)`-frame `v : Ω → K` for `V ≤ K` with respect to `ν`. -/
def IsContinuousFrame (ν : Measure Ω) (v : Ω → K) (V : Submodule ℂ K) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ IsContinuousBessel ν v B ∧ (∀ ω : Ω, v ω ∈ V) ∧
    ∀ f ∈ V, A * ‖f‖ ^ 2 ≤ ∫ ω : Ω, ‖⟪v ω, f⟫_ℂ‖ ^ 2 ∂ν
theorem isContinuousFrame_def (ν : Measure Ω) (v : Ω → K) (V : Submodule ℂ K) (A B : ℝ) :
    IsContinuousFrame ν v V A B = (0 < A ∧ A ≤ B ∧ IsContinuousBessel ν v B ∧
      (∀ ω : Ω, v ω ∈ V) ∧ ∀ f ∈ V, A * ‖f‖ ^ 2 ≤ ∫ ω : Ω, ‖⟪v ω, f⟫_ℂ‖ ^ 2 ∂ν) := by rfl
@[simp, grind =] theorem isContinuousFrame_iff :
    IsContinuousFrame ν v V A B ↔ 0 < A ∧ A ≤ B ∧ IsContinuousBessel ν v B ∧
      (∀ ω : Ω, v ω ∈ V) ∧ ∀ f ∈ V, A * ‖f‖ ^ 2 ≤ ∫ ω : Ω, ‖⟪v ω, f⟫_ℂ‖ ^ 2 ∂ν := by rfl
/-- Existential continuous frame predicate `∃ A B, IsContinuousFrame ν v V A B`. -/
def IsContinuousFrameSome (ν : Measure Ω) (v : Ω → K) (V : Submodule ℂ K) : Prop :=
  ∃ A B : ℝ, IsContinuousFrame ν v V A B
theorem isContinuousFrameSome_def (ν : Measure Ω) (v : Ω → K) (V : Submodule ℂ K) :
    IsContinuousFrameSome ν v V = ∃ A B : ℝ, IsContinuousFrame ν v V A B := by rfl
@[simp, grind =] theorem isContinuousFrameSome_iff :
    IsContinuousFrameSome ν v V ↔ ∃ A B : ℝ, IsContinuousFrame ν v V A B := by rfl
theorem IsContinuousFrame.pos (hf : IsContinuousFrame ν v V A B) : 0 < A := hf.1
theorem IsContinuousFrame.le (hf : IsContinuousFrame ν v V A B) : A ≤ B := hf.2.1
theorem IsContinuousFrame.isContinuousBessel (hf : IsContinuousFrame ν v V A B) :
    IsContinuousBessel ν v B := hf.2.2.1
theorem IsContinuousFrame.mem (hf : IsContinuousFrame ν v V A B) (ω : Ω) : v ω ∈ V := hf.2.2.2.1 ω
theorem IsContinuousFrame.lower_bound (hf : IsContinuousFrame ν v V A B) {f : K} (hfV : f ∈ V) :
    A * ‖f‖ ^ 2 ≤ ∫ ω : Ω, ‖⟪v ω, f⟫_ℂ‖ ^ 2 ∂ν := hf.2.2.2.2 f hfV
theorem IsContinuousFrame.toSome (hf : IsContinuousFrame ν v V A B) :
    IsContinuousFrameSome ν v V := ⟨A, B, hf⟩

private def subAnalysis (hf : IsContinuousFrame ν v V A B) : V →L[ℂ] Lp ℂ 2 ν :=
  hf.isContinuousBessel.analysisCLM.comp V.subtypeL
private lemma subAnalysis_lower (hf : IsContinuousFrame ν v V A B) (u : V) :
    A * ‖u‖ ^ 2 ≤ ‖subAnalysis hf u‖ ^ 2 := by
  change A * ‖(u : K)‖ ^ 2 ≤ ‖hf.isContinuousBessel.analysisCLM (u : K)‖ ^ 2
  rw [hf.isContinuousBessel.norm_analysisCLM_sq_eq_integral]; exact hf.lower_bound u.2
end FramePredicates

section CanonicalDual
variable [CompleteSpace K] {V : Submodule ℂ K} [CompleteSpace V] {A : ℝ}

private lemma adjoint_comp_subAnalysis (hf : IsContinuousFrame ν v V A B) :
    (subAnalysis hf).adjoint.comp (subAnalysis hf) =
      V.orthogonalProjectionOnto.comp (hf.isContinuousBessel.frameCLM.comp V.subtypeL) := by
  have hadj : (V.subtypeL : V →L[ℂ] K).adjoint = V.orthogonalProjectionOnto :=
    ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x u ↦ by
      change ⟪((V.orthogonalProjectionOnto x : V) : K), (u : K)⟫_ℂ = ⟪x, (u : K)⟫_ℂ
      rw [V.coe_orthogonalProjectionOnto_apply, V.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.2 u.2]).symm
  dsimp [subAnalysis]; rw [ContinuousLinearMap.adjoint_comp, hadj]; rfl

/-- Compressed frame operator isomorphism `S_v|_V : V ≃L[ℂ] V` of a continuous frame for `V`. -/
def IsContinuousFrame.frameSubmoduleEquiv (hf : IsContinuousFrame ν v V A B) : V ≃L[ℂ] V := by
  let T := subAnalysis hf
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp <|
    ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (T.adjoint.comp T)
      (c := ⟨A, hf.pos.le⟩) (by exact_mod_cast hf.pos) fun u ↦ by
      calc ‖u‖ ^ 2 * (⟨A, hf.pos.le⟩ : ℝ≥0) = A * ‖u‖ ^ 2 := by simp [mul_comm]
        _ ≤ ‖T u‖ ^ 2 := subAnalysis_lower hf u
        _ ≤ ‖⟪(T.adjoint.comp T) u, u⟫_ℂ‖ :=
          (T.apply_norm_sq_eq_inner_adjoint_left u).trans_le (RCLike.re_le_norm _)
  exact ContinuousLinearEquiv.ofBijective
    (V.orthogonalProjectionOnto.comp (hf.isContinuousBessel.frameCLM.comp V.subtypeL))
    (LinearMap.ker_eq_bot.mpr (adjoint_comp_subAnalysis hf ▸ hbij.1))
    (LinearMap.range_eq_top.mpr (adjoint_comp_subAnalysis hf ▸ hbij.2))

@[simp] theorem IsContinuousFrame.coe_frameSubmoduleEquiv (hf : IsContinuousFrame ν v V A B) :
    (hf.frameSubmoduleEquiv : V →L[ℂ] V) =
      V.orthogonalProjectionOnto.comp (hf.isContinuousBessel.frameCLM.comp V.subtypeL) := by
  ext u; rfl
@[simp, grind =] theorem IsContinuousFrame.coe_frameSubmoduleEquiv_apply
    (hf : IsContinuousFrame ν v V A B) (u : V) :
    (hf.frameSubmoduleEquiv u : K) = hf.isContinuousBessel.frameCLM (u : K) := by
  have hmem : hf.isContinuousBessel.frameCLM (u : K) ∈ V :=
    hf.isContinuousBessel.synthesisCLM_mem
      (completeSpace_coe_iff_isComplete.mp inferInstance).isClosed hf.mem _
  change ((V.orthogonalProjectionOnto (hf.isContinuousBessel.frameCLM (u : K)) : V) : K) = _
  rw [V.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff.2 hmem]

private lemma isSelfAdjoint_frameSubmoduleEquiv_symm (hf : IsContinuousFrame ν v V A B) :
    IsSelfAdjoint (hf.frameSubmoduleEquiv.symm : V →L[ℂ] V) := by
  have hS : IsSelfAdjoint (hf.frameSubmoduleEquiv : V →L[ℂ] V) := by
    rw [hf.coe_frameSubmoduleEquiv, ← adjoint_comp_subAnalysis hf]
    exact (ContinuousLinearMap.isPositive_adjoint_comp_self _).isSelfAdjoint
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
  calc ⟪hf.frameSubmoduleEquiv.symm x, y⟫_ℂ
      = ⟪hf.frameSubmoduleEquiv.symm x,
          (hf.frameSubmoduleEquiv : V →L[ℂ] V) (hf.frameSubmoduleEquiv.symm y)⟫_ℂ := by
          change _ = ⟪_, hf.frameSubmoduleEquiv _⟫_ℂ; rw [hf.frameSubmoduleEquiv.apply_symm_apply]
    _ = ⟪(hf.frameSubmoduleEquiv : V →L[ℂ] V) (hf.frameSubmoduleEquiv.symm x),
          hf.frameSubmoduleEquiv.symm y⟫_ℂ := (hS.isSymmetric _ _).symm
    _ = ⟪x, hf.frameSubmoduleEquiv.symm y⟫_ℂ := by
          change ⟪hf.frameSubmoduleEquiv _, _⟫_ℂ = _; rw [hf.frameSubmoduleEquiv.apply_symm_apply]

private lemma re_inner_frameSubmoduleEquiv_symm_bounds (hf : IsContinuousFrame ν v V A B) (u : V) :
    B⁻¹ * ‖u‖ ^ 2 ≤ RCLike.re ⟪hf.frameSubmoduleEquiv.symm u, u⟫_ℂ ∧
      RCLike.re ⟪hf.frameSubmoduleEquiv.symm u, u⟫_ℂ ≤ A⁻¹ * ‖u‖ ^ 2 := by
  let T := subAnalysis hf; have hB : 0 < B := hf.pos.trans_le hf.le
  set y : V := hf.frameSubmoduleEquiv.symm u
  have hxy : (T.adjoint.comp T) y = u := by
    rw [adjoint_comp_subAnalysis hf, ← hf.coe_frameSubmoduleEquiv]
    exact hf.frameSubmoduleEquiv.apply_symm_apply u
  have hTy : ‖T y‖ ^ 2 = RCLike.re ⟪y, u⟫_ℂ := by
    rw [T.apply_norm_sq_eq_inner_adjoint_left, hxy, inner_re_symm]
  refine ⟨?_, ?_⟩
  · by_cases hu0 : u = 0
    · rw [hu0, norm_zero, inner_zero_right]; simp
    have hTu : ‖T u‖ ^ 2 ≤ B * ‖u‖ ^ 2 := by
      change ‖hf.isContinuousBessel.analysisCLM (u : K)‖ ^ 2 ≤ B * ‖(u : K)‖ ^ 2
      rw [hf.isContinuousBessel.norm_analysisCLM_sq_eq_integral]
      exact hf.isContinuousBessel.integral_norm_sq_le _
    have hu2 : ‖u‖ ^ 2 ≤ ‖T u‖ * ‖T y‖ := by
      calc ‖u‖ ^ 2 = RCLike.re ⟪u, (T.adjoint.comp T) y⟫_ℂ := by
              rw [hxy, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
        _ = RCLike.re ⟪T u, T y⟫_ℂ := by rw [ContinuousLinearMap.comp_apply, T.adjoint_inner_right]
        _ ≤ ‖T u‖ * ‖T y‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hsq : (‖u‖ ^ 2) * (‖u‖ ^ 2) ≤ (B * RCLike.re ⟪y, u⟫_ℂ) * (‖u‖ ^ 2) := by
      calc (‖u‖ ^ 2) * (‖u‖ ^ 2) = (‖u‖ ^ 2) ^ 2 := (sq _).symm
        _ ≤ (‖T u‖ * ‖T y‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hu2 2
        _ = ‖T u‖ ^ 2 * RCLike.re ⟪y, u⟫_ℂ := by rw [mul_pow, hTy]
        _ ≤ (B * ‖u‖ ^ 2) * RCLike.re ⟪y, u⟫_ℂ :=
            mul_le_mul_of_nonneg_right hTu (hTy ▸ sq_nonneg _)
        _ = (B * RCLike.re ⟪y, u⟫_ℂ) * (‖u‖ ^ 2) := by ring
    exact (inv_mul_le_iff₀ hB).mpr
      (le_of_mul_le_mul_right hsq (pow_pos (norm_pos_iff.mpr hu0) 2))
  · by_cases hy : y = 0
    · rw [hy, inner_zero_left, map_zero]; positivity [hf.pos]
    have h1 : A * ‖y‖ * ‖y‖ ≤ ‖u‖ * ‖y‖ := by
      calc A * ‖y‖ * ‖y‖ = A * ‖y‖ ^ 2 := by ring
        _ ≤ ‖T y‖ ^ 2 := subAnalysis_lower hf y
        _ = RCLike.re ⟪u, y⟫_ℂ := by rw [hTy, inner_re_symm]
        _ ≤ ‖u‖ * ‖y‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm u y)
    have hynorm : ‖y‖ ≤ A⁻¹ * ‖u‖ :=
      (le_inv_mul_iff₀ hf.pos).mpr (le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hy))
    calc RCLike.re ⟪y, u⟫_ℂ ≤ ‖y‖ * ‖u‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm y u)
      _ ≤ (A⁻¹ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right hynorm (norm_nonneg u)
      _ = A⁻¹ * ‖u‖ ^ 2 := by ring

/-- Canonical dual continuous frame `ω ↦ (S_v|_V)⁻¹ (v ω)` in `V`. -/
def IsContinuousFrame.canonicalDual (hf : IsContinuousFrame ν v V A B) (ω : Ω) : K :=
  (hf.frameSubmoduleEquiv.symm ⟨v ω, hf.mem ω⟩ : K)
theorem IsContinuousFrame.canonicalDual_def (hf : IsContinuousFrame ν v V A B) :
    hf.canonicalDual = fun ω ↦ (hf.frameSubmoduleEquiv.symm ⟨v ω, hf.mem ω⟩ : K) := by rfl
@[simp, grind =] theorem IsContinuousFrame.canonicalDual_apply (hf : IsContinuousFrame ν v V A B)
    (ω : Ω) : hf.canonicalDual ω = (hf.frameSubmoduleEquiv.symm ⟨v ω, hf.mem ω⟩ : K) := by rfl
theorem IsContinuousFrame.canonicalDual_mem (hf : IsContinuousFrame ν v V A B) (ω : Ω) :
    hf.canonicalDual ω ∈ V := (hf.frameSubmoduleEquiv.symm ⟨v ω, hf.mem ω⟩).2

private lemma inner_canonicalDual_eq (hf : IsContinuousFrame ν v V A B) (ω : Ω) (x : K) :
    ⟪hf.canonicalDual ω, x⟫_ℂ =
      ⟪v ω, (hf.frameSubmoduleEquiv.symm (V.orthogonalProjectionOnto x) : K)⟫_ℂ := by
  let w : V := hf.frameSubmoduleEquiv.symm ⟨v ω, hf.mem ω⟩
  calc ⟪(w : K), x⟫_ℂ = ⟪V.starProjection (w : K), x⟫_ℂ := by
          rw [Submodule.starProjection_eq_self_iff.2 w.2]
    _ = ⟪w, V.orthogonalProjectionOnto x⟫_ℂ := by
          rw [V.inner_starProjection_left_eq_right, ← V.coe_orthogonalProjectionOnto_apply]; rfl
    _ = ⟪v ω, (hf.frameSubmoduleEquiv.symm (V.orthogonalProjectionOnto x) : K)⟫_ℂ :=
          (isSelfAdjoint_frameSubmoduleEquiv_symm hf).isSymmetric ⟨v ω, hf.mem ω⟩ _

theorem IsContinuousFrame.isContinuousFrame_canonicalDual (hf : IsContinuousFrame ν v V A B) :
    IsContinuousFrame ν hf.canonicalDual V B⁻¹ A⁻¹ := by
  have hB : 0 < B := hf.pos.trans_le hf.le
  have hquad : ∀ u : V, (∫ ω : Ω, ‖⟪v ω, (hf.frameSubmoduleEquiv.symm u : K)⟫_ℂ‖ ^ 2 ∂ν) =
      RCLike.re ⟪hf.frameSubmoduleEquiv.symm u, u⟫_ℂ := fun u ↦ by
    set y : V := hf.frameSubmoduleEquiv.symm u
    rw [← hf.isContinuousBessel.re_inner_frameCLM_self, ← hf.coe_frameSubmoduleEquiv_apply y]
    change RCLike.re ⟪hf.frameSubmoduleEquiv y, y⟫_ℂ = RCLike.re ⟪y, u⟫_ℂ
    rw [hf.frameSubmoduleEquiv.apply_symm_apply u, inner_re_symm]
  have hbessel : IsContinuousBessel ν hf.canonicalDual A⁻¹ := by
    rw [isContinuousBessel_iff_integral]; refine ⟨inv_nonneg.mpr hf.pos.le, fun x ↦ ?_⟩
    set u : V := V.orthogonalProjectionOnto x; simp_rw [inner_canonicalDual_eq hf _ x]
    refine ⟨hf.isContinuousBessel.memLp _, (hquad u).trans_le
      ((re_inner_frameSubmoduleEquiv_symm_bounds hf u).2.trans ?_)⟩
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      (inv_nonneg.mpr hf.pos.le)
    change ‖((V.orthogonalProjectionOnto x : V) : K)‖ ≤ ‖x‖
    rw [V.coe_orthogonalProjectionOnto_apply]; exact V.norm_starProjection_apply_le x
  refine ⟨inv_pos.mpr hB, inv_anti₀ hf.pos hf.le, hbessel, hf.canonicalDual_mem, fun f hfV ↦ ?_⟩
  have hu : V.orthogonalProjectionOnto f = ⟨f, hfV⟩ := Subtype.ext <| by
    rw [V.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff.2 hfV]
  simp_rw [inner_canonicalDual_eq hf _ f, hu, hquad]
  exact (re_inner_frameSubmoduleEquiv_symm_bounds hf ⟨f, hfV⟩).1

theorem IsContinuousFrame.synthesisCLM_canonicalDual_analysisCLM
    (hf : IsContinuousFrame ν v V A B) {f : K} (hfV : f ∈ V) :
    hf.isContinuousBessel.synthesisCLM
      (hf.isContinuousFrame_canonicalDual.isContinuousBessel.analysisCLM f) = f := by
  set y : V := hf.frameSubmoduleEquiv.symm ⟨f, hfV⟩
  have hu : V.orthogonalProjectionOnto f = ⟨f, hfV⟩ := Subtype.ext <| by
    rw [V.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff.2 hfV]
  have hana : hf.isContinuousFrame_canonicalDual.isContinuousBessel.analysisCLM f =
      hf.isContinuousBessel.analysisCLM (y : K) := Lp.ext_iff.mpr <| by
    filter_upwards [hf.isContinuousFrame_canonicalDual.isContinuousBessel.analysisCLM_coeFn_ae f,
      hf.isContinuousBessel.analysisCLM_coeFn_ae (y : K)] with ω h1 h2
    rw [h1, h2, inner_canonicalDual_eq, hu]
  rw [hana, ← hf.isContinuousBessel.frameCLM_apply, ← hf.coe_frameSubmoduleEquiv_apply y]
  exact congrArg Subtype.val (hf.frameSubmoduleEquiv.apply_symm_apply ⟨f, hfV⟩)

theorem IsContinuousFrame.weak_reproducing_canonicalDual (hf : IsContinuousFrame ν v V A B)
    {f : K} (hfV : f ∈ V) (g : K) :
    ⟪f, g⟫_ℂ = ∫ ω : Ω, ⟪f, hf.canonicalDual ω⟫_ℂ * ⟪v ω, g⟫_ℂ ∂ν := by
  rw [← inner_synthesisCLM_analysisCLM_left hf.isContinuousBessel
    hf.isContinuousFrame_canonicalDual.isContinuousBessel f g,
    hf.synthesisCLM_canonicalDual_analysisCLM hfV]
end CanonicalDual

section ProdCount
private lemma prod_count_eq_indicator_sum {M ι E : Type*} [Fintype ι] [AddCommMonoid E]
    (F : M × ι → E) :
    F = ∑ i : ι, (Set.univ ×ˢ ({i} : Set ι)).indicator (fun p : M × ι ↦ F (p.1, i)) := by
  classical ext ⟨s, j⟩; simp [Finset.sum_apply, Set.indicator_apply, mem_prod]

variable {M ι : Type*} [MeasurableSpace M] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {μM : Measure M}

private lemma quasiMeasurePreserving_sectR [Countable ι] (i : ι) :
    QuasiMeasurePreserving (fun s : M ↦ (s, i)) μM (μM.prod Measure.count) := by
  have hm : Measurable (fun s : M ↦ (s, i)) := measurable_id.prodMk measurable_const
  refine ⟨hm.aemeasurable, Measure.absolutelyContinuous_of_le (Measure.le_intro fun S hS _ ↦ ?_)⟩
  rw [Measure.map_apply hm hS]
  calc μM ((fun s : M ↦ (s, i)) ⁻¹' S)
      = (μM.prod Measure.count) (((fun s : M ↦ (s, i)) ⁻¹' S) ×ˢ ({i} : Set ι)) := by
        rw [Measure.prod_prod, Measure.count_singleton, mul_one]
    _ ≤ (μM.prod Measure.count) S :=
        measure_mono fun ⟨_, j⟩ ⟨hs, hj⟩ ↦ by rw [mem_singleton_iff] at hj; subst hj; exact hs

private lemma aestronglyMeasurable_prod_count_iff [Finite ι] {E : Type*} [NormedAddCommGroup E]
    {F : M × ι → E} : AEStronglyMeasurable F (μM.prod Measure.count) ↔
      ∀ i : ι, AEStronglyMeasurable (fun s : M ↦ F (s, i)) μM := by
  have : Countable ι := Finite.to_countable; cases nonempty_fintype ι
  refine ⟨fun h i ↦ h.comp_quasiMeasurePreserving (quasiMeasurePreserving_sectR i), fun h ↦ ?_⟩
  rw [prod_count_eq_indicator_sum F]; exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
    ((h i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).indicator
      (MeasurableSet.univ.prod (measurableSet_singleton i))

theorem lintegral_prod_count [Fintype ι] [SigmaFinite μM] {F : M × ι → ℝ≥0∞}
    (hF : ∀ i : ι, AEMeasurable (fun s : M ↦ F (s, i)) μM) :
    (∫⁻ p : M × ι, F p ∂(μM.prod Measure.count)) = ∑ i : ι, ∫⁻ s : M, F (s, i) ∂μM := by
  have hmeas : AEMeasurable F (μM.prod Measure.count) := by
    rw [prod_count_eq_indicator_sum F]; exact Finset.aemeasurable_sum Finset.univ fun i _ ↦
      ((hF i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).indicator
        (MeasurableSet.univ.prod (measurableSet_singleton i))
  rw [lintegral_prod_symm _ hmeas, lintegral_fintype]; simp

theorem integrable_prod_count_iff [Finite ι] [SigmaFinite μM] {E : Type*} [NormedAddCommGroup E]
    {F : M × ι → E} :
    Integrable F (μM.prod Measure.count) ↔ ∀ i : ι, Integrable (fun s : M ↦ F (s, i)) μM := by
  cases nonempty_fintype ι
  refine ⟨fun hF i ↦ ⟨(aestronglyMeasurable_prod_count_iff.1 hF.aestronglyMeasurable) i, ?_⟩,
    fun hF ↦ ⟨aestronglyMeasurable_prod_count_iff.2 fun i ↦ (hF i).aestronglyMeasurable, ?_⟩⟩
  · have hlin := lintegral_prod_count (μM := μM) (F := fun p ↦ ‖F p‖ₑ) fun j ↦
      ((aestronglyMeasurable_prod_count_iff.1 hF.aestronglyMeasurable) j).eNorm
    exact (Finset.single_le_sum (f := fun j ↦ ∫⁻ s : M, ‖F (s, j)‖ₑ ∂μM)
      (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans_lt (hlin ▸ hF.hasFiniteIntegral)
  · change (∫⁻ p : M × ι, ‖F p‖ₑ ∂(μM.prod Measure.count)) < ∞
    rw [lintegral_prod_count fun i ↦ (hF i).aestronglyMeasurable.eNorm]
    exact ENNReal.sum_lt_top.2 fun i _ ↦ (hF i).hasFiniteIntegral

theorem integral_prod_count [Fintype ι] [SigmaFinite μM] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : M × ι → E}
    (hF : Integrable F (μM.prod Measure.count)) :
    (∫ p : M × ι, F p ∂(μM.prod Measure.count)) = ∑ i : ι, ∫ s : M, F (s, i) ∂μM := by
  rw [integral_prod_symm _ hF, integral_fintype hF.integral_prod_right]; simp
end ProdCount
end ContinuousFrames

section MGDuals
variable {X M H ι : Type*} [MeasurableSpace X] [MeasurableSpace M] [MeasurableSpace ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {μX : Measure X}
  {μM : Measure M} {g : M → Lp ℂ ∞ μX} {A A' : ι → Lp H 2 μX}

/-- Alternate MG-dual predicate for `mgSystem g A'` with respect to `mgSystem g A`. -/
def IsAlternateMGDual (μM : Measure M) (g : M → Lp ℂ ∞ μX) (A A' : ι → Lp H 2 μX) : Prop :=
  ∃ (A₀ B B' : ℝ) (hA : IsContinuousFrame (μM.prod Measure.count) (mgSystem g A) (mgSpace g A) A₀ B)
    (hA' : IsContinuousBessel (μM.prod Measure.count) (mgSystem g A') B'),
    ∀ f ∈ mgSpace g A, hA.isContinuousBessel.synthesisCLM (hA'.analysisCLM f) = f
theorem isAlternateMGDual_def (μM : Measure M) (g : M → Lp ℂ ∞ μX) (A A' : ι → Lp H 2 μX) :
    IsAlternateMGDual μM g A A' = (∃ (A₀ B B' : ℝ)
      (hA : IsContinuousFrame (μM.prod Measure.count) (mgSystem g A) (mgSpace g A) A₀ B)
      (hA' : IsContinuousBessel (μM.prod Measure.count) (mgSystem g A') B'),
      ∀ f ∈ mgSpace g A, hA.isContinuousBessel.synthesisCLM (hA'.analysisCLM f) = f) := by rfl
@[simp, grind =] theorem isAlternateMGDual_iff : IsAlternateMGDual μM g A A' ↔ ∃ (A₀ B B' : ℝ)
    (hA : IsContinuousFrame (μM.prod Measure.count) (mgSystem g A) (mgSpace g A) A₀ B)
    (hA' : IsContinuousBessel (μM.prod Measure.count) (mgSystem g A') B'),
    ∀ f ∈ mgSpace g A, hA.isContinuousBessel.synthesisCLM (hA'.analysisCLM f) = f := by rfl
theorem isAlternateMGDual_iff_of_bessel {A₀ B B' : ℝ}
    (hA : IsContinuousFrame (μM.prod Measure.count) (mgSystem g A) (mgSpace g A) A₀ B)
    (hA' : IsContinuousBessel (μM.prod Measure.count) (mgSystem g A') B') :
    IsAlternateMGDual μM g A A' ↔
      ∀ f ∈ mgSpace g A, hA.isContinuousBessel.synthesisCLM (hA'.analysisCLM f) = f := by
  refine ⟨fun ⟨_, _, _, h1, h2, hrep⟩ f hf ↦ ?_, fun hrep ↦ ⟨A₀, B, B', hA, hA', hrep⟩⟩
  rw [h1.isContinuousBessel.synthesisCLM_irrel hA.isContinuousBessel, h2.analysisCLM_irrel hA']
    at hrep
  exact hrep f hf

/-- Oblique MG-dual predicate (mutual alternate MG-duality on `mgSpace g A` and `mgSpace g A'`). -/
def IsObliqueMGDual (μM : Measure M) (g : M → Lp ℂ ∞ μX) (A A' : ι → Lp H 2 μX) : Prop :=
  IsAlternateMGDual μM g A A' ∧ IsAlternateMGDual μM g A' A
theorem isObliqueMGDual_def (μM : Measure M) (g : M → Lp ℂ ∞ μX) (A A' : ι → Lp H 2 μX) :
    IsObliqueMGDual μM g A A' = (IsAlternateMGDual μM g A A' ∧ IsAlternateMGDual μM g A' A) := by
  rfl
@[simp, grind =] theorem isObliqueMGDual_iff :
    IsObliqueMGDual μM g A A' ↔ IsAlternateMGDual μM g A A' ∧ IsAlternateMGDual μM g A' A := by rfl
theorem IsObliqueMGDual.symm (h : IsObliqueMGDual μM g A A') : IsObliqueMGDual μM g A' A :=
  And.symm h

/-- MG-dual frame predicate (`IsObliqueMGDual` with `mgSpace g A' = mgSpace g A`). -/
def IsMGDualFrame (μM : Measure M) (g : M → Lp ℂ ∞ μX) (A A' : ι → Lp H 2 μX) : Prop :=
  IsObliqueMGDual μM g A A' ∧ mgSpace g A' = mgSpace g A
theorem isMGDualFrame_def (μM : Measure M) (g : M → Lp ℂ ∞ μX) (A A' : ι → Lp H 2 μX) :
    IsMGDualFrame μM g A A' = (IsObliqueMGDual μM g A A' ∧ mgSpace g A' = mgSpace g A) := by rfl
@[simp, grind =] theorem isMGDualFrame_iff :
    IsMGDualFrame μM g A A' ↔ IsObliqueMGDual μM g A A' ∧ mgSpace g A' = mgSpace g A := by rfl
end MGDuals

section LocalOperators
variable {X H ι κ : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μX : Measure X}

section SingleFamily
variable [Fintype ι] (A : ι → Lp H 2 μX) (x : X)

/-- Fiberwise analysis operator `T_{A(x)} : H →L[ℂ] EuclideanSpace ℂ ι` at `x : X`. -/
def localAnalysis : H →L[ℂ] EuclideanSpace ℂ ι :=
  (TauCeti.analysisMap ℂ (fun i ↦ (A i : X → H) x)).mkContinuous
    √(∑ i : ι, ‖(A i : X → H) x‖ ^ 2) fun u ↦ by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      rw [TauCeti.norm_analysisMap_sq, mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
theorem localAnalysis_toLinearMap :
    (localAnalysis A x).toLinearMap = TauCeti.analysisMap ℂ (fun i ↦ (A i : X → H) x) := by rfl
@[simp, grind =] theorem localAnalysis_apply (u : H) (i : ι) :
    localAnalysis A x u i = ⟪(A i : X → H) x, u⟫_ℂ :=
  TauCeti.analysisMap_apply (fun i ↦ (A i : X → H) x) u i

/-- Fiberwise synthesis operator `T_{A(x)}^* : EuclideanSpace ℂ ι →L[ℂ] H` at `x : X`. -/
def localSynthesis : EuclideanSpace ℂ ι →L[ℂ] H :=
  (TauCeti.synthesisMap ℂ (fun i ↦ (A i : X → H) x)).toContinuousLinearMap
theorem localSynthesis_toLinearMap :
    (localSynthesis A x).toLinearMap = TauCeti.synthesisMap ℂ (fun i ↦ (A i : X → H) x) := by rfl
@[simp, grind =] theorem localSynthesis_apply (c : EuclideanSpace ℂ ι) :
    localSynthesis A x c = ∑ i : ι, c i • (A i : X → H) x :=
  TauCeti.synthesisMap_apply (fun i ↦ (A i : X → H) x) c
theorem inner_localSynthesis_left (c : EuclideanSpace ℂ ι) (u : H) :
    ⟪localSynthesis A x c, u⟫_ℂ = ⟪c, localAnalysis A x u⟫_ℂ :=
  TauCeti.inner_synthesisMap_left (fun i ↦ (A i : X → H) x) c u
@[simp] theorem adjoint_localAnalysis [CompleteSpace H] :
    (localAnalysis A x).adjoint = localSynthesis A x :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun c u ↦ inner_localSynthesis_left A x c u).symm
@[simp] theorem adjoint_localSynthesis [CompleteSpace H] :
    (localSynthesis A x).adjoint = localAnalysis A x := by
  rw [← adjoint_localAnalysis, ContinuousLinearMap.adjoint_adjoint]

/-- Fiberwise Gramian operator `G_A(x) = T_{A(x)} ∘ T_{A(x)}^*` on `EuclideanSpace ℂ ι`. -/
def gramOp : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  (localAnalysis A x).comp (localSynthesis A x)
theorem gramOp_def : gramOp A x = (localAnalysis A x).comp (localSynthesis A x) := by rfl
theorem gramOp_toLinearMap :
    (gramOp A x).toLinearMap = TauCeti.gramOperator ℂ (fun i ↦ (A i : X → H) x) := by
  ext c i; simp [gramOp_def, TauCeti.gramOperator_def]

/-- Fiberwise dual Gramian (frame) operator `G̃_A(x) = T_{A(x)}^* ∘ T_{A(x)}` on `H`. -/
def dualGramOp : H →L[ℂ] H := (localSynthesis A x).comp (localAnalysis A x)
theorem dualGramOp_def : dualGramOp A x = (localSynthesis A x).comp (localAnalysis A x) := by rfl
@[simp, grind =] theorem dualGramOp_apply (u : H) :
    dualGramOp A x u = ∑ i : ι, ⟪(A i : X → H) x, u⟫_ℂ • (A i : X → H) x := by simp [dualGramOp_def]
end SingleFamily

/-- Fiberwise Gramian matrix `G_A(x)_{i, j} = ⟪(A i) x, (A j) x⟫_ℂ`. -/
def gramMatrix (A : ι → Lp H 2 μX) (x : X) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ ⟪(A i : X → H) x, (A j : X → H) x⟫_ℂ
theorem gramMatrix_def (A : ι → Lp H 2 μX) (x : X) :
    gramMatrix A x = Matrix.of fun i j ↦ ⟪(A i : X → H) x, (A j : X → H) x⟫_ℂ := by rfl
@[simp, grind =] theorem gramMatrix_apply (A : ι → Lp H 2 μX) (x : X) (i j : ι) :
    gramMatrix A x i j = ⟪(A i : X → H) x, (A j : X → H) x⟫_ℂ := by rfl
theorem gramOp_eq_toEuclideanLin [Fintype ι] [DecidableEq ι] (A : ι → Lp H 2 μX) (x : X) :
    (gramOp A x).toLinearMap = Matrix.toEuclideanLin (gramMatrix A x) := by
  rw [gramOp_toLinearMap, TauCeti.gramOperator_eq_toEuclideanLin_gram]; congr 1

/-- Fiberwise mixed Gramian operator `G_{A, B}(x) = T_{B(x)} ∘ T_{A(x)}^*`. -/
def mixedGramOp [Fintype ι] [Fintype κ] (A : ι → Lp H 2 μX) (B : κ → Lp H 2 μX) (x : X) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ := (localAnalysis B x).comp (localSynthesis A x)
theorem mixedGramOp_def [Fintype ι] [Fintype κ] (A : ι → Lp H 2 μX) (B : κ → Lp H 2 μX) (x : X) :
    mixedGramOp A B x = (localAnalysis B x).comp (localSynthesis A x) := by rfl
theorem mixedGramOp_toLinearMap [Fintype ι] [Fintype κ] (A : ι → Lp H 2 μX) (B : κ → Lp H 2 μX)
    (x : X) : (mixedGramOp A B x).toLinearMap =
      TauCeti.overlapOperator ℂ (fun i ↦ (B i : X → H) x) (fun j ↦ (A j : X → H) x) := by
  ext c i; simp [mixedGramOp_def, TauCeti.overlapOperator_def]

/-- Fiberwise mixed Gramian matrix `G_{A, B}(x)_{i, j} = ⟪(B i) x, (A j) x⟫_ℂ`. -/
def mixedGramMatrix (A : ι → Lp H 2 μX) (B : κ → Lp H 2 μX) (x : X) : Matrix κ ι ℂ :=
  Matrix.of fun i j ↦ ⟪(B i : X → H) x, (A j : X → H) x⟫_ℂ
theorem mixedGramMatrix_def (A : ι → Lp H 2 μX) (B : κ → Lp H 2 μX) (x : X) :
    mixedGramMatrix A B x = Matrix.of fun i j ↦ ⟪(B i : X → H) x, (A j : X → H) x⟫_ℂ := by rfl
@[simp, grind =] theorem mixedGramMatrix_apply (A : ι → Lp H 2 μX) (B : κ → Lp H 2 μX) (x : X)
    (i : κ) (j : ι) : mixedGramMatrix A B x i j = ⟪(B i : X → H) x, (A j : X → H) x⟫_ℂ := by rfl
@[simp] theorem mixedGramMatrix_self (A : ι → Lp H 2 μX) (x : X) :
    mixedGramMatrix A A x = gramMatrix A x := by rfl
theorem mixedGramOp_eq_toEuclideanLin [Fintype ι] [Fintype κ] [DecidableEq ι] (A : ι → Lp H 2 μX)
    (B : κ → Lp H 2 μX) (x : X) :
    (mixedGramOp A B x).toLinearMap = Matrix.toEuclideanLin (mixedGramMatrix A B x) := by
  rw [mixedGramOp_toLinearMap, TauCeti.overlapOperator_eq_toEuclideanLin]; rfl
end LocalOperators

section GramSchmidt
open InnerProductSpace

private lemma mem_orthogonal_span_range_iff {E γ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (f : γ → E) (y : E) :
    y ∈ (Submodule.span ℂ (Set.range f))ᗮ ↔ ∀ i, ⟪f i, y⟫_ℂ = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h i ↦ h _ (Submodule.subset_span ⟨i, rfl⟩), fun h u hu ↦ ?_⟩
  induction hu using Submodule.span_induction with
  | mem _ hx => rcases hx with ⟨i, rfl⟩; exact h i
  | zero => simp
  | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
  | smul _ _ _ ha => rw [inner_smul_left, ha, mul_zero]

variable {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μX : Measure X}

private abbrev gsVec {r : ℕ} (e : ι ≃ Fin r) (A : ι → Lp H 2 μX) (k : Fin r) (x : X) : H :=
  gramSchmidtNormed ℂ (fun j : Fin r ↦ (A (e.symm j) : X → H) x) k

private lemma norm_gsVec {r : ℕ} (e : ι ≃ Fin r) (A : ι → Lp H 2 μX) (k : Fin r) (x : X) :
    ‖gsVec e A k x‖ = 0 ∨ ‖gsVec e A k x‖ = 1 := by
  by_cases hk : gsVec e A k x = 0
  · exact Or.inl (by simp [hk])
  · exact Or.inr (gramSchmidtNormed_unit_length' hk)

private lemma span_gsVec_eq_rangeFunction {r : ℕ} (e : ι ≃ Fin r) (A : ι → Lp H 2 μX) (x : X) :
    Submodule.span ℂ (Set.range fun k : Fin r ↦ gsVec e A k x) = rangeFunction A x := by
  change Submodule.span ℂ (Set.range (gramSchmidtNormed ℂ _)) = _
  rw [span_gramSchmidtNormed_range, span_gramSchmidt, rangeFunction_def]
  congr 1; ext y; simp [e.symm.surjective.exists]

private lemma gsVec_mem_rangeFunction {r : ℕ} (e : ι ≃ Fin r) (A : ι → Lp H 2 μX) (k : Fin r)
    (x : X) : gsVec e A k x ∈ rangeFunction A x :=
  span_gsVec_eq_rangeFunction e A x ▸ Submodule.subset_span ⟨k, rfl⟩

private lemma starProjection_rangeFunction_eq_gsSum [Finite ι] {r : ℕ} (e : ι ≃ Fin r)
    (A : ι → Lp H 2 μX) (x : X) (u : H) :
    (rangeFunction A x).starProjection u = ∑ k : Fin r, ⟪gsVec e A k x, u⟫_ℂ • gsVec e A k x := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (sum_mem fun k _ ↦ Submodule.smul_mem _ _ (gsVec_mem_rangeFunction e A k x)) ?_
  rw [← span_gsVec_eq_rangeFunction e A x, mem_orthogonal_span_range_iff]
  intro j; rw [inner_sub_right, inner_sum, Finset.sum_eq_single j]
  · rcases norm_gsVec e A j x with h0 | h1
    · simp [norm_eq_zero.mp h0]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, h1]; simp
  · intro k _ hkj
    simp [gsVec, gramSchmidtNormed, inner_smul_left, inner_smul_right,
      gramSchmidt_orthogonal ℂ _ hkj.symm]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma aestronglyMeasurable_gsVec {r : ℕ} (e : ι ≃ Fin r) (A : ι → Lp H 2 μX) (k : Fin r) :
    AEStronglyMeasurable (gsVec e A k) μX := by
  let F : X → Fin r → H := fun x j ↦ (A (e.symm j) : X → H) x
  have hgs : ∀ n : Fin r, AEStronglyMeasurable (fun x ↦ gramSchmidt ℂ (F x) n) μX := fun n ↦ by
    induction n using WellFoundedLT.induction with | ind n ih =>
    have hdef : (fun x ↦ gramSchmidt ℂ (F x) n) = fun x ↦ F x n - ∑ i ∈ Finset.Iio n,
        (⟪gramSchmidt ℂ (F x) i, F x n⟫_ℂ * (((‖gramSchmidt ℂ (F x) i‖ ^ 2)⁻¹ : ℝ) : ℂ)) •
          gramSchmidt ℂ (F x) i := funext fun x ↦ by
      simpa [← Complex.ofReal_pow, ← Complex.ofReal_inv, div_eq_mul_inv] using
        eq_sub_of_add_eq (gramSchmidt_def'' ℂ (F x) n).symm
    rw [hdef]; exact (Lp.aestronglyMeasurable _).sub <|
      Finset.aestronglyMeasurable_fun_sum _ fun i hi ↦ by
        have hin := Finset.mem_Iio.mp hi
        exact (((ih i hin).inner (Lp.aestronglyMeasurable _)).mul
          (Complex.measurable_ofReal.comp_aemeasurable
            ((ih i hin).norm.aemeasurable.pow_const 2).inv).aestronglyMeasurable).smul (ih i hin)
  have hnormed : gsVec e A k = fun x ↦
      (((‖gramSchmidt ℂ (F x) k‖)⁻¹ : ℝ) : ℂ) • gramSchmidt ℂ (F x) k :=
    funext fun _ ↦ by simp [gsVec, F, gramSchmidtNormed]
  rw [hnormed]; exact (Complex.measurable_ofReal.comp_aemeasurable
    (hgs k).norm.aemeasurable.inv).aestronglyMeasurable.smul (hgs k)

private lemma memLp_starProjection_rangeFunction [Finite ι] (A : ι → Lp H 2 μX) (h : Lp H 2 μX) :
    MemLp (fun x : X ↦ (rangeFunction A x).starProjection ((h : X → H) x)) 2 μX := by
  cases nonempty_fintype ι; let e := Fintype.equivFin ι
  have hasm : AEStronglyMeasurable
      (fun x : X ↦ (rangeFunction A x).starProjection ((h : X → H) x)) μX := by
    rw [funext fun x ↦ starProjection_rangeFunction_eq_gsSum e A x ((h : X → H) x)]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
      ((aestronglyMeasurable_gsVec e A k).inner (Lp.aestronglyMeasurable h)).smul
        (aestronglyMeasurable_gsVec e A k)
  exact (Lp.memLp h).of_le_mul hasm (Eventually.of_forall fun x ↦ by
    rw [one_mul]; exact (rangeFunction A x).norm_starProjection_apply_le _)

/-- Fiberwise orthogonal projection operator on `Lp H 2 μX` onto `rangeFunction A x`. -/
def rangeProjLp [Finite ι] (A : ι → Lp H 2 μX) : Lp H 2 μX →L[ℂ] Lp H 2 μX :=
  (mkLpLinearMap (fun (h : Lp H 2 μX) x ↦ (rangeFunction A x).starProjection ((h : X → H) x))
    (memLp_starProjection_rangeFunction A)
    (fun f h ↦ by filter_upwards [Lp.coeFn_add f h] with x hx; rw [hx, Pi.add_apply, map_add])
    (fun c f ↦ by filter_upwards [Lp.coeFn_smul c f] with x hx; rw [hx, Pi.smul_apply, map_smul]))
    |>.mkContinuous 1 fun h ↦ by
      rw [one_mul]; refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [(memLp_starProjection_rangeFunction A h).coeFn_toLp] with x hx
      exact (congrArg norm hx).le.trans ((rangeFunction A x).norm_starProjection_apply_le _)

theorem rangeProjLp_coeFn_ae [Finite ι] (A : ι → Lp H 2 μX) (h : Lp H 2 μX) :
    (rangeProjLp A h : X → H) =ᵐ[μX]
      fun x : X ↦ (rangeFunction A x).starProjection ((h : X → H) x) :=
  (memLp_starProjection_rangeFunction A h).coeFn_toLp
end GramSchmidt

section Bridges
private lemma inner_mgSystem_eq_integral {X M H ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μX : Measure X} (g : M → Lp ℂ ∞ μX)
    (A : ι → Lp H 2 μX) (f : Lp H 2 μX) (s : M) (i : ι) :
    ⟪mgSystem g A (s, i), f⟫_ℂ =
      ∫ x : X, ⟪(A i : X → H) x, (f : X → H) x⟫_ℂ * star ((g s : X → ℂ) x) ∂μX := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [mgSystem_ae g A (s, i)] with x hx
  rw [hx, inner_smul_left, starRingEnd_apply, mul_comm]

private lemma forall_sum_inner_sq_le_iff_mem_rangeFunction {X H ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι]
    (A : ι → Lp H 2 μX) {B : ℝ} (hB : 0 ≤ B) (x : X) :
    (∀ u : H, ∑ i : ι, ‖⟪(A i : X → H) x, u⟫_ℂ‖ ^ 2 ≤ B * ‖u‖ ^ 2) ↔
      ∀ u ∈ rangeFunction A x, ∑ i : ι, ‖⟪(A i : X → H) x, u⟫_ℂ‖ ^ 2 ≤ B * ‖u‖ ^ 2 :=
  ⟨fun h u _ ↦ h u, fun h u ↦ by
    set u₁ := (rangeFunction A x).starProjection u
    have hin : ∀ i : ι, ⟪(A i : X → H) x, u⟫_ℂ = ⟪(A i : X → H) x, u₁⟫_ℂ := fun i ↦ by
      have ho := (Submodule.mem_orthogonal _ _).1
        (Submodule.sub_starProjection_mem_orthogonal u) _ (generator_mem_rangeFunction A x i)
      rwa [inner_sub_right, sub_eq_zero] at ho
    simp_rw [hin]
    exact (h u₁ (Submodule.starProjection_apply_mem _ _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        ((rangeFunction A x).norm_starProjection_apply_le u) 2) hB)⟩

variable {X M H ι κ : Type*} [MeasurableSpace X] [MeasurableSpace M]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μX : Measure X} {μM : Measure M}

theorem mem_orthogonal_mgSpace_iff_ae [Countable ι] {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX μM g) (A : ι → Lp H 2 μX) (h : Lp H 2 μX) :
    h ∈ (mgSpace g A)ᗮ ↔ ∀ᵐ x ∂μX, (h : X → H) x ∈ (rangeFunction A x)ᗮ := by
  have horth : (mgSpace g A)ᗮ = (Submodule.span ℂ (Set.range (mgSystem g A)))ᗮ := by
    ext f; simp only [mgSpace_def, Submodule.mem_orthogonal]
    refine ⟨fun hf u hu ↦ hf u (Submodule.le_topologicalClosure _ hu), fun hf u hu ↦ ?_⟩
    exact closure_minimal (fun v hv ↦ hf v hv)
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hu
  simp_rw [horth, rangeFunction_def, mem_orthogonal_span_range_iff, Prod.forall, ae_all_iff]
  refine ⟨fun hh i ↦ hg.ae_eq_zero_of_integral_eq_zero (L2.integrable_inner (A i) h)
    (Eventually.of_forall fun s ↦ by rw [← inner_mgSystem_eq_integral]; exact hh s i),
    fun hh s i ↦ ?_⟩
  rw [inner_mgSystem_eq_integral]
  have hae0 : (fun x : X ↦ ⟪(A i : X → H) x, (h : X → H) x⟫_ℂ * star ((g s : X → ℂ) x)) =ᵐ[μX]
      fun _ ↦ (0 : ℂ) := by filter_upwards [hh i] with x hx; simp [hx]
  rw [integral_congr_ae hae0, integral_zero]

private lemma lintegral_mgSystem_inner_sq [SigmaFinite μM] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Fintype ι] {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX μM g) (A : ι → Lp H 2 μX) (f : Lp H 2 μX) :
    AEStronglyMeasurable (fun p : M × ι ↦ ⟪mgSystem g A p, f⟫_ℂ) (μM.prod Measure.count) ∧
      (∫⁻ p : M × ι, ‖⟪mgSystem g A p, f⟫_ℂ‖ₑ ^ 2 ∂(μM.prod Measure.count)) =
        ∫⁻ x : X, ENNReal.ofReal (∑ i : ι, ‖⟪(A i : X → H) x, (f : X → H) x⟫_ℂ‖ ^ 2) ∂μX := by
  have hslice : ∀ i : ι, AEStronglyMeasurable (fun s : M ↦ ⟪mgSystem g A (s, i), f⟫_ℂ) μM ∧
      (∫⁻ s : M, ‖⟪mgSystem g A (s, i), f⟫_ℂ‖ₑ ^ 2 ∂μM) =
        ∫⁻ x : X, ‖⟪(A i : X → H) x, (f : X → H) x⟫_ℂ‖ₑ ^ 2 ∂μX := fun i ↦ by
    simp_rw [fun s ↦ inner_mgSystem_eq_integral g A f s i]
    exact hg _ (L2.integrable_inner (A i) f)
  refine ⟨aestronglyMeasurable_prod_count_iff.2 fun i ↦ (hslice i).1, ?_⟩
  rw [lintegral_prod_count fun i ↦ (hslice i).1.eNorm.pow_const 2]
  simp_rw [(hslice _).2]
  rw [← lintegral_finsetSum' Finset.univ fun i _ ↦
    ((Lp.aestronglyMeasurable (A i)).inner (Lp.aestronglyMeasurable f)).eNorm.pow_const 2]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact Finset.sum_congr rfl fun i _ ↦ (ofReal_norm_sq _).symm

section CompleteBridges
variable [CompleteSpace H] {g : M → Lp ℂ ∞ μX}

theorem starProjection_mgSpace_eq_rangeProjLp [Finite ι] (hg : IsParsevalDetermining μX μM g)
    (A : ι → Lp H 2 μX) : (mgSpace g A).starProjection = rangeProjLp A := by
  have : Countable ι := Finite.to_countable
  ext f : 1; refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [← (mgSpace g A).orthogonal_orthogonal]
    refine ((mgSpace g A)ᗮ.mem_orthogonal _).2 fun z hz ↦ ?_
    rw [L2.inner_def]
    have hae0 : (fun x : X ↦ ⟪(z : X → H) x, (rangeProjLp A f : X → H) x⟫_ℂ) =ᵐ[μX]
        fun _ ↦ (0 : ℂ) := by
      filter_upwards [rangeProjLp_coeFn_ae A f, (mem_orthogonal_mgSpace_iff_ae hg A z).1 hz]
        with x hfx hzx
      rw [hfx, ← inner_conj_symm,
        ((rangeFunction A x).mem_orthogonal _).1 hzx _ (Submodule.starProjection_apply_mem _ _),
        map_zero]
    rw [integral_congr_ae hae0, integral_zero]
  · rw [mem_orthogonal_mgSpace_iff_ae hg A]
    filter_upwards [Lp.coeFn_sub f (rangeProjLp A f), rangeProjLp_coeFn_ae A f] with x hsub hfx
    rw [hsub, Pi.sub_apply, hfx]; exact Submodule.sub_starProjection_mem_orthogonal _

theorem starProjection_mgSpace_ae [Finite ι] (hg : IsParsevalDetermining μX μM g)
    (A : ι → Lp H 2 μX) (h : Lp H 2 μX) : ((mgSpace g A).starProjection h : X → H) =ᵐ[μX]
      fun x : X ↦ (rangeFunction A x).starProjection ((h : X → H) x) := by
  rw [starProjection_mgSpace_eq_rangeProjLp hg A]; exact rangeProjLp_coeFn_ae A h

theorem mem_mgSpace_iff_ae [Finite ι] (hg : IsParsevalDetermining μX μM g) (A : ι → Lp H 2 μX)
    (f : Lp H 2 μX) : f ∈ mgSpace g A ↔ ∀ᵐ x ∂μX, (f : X → H) x ∈ rangeFunction A x := by
  rw [← Submodule.starProjection_eq_self_iff, Lp.ext_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    filter_upwards [h, starProjection_mgSpace_ae hg A f] with x hx hproj
  · rw [← hx, hproj]; exact Submodule.starProjection_apply_mem _ _
  · rw [hproj, Submodule.starProjection_eq_self_iff.2 hx]

theorem isMultiplicationInvariant_mgSpace [Finite ι] (hg : IsParsevalDetermining μX μM g)
    (A : ι → Lp H 2 μX) (D : Set (Lp ℂ ∞ μX)) : IsMultiplicationInvariant D (mgSpace g A) := by
  refine ⟨isClosed_mgSpace g A, fun φ _ f hf ↦ (mem_mgSpace_iff_ae hg A _).2 ?_⟩
  filter_upwards [Lp.multiplicationOperator_ae φ f, (mem_mgSpace_iff_ae hg A f).1 hf] with x hmul hx
  rw [hmul]; exact Submodule.smul_mem _ _ hx

theorem mgSpace_eq_bot_iff [Finite ι] (hg : IsParsevalDetermining μX μM g) (A : ι → Lp H 2 μX) :
    mgSpace g A = ⊥ ↔ μX (mgSupport A) = 0 := by
  have : Countable ι := Finite.to_countable
  rw [measure_eq_zero_iff_ae_notMem]
  simp_rw [mem_mgSupport_iff_exists, not_exists, not_not, ae_all_iff]
  refine ⟨fun hbot i ↦ ?_, fun hae ↦ eq_bot_iff.mpr fun f hf ↦ ?_⟩
  · have hproj0 : (mgSpace g A).starProjection (A i) = 0 := by simp [hbot]
    filter_upwards [starProjection_mgSpace_ae hg A (A i), Lp.coeFn_zero H 2 μX] with x hproj hz
    have h0 : ((mgSpace g A).starProjection (A i) : X → H) x = 0 := by rw [hproj0]; exact hz
    rwa [hproj, Submodule.starProjection_eq_self_iff.2 (generator_mem_rangeFunction A x i)] at h0
  · rw [Submodule.mem_bot, Lp.ext_iff]
    filter_upwards [(mem_mgSpace_iff_ae hg A f).1 hf, ae_all_iff.2 hae, Lp.coeFn_zero H 2 μX]
      with x hfx hx0 hz
    have hbot : rangeFunction A x = ⊥ := by
      rw [rangeFunction_def, Submodule.span_eq_bot]; rintro _ ⟨i, rfl⟩; exact hx0 i
    rw [hbot, Submodule.mem_bot] at hfx; exact hfx.trans hz.symm

section SigmaFiniteBridges
variable [SigmaFinite μX]

private lemma ae_forall_mem_rangeFunction_le_iff_lintegral_le [Finite ι]
    (hg : IsParsevalDetermining μX μM g) (A : ι → Lp H 2 μX)
    {Φ Ψ : X → H → ℝ} (hΦ0 : ∀ x, Φ x 0 = 0) (hΨ0 : ∀ x, Ψ x 0 = 0)
    (hΨnn : ∀ x u, 0 ≤ Ψ x u) (hΦcont : ∀ x, Continuous (Φ x)) (hΨcont : ∀ x, Continuous (Ψ x))
    (hΦmeas : ∀ w : X → H, AEStronglyMeasurable w μX → AEMeasurable (fun x ↦ Φ x (w x)) μX) :
    (∀ f ∈ mgSpace g A, (∫⁻ x : X, ENNReal.ofReal (Φ x ((f : X → H) x)) ∂μX) ≤
        ∫⁻ x : X, ENNReal.ofReal (Ψ x ((f : X → H) x)) ∂μX) ↔
      ∀ᵐ x ∂μX, ∀ u ∈ rangeFunction A x, Φ x u ≤ Ψ x u := by
  cases nonempty_fintype ι
  refine ⟨fun hglob ↦ ?_, fun hloc f hf ↦ lintegral_mono_ae ?_⟩
  · let e := Fintype.equivFin ι; set r := Fintype.card ι
    let w : (Fin r → ℂ) → X → H := fun c x ↦ ∑ k : Fin r, c k • gsVec e A k x
    have hw_asm : ∀ c, AEStronglyMeasurable (w c) μX := fun c ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        (aestronglyMeasurable_gsVec e A k).const_smul (c k)
    have hw_bdd : ∀ c x, ‖w c x‖ ≤ ∑ k : Fin r, ‖c k‖ := fun c x ↦
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k _ ↦ by
        rcases norm_gsVec e A k x with hk | hk <;> simp [norm_smul, hk]
    have hae_c : ∀ c : Fin r → ℂ, ∀ᵐ x ∂μX, Φ x (w c x) ≤ Ψ x (w c x) := fun c ↦ by
      have hae_enn : (fun x ↦ ENNReal.ofReal (Φ x (w c x))) ≤ᵐ[μX]
          fun x ↦ ENNReal.ofReal (Ψ x (w c x)) := by
        refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀
          (ENNReal.measurable_ofReal.comp_aemeasurable (hΦmeas (w c) (hw_asm c))) fun S hS hμS ↦ ?_
        have hmemLp : MemLp (S.indicator (w c)) 2 μX :=
          (memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℝ) (Or.inr hμS.ne)).of_le_mul
            ((hw_asm c).indicator hS) (Eventually.of_forall fun x ↦ by
              by_cases hx : x ∈ S
              · simpa [hx] using hw_bdd c x
              · simp [hx])
        have hfmg : hmemLp.toLp (S.indicator (w c)) ∈ mgSpace g A := by
          rw [mem_mgSpace_iff_ae hg A]; filter_upwards [hmemLp.coeFn_toLp] with x hx
          rw [hx]; by_cases hxS : x ∈ S
          · rw [Set.indicator_of_mem hxS]
            exact sum_mem fun k _ ↦ Submodule.smul_mem _ _ (gsVec_mem_rangeFunction e A k x)
          · simp [hxS]
        have hInd : ∀ (F : X → H → ℝ), (∀ x, F x 0 = 0) →
            (∫⁻ x : X, ENNReal.ofReal (F x ((hmemLp.toLp (S.indicator (w c)) : X → H) x)) ∂μX) =
              ∫⁻ x in S, ENNReal.ofReal (F x (w c x)) ∂μX := fun F hF0 ↦ by
          rw [← lintegral_indicator hS]; refine lintegral_congr_ae ?_
          filter_upwards [hmemLp.coeFn_toLp] with x hx
          rw [hx]; by_cases hxS : x ∈ S <;> simp [hxS, hF0 x]
        simpa [hInd Φ hΦ0, hInd Ψ hΨ0] using hglob _ hfmg
      filter_upwards [hae_enn] with x hx using (ENNReal.ofReal_le_ofReal_iff (hΨnn x _)).1 hx
    filter_upwards [ae_all_iff.2 fun n : ℕ ↦ hae_c (TopologicalSpace.denseSeq (Fin r → ℂ) n)]
      with x hx u hu
    have hcontw : Continuous fun c : Fin r → ℂ ↦ w c x := by dsimp [w]; fun_prop
    have hall : ∀ c : Fin r → ℂ, Φ x (w c x) ≤ Ψ x (w c x) := fun c ↦
      closure_minimal (Set.range_subset_iff.mpr hx)
        (isClosed_le ((hΦcont x).comp hcontw) ((hΨcont x).comp hcontw))
        ((TopologicalSpace.denseRange_denseSeq (Fin r → ℂ)) c)
    have hproj := starProjection_rangeFunction_eq_gsSum e A x u
    rw [Submodule.starProjection_eq_self_iff.2 hu] at hproj
    rw [hproj]; exact hall _
  · filter_upwards [hloc, (mem_mgSpace_iff_ae hg A f).1 hf] with x hx hfx
    exact ENNReal.ofReal_le_ofReal (hx _ hfx)

theorem isContinuousBessel_mgSystem_iff_ae [SigmaFinite μM] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Fintype ι] (hg : IsParsevalDetermining μX μM g)
    (A : ι → Lp H 2 μX) (B : ℝ) :
    IsContinuousBessel (μM.prod Measure.count) (mgSystem g A) B ↔
      0 ≤ B ∧ ∀ᵐ x ∂μX, ∀ u : H, ∑ i : ι, ‖⟪(A i : X → H) x, u⟫_ℂ‖ ^ 2 ≤ B * ‖u‖ ^ 2 := by
  refine ⟨fun hv ↦ ⟨hv.nonneg, ?_⟩, fun ⟨hB, hae⟩ ↦ ⟨hB, fun f ↦ ?_⟩⟩
  · simp_rw [forall_sum_inner_sq_le_iff_mem_rangeFunction A hv.nonneg]
    refine (ae_forall_mem_rangeFunction_le_iff_lintegral_le hg A
      (Φ := fun x u ↦ ∑ i : ι, ‖⟪(A i : X → H) x, u⟫_ℂ‖ ^ 2) (Ψ := fun _ u ↦ B * ‖u‖ ^ 2)
      (by simp) (by simp) (fun _ _ ↦ by positivity [hv.nonneg]) (fun _ ↦ by fun_prop)
      (fun _ ↦ by fun_prop) (fun w hw ↦ Finset.aemeasurable_fun_sum _ fun i _ ↦
        ((Lp.aestronglyMeasurable (A i)).inner hw).norm.aemeasurable.pow_const 2)).1 fun f _ ↦ ?_
    rw [← (lintegral_mgSystem_inner_sq hg A f).2, lintegral_ofReal_mul_norm_sq_lp hv.nonneg f]
    exact hv.lintegral_le f
  · obtain ⟨hasm, hlin⟩ := lintegral_mgSystem_inner_sq hg A f
    have hle : (∫⁻ p : M × ι, ‖⟪mgSystem g A p, f⟫_ℂ‖ₑ ^ 2 ∂(μM.prod Measure.count)) ≤
        ENNReal.ofReal B * ‖f‖ₑ ^ 2 := by
      rw [hlin, ← lintegral_ofReal_mul_norm_sq_lp hB f]; refine lintegral_mono_ae ?_
      filter_upwards [hae] with x hx using ENNReal.ofReal_le_ofReal (hx _)
    exact ⟨memLp_two_of_lintegral_sq_lt_top hasm
      (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top eNorm_lt_top))),
      hle⟩

theorem isContinuousBessel_mgSystem_iff_isBesselFamily_ae [SigmaFinite μM] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Finite ι] (hg : IsParsevalDetermining μX μM g)
    (A : ι → Lp H 2 μX) (B : ℝ) :
    IsContinuousBessel (μM.prod Measure.count) (mgSystem g A) B ↔
      0 ≤ B ∧ ∀ᵐ x ∂μX, InnerProductSpace.IsBesselFamily ℂ (fun i ↦ (A i : X → H) x) B := by
  cases nonempty_fintype ι; rw [isContinuousBessel_mgSystem_iff_ae hg A B]
  refine and_congr_right fun hB ↦ eventually_congr (Eventually.of_forall fun x ↦ ?_)
  simp [InnerProductSpace.isBesselFamily_iff, hB, tsum_fintype, (hasSum_fintype _).summable]

theorem isContinuousFrame_mgSpace_iff_ae [SigmaFinite μM] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Fintype ι] (hg : IsParsevalDetermining μX μM g)
    (A : ι → Lp H 2 μX) (A₀ B₀ : ℝ) :
    IsContinuousFrame (μM.prod Measure.count) (mgSystem g A) (mgSpace g A) A₀ B₀ ↔
      0 < A₀ ∧ A₀ ≤ B₀ ∧ ∀ᵐ x ∂μX, ∀ u ∈ rangeFunction A x,
        A₀ * ‖u‖ ^ 2 ≤ ∑ i : ι, ‖⟪(A i : X → H) x, u⟫_ℂ‖ ^ 2 ∧
          ∑ i : ι, ‖⟪(A i : X → H) x, u⟫_ℂ‖ ^ 2 ≤ B₀ * ‖u‖ ^ 2 := by
  rw [isContinuousFrame_iff]
  refine and_congr_right fun hA₀ ↦ and_congr_right fun hAB ↦ ?_
  have hB₀ : 0 ≤ B₀ := (hA₀.trans_le hAB).le
  have hlow_iff : ∀ hv : IsContinuousBessel (μM.prod Measure.count) (mgSystem g A) B₀,
      (∀ f ∈ mgSpace g A, A₀ * ‖f‖ ^ 2 ≤
          ∫ p : M × ι, ‖⟪mgSystem g A p, f⟫_ℂ‖ ^ 2 ∂(μM.prod Measure.count)) ↔
        ∀ᵐ x ∂μX, ∀ u ∈ rangeFunction A x,
          A₀ * ‖u‖ ^ 2 ≤ ∑ i : ι, ‖⟪(A i : X → H) x, u⟫_ℂ‖ ^ 2 := fun hv ↦ by
    rw [← ae_forall_mem_rangeFunction_le_iff_lintegral_le hg A
      (Φ := fun _ u ↦ A₀ * ‖u‖ ^ 2) (Ψ := fun x u ↦ ∑ i : ι, ‖⟪(A i : X → H) x, u⟫_ℂ‖ ^ 2)
      (by simp) (by simp) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)
      (fun w hw ↦ (hw.norm.aemeasurable.pow_const 2).const_mul A₀)]
    refine forall₂_congr fun f _ ↦ ?_
    rw [lintegral_ofReal_mul_norm_sq_lp hA₀.le f, ← (lintegral_mgSystem_inner_sq hg A f).2,
      lintegral_enorm_sq_of_memLp (hv.memLp f), ← ofReal_norm_sq, ← ENNReal.ofReal_mul hA₀.le,
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)]
  constructor
  · rintro ⟨hv, _, hlow⟩
    filter_upwards [(hlow_iff hv).1 hlow,
      ((isContinuousBessel_mgSystem_iff_ae hg A B₀).1 hv).2] with x hxlow hxupp u hu
    exact ⟨hxlow u hu, hxupp u⟩
  · intro hae
    have hv : IsContinuousBessel (μM.prod Measure.count) (mgSystem g A) B₀ := by
      rw [isContinuousBessel_mgSystem_iff_ae hg A B₀]; refine ⟨hB₀, ?_⟩
      filter_upwards [hae] with x hx
      exact (forall_sum_inner_sq_le_iff_mem_rangeFunction A hB₀ x).2 fun u hu ↦ (hx u hu).2
    refine ⟨hv, mgSystem_mem_mgSpace g A, (hlow_iff hv).2 ?_⟩
    filter_upwards [hae] with x hx u hu; exact (hx u hu).1

theorem isContinuousFrame_mgSpace_iff_isHilbertFrame_ae [SigmaFinite μM] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Finite ι] (hg : IsParsevalDetermining μX μM g)
    (A : ι → Lp H 2 μX) (A₀ B₀ : ℝ) :
    IsContinuousFrame (μM.prod Measure.count) (mgSystem g A) (mgSpace g A) A₀ B₀ ↔
      0 < A₀ ∧ A₀ ≤ B₀ ∧ ∀ᵐ x ∂μX,
        InnerProductSpace.IsHilbertFrame ℂ
          (fun i : ι ↦ (⟨(A i : X → H) x, generator_mem_rangeFunction A x i⟩ : rangeFunction A x))
          A₀ B₀ := by
  cases nonempty_fintype ι; rw [isContinuousFrame_mgSpace_iff_ae hg A A₀ B₀]
  refine and_congr_right fun hA₀ ↦ and_congr_right fun hAB ↦
    eventually_congr (Eventually.of_forall fun x ↦ ?_)
  simp [InnerProductSpace.isHilbertFrame_iff, hA₀, hAB, tsum_fintype, (hasSum_fintype _).summable]

theorem le_infCosineAngle_mgSpace_iff_ae [Finite ι] [Finite κ] (hg : IsParsevalDetermining μX μM g)
    (A : ι → Lp H 2 μX) (B : κ → Lp H 2 μX) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c ≤ (mgSpace g A).infCosineAngle (mgSpace g B) ↔
      ∀ᵐ x ∂μX, x ∈ mgSupport A →
        c ≤ (rangeFunction A x).infCosineAngle (rangeFunction B x) := by
  by_cases hbot : mgSpace g A = ⊥
  · have hμ0 : μX (mgSupport A) = 0 := (mgSpace_eq_bot_iff hg A).1 hbot
    simp only [hbot, Submodule.infCosineAngle_bot_left, hc1, true_iff]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμ0] with x hx hxmem using absurd hxmem hx
  · rw [Submodule.le_infCosineAngle_iff _ _ hbot]
    have hglob : (∀ f ∈ mgSpace g A, c * ‖f‖ ≤ ‖(mgSpace g B).starProjection f‖) ↔
        ∀ f ∈ mgSpace g A, (∫⁻ x : X, ENNReal.ofReal (c ^ 2 * ‖(f : X → H) x‖ ^ 2) ∂μX) ≤
          ∫⁻ x : X, ENNReal.ofReal (‖(rangeFunction B x).starProjection ((f : X → H) x)‖ ^ 2) ∂μX :=
      forall₂_congr fun f _ ↦ by
        rw [← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero, mul_pow,
          lintegral_ofReal_mul_norm_sq_lp (sq_nonneg c) f, ← ofReal_norm_sq,
          ← ENNReal.ofReal_mul (sq_nonneg c)]
        have hR : (∫⁻ x : X,
              ENNReal.ofReal (‖(rangeFunction B x).starProjection ((f : X → H) x)‖ ^ 2) ∂μX) =
            ENNReal.ofReal (‖(mgSpace g B).starProjection f‖ ^ 2) := by
          rw [ofReal_norm_sq, ← lintegral_enorm_sq_eq_enorm_sq ((mgSpace g B).starProjection f)]
          refine lintegral_congr_ae ?_
          filter_upwards [starProjection_mgSpace_ae hg B f] with x hx; rw [hx, ofReal_norm_sq]
        rw [hR, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)]
    rw [hglob, ae_forall_mem_rangeFunction_le_iff_lintegral_le hg A
      (Φ := fun _ u ↦ c ^ 2 * ‖u‖ ^ 2) (Ψ := fun x u ↦ ‖(rangeFunction B x).starProjection u‖ ^ 2)
      (by simp) (by simp) (fun _ _ ↦ sq_nonneg _)
      (fun _ ↦ continuous_const.mul (continuous_norm.pow 2))
      (fun x ↦ ((rangeFunction B x).starProjection.continuous.norm).pow 2)
      (fun w hw ↦ (hw.norm.aemeasurable.pow_const 2).const_mul (c ^ 2))]
    refine eventually_congr (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ mgSupport A
    · have hx' : rangeFunction A x ≠ ⊥ := hx
      refine ⟨fun h _ ↦ (Submodule.le_infCosineAngle_iff _ _ hx').2 fun u hu ↦ ?_,
        fun h u hu ↦ ?_⟩
      · exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1
          (by simpa [mul_pow] using h u hu)
      · simpa [mul_pow] using pow_le_pow_left₀ (by positivity)
          ((Submodule.le_infCosineAngle_iff _ _ hx').1 (h hx) u hu) 2
    · rw [mem_mgSupport_iff, not_not] at hx; simp [hx]

theorem infCosineAngle_mgSpace_pos_iff [Finite ι] [Finite κ] (hg : IsParsevalDetermining μX μM g)
    (A : ι → Lp H 2 μX) (B : κ → Lp H 2 μX) :
    0 < (mgSpace g A).infCosineAngle (mgSpace g B) ↔
      ∃ δ > 0, ∀ᵐ x ∂μX, δ ≤ (rangeFunction A x).infCosineAngle (rangeFunction B x) := by
  refine ⟨fun hpos ↦ ⟨(mgSpace g A).infCosineAngle (mgSpace g B), hpos, ?_⟩, fun ⟨δ, hδ, hae⟩ ↦ ?_⟩
  · filter_upwards [(le_infCosineAngle_mgSpace_iff_ae hg A B hpos.le
      (Submodule.infCosineAngle_le_one _ _)).1 le_rfl] with x hx
    by_cases hmem : x ∈ mgSupport A
    · exact hx hmem
    · rw [mem_mgSupport_iff, not_not] at hmem
      rw [hmem, Submodule.infCosineAngle_bot_left]; exact Submodule.infCosineAngle_le_one _ _
  · have hmin0 : 0 < min δ 1 := lt_min hδ zero_lt_one
    refine hmin0.trans_le ((le_infCosineAngle_mgSpace_iff_ae hg A B hmin0.le
      (min_le_right _ _)).2 ?_)
    filter_upwards [hae] with x hx _; exact (min_le_left _ _).trans hx

theorem infCosineAngle_mgSpace_eq_essInf [Finite ι] [Finite κ] (hg : IsParsevalDetermining μX μM g)
    (A : ι → Lp H 2 μX) (B : κ → Lp H 2 μX) :
    (mgSpace g A).infCosineAngle (mgSpace g B) =
      if μX (mgSupport A) = 0 then 1
      else essInf (fun x ↦ (rangeFunction A x).infCosineAngle (rangeFunction B x))
        (μX.restrict (mgSupport A)) := by
  split_ifs with hμ
  · rw [(mgSpace_eq_bot_iff hg A).2 hμ, Submodule.infCosineAngle_bot_left]
  · set ν := μX.restrict (mgSupport A)
    set r : X → ℝ := fun x ↦ (rangeFunction A x).infCosineAngle (rangeFunction B x)
    have hν : ν ≠ 0 := fun h0 ↦ hμ <| by
      simpa [ν, Measure.restrict_apply_univ] using congrArg (fun m : Measure X ↦ m Set.univ) h0
    have : (ae ν).NeBot := ae_neBot.mpr hν
    have hbdd : IsBoundedUnder (· ≥ ·) (ae ν) r :=
      isBoundedUnder_of ⟨0, fun _ ↦ Submodule.infCosineAngle_nonneg _ _⟩
    have hcobdd : IsCoboundedUnder (· ≥ ·) (ae ν) r :=
      isCoboundedUnder_ge_of_le (ae ν) fun _ ↦ Submodule.infCosineAngle_le_one _ _
    refine le_antisymm (le_essInf_of_ae_le _ ((ae_restrict_iff' (measurableSet_mgSupport A)).2 <|
      (le_infCosineAngle_mgSpace_iff_ae hg A B (Submodule.infCosineAngle_nonneg _ _)
        (Submodule.infCosineAngle_le_one _ _)).1 le_rfl) hcobdd) ?_
    have hE0 : 0 ≤ essInf r ν :=
      le_essInf_of_ae_le 0 (Eventually.of_forall fun _ ↦ Submodule.infCosineAngle_nonneg _ _) hcobdd
    have hE1 : essInf r ν ≤ 1 := (essInf_mono_ae
      (Eventually.of_forall fun _ ↦ Submodule.infCosineAngle_le_one _ _) hbdd
      (isCoboundedUnder_ge_of_le (ae ν) fun _ ↦ le_rfl)).trans_eq (essInf_const 1 hν)
    exact (le_infCosineAngle_mgSpace_iff_ae hg A B hE0 hE1).2
      ((ae_restrict_iff' (measurableSet_mgSupport A)).1 (ae_essInf_le hbdd))
end SigmaFiniteBridges
end CompleteBridges
end Bridges
end Papers.arxiv_2301_07448
