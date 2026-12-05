module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On the regularization of
   sequences and associated weight functions", arXiv:2307.07902 (v1),
   https://arxiv.org/abs/2307.07902, DOI: https://doi.org/10.36045/j.bbms.230808. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Ultradifferentiable.Weight
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import TauCeti.Data.EReal.Operations

/-!
# Core Definitions for Regularization of Sequences and Associated Weight Functions

Core definitions and immediate rewrite APIs for weight sequences, log-convex and convex minorants,
Komatsu and Mandelbrojt associated functions, trace functions, and geometric regularization of real
sequences with respect to a regularizing function `φ : ℝ → ℝ≥0∞` under standard Lean axioms.

Canonical upstream notions from `PaperLib.Analysis.Ultradifferentiable.Weight`
(`Ultradifferentiable.IsWeightSeq`, `Ultradifferentiable.IsProperWeight`,
`Ultradifferentiable.weightQuot`, and `Ultradifferentiable.quotCount`) and extended logarithm and
exponential maps (`ENNReal.log`, `EReal.exp`) from `Mathlib` are reused directly.

## Main declarations

* `Papers.arxiv_2307_07902.IsPosSeq`, `Papers.arxiv_2307_07902.IsNormalizedWeightSeq`,
  `Papers.arxiv_2307_07902.IsLogConvexWeightSeq`, `Papers.arxiv_2307_07902.InLCClass`:
  positivity, normalization `1 = M 0 ≤ M 1`, logarithmic convexity, and the class `𝓛𝒞`.
* `Papers.arxiv_2307_07902.WeightSeqEquiv`, `Papers.arxiv_2307_07902.StrongWeightSeqEquiv`:
  weight-sequence equivalence and strong multiplicative equivalence.
* `Papers.arxiv_2307_07902.weightRootInf`, `Papers.arxiv_2307_07902.weightRootLiminf`,
  `Papers.arxiv_2307_07902.weightRootLimsup`, `Papers.arxiv_2307_07902.logConvexMinorant`:
  root growth invariants `M_inf`, `M_ι`, `M_σ` and pointwise log-convex minorant `M^{lc}`.
* `Papers.arxiv_2307_07902.associatedFun`, `Papers.arxiv_2307_07902.youngConjugate`,
  `Papers.arxiv_2307_07902.traceAssociatedFun`,
  `Papers.arxiv_2307_07902.mandelbrojtAssociatedFun`,
  `Papers.arxiv_2307_07902.associatedWeightSeq`,
  `Papers.arxiv_2307_07902.restrictedAssociatedWeightSeq`,
  `Papers.arxiv_2307_07902.mandelbrojtWeightSeq`: associated functions `ω_M`, `ω̃_M`, `ω̃̃_M`,
  Young conjugate `φ*_ω`, and dual weight sequences `M̲` and `M̲̲`.
* `Papers.arxiv_2307_07902.IsConvexSeq`, `Papers.arxiv_2307_07902.piecewiseLinearSeq`,
  `Papers.arxiv_2307_07902.seqEpigraph`, `Papers.arxiv_2307_07902.convexMinorant`,
  `Papers.arxiv_2307_07902.extendedConvexMinorant`, `Papers.arxiv_2307_07902.slopeLiminf`,
  `Papers.arxiv_2307_07902.traceFun`: convex real sequences, piecewise-linear epigraph in `ℝ²`,
  convex minorant `a^c`, asymptotic slope `a_ι`, and unrestricted trace function `A`.
* `Papers.arxiv_2307_07902.IsRegularizingFun`, `Papers.arxiv_2307_07902.blowupPoint`,
  `Papers.arxiv_2307_07902.regularizingDomain`, `Papers.arxiv_2307_07902.stripeSet`,
  `Papers.arxiv_2307_07902.supportingIntercept`, `Papers.arxiv_2307_07902.supportingSegment`,
  `Papers.arxiv_2307_07902.IsPrincipalIndex`, `Papers.arxiv_2307_07902.slopeInterval`,
  `Papers.arxiv_2307_07902.IsDiscontinuityIndex`, `Papers.arxiv_2307_07902.prevPrincipalIndex`,
  `Papers.arxiv_2307_07902.principalSlope`, `Papers.arxiv_2307_07902.regularizedLineSet`,
  `Papers.arxiv_2307_07902.regularizedSeq`, `Papers.arxiv_2307_07902.regularizingCount`,
  `Papers.arxiv_2307_07902.regularizingTrace`: geometric regularization by a regularizing
  function `φ`, principal and discontinuity indices, counting function `m^φ`, and trace `A^φ`.

## Source correspondence

* `arXiv:2307.07902v1`, Section 2: weight sequences, `𝓛𝒞`,
  `logConvexMinorant`, `associatedFun`, `youngConjugate`, `associatedWeightSeq`.
* `arXiv:2307.07902v1`, Section 3: `IsConvexSeq`, `convexMinorant`, `traceFun`,
  `traceAssociatedFun`, `mandelbrojtAssociatedFun`, `mandelbrojtWeightSeq`,
  `StrongWeightSeqEquiv`.
* `arXiv:2307.07902v1`, Section 4:
  `slopeLiminf`, `extendedConvexMinorant`, `weightRootLimsup`.
* `arXiv:2307.07902v1`, Section 5: `IsRegularizingFun`, `stripeSet`,
  `supportingSegment`, `IsPrincipalIndex`, `IsDiscontinuityIndex`, `regularizedLineSet`,
  `regularizedSeq`, `regularizingCount`, `regularizingTrace`.

## Formalization Notes

None in definitions; see companion proof modules and `README.md#formalization-notes` for
compiled-source statement notes.
-/

namespace Papers.arxiv_2307_07902

open Filter Topology
open scoped ENNReal

public section

/-! ### Weight sequence predicates, equivalences, and root growth invariants -/

/-- Strict positivity `M p > 0` for all `p ∈ ℕ`, modeling `M ∈ ℝ_{>0}^ℕ`. -/
def IsPosSeq (M : ℕ → ℝ) : Prop := ∀ p : ℕ, 0 < M p

theorem isPosSeq_def (M : ℕ → ℝ) : IsPosSeq M = ∀ p : ℕ, 0 < M p := by rfl

@[simp, grind =]
theorem isPosSeq_iff {M : ℕ → ℝ} : IsPosSeq M ↔ ∀ p : ℕ, 0 < M p := by rfl

/-- Normalization condition `1 = M 0 ≤ M 1` on a weight sequence `M : ℕ → ℝ`. -/
def IsNormalizedWeightSeq (M : ℕ → ℝ) : Prop := M 0 = 1 ∧ M 0 ≤ M 1

theorem isNormalizedWeightSeq_def (M : ℕ → ℝ) :
    IsNormalizedWeightSeq M = (M 0 = 1 ∧ M 0 ≤ M 1) := by rfl

@[simp, grind =]
theorem isNormalizedWeightSeq_iff {M : ℕ → ℝ} :
    IsNormalizedWeightSeq M ↔ M 0 = 1 ∧ M 0 ≤ M 1 := by rfl

/-- Logarithmic convexity `(M p)^2 ≤ M (p - 1) * M (p + 1)` for all `p ≥ 1`. -/
def IsLogConvexWeightSeq (M : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, 1 ≤ p → (M p) ^ 2 ≤ M (p - 1) * M (p + 1)

theorem isLogConvexWeightSeq_def (M : ℕ → ℝ) :
    IsLogConvexWeightSeq M = ∀ p : ℕ, 1 ≤ p → (M p) ^ 2 ≤ M (p - 1) * M (p + 1) := by rfl

@[simp, grind =]
theorem isLogConvexWeightSeq_iff {M : ℕ → ℝ} :
    IsLogConvexWeightSeq M ↔ ∀ p : ℕ, 1 ≤ p → (M p) ^ 2 ≤ M (p - 1) * M (p + 1) := by rfl

/-- The class `𝓛𝒞` of positive, normalized, log-convex weight sequences satisfying
`lim_{p → +∞} (M p)^{1/p} = +∞`. -/
def InLCClass (M : ℕ → ℝ) : Prop :=
  IsPosSeq M ∧ IsNormalizedWeightSeq M ∧ IsLogConvexWeightSeq M ∧
    Ultradifferentiable.IsProperWeight M

theorem inLCClass_def (M : ℕ → ℝ) :
    InLCClass M = (IsPosSeq M ∧ IsNormalizedWeightSeq M ∧ IsLogConvexWeightSeq M ∧
      Ultradifferentiable.IsProperWeight M) := by rfl

@[simp, grind =]
theorem inLCClass_iff {M : ℕ → ℝ} :
    InLCClass M ↔ IsPosSeq M ∧ IsNormalizedWeightSeq M ∧ IsLogConvexWeightSeq M ∧
      Ultradifferentiable.IsProperWeight M := by rfl

/-- Equivalence of weight sequences: `∃ C ≥ 1, ∀ p, C^{-(p+1)} N_p ≤ M_p ≤ C^{p+1} N_p`. -/
def WeightSeqEquiv (M N : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ p : ℕ, 1 / C ^ (p + 1) * N p ≤ M p ∧ M p ≤ C ^ (p + 1) * N p

theorem weightSeqEquiv_def (M N : ℕ → ℝ) :
    WeightSeqEquiv M N =
      ∃ C : ℝ, 1 ≤ C ∧ ∀ p : ℕ, 1 / C ^ (p + 1) * N p ≤ M p ∧ M p ≤ C ^ (p + 1) * N p := by rfl

@[simp, grind =]
theorem weightSeqEquiv_iff {M N : ℕ → ℝ} :
    WeightSeqEquiv M N ↔
      ∃ C : ℝ, 1 ≤ C ∧ ∀ p : ℕ, 1 / C ^ (p + 1) * N p ≤ M p ∧ M p ≤ C ^ (p + 1) * N p := by rfl

/-- Uniform multiplicative equivalence `∃ C ≥ 1, ∀ p, C⁻¹ N_p ≤ M_p ≤ C N_p`. -/
def StrongWeightSeqEquiv (M N : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ p : ℕ, 1 / C * N p ≤ M p ∧ M p ≤ C * N p

theorem strongWeightSeqEquiv_def (M N : ℕ → ℝ) :
    StrongWeightSeqEquiv M N =
      ∃ C : ℝ, 1 ≤ C ∧ ∀ p : ℕ, 1 / C * N p ≤ M p ∧ M p ≤ C * N p := by rfl

@[simp, grind =]
theorem strongWeightSeqEquiv_iff {M N : ℕ → ℝ} :
    StrongWeightSeqEquiv M N ↔
      ∃ C : ℝ, 1 ≤ C ∧ ∀ p : ℕ, 1 / C * N p ≤ M p ∧ M p ≤ C * N p := by rfl

/-- Greatest non-negative log-convex minorant `M^{lc}_p` of a sequence `M : ℕ → ℝ`. -/
noncomputable def logConvexMinorant (M : ℕ → ℝ) (p : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ L : ℕ → ℝ, (∀ q : ℕ, 0 ≤ L q) ∧ IsLogConvexWeightSeq L ∧
    (∀ q : ℕ, L q ≤ M q) ∧ L p = x}

theorem logConvexMinorant_def (M : ℕ → ℝ) :
    logConvexMinorant M = fun p ↦ sSup {x : ℝ | ∃ L : ℕ → ℝ, (∀ q : ℕ, 0 ≤ L q) ∧
      IsLogConvexWeightSeq L ∧ (∀ q : ℕ, L q ≤ M q) ∧ L p = x} := by rfl

@[simp, grind =]
theorem logConvexMinorant_apply (M : ℕ → ℝ) (p : ℕ) :
    logConvexMinorant M p = sSup {x : ℝ | ∃ L : ℕ → ℝ, (∀ q : ℕ, 0 ≤ L q) ∧
      IsLogConvexWeightSeq L ∧ (∀ q : ℕ, L q ≤ M q) ∧ L p = x} := by rfl

/-- Infimal root ratio `M_inf := inf_{p ≥ 1} (M_p / M_0)^{1/p}` valued in `ℝ≥0∞`. -/
noncomputable def weightRootInf (M : ℕ → ℝ) : ℝ≥0∞ :=
  ⨅ p : {q : ℕ // 0 < q}, ENNReal.ofReal ((M p / M 0) ^ (((p : ℕ) : ℝ)⁻¹))

theorem weightRootInf_def (M : ℕ → ℝ) :
    weightRootInf M =
      ⨅ p : {q : ℕ // 0 < q}, ENNReal.ofReal ((M p / M 0) ^ (((p : ℕ) : ℝ)⁻¹)) := by rfl

/-- Lower asymptotic root growth `M_ι := liminf_{p → +∞} (M_p)^{1/p}` valued in `ℝ≥0∞`. -/
noncomputable def weightRootLiminf (M : ℕ → ℝ) : ℝ≥0∞ :=
  liminf (fun p : ℕ ↦ ENNReal.ofReal ((M p) ^ ((p : ℝ)⁻¹))) atTop

theorem weightRootLiminf_def (M : ℕ → ℝ) :
    weightRootLiminf M = liminf (fun p : ℕ ↦ ENNReal.ofReal ((M p) ^ ((p : ℝ)⁻¹))) atTop := by rfl

/-- Upper asymptotic root growth `M_σ := limsup_{p → +∞} (M_p)^{1/p}` valued in `ℝ≥0∞`. -/
noncomputable def weightRootLimsup (M : ℕ → ℝ) : ℝ≥0∞ :=
  limsup (fun p : ℕ ↦ ENNReal.ofReal ((M p) ^ ((p : ℝ)⁻¹))) atTop

theorem weightRootLimsup_def (M : ℕ → ℝ) :
    weightRootLimsup M = limsup (fun p : ℕ ↦ ENNReal.ofReal ((M p) ^ ((p : ℝ)⁻¹))) atTop := by rfl

/-! ### Associated functions, Young conjugate, and dual weight sequences -/

/-- Komatsu associated function `ω_M(t) = sup_{p ∈ ℕ} log (M_0 t^p / M_p)` valued in `EReal`,
using `0^0 = 1` and `ENNReal.log 0 = ⊥`. -/
noncomputable def associatedFun (M : ℕ → ℝ) (t : ℝ) : EReal :=
  ⨆ p : ℕ, ENNReal.log (ENNReal.ofReal (M 0) * ENNReal.ofReal t ^ p / ENNReal.ofReal (M p))

theorem associatedFun_def (M : ℕ → ℝ) :
    associatedFun M = fun t ↦ ⨆ p : ℕ,
      ENNReal.log (ENNReal.ofReal (M 0) * ENNReal.ofReal t ^ p / ENNReal.ofReal (M p)) := by rfl

@[simp, grind =]
theorem associatedFun_apply (M : ℕ → ℝ) (t : ℝ) :
    associatedFun M t = ⨆ p : ℕ,
      ENNReal.log (ENNReal.ofReal (M 0) * ENNReal.ofReal t ^ p / ENNReal.ofReal (M p)) := by rfl

/-- Exponentially reparametrized Young conjugate `φ*_ω(t) = sup_{s ∈ ℝ} (t s - ω(e^s))` in `EReal`.
-/
noncomputable def youngConjugate (ω : ℝ → EReal) (t : ℝ) : EReal :=
  ⨆ s : ℝ, ((t * s : ℝ) : EReal) - ω (Real.exp s)

theorem youngConjugate_def (ω : ℝ → EReal) :
    youngConjugate ω = fun t ↦ ⨆ s : ℝ, ((t * s : ℝ) : EReal) - ω (Real.exp s) := by rfl

@[simp, grind =]
theorem youngConjugate_apply (ω : ℝ → EReal) (t : ℝ) :
    youngConjugate ω t = ⨆ s : ℝ, ((t * s : ℝ) : EReal) - ω (Real.exp s) := by rfl

/-- Unnormalized trace-associated function `ω̃_M(s) = sup_{p ∈ ℕ} log (s^p / M_p)` in `EReal`. -/
noncomputable def traceAssociatedFun (M : ℕ → ℝ) (s : ℝ) : EReal :=
  ⨆ p : ℕ, ENNReal.log (ENNReal.ofReal s ^ p / ENNReal.ofReal (M p))

theorem traceAssociatedFun_def (M : ℕ → ℝ) :
    traceAssociatedFun M = fun s ↦
      ⨆ p : ℕ, ENNReal.log (ENNReal.ofReal s ^ p / ENNReal.ofReal (M p)) := by rfl

@[simp, grind =]
theorem traceAssociatedFun_apply (M : ℕ → ℝ) (s : ℝ) :
    traceAssociatedFun M s =
      ⨆ p : ℕ, ENNReal.log (ENNReal.ofReal s ^ p / ENNReal.ofReal (M p)) := by rfl

/-- Mandelbrojt associated function `ω̃̃_M(t) = sup_{p ≥ 1} log (t^p / M_p)` in `EReal`. -/
noncomputable def mandelbrojtAssociatedFun (M : ℕ → ℝ) (t : ℝ) : EReal :=
  ⨆ p : {q : ℕ // 0 < q}, ENNReal.log (ENNReal.ofReal t ^ (p : ℕ) / ENNReal.ofReal (M p))

theorem mandelbrojtAssociatedFun_def (M : ℕ → ℝ) :
    mandelbrojtAssociatedFun M = fun t ↦
      ⨆ p : {q : ℕ // 0 < q},
        ENNReal.log (ENNReal.ofReal t ^ (p : ℕ) / ENNReal.ofReal (M p)) := by rfl

@[simp, grind =]
theorem mandelbrojtAssociatedFun_apply (M : ℕ → ℝ) (t : ℝ) :
    mandelbrojtAssociatedFun M t =
      ⨆ p : {q : ℕ // 0 < q},
        ENNReal.log (ENNReal.ofReal t ^ (p : ℕ) / ENNReal.ofReal (M p)) := by rfl

/-- Associated weight sequence `M̲_p = M_0 * sup_{t > 0} (t^p / exp(ω_M(t)))`. -/
noncomputable def associatedWeightSeq (M : ℕ → ℝ) (p : ℕ) : ℝ :=
  M 0 * (⨆ t : {s : ℝ // 0 < s},
    ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (associatedFun M t)).toReal

theorem associatedWeightSeq_def (M : ℕ → ℝ) :
    associatedWeightSeq M = fun p ↦ M 0 * (⨆ t : {s : ℝ // 0 < s},
      ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (associatedFun M t)).toReal := by rfl

@[simp, grind =]
theorem associatedWeightSeq_apply (M : ℕ → ℝ) (p : ℕ) :
    associatedWeightSeq M p = M 0 * (⨆ t : {s : ℝ // 0 < s},
      ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (associatedFun M t)).toReal := by rfl

/-- Restricted associated weight sequence `M_0 * sup_{0 < t < C} (t^p / exp(ω_M(t)))` for finite
root limit `0 < C < +∞`. -/
noncomputable def restrictedAssociatedWeightSeq (M : ℕ → ℝ) (C : ℝ) (p : ℕ) : ℝ :=
  M 0 * (⨆ t : {s : ℝ // 0 < s ∧ s < C},
    ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (associatedFun M t)).toReal

theorem restrictedAssociatedWeightSeq_def (M : ℕ → ℝ) (C : ℝ) :
    restrictedAssociatedWeightSeq M C = fun p ↦ M 0 * (⨆ t : {s : ℝ // 0 < s ∧ s < C},
      ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (associatedFun M t)).toReal := by rfl

@[simp, grind =]
theorem restrictedAssociatedWeightSeq_apply (M : ℕ → ℝ) (C : ℝ) (p : ℕ) :
    restrictedAssociatedWeightSeq M C p = M 0 * (⨆ t : {s : ℝ // 0 < s ∧ s < C},
      ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (associatedFun M t)).toReal := by rfl

/-- Mandelbrojt dual weight sequence `M̲̲_p = sup_{t ≥ 1} (t^p / exp(ω̃̃_M(t)))`. -/
noncomputable def mandelbrojtWeightSeq (M : ℕ → ℝ) (p : ℕ) : ℝ :=
  (⨆ t : {s : ℝ // 1 ≤ s},
    ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (mandelbrojtAssociatedFun M t)).toReal

theorem mandelbrojtWeightSeq_def (M : ℕ → ℝ) :
    mandelbrojtWeightSeq M = fun p ↦ (⨆ t : {s : ℝ // 1 ≤ s},
      ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (mandelbrojtAssociatedFun M t)).toReal := by rfl

@[simp, grind =]
theorem mandelbrojtWeightSeq_apply (M : ℕ → ℝ) (p : ℕ) :
    mandelbrojtWeightSeq M p = (⨆ t : {s : ℝ // 1 ≤ s},
      ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (mandelbrojtAssociatedFun M t)).toReal := by rfl

/-! ### Convex real sequences, convex minorant, and unrestricted trace function -/

/-- Discrete convexity `2 a_p ≤ a_{p - 1} + a_{p + 1}` (`p ≥ 1`) of a real sequence `a : ℕ → ℝ`. -/
def IsConvexSeq (a : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, 1 ≤ p → 2 * a p ≤ a (p - 1) + a (p + 1)

theorem isConvexSeq_def (a : ℕ → ℝ) :
    IsConvexSeq a = ∀ p : ℕ, 1 ≤ p → 2 * a p ≤ a (p - 1) + a (p + 1) := by rfl

@[simp, grind =]
theorem isConvexSeq_iff {a : ℕ → ℝ} :
    IsConvexSeq a ↔ ∀ p : ℕ, 1 ≤ p → 2 * a p ≤ a (p - 1) + a (p + 1) := by rfl

/-- Piecewise-linear interpolation of `a : ℕ → ℝ` on `[0, +∞)`, extending by `a 0` for `x < 0`. -/
noncomputable def piecewiseLinearSeq (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then a 0
  else
    let n : ℕ := ⌊x⌋₊
    (1 - (x - (n : ℝ))) * a n + (x - (n : ℝ)) * a (n + 1)

theorem piecewiseLinearSeq_def (a : ℕ → ℝ) (x : ℝ) :
    piecewiseLinearSeq a x =
      if x < 0 then a 0
      else
        let n : ℕ := ⌊x⌋₊
        (1 - (x - (n : ℝ))) * a n + (x - (n : ℝ)) * a (n + 1) := by rfl

/-- Epigraph in `ℝ²` of the piecewise-linear interpolation of `(p, a_p)_{p ∈ ℕ}` over `[0, +∞)`. -/
def seqEpigraph (a : ℕ → ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 ≤ q.1 ∧ piecewiseLinearSeq a q.1 ≤ q.2}

theorem seqEpigraph_def (a : ℕ → ℝ) :
    seqEpigraph a = {q : ℝ × ℝ | 0 ≤ q.1 ∧ piecewiseLinearSeq a q.1 ≤ q.2} := by rfl

@[simp, grind =]
theorem mem_seqEpigraph_iff {a : ℕ → ℝ} {q : ℝ × ℝ} :
    q ∈ seqEpigraph a ↔ 0 ≤ q.1 ∧ piecewiseLinearSeq a q.1 ≤ q.2 := by rfl

/-- Pointwise largest real-valued convex minorant `a^c_p` among convex sequences `b ≤ a`. -/
noncomputable def convexMinorant (a : ℕ → ℝ) (p : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ b : ℕ → ℝ, IsConvexSeq b ∧ (∀ q : ℕ, b q ≤ a q) ∧ b p = x}

theorem convexMinorant_def (a : ℕ → ℝ) :
    convexMinorant a = fun p ↦
      sSup {x : ℝ | ∃ b : ℕ → ℝ, IsConvexSeq b ∧ (∀ q : ℕ, b q ≤ a q) ∧ b p = x} := by rfl

@[simp, grind =]
theorem convexMinorant_apply (a : ℕ → ℝ) (p : ℕ) :
    convexMinorant a p =
      sSup {x : ℝ | ∃ b : ℕ → ℝ, IsConvexSeq b ∧ (∀ q : ℕ, b q ≤ a q) ∧ b p = x} := by rfl

/-- Lower asymptotic slope `a_ι := liminf_{p → +∞} (a_p / p)` in `EReal`. -/
noncomputable def slopeLiminf (a : ℕ → ℝ) : EReal :=
  liminf (fun p : ℕ ↦ ((a p / (p : ℝ) : ℝ) : EReal)) atTop

theorem slopeLiminf_def (a : ℕ → ℝ) :
    slopeLiminf a = liminf (fun p : ℕ ↦ ((a p / (p : ℝ) : ℝ) : EReal)) atTop := by rfl

/-- Unrestricted trace function `A(k) = sup_{p ∈ ℕ} (p k - a_p)` on `EReal` (including `k = ⊥`). -/
noncomputable def traceFun (a : ℕ → ℝ) (k : EReal) : EReal :=
  ⨆ p : ℕ, (p : EReal) * k - (a p : EReal)

theorem traceFun_def (a : ℕ → ℝ) :
    traceFun a = fun k ↦ ⨆ p : ℕ, (p : EReal) * k - (a p : EReal) := by rfl

@[simp, grind =]
theorem traceFun_apply (a : ℕ → ℝ) (k : EReal) :
    traceFun a k = ⨆ p : ℕ, (p : EReal) * k - (a p : EReal) := by rfl

/-- Extended convex minorant `ã_p ∈ EReal` covering both `a_ι > -∞` and the degenerate `a_ι = -∞`
collapse `ã_0 = a_0`, `ã_p = -∞` (`p ≥ 1`). -/
noncomputable def extendedConvexMinorant (a : ℕ → ℝ) (p : ℕ) : EReal :=
  ⨆ k : {x : EReal // x = ⊥ ∨ (x ≠ ⊤ ∧ x < slopeLiminf a)},
    (p : EReal) * (k : EReal) - traceFun a (k : EReal)

theorem extendedConvexMinorant_def (a : ℕ → ℝ) :
    extendedConvexMinorant a = fun p : ℕ ↦
      ⨆ k : {x : EReal // x = ⊥ ∨ (x ≠ ⊤ ∧ x < slopeLiminf a)},
        (p : EReal) * (k : EReal) - traceFun a (k : EReal) := by rfl

@[simp, grind =]
theorem extendedConvexMinorant_apply (a : ℕ → ℝ) (p : ℕ) :
    extendedConvexMinorant a p =
      ⨆ k : {x : EReal // x = ⊥ ∨ (x ≠ ⊤ ∧ x < slopeLiminf a)},
        (p : EReal) * (k : EReal) - traceFun a (k : EReal) := by rfl

/-! ### Geometric regularization with respect to a regularizing function `φ` -/

/-- Upper blow-up threshold `T ∈ EReal` of `φ : ℝ → ℝ≥0∞`, equal to `sup {t ∈ ℝ : φ(t) < +∞}`. -/
noncomputable def blowupPoint (φ : ℝ → ℝ≥0∞) : EReal :=
  sSup {x : EReal | ∃ t : ℝ, φ t < ⊤ ∧ x = (t : EReal)}

theorem blowupPoint_def (φ : ℝ → ℝ≥0∞) :
    blowupPoint φ = sSup {x : EReal | ∃ t : ℝ, φ t < ⊤ ∧ x = (t : EReal)} := by rfl

/-- Regularizing function `φ : ℝ → ℝ≥0∞`: monotone, tending to `0` at `-∞`, finite and continuous
on `(-∞, T)` for some `T ∈ ℝ` or `T = +∞`, tending to `+∞` at `T⁻` (or `+∞`), and equal to `+∞`
for `t ≥ T` when `T ∈ ℝ`. -/
def IsRegularizingFun (φ : ℝ → ℝ≥0∞) : Prop :=
  Monotone φ ∧
    Tendsto φ atBot (𝓝 0) ∧
    (∃ T : EReal, T ≠ ⊥ ∧
      (∀ t : ℝ, (t : EReal) < T ↔ φ t < ⊤) ∧
      ContinuousOn (fun t : ℝ ↦ (φ t).toReal) {t : ℝ | (t : EReal) < T} ∧
      ((T = ⊤ ∧ Tendsto φ atTop (𝓝 ⊤)) ∨
        ∃ T₀ : ℝ, T = (T₀ : EReal) ∧ Tendsto φ (𝓝[<] T₀) (𝓝 ⊤)))

theorem isRegularizingFun_def (φ : ℝ → ℝ≥0∞) :
    IsRegularizingFun φ =
      (Monotone φ ∧
        Tendsto φ atBot (𝓝 0) ∧
        (∃ T : EReal, T ≠ ⊥ ∧
          (∀ t : ℝ, (t : EReal) < T ↔ φ t < ⊤) ∧
          ContinuousOn (fun t : ℝ ↦ (φ t).toReal) {t : ℝ | (t : EReal) < T} ∧
          ((T = ⊤ ∧ Tendsto φ atTop (𝓝 ⊤)) ∨
            ∃ T₀ : ℝ, T = (T₀ : EReal) ∧ Tendsto φ (𝓝[<] T₀) (𝓝 ⊤)))) := by rfl

@[simp, grind =]
theorem isRegularizingFun_iff {φ : ℝ → ℝ≥0∞} :
    IsRegularizingFun φ ↔
      Monotone φ ∧
        Tendsto φ atBot (𝓝 0) ∧
        (∃ T : EReal, T ≠ ⊥ ∧
          (∀ t : ℝ, (t : EReal) < T ↔ φ t < ⊤) ∧
          ContinuousOn (fun t : ℝ ↦ (φ t).toReal) {t : ℝ | (t : EReal) < T} ∧
          ((T = ⊤ ∧ Tendsto φ atTop (𝓝 ⊤)) ∨
            ∃ T₀ : ℝ, T = (T₀ : EReal) ∧ Tendsto φ (𝓝[<] T₀) (𝓝 ⊤))) := by rfl

/-- Natural interval of definition `J^φ ⊆ ℝ` for a sequence `a` and kernel `φ` (either a
regularizing function `φ` or `φ = ⊤`). -/
def regularizingDomain (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) : Set ℝ :=
  {t : ℝ | φ t < ⊤ ∨ (φ = ⊤ ∧ (t : EReal) < slopeLiminf a)}

theorem regularizingDomain_def (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) :
    regularizingDomain a φ =
      {t : ℝ | φ t < ⊤ ∨ (φ = ⊤ ∧ (t : EReal) < slopeLiminf a)} := by rfl

@[simp, grind =]
theorem mem_regularizingDomain_iff {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {t : ℝ} :
    t ∈ regularizingDomain a φ ↔ φ t < ⊤ ∨ (φ = ⊤ ∧ (t : EReal) < slopeLiminf a) := by rfl

/-- Right-half-plane vertical stripe `B_t = {(x, y) ∈ ℝ² : 0 ≤ x ≤ φ(t)}`. -/
def stripeSet (φ : ℝ → ℝ≥0∞) (t : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 ≤ q.1 ∧ ENNReal.ofReal q.1 ≤ φ t}

theorem stripeSet_def (φ : ℝ → ℝ≥0∞) (t : ℝ) :
    stripeSet φ t = {q : ℝ × ℝ | 0 ≤ q.1 ∧ ENNReal.ofReal q.1 ≤ φ t} := by rfl

@[simp, grind =]
theorem mem_stripeSet_iff {φ : ℝ → ℝ≥0∞} {t : ℝ} {q : ℝ × ℝ} :
    q ∈ stripeSet φ t ↔ 0 ≤ q.1 ∧ ENNReal.ofReal q.1 ≤ φ t := by rfl

/-- Vertical-axis intercept `d_t = inf_{0 ≤ p ≤ φ(t)} (a_p - p t)` of the supporting line of
slope `t` inside `B_t`. -/
noncomputable def supportingIntercept (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (t : ℝ) : ℝ :=
  ⨅ p : {q : ℕ // (q : ℝ≥0∞) ≤ φ t}, (a p - (p : ℝ) * t)

theorem supportingIntercept_def (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) :
    supportingIntercept a φ = fun t ↦
      ⨅ p : {q : ℕ // (q : ℝ≥0∞) ≤ φ t}, (a p - (p : ℝ) * t) := by rfl

@[simp, grind =]
theorem supportingIntercept_apply (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (t : ℝ) :
    supportingIntercept a φ t =
      ⨅ p : {q : ℕ // (q : ℝ≥0∞) ≤ φ t}, (a p - (p : ℝ) * t) := by rfl

/-- Supporting line segment `D_t = B_t ∩ {(x, y) : y = t x + d_t}` of slope `t`. -/
def supportingSegment (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (t : ℝ) : Set (ℝ × ℝ) :=
  stripeSet φ t ∩ {q : ℝ × ℝ | q.2 = t * q.1 + supportingIntercept a φ t}

theorem supportingSegment_def (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (t : ℝ) :
    supportingSegment a φ t =
      stripeSet φ t ∩ {q : ℝ × ℝ | q.2 = t * q.1 + supportingIntercept a φ t} := by rfl

@[simp, grind =]
theorem mem_supportingSegment_iff {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {t : ℝ} {q : ℝ × ℝ} :
    q ∈ supportingSegment a φ t ↔
      q ∈ stripeSet φ t ∧ q.2 = t * q.1 + supportingIntercept a φ t := by rfl

/-- An index `p ∈ ℕ` is a principal index if `p = 0` (via `D_{-∞}`) or `S_p = (p, a_p) ∈ D_t` for
some `t ∈ J^φ`. -/
def IsPrincipalIndex (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (p : ℕ) : Prop :=
  p = 0 ∨ ∃ t ∈ regularizingDomain a φ, ((p : ℝ), a p) ∈ supportingSegment a φ t

theorem isPrincipalIndex_def (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (p : ℕ) :
    IsPrincipalIndex a φ p =
      (p = 0 ∨ ∃ t ∈ regularizingDomain a φ, ((p : ℝ), a p) ∈ supportingSegment a φ t) := by rfl

@[simp, grind =]
theorem isPrincipalIndex_iff {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {p : ℕ} :
    IsPrincipalIndex a φ p ↔
      p = 0 ∨ ∃ t ∈ regularizingDomain a φ, ((p : ℝ), a p) ∈ supportingSegment a φ t := by rfl

/-- Interval `I(p) = {t ∈ J^φ : S_p ∈ D_t}` of admissible slopes at which `D_t` touches `S_p`. -/
def slopeInterval (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (p : ℕ) : Set ℝ :=
  {t ∈ regularizingDomain a φ | ((p : ℝ), a p) ∈ supportingSegment a φ t}

theorem slopeInterval_def (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (p : ℕ) :
    slopeInterval a φ p =
      {t ∈ regularizingDomain a φ | ((p : ℝ), a p) ∈ supportingSegment a φ t} := by rfl

@[simp, grind =]
theorem mem_slopeInterval_iff {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {p : ℕ} {t : ℝ} :
    t ∈ slopeInterval a φ p ↔
      t ∈ regularizingDomain a φ ∧ ((p : ℝ), a p) ∈ supportingSegment a φ t := by rfl

/-- Greatest principal index strictly smaller than `p` (defaults to `0` when `p = 0`). -/
noncomputable def prevPrincipalIndex (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (p : ℕ) : ℕ :=
  sSup {q : ℕ | q < p ∧ IsPrincipalIndex a φ q}

theorem prevPrincipalIndex_def (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (p : ℕ) :
    prevPrincipalIndex a φ p = sSup {q : ℕ | q < p ∧ IsPrincipalIndex a φ q} := by rfl

/-- Greatest principal index less than or equal to `p`. -/
noncomputable def floorPrincipalIndex (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (p : ℕ) : ℕ :=
  sSup {q : ℕ | q ≤ p ∧ IsPrincipalIndex a φ q}

theorem floorPrincipalIndex_def (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (p : ℕ) :
    floorPrincipalIndex a φ p = sSup {q : ℕ | q ≤ p ∧ IsPrincipalIndex a φ q} := by rfl

/-- An index `p ∈ ℕ` is an index of discontinuity if `p > 0` is a principal index whose entry
slope `t = inf I(p)` does not belong to the preceding principal interval `I(p_prev)`. -/
def IsDiscontinuityIndex (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (p : ℕ) : Prop :=
  IsPrincipalIndex a φ p ∧ 0 < p ∧
    sInf (slopeInterval a φ p) ∉ slopeInterval a φ (prevPrincipalIndex a φ p)

theorem isDiscontinuityIndex_def (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (p : ℕ) :
    IsDiscontinuityIndex a φ p =
      (IsPrincipalIndex a φ p ∧ 0 < p ∧
        sInf (slopeInterval a φ p) ∉ slopeInterval a φ (prevPrincipalIndex a φ p)) := by rfl

@[simp, grind =]
theorem isDiscontinuityIndex_iff {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {p : ℕ} :
    IsDiscontinuityIndex a φ p ↔
      IsPrincipalIndex a φ p ∧ 0 < p ∧
        sInf (slopeInterval a φ p) ∉ slopeInterval a φ (prevPrincipalIndex a φ p) := by rfl

/-- Right-endpoint slope `τ_q = sup I(q)` of the line segment `L_i` emanating from a principal
point `S_q`. -/
noncomputable def principalSlope (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (q : ℕ) : ℝ :=
  sSup (slopeInterval a φ q)

theorem principalSlope_def (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) :
    principalSlope a φ = fun q ↦ sSup (slopeInterval a φ q) := by rfl

@[simp, grind =]
theorem principalSlope_apply (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (q : ℕ) :
    principalSlope a φ q = sSup (slopeInterval a φ q) := by rfl

/-- Union `𝓛 = ⋃_i L_i ⊆ ℝ²` of the regularizing line segments over `[0, +∞)`. -/
def regularizedLineSet (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | 0 ≤ z.1 ∧ ∃ q : ℕ, IsPrincipalIndex a φ q ∧ (q : ℝ) ≤ z.1 ∧
    (∀ r : ℕ, q < r → IsPrincipalIndex a φ r → z.1 < (r : ℝ)) ∧
    z.2 = principalSlope a φ q * (z.1 - (q : ℝ)) + a q}

theorem regularizedLineSet_def (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) :
    regularizedLineSet a φ =
      {z : ℝ × ℝ | 0 ≤ z.1 ∧ ∃ q : ℕ, IsPrincipalIndex a φ q ∧ (q : ℝ) ≤ z.1 ∧
        (∀ r : ℕ, q < r → IsPrincipalIndex a φ r → z.1 < (r : ℝ)) ∧
        z.2 = principalSlope a φ q * (z.1 - (q : ℝ)) + a q} := by rfl

@[simp, grind =]
theorem mem_regularizedLineSet_iff {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {z : ℝ × ℝ} :
    z ∈ regularizedLineSet a φ ↔
      0 ≤ z.1 ∧ ∃ q : ℕ, IsPrincipalIndex a φ q ∧ (q : ℝ) ≤ z.1 ∧
        (∀ r : ℕ, q < r → IsPrincipalIndex a φ r → z.1 < (r : ℝ)) ∧
        z.2 = principalSlope a φ q * (z.1 - (q : ℝ)) + a q := by rfl

/-- Piecewise-affine vertical projection function on `[0, +∞)` whose graph over `Set.Ici 0`
is `regularizedLineSet a φ`. -/
noncomputable def regularizedLineFun (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (x : ℝ) : ℝ :=
  let q := floorPrincipalIndex a φ ⌊x⌋₊
  principalSlope a φ q * (x - (q : ℝ)) + a q

theorem regularizedLineFun_def (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) :
    regularizedLineFun a φ = fun x ↦
      let q := floorPrincipalIndex a φ ⌊x⌋₊
      principalSlope a φ q * (x - (q : ℝ)) + a q := by rfl

@[simp, grind =]
theorem regularizedLineFun_apply (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (x : ℝ) :
    regularizedLineFun a φ x =
      principalSlope a φ (floorPrincipalIndex a φ ⌊x⌋₊) *
        (x - (floorPrincipalIndex a φ ⌊x⌋₊ : ℝ)) + a (floorPrincipalIndex a φ ⌊x⌋₊) := by rfl

/-- Real-valued regularized sequence `a^φ_p` for sequences and kernels with nonempty domain
`regularizingDomain a φ`, defined by vertical projection of `S_p = (p, a_p)` onto the segment of
`𝓛` starting at `q = floorPrincipalIndex a φ p`; see `extendedRegularizedSeq` for the general
`EReal`-valued version covering `regularizingDomain a φ = ∅`. -/
noncomputable def regularizedSeq (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (p : ℕ) : ℝ :=
  let q := floorPrincipalIndex a φ p
  principalSlope a φ q * ((p : ℝ) - (q : ℝ)) + a q

theorem regularizedSeq_def (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) :
    regularizedSeq a φ = fun p ↦
      let q := floorPrincipalIndex a φ p
      principalSlope a φ q * ((p : ℝ) - (q : ℝ)) + a q := by rfl

@[simp, grind =]
theorem regularizedSeq_apply (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (p : ℕ) :
    regularizedSeq a φ p =
      principalSlope a φ (floorPrincipalIndex a φ p) *
        ((p : ℝ) - (floorPrincipalIndex a φ p : ℝ)) + a (floorPrincipalIndex a φ p) := by rfl

/-- Extended regularized sequence `a^φ : ℕ → EReal`, coinciding with `regularizedSeq a φ` when
`(regularizingDomain a φ).Nonempty` and assigning `a 0` at `0` and `⊥` at `p ≥ 1` when
`regularizingDomain a φ = ∅`. -/
noncomputable def extendedRegularizedSeq (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (p : ℕ) : EReal := by
  classical
  exact if (regularizingDomain a φ).Nonempty then (regularizedSeq a φ p : EReal)
  else if p = 0 then (a 0 : EReal) else ⊥

theorem extendedRegularizedSeq_of_nonempty {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hne : (regularizingDomain a φ).Nonempty) (p : ℕ) :
    extendedRegularizedSeq a φ p = (regularizedSeq a φ p : EReal) := by
  classical
  simp [extendedRegularizedSeq, hne]

theorem extendedRegularizedSeq_of_not_nonempty {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hemp : ¬ (regularizingDomain a φ).Nonempty) (p : ℕ) :
    extendedRegularizedSeq a φ p = if p = 0 then (a 0 : EReal) else ⊥ := by
  classical
  simp [extendedRegularizedSeq, hemp]

theorem extendedRegularizedSeq_zero_of_not_nonempty {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hemp : ¬ (regularizingDomain a φ).Nonempty) :
    extendedRegularizedSeq a φ 0 = (a 0 : EReal) := by
  simp [extendedRegularizedSeq_of_not_nonempty hemp]

theorem extendedRegularizedSeq_of_not_nonempty_of_pos {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞}
    (hemp : ¬ (regularizingDomain a φ).Nonempty) {p : ℕ} (hp : 0 < p) :
    extendedRegularizedSeq a φ p = ⊥ := by
  simp [extendedRegularizedSeq_of_not_nonempty hemp, hp.ne']

/-- Counting function `m^φ(t) = sup {p ∈ ℕ : S_p ∈ D_t}` for `t ∈ J^φ`. -/
noncomputable def regularizingCount (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (t : ℝ) : ℕ :=
  sSup {p : ℕ | ((p : ℝ), a p) ∈ supportingSegment a φ t}

theorem regularizingCount_def (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) :
    regularizingCount a φ = fun t ↦ sSup {p : ℕ | ((p : ℝ), a p) ∈ supportingSegment a φ t} := by
  rfl

@[simp, grind =]
theorem regularizingCount_apply (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (t : ℝ) :
    regularizingCount a φ t = sSup {p : ℕ | ((p : ℝ), a p) ∈ supportingSegment a φ t} := by rfl

/-- Extended counting function `m^φ : EReal → ℕ` taking `0` at `⊥` (and `⊤`) and agreeing with
`regularizingCount a φ` on finite real slopes `t ∈ regularizingDomain a φ`. -/
noncomputable def extendedRegularizingCount (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (k : EReal) : ℕ :=
  if k = ⊥ then 0 else if k = ⊤ then 0 else regularizingCount a φ k.toReal

theorem extendedRegularizingCount_def (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) :
    extendedRegularizingCount a φ = fun k ↦
      if k = ⊥ then 0 else if k = ⊤ then 0 else regularizingCount a φ k.toReal := by rfl

@[simp, grind =]
theorem extendedRegularizingCount_apply (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (k : EReal) :
    extendedRegularizingCount a φ k =
      if k = ⊥ then 0 else if k = ⊤ then 0 else regularizingCount a φ k.toReal := by rfl

/-- Trace function `A^φ(t) = -d_t` on `J^φ`, where `(0, -A^φ(t))` is the unique intersection point
of `D_t` with the vertical axis `{x = 0}`. -/
noncomputable def regularizingTrace (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (t : ℝ) : ℝ :=
  -supportingIntercept a φ t

theorem regularizingTrace_def (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) :
    regularizingTrace a φ = fun t ↦ -supportingIntercept a φ t := by rfl

@[simp, grind =]
theorem regularizingTrace_apply (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (t : ℝ) :
    regularizingTrace a φ t = -supportingIntercept a φ t := by rfl

/-- Extended trace function `A^φ : EReal → EReal` taking `-a 0` at `⊥`, `regularizingTrace a φ t`
on `t ∈ regularizingDomain a φ`, and `⊤` on `(regularizingDomain a φ)ᶜ` and at `⊤`. -/
noncomputable def extendedRegularizingTrace (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) (k : EReal) : EReal := by
  classical
  exact if k = ⊥ then (-a 0 : EReal)
  else if k = ⊤ then ⊤
  else if k.toReal ∈ regularizingDomain a φ then (regularizingTrace a φ k.toReal : EReal)
  else ⊤

@[simp]
theorem extendedRegularizingTrace_bot (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) :
    extendedRegularizingTrace a φ ⊥ = (-a 0 : EReal) := by
  classical
  simp [extendedRegularizingTrace]

@[simp]
theorem extendedRegularizingTrace_top (a : ℕ → ℝ) (φ : ℝ → ℝ≥0∞) :
    extendedRegularizingTrace a φ ⊤ = ⊤ := by
  classical
  simp [extendedRegularizingTrace]

theorem extendedRegularizingTrace_coe_of_mem {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {t : ℝ}
    (ht : t ∈ regularizingDomain a φ) :
    extendedRegularizingTrace a φ (t : EReal) = (regularizingTrace a φ t : EReal) := by
  classical
  simp [extendedRegularizingTrace, EReal.coe_ne_bot, EReal.coe_ne_top, ht]

theorem extendedRegularizingTrace_coe_of_not_mem {a : ℕ → ℝ} {φ : ℝ → ℝ≥0∞} {t : ℝ}
    (ht : t ∉ regularizingDomain a φ) :
    extendedRegularizingTrace a φ (t : EReal) = ⊤ := by
  classical
  simp [extendedRegularizingTrace, EReal.coe_ne_bot, EReal.coe_ne_top, ht]

/-- Extended trace function associated to an `EReal`-valued sequence `b : ℕ → EReal`: equals
`-b 0` at `k = ⊥`, `⨆ p : {q : ℕ // (q : ℝ≥0∞) ≤ φ t}, p * t - b p` at real slopes `k = (t : ℝ)`,
and `⊤` at `k = ⊤`. -/
noncomputable def extendedTraceOfSeq (b : ℕ → EReal) (φ : ℝ → ℝ≥0∞) (k : EReal) : EReal :=
  if k = ⊥ then -b 0
  else if k = ⊤ then ⊤
  else ⨆ p : {q : ℕ // (q : ℝ≥0∞) ≤ φ k.toReal}, (p : EReal) * k - b p

theorem extendedTraceOfSeq_def (b : ℕ → EReal) (φ : ℝ → ℝ≥0∞) :
    extendedTraceOfSeq b φ = fun k ↦
      if k = ⊥ then -b 0
      else if k = ⊤ then ⊤
      else ⨆ p : {q : ℕ // (q : ℝ≥0∞) ≤ φ k.toReal}, (p : EReal) * k - b p := by rfl

@[simp, grind =]
theorem extendedTraceOfSeq_apply (b : ℕ → EReal) (φ : ℝ → ℝ≥0∞) (k : EReal) :
    extendedTraceOfSeq b φ k =
      if k = ⊥ then -b 0
      else if k = ⊤ then ⊤
      else ⨆ p : {q : ℕ // (q : ℝ≥0∞) ≤ φ k.toReal}, (p : EReal) * k - b p := by rfl

end

end Papers.arxiv_2307_07902
