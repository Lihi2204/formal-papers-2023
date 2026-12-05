module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edoardo Mainini and Danilo Percivale,
   "Newton's second law as limit of variational problems", arXiv:2304.15007,
   https://arxiv.org/abs/2304.15007v1, Advances in Continuous and Discrete Models (2023), 20:2023,
   doi:10.1186/s13662-023-03766-4.
   Original paper copyright (c) 2023 Edoardo Mainini and Danilo Percivale, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.ExpWeightMeasure
public import PaperLib.Analysis.Sobolev.HalfLineW21.Basic
public import PaperLib.Analysis.Sobolev.HalfLineW21.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Exponentially Weighted Half-Line Sobolev Space $\mathcal{A}$ and Coercivity Estimates

This module specializes the half-line exponentially weighted measure
(`MeasureTheory.halfLineExpMeasure`) and $W^{2,1}_{\mathrm{loc}}((0, \infty); \mathbb{R}^N)$
infrastructure to `EuclideanSpace ℝ (Fin N)`,
defines the admissible spaces $\mathcal{A}$ (`IsAdmissible`) and $\mathcal{A}_a$ (`IsAdmissibleAt`),
establishes $W^{2,2}_{\mathrm{loc}}$ regularity (`IsAdmissible.memLp_secondDeriv_Ioo`), and proves
Lemma 2.1 (, `\eqref{thefirst}`, `\eqref{thesecond}`) of Mainini–Percivale under
standard Lean axioms.

## Source correspondence

* `main.tex` (, `\eqref{thefirst}`,
  `\eqref{thesecond}`, lines 387–389, 483–516).
-/

public section
noncomputable section
open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Topology
namespace Papers.arxiv_2304_15007

/-! ### Exponentially weighted Lebesgue measure on `(0, ∞)` -/

section ExpWeightMeasure

/-- The exponentially weighted measure `e^{-a t} dt` on `(0, ∞)`. -/
abbrev expWeightMeasure (a : ℝ) : Measure ℝ := halfLineExpMeasure a

/-- Definitional expansion of `expWeightMeasure`. -/
theorem expWeightMeasure_def (a : ℝ) :
    expWeightMeasure a =
      (volume.restrict (Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (Real.exp (-a * t))) :=
  halfLineExpMeasure_def a

/-- For `a > 0`, `expWeightMeasure a` is a finite measure on `ℝ`. -/
theorem isFiniteMeasure_expWeightMeasure {a : ℝ} (ha : 0 < a) :
    IsFiniteMeasure (expWeightMeasure a) := isFiniteMeasure_halfLineExpMeasure ha

/-- Total mass of `expWeightMeasure a` for `a > 0`. -/
theorem expWeightMeasure_univ {a : ℝ} (ha : 0 < a) :
    expWeightMeasure a univ = ENNReal.ofReal a⁻¹ := halfLineExpMeasure_univ ha

/-- Bochner integrability with respect to `expWeightMeasure a`. -/
theorem integrable_expWeightMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) {g : ℝ → E} :
    Integrable g (expWeightMeasure a) ↔
      IntegrableOn (fun t ↦ Real.exp (-a * t) • g t) (Ioi 0) volume :=
  integrable_halfLineExpMeasure_iff a

/-- Bochner integral against `expWeightMeasure a`. -/
theorem integral_expWeightMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (g : ℝ → E) :
    ∫ t, g t ∂expWeightMeasure a = ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) • g t :=
  integral_halfLineExpMeasure_eq a g

/-- Almost everywhere equality with respect to `expWeightMeasure a`. -/
theorem ae_expWeightMeasure_iff {a : ℝ} {p : ℝ → Prop} :
    (∀ᵐ t ∂expWeightMeasure a, p t) ↔ ∀ᵐ t ∂volume.restrict (Ioi 0), p t :=
  ae_halfLineExpMeasure_iff

/-- `AEStronglyMeasurable` equivalence for `expWeightMeasure a`. -/
theorem aestronglyMeasurable_expWeightMeasure_iff {E : Type*} [TopologicalSpace E]
    (a : ℝ) {g : ℝ → E} :
    AEStronglyMeasurable g (expWeightMeasure a) ↔
      AEStronglyMeasurable g (volume.restrict (Ioi 0)) :=
  aestronglyMeasurable_halfLineExpMeasure_iff a

/-- `MemLp g 2 (expWeightMeasure a)` in terms of weighted `L²(0, ∞)`. -/
theorem memLp_two_expWeightMeasure_iff_memLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a : ℝ) {g : ℝ → E} :
    MemLp g 2 (expWeightMeasure a) ↔
      MemLp (fun t ↦ Real.exp (-a * t / 2) • g t) 2 (volume.restrict (Ioi 0)) :=
  memLp_two_halfLineExpMeasure_iff_memLp a

/-- `MemLp g 2 (expWeightMeasure a)` in terms of `IntegrableOn` for `AEStronglyMeasurable g`. -/
theorem memLp_two_expWeightMeasure_iff {E : Type*} [NormedAddCommGroup E]
    (a : ℝ) {g : ℝ → E} (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0))) :
    MemLp g 2 (expWeightMeasure a) ↔
      IntegrableOn (fun t ↦ ‖g t‖ ^ 2 * Real.exp (-a * t)) (Ioi 0) volume :=
  memLp_two_halfLineExpMeasure_iff a hg

/-- Any function in `L²(expWeightMeasure a)` is locally integrable on `(0, T)` for any `T : ℝ`. -/
theorem memLp_expWeightMeasure_imp_integrableOn_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℝ} {g : ℝ → E} (hg : MemLp g 2 (expWeightMeasure a))
    (T : ℝ) : IntegrableOn g (Ioo 0 T) volume :=
  memLp_halfLineExpMeasure_imp_integrableOn_Ioo hg T

/-- Scaling `t ↦ b * t` (`b > 0`) in `L²(expWeightMeasure a)`. -/
theorem memLp_two_expWeightMeasure_scale_iff {E : Type*} [NormedAddCommGroup E]
    (g : ℝ → E) {a b : ℝ} (hb : 0 < b) :
    MemLp (fun t ↦ g (b * t)) 2 (expWeightMeasure (a * b)) ↔ MemLp g 2 (expWeightMeasure a) :=
  memLp_two_halfLineExpMeasure_scale_iff g hb

end ExpWeightMeasure

/-! ### Half-line second-order local Sobolev space `W^{2,1}_{loc}(ℝ^+; ℝ^N)` -/

section W21Loc

variable {N : ℕ}

/-- Weak second-order Sobolev derivatives on `(0, ∞)` with `u'' ∈ L¹((0, T))` for all `T > 0`. -/
abbrev HasW21LocDeriv (u u' u'' : ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  HasHalfLineW21LocDeriv u u' u''

/-- Definitional characterization of `HasW21LocDeriv`. -/
theorem hasW21LocDeriv_iff (u u' u'' : ℝ → EuclideanSpace ℝ (Fin N)) :
    HasW21LocDeriv u u' u'' ↔
      TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ u u' 1 ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ u' u'' 1 ∧
        ∀ T : ℝ, 0 < T → IntegrableOn u'' (Ioo 0 T) volume :=
  hasHalfLineW21LocDeriv_iff u u' u''

/-- First weak derivative relation in `HasW21LocDeriv`. -/
theorem HasW21LocDeriv.first_weak {u u' u'' : ℝ → EuclideanSpace ℝ (Fin N)}
    (h : HasW21LocDeriv u u' u'') :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ u u' 1 :=
  HasHalfLineW21LocDeriv.first_weak h

/-- Second weak derivative relation in `HasW21LocDeriv`. -/
theorem HasW21LocDeriv.second_weak {u u' u'' : ℝ → EuclideanSpace ℝ (Fin N)}
    (h : HasW21LocDeriv u u' u'') :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ u' u'' 1 :=
  HasHalfLineW21LocDeriv.second_weak h

/-- Local integrability up to `0` of the second weak derivative. -/
theorem HasW21LocDeriv.integrableOn_Ioo {u u' u'' : ℝ → EuclideanSpace ℝ (Fin N)}
    (h : HasW21LocDeriv u u' u'') {T : ℝ} (hT : 0 < T) :
    IntegrableOn u'' (Ioo 0 T) volume := HasHalfLineW21LocDeriv.integrableOn_Ioo h hT

/-- `IsW21Loc u` means `u ∈ W^{2,1}_{loc}([0, ∞); ℝ^N)`. -/
abbrev IsW21Loc (u : ℝ → EuclideanSpace ℝ (Fin N)) : Prop := IsHalfLineW21Loc u

/-- Characterization of `IsW21Loc u`. -/
theorem isW21Loc_iff (u : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsW21Loc u ↔ ∃ u' u'', HasW21LocDeriv u u' u'' := isHalfLineW21Loc_iff u

/-- Constructor for `IsW21Loc` from explicit `HasW21LocDeriv`. -/
theorem HasW21LocDeriv.isW21Loc {u u' u'' : ℝ → EuclideanSpace ℝ (Fin N)}
    (h : HasW21LocDeriv u u' u'') : IsW21Loc u := HasHalfLineW21LocDeriv.isHalfLineW21Loc h

/-- Canonical weak first derivative of `u ∈ W^{2,1}_{loc}`. -/
abbrev w21FirstDeriv (u : ℝ → EuclideanSpace ℝ (Fin N)) : ℝ → EuclideanSpace ℝ (Fin N) :=
  halfLineW21FirstDeriv u

/-- Canonical weak second derivative of `u ∈ W^{2,1}_{loc}`. -/
abbrev w21SecondDeriv (u : ℝ → EuclideanSpace ℝ (Fin N)) : ℝ → EuclideanSpace ℝ (Fin N) :=
  halfLineW21SecondDeriv u

/-- `w21FirstDeriv u` and `w21SecondDeriv u` witness `HasW21LocDeriv`. -/
theorem IsW21Loc.hasW21LocDeriv {u : ℝ → EuclideanSpace ℝ (Fin N)} (h : IsW21Loc u) :
    HasW21LocDeriv u (w21FirstDeriv u) (w21SecondDeriv u) :=
  IsHalfLineW21Loc.hasHalfLineW21LocDeriv h

/-- Any candidate weak first derivative agrees a.e. on `(0, ∞)` with `w21FirstDeriv u`. -/
theorem HasW21LocDeriv.ae_eq_w21FirstDeriv {u u' u'' : ℝ → EuclideanSpace ℝ (Fin N)}
    (h : HasW21LocDeriv u u' u'') : u' =ᵐ[volume.restrict (Ioi 0)] w21FirstDeriv u :=
  HasHalfLineW21LocDeriv.ae_eq_halfLineW21FirstDeriv h

/-- Any candidate weak second derivative agrees a.e. on `(0, ∞)` with `w21SecondDeriv u`. -/
theorem HasW21LocDeriv.ae_eq_w21SecondDeriv {u u' u'' : ℝ → EuclideanSpace ℝ (Fin N)}
    (h : HasW21LocDeriv u u' u'') : u'' =ᵐ[volume.restrict (Ioi 0)] w21SecondDeriv u :=
  HasHalfLineW21LocDeriv.ae_eq_halfLineW21SecondDeriv h

/-- Replacing `u` by an a.e.-equal function on `(0, ∞)` preserves `HasW21LocDeriv`. -/
theorem HasW21LocDeriv.congr_ae {u₁ u₂ u' u'' : ℝ → EuclideanSpace ℝ (Fin N)}
    (h : HasW21LocDeriv u₁ u' u'') (hae : u₁ =ᵐ[volume.restrict (Ioi 0)] u₂) :
    HasW21LocDeriv u₂ u' u'' := HasHalfLineW21LocDeriv.congr_ae h hae

/-- Replacing `u` by an a.e.-equal function on `(0, ∞)` preserves `IsW21Loc`. -/
theorem IsW21Loc.congr_ae {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin N)} (h : IsW21Loc u₁)
    (hae : u₁ =ᵐ[volume.restrict (Ioi 0)] u₂) : IsW21Loc u₂ :=
  IsHalfLineW21Loc.congr_ae h hae

/-- `w21SecondDeriv u` is `AEStronglyMeasurable` on `(0, ∞)` whenever `IsW21Loc u`. -/
theorem IsW21Loc.aestronglyMeasurable_secondDeriv {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (h : IsW21Loc u) : AEStronglyMeasurable (w21SecondDeriv u) (volume.restrict (Ioi 0)) :=
  IsHalfLineW21Loc.aestronglyMeasurable_secondDeriv h

/-- Right-hand trace `u'(0)` of `u ∈ W^{2,1}_{loc}`. -/
abbrev w21DerivTraceZero (u : ℝ → EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  halfLineW21DerivTraceZero u

/-- Canonical continuous representative of `u'` on `[0, ∞)`. -/
abbrev w21FirstDerivRep (u : ℝ → EuclideanSpace ℝ (Fin N)) : ℝ → EuclideanSpace ℝ (Fin N) :=
  halfLineW21FirstDerivRep u

/-- On `(0, ∞)`, `w21FirstDeriv u` agrees a.e. with `w21FirstDerivRep u`. -/
theorem w21FirstDeriv_ae_eq_rep {u : ℝ → EuclideanSpace ℝ (Fin N)} (h : IsW21Loc u) :
    w21FirstDeriv u =ᵐ[volume.restrict (Ioi 0)] w21FirstDerivRep u :=
  halfLineW21FirstDeriv_ae_eq_rep h

/-- `w21FirstDerivRep u` is continuous on `[0, ∞)`. -/
theorem continuousOn_w21FirstDerivRep {u : ℝ → EuclideanSpace ℝ (Fin N)} (h : IsW21Loc u) :
    ContinuousOn (w21FirstDerivRep u) (Ici 0) := continuousOn_halfLineW21FirstDerivRep h

/-- `w21FirstDerivRep u` is absolutely continuous on `[0, T]` for `T ≥ 0`. -/
theorem absolutelyContinuousOnInterval_w21FirstDerivRep {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (h : IsW21Loc u) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (w21FirstDerivRep u) 0 T :=
  absolutelyContinuousOnInterval_halfLineW21FirstDerivRep h hT

/-- `w21FirstDerivRep u` has derivative `w21SecondDeriv u` a.e. on `[0, T]` for `T ≥ 0`. -/
theorem ae_hasDerivAt_w21FirstDerivRep {u : ℝ → EuclideanSpace ℝ (Fin N)} (h : IsW21Loc u)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt (w21FirstDerivRep u) (w21SecondDeriv u t) t :=
  ae_hasDerivAt_halfLineW21FirstDerivRep h hT

/-- At `t = 0`, `w21FirstDerivRep u 0 = w21DerivTraceZero u`. -/
theorem w21FirstDerivRep_zero (u : ℝ → EuclideanSpace ℝ (Fin N)) :
    w21FirstDerivRep u 0 = w21DerivTraceZero u := halfLineW21FirstDerivRep_zero u

/-- Any continuous `v` on `[0, ∞)` agreeing a.e. with `w21FirstDeriv u` equals
`w21FirstDerivRep u`. -/
theorem eqOn_w21FirstDerivRep_of_continuousOn {u v : ℝ → EuclideanSpace ℝ (Fin N)}
    (h : IsW21Loc u) (hv : ContinuousOn v (Ici 0))
    (hae : v =ᵐ[volume.restrict (Ioi 0)] w21FirstDeriv u) :
    EqOn v (w21FirstDerivRep u) (Ici 0) :=
  eqOn_halfLineW21FirstDerivRep_of_continuousOn h hv hae

/-- Right-hand trace `u(0)` of `u ∈ W^{2,1}_{loc}`. -/
abbrev w21TraceZero (u : ℝ → EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  halfLineW21TraceZero u

/-- Canonical `C¹([0, ∞))` representative of `u ∈ W^{2,1}_{loc}`. -/
abbrev w21Rep (u : ℝ → EuclideanSpace ℝ (Fin N)) : ℝ → EuclideanSpace ℝ (Fin N) :=
  halfLineW21Rep u

/-- At `t = 0`, `w21Rep u 0 = w21TraceZero u`. -/
theorem w21Rep_zero (u : ℝ → EuclideanSpace ℝ (Fin N)) :
    w21Rep u 0 = w21TraceZero u := halfLineW21Rep_zero u

/-- On `(0, ∞)`, `u` agrees a.e. with `w21Rep u`. -/
theorem ae_eq_w21Rep {u : ℝ → EuclideanSpace ℝ (Fin N)} (h : IsW21Loc u) :
    u =ᵐ[volume.restrict (Ioi 0)] w21Rep u := ae_eq_halfLineW21Rep h

/-- Any continuous `v` on `[0, ∞)` agreeing a.e. with `u` equals `w21Rep u`. -/
theorem eqOn_w21Rep_of_continuousOn {u v : ℝ → EuclideanSpace ℝ (Fin N)} (h : IsW21Loc u)
    (hv : ContinuousOn v (Ici 0)) (hae : v =ᵐ[volume.restrict (Ioi 0)] u) :
    EqOn v (w21Rep u) (Ici 0) := eqOn_halfLineW21Rep_of_continuousOn h hv hae

/-- `w21Rep u` is within-differentiable on `[0, ∞)` with derivative `w21FirstDerivRep u`. -/
theorem hasDerivWithinAt_w21Rep {u : ℝ → EuclideanSpace ℝ (Fin N)} (h : IsW21Loc u) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt (w21Rep u) (w21FirstDerivRep u t) (Ici 0) t :=
  hasDerivWithinAt_halfLineW21Rep h ht

/-- At every `t > 0`, `w21Rep u` has derivative `w21FirstDerivRep u t`. -/
theorem hasDerivAt_w21Rep {u : ℝ → EuclideanSpace ℝ (Fin N)} (h : IsW21Loc u) {t : ℝ}
    (ht : 0 < t) : HasDerivAt (w21Rep u) (w21FirstDerivRep u t) t :=
  hasDerivAt_halfLineW21Rep h ht

/-- `w21Rep u` is continuous on `[0, ∞)`. -/
theorem continuousOn_w21Rep {u : ℝ → EuclideanSpace ℝ (Fin N)} (h : IsW21Loc u) :
    ContinuousOn (w21Rep u) (Ici 0) := continuousOn_halfLineW21Rep h

/-- `w21Rep u` is absolutely continuous on `[0, T]` for `T ≥ 0`. -/
theorem absolutelyContinuousOnInterval_w21Rep {u : ℝ → EuclideanSpace ℝ (Fin N)} (h : IsW21Loc u)
    {T : ℝ} (hT : 0 ≤ T) : AbsolutelyContinuousOnInterval (w21Rep u) 0 T :=
  absolutelyContinuousOnInterval_halfLineW21Rep h hT

/-- `w21Rep u` has derivative `w21FirstDerivRep u` a.e. on `[0, T]`. -/
theorem ae_hasDerivAt_w21Rep {u : ℝ → EuclideanSpace ℝ (Fin N)} (h : IsW21Loc u) {T : ℝ}
    (hT : 0 ≤ T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt (w21Rep u) (w21FirstDerivRep u t) t :=
  ae_hasDerivAt_halfLineW21Rep h hT

/-- Taylor formula for `w21Rep u` on `[0, ∞)`. -/
theorem w21Rep_eq_taylor_integral {u : ℝ → EuclideanSpace ℝ (Fin N)} (h : IsW21Loc u) {t : ℝ}
    (ht : 0 ≤ t) :
    w21Rep u t = w21TraceZero u + t • w21DerivTraceZero u +
      ∫ s in (0 : ℝ)..t, (t - s) • w21SecondDeriv u s :=
  halfLineW21Rep_eq_taylor_integral h ht

/-- Iterated primitive reconstructing `u ∈ W^{2,1}_{loc}` from `(u₀, v₀, g)`. -/
abbrev w21FromSecondDeriv (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    (g : ℝ → EuclideanSpace ℝ (Fin N)) : ℝ → EuclideanSpace ℝ (Fin N) :=
  halfLineW21FromSecondDeriv u₀ v₀ g

/-- Definitional expansion of `w21FromSecondDeriv`. -/
theorem w21FromSecondDeriv_def (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    (g : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    w21FromSecondDeriv u₀ v₀ g t = u₀ + ∫ s in (0 : ℝ)..t, (v₀ + ∫ r in (0 : ℝ)..s, g r) :=
  halfLineW21FromSecondDeriv_def u₀ v₀ g t

/-- At `t = 0`, `w21FromSecondDeriv u₀ v₀ g 0 = u₀`. -/
theorem w21FromSecondDeriv_zero (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    (g : ℝ → EuclideanSpace ℝ (Fin N)) :
    w21FromSecondDeriv u₀ v₀ g 0 = u₀ := halfLineW21FromSecondDeriv_zero u₀ v₀ g

/-- Weak derivatives of `w21FromSecondDeriv u₀ v₀ g` when `g ∈ L¹_{loc}([0, ∞))`. -/
theorem hasW21LocDeriv_w21FromSecondDeriv (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {g : ℝ → EuclideanSpace ℝ (Fin N)}
    (hg : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume) :
    HasW21LocDeriv (w21FromSecondDeriv u₀ v₀ g) (fun t ↦ v₀ + ∫ r in (0 : ℝ)..t, g r) g :=
  hasHalfLineW21LocDeriv_halfLineW21FromSecondDeriv u₀ v₀ hg

/-- `w21DerivTraceZero (w21FromSecondDeriv u₀ v₀ g) = v₀`. -/
theorem w21DerivTraceZero_w21FromSecondDeriv (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {g : ℝ → EuclideanSpace ℝ (Fin N)}
    (hg : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume) :
    w21DerivTraceZero (w21FromSecondDeriv u₀ v₀ g) = v₀ :=
  halfLineW21DerivTraceZero_halfLineW21FromSecondDeriv u₀ v₀ hg

/-- `w21TraceZero (w21FromSecondDeriv u₀ v₀ g) = u₀`. -/
theorem w21TraceZero_w21FromSecondDeriv (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {g : ℝ → EuclideanSpace ℝ (Fin N)}
    (hg : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume) :
    w21TraceZero (w21FromSecondDeriv u₀ v₀ g) = u₀ :=
  halfLineW21TraceZero_halfLineW21FromSecondDeriv u₀ v₀ hg

/-- `w21SecondDeriv (w21FromSecondDeriv u₀ v₀ g) =ᵐ g` on `(0, ∞)`. -/
theorem w21SecondDeriv_ae_eq_w21FromSecondDeriv (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {g : ℝ → EuclideanSpace ℝ (Fin N)}
    (hg : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume) :
    w21SecondDeriv (w21FromSecondDeriv u₀ v₀ g) =ᵐ[volume.restrict (Ioi 0)] g :=
  halfLineW21SecondDeriv_ae_eq_halfLineW21FromSecondDeriv u₀ v₀ hg

/-- `w21Rep (w21FromSecondDeriv u₀ v₀ g)` equals `w21FromSecondDeriv u₀ v₀ g` on `[0, ∞)`. -/
theorem w21Rep_eqOn_w21FromSecondDeriv (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {g : ℝ → EuclideanSpace ℝ (Fin N)}
    (hg : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume) :
    EqOn (w21Rep (w21FromSecondDeriv u₀ v₀ g)) (w21FromSecondDeriv u₀ v₀ g) (Ici 0) :=
  halfLineW21Rep_eqOn_halfLineW21FromSecondDeriv u₀ v₀ hg

/-- `w21FirstDerivRep (w21FromSecondDeriv u₀ v₀ g)` equals `t ↦ v₀ + ∫ 0..t, g` on `[0, ∞)`. -/
theorem w21FirstDerivRep_eqOn_w21FromSecondDeriv (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {g : ℝ → EuclideanSpace ℝ (Fin N)}
    (hg : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume) :
    EqOn (w21FirstDerivRep (w21FromSecondDeriv u₀ v₀ g))
      (fun t ↦ v₀ + ∫ s in (0 : ℝ)..t, g s) (Ici 0) :=
  halfLineW21FirstDerivRep_eqOn_halfLineW21FromSecondDeriv u₀ v₀ hg

/-- Taylor representation of `w21FromSecondDeriv` on `[0, ∞)`. -/
theorem w21FromSecondDeriv_eq_taylor (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {g : ℝ → EuclideanSpace ℝ (Fin N)}
    (hg : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume) {t : ℝ} (ht : 0 ≤ t) :
    w21FromSecondDeriv u₀ v₀ g t = u₀ + t • v₀ + ∫ s in (0 : ℝ)..t, (t - s) • g s :=
  halfLineW21FromSecondDeriv_eq_taylor u₀ v₀ hg ht

/-- Additivity of `w21FromSecondDeriv` on `[0, ∞)`. -/
theorem w21FromSecondDeriv_add (u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin N))
    {g₁ g₂ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hg₁ : ∀ T : ℝ, 0 < T → IntegrableOn g₁ (Ioo 0 T) volume)
    (hg₂ : ∀ T : ℝ, 0 < T → IntegrableOn g₂ (Ioo 0 T) volume) {t : ℝ} (ht : 0 ≤ t) :
    w21FromSecondDeriv (u₁ + u₂) (v₁ + v₂) (fun s ↦ g₁ s + g₂ s) t =
      w21FromSecondDeriv u₁ v₁ g₁ t + w21FromSecondDeriv u₂ v₂ g₂ t :=
  halfLineW21FromSecondDeriv_add u₁ u₂ v₁ v₂ hg₁ hg₂ ht

/-- Scalar homogeneity of `w21FromSecondDeriv` on `[0, ∞)`. -/
theorem w21FromSecondDeriv_smul (c : ℝ) (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {g : ℝ → EuclideanSpace ℝ (Fin N)}
    (hg : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume) {t : ℝ} (ht : 0 ≤ t) :
    w21FromSecondDeriv (c • u₀) (c • v₀) (fun s ↦ c • g s) t =
      c • w21FromSecondDeriv u₀ v₀ g t :=
  halfLineW21FromSecondDeriv_smul c u₀ v₀ hg ht

/-- `HasW21LocDeriv` is closed under addition. -/
theorem HasW21LocDeriv.add {u v u' v' u'' v'' : ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : HasW21LocDeriv u u' u'') (hv : HasW21LocDeriv v v' v'') :
    HasW21LocDeriv (u + v) (u' + v') (u'' + v'') := HasHalfLineW21LocDeriv.add hu hv

/-- `HasW21LocDeriv` is closed under real scalar multiplication. -/
theorem HasW21LocDeriv.smul {u u' u'' : ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : HasW21LocDeriv u u' u'') (c : ℝ) :
    HasW21LocDeriv (c • u) (c • u') (c • u'') := HasHalfLineW21LocDeriv.smul hu c

/-- `IsW21Loc` is closed under addition. -/
theorem IsW21Loc.add {u v : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsW21Loc u) (hv : IsW21Loc v) :
    IsW21Loc (u + v) := IsHalfLineW21Loc.add hu hv

/-- `IsW21Loc` is closed under real scalar multiplication. -/
theorem IsW21Loc.smul {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsW21Loc u) (c : ℝ) :
    IsW21Loc (c • u) := IsHalfLineW21Loc.smul hu c

/-- `IsW21Loc` is closed under negation. -/
theorem IsW21Loc.neg {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsW21Loc u) : IsW21Loc (-u) :=
  IsHalfLineW21Loc.neg hu

/-- `IsW21Loc` is closed under subtraction. -/
theorem IsW21Loc.sub {u v : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsW21Loc u) (hv : IsW21Loc v) :
    IsW21Loc (u - v) := IsHalfLineW21Loc.sub hu hv

/-- `w21TraceZero (u + v) = w21TraceZero u + w21TraceZero v`. -/
theorem w21TraceZero_add {u v : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsW21Loc u)
    (hv : IsW21Loc v) : w21TraceZero (u + v) = w21TraceZero u + w21TraceZero v :=
  halfLineW21TraceZero_add hu hv

/-- `w21DerivTraceZero (u + v) = w21DerivTraceZero u + w21DerivTraceZero v`. -/
theorem w21DerivTraceZero_add {u v : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsW21Loc u)
    (hv : IsW21Loc v) : w21DerivTraceZero (u + v) = w21DerivTraceZero u + w21DerivTraceZero v :=
  halfLineW21DerivTraceZero_add hu hv

/-- `w21SecondDeriv (u + v) =ᵐ w21SecondDeriv u + w21SecondDeriv v` on `(0, ∞)`. -/
theorem w21SecondDeriv_ae_eq_add {u v : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsW21Loc u)
    (hv : IsW21Loc v) :
    w21SecondDeriv (u + v) =ᵐ[volume.restrict (Ioi 0)] w21SecondDeriv u + w21SecondDeriv v :=
  halfLineW21SecondDeriv_ae_eq_add hu hv

/-- `w21TraceZero (c • u) = c • w21TraceZero u`. -/
theorem w21TraceZero_smul {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsW21Loc u) (c : ℝ) :
    w21TraceZero (c • u) = c • w21TraceZero u := halfLineW21TraceZero_smul hu c

/-- `w21DerivTraceZero (c • u) = c • w21DerivTraceZero u`. -/
theorem w21DerivTraceZero_smul {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsW21Loc u) (c : ℝ) :
    w21DerivTraceZero (c • u) = c • w21DerivTraceZero u := halfLineW21DerivTraceZero_smul hu c

/-- `w21SecondDeriv (c • u) =ᵐ c • w21SecondDeriv u` on `(0, ∞)`. -/
theorem w21SecondDeriv_ae_eq_smul {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsW21Loc u) (c : ℝ) :
    w21SecondDeriv (c • u) =ᵐ[volume.restrict (Ioi 0)] c • w21SecondDeriv u :=
  halfLineW21SecondDeriv_ae_eq_smul hu c

/-- `w21TraceZero (u - v) = w21TraceZero u - w21TraceZero v`. -/
theorem w21TraceZero_sub {u v : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsW21Loc u)
    (hv : IsW21Loc v) : w21TraceZero (u - v) = w21TraceZero u - w21TraceZero v :=
  halfLineW21TraceZero_sub hu hv

/-- `w21DerivTraceZero (u - v) = w21DerivTraceZero u - w21DerivTraceZero v`. -/
theorem w21DerivTraceZero_sub {u v : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsW21Loc u)
    (hv : IsW21Loc v) : w21DerivTraceZero (u - v) = w21DerivTraceZero u - w21DerivTraceZero v :=
  halfLineW21DerivTraceZero_sub hu hv

/-- `w21SecondDeriv (u - v) =ᵐ w21SecondDeriv u - w21SecondDeriv v` on `(0, ∞)`. -/
theorem w21SecondDeriv_ae_eq_sub {u v : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsW21Loc u)
    (hv : IsW21Loc v) :
    w21SecondDeriv (u - v) =ᵐ[volume.restrict (Ioi 0)] w21SecondDeriv u - w21SecondDeriv v :=
  halfLineW21SecondDeriv_ae_eq_sub hu hv

/-- Time scaling `t ↦ b * t` (`b > 0`) weak derivatives in `W^{2,1}_{loc}`. -/
theorem IsW21Loc.hasW21LocDeriv_scale {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsW21Loc u)
    {b : ℝ} (hb : 0 < b) :
    HasW21LocDeriv (fun t ↦ u (b * t)) (fun t ↦ b • w21FirstDerivRep u (b * t))
      (fun t ↦ (b ^ 2) • w21SecondDeriv u (b * t)) :=
  IsHalfLineW21Loc.hasHalfLineW21LocDeriv_scale hu hb

/-- Time scaling `t ↦ b * t` (`b > 0`) preserves `IsW21Loc`. -/
theorem IsW21Loc.scale {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsW21Loc u) {b : ℝ} (hb : 0 < b) :
    IsW21Loc (fun t ↦ u (b * t)) := IsHalfLineW21Loc.scale hu hb

/-- On `[0, ∞)`, `w21Rep (fun t ↦ u (b * t)) t = w21Rep u (b * t)` for `b > 0`. -/
theorem w21Rep_scale {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsW21Loc u) {b : ℝ} (hb : 0 < b)
    {t : ℝ} (ht : 0 ≤ t) : w21Rep (fun s ↦ u (b * s)) t = w21Rep u (b * t) :=
  halfLineW21Rep_scale hu hb ht

/-- On `[0, ∞)`, `w21FirstDerivRep (fun s ↦ u (b * s)) t = b • w21FirstDerivRep u (b * t)`. -/
theorem w21FirstDerivRep_scale {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsW21Loc u) {b : ℝ}
    (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    w21FirstDerivRep (fun s ↦ u (b * s)) t = b • w21FirstDerivRep u (b * t) :=
  halfLineW21FirstDerivRep_scale hu hb ht

/-- `w21TraceZero (fun t ↦ u (b * t)) = w21TraceZero u` for `b > 0`. -/
theorem w21TraceZero_scale {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsW21Loc u) {b : ℝ}
    (hb : 0 < b) : w21TraceZero (fun t ↦ u (b * t)) = w21TraceZero u :=
  halfLineW21TraceZero_scale hu hb

/-- `w21DerivTraceZero (fun t ↦ u (b * t)) = b • w21DerivTraceZero u` for `b > 0`. -/
theorem w21DerivTraceZero_scale {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsW21Loc u) {b : ℝ}
    (hb : 0 < b) : w21DerivTraceZero (fun t ↦ u (b * t)) = b • w21DerivTraceZero u :=
  halfLineW21DerivTraceZero_scale hu hb

/-- `w21SecondDeriv (fun t ↦ u (b * t)) =ᵐ (b ^ 2) • w21SecondDeriv u (b * ·)` on `(0, ∞)`. -/
theorem w21SecondDeriv_ae_eq_scale {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsW21Loc u) {b : ℝ}
    (hb : 0 < b) :
    w21SecondDeriv (fun t ↦ u (b * t)) =ᵐ[volume.restrict (Ioi 0)]
      fun t ↦ (b ^ 2) • w21SecondDeriv u (b * t) :=
  halfLineW21SecondDeriv_ae_eq_scale hu hb

end W21Loc

/-! ### Admissible space `𝒜` and weighted `L²` estimates (Lemma 2.1) -/

section Admissible

variable {N : ℕ}

/-- The admissible Sobolev space
`𝒜 := {v ∈ W^{2,1}_{loc}(ℝ⁺; ℝ^N) | ∫₀^∞ |v''(t)|^2 e^{-t} dt < ∞}`. -/
def IsAdmissible (u : ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  IsW21Loc u ∧ MemLp (w21SecondDeriv u) 2 (expWeightMeasure 1)

/-- Definitional characterization of `IsAdmissible`. -/
theorem isAdmissible_iff (u : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsAdmissible u ↔ IsW21Loc u ∧ MemLp (w21SecondDeriv u) 2 (expWeightMeasure 1) := Iff.rfl

/-- Accessor for `IsW21Loc` from `IsAdmissible`. -/
theorem IsAdmissible.isW21Loc {u : ℝ → EuclideanSpace ℝ (Fin N)} (h : IsAdmissible u) :
    IsW21Loc u := h.1

/-- Accessor for `MemLp (w21SecondDeriv u) 2 (expWeightMeasure 1)` from `IsAdmissible`. -/
theorem IsAdmissible.memLp_secondDeriv {u : ℝ → EuclideanSpace ℝ (Fin N)} (h : IsAdmissible u) :
    MemLp (w21SecondDeriv u) 2 (expWeightMeasure 1) := h.2

/-- Weighted `L²(e^{-t} dt)` integrability of `‖w21SecondDeriv u‖^2` on `(0, ∞)`. -/
theorem IsAdmissible.integrableOn_sq_norm_secondDeriv_mul_exp {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (h : IsAdmissible u) :
    IntegrableOn (fun t ↦ ‖w21SecondDeriv u t‖ ^ 2 * Real.exp (-t)) (Ioi 0) volume := by
  simpa only [neg_one_mul] using
    (memLp_two_expWeightMeasure_iff 1 h.isW21Loc.aestronglyMeasurable_secondDeriv).1
      h.memLp_secondDeriv

/-- For `u ∈ 𝒜` and any `T : ℝ`, `w21SecondDeriv u ∈ L²((0, T); ℝ^N)`. -/
theorem IsAdmissible.memLp_secondDeriv_Ioo {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : IsAdmissible u) (T : ℝ) :
    MemLp (w21SecondDeriv u) 2 (volume.restrict (Ioo 0 T)) := by
  have hm : AEStronglyMeasurable (w21SecondDeriv u) (volume.restrict (Ioo 0 T)) :=
    hu.isW21Loc.aestronglyMeasurable_secondDeriv.mono_measure
      (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  have hint : IntegrableOn (fun t ↦ Real.exp T * (‖w21SecondDeriv u t‖ ^ 2 * Real.exp (-t)))
      (Ioo 0 T) volume :=
    (hu.integrableOn_sq_norm_secondDeriv_mul_exp.mono_set Ioo_subset_Ioi_self).const_mul _
  refine hint.mono' (hm.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_left_comm, ← Real.exp_add]
  refine le_mul_of_one_le_right (sq_nonneg _) ?_
  rw [Real.one_le_exp_iff]
  linarith [ht.2]

/-- Scaled admissible space with exponential weight `e^{-a t}`:
`u ∈ W^{2,1}_{loc}(ℝ⁺; ℝ^N)` and `u'' ∈ L²(expWeightMeasure a)`. -/
def IsAdmissibleAt (a : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  IsW21Loc u ∧ MemLp (w21SecondDeriv u) 2 (expWeightMeasure a)

/-- Definitional characterization of `IsAdmissibleAt`. -/
theorem isAdmissibleAt_iff (a : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsAdmissibleAt a u ↔ IsW21Loc u ∧ MemLp (w21SecondDeriv u) 2 (expWeightMeasure a) := Iff.rfl

/-- `IsAdmissibleAt 1` coincides with `IsAdmissible`. -/
theorem isAdmissibleAt_one_iff (u : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsAdmissibleAt 1 u ↔ IsAdmissible u := Iff.rfl

/-- Accessor for `IsW21Loc` from `IsAdmissibleAt`. -/
theorem IsAdmissibleAt.isW21Loc {a : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (h : IsAdmissibleAt a u) : IsW21Loc u := h.1

/-- Accessor for `MemLp (w21SecondDeriv u) 2 (expWeightMeasure a)` from `IsAdmissibleAt`. -/
theorem IsAdmissibleAt.memLp_secondDeriv {a : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (h : IsAdmissibleAt a u) : MemLp (w21SecondDeriv u) 2 (expWeightMeasure a) := h.2

/-- Weighted `L²(e^{-a t} dt)` integrability of `‖w21SecondDeriv u‖^2` on `(0, ∞)`. -/
theorem IsAdmissibleAt.integrableOn_sq_norm_secondDeriv_mul_exp {a : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin N)} (h : IsAdmissibleAt a u) :
    IntegrableOn (fun t ↦ ‖w21SecondDeriv u t‖ ^ 2 * Real.exp (-a * t)) (Ioi 0) volume :=
  (memLp_two_expWeightMeasure_iff a h.isW21Loc.aestronglyMeasurable_secondDeriv).1
    h.memLp_secondDeriv

/-- `IsAdmissibleAt a` is closed under addition. -/
theorem IsAdmissibleAt.add {a : ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : IsAdmissibleAt a u) (hv : IsAdmissibleAt a v) : IsAdmissibleAt a (u + v) :=
  ⟨hu.isW21Loc.add hv.isW21Loc, (hu.memLp_secondDeriv.add hv.memLp_secondDeriv).ae_eq
    (ae_expWeightMeasure_iff.2 (w21SecondDeriv_ae_eq_add hu.isW21Loc hv.isW21Loc).symm)⟩

/-- `IsAdmissibleAt a` is closed under real scalar multiplication. -/
theorem IsAdmissibleAt.smul {a : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : IsAdmissibleAt a u) (c : ℝ) : IsAdmissibleAt a (c • u) :=
  ⟨hu.isW21Loc.smul c, (hu.memLp_secondDeriv.const_smul c).ae_eq
    (ae_expWeightMeasure_iff.2 (w21SecondDeriv_ae_eq_smul hu.isW21Loc c).symm)⟩

/-- `IsAdmissible` is closed under addition. -/
theorem IsAdmissible.add {u v : ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : IsAdmissible u) (hv : IsAdmissible v) : IsAdmissible (u + v) :=
  IsAdmissibleAt.add hu hv

/-- `IsAdmissible` is closed under real scalar multiplication. -/
theorem IsAdmissible.smul {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsAdmissible u) (c : ℝ) :
    IsAdmissible (c • u) := IsAdmissibleAt.smul hu c

/-- `IsAdmissible` is closed under subtraction. -/
theorem IsAdmissible.sub {u v : ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : IsAdmissible u) (hv : IsAdmissible v) : IsAdmissible (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add (by simpa using hv.smul (-1))

/-- Scaling `u ↦ u (b * ·)` (`b > 0`) maps `IsAdmissible` to `IsAdmissibleAt b`. -/
theorem IsAdmissible.scale_isAdmissibleAt {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsAdmissible u)
    {b : ℝ} (hb : 0 < b) : IsAdmissibleAt b (fun t ↦ u (b * t)) := by
  refine ⟨hu.isW21Loc.scale hb, ?_⟩
  have hcomp : MemLp (fun t ↦ w21SecondDeriv u (b * t)) 2 (expWeightMeasure b) := by
    simpa only [one_mul] using
      (memLp_two_expWeightMeasure_scale_iff (w21SecondDeriv u) (a := 1) hb).2 hu.memLp_secondDeriv
  exact (hcomp.const_smul (b ^ 2)).ae_eq
    (ae_expWeightMeasure_iff.2 (w21SecondDeriv_ae_eq_scale hu.isW21Loc hb).symm)

/-- Inverse scaling `y ↦ y (b⁻¹ * ·)` (`b > 0`) maps `IsAdmissibleAt b` back to `IsAdmissible`. -/
theorem IsAdmissibleAt.scale_inv_isAdmissible {b : ℝ} (hb : 0 < b)
    {y : ℝ → EuclideanSpace ℝ (Fin N)} (hy : IsAdmissibleAt b y) :
    IsAdmissible (fun t ↦ y (b⁻¹ * t)) := by
  refine ⟨hy.isW21Loc.scale (inv_pos.mpr hb), ?_⟩
  have hcomp : MemLp (fun t ↦ w21SecondDeriv y (b⁻¹ * t)) 2 (expWeightMeasure 1) := by
    simpa only [mul_inv_cancel₀ hb.ne'] using
      (memLp_two_expWeightMeasure_scale_iff (w21SecondDeriv y) (a := b) (inv_pos.mpr hb)).2
        hy.memLp_secondDeriv
  exact (hcomp.const_smul ((b⁻¹) ^ 2)).ae_eq
    (ae_expWeightMeasure_iff.2 (w21SecondDeriv_ae_eq_scale hy.isW21Loc (inv_pos.mpr hb)).symm)

/-- If `g ∈ L²(expWeightMeasure 1)`, then `w21FromSecondDeriv u₀ v₀ g` is in `𝒜`. -/
theorem isAdmissible_w21FromSecondDeriv (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {g : ℝ → EuclideanSpace ℝ (Fin N)} (hg : MemLp g 2 (expWeightMeasure 1)) :
    IsAdmissible (w21FromSecondDeriv u₀ v₀ g) := by
  have hg_loc : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume :=
    fun T _ ↦ memLp_expWeightMeasure_imp_integrableOn_Ioo hg T
  exact ⟨(hasW21LocDeriv_w21FromSecondDeriv u₀ v₀ hg_loc).isW21Loc,
    hg.ae_eq (ae_expWeightMeasure_iff.2
      (w21SecondDeriv_ae_eq_w21FromSecondDeriv u₀ v₀ hg_loc).symm)⟩

private lemma memLp_and_integral_norm_sq_exp_le_of_ac {f g : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf_cont : ContinuousOn f (Ici 0))
    (hf_ac : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval f 0 T)
    (hfg : ∀ T : ℝ, 0 < T → ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt f (g t) t)
    (hg_mem : MemLp g 2 (expWeightMeasure 1)) :
    MemLp f 2 (expWeightMeasure 1) ∧
      ∫ t in Ioi (0 : ℝ), ‖f t‖ ^ 2 * Real.exp (-t) ≤
        2 * ‖f 0‖ ^ 2 + 4 * ∫ t in Ioi (0 : ℝ), ‖g t‖ ^ 2 * Real.exp (-t) := by
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)) :=
    (aestronglyMeasurable_expWeightMeasure_iff 1).1 hg_mem.aestronglyMeasurable
  have hg_int : IntegrableOn (fun t ↦ ‖g t‖ ^ 2 * Real.exp (-t)) (Ioi 0) volume := by
    simpa only [neg_one_mul] using (memLp_two_expWeightMeasure_iff 1 hg_meas).1 hg_mem
  have hT_bound : ∀ T : ℝ, 0 < T →
      ∫ t in Ioc (0 : ℝ) T, ‖f t‖ ^ 2 * Real.exp (-t) ≤
        2 * ‖f 0‖ ^ 2 + 4 * ∫ t in Ioi (0 : ℝ), ‖g t‖ ^ 2 * Real.exp (-t) := by
    intro T hT
    have hcont_T : ContinuousOn f (Icc 0 T) := hf_cont.mono Icc_subset_Ici_self
    have hf_sq_ac : AbsolutelyContinuousOnInterval (fun t ↦ ‖f t‖ ^ 2) 0 T :=
      (hf_ac T hT).comp_of_contDiffAt fun _ _ ↦ (contDiff_norm_sq ℝ).contDiffAt
    have hexp_ac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ Real.exp (-t)) 0 T :=
      (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).comp_of_contDiffAt
        fun _ _ ↦ (Real.contDiff_exp.comp contDiff_id.neg).contDiffAt
    have hΦ_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (-t) * ‖f t‖ ^ 2) 0 T :=
      hexp_ac.mul hf_sq_ac
    have hΦ_deriv : ∀ᵐ t, t ∈ uIoc 0 T →
        HasDerivAt (fun s ↦ Real.exp (-s) * ‖f s‖ ^ 2)
          (-Real.exp (-t) * ‖f t‖ ^ 2 + Real.exp (-t) * (2 * ⟪f t, g t⟫_ℝ)) t := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hfg T hT)] with t ht hmem
      have ht_icc : t ∈ Icc 0 T := by rw [← uIcc_of_le hT.le]; exact uIoc_subset_uIcc hmem
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
        ((hasDerivAt_id t).neg.exp).congr_deriv (by simp)
      have h2 : HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * ⟪f t, g t⟫_ℝ) t := by
        simpa [real_inner_comm] using (ht ht_icc).norm_sq
      exact (h1.mul h2).congr_deriv (by ring)
    have hΦ_int := hΦ_ac.intervalIntegrable_of_ae_hasDerivAt hΦ_deriv
    have hftc := hΦ_ac.integral_eq_sub_of_ae_hasDerivAt hΦ_deriv
    have hcont_sq : ContinuousOn (fun t ↦ ‖f t‖ ^ 2 * Real.exp (-t)) (Icc 0 T) :=
      (hcont_T.norm.pow 2).mul (Real.continuous_exp.comp continuous_neg).continuousOn
    have hf_int_I : IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2 * Real.exp (-t)) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2
        (hcont_sq.integrableOn_compact isCompact_Icc)
    have hneg_int : IntervalIntegrable (fun t ↦ -Real.exp (-t) * ‖f t‖ ^ 2) volume 0 T := by
      have : (fun t ↦ -Real.exp (-t) * ‖f t‖ ^ 2) = fun t ↦ -(‖f t‖ ^ 2 * Real.exp (-t)) := by
        ext t; ring
      rw [this]; exact hf_int_I.neg
    have hcross_int :
        IntervalIntegrable (fun t ↦ Real.exp (-t) * (2 * ⟪f t, g t⟫_ℝ)) volume 0 T := by
      have : (fun t ↦ Real.exp (-t) * (2 * ⟪f t, g t⟫_ℝ)) =
          fun t ↦ (-Real.exp (-t) * ‖f t‖ ^ 2 + Real.exp (-t) * (2 * ⟪f t, g t⟫_ℝ)) -
            (-Real.exp (-t) * ‖f t‖ ^ 2) := by ext t; ring
      rw [this]; exact hΦ_int.sub hneg_int
    have hg_int_T : IntervalIntegrable (fun t ↦ ‖g t‖ ^ 2 * Real.exp (-t)) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 (hg_int.mono_set Ioc_subset_Ioi_self)
    have hpoint : ∀ t : ℝ, Real.exp (-t) * (2 * ⟪f t, g t⟫_ℝ) ≤
        (1 / 2 : ℝ) * (‖f t‖ ^ 2 * Real.exp (-t)) + 2 * (‖g t‖ ^ 2 * Real.exp (-t)) := fun t ↦ by
      have hexp : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
      have hcs : ⟪f t, g t⟫_ℝ ≤ ‖f t‖ * ‖g t‖ := real_inner_le_norm (f t) (g t)
      have hsq : 0 ≤ Real.exp (-t) * (‖f t‖ - 2 * ‖g t‖) ^ 2 := mul_nonneg hexp (sq_nonneg _)
      nlinarith
    have hmono := intervalIntegral.integral_mono_ae hT.le hcross_int
      ((hf_int_I.const_mul _).add (hg_int_T.const_mul _)) (Eventually.of_forall hpoint)
    rw [intervalIntegral.integral_add hneg_int hcross_int] at hftc
    have hneg_eq : ∫ t in (0 : ℝ)..T, (-Real.exp (-t) * ‖f t‖ ^ 2) =
        -∫ t in (0 : ℝ)..T, (‖f t‖ ^ 2 * Real.exp (-t)) := by
      rw [← intervalIntegral.integral_neg]; congr 1 with t; ring
    rw [hneg_eq, neg_zero, Real.exp_zero, one_mul] at hftc
    rw [intervalIntegral.integral_add (hf_int_I.const_mul _) (hg_int_T.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hphiT : 0 ≤ Real.exp (-T) * ‖f T‖ ^ 2 := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have hg_le_Ioi : ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2 * Real.exp (-t) ≤
        ∫ t in Ioi (0 : ℝ), ‖g t‖ ^ 2 * Real.exp (-t) := by
      rw [intervalIntegral.integral_of_le hT.le]
      exact setIntegral_mono_set hg_int
        (Eventually.of_forall fun t ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        Ioc_subset_Ioi_self.eventuallySubset
    rw [← intervalIntegral.integral_of_le hT.le]; linarith
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
    (hf_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hf_sq_int : IntegrableOn (fun t ↦ ‖f t‖ ^ 2 * Real.exp (-t)) (Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (2 * ‖f 0‖ ^ 2 + 4 * ∫ t in Ioi (0 : ℝ), ‖g t‖ ^ 2 * Real.exp (-t)) 0
      (b := fun n : ℕ ↦ (n : ℝ) + 1) (fun n : ℕ ↦ ?_)
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))) ?_
    · exact (((((hf_cont.mono Icc_subset_Ici_self).norm.pow 2).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self)
    · filter_upwards with n
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hnorm : (fun t ↦ ‖‖f t‖ ^ 2 * Real.exp (-t)‖) = fun t ↦ ‖f t‖ ^ 2 * Real.exp (-t) := by
        ext t; exact Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      rw [hnorm, intervalIntegral.integral_of_le hpos.le]
      exact hT_bound ((n : ℝ) + 1) hpos
  have hf_mem : MemLp f 2 (expWeightMeasure 1) := by
    rw [memLp_two_expWeightMeasure_iff 1 hf_meas]; simpa only [neg_one_mul] using hf_sq_int
  have hU : (⋃ n : ℕ, Ioc (0 : ℝ) ((n : ℝ) + 1)) = Ioi (0 : ℝ) := by
    ext t; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    exact ⟨fun ⟨_, ht, _⟩ ↦ ht, fun ht ↦ let ⟨n, hn⟩ := exists_nat_gt t; ⟨n, ht, by linarith⟩⟩
  have htend : Tendsto (fun n : ℕ ↦ ∫ t in Ioc (0 : ℝ) ((n : ℝ) + 1), ‖f t‖ ^ 2 * Real.exp (-t))
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), ‖f t‖ ^ 2 * Real.exp (-t))) := by
    rw [← hU]
    exact tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Ioc)
      (fun _ _ hmn ↦ Ioc_subset_Ioc_right (by gcongr)) (by rwa [hU])
  exact ⟨hf_mem, le_of_tendsto htend (Eventually.of_forall fun n ↦ hT_bound ((n : ℝ) +
    1) (by positivity))⟩

private theorem memLp_and_bound_w21FirstDerivRep {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : IsAdmissible u) :
    MemLp (w21FirstDerivRep u) 2 (expWeightMeasure 1) ∧
      ∫ t in Ioi (0 : ℝ), ‖w21FirstDerivRep u t‖ ^ 2 * Real.exp (-t) ≤
        2 * ‖w21FirstDerivRep u 0‖ ^ 2 +
          4 * ∫ t in Ioi (0 : ℝ), ‖w21SecondDeriv u t‖ ^ 2 * Real.exp (-t) :=
  memLp_and_integral_norm_sq_exp_le_of_ac (continuousOn_w21FirstDerivRep hu.isW21Loc)
    (fun _ hT ↦ absolutelyContinuousOnInterval_w21FirstDerivRep hu.isW21Loc hT.le)
    (fun _ hT ↦ ae_hasDerivAt_w21FirstDerivRep hu.isW21Loc hT.le) hu.memLp_secondDeriv

/-- **Weighted `L²` bound on `u'` (first part of , `\eqref{thefirst}`).** -/
theorem IsAdmissible.memLp_w21FirstDerivRep {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : IsAdmissible u) : MemLp (w21FirstDerivRep u) 2 (expWeightMeasure 1) :=
  (memLp_and_bound_w21FirstDerivRep hu).1

/-- For `u ∈ 𝒜`, `t ↦ exp (-t / 2) • w21FirstDerivRep u t ∈ L²(0, ∞)`. -/
theorem IsAdmissible.memLp_exp_neg_half_mul_w21FirstDerivRep
    {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsAdmissible u) :
    MemLp (fun t ↦ Real.exp (-t / 2) • w21FirstDerivRep u t) 2 (volume.restrict (Ioi 0)) := by
  simpa only [neg_one_mul] using
    (memLp_two_expWeightMeasure_iff_memLp 1).1 hu.memLp_w21FirstDerivRep

/-- Inequality `\eqref{thefirst}`: for `u ∈ 𝒜`,
`∫₀^∞ |u'(t)|^2 e^{-t} dt ≤ 2 |u'(0)|^2 + 4 ∫₀^∞ |u''(t)|^2 e^{-t} dt`. -/
theorem IsAdmissible.integral_norm_w21FirstDerivRep_sq_mul_exp_le
    {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsAdmissible u) :
    ∫ t in Ioi (0 : ℝ), ‖w21FirstDerivRep u t‖ ^ 2 * Real.exp (-t) ≤
      2 * ‖w21DerivTraceZero u‖ ^ 2 +
        4 * ∫ t in Ioi (0 : ℝ), ‖w21SecondDeriv u t‖ ^ 2 * Real.exp (-t) := by
  simpa only [w21FirstDerivRep_zero] using (memLp_and_bound_w21FirstDerivRep hu).2

private theorem memLp_and_bound_w21Rep {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsAdmissible u) :
    MemLp (w21Rep u) 2 (expWeightMeasure 1) ∧
      ∫ t in Ioi (0 : ℝ), ‖w21Rep u t‖ ^ 2 * Real.exp (-t) ≤
        2 * ‖w21Rep u 0‖ ^ 2 +
          4 * ∫ t in Ioi (0 : ℝ), ‖w21FirstDerivRep u t‖ ^ 2 * Real.exp (-t) :=
  memLp_and_integral_norm_sq_exp_le_of_ac (continuousOn_w21Rep hu.isW21Loc)
    (fun _ hT ↦ absolutelyContinuousOnInterval_w21Rep hu.isW21Loc hT.le)
    (fun _ hT ↦ ae_hasDerivAt_w21Rep hu.isW21Loc hT.le) hu.memLp_w21FirstDerivRep

/-- **Weighted `L²` bound on `u` (second part of , `\eqref{thesecond}`).** -/
theorem IsAdmissible.memLp_w21Rep {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsAdmissible u) :
    MemLp (w21Rep u) 2 (expWeightMeasure 1) := (memLp_and_bound_w21Rep hu).1

/-- Also `u ∈ L²(expWeightMeasure 1)` since `u =ᵐ w21Rep u` on `(0, ∞)`. -/
theorem IsAdmissible.memLp {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsAdmissible u) :
    MemLp u 2 (expWeightMeasure 1) :=
  hu.memLp_w21Rep.ae_eq (ae_expWeightMeasure_iff.2 (ae_eq_w21Rep hu.isW21Loc).symm)

/-- For `u ∈ 𝒜`, `t ↦ exp (-t / 2) • w21Rep u t ∈ L²(0, ∞)`. -/
theorem IsAdmissible.memLp_exp_neg_half_mul_w21Rep
    {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsAdmissible u) :
    MemLp (fun t ↦ Real.exp (-t / 2) • w21Rep u t) 2 (volume.restrict (Ioi 0)) := by
  simpa only [neg_one_mul] using (memLp_two_expWeightMeasure_iff_memLp 1).1 hu.memLp_w21Rep

/-- Inequality `\eqref{thesecond}`: for `u ∈ 𝒜`,
`∫₀^∞ |u(t)|^2 e^{-t} dt ≤ 2 |u(0)|^2 + 8 |u'(0)|^2 + 16 ∫₀^∞ |u''(t)|^2 e^{-t} dt`. -/
theorem IsAdmissible.integral_norm_w21Rep_sq_mul_exp_le
    {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsAdmissible u) :
    ∫ t in Ioi (0 : ℝ), ‖w21Rep u t‖ ^ 2 * Real.exp (-t) ≤
      2 * ‖w21TraceZero u‖ ^ 2 + 8 * ‖w21DerivTraceZero u‖ ^ 2 +
        16 * ∫ t in Ioi (0 : ℝ), ‖w21SecondDeriv u t‖ ^ 2 * Real.exp (-t) := by
  have h1 := (memLp_and_bound_w21Rep hu).2
  simp only [w21Rep_zero] at h1
  linarith [hu.integral_norm_w21FirstDerivRep_sq_mul_exp_le]

end Admissible
end Papers.arxiv_2304_15007
