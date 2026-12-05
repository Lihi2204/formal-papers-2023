module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamila Dębowska, Irina L. Nizhnik,
   "Spectral analysis of self-adjoint first order differential operators with nonlocal
   potentials", arXiv:2312.15775, https://arxiv.org/abs/2312.15775, DOI:
   https://doi.org/10.1007/s11253-025-02542-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15775.Common

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.Removable
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Whole-Line Sobolev Space, Trace Gluing, and Countable-Exception Constructors

Whole-line complex Sobolev space `H¹(ℝ) ⊆ L²(ℝ; ℂ)`, canonical globally continuous
representative vanishing at `±∞`, exact gluing characterization `ψ ∈ H¹(ℝ) ↔ ψ(-0) = ψ(+0)`
inside `H¹(ℝ \ {0})`, and countable-exception differentiability constructors on `ℝ \ {0}` and `ℝ`.

## Main declarations

* `Papers.«arxiv-2312.15775».IsInH1Real`, `Papers.«arxiv-2312.15775».h1RealSubmodule`,
  `Papers.«arxiv-2312.15775».realWeakDeriv`,
  `Papers.«arxiv-2312.15775».h1RealSubmodule_le_h1SplitSubmodule`,
  `Papers.«arxiv-2312.15775».realWeakDeriv_eq_splitWeakDeriv`: whole-line Sobolev subspace `H¹(ℝ)`
  and embedding into `H¹(ℝ \ {0})`.
* `Papers.«arxiv-2312.15775».realRep`, `Papers.«arxiv-2312.15775».realRep_ae_eq`,
  `Papers.«arxiv-2312.15775».mem_h1RealSubmodule_iff_trace_eq`: global continuous representative
  and trace-gluing theorem `ψ(-0) = ψ(+0)`.
* `Papers.«arxiv-2312.15775».isInH1Split_of_hasDerivAt_off_countable`,
  `Papers.«arxiv-2312.15775».isInH1Real_of_hasDerivAt_off_countable`: countable-exception
  derivative constructors on `ℝ \ {0}` and `ℝ`.

## Source correspondence

* Supports `paper_DN_en_05.tex` (`arXiv:2312.15775v1`, Sections 2–4
  `W_2^1(-∞, +∞)` domain characterization and piecewise-smooth constructors).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2312_15775

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology

private lemma locallyIntegrable_of_memLp_two {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {f : ℝ → ℂ} (hf : MemLp f 2 μ) : LocallyIntegrable f μ :=
  hf.locallyIntegrable one_le_two

private lemma intervalIntegrable_of_memLp_two {f : ℝ → ℂ} (hf : MemLp f 2 (volume : Measure ℝ))
    (a b : ℝ) : IntervalIntegrable f volume a b :=
  ((hf.locallyIntegrable one_le_two).integrableOn_isCompact isCompact_uIcc).intervalIntegrable

private lemma integrableOn_splitWeakDeriv_Ioo (ψ : h1SplitSubmodule) (a b : ℝ) :
    IntegrableOn (⇑(splitWeakDeriv ψ) : ℝ → ℂ) (Ioo a b) volume := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1
      (intervalIntegrable_of_memLp_two (Lp.memLp (splitWeakDeriv ψ)) a b)

private lemma restrict_splitOpens_eq :
    (volume : Measure ℝ).restrict (splitOpens : Set ℝ) = volume := by
  rw [coe_splitOpens, Measure.restrict_congr_set (ae_eq_univ.2 (by simp)), Measure.restrict_univ]

private lemma Ioo_subset_splitOpens_of_nonneg {a b : ℝ} (ha : 0 ≤ a) :
    (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ splitOpens := fun _ hx ↦
  ne_of_gt (ha.trans_lt hx.1)

private lemma Ioo_subset_splitOpens_of_nonpos {a b : ℝ} (hb : b ≤ 0) :
    (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ splitOpens := fun _ hx ↦
  ne_of_lt (hx.2.trans_le hb)

private lemma hasWeakLineDerivOn_add_top {ψ₁ ψ₂ g₁ g₂ : L2Real}
    (h₁ : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (⇑ψ₁) (⇑g₁) 1)
    (h₂ : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (⇑ψ₂) (⇑g₂) 1) :
    TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (⇑(ψ₁ + ψ₂)) (⇑(g₁ + g₂)) 1 :=
  ((h₁.add h₂).congr_ae (ae_restrict_of_ae (Lp.coeFn_add ψ₁ ψ₂).symm)).congr_ae_deriv
    (ae_restrict_of_ae (Lp.coeFn_add g₁ g₂).symm)

private lemma hasWeakLineDerivOn_smul_top (c : ℂ) {ψ g : L2Real}
    (h : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (⇑ψ) (⇑g) 1) :
    TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (⇑(c • ψ)) (⇑(c • g)) 1 :=
  (((h.clm_comp ((ContinuousLinearMap.mul ℝ ℂ) c)).congr_ae
    (ae_restrict_of_ae (Lp.coeFn_smul c ψ).symm))).congr_ae_deriv
    (ae_restrict_of_ae (Lp.coeFn_smul c g).symm)

/-! ### Whole-line Sobolev space `H¹(ℝ)` -/

section RealSobolev

/-- Membership predicate for the whole-line Sobolev space `H¹(ℝ)`. -/
def IsInH1Real (ψ : L2Real) : Prop :=
  ∃ g : L2Real, TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (⇑ψ) (⇑g) 1

/-- Definitional unfolding of `IsInH1Real`. -/
theorem isInH1Real_def (ψ : L2Real) :
    IsInH1Real ψ =
      (∃ g : L2Real, TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (⇑ψ) (⇑g) 1) := by
  rfl

@[simp, grind =] theorem isInH1Real_iff {ψ : L2Real} :
    IsInH1Real ψ ↔
      ∃ g : L2Real, TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (⇑ψ) (⇑g) 1 := Iff.rfl

private theorem has_zero_weak_top :
    ∃ g : L2Real, TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (⇑(0 : L2Real)) (⇑g) 1 :=
  ⟨0, ((TauCeti.hasWeakLineDerivOn_zero (μ := (volume : Measure ℝ))
    (Ω := (⊤ : Opens ℝ)) (v := (1 : ℝ))).congr_ae
    (ae_restrict_of_ae (Lp.coeFn_zero ℂ 2 volume).symm)).congr_ae_deriv
    (ae_restrict_of_ae (Lp.coeFn_zero ℂ 2 volume).symm)⟩

/-- The complex Sobolev subspace `H¹(ℝ) ⊆ L²(ℝ; ℂ)`. -/
def h1RealSubmodule : Submodule ℂ L2Real where
  carrier := {ψ | IsInH1Real ψ}
  zero_mem' := has_zero_weak_top
  add_mem' := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ↦ ⟨g₁ + g₂, hasWeakLineDerivOn_add_top h₁ h₂⟩
  smul_mem' := fun c _ ⟨g, h⟩ ↦ ⟨c • g, hasWeakLineDerivOn_smul_top c h⟩

/-- Definitional unfolding of `h1RealSubmodule`. -/
theorem h1RealSubmodule_def :
    (h1RealSubmodule : Set L2Real) = {ψ | IsInH1Real ψ} := by
  rfl

@[simp, grind =] theorem mem_h1RealSubmodule_iff {ψ : L2Real} :
    ψ ∈ h1RealSubmodule ↔ IsInH1Real ψ := Iff.rfl

/-- Whole-line Sobolev functions belong to the punctured-line Sobolev space:
`H¹(ℝ) ≤ H¹(ℝ \ {0})`. -/
theorem h1RealSubmodule_le_h1SplitSubmodule : h1RealSubmodule ≤ h1SplitSubmodule := by
  intro ψ hψ
  rw [mem_h1RealSubmodule_iff, isInH1Real_iff] at hψ
  rw [mem_h1SplitSubmodule_iff, isInH1Split_iff]
  obtain ⟨g, hg⟩ := hψ
  exact ⟨g, hg.mono le_top⟩

private theorem eq_of_hasWeakLineDerivOn_top {ψ g₁ g₂ : L2Real}
    (h₁ : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (⇑ψ) (⇑g₁) 1)
    (h₂ : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (⇑ψ) (⇑g₂) 1) :
    g₁ = g₂ := by
  refine Lp.ext ?_
  have hae := h₁.ae_eq h₂
  simpa only [Opens.coe_top, Measure.restrict_univ] using hae

/-- The weak derivative linear map `H¹(ℝ) →ₗ[ℂ] L²(ℝ; ℂ)`. -/
def realWeakDeriv : h1RealSubmodule →ₗ[ℂ] L2Real where
  toFun ψ := Classical.choose ψ.2
  map_add' ψ₁ ψ₂ :=
    eq_of_hasWeakLineDerivOn_top (Classical.choose_spec (ψ₁ + ψ₂).2)
      (hasWeakLineDerivOn_add_top (Classical.choose_spec ψ₁.2) (Classical.choose_spec ψ₂.2))
  map_smul' c ψ :=
    eq_of_hasWeakLineDerivOn_top (Classical.choose_spec (c • ψ).2)
      (hasWeakLineDerivOn_smul_top c (Classical.choose_spec ψ.2))

/-- Every element of `h1RealSubmodule` has `realWeakDeriv ψ` as its whole-line weak derivative. -/
theorem realWeakDeriv_hasWeakLineDerivOn (ψ : h1RealSubmodule) :
    TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤
      (⇑(ψ : L2Real)) (⇑(realWeakDeriv ψ)) 1 :=
  Classical.choose_spec ψ.2

/-- Uniqueness characterization of `realWeakDeriv`. -/
theorem realWeakDeriv_eq_of_hasWeakLineDerivOn {ψ : h1RealSubmodule} {g : L2Real}
    (hg : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (⇑(ψ : L2Real)) (⇑g) 1) :
    realWeakDeriv ψ = g :=
  eq_of_hasWeakLineDerivOn_top (realWeakDeriv_hasWeakLineDerivOn ψ) hg

/-- On `H¹(ℝ) ⊆ H¹(ℝ \ {0})`, `realWeakDeriv` coincides with `splitWeakDeriv`. -/
theorem realWeakDeriv_eq_splitWeakDeriv (ψ : h1RealSubmodule) :
    realWeakDeriv ψ = splitWeakDeriv ⟨(ψ : L2Real), h1RealSubmodule_le_h1SplitSubmodule ψ.2⟩ :=
  (splitWeakDeriv_eq_of_hasWeakLineDerivOn ((realWeakDeriv_hasWeakLineDerivOn ψ).mono le_top)).symm

end RealSobolev

/-! ### Continuous representative, trace gluing, and countable-exception constructors -/

section RealRepresentatives

private def realSeed (ψ : h1RealSubmodule) : ℂ :=
  Classical.choose ((realWeakDeriv_hasWeakLineDerivOn ψ).exists_ae_eq_add_intervalIntegral_top 0)

/-- Canonical globally continuous representative of `ψ ∈ H¹(ℝ)`. -/
def realRep (ψ : h1RealSubmodule) (x : ℝ) : ℂ :=
  realSeed ψ + ∫ t in (0 : ℝ)..x, (⇑(realWeakDeriv ψ) : ℝ → ℂ) t

/-- Integral representation from `0` for `realRep`. -/
theorem realRep_eq_zero_add (ψ : h1RealSubmodule) (x : ℝ) :
    realRep ψ x = realRep ψ 0 + ∫ t in (0 : ℝ)..x, (⇑(realWeakDeriv ψ) : ℝ → ℂ) t := by
  simp [realRep]

/-- `realRep ψ` is globally continuous on `ℝ`. -/
theorem continuous_realRep (ψ : h1RealSubmodule) : Continuous (realRep ψ) :=
  continuous_const.add
    (intervalIntegral.continuous_primitive
      (intervalIntegrable_of_memLp_two (Lp.memLp (realWeakDeriv ψ))) 0)

/-- `realRep ψ` agrees almost everywhere on `ℝ` with `ψ`. -/
theorem realRep_ae_eq (ψ : h1RealSubmodule) :
    realRep ψ =ᵐ[volume] (⇑(ψ : L2Real) : ℝ → ℂ) :=
  (Classical.choose_spec
    ((realWeakDeriv_hasWeakLineDerivOn ψ).exists_ae_eq_add_intervalIntegral_top 0)).symm

/-- Any globally continuous function agreeing a.e. with `ψ ∈ H¹(ℝ)` coincides everywhere with
`realRep ψ`. -/
theorem realRep_eq_of_continuous_ae_eq (ψ : h1RealSubmodule) {f : ℝ → ℂ}
    (hf : Continuous f) (hae : (⇑(ψ : L2Real) : ℝ → ℂ) =ᵐ[volume] f) (x : ℝ) :
    realRep ψ x = f x :=
  Measure.eq_of_ae_eq ((realRep_ae_eq ψ).trans hae) (continuous_realRep ψ) hf |> fun h ↦
    congrFun h x

/-- On `[a, b]`, `realRep ψ` belongs to `TauCeti.IsInH1Interval a b`. -/
theorem isInH1Interval_realRep (ψ : h1RealSubmodule) (a b : ℝ) :
    TauCeti.IsInH1Interval a b (realRep ψ) := by
  refine TauCeti.isInH1Interval_of_integral_eq_sub
    (continuous_realRep ψ).continuousOn
    ((Lp.memLp (realWeakDeriv ψ)).mono_measure Measure.restrict_le_self)
    fun t _ ↦ ?_
  have hint := intervalIntegrable_of_memLp_two (Lp.memLp (realWeakDeriv ψ))
  simp only [realRep, add_sub_add_left_eq_sub]
  exact (intervalIntegral.integral_interval_sub_left (hint 0 t) (hint 0 a)).symm

/-- `realRep ψ` restricts on `[0, ∞)` to `splitRightRep` of its inclusion in `H¹(ℝ \ {0})`. -/
theorem realRep_eq_splitRightRep (ψ : h1RealSubmodule) {x : ℝ} (hx : 0 ≤ x) :
    realRep ψ x =
      splitRightRep ⟨(ψ : L2Real), h1RealSubmodule_le_h1SplitSubmodule ψ.2⟩ x :=
  (splitRightRep_eq_of_continuousOn_ae_eq
    ⟨(ψ : L2Real), h1RealSubmodule_le_h1SplitSubmodule ψ.2⟩
    (continuous_realRep ψ).continuousOn (ae_restrict_of_ae (realRep_ae_eq ψ).symm) hx).symm

/-- `realRep ψ` restricts on `(-∞, 0]` to `splitLeftRep` of its inclusion in `H¹(ℝ \ {0})`. -/
theorem realRep_eq_splitLeftRep (ψ : h1RealSubmodule) {x : ℝ} (hx : x ≤ 0) :
    realRep ψ x =
      splitLeftRep ⟨(ψ : L2Real), h1RealSubmodule_le_h1SplitSubmodule ψ.2⟩ x :=
  (splitLeftRep_eq_of_continuousOn_ae_eq
    ⟨(ψ : L2Real), h1RealSubmodule_le_h1SplitSubmodule ψ.2⟩
    (continuous_realRep ψ).continuousOn (ae_restrict_of_ae (realRep_ae_eq ψ).symm) hx).symm

@[simp, grind =] theorem realRep_zero (x : ℝ) : realRep 0 x = 0 :=
  realRep_eq_of_continuous_ae_eq 0 continuous_const (Lp.coeFn_zero ℂ 2 volume) x

@[simp, grind =] theorem realRep_add (ψ₁ ψ₂ : h1RealSubmodule) (x : ℝ) :
    realRep (ψ₁ + ψ₂) x = realRep ψ₁ x + realRep ψ₂ x := by
  refine realRep_eq_of_continuous_ae_eq (ψ₁ + ψ₂)
    ((continuous_realRep ψ₁).add (continuous_realRep ψ₂)) ?_ x
  filter_upwards [Lp.coeFn_add (ψ₁ : L2Real) (ψ₂ : L2Real),
    realRep_ae_eq ψ₁, realRep_ae_eq ψ₂] with t ht h1 h2
  exact ht.trans (by simp [h1, h2])

@[simp, grind =] theorem realRep_neg (ψ : h1RealSubmodule) (x : ℝ) :
    realRep (-ψ) x = -realRep ψ x := by
  refine realRep_eq_of_continuous_ae_eq (-ψ) (continuous_realRep ψ).neg ?_ x
  filter_upwards [Lp.coeFn_neg (ψ : L2Real), realRep_ae_eq ψ] with t ht h1
  exact ht.trans (by simp [h1])

@[simp, grind =] theorem realRep_sub (ψ₁ ψ₂ : h1RealSubmodule) (x : ℝ) :
    realRep (ψ₁ - ψ₂) x = realRep ψ₁ x - realRep ψ₂ x := by
  rw [sub_eq_add_neg, realRep_add, realRep_neg, sub_eq_add_neg]

@[simp, grind =] theorem realRep_smul (c : ℂ) (ψ : h1RealSubmodule) (x : ℝ) :
    realRep (c • ψ) x = c * realRep ψ x := by
  refine realRep_eq_of_continuous_ae_eq (c • ψ)
    (continuous_const.mul (continuous_realRep ψ)) ?_ x
  filter_upwards [Lp.coeFn_smul c (ψ : L2Real), realRep_ae_eq ψ] with t ht h1
  exact ht.trans (by simp [h1])

/-- For `ψ ∈ H¹(ℝ)`, the left trace at `0` equals `realRep ψ 0`. -/
theorem splitTraceMinus_eq_realRep_zero (ψ : h1RealSubmodule) :
    splitTraceMinus ⟨(ψ : L2Real), h1RealSubmodule_le_h1SplitSubmodule ψ.2⟩ = realRep ψ 0 := by
  rw [splitTraceMinus_def]
  exact (realRep_eq_splitLeftRep ψ le_rfl).symm

/-- For `ψ ∈ H¹(ℝ)`, the right trace at `0` equals `realRep ψ 0`. -/
theorem splitTracePlus_eq_realRep_zero (ψ : h1RealSubmodule) :
    splitTracePlus ⟨(ψ : L2Real), h1RealSubmodule_le_h1SplitSubmodule ψ.2⟩ = realRep ψ 0 := by
  rw [splitTracePlus_def]
  exact (realRep_eq_splitRightRep ψ le_rfl).symm

/-- Every `ψ ∈ H¹(ℝ)` vanishes at `+∞`. -/
theorem tendsto_realRep_atTop (ψ : h1RealSubmodule) :
    Tendsto (realRep ψ) atTop (𝓝 0) := by
  refine (tendsto_splitRightRep_atTop
    ⟨(ψ : L2Real), h1RealSubmodule_le_h1SplitSubmodule ψ.2⟩).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact (realRep_eq_splitRightRep ψ hx).symm

/-- Every `ψ ∈ H¹(ℝ)` vanishes at `-∞`. -/
theorem tendsto_realRep_atBot (ψ : h1RealSubmodule) :
    Tendsto (realRep ψ) atBot (𝓝 0) := by
  refine (tendsto_splitLeftRep_atBot
    ⟨(ψ : L2Real), h1RealSubmodule_le_h1SplitSubmodule ψ.2⟩).congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
  exact (realRep_eq_splitLeftRep ψ hx).symm

/-- **Exact gluing characterization of `H¹(ℝ)` inside `H¹(ℝ \ {0})`**: a function
`ψ ∈ H¹(ℝ \ {0})` lies in `H¹(ℝ)` if and only if its one-sided traces match (`ψ(-0) = ψ(+0)`). -/
theorem mem_h1RealSubmodule_iff_trace_eq {ψ : L2Real} :
    ψ ∈ h1RealSubmodule ↔
      ∃ h : ψ ∈ h1SplitSubmodule, splitTraceMinus ⟨ψ, h⟩ = splitTracePlus ⟨ψ, h⟩ := by
  constructor
  · intro hψ
    refine ⟨h1RealSubmodule_le_h1SplitSubmodule hψ, ?_⟩
    exact (splitTraceMinus_eq_realRep_zero ⟨ψ, hψ⟩).trans
      (splitTracePlus_eq_realRep_zero ⟨ψ, hψ⟩).symm
  · rintro ⟨hψ, htrace⟩
    set ψS : h1SplitSubmodule := ⟨ψ, hψ⟩
    set g : L2Real := splitWeakDeriv ψS
    refine ⟨g, TauCeti.hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, (locallyIntegrable_of_memLp_two (Lp.memLp ψ)).locallyIntegrableOn _,
        (locallyIntegrable_of_memLp_two (Lp.memLp g)).locallyIntegrableOn _, fun φ ↦ ?_⟩⟩
    let w : ℝ → ℂ := fun t ↦ if t ≤ 0 then splitLeftRep ψS t else splitRightRep ψS t
    have hw_ae : (⇑ψ : ℝ → ℂ) =ᵐ[volume] w := by
      have h0 : ({0} : Set ℝ)ᶜ = Iio 0 ∪ Ioi 0 := by ext t; exact ne_iff_lt_or_gt
      have hleft : (⇑ψ : ℝ → ℂ) =ᵐ[volume.restrict (Iio 0)] w := by
        filter_upwards [splitLeftRep_ae_eq ψS, ae_restrict_mem measurableSet_Iio] with t ht hlt
        simp only [w, hlt.le, ↓reduceIte]
        exact ht.symm
      have hright : (⇑ψ : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] w := by
        filter_upwards [splitRightRep_ae_eq ψS, ae_restrict_mem measurableSet_Ioi] with t ht hgt
        simp only [w, not_le.2 hgt, ↓reduceIte]
        exact ht.symm
      have hsplit_eq : (⇑ψ : ℝ → ℂ) =ᵐ[volume.restrict (splitOpens : Set ℝ)] w := by
        rw [coe_splitOpens, h0, EventuallyEq, ae_restrict_union_iff]
        exact ⟨hleft, hright⟩
      rwa [restrict_splitOpens_eq] at hsplit_eq
    obtain ⟨M, hM⟩ := φ.hasCompactSupport.bddAbove
    obtain ⟨m, hm⟩ := φ.hasCompactSupport.bddBelow
    let R : ℝ := max (max (-m) M) 0 + 1
    have hR : 0 < R := by linarith [le_max_right (max (-m) M) 0]
    have hsupp : tsupport (φ : ℝ → ℝ) ⊆ Ioo (-R) R := fun t ht ↦ by
      have hm1 := hm ht
      have hM1 := hM ht
      refine ⟨?_, ?_⟩
      · have : -R < m := by linarith [le_max_left (-m) M, le_max_left (max (-m) M) 0]
        linarith
      · have : M < R := by linarith [le_max_right (-m) M, le_max_left (max (-m) M) 0]
        linarith
    have hφ_negR : (φ : ℝ → ℝ) (-R) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ by linarith [(hsupp h).1]
    have hφ_posR : (φ : ℝ → ℝ) R = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ by linarith [(hsupp h).2]
    have hφ1 : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
    have hweakL := (splitWeakDeriv_hasWeakLineDerivOn ψS).mono
      (Ioo_subset_splitOpens_of_nonpos (a := -R) (b := 0) le_rfl)
    have hweakR := (splitWeakDeriv_hasWeakLineDerivOn ψS).mono
      (Ioo_subset_splitOpens_of_nonneg (a := 0) (b := R) le_rfl)
    have hibpL := hweakL.integral_deriv_smul_eq_sub
      (integrableOn_splitWeakDeriv_Ioo ψS (-R) 0)
      (continuous_splitLeftRep ψS).continuousOn
      (ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ht.2) (splitLeftRep_ae_eq ψS).symm)
      (by linarith : -R ≤ 0) hφ1
    have hibpR := hweakR.integral_deriv_smul_eq_sub
      (integrableOn_splitWeakDeriv_Ioo ψS 0 R)
      (continuous_splitRightRep ψS).continuousOn
      (ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ht.1) (splitRightRep_ae_eq ψS).symm)
      hR.le hφ1
    have hsum_L : ∫ t in (-R)..0, deriv (φ : ℝ → ℝ) t • w t =
        (φ : ℝ → ℝ) 0 • splitTraceMinus ψS - ∫ t in (-R)..0, (φ : ℝ → ℝ) t • (⇑g) t := by
      have hcongr : ∫ t in (-R)..0, deriv (φ : ℝ → ℝ) t • w t =
          ∫ t in (-R)..0, deriv (φ : ℝ → ℝ) t • splitLeftRep ψS t :=
        intervalIntegral.integral_congr_ae <| by
          filter_upwards with t ht
          rw [uIoc_of_le (by linarith : -R ≤ 0)] at ht
          simp only [w, ht.2, ↓reduceIte]
      rw [hcongr, hibpL, hφ_negR, zero_smul, sub_zero, ← splitTraceMinus_def]
    have hsum_R : ∫ t in (0 : ℝ)..R, deriv (φ : ℝ → ℝ) t • w t =
        -((φ : ℝ → ℝ) 0 • splitTracePlus ψS) - ∫ t in (0 : ℝ)..R, (φ : ℝ → ℝ) t • (⇑g) t := by
      have hcongr : ∫ t in (0 : ℝ)..R, deriv (φ : ℝ → ℝ) t • w t =
          ∫ t in (0 : ℝ)..R, deriv (φ : ℝ → ℝ) t • splitRightRep ψS t :=
        intervalIntegral.integral_congr_ae <| by
          filter_upwards with t ht
          rw [uIoc_of_le hR.le] at ht
          simp only [w, not_le.2 ht.1, ↓reduceIte]
      rw [hcongr, hibpR, hφ_posR, zero_smul, zero_sub, ← splitTracePlus_def]
    have hint1 : IntervalIntegrable (fun t ↦ deriv (φ : ℝ → ℝ) t • w t) volume (-R) 0 := by
      refine (intervalIntegrable_congr (fun t ht ↦ ?_)).2
        (((hφ1.continuous_deriv le_rfl).smul (continuous_splitLeftRep ψS)).intervalIntegrable
          (-R) 0)
      rw [uIoc_of_le (by linarith : -R ≤ 0)] at ht
      simp only [w, ht.2, ↓reduceIte]
      rfl
    have hint2 : IntervalIntegrable (fun t ↦ deriv (φ : ℝ → ℝ) t • w t) volume 0 R := by
      refine (intervalIntegrable_congr (fun t ht ↦ ?_)).2
        (((hφ1.continuous_deriv le_rfl).smul (continuous_splitRightRep ψS)).intervalIntegrable
          0 R)
      rw [uIoc_of_le hR.le] at ht
      simp only [w, not_le.2 ht.1, ↓reduceIte]
      rfl
    have hint_g1 : IntervalIntegrable (fun t ↦ (φ : ℝ → ℝ) t • (⇑g : ℝ → ℂ) t) volume (-R) 0 :=
      (intervalIntegrable_of_memLp_two (Lp.memLp g) (-R) 0).continuousOn_smul
        φ.contDiff.continuous.continuousOn
    have hint_g2 : IntervalIntegrable (fun t ↦ (φ : ℝ → ℝ) t • (⇑g : ℝ → ℂ) t) volume 0 R :=
      (intervalIntegrable_of_memLp_two (Lp.memLp g) 0 R).continuousOn_smul
        φ.contDiff.continuous.continuousOn
    have hsupp_d : Function.support (fun t ↦ deriv (φ : ℝ → ℝ) t • w t) ⊆ Ioc (-R) R := by
      intro t ht
      rw [Function.mem_support] at ht
      have hdt : deriv (φ : ℝ → ℝ) t ≠ 0 := fun h ↦ ht (by simp [h])
      exact Ioo_subset_Ioc_self (hsupp (support_deriv_subset hdt))
    have hsupp_g : Function.support (fun t ↦ (φ : ℝ → ℝ) t • (⇑g : ℝ → ℂ) t) ⊆ Ioc (-R) R := by
      intro t ht
      rw [Function.mem_support] at ht
      have hpt : (φ : ℝ → ℝ) t ≠ 0 := fun h ↦ ht (by simp [h])
      exact Ioo_subset_Ioc_self (hsupp (subset_closure hpt))
    have hae_dφ : (fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 • (⇑ψ : ℝ → ℂ) t) =ᵐ[volume]
        fun t ↦ deriv (φ : ℝ → ℝ) t • w t := by
      filter_upwards [hw_ae] with t ht
      simp [ht]
    rw [integral_congr_ae hae_dφ, ← intervalIntegral.integral_eq_integral_of_support_subset hsupp_d,
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hsum_L, hsum_R, htrace]
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp_g,
      ← intervalIntegral.integral_add_adjacent_intervals hint_g1 hint_g2]
    abel_nf

private lemma hasWeakLineDerivOn_of_off_countable {Ω : Opens ℝ} {f f' : ℝ → ℂ} {s : Set ℝ}
    (hf_mem : MemLp f 2 (volume : Measure ℝ)) (hf'_mem : MemLp f' 2 (volume : Measure ℝ))
    (hf_cont : ContinuousOn f Ω) (hs : s.Countable)
    (hd : ∀ t ∈ ((Ω : Set ℝ) \ s), HasDerivAt f (f' t) t) :
    TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) Ω
      (⇑(hf_mem.toLp f)) (⇑(hf'_mem.toLp f')) 1 := by
  have hU_loc : LocallyIntegrableOn
      (fun t ↦ ContinuousLinearMap.smulRightL ℝ ℝ ℂ (ContinuousLinearMap.id ℝ ℝ) (f' t))
      Ω volume :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℂ (ContinuousLinearMap.id ℝ ℝ)).locallyIntegrableOn_comp
      ((locallyIntegrable_of_memLp_two hf'_mem).locallyIntegrableOn _)
  have hweak := (TauCeti.hasWeakFDerivOn_iff.1
    (TauCeti.hasWeakFDerivOn_of_hasFDerivAt_off_countable hs hf_cont hU_loc
      fun t ht ↦ (hd t ht).hasFDerivAt)) 1
  refine (hweak.congr_ae (ae_restrict_of_ae hf_mem.coeFn_toLp.symm)).congr_ae_deriv ?_
  filter_upwards [ae_restrict_of_ae hf'_mem.coeFn_toLp] with t ht
  rw [ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, one_smul]
  exact ht.symm

private lemma continuousOn_splitOpens_of {f : ℝ → ℂ}
    (hfL : ContinuousOn f (Iio 0)) (hfR : ContinuousOn f (Ioi 0)) :
    ContinuousOn f splitOpens := by
  rw [coe_splitOpens, show ({0} : Set ℝ)ᶜ = Iio 0 ∪ Ioi 0 from by ext t; exact ne_iff_lt_or_gt]
  exact hfL.union_of_isOpen hfR isOpen_Iio isOpen_Ioi

/-- Countable-exception constructor for `H¹(ℝ \ {0})`: if `f, f' ∈ L²(ℝ)`, `f` is continuous on
`(-∞, 0)` and `(0, ∞)`, and `HasDerivAt f (f' t) t` off a countable set `s`, then
`f ∈ H¹(ℝ \ {0})`. -/
theorem isInH1Split_of_hasDerivAt_off_countable {f f' : ℝ → ℂ} {s : Set ℝ}
    (hf_mem : MemLp f 2 (volume : Measure ℝ)) (hf'_mem : MemLp f' 2 (volume : Measure ℝ))
    (hfL : ContinuousOn f (Iio 0)) (hfR : ContinuousOn f (Ioi 0))
    (hs : s.Countable) (hd : ∀ t ∈ (({0} : Set ℝ)ᶜ \ s), HasDerivAt f (f' t) t) :
    hf_mem.toLp f ∈ h1SplitSubmodule :=
  mem_h1SplitSubmodule_iff.2 <| isInH1Split_iff.2
    ⟨hf'_mem.toLp f', hasWeakLineDerivOn_of_off_countable hf_mem hf'_mem
      (continuousOn_splitOpens_of hfL hfR) hs hd⟩

/-- Weak-derivative formula for `isInH1Split_of_hasDerivAt_off_countable`. -/
theorem splitWeakDeriv_of_hasDerivAt_off_countable {f f' : ℝ → ℂ} {s : Set ℝ}
    (hf_mem : MemLp f 2 (volume : Measure ℝ)) (hf'_mem : MemLp f' 2 (volume : Measure ℝ))
    (hfL : ContinuousOn f (Iio 0)) (hfR : ContinuousOn f (Ioi 0))
    (hs : s.Countable) (hd : ∀ t ∈ (({0} : Set ℝ)ᶜ \ s), HasDerivAt f (f' t) t) :
    splitWeakDeriv
        ⟨hf_mem.toLp f, isInH1Split_of_hasDerivAt_off_countable hf_mem hf'_mem hfL hfR hs hd⟩ =
      hf'_mem.toLp f' :=
  splitWeakDeriv_eq_of_hasWeakLineDerivOn
    (hasWeakLineDerivOn_of_off_countable hf_mem hf'_mem
      (continuousOn_splitOpens_of hfL hfR) hs hd)

/-- Countable-exception constructor for `H¹(ℝ)`: if `f, f' ∈ L²(ℝ)`, `f` is continuous on `ℝ`,
and `HasDerivAt f (f' t) t` off a countable set `s`, then `f ∈ H¹(ℝ)`. -/
theorem isInH1Real_of_hasDerivAt_off_countable {f f' : ℝ → ℂ} {s : Set ℝ}
    (hf_mem : MemLp f 2 (volume : Measure ℝ)) (hf'_mem : MemLp f' 2 (volume : Measure ℝ))
    (hf_cont : Continuous f) (hs : s.Countable)
    (hd : ∀ t ∉ s, HasDerivAt f (f' t) t) :
    hf_mem.toLp f ∈ h1RealSubmodule :=
  ⟨hf'_mem.toLp f', hasWeakLineDerivOn_of_off_countable (Ω := (⊤ : Opens ℝ))
    hf_mem hf'_mem hf_cont.continuousOn hs fun t ⟨_, hts⟩ ↦ hd t hts⟩

/-- Weak-derivative formula for `isInH1Real_of_hasDerivAt_off_countable`. -/
theorem realWeakDeriv_of_hasDerivAt_off_countable {f f' : ℝ → ℂ} {s : Set ℝ}
    (hf_mem : MemLp f 2 (volume : Measure ℝ)) (hf'_mem : MemLp f' 2 (volume : Measure ℝ))
    (hf_cont : Continuous f) (hs : s.Countable)
    (hd : ∀ t ∉ s, HasDerivAt f (f' t) t) :
    realWeakDeriv
        ⟨hf_mem.toLp f, isInH1Real_of_hasDerivAt_off_countable hf_mem hf'_mem hf_cont hs hd⟩ =
      hf'_mem.toLp f' :=
  realWeakDeriv_eq_of_hasWeakLineDerivOn
    (hasWeakLineDerivOn_of_off_countable (Ω := (⊤ : Opens ℝ))
      hf_mem hf'_mem hf_cont.continuousOn hs fun t ⟨_, hts⟩ ↦ hd t hts)

end RealRepresentatives

end

end Papers.arxiv_2312_15775
