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

public import PaperLib.Analysis.Sobolev.IntervalComplex
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-!
# Shared Functional-Analytic Spaces and Punctured-Line Sobolev Domain

Canonical Hilbert spaces `L²(ℝ; ℂ)` and `L²((0, 1); ℂ)`, sesquilinear pairing bridges,
distributional first-order Sobolev space `H¹(ℝ \ {0})`, one-sided continuous representatives,
boundary traces `ψ(-0)` and `ψ(+0)`, and decay at `±∞` for `arXiv:2312.15775`.

## Main declarations

* `Papers.«arxiv-2312.15775».L2Real`, `Papers.«arxiv-2312.15775».unitMeasure`,
  `Papers.«arxiv-2312.15775».L2Unit`, `Papers.«arxiv-2312.15775».splitOpens`,
  `Papers.«arxiv-2312.15775».unitOpens`: canonical Hilbert spaces `L²(ℝ; ℂ)` and
  `L²((0, 1); ℂ)` and open domains `ℝ \ {0}` and `(0, 1)`.
* `Papers.«arxiv-2312.15775».integral_mul_star_eq_inner`,
  `Papers.«arxiv-2312.15775».unitIntegral_mul_star_eq_inner`,
  `Papers.«arxiv-2312.15775».l2IntervalPairing_eq_inner`: bridges between sesquilinear pairing
  integrals `∫ u * conj v` and Mathlib's `⟪v, u⟫_ℂ`.
* `Papers.«arxiv-2312.15775».IsInH1Split`, `Papers.«arxiv-2312.15775».h1SplitSubmodule`,
  `Papers.«arxiv-2312.15775».splitWeakDeriv`, `Papers.«arxiv-2312.15775».splitLeftRep`,
  `Papers.«arxiv-2312.15775».splitRightRep`, `Papers.«arxiv-2312.15775».splitTraceMinus`,
  `Papers.«arxiv-2312.15775».splitTracePlus`: punctured-line Sobolev space `H¹(ℝ \ {0})`, weak
  derivative, one-sided continuous representatives vanishing at `±∞`, and traces `ψ(-0)`, `ψ(+0)`.

## Source correspondence

* Supports `paper_DN_en_05.tex` (`arXiv:2312.15775v1`, Sections 2–6
  Hilbert spaces and `H¹(ℝ \ {0})` boundary traces at `x = 0`).
-/

public section

namespace Papers.arxiv_2312_15775

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology

/-! ### Canonical Hilbert spaces and open domains -/

/-- The complex Hilbert space `L²(ℝ; ℂ)` with respect to Lebesgue measure. -/
abbrev L2Real : Type := Lp ℂ 2 (volume : Measure ℝ)

/-- Lebesgue measure restricted to the open unit interval `(0, 1)`. -/
abbrev unitMeasure : Measure ℝ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)

/-- The complex Hilbert space `L²((0, 1); ℂ)` with respect to Lebesgue measure on `(0, 1)`. -/
abbrev L2Unit : Type := Lp ℂ 2 unitMeasure

/-- The punctured real line `Ω = ℝ \ {0}` as an open subset of `ℝ`. -/
@[expose] def splitOpens : Opens ℝ := ⟨({0} : Set ℝ)ᶜ, isOpen_compl_singleton⟩

/-- Definitional unfolding of `splitOpens`. -/
theorem splitOpens_def : splitOpens = ⟨({0} : Set ℝ)ᶜ, isOpen_compl_singleton⟩ := rfl

@[simp, grind =] theorem coe_splitOpens : (splitOpens : Set ℝ) = ({0} : Set ℝ)ᶜ := rfl

@[simp, grind =] theorem mem_splitOpens_iff {x : ℝ} : x ∈ splitOpens ↔ x ≠ 0 := Iff.rfl

/-- The open unit interval `Ω = (0, 1)` as an open subset of `ℝ`. -/
@[expose] def unitOpens : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- Definitional unfolding of `unitOpens`. -/
theorem unitOpens_def : unitOpens = ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ := rfl

@[simp, grind =] theorem coe_unitOpens : (unitOpens : Set ℝ) = Ioo (0 : ℝ) 1 := rfl

@[simp, grind =] theorem mem_unitOpens_iff {x : ℝ} : x ∈ unitOpens ↔ x ∈ Ioo (0 : ℝ) 1 := Iff.rfl

private lemma restrict_splitOpens_eq :
    (volume : Measure ℝ).restrict (splitOpens : Set ℝ) = volume := by
  rw [coe_splitOpens, Measure.restrict_congr_set (ae_eq_univ.2 (by simp)), Measure.restrict_univ]

private lemma intervalIntegrable_of_memLp_two {f : ℝ → ℂ} (hf : MemLp f 2 (volume : Measure ℝ))
    (a b : ℝ) : IntervalIntegrable f volume a b :=
  ((hf.locallyIntegrable one_le_two).integrableOn_isCompact isCompact_uIcc).intervalIntegrable

private lemma integrableOn_Ioo_of_memLp_two {f : ℝ → ℂ} (hf : MemLp f 2 (volume : Measure ℝ))
    (a b : ℝ) : IntegrableOn f (Ioo a b) volume := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1
      (intervalIntegrable_of_memLp_two hf a b)

private lemma memLp_star_of_memLp {μ : Measure ℝ} {g : ℝ → ℂ} (hg : MemLp g 2 μ) :
    MemLp (fun y ↦ star (g y)) 2 μ := by
  have hm : AEStronglyMeasurable (fun y ↦ star (g y)) μ :=
    Complex.conjCLE.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq_norm hm).2 <| by
    simpa only [norm_star] using (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg

private lemma hasWeakLineDerivOn_add_lp {μ : Measure ℝ}
    {Ω : Opens ℝ} {ψ₁ ψ₂ g₁ g₂ : Lp ℂ 2 μ}
    (h₁ : TauCeti.HasWeakLineDerivOn μ Ω (⇑ψ₁) (⇑g₁) 1)
    (h₂ : TauCeti.HasWeakLineDerivOn μ Ω (⇑ψ₂) (⇑g₂) 1) :
    TauCeti.HasWeakLineDerivOn μ Ω (⇑(ψ₁ + ψ₂)) (⇑(g₁ + g₂)) 1 :=
  ((h₁.add h₂).congr_ae (ae_restrict_of_ae (Lp.coeFn_add ψ₁ ψ₂).symm)).congr_ae_deriv
    (ae_restrict_of_ae (Lp.coeFn_add g₁ g₂).symm)

private lemma hasWeakLineDerivOn_smul_lp {μ : Measure ℝ}
    {Ω : Opens ℝ} (c : ℂ) {ψ g : Lp ℂ 2 μ}
    (h : TauCeti.HasWeakLineDerivOn μ Ω (⇑ψ) (⇑g) 1) :
    TauCeti.HasWeakLineDerivOn μ Ω (⇑(c • ψ)) (⇑(c • g)) 1 :=
  (((h.clm_comp ((ContinuousLinearMap.mul ℝ ℂ) c)).congr_ae
    (ae_restrict_of_ae (Lp.coeFn_smul c ψ).symm))).congr_ae_deriv
    (ae_restrict_of_ae (Lp.coeFn_smul c g).symm)

/-! ### Inner product and sesquilinear integral bridges -/

section Pairings

/-- On `L²(ℝ; ℂ)`, `∫ x, u x * star (v x)` agrees with Mathlib's `⟪v, u⟫_ℂ`. -/
theorem integral_mul_star_eq_inner (u v : L2Real) :
    ∫ x : ℝ, (u : ℝ → ℂ) x * star ((v : ℝ → ℂ) x) = ⟪v, u⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, Complex.star_def]

/-- On `L²((0, 1); ℂ)`, `∫ x in 0..1, u x * star (v x)` agrees with Mathlib's `⟪v, u⟫_ℂ`. -/
theorem unitIntegral_mul_star_eq_inner (u v : L2Unit) :
    ∫ x in (0 : ℝ)..1, (u : ℝ → ℂ) x * star ((v : ℝ → ℂ) x) = ⟪v, u⟫_ℂ := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, L2.inner_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, Complex.star_def]

/-- On `L²((0, 1); ℂ)`, `TauCeti.l2IntervalPairing 0 1 ⇑u ⇑v` equals `⟪v, u⟫_ℂ`. -/
theorem l2IntervalPairing_eq_inner (u v : L2Unit) :
    TauCeti.l2IntervalPairing 0 1 (u : ℝ → ℂ) (v : ℝ → ℂ) = ⟪v, u⟫_ℂ := by
  rw [TauCeti.l2IntervalPairing_apply, unitIntegral_mul_star_eq_inner]

end Pairings

/-! ### Punctured-line Sobolev space `H¹(ℝ \ {0})` -/

section SplitSobolev

/-- Membership predicate for the punctured-line Sobolev space `H¹(ℝ \ {0})`. -/
def IsInH1Split (ψ : L2Real) : Prop :=
  ∃ g : L2Real, TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) splitOpens (⇑ψ) (⇑g) 1

/-- Definitional unfolding of `IsInH1Split`. -/
theorem isInH1Split_def (ψ : L2Real) :
    IsInH1Split ψ =
      (∃ g : L2Real, TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) splitOpens (⇑ψ) (⇑g) 1) := by
  rfl

@[simp, grind =] theorem isInH1Split_iff {ψ : L2Real} :
    IsInH1Split ψ ↔
      ∃ g : L2Real, TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) splitOpens (⇑ψ) (⇑g) 1 :=
  Iff.rfl

private theorem has_zero_weak_split :
    ∃ g : L2Real,
      TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) splitOpens (⇑(0 : L2Real)) (⇑g) 1 :=
  ⟨0, ((TauCeti.hasWeakLineDerivOn_zero (μ := (volume : Measure ℝ))
    (Ω := splitOpens) (v := (1 : ℝ))).congr_ae
    (ae_restrict_of_ae (Lp.coeFn_zero ℂ 2 volume).symm)).congr_ae_deriv
    (ae_restrict_of_ae (Lp.coeFn_zero ℂ 2 volume).symm)⟩

/-- The complex Sobolev subspace `H¹(ℝ \ {0}) ⊆ L²(ℝ; ℂ)`. -/
def h1SplitSubmodule : Submodule ℂ L2Real where
  carrier := {ψ | IsInH1Split ψ}
  zero_mem' := has_zero_weak_split
  add_mem' := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ↦ ⟨g₁ + g₂, hasWeakLineDerivOn_add_lp h₁ h₂⟩
  smul_mem' := fun c _ ⟨g, h⟩ ↦ ⟨c • g, hasWeakLineDerivOn_smul_lp c h⟩

/-- Definitional unfolding of `h1SplitSubmodule`. -/
theorem h1SplitSubmodule_def :
    (h1SplitSubmodule : Set L2Real) = {ψ | IsInH1Split ψ} := by
  rfl

@[simp, grind =] theorem mem_h1SplitSubmodule_iff {ψ : L2Real} :
    ψ ∈ h1SplitSubmodule ↔ IsInH1Split ψ := Iff.rfl

private theorem eq_of_hasWeakLineDerivOn_splitOpens {ψ g₁ g₂ : L2Real}
    (h₁ : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) splitOpens (⇑ψ) (⇑g₁) 1)
    (h₂ : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) splitOpens (⇑ψ) (⇑g₂) 1) :
    g₁ = g₂ := by
  refine Lp.ext ?_
  have hae := h₁.ae_eq h₂
  rwa [restrict_splitOpens_eq] at hae

/-- The weak derivative linear map `H¹(ℝ \ {0}) →ₗ[ℂ] L²(ℝ; ℂ)`. -/
def splitWeakDeriv : h1SplitSubmodule →ₗ[ℂ] L2Real where
  toFun ψ := Classical.choose ψ.2
  map_add' ψ₁ ψ₂ :=
    eq_of_hasWeakLineDerivOn_splitOpens (Classical.choose_spec (ψ₁ + ψ₂).2)
      (hasWeakLineDerivOn_add_lp (Classical.choose_spec ψ₁.2) (Classical.choose_spec ψ₂.2))
  map_smul' c ψ :=
    eq_of_hasWeakLineDerivOn_splitOpens (Classical.choose_spec (c • ψ).2)
      (hasWeakLineDerivOn_smul_lp c (Classical.choose_spec ψ.2))

/-- Every element of `h1SplitSubmodule` has `splitWeakDeriv ψ` as its weak derivative on
`splitOpens`. -/
theorem splitWeakDeriv_hasWeakLineDerivOn (ψ : h1SplitSubmodule) :
    TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) splitOpens
      (⇑(ψ : L2Real)) (⇑(splitWeakDeriv ψ)) 1 :=
  Classical.choose_spec ψ.2

/-- Uniqueness characterization of `splitWeakDeriv`. -/
theorem splitWeakDeriv_eq_of_hasWeakLineDerivOn {ψ : h1SplitSubmodule} {g : L2Real}
    (hg : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) splitOpens (⇑(ψ : L2Real)) (⇑g) 1) :
    splitWeakDeriv ψ = g :=
  eq_of_hasWeakLineDerivOn_splitOpens (splitWeakDeriv_hasWeakLineDerivOn ψ) hg

end SplitSobolev

/-! ### One-sided continuous representatives, traces, and decay at infinity -/

section SplitRepresentatives

private lemma integrable_mul_star_of_memLp {μ : Measure ℝ} {f g : ℝ → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun t ↦ f t * star (g t)) μ :=
  hf.integrable_mul (memLp_star_of_memLp hg)

private lemma integrableOn_splitWeakDeriv_Ioo (ψ : h1SplitSubmodule) (a b : ℝ) :
    IntegrableOn (⇑(splitWeakDeriv ψ) : ℝ → ℂ) (Ioo a b) volume :=
  integrableOn_Ioo_of_memLp_two (Lp.memLp (splitWeakDeriv ψ)) a b

private lemma Ioo_subset_splitOpens_of_nonneg {a b : ℝ} (ha : 0 ≤ a) :
    (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ splitOpens := fun _ hx ↦
  ne_of_gt (ha.trans_lt hx.1)

private lemma Ioo_subset_splitOpens_of_nonpos {a b : ℝ} (hb : b ≤ 0) :
    (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ splitOpens := fun _ hx ↦
  ne_of_lt (hx.2.trans_le hb)

private lemma exists_rep_zero_one (ψ : h1SplitSubmodule) :
    ∃ v : ℝ → ℂ, ContinuousOn v (Icc 0 1) ∧
      (⇑(ψ : L2Real) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 1)] v :=
  ((splitWeakDeriv_hasWeakLineDerivOn ψ).mono
    (Ioo_subset_splitOpens_of_nonneg le_rfl)).exists_continuousOn_ae_eq
    (integrableOn_splitWeakDeriv_Ioo ψ 0 1)

private lemma exists_rep_neg_one_zero (ψ : h1SplitSubmodule) :
    ∃ v : ℝ → ℂ, ContinuousOn v (Icc (-1) 0) ∧
      (⇑(ψ : L2Real) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-1) 0)] v :=
  ((splitWeakDeriv_hasWeakLineDerivOn ψ).mono
    (Ioo_subset_splitOpens_of_nonpos le_rfl)).exists_continuousOn_ae_eq
    (integrableOn_splitWeakDeriv_Ioo ψ (-1) 0)

private def splitRightSeed (ψ : h1SplitSubmodule) : ℂ :=
  Classical.choose (exists_rep_zero_one ψ) 0

private def splitLeftSeed (ψ : h1SplitSubmodule) : ℂ :=
  Classical.choose (exists_rep_neg_one_zero ψ) 0

/-- Canonical continuous representative on `[0, ∞)` of `ψ ∈ H¹(ℝ \ {0})`. -/
def splitRightRep (ψ : h1SplitSubmodule) (x : ℝ) : ℂ :=
  splitRightSeed ψ + ∫ t in (0 : ℝ)..x, (⇑(splitWeakDeriv ψ) : ℝ → ℂ) t

/-- Integral representation from `0` for `splitRightRep`. -/
theorem splitRightRep_eq_zero_add (ψ : h1SplitSubmodule) (x : ℝ) :
    splitRightRep ψ x =
      splitRightRep ψ 0 + ∫ t in (0 : ℝ)..x, (⇑(splitWeakDeriv ψ) : ℝ → ℂ) t := by
  simp [splitRightRep]

/-- Canonical continuous representative on `(-∞, 0]` of `ψ ∈ H¹(ℝ \ {0})`. -/
def splitLeftRep (ψ : h1SplitSubmodule) (x : ℝ) : ℂ :=
  splitLeftSeed ψ + ∫ t in (0 : ℝ)..x, (⇑(splitWeakDeriv ψ) : ℝ → ℂ) t

/-- Integral representation from `0` for `splitLeftRep`. -/
theorem splitLeftRep_eq_zero_add (ψ : h1SplitSubmodule) (x : ℝ) :
    splitLeftRep ψ x =
      splitLeftRep ψ 0 + ∫ t in (0 : ℝ)..x, (⇑(splitWeakDeriv ψ) : ℝ → ℂ) t := by
  simp [splitLeftRep]

/-- `splitRightRep ψ` is globally continuous on `ℝ` (and hence on `[0, ∞)`). -/
theorem continuous_splitRightRep (ψ : h1SplitSubmodule) : Continuous (splitRightRep ψ) :=
  continuous_const.add
    (intervalIntegral.continuous_primitive
      (intervalIntegrable_of_memLp_two (Lp.memLp (splitWeakDeriv ψ))) 0)

/-- `splitLeftRep ψ` is globally continuous on `ℝ` (and hence on `(-∞, 0]`). -/
theorem continuous_splitLeftRep (ψ : h1SplitSubmodule) : Continuous (splitLeftRep ψ) :=
  continuous_const.add
    (intervalIntegral.continuous_primitive
      (intervalIntegrable_of_memLp_two (Lp.memLp (splitWeakDeriv ψ))) 0)

/-- `splitRightRep ψ` agrees almost everywhere on `(0, ∞)` with `ψ`. -/
theorem splitRightRep_ae_eq (ψ : h1SplitSubmodule) :
    splitRightRep ψ =ᵐ[volume.restrict (Ioi 0)] (⇑(ψ : L2Real) : ℝ → ℂ) := by
  let v₁ := Classical.choose (exists_rep_zero_one ψ)
  obtain ⟨hv₁_cont, hv₁_ae⟩ := Classical.choose_spec (exists_rep_zero_one ψ)
  have hIoi : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo (0 : ℝ) ((n : ℝ) + 1) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_gt x; ⟨n, hx, hn.trans (lt_add_one _)⟩,
      fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [hIoi, EventuallyEq, ae_restrict_iUnion_iff]
  intro n
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hw := ((splitWeakDeriv_hasWeakLineDerivOn ψ).mono
    (Ioo_subset_splitOpens_of_nonneg (a := 0) (b := (n : ℝ) + 1) le_rfl))
  obtain ⟨w, hw_cont, hw_ae⟩ :=
    hw.exists_continuousOn_ae_eq (integrableOn_splitWeakDeriv_Ioo ψ 0 ((n : ℝ) + 1))
  have hae01 : v₁ =ᵐ[volume.restrict (Icc 0 1)] w := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hv₁_ae.symm.trans (ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right (by linarith [n.cast_nonneg (α := ℝ)])) hw_ae)
  have h0_eq : w 0 = v₁ 0 :=
    (Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae01 hv₁_cont
      (hw_cont.mono (Icc_subset_Icc_right (by linarith [n.cast_nonneg (α := ℝ)])))
      ⟨le_rfl, zero_le_one⟩).symm
  filter_upwards [hw_ae, ae_restrict_mem measurableSet_Ioo] with t hwt ht
  have hftc := hw.integral_eq_sub (integrableOn_splitWeakDeriv_Ioo ψ 0 ((n : ℝ) + 1))
    hw_cont hw_ae ⟨le_rfl, hpos.le⟩ (Ioo_subset_Icc_self ht)
  rw [hwt]
  change splitRightSeed ψ + ∫ s in (0 : ℝ)..t, (⇑(splitWeakDeriv ψ) : ℝ → ℂ) s = w t
  change v₁ 0 + ∫ s in (0 : ℝ)..t, (⇑(splitWeakDeriv ψ) : ℝ → ℂ) s = w t
  rw [hftc, ← h0_eq]
  ring

/-- `splitLeftRep ψ` agrees almost everywhere on `(-∞, 0)` with `ψ`. -/
theorem splitLeftRep_ae_eq (ψ : h1SplitSubmodule) :
    splitLeftRep ψ =ᵐ[volume.restrict (Iio 0)] (⇑(ψ : L2Real) : ℝ → ℂ) := by
  let v₀ := Classical.choose (exists_rep_neg_one_zero ψ)
  obtain ⟨hv₀_cont, hv₀_ae⟩ := Classical.choose_spec (exists_rep_neg_one_zero ψ)
  have hIio : Iio (0 : ℝ) = ⋃ n : ℕ, Ioo (-((n : ℝ) + 1)) (0 : ℝ) := by
    ext x
    simp only [mem_Iio, mem_iUnion, mem_Ioo]
    refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx⟩ ↦ hx⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    exact ⟨n, by linarith, hx⟩
  rw [hIio, EventuallyEq, ae_restrict_iUnion_iff]
  intro n
  have hneg : -((n : ℝ) + 1) < (0 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
  have hle : -((n : ℝ) + 1) ≤ (-1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
  have hw := ((splitWeakDeriv_hasWeakLineDerivOn ψ).mono
    (Ioo_subset_splitOpens_of_nonpos (a := -((n : ℝ) + 1)) (b := 0) le_rfl))
  obtain ⟨w, hw_cont, hw_ae⟩ :=
    hw.exists_continuousOn_ae_eq (integrableOn_splitWeakDeriv_Ioo ψ (-((n : ℝ) + 1)) 0)
  have hae10 : v₀ =ᵐ[volume.restrict (Icc (-1) 0)] w := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hv₀_ae.symm.trans (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hle) hw_ae)
  have h0_eq : w 0 = v₀ 0 :=
    (Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (-1 : ℝ) ≠ 0) hae10 hv₀_cont
      (hw_cont.mono (Icc_subset_Icc_left hle)) ⟨by norm_num, le_rfl⟩).symm
  filter_upwards [hw_ae, ae_restrict_mem measurableSet_Ioo] with t hwt ht
  have hftc := hw.integral_eq_sub (integrableOn_splitWeakDeriv_Ioo ψ (-((n : ℝ) + 1)) 0)
    hw_cont hw_ae ⟨hneg.le, le_rfl⟩ (Ioo_subset_Icc_self ht)
  rw [hwt]
  change splitLeftSeed ψ + ∫ s in (0 : ℝ)..t, (⇑(splitWeakDeriv ψ) : ℝ → ℂ) s = w t
  change v₀ 0 + ∫ s in (0 : ℝ)..t, (⇑(splitWeakDeriv ψ) : ℝ → ℂ) s = w t
  rw [hftc, ← h0_eq]
  ring

/-- Any function continuous on `[0, ∞)` agreeing a.e. on `(0, ∞)` with `ψ` coincides with
`splitRightRep ψ` on `[0, ∞)`. -/
theorem splitRightRep_eq_of_continuousOn_ae_eq (ψ : h1SplitSubmodule) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ici 0))
    (hae : (⇑(ψ : L2Real) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] f) {x : ℝ} (hx : 0 ≤ x) :
    splitRightRep ψ x = f x := by
  have hIcc : Icc 0 (x + 1) ⊆ Ici 0 := fun _ ht ↦ ht.1
  have hae' : splitRightRep ψ =ᵐ[volume.restrict (Icc 0 (x + 1))] f := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ht.1) ((splitRightRep_ae_eq ψ).trans hae)
  exact Measure.eqOn_Icc_of_ae_eq volume (by linarith : (0 : ℝ) ≠ x + 1) hae'
    (continuous_splitRightRep ψ).continuousOn (hf.mono hIcc) ⟨hx, by linarith⟩

/-- Any function continuous on `(-∞, 0]` agreeing a.e. on `(-∞, 0)` with `ψ` coincides with
`splitLeftRep ψ` on `(-∞, 0]`. -/
theorem splitLeftRep_eq_of_continuousOn_ae_eq (ψ : h1SplitSubmodule) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Iic 0))
    (hae : (⇑(ψ : L2Real) : ℝ → ℂ) =ᵐ[volume.restrict (Iio 0)] f) {x : ℝ} (hx : x ≤ 0) :
    splitLeftRep ψ x = f x := by
  have hIcc : Icc (x - 1) 0 ⊆ Iic 0 := fun _ ht ↦ ht.2
  have hae' : splitLeftRep ψ =ᵐ[volume.restrict (Icc (x - 1) 0)] f := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ht.2) ((splitLeftRep_ae_eq ψ).trans hae)
  exact Measure.eqOn_Icc_of_ae_eq volume (by linarith : x - 1 ≠ (0 : ℝ)) hae'
    (continuous_splitLeftRep ψ).continuousOn (hf.mono hIcc) ⟨by linarith, hx⟩

/-- For any `a, b : ℝ`, `splitRightRep ψ` belongs to `TauCeti.IsInH1Interval a b`. -/
theorem isInH1Interval_splitRightRep (ψ : h1SplitSubmodule) {a b : ℝ} :
    TauCeti.IsInH1Interval a b (splitRightRep ψ) := by
  refine TauCeti.isInH1Interval_of_integral_eq_sub
    (continuous_splitRightRep ψ).continuousOn
    ((Lp.memLp (splitWeakDeriv ψ)).mono_measure Measure.restrict_le_self)
    fun t _ ↦ ?_
  have hint : ∀ u v, IntervalIntegrable (⇑(splitWeakDeriv ψ) : ℝ → ℂ) volume u v :=
    intervalIntegrable_of_memLp_two (Lp.memLp (splitWeakDeriv ψ))
  simp only [splitRightRep, add_sub_add_left_eq_sub]
  exact (intervalIntegral.integral_interval_sub_left (hint 0 t) (hint 0 a)).symm

/-- For any `a, b : ℝ`, `splitLeftRep ψ` belongs to `TauCeti.IsInH1Interval a b`. -/
theorem isInH1Interval_splitLeftRep (ψ : h1SplitSubmodule) {a b : ℝ} :
    TauCeti.IsInH1Interval a b (splitLeftRep ψ) := by
  refine TauCeti.isInH1Interval_of_integral_eq_sub
    (continuous_splitLeftRep ψ).continuousOn
    ((Lp.memLp (splitWeakDeriv ψ)).mono_measure Measure.restrict_le_self)
    fun t _ ↦ ?_
  have hint : ∀ u v, IntervalIntegrable (⇑(splitWeakDeriv ψ) : ℝ → ℂ) volume u v :=
    intervalIntegrable_of_memLp_two (Lp.memLp (splitWeakDeriv ψ))
  simp only [splitLeftRep, add_sub_add_left_eq_sub]
  exact (intervalIntegral.integral_interval_sub_left (hint 0 t) (hint 0 a)).symm

/-- On `(a, b) ⊆ (0, ∞)`, `deriv (splitRightRep ψ)` agrees a.e. with `splitWeakDeriv ψ`. -/
theorem deriv_splitRightRep_ae_eq (ψ : h1SplitSubmodule) {a b : ℝ} (ha : 0 ≤ a) :
    deriv (splitRightRep ψ) =ᵐ[volume.restrict (Ioo a b)] (⇑(splitWeakDeriv ψ) : ℝ → ℂ) := by
  have hw := ((splitWeakDeriv_hasWeakLineDerivOn ψ).mono
    (Ioo_subset_splitOpens_of_nonneg (b := b) ha)).congr_ae
    (ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ha.trans_lt ht.1)
      (splitRightRep_ae_eq ψ).symm)
  exact ((isInH1Interval_splitRightRep ψ).ae_eq_deriv hw).symm

/-- On `(a, b) ⊆ (-∞, 0)`, `deriv (splitLeftRep ψ)` agrees a.e. with `splitWeakDeriv ψ`. -/
theorem deriv_splitLeftRep_ae_eq (ψ : h1SplitSubmodule) {a b : ℝ} (hb : b ≤ 0) :
    deriv (splitLeftRep ψ) =ᵐ[volume.restrict (Ioo a b)] (⇑(splitWeakDeriv ψ) : ℝ → ℂ) := by
  have hw := ((splitWeakDeriv_hasWeakLineDerivOn ψ).mono
    (Ioo_subset_splitOpens_of_nonpos (a := a) hb)).congr_ae
    (ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ht.2.trans_le hb)
      (splitLeftRep_ae_eq ψ).symm)
  exact ((isInH1Interval_splitLeftRep ψ).ae_eq_deriv hw).symm

/-- Left-hand trace `ψ(-0)` at `0` for `ψ ∈ H¹(ℝ \ {0})`. -/
def splitTraceMinus : h1SplitSubmodule →ₗ[ℂ] ℂ where
  toFun ψ := splitLeftRep ψ 0
  map_add' ψ₁ ψ₂ := by
    refine splitLeftRep_eq_of_continuousOn_ae_eq (ψ₁ + ψ₂)
      ((continuous_splitLeftRep ψ₁).add (continuous_splitLeftRep ψ₂)).continuousOn ?_ le_rfl
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (ψ₁ : L2Real) (ψ₂ : L2Real)),
      splitLeftRep_ae_eq ψ₁, splitLeftRep_ae_eq ψ₂] with t ht h1 h2
    exact ht.trans (by simp [h1, h2])
  map_smul' c ψ := by
    change splitLeftRep (c • ψ) 0 = c * splitLeftRep ψ 0
    refine splitLeftRep_eq_of_continuousOn_ae_eq (c • ψ)
      ((continuous_const.mul (continuous_splitLeftRep ψ)).continuousOn) ?_ le_rfl
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (ψ : L2Real)),
      splitLeftRep_ae_eq ψ] with t ht h1
    exact ht.trans (by simp [h1])

/-- Definitional unfolding of `splitTraceMinus`. -/
theorem splitTraceMinus_def (ψ : h1SplitSubmodule) :
    splitTraceMinus ψ = splitLeftRep ψ 0 := by
  rfl

/-- Right-hand trace `ψ(+0)` at `0` for `ψ ∈ H¹(ℝ \ {0})`. -/
def splitTracePlus : h1SplitSubmodule →ₗ[ℂ] ℂ where
  toFun ψ := splitRightRep ψ 0
  map_add' ψ₁ ψ₂ := by
    refine splitRightRep_eq_of_continuousOn_ae_eq (ψ₁ + ψ₂)
      ((continuous_splitRightRep ψ₁).add (continuous_splitRightRep ψ₂)).continuousOn ?_ le_rfl
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (ψ₁ : L2Real) (ψ₂ : L2Real)),
      splitRightRep_ae_eq ψ₁, splitRightRep_ae_eq ψ₂] with t ht h1 h2
    exact ht.trans (by simp [h1, h2])
  map_smul' c ψ := by
    change splitRightRep (c • ψ) 0 = c * splitRightRep ψ 0
    refine splitRightRep_eq_of_continuousOn_ae_eq (c • ψ)
      ((continuous_const.mul (continuous_splitRightRep ψ)).continuousOn) ?_ le_rfl
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (ψ : L2Real)),
      splitRightRep_ae_eq ψ] with t ht h1
    exact ht.trans (by simp [h1])

/-- Definitional unfolding of `splitTracePlus`. -/
theorem splitTracePlus_def (ψ : h1SplitSubmodule) :
    splitTracePlus ψ = splitRightRep ψ 0 := by
  rfl

/-- Identifying `splitTraceMinus ψ` from any continuous representative on `(-∞, 0]`. -/
theorem splitTraceMinus_eq_of_continuousOn_ae_eq (ψ : h1SplitSubmodule) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Iic 0))
    (hae : (⇑(ψ : L2Real) : ℝ → ℂ) =ᵐ[volume.restrict (Iio 0)] f) :
    splitTraceMinus ψ = f 0 :=
  splitLeftRep_eq_of_continuousOn_ae_eq ψ hf hae le_rfl

/-- Identifying `splitTracePlus ψ` from any continuous representative on `[0, ∞)`. -/
theorem splitTracePlus_eq_of_continuousOn_ae_eq (ψ : h1SplitSubmodule) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ici 0))
    (hae : (⇑(ψ : L2Real) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] f) :
    splitTracePlus ψ = f 0 :=
  splitRightRep_eq_of_continuousOn_ae_eq ψ hf hae le_rfl

/-- `splitLeftRep ψ x` approaches `splitTraceMinus ψ` as `x → 0⁻`. -/
theorem tendsto_splitLeftRep_nhdsLT_zero (ψ : h1SplitSubmodule) :
    Tendsto (splitLeftRep ψ) (𝓝[<] 0) (𝓝 (splitTraceMinus ψ)) :=
  (continuous_splitLeftRep ψ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- `splitRightRep ψ x` approaches `splitTracePlus ψ` as `x → 0⁺`. -/
theorem tendsto_splitRightRep_nhdsGT_zero (ψ : h1SplitSubmodule) :
    Tendsto (splitRightRep ψ) (𝓝[>] 0) (𝓝 (splitTracePlus ψ)) :=
  (continuous_splitRightRep ψ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma norm_sq_complex_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

private lemma integrableOn_splitRightRep_sq (ψ : h1SplitSubmodule) :
    IntegrableOn (fun x ↦ ‖splitRightRep ψ x‖ ^ 2) (Ioi 0) volume := by
  have hsq : IntegrableOn (fun x ↦ ‖(⇑(ψ : L2Real) : ℝ → ℂ) x‖ ^ 2) (Ioi 0) volume :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1
      (Lp.memLp (ψ : L2Real))).integrableOn
  refine hsq.congr_fun_ae ?_
  filter_upwards [splitRightRep_ae_eq ψ] with x hx
  simp [hx]

private lemma integrableOn_splitLeftRep_sq (ψ : h1SplitSubmodule) :
    IntegrableOn (fun x ↦ ‖splitLeftRep ψ x‖ ^ 2) (Iic 0) volume := by
  have hsq : IntegrableOn (fun x ↦ ‖(⇑(ψ : L2Real) : ℝ → ℂ) x‖ ^ 2) (Iic 0) volume :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1
      (Lp.memLp (ψ : L2Real))).integrableOn
  have hae : (fun x ↦ ‖(⇑(ψ : L2Real) : ℝ → ℂ) x‖ ^ 2) =ᵐ[volume.restrict (Iic 0)]
      fun x ↦ ‖splitLeftRep ψ x‖ ^ 2 := by
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
    filter_upwards [splitLeftRep_ae_eq ψ] with x hx
    simp [hx]
  exact hsq.congr_fun_ae hae

private lemma norm_sq_sub_eq_two_integral_re {a b : ℝ} {u g : ℝ → ℂ} (hab : a ≤ b)
    (hu : TauCeti.IsInH1Interval a b u)
    (hd : deriv u =ᵐ[volume.restrict (Ioo a b)] g) :
    ‖u b‖ ^ 2 - ‖u a‖ ^ 2 = 2 * ∫ t in a..b, (g t * star (u t)).re := by
  have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star hab hu hu
  have hd_ae : ∀ᵐ t ∂volume.restrict (Ioc a b),
      deriv u t * star (u t) + u t * star (deriv u t) = ((2 * (g t * star (u t)).re : ℝ) : ℂ) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [hd] with t ht
    rw [ht]
    have hconj : u t * star (g t) = star (g t * star (u t)) := by simp [mul_comm]
    rw [hconj]
    apply Complex.ext <;> simp <;> ring
  have hsum : (∫ t in a..b, deriv u t * star (u t)) + ∫ t in a..b, u t * star (deriv u t) =
      ∫ t in a..b, (deriv u t * star (u t) + u t * star (deriv u t)) := by
    rw [← intervalIntegral.integral_add]
    · exact TauCeti.intervalIntegrable_mul_star_of_isInL2Interval hab
        (TauCeti.isInL2Interval_iff.2 hu.memLp_deriv) hu.isInL2Interval
    · exact TauCeti.intervalIntegrable_mul_star_of_isInL2Interval hab
        hu.isInL2Interval (TauCeti.isInL2Interval_iff.2 hu.memLp_deriv)
  have hc : u b * star (u b) - u a * star (u a) = ((‖u b‖ ^ 2 - ‖u a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← norm_sq_complex_eq_mul_star, ← norm_sq_complex_eq_mul_star, Complex.ofReal_sub]
  have hre_int : ∫ t in a..b, (deriv u t * star (u t) + u t * star (deriv u t)) =
      ((2 * ∫ t in a..b, (g t * star (u t)).re : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hab, integral_congr_ae hd_ae,
      ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_ofReal,
      Complex.ofReal_mul, intervalIntegral.integral_const_mul]
    simp
  have hre : ((2 * ∫ t in a..b, (g t * star (u t)).re : ℝ) : ℂ) =
      ((‖u b‖ ^ 2 - ‖u a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hre_int, ← hsum, hibp, hc]
  exact (Complex.ofReal_injective hre).symm

/-- Every `ψ ∈ H¹(ℝ \ {0})` has vanishing canonical representative at `+∞`. -/
theorem tendsto_splitRightRep_atTop (ψ : h1SplitSubmodule) :
    Tendsto (splitRightRep ψ) atTop (𝓝 0) := by
  set u := splitRightRep ψ
  set g := (⇑(splitWeakDeriv ψ) : ℝ → ℂ)
  have hint_prod : IntegrableOn (fun t ↦ (g t * star (u t)).re) (Ioi 0) volume := by
    have hmem : MemLp u 2 (volume.restrict (Ioi 0)) :=
      ((Lp.memLp (ψ : L2Real)).mono_measure Measure.restrict_le_self).ae_eq
        (splitRightRep_ae_eq ψ).symm
    have hg : MemLp g 2 (volume.restrict (Ioi 0)) :=
      (Lp.memLp (splitWeakDeriv ψ)).mono_measure Measure.restrict_le_self
    exact Complex.reCLM.integrable_comp (integrable_mul_star_of_memLp hg hmem)
  let L : ℝ := ‖u 0‖ ^ 2 + 2 * ∫ t in Ioi (0 : ℝ), (g t * star (u t)).re
  have hsq : Tendsto (fun x ↦ ‖u x‖ ^ 2) atTop (𝓝 L) := by
    refine (tendsto_const_nhds.add ((intervalIntegral_tendsto_integral_Ioi 0
      hint_prod tendsto_id).const_mul 2)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    dsimp only [id_eq]
    linarith [norm_sq_sub_eq_two_integral_re hx (isInH1Interval_splitRightRep ψ)
      (deriv_splitRightRep_ae_eq ψ le_rfl)]
  have hL0 : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne (ge_of_tendsto' hsq fun _ ↦ sq_nonneg _) (Ne.symm hne)
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hsq.eventually (Ioi_mem_nhds (half_lt_self hL_pos)))
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ L / 2) (Ioi (max M 0)) volume := by
      refine ((integrableOn_splitRightRep_sq ψ).mono_set
        (Ioi_subset_Ioi (le_max_right M 0))).mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (half_pos hL_pos).le]
      exact (hM x ((le_max_left M 0).trans hx.le)).le
    have hlt := ((integrable_const_iff.1 hconst_int).resolve_left
      (half_pos hL_pos).ne').measure_univ_lt_top
    rw [Measure.restrict_apply_univ] at hlt
    exact hlt.ne (by simp)
  rw [hL0] at hsq
  exact tendsto_zero_iff_norm_tendsto_zero.2 <| by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq

/-- Every `ψ ∈ H¹(ℝ \ {0})` has vanishing canonical representative at `-∞`. -/
theorem tendsto_splitLeftRep_atBot (ψ : h1SplitSubmodule) :
    Tendsto (splitLeftRep ψ) atBot (𝓝 0) := by
  set u := splitLeftRep ψ
  set g := (⇑(splitWeakDeriv ψ) : ℝ → ℂ)
  have hint_prod : IntegrableOn (fun t ↦ (g t * star (u t)).re) (Iic 0) volume := by
    have hae : u =ᵐ[volume.restrict (Iic 0)] (⇑(ψ : L2Real) : ℝ → ℂ) := by
      rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
      exact splitLeftRep_ae_eq ψ
    have hmem : MemLp u 2 (volume.restrict (Iic 0)) :=
      ((Lp.memLp (ψ : L2Real)).mono_measure Measure.restrict_le_self).ae_eq hae.symm
    have hg : MemLp g 2 (volume.restrict (Iic 0)) :=
      (Lp.memLp (splitWeakDeriv ψ)).mono_measure Measure.restrict_le_self
    exact Complex.reCLM.integrable_comp (integrable_mul_star_of_memLp hg hmem)
  let L : ℝ := ‖u 0‖ ^ 2 - 2 * ∫ t in Iic (0 : ℝ), (g t * star (u t)).re
  have hsq : Tendsto (fun x ↦ ‖u x‖ ^ 2) atBot (𝓝 L) := by
    refine (tendsto_const_nhds.sub ((intervalIntegral_tendsto_integral_Iic 0
      hint_prod tendsto_id).const_mul 2)).congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    dsimp only [id_eq]
    linarith [norm_sq_sub_eq_two_integral_re hx (isInH1Interval_splitLeftRep ψ)
      (deriv_splitLeftRep_ae_eq ψ le_rfl)]
  have hL0 : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne (ge_of_tendsto' hsq fun _ ↦ sq_nonneg _) (Ne.symm hne)
    obtain ⟨M, hM⟩ := eventually_atBot.1 (hsq.eventually (Ioi_mem_nhds (half_lt_self hL_pos)))
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ L / 2) (Iic (min M 0)) volume := by
      refine ((integrableOn_splitLeftRep_sq ψ).mono_set
        (Iic_subset_Iic.2 (min_le_right M 0))).mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      rw [Real.norm_of_nonneg (half_pos hL_pos).le]
      exact (hM x (hx.trans (min_le_left M 0))).le
    have hlt := ((integrable_const_iff.1 hconst_int).resolve_left
      (half_pos hL_pos).ne').measure_univ_lt_top
    rw [Measure.restrict_apply_univ] at hlt
    exact hlt.ne (by simp)
  rw [hL0] at hsq
  exact tendsto_zero_iff_norm_tendsto_zero.2 <| by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq

end SplitRepresentatives

end

end Papers.arxiv_2312_15775
