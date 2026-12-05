module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos García-Meixide, Marcos Matabuena,
   "Causal survival embeddings: non-parametric counterfactual inference under censoring",
   arXiv:2306.11704, https://arxiv.org/abs/2306.11704, DOI:
   https://doi.org/10.1177/09622802241311455. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11704.Embeddings
public import PaperLib.Optimization.VariationalAnalysis.ClarkeRegularity
public import PaperLib.Analysis.BoundedVariation.BanachAlgebra.Ring
public import PaperLib.Probability.SkorokhodSpace.CompactifiedReal
public import PaperLib.Probability.Concentration.StochasticLittleO
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Order.LeftRightLim
public import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Hadamard Differentiability, Repaired Lemma 6, and Functional Delta Tightness

This module formalizes Section 5.1 (`Chapter1.tex` lines 635--703) of *Causal survival embeddings:
non-parametric counterfactual inference under censoring* (`arXiv:2306.11704v1`) under standard Lean
axioms:

- Definition 10 (`Chapter1.tex` L650--663): isometric embedding `C(EReal, ℝ) →ₗᵢ[ℝ] CadlagEReal`,
  interval spaces `continuousIccSet ⊆ cadlagIccSet ⊆ boundedIccSet`, `bvERealSet`, `bvIccSet`,
  `bvKernelSet`, `cadlagL2Set`, and Assumption `(i)` sufficiency.
- Càdlàg measurability (`isCadlag_stronglyMeasurable`, `isCadlag_stronglyMeasurable_leftLim`) and
  step-function approximation (`cadlag_step_approx`).
- Repaired Lemma 6 (`Chapter1.tex` L667--698, Erratum 7 sharp repair): both BV-norm Fréchet /
  Hadamard differentiability (`hasHadamardDerivAt_rkhsStieltjesOp`) and uniform-norm tangential
  Hadamard differentiability (`hadamard_tangential_rkhsStieltjesInt`) under `BoundedVariationOn`
  of `x ↦ RKHS.kerFun H x 1` on `[a, b]` (with concrete witness `BVFeatRKHS` in
  `Papers.arxiv_2306_11704.FunctionalDelta`).
- The Hadamard chain rule, reciprocal `B ↦ 1/B`, and IPCW `O_p(n^{-1/2})` rates are formalized
  downstream in `FunctionalDelta.lean` and `CovarianceAsymptotics.lean`.

## Formalization Notes

- `Chapter1.tex` L667--669 (Erratum 7): uniform-norm Hadamard differentiability of
  `(A, B) ↦ ∫ k(·, x) A(x) dB(x)` requires `BoundedVariationOn (fun x ↦ RKHS.kerFun H x 1)` on
  `[a, b]`; `hadamard_tangential_rkhsStieltjesInt` includes this sharp hypothesis.
-/

namespace Papers.arxiv_2306_11704

public section

open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap Set
open scoped ENNReal NNReal Topology InnerProductSpace ProbabilityTheory

/-! ### Section 5.1: Function Spaces (Definition 10) and Càdlàg Approximation -/

section Def10Spaces

/-- Isometric linear embedding of `C(EReal, ℝ)` (`C[-∞, ∞]`) into `CadlagEReal` (`D[-∞, ∞]`). -/
noncomputable def contERealToCadlag : C(EReal, ℝ) →ₗᵢ[ℝ] CadlagEReal where
  toFun f := ⟨f, f.continuous.isCadlagEReal⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := le_antisymm
    ((CadlagEReal.norm_le_iff).mpr fun x ↦ f.norm_coe_le_norm x)
    ((ContinuousMap.norm_le _ (CadlagEReal.norm_nonneg _)).mpr fun x ↦
      (⟨f, f.continuous.isCadlagEReal⟩ : CadlagEReal).abs_apply_le_norm x)

/-- Definitional equality for `contERealToCadlag`. -/
theorem contERealToCadlag_def (f : C(EReal, ℝ)) :
    (contERealToCadlag f : EReal → ℝ) = f := by rfl

@[simp, grind =]
theorem contERealToCadlag_apply (f : C(EReal, ℝ)) (x : EReal) :
    contERealToCadlag f x = f x := by rfl

/-- Set `C[a, b]` of real functions continuous on `[a, b]`. -/
def continuousIccSet (a b : ℝ) : Set (ℝ → ℝ) := {z | ContinuousOn z (Set.Icc a b)}

theorem continuousIccSet_def (a b : ℝ) :
    continuousIccSet a b = {z | ContinuousOn z (Set.Icc a b)} := by rfl

@[simp, grind =]
theorem mem_continuousIccSet_iff (a b : ℝ) (z : ℝ → ℝ) :
    z ∈ continuousIccSet a b ↔ ContinuousOn z (Set.Icc a b) := Iff.rfl

/-- Set `D[a, b]` of real functions càdlàg on `[a, b]`. -/
def cadlagIccSet (a b : ℝ) : Set (ℝ → ℝ) := {z | IsCadlag (fun x : Set.Icc a b ↦ z x)}

theorem cadlagIccSet_def (a b : ℝ) :
    cadlagIccSet a b = {z | IsCadlag (fun x : Set.Icc a b ↦ z x)} := by rfl

@[simp, grind =]
theorem mem_cadlagIccSet_iff (a b : ℝ) (z : ℝ → ℝ) :
    z ∈ cadlagIccSet a b ↔ IsCadlag (fun x : Set.Icc a b ↦ z x) := Iff.rfl

/-- Set `ℓ^∞[a, b]` of real functions bounded on `[a, b]`. -/
def boundedIccSet (a b : ℝ) : Set (ℝ → ℝ) := {z | Bornology.IsBounded (z '' Set.Icc a b)}

theorem boundedIccSet_def (a b : ℝ) :
    boundedIccSet a b = {z | Bornology.IsBounded (z '' Set.Icc a b)} := by rfl

@[simp, grind =]
theorem mem_boundedIccSet_iff (a b : ℝ) (z : ℝ → ℝ) :
    z ∈ boundedIccSet a b ↔ Bornology.IsBounded (z '' Set.Icc a b) := Iff.rfl

/-- Uniform supremum norm `‖z‖_{[a, b]}` on `[a, b]`. -/
noncomputable def unifNormIcc (a b : ℝ) (z : ℝ → ℝ) : ℝ := ⨆ x : Set.Icc a b, |z x|

theorem unifNormIcc_def (a b : ℝ) (z : ℝ → ℝ) :
    unifNormIcc a b z = ⨆ x : Set.Icc a b, |z x| := by rfl

/-- `C[a, b] ⊂ D[a, b]`: every continuous function on `[a, b]` is càdlàg on `[a, b]`. -/
theorem continuousIccSet_subset_cadlagIccSet (a b : ℝ) :
    continuousIccSet a b ⊆ cadlagIccSet a b := fun _ hz ↦
  (continuousOn_iff_continuous_domRestrict.mp hz).isCadlag

/-- `D[a, b] ⊂ ℓ^∞[a, b]`: every càdlàg function on compact `[a, b]` is uniformly bounded. -/
theorem cadlagIccSet_subset_boundedIccSet (a b : ℝ) :
    cadlagIccSet a b ⊆ boundedIccSet a b := fun z hz ↦ by
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hbd := isBounded_image_of_isCadlag_of_isCompact hz isCompact_univ
  rw [Set.image_univ] at hbd
  change Bornology.IsBounded (Set.range (z ∘ Subtype.val)) at hbd
  rwa [Set.range_comp, Subtype.range_coe] at hbd

/-- Restricting `z : CadlagEReal` along `(↑) : ℝ → EReal` yields a càdlàg function on `ℝ`. -/
theorem isCadlag_coe_cadlagEReal (z : CadlagEReal) : IsCadlag (fun x : ℝ ↦ z (x : EReal)) := by
  have hcoe : Continuous (fun x : ℝ ↦ (x : EReal)) := continuous_coe_real_ereal
  refine ⟨fun x ↦ (z.isCadlag.tendsto_nhdsGT (EReal.coe_ne_top x)).comp ?_, fun x ↦ ?_⟩
  · exact tendsto_nhdsWithin_iff.mpr ⟨hcoe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hy ↦ EReal.coe_lt_coe_iff.mpr (mem_Ioi.mp hy)⟩
  · obtain ⟨L, hL⟩ := z.isCadlag.exists_tendsto_nhdsLT (EReal.coe_ne_bot x)
    exact ⟨L, hL.comp (tendsto_nhdsWithin_iff.mpr ⟨hcoe.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun _ hy ↦
        EReal.coe_lt_coe_iff.mpr (mem_Iio.mp hy)⟩)⟩

private noncomputable def approxRightReal (m : ℕ) (x : ℝ) : ℝ :=
  (((Int.floor (x * (2 : ℝ) ^ m) : ℤ) : ℝ) + 1) / (2 : ℝ) ^ m

private lemma tendsto_approxRightReal (x : ℝ) :
    Tendsto (fun m : ℕ ↦ approxRightReal m x) atTop (𝓝[>] x) := by
  have hlt : ∀ m, x < approxRightReal m x := fun m ↦
    (lt_div_iff₀ (by positivity)).mpr (Int.lt_floor_add_one (x * (2 : ℝ) ^ m))
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_iff_dist_tendsto_zero.mpr ?_, .of_forall hlt⟩
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1))
  have hfl := Int.floor_le (x * (2 : ℝ) ^ m)
  have hdiv : (((Int.floor (x * (2 : ℝ) ^ m) : ℤ) : ℝ) + 1) / (2 : ℝ) ^ m ≤
      (x * (2 : ℝ) ^ m + 1) / (2 : ℝ) ^ m := by gcongr
  have hne : ((2 : ℝ) ^ m) ≠ 0 := by positivity
  have h2 : approxRightReal m x ≤ x + (1 / 2 : ℝ) ^ m := by
    calc approxRightReal m x ≤ (x * (2 : ℝ) ^ m + 1) / (2 : ℝ) ^ m := hdiv
      _ = x + (1 / 2 : ℝ) ^ m := by
        rw [add_div, mul_div_cancel_right₀ x hne, div_pow, one_pow]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hlt m).le)]
  linarith

/-- Every càdlàg real function `f : ℝ → ℝ` is strongly measurable. -/
theorem isCadlag_stronglyMeasurable {f : ℝ → ℝ} (hf : IsCadlag f) : StronglyMeasurable f := by
  have hfl : ∀ m : ℕ, Measurable (fun x : ℝ ↦ Int.floor (x * (2 : ℝ) ^ m)) := fun m s _ ↦ by
    rw [← Set.biUnion_preimage_singleton]
    refine MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ ?_
    have hpre : (fun x : ℝ ↦ Int.floor (x * (2 : ℝ) ^ m)) ⁻¹' {k} =
        (fun x : ℝ ↦ x * (2 : ℝ) ^ m) ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Int.floor_eq_iff, Set.mem_Ico]
    rw [hpre]
    exact (measurable_id.mul_const ((2 : ℝ) ^ m)) measurableSet_Ico
  exact stronglyMeasurable_of_tendsto atTop (f := fun m x ↦ f (approxRightReal m x))
    (fun m ↦ StronglyMeasurable.of_discrete.comp_measurable
      (f := fun k : ℤ ↦ f (((k : ℝ) + 1) / ((2 : ℝ) ^ m))) (hfl m))
    (tendsto_pi_nhds.mpr fun x ↦ (hf.isRightContinuous x).tendsto.comp (tendsto_approxRightReal x))

/-- The strict left-limit function `f.leftLim` of a càdlàg function `f : ℝ → ℝ` is strongly
measurable. -/
theorem isCadlag_stronglyMeasurable_leftLim {f : ℝ → ℝ} (hf : IsCadlag f) :
    StronglyMeasurable f.leftLim := by
  have hm := isCadlag_stronglyMeasurable hf
  have htend : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine stronglyMeasurable_of_tendsto atTop (f := fun n : ℕ ↦ fun x : ℝ ↦ f (x - (n + 1 : ℝ)⁻¹))
    (fun n ↦ (hm.measurable.comp (measurable_id.sub measurable_const)).stronglyMeasurable)
    (tendsto_pi_nhds.mpr fun x ↦ (hf.tendsto_nhdsLT_leftLim x).comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [one_div] using (tendsto_const_nhds (x := x)).sub htend,
        .of_forall fun _ ↦ sub_lt_self _ (by positivity)⟩))

/-- For any right-continuous function `f : ℝ → E` into a `T2Space`, `f.rightLim x = f x`. -/
theorem isCadlag_rightLim_eq {E : Type*} [TopologicalSpace E] [T2Space E]
    {f : ℝ → E} (hf : IsCadlag f) (x : ℝ) : f.rightLim x = f x := by
  have : (𝓝[>] x).NeBot := nhdsGT_neBot_of_exists_gt ⟨x + 1, lt_add_one x⟩
  exact _root_.rightLim_eq_of_tendsto (hf.isRightContinuous x).tendsto

/-- Greedy step-function partition lemma for any `IsCadlag` function `f : ℝ → ℝ` on `[a, b]`. -/
theorem cadlag_step_approx {f : ℝ → ℝ} (hf : IsCadlag f) {a b : ℝ} (hab : a ≤ b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (p c : ℕ → ℝ), p 0 = a ∧ p m = b ∧ (∀ j < m, p j < p (j + 1)) ∧
      ∀ j < m, ∀ x ∈ Set.Ioo (p j) (p (j + 1)), |f x - c j| ≤ ε := by
  let P (t : ℝ) : Prop := a ≤ t ∧ t ≤ b ∧ ∃ (m : ℕ) (p c : ℕ → ℝ), p 0 = a ∧ p m = t ∧
    (∀ j < m, p j < p (j + 1)) ∧ ∀ j < m, ∀ x ∈ Set.Ioo (p j) (p (j + 1)), |f x - c j| ≤ ε
  have extP : ∀ {t t' : ℝ}, t < t' → t' ≤ b → P t →
      (∃ c' : ℝ, ∀ x ∈ Set.Ioo t t', |f x - c'| ≤ ε) → P t' := by
    intro t t' htt' ht'b ⟨hat, _, m, p, c, hp0, hpm, hp_mono, hstep⟩ ⟨c', hc'⟩
    refine ⟨hat.trans htt'.le, ht'b, m + 1, fun k ↦ if k ≤ m then p k else t',
      fun j ↦ if j < m then c j else c', by simp [hp0], by simp, fun j hj ↦ ?_, fun j hj x hx ↦ ?_⟩
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | rfl
      · simp only [hjm.le, ↓reduceIte, Nat.succ_le_of_lt hjm]; exact hp_mono j hjm
      · simp only [le_rfl, ↓reduceIte, Nat.add_one_le_iff, Nat.lt_irrefl, hpm]; exact htt'
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | rfl
      · simp only [hjm.le, ↓reduceIte, Nat.succ_le_of_lt hjm, hjm] at hx ⊢; exact hstep j hjm x hx
      · simp only [le_rfl, ↓reduceIte, Nat.add_one_le_iff, Nat.lt_irrefl, hpm] at hx ⊢
        exact hc' x hx
  let S : Set ℝ := {t | P t}
  have haS : a ∈ S := ⟨le_rfl, hab, 0, fun _ ↦ a, fun _ ↦ 0, rfl, rfl,
    fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ ht ↦ ht.2.1⟩
  let s : ℝ := sSup S
  have hsS : s ∈ S := by
    rcases eq_or_lt_of_le (le_csSup hS_bdd haS) with has_eq | has_lt
    · rw [show s = a from has_eq.symm]; exact haS
    · obtain ⟨δ, hδ, hδ_spec⟩ :=
        Metric.tendsto_nhdsWithin_nhds.mp (hf.tendsto_nhdsLT_leftLim s) ε hε
      obtain ⟨t, htS, ht_gt⟩ := (lt_csSup_iff hS_bdd ⟨a, haS⟩).mp
        (max_lt has_lt (sub_lt_self s (half_pos hδ)))
      rcases eq_or_lt_of_le (le_csSup hS_bdd htS) with hts_eq | hts
      · rw [show s = t from hts_eq.symm]; exact htS
      · refine extP hts (csSup_le ⟨a, haS⟩ fun _ ht ↦ ht.2.1) htS ⟨f.leftLim s, fun x hx ↦ ?_⟩
        refine (hδ_spec hx.2 ?_).le
        rw [Real.dist_eq, abs_sub_lt_iff]
        have := lt_of_le_of_lt (le_max_right a (s - δ / 2)) ht_gt
        constructor <;> linarith [hx.1, hx.2]
  suffices hsb : s = b by
    have hsS' := hsS
    rw [hsb] at hsS'
    exact hsS'.2.2
  by_contra hne
  have hsb_lt : s < b := lt_of_le_of_ne (csSup_le ⟨a, haS⟩ fun _ ht ↦ ht.2.1) hne
  obtain ⟨δ, hδ, hδ_spec⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hf.isRightContinuous s).tendsto ε hε
  let s' : ℝ := min b (s + δ / 2)
  have hss' : s < s' := lt_min hsb_lt (lt_add_of_pos_right s (half_pos hδ))
  have hs'S : s' ∈ S := extP hss' (min_le_left _ _) hsS ⟨f s, fun x hx ↦ by
    refine (hδ_spec hx.1 ?_).le
    rw [Real.dist_eq, abs_sub_lt_iff]
    have := min_le_right b (s + δ / 2)
    constructor <;> linarith [hx.1, hx.2]⟩
  exact hss'.not_ge (le_csSup hS_bdd hs'S)

/-- Set `BV_M[-∞, ∞]` of extended-real càdlàg functions with uniform norm and total variation at
most `M`. -/
def bvERealSet (M : ℝ) : Set CadlagEReal :=
  {z | ‖z‖ ≤ M ∧ eVariationOn (fun x : ℝ ↦ z (x : EReal)) Set.univ ≤ ENNReal.ofReal M}

theorem bvERealSet_def (M : ℝ) :
    bvERealSet M =
      {z | ‖z‖ ≤ M ∧ eVariationOn (fun x : ℝ ↦ z (x : EReal)) Set.univ ≤ ENNReal.ofReal M} := by
  rfl

@[simp, grind =]
theorem mem_bvERealSet_iff (M : ℝ) (z : CadlagEReal) :
    z ∈ bvERealSet M ↔
      ‖z‖ ≤ M ∧ eVariationOn (fun x : ℝ ↦ z (x : EReal)) Set.univ ≤ ENNReal.ofReal M :=
  Iff.rfl

/-- Set `BV_M[a, b]` of functions càdlàg on `[a, b]` bounded by `M` with variation on `[a, b]` at
most `M`. -/
def bvIccSet (a b M : ℝ) : Set (ℝ → ℝ) :=
  {z ∈ cadlagIccSet a b |
    (∀ x ∈ Set.Icc a b, |z x| ≤ M) ∧ eVariationOn z (Set.Icc a b) ≤ ENNReal.ofReal M}

theorem bvIccSet_def (a b M : ℝ) :
    bvIccSet a b M =
      {z ∈ cadlagIccSet a b |
        (∀ x ∈ Set.Icc a b, |z x| ≤ M) ∧ eVariationOn z (Set.Icc a b) ≤ ENNReal.ofReal M} := by
  rfl

@[simp, grind =]
theorem mem_bvIccSet_iff (a b M : ℝ) (z : ℝ → ℝ) :
    z ∈ bvIccSet a b M ↔
      z ∈ cadlagIccSet a b ∧ (∀ x ∈ Set.Icc a b, |z x| ≤ M) ∧
        eVariationOn z (Set.Icc a b) ≤ ENNReal.ofReal M :=
  Iff.rfl

/-- Set `BV¹_M[-∞, ∞]` of `BV_M` functions integrating the diagonal kernel `x ↦ k(x, x)` under
their variation measure `|dB|`. -/
def bvKernelSet (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℝ ℝ] (M : ℝ) : Set CadlagEReal :=
  {B ∈ bvERealSet M | ∃ hB : BoundedVariationOn (fun x : ℝ ↦ B (x : EReal)) Set.univ,
    Integrable (fun x : ℝ ↦ RKHS.kernel H x x 1) hB.vectorMeasure.variation}

theorem bvKernelSet_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℝ ℝ] (M : ℝ) :
    bvKernelSet H M =
      {B ∈ bvERealSet M | ∃ hB : BoundedVariationOn (fun x : ℝ ↦ B (x : EReal)) Set.univ,
        Integrable (fun x : ℝ ↦ RKHS.kernel H x x 1) hB.vectorMeasure.variation} := by
  rfl

@[simp, grind =]
theorem mem_bvKernelSet_iff (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℝ ℝ] (M : ℝ) (B : CadlagEReal) :
    B ∈ bvKernelSet H M ↔ B ∈ bvERealSet M ∧
      ∃ hB : BoundedVariationOn (fun x : ℝ ↦ B (x : EReal)) Set.univ,
        Integrable (fun x : ℝ ↦ RKHS.kernel H x x 1) hB.vectorMeasure.variation := Iff.rfl

/-- Set `D²` of càdlàg functions belonging to `L²(|dB|)` for every `B ∈ BV¹_M`. -/
def cadlagL2Set (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℝ ℝ] (M : ℝ) : Set CadlagEReal :=
  {A | ∀ B ∈ bvKernelSet H M, ∀ hB : BoundedVariationOn (fun x : ℝ ↦ B (x : EReal)) Set.univ,
    MemLp (fun x : ℝ ↦ A (x : EReal)) 2 hB.vectorMeasure.variation}

theorem cadlagL2Set_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℝ ℝ] (M : ℝ) :
    cadlagL2Set H M =
      {A | ∀ B ∈ bvKernelSet H M, ∀ hB : BoundedVariationOn (fun x : ℝ ↦ B (x : EReal)) Set.univ,
        MemLp (fun x : ℝ ↦ A (x : EReal)) 2 hB.vectorMeasure.variation} := by
  rfl

/-- **Assumption `(i)` sufficiency (`Chapter1.tex` L661--662)**: if `x ↦ k(x, x)` is measurable and
uniformly bounded by `Ck`, then `BV_M ⊆ BV¹_M` and `D² = D[-∞, ∞]`. -/
theorem assumption_i_implies_bvKernel_and_cadlagL2 (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℝ ℝ] (M Ck : ℝ)
    (hk_meas : Measurable (fun x : ℝ ↦ RKHS.kernel H x x 1))
    (hk_bd : ∀ x : ℝ, RKHS.kernel H x x 1 ≤ Ck) :
    bvERealSet M ⊆ bvKernelSet H M ∧ cadlagL2Set H M = Set.univ := by
  refine ⟨fun B hB ↦ ?_, ?_⟩
  · have hB_bv : BoundedVariationOn (fun x : ℝ ↦ B (x : EReal)) Set.univ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB.2
    refine ⟨hB, hB_bv, Integrable.of_bound hk_meas.aestronglyMeasurable (max Ck 0)
      (.of_forall fun x ↦ ?_)⟩
    rw [Real.norm_of_nonneg (rkhs_kernel_diag_nonneg H x)]
    exact (hk_bd x).trans (le_max_left _ _)
  · ext A
    simp only [cadlagL2Set_def, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro B _ hB
    exact MemLp.of_bound
      (isCadlag_stronglyMeasurable (isCadlag_coe_cadlagEReal A)).aestronglyMeasurable
      ‖A‖ (.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using A.abs_apply_le_norm (x : EReal))

end Def10Spaces

/-! ### Vector-Measure Linearity, `rkhsStieltjesOp`, and Repaired Lemma 6 -/

section RepairedLemma6

private lemma rightLim_eq_of_tendsto_real {E : Type*} [TopologicalSpace E] [T2Space E]
    {f : ℝ → E} {a : ℝ} {y : E} (h : Tendsto f (𝓝[>] a) (𝓝 y)) :
    Function.rightLim f a = y := by
  have : (𝓝[>] a).NeBot := nhdsGT_neBot_of_exists_gt ⟨a + 1, lt_add_one a⟩
  exact _root_.rightLim_eq_of_tendsto h

private lemma vectorMeasure_add {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f g : ℝ → E}
    (hf : BoundedVariationOn f Set.univ) (hg : BoundedVariationOn g Set.univ) :
    (BoundedVariationOn.add hf hg).vectorMeasure = hf.vectorMeasure + hg.vectorMeasure := by
  apply VectorMeasure.ext_of_Icc _ _ fun a b hab ↦ ?_
  rw [(BoundedVariationOn.add hf hg).vectorMeasure_Icc hab, add_apply,
    hf.vectorMeasure_Icc hab, hg.vectorMeasure_Icc hab]
  have : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨a - 1, sub_one_lt a⟩
  rw [show Function.rightLim (f + g) b = Function.rightLim f b + Function.rightLim g b from
      rightLim_eq_of_tendsto_real ((hf.tendsto_rightLim b).add (hg.tendsto_rightLim b)),
    show Function.leftLim (f + g) a = Function.leftLim f a + Function.leftLim g a from
      _root_.leftLim_eq_of_tendsto ((hf.tendsto_leftLim a).add (hg.tendsto_leftLim a))]
  abel

private lemma vectorMeasure_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c : ℝ) {f : ℝ → E} (hf : BoundedVariationOn f Set.univ)
    (hcf : BoundedVariationOn (c • f) Set.univ) :
    hcf.vectorMeasure = c • hf.vectorMeasure := by
  apply VectorMeasure.ext_of_Icc _ _ fun a b hab ↦ ?_
  rw [hcf.vectorMeasure_Icc hab, smul_apply, hf.vectorMeasure_Icc hab]
  have : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨a - 1, sub_one_lt a⟩
  rw [show Function.rightLim (c • f) b = c • Function.rightLim f b from
      rightLim_eq_of_tendsto_real ((hf.tendsto_rightLim b).const_smul c),
    show Function.leftLim (c • f) a = c • Function.leftLim f a from
      _root_.leftLim_eq_of_tendsto ((hf.tendsto_leftLim a).const_smul c), smul_sub]

private lemma vectorMeasure_sub {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f g : ℝ → E}
    (hf : BoundedVariationOn f Set.univ) (hg : BoundedVariationOn g Set.univ) :
    (BoundedVariationOn.sub hf hg).vectorMeasure = hf.vectorMeasure - hg.vectorMeasure := by
  apply VectorMeasure.ext_of_Icc _ _ fun a b hab ↦ ?_
  rw [(BoundedVariationOn.sub hf hg).vectorMeasure_Icc hab, sub_apply,
    hf.vectorMeasure_Icc hab, hg.vectorMeasure_Icc hab]
  have : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨a - 1, sub_one_lt a⟩
  rw [show Function.rightLim (f - g) b = Function.rightLim f b - Function.rightLim g b from
      rightLim_eq_of_tendsto_real ((hf.tendsto_rightLim b).sub (hg.tendsto_rightLim b)),
    show Function.leftLim (f - g) a = Function.leftLim f a - Function.leftLim g a from
      _root_.leftLim_eq_of_tendsto ((hf.tendsto_leftLim a).sub (hg.tendsto_leftLim a))]
  abel

/-- Joint continuity of the reproducing kernel implies norm continuity of the feature section
`x ↦ RKHS.kerFun H x 1`. -/
theorem continuous_kerFun_one_of_continuous_kernel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℝ ℝ]
    (hk : Continuous (fun p : ℝ × ℝ ↦ RKHS.kernel H p.1 p.2 1)) :
    Continuous (fun x : ℝ ↦ RKHS.kerFun H x 1) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have h1 : Tendsto (fun y : ℝ ↦ RKHS.kernel H x₀ y 1) (𝓝 x₀) (𝓝 (RKHS.kernel H x₀ x₀ 1)) :=
    (hk.comp (continuous_const.prodMk continuous_id)).tendsto x₀
  have h2 : Tendsto (fun y : ℝ ↦ RKHS.kernel H y y 1) (𝓝 x₀) (𝓝 (RKHS.kernel H x₀ x₀ 1)) :=
    (hk.comp (continuous_id.prodMk continuous_id)).tendsto x₀
  have htend : Tendsto (fun y : ℝ ↦ RKHS.kernel H x₀ x₀ 1 -
      2 * RKHS.kernel H x₀ y 1 + RKHS.kernel H y y 1) (𝓝 x₀) (𝓝 0) := by
    have hlim : RKHS.kernel H x₀ x₀ 1 - 2 * RKHS.kernel H x₀ x₀ 1 + RKHS.kernel H x₀ x₀ 1 = 0 := by
      ring
    rw [← hlim]
    exact ((tendsto_const_nhds (x := RKHS.kernel H x₀ x₀ 1)).sub (h1.const_mul 2)).add h2
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.tendsto_nhds_nhds.mp htend (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
  have hsq : ‖RKHS.kerFun H y 1 - RKHS.kerFun H x₀ 1‖ ^ 2 =
      RKHS.kernel H x₀ x₀ 1 - 2 * RKHS.kernel H x₀ y 1 + RKHS.kernel H y y 1 := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (RKHS.kerFun H y 1),
      ← real_inner_self_eq_norm_sq (RKHS.kerFun H x₀ 1), inner_kerFun_one H y x₀,
      inner_kerFun_one H y y, inner_kerFun_one H x₀ x₀, rkhs_kernel_symm H y x₀]
    ring
  rw [dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  rw [hsq]
  simpa [Real.dist_eq] using (le_abs_self _).trans_lt (hδ_spec hy)

/-- Unbundled RKHS-valued Stieltjes integral `∫_{[a, b]} k(·, x) A(x) dB(x)`. -/
noncomputable def rkhsStieltjesInt (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℝ ℝ] (a b : ℝ) (A : ℝ → ℝ) {B : ℝ → ℝ}
    (hB : BoundedVariationOn B Set.univ) : H :=
  ∫ᵛ x in Set.Icc a b, (A x • RKHS.kerFun H x 1) ∂<•hB.vectorMeasure

theorem rkhsStieltjesInt_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℝ ℝ] (a b : ℝ) (A : ℝ → ℝ) {B : ℝ → ℝ}
    (hB : BoundedVariationOn B Set.univ) :
    rkhsStieltjesInt H a b A hB =
      ∫ᵛ x in Set.Icc a b, (A x • RKHS.kerFun H x 1) ∂<•hB.vectorMeasure := by rfl

/-- Bundled bilinear RKHS Stieltjes operator `(A, B) ↦ ∫_{[a, b]} k(·, x) A(x) dB(x)` on
`BoundedVariationFun ℝ ℝ`. -/
noncomputable def rkhsStieltjesOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℝ ℝ] (a b : ℝ)
    (A B : BoundedVariationFun ℝ ℝ) : H :=
  rkhsStieltjesInt H a b A B.boundedVariationOn

theorem rkhsStieltjesOp_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℝ ℝ] (a b : ℝ) (A B : BoundedVariationFun ℝ ℝ) :
    rkhsStieltjesOp H a b A B = rkhsStieltjesInt H a b A B.boundedVariationOn := by rfl

section BilinearOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H ℝ ℝ]

private lemma kerFun_bound_on_Icc (a b : ℝ)
    (hφ : ContinuousOn (fun x : ℝ ↦ RKHS.kerFun H x 1) (Set.Icc a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc a b, ‖RKHS.kerFun H x 1‖ ≤ C := by
  rcases (Set.Icc a b).eq_empty_or_nonempty with hemp | hne
  · exact ⟨0, le_rfl, fun x hx ↦ by simp [hemp] at hx⟩
  · obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn hne hφ.norm
    exact ⟨‖RKHS.kerFun H x₀ 1‖, norm_nonneg _, fun x hx ↦ hx₀ hx⟩

private lemma vectorMeasure_integrable_smul_kerFun {a b : ℝ}
    (hφ : ContinuousOn (fun x : ℝ ↦ RKHS.kerFun H x 1) (Set.Icc a b))
    {A : ℝ → ℝ} (hAs : StronglyMeasurable A)
    (hAbd : ∃ M_A : ℝ, ∀ x ∈ Set.Icc a b, |A x| ≤ M_A)
    {B : ℝ → ℝ} (hB : BoundedVariationOn B Set.univ) :
    (hB.vectorMeasure.restrict (Set.Icc a b)).Integrable
      (fun x : ℝ ↦ A x • RKHS.kerFun H x 1) := by
  rcases le_or_gt a b with hab | hab
  · obtain ⟨C, _, hC⟩ := kerFun_bound_on_Icc a b hφ
    obtain ⟨M_A, hMA⟩ := hAbd
    let φ0 : Set.Icc a b → H := fun x ↦ RKHS.kerFun H (x : ℝ) 1
    let φext : ℝ → H := Set.IccExtend hab φ0
    have hφ_ext_cont : Continuous φext :=
      continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hφ)
    have hsm : StronglyMeasurable (fun x : ℝ ↦ A x • φext x) :=
      hAs.smul hφ_ext_cont.stronglyMeasurable
    have hcongr : (fun x : ℝ ↦ A x • φext x) =ᵐ[(hB.vectorMeasure.restrict (Set.Icc a b)).variation]
        (fun x : ℝ ↦ A x • RKHS.kerFun H x 1) := by
      rw [VectorMeasure.variation_restrict measurableSet_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      simp [φext, φ0, Set.IccExtend_of_mem hab φ0 hx]
    refine (Integrable.of_bound hsm.aestronglyMeasurable (max M_A 0 * C) ?_).congr hcongr
    rw [VectorMeasure.variation_restrict measurableSet_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [norm_smul, Real.norm_eq_abs, show φext x = RKHS.kerFun H x 1 from
      Set.IccExtend_of_mem hab φ0 hx]
    exact mul_le_mul ((hMA x hx).trans (le_max_left _ _)) (hC x hx)
      (norm_nonneg _) (le_max_right _ _)
  · rw [Set.Icc_eq_empty_of_lt hab, VectorMeasure.restrict_empty]
    exact VectorMeasure.Integrable.zero_vectorMeasure

omit [CompleteSpace H] [RKHS ℝ H ℝ ℝ] in
private lemma norm_lsmul_le_one : ‖(lsmul ℝ ℝ (E := H))‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun c ↦
    opNorm_le_bound _ (by positivity) fun v ↦ by simp [norm_smul]

omit [CompleteSpace H] [RKHS ℝ H ℝ ℝ] in
private lemma norm_lsmul_flip_le_one : ‖(lsmul ℝ ℝ (E := H)).flip‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun v ↦
    opNorm_le_bound _ (by positivity) fun c ↦ by simp [norm_smul, mul_comm]

private lemma norm_rkhsStieltjesInt_le {a b : ℝ} {C M_A : ℝ}
    (hC : ∀ x ∈ Set.Icc a b, ‖RKHS.kerFun H x 1‖ ≤ C)
    {A : ℝ → ℝ} (hMA : ∀ x ∈ Set.Icc a b, |A x| ≤ M_A)
    {B : ℝ → ℝ} (hB : BoundedVariationOn B Set.univ) :
    ‖rkhsStieltjesInt H a b A hB‖ ≤ M_A * C * hB.vectorMeasure.variation.real (Set.Icc a b) := by
  have hle := VectorMeasure.norm_setIntegral_le_of_norm_le_const
    (μ := hB.vectorMeasure) (B := (lsmul ℝ ℝ).flip) (s := Set.Icc a b)
    (f := fun x : ℝ ↦ A x • RKHS.kerFun H x 1) (C := M_A * C) fun x hx ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hMA x hx) (hC x hx) (norm_nonneg _) ((abs_nonneg _).trans (hMA x hx))
  refine hle.trans ?_
  by_cases hM : 0 ≤ M_A * C
  · exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left norm_lsmul_flip_le_one hM).trans_eq (mul_one _))
      measureReal_nonneg
  · have : Set.Icc a b = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
      exact hM (mul_nonneg ((abs_nonneg _).trans (hMA x hx)) ((norm_nonneg _).trans (hC x hx)))
    simp [this]

/-- Additivity of `rkhsStieltjesInt` in the integrand `A`. -/
theorem rkhsStieltjesInt_add_left {a b : ℝ}
    (hφ : ContinuousOn (fun x : ℝ ↦ RKHS.kerFun H x 1) (Set.Icc a b))
    {A₁ A₂ : ℝ → ℝ} (hA₁ : StronglyMeasurable A₁) (hA₂ : StronglyMeasurable A₂)
    (hb₁ : ∃ M₁ : ℝ, ∀ x ∈ Set.Icc a b, |A₁ x| ≤ M₁)
    (hb₂ : ∃ M₂ : ℝ, ∀ x ∈ Set.Icc a b, |A₂ x| ≤ M₂)
    {B : ℝ → ℝ} (hB : BoundedVariationOn B Set.univ) :
    rkhsStieltjesInt H a b (A₁ + A₂) hB =
      rkhsStieltjesInt H a b A₁ hB + rkhsStieltjesInt H a b A₂ hB := by
  simp only [rkhsStieltjesInt_def, Pi.add_apply, add_smul]
  exact VectorMeasure.integral_fun_add
    (vectorMeasure_integrable_smul_kerFun hφ hA₁ hb₁ hB)
    (vectorMeasure_integrable_smul_kerFun hφ hA₂ hb₂ hB)

/-- Scalar homogeneity of `rkhsStieltjesInt` in the integrand `A`. -/
theorem rkhsStieltjesInt_smul_left {a b : ℝ} (c : ℝ) (A : ℝ → ℝ)
    {B : ℝ → ℝ} (hB : BoundedVariationOn B Set.univ) :
    rkhsStieltjesInt H a b (c • A) hB = c • rkhsStieltjesInt H a b A hB := by
  simp only [rkhsStieltjesInt_def, Pi.smul_apply, smul_eq_mul]
  rw [show (fun x : ℝ ↦ (c * A x) • RKHS.kerFun H x 1) =
      c • fun x : ℝ ↦ A x • RKHS.kerFun H x 1 from by ext x; simp [smul_smul]]
  exact VectorMeasure.integral_smul (fun x : ℝ ↦ A x • RKHS.kerFun H x 1)
    (hB.vectorMeasure.restrict (Set.Icc a b)) (lsmul ℝ ℝ).flip c

/-- Additivity of `rkhsStieltjesInt` in the integrator `B`. -/
theorem rkhsStieltjesInt_add_right {a b : ℝ}
    (hφ : ContinuousOn (fun x : ℝ ↦ RKHS.kerFun H x 1) (Set.Icc a b))
    {A : ℝ → ℝ} (hAs : StronglyMeasurable A) (hAbd : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |A x| ≤ M)
    {B₁ B₂ : ℝ → ℝ} (hB₁ : BoundedVariationOn B₁ Set.univ)
    (hB₂ : BoundedVariationOn B₂ Set.univ) :
    rkhsStieltjesInt H a b A (BoundedVariationOn.add hB₁ hB₂) =
      rkhsStieltjesInt H a b A hB₁ + rkhsStieltjesInt H a b A hB₂ := by
  simp only [rkhsStieltjesInt_def]
  rw [vectorMeasure_add hB₁ hB₂, VectorMeasure.restrict_add]
  exact VectorMeasure.integral_add_vectorMeasure
    (vectorMeasure_integrable_smul_kerFun hφ hAs hAbd hB₁)
    (vectorMeasure_integrable_smul_kerFun hφ hAs hAbd hB₂)

/-- Subtraction of `rkhsStieltjesInt` in the integrator `B`. -/
theorem rkhsStieltjesInt_sub_right {a b : ℝ}
    (hφ : ContinuousOn (fun x : ℝ ↦ RKHS.kerFun H x 1) (Set.Icc a b))
    {A : ℝ → ℝ} (hAs : StronglyMeasurable A) (hAbd : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |A x| ≤ M)
    {B₁ B₂ : ℝ → ℝ} (hB₁ : BoundedVariationOn B₁ Set.univ)
    (hB₂ : BoundedVariationOn B₂ Set.univ) :
    rkhsStieltjesInt H a b A (BoundedVariationOn.sub hB₁ hB₂) =
      rkhsStieltjesInt H a b A hB₁ - rkhsStieltjesInt H a b A hB₂ := by
  simp only [rkhsStieltjesInt_def]
  rw [vectorMeasure_sub hB₁ hB₂, VectorMeasure.restrict_sub]
  exact VectorMeasure.integral_sub_vectorMeasure
    (vectorMeasure_integrable_smul_kerFun hφ hAs hAbd hB₁)
    (vectorMeasure_integrable_smul_kerFun hφ hAs hAbd hB₂)

/-- Scalar homogeneity of `rkhsStieltjesInt` in the integrator `B`. -/
theorem rkhsStieltjesInt_smul_right {a b : ℝ}
    (hφ : ContinuousOn (fun x : ℝ ↦ RKHS.kerFun H x 1) (Set.Icc a b))
    {A : ℝ → ℝ} (hAs : StronglyMeasurable A) (hAbd : ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |A x| ≤ M)
    (c : ℝ) {B : ℝ → ℝ} (hB : BoundedVariationOn B Set.univ)
    (hcB : BoundedVariationOn (c • B) Set.univ) :
    rkhsStieltjesInt H a b A hcB = c • rkhsStieltjesInt H a b A hB := by
  have _ := vectorMeasure_integrable_smul_kerFun hφ hAs hAbd hB
  simp only [rkhsStieltjesInt_def]
  rw [vectorMeasure_smul c hB hcB, VectorMeasure.restrict_smul]
  exact VectorMeasure.integral_smul_vectorMeasure (fun x ↦ A x • RKHS.kerFun H x 1) c

end BilinearOp

/-- On `BoundedVariationFun ℝ ℝ × BoundedVariationFun ℝ ℝ`, `rkhsStieltjesOp` is a bounded
bilinear map whenever `x ↦ RKHS.kerFun H x 1` is continuous on `[a, b]`. -/
theorem isBoundedBilinearMap_rkhsStieltjesOp (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℝ ℝ] (a b : ℝ)
    (hφ : ContinuousOn (fun x : ℝ ↦ RKHS.kerFun H x 1) (Set.Icc a b)) :
    IsBoundedBilinearMap ℝ (fun p : BoundedVariationFun ℝ ℝ × BoundedVariationFun ℝ ℝ ↦
      rkhsStieltjesOp H a b p.1 p.2) := by
  obtain ⟨C, hC0, hC⟩ := kerFun_bound_on_Icc a b hφ
  refine ⟨fun A₁ A₂ B ↦ ?_, fun c A B ↦ ?_, fun A B₁ B₂ ↦ ?_, fun c A B ↦ ?_,
      ⟨C + 1, by positivity, ?_⟩⟩
  · exact rkhsStieltjesInt_add_left hφ A₁.boundedVariationOn.stronglyMeasurable
      A₂.boundedVariationOn.stronglyMeasurable
      ⟨A₁.supNorm, fun x _ ↦ A₁.norm_apply_le_supNorm x⟩
      ⟨A₂.supNorm, fun x _ ↦ A₂.norm_apply_le_supNorm x⟩ B.boundedVariationOn
  · exact rkhsStieltjesInt_smul_left c A B.boundedVariationOn
  · exact rkhsStieltjesInt_add_right hφ A.boundedVariationOn.stronglyMeasurable
      ⟨A.supNorm, fun x _ ↦ A.norm_apply_le_supNorm x⟩
      B₁.boundedVariationOn B₂.boundedVariationOn
  · exact rkhsStieltjesInt_smul_right hφ A.boundedVariationOn.stronglyMeasurable
      ⟨A.supNorm, fun x _ ↦ A.norm_apply_le_supNorm x⟩ c B.boundedVariationOn
      (c • B).boundedVariationOn
  · intro A B
    have hvar_le : B.boundedVariationOn.vectorMeasure.variation.real (Set.Icc a b) ≤ ‖B‖ := by
      have h1 : B.boundedVariationOn.vectorMeasure.variation (Set.Icc a b) ≤
          eVariationOn B Set.univ :=
        (measure_mono (Set.subset_univ _)).trans
          B.boundedVariationOn.variation_vectorMeasure_univ_le
      have h2 := ENNReal.toReal_mono B.boundedVariationOn h1
      rw [← B.variation_def] at h2
      exact h2.trans B.variation_le_norm
    calc ‖rkhsStieltjesOp H a b A B‖
        ≤ A.supNorm * C * B.boundedVariationOn.vectorMeasure.variation.real (Set.Icc a b) :=
          norm_rkhsStieltjesInt_le hC (fun x _ ↦ A.norm_apply_le_supNorm x) B.boundedVariationOn
      _ ≤ ‖A‖ * C * ‖B‖ := by gcongr; exact A.supNorm_le_norm
      _ = C * ‖A‖ * ‖B‖ := by ring
      _ ≤ (C + 1) * ‖A‖ * ‖B‖ := by gcongr; linarith

/-- BV-norm Fréchet differentiability of `rkhsStieltjesOp` on `BoundedVariationFun ℝ ℝ`. -/
theorem hasFDerivAt_rkhsStieltjesOp (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℝ ℝ] (a b : ℝ)
    (hφ : ContinuousOn (fun x : ℝ ↦ RKHS.kerFun H x 1) (Set.Icc a b))
    (p : BoundedVariationFun ℝ ℝ × BoundedVariationFun ℝ ℝ) :
    HasFDerivAt (fun q : BoundedVariationFun ℝ ℝ × BoundedVariationFun ℝ ℝ ↦
        rkhsStieltjesOp H a b q.1 q.2)
      ((isBoundedBilinearMap_rkhsStieltjesOp H a b hφ).deriv p) p :=
  (isBoundedBilinearMap_rkhsStieltjesOp H a b hφ).hasFDerivAt p

/-- BV-norm Hadamard differentiability (`VariationalAnalysis.HasHadamardDerivAt`) of
`rkhsStieltjesOp` on `BoundedVariationFun ℝ ℝ`. -/
theorem hasHadamardDerivAt_rkhsStieltjesOp (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℝ ℝ] (a b : ℝ)
    (hφ : ContinuousOn (fun x : ℝ ↦ RKHS.kerFun H x 1) (Set.Icc a b))
    (p : BoundedVariationFun ℝ ℝ × BoundedVariationFun ℝ ℝ) :
    VariationalAnalysis.HasHadamardDerivAt
      (fun q : BoundedVariationFun ℝ ℝ × BoundedVariationFun ℝ ℝ ↦
        rkhsStieltjesOp H a b q.1 q.2)
      ((isBoundedBilinearMap_rkhsStieltjesOp H a b hφ).deriv p) p :=
  VariationalAnalysis.hasHadamardDerivAt_of_hasFDerivAt
    (hasFDerivAt_rkhsStieltjesOp H a b hφ p)

private lemma bddAbove_abs_of_bv {A : ℝ → ℝ} (hAbv : BoundedVariationOn A Set.univ) :
    ∃ M_A : ℝ, 0 ≤ M_A ∧ ∀ x : ℝ, |A x| ≤ M_A := by
  obtain ⟨M, hM⟩ := hAbv.bddAbove_range_norm
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hM ⟨x, rfl⟩).trans (le_max_left _ _)

private lemma leftLim_bound_all {β : ℝ → ℝ} (hβ : IsCadlag β) {M : ℝ}
    (hM : ∀ x : ℝ, |β x| ≤ M) (x : ℝ) : |β.leftLim x| ≤ M := by
  have : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨x - 1, sub_one_lt x⟩
  exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hβ.tendsto_nhdsLT_leftLim x))
    (.of_forall hM)

/-- Integration-by-parts continuous linear derivative `ψ'_{A,B}(α, β)` on càdlàg directions
`(α, β)` with respect to the uniform norm, without requiring `β` to have bounded variation. -/
noncomputable def rkhsStieltjesDeriv (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℝ ℝ] {a b : ℝ} (hab : a ≤ b)
    (hφ_bv : BoundedVariationOn (fun x : ℝ ↦ RKHS.kerFun H x 1) (Set.Icc a b))
    (A : ℝ → ℝ) (hAbv : BoundedVariationOn A Set.univ)
    {B : ℝ → ℝ} (hBbv : BoundedVariationOn B Set.univ) (α β : ℝ → ℝ) : H :=
  let φext : ℝ → H := Set.IccExtend hab ((fun x : ℝ ↦ RKHS.kerFun H x 1) ∘ Subtype.val)
  let hg : BoundedVariationOn (fun x ↦ A x • φext x) Set.univ := hAbv.smul (hφ_bv.IccExtend hab)
  (β b • (A b • RKHS.kerFun H b 1) - β.leftLim a • (A.leftLim a • RKHS.kerFun H a 1) -
      ∫ᵛ x in Set.Icc a b, β.leftLim x ∂•hg.vectorMeasure) +
    ∫ᵛ x in Set.Icc a b, (α x • RKHS.kerFun H x 1) ∂<•hBbv.vectorMeasure

section TangentialHadamard

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H ℝ ℝ]

theorem rkhsStieltjesDeriv_def {a b : ℝ} (hab : a ≤ b)
    (hφ_bv : BoundedVariationOn (fun x : ℝ ↦ RKHS.kerFun H x 1) (Set.Icc a b))
    (A : ℝ → ℝ) (hAbv : BoundedVariationOn A Set.univ)
    {B : ℝ → ℝ} (hBbv : BoundedVariationOn B Set.univ) (α β : ℝ → ℝ) :
    rkhsStieltjesDeriv H hab hφ_bv A hAbv hBbv α β =
      (β b • (A b • RKHS.kerFun H b 1) - β.leftLim a • (A.leftLim a • RKHS.kerFun H a 1) -
        ∫ᵛ x in Set.Icc a b, β.leftLim x ∂•(hAbv.smul (hφ_bv.IccExtend hab)).vectorMeasure) +
      ∫ᵛ x in Set.Icc a b, (α x • RKHS.kerFun H x 1) ∂<•hBbv.vectorMeasure := by rfl

/-- Uniform-norm bound on `rkhsStieltjesDeriv` for càdlàg directions `(α, β)`. -/
theorem norm_rkhsStieltjesDeriv_le {a b : ℝ} (hab : a ≤ b)
    (hφ_cont : ContinuousOn (fun x : ℝ ↦ RKHS.kerFun H x 1) (Set.Icc a b))
    (hφ_bv : BoundedVariationOn (fun x : ℝ ↦ RKHS.kerFun H x 1) (Set.Icc a b))
    (A : ℝ → ℝ) (hAc : IsCadlag A) (hAbv : BoundedVariationOn A Set.univ)
    {B : ℝ → ℝ} (hBbv : BoundedVariationOn B Set.univ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {α β : ℝ → ℝ}, IsCadlag β → ∀ {M_α M_β : ℝ},
      (∀ x ∈ Set.Icc a b, |α x| ≤ M_α) → (∀ x : ℝ, |β x| ≤ M_β) →
        ‖rkhsStieltjesDeriv H hab hφ_bv A hAbv hBbv α β‖ ≤ K * (M_α + M_β) := by
  obtain ⟨C_φ, hCφ0, hCφ⟩ := kerFun_bound_on_Icc a b hφ_cont
  obtain ⟨M_A, hMA0, hMA⟩ := bddAbove_abs_of_bv hAbv
  let hg := hAbv.smul (hφ_bv.IccExtend hab)
  let K := max (C_φ * hBbv.vectorMeasure.variation.real (Set.Icc a b))
    (2 * (M_A * C_φ) + hg.vectorMeasure.variation.real (Set.Icc a b))
  refine ⟨K, le_trans (by positivity) (le_max_left _ _), fun {α β} hβ {M_α M_β} hMα hMβ ↦ ?_⟩
  have hMα0 : 0 ≤ M_α := (abs_nonneg _).trans (hMα a (Set.left_mem_Icc.mpr hab))
  have hMβ0 : 0 ≤ M_β := (abs_nonneg _).trans (hMβ a)
  have hI1 : ‖∫ᵛ x in Set.Icc a b, β.leftLim x ∂•hg.vectorMeasure‖ ≤
      M_β * hg.vectorMeasure.variation.real (Set.Icc a b) := by
    have hle := VectorMeasure.norm_setIntegral_le_of_norm_le_const (μ := hg.vectorMeasure)
      (B := lsmul ℝ ℝ) (s := Set.Icc a b) (f := β.leftLim) (C := M_β) fun x _ ↦ by
        simpa [Real.norm_eq_abs] using leftLim_bound_all hβ hMβ x
    exact hle.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left norm_lsmul_le_one hMβ0).trans_eq (mul_one _))
      measureReal_nonneg)
  have hI2 : ‖∫ᵛ x in Set.Icc a b, (α x • RKHS.kerFun H x 1) ∂<•hBbv.vectorMeasure‖ ≤
      M_α * C_φ * hBbv.vectorMeasure.variation.real (Set.Icc a b) := by
    have hle := VectorMeasure.norm_setIntegral_le_of_norm_le_const (μ := hBbv.vectorMeasure)
      (B := (lsmul ℝ ℝ).flip) (s := Set.Icc a b) (f := fun x ↦ α x • RKHS.kerFun H x 1)
      (C := M_α * C_φ) fun x hx ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hMα x hx) (hCφ x hx) (norm_nonneg _) hMα0
    exact hle.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left norm_lsmul_flip_le_one (mul_nonneg hMα0 hCφ0)).trans_eq
        (mul_one _)) measureReal_nonneg)
  have hb1 : ‖β b • (A b • RKHS.kerFun H b 1)‖ ≤ M_β * (M_A * C_φ) := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hMβ b) (mul_le_mul (hMA b) (hCφ b (Set.right_mem_Icc.mpr hab))
      (norm_nonneg _) hMA0) (by positivity) hMβ0
  have hb2 : ‖β.leftLim a • (A.leftLim a • RKHS.kerFun H a 1)‖ ≤ M_β * (M_A * C_φ) := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (leftLim_bound_all hβ hMβ a)
      (mul_le_mul (leftLim_bound_all hAc hMA a) (hCφ a (Set.left_mem_Icc.mpr hab))
        (norm_nonneg _) hMA0) (by positivity) hMβ0
  rw [rkhsStieltjesDeriv_def]
  have htri : ‖(β b • (A b • RKHS.kerFun H b 1) - β.leftLim a • (A.leftLim a • RKHS.kerFun H a 1) -
      ∫ᵛ x in Set.Icc a b, β.leftLim x ∂•hg.vectorMeasure) +
      ∫ᵛ x in Set.Icc a b, (α x • RKHS.kerFun H x 1) ∂<•hBbv.vectorMeasure‖ ≤
      (‖β b • (A b • RKHS.kerFun H b 1)‖ + ‖β.leftLim a • (A.leftLim a • RKHS.kerFun H a 1)‖ +
        ‖∫ᵛ x in Set.Icc a b, β.leftLim x ∂•hg.vectorMeasure‖) +
      ‖∫ᵛ x in Set.Icc a b, (α x • RKHS.kerFun H x 1) ∂<•hBbv.vectorMeasure‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
  have hK1 : C_φ * hBbv.vectorMeasure.variation.real (Set.Icc a b) ≤ K :=
    le_max_left (C_φ * hBbv.vectorMeasure.variation.real (Set.Icc a b))
      (2 * (M_A * C_φ) + hg.vectorMeasure.variation.real (Set.Icc a b))
  have hK2 : 2 * (M_A * C_φ) + hg.vectorMeasure.variation.real (Set.Icc a b) ≤ K :=
    le_max_right (C_φ * hBbv.vectorMeasure.variation.real (Set.Icc a b))
      (2 * (M_A * C_φ) + hg.vectorMeasure.variation.real (Set.Icc a b))
  nlinarith

private lemma rkhsStieltjesInt_eq_deriv_right_of_bv {a b : ℝ} (hab : a ≤ b)
    (hφ_cont : ContinuousOn (fun x : ℝ ↦ RKHS.kerFun H x 1) (Set.Icc a b))
    (hφ_bv : BoundedVariationOn (fun x : ℝ ↦ RKHS.kerFun H x 1) (Set.Icc a b))
    {A : ℝ → ℝ} (hAc : IsCadlag A) (hAbv : BoundedVariationOn A Set.univ)
    {β : ℝ → ℝ} (hβc : IsCadlag β) (hβbv : BoundedVariationOn β Set.univ) :
    rkhsStieltjesInt H a b A hβbv =
      β b • (A b • RKHS.kerFun H b 1) - β.leftLim a • (A.leftLim a • RKHS.kerFun H a 1) -
        ∫ᵛ x in Set.Icc a b, β.leftLim x ∂•(hAbv.smul (hφ_bv.IccExtend hab)).vectorMeasure := by
  let φ0 : Set.Icc a b → H := (fun x : ℝ ↦ RKHS.kerFun H x 1) ∘ Subtype.val
  let φext : ℝ → H := Set.IccExtend hab φ0
  have hφ_ext_cont : Continuous φext :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hφ_cont)
  let g : ℝ → H := fun x ↦ A x • φext x
  have hg_bv : BoundedVariationOn g Set.univ := hAbv.smul (hφ_bv.IccExtend hab)
  have hg_cad : IsCadlag g :=
    hAc.continuous_comp₂ hφ_ext_cont.isCadlag (continuous_smul (M := ℝ) (X := H))
  have hibp := BoundedVariationOn.setIntegral_Icc_leftLim_smul_vectorMeasure_eq_sub
    (α := ℝ) (g := g) (f := β) hβbv hg_bv hab
  have hg_l_a : g.leftLim a = A.leftLim a • RKHS.kerFun H a 1 := by
    have : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨a - 1, sub_one_lt a⟩
    rw [_root_.leftLim_eq_of_tendsto
      ((hAc.tendsto_nhdsLT_leftLim a).smul hφ_ext_cont.continuousAt.continuousWithinAt)]
    simp [φext, φ0]
  have hcongr : ∫ᵛ x in Set.Icc a b, g.rightLim x ∂<•hβbv.vectorMeasure =
      rkhsStieltjesInt H a b A hβbv := by
    rw [rkhsStieltjesInt_def]
    refine VectorMeasure.setIntegral_congr_fun fun x hx ↦ ?_
    rw [isCadlag_rightLim_eq hg_cad x]
    simp [g, φext, φ0, Set.IccExtend_of_mem hab φ0 hx]
  have hgb : g b = A b • RKHS.kerFun H b 1 := by
    simp [g, φext, φ0]
  rw [hcongr, isCadlag_rightLim_eq hg_cad b, hgb, isCadlag_rightLim_eq hβc b, hg_l_a] at hibp
  rw [hibp]
  abel

/-- **Uniform-norm Lipschitz bound on `rkhsStieltjesInt`** when `A, φ` have bounded variation:
`‖∫_{[a, b]} k(·, x) A(x) d(B₁ - B₂)(x)‖ ≤ K_A * sup_ℝ |B₁ - B₂|`. -/
theorem norm_rkhsStieltjesInt_sub_right_le {a b : ℝ} (hab : a ≤ b)
    (hφ_cont : ContinuousOn (fun x : ℝ ↦ RKHS.kerFun H x 1) (Set.Icc a b))
    (hφ_bv : BoundedVariationOn (fun x : ℝ ↦ RKHS.kerFun H x 1) (Set.Icc a b))
    {A : ℝ → ℝ} (hAc : IsCadlag A) (hAbv : BoundedVariationOn A Set.univ)
    {B₁ B₂ : ℝ → ℝ} (hB₁c : IsCadlag B₁) (hB₁ : BoundedVariationOn B₁ Set.univ)
    (hB₂c : IsCadlag B₂) (hB₂ : BoundedVariationOn B₂ Set.univ)
    {δB : ℝ} (hδB : ∀ x : ℝ, |B₁ x - B₂ x| ≤ δB) :
    ∃ K : ℝ, 0 ≤ K ∧
      ‖rkhsStieltjesInt H a b A hB₁ - rkhsStieltjesInt H a b A hB₂‖ ≤ K * δB := by
  obtain ⟨M_A, _, hMA⟩ := bddAbove_abs_of_bv hAbv
  rw [← rkhsStieltjesInt_sub_right hφ_cont (isCadlag_stronglyMeasurable hAc)
    ⟨M_A, fun x _ ↦ hMA x⟩ hB₁ hB₂,
    rkhsStieltjesInt_eq_deriv_right_of_bv hab hφ_cont hφ_bv hAc hAbv (hB₁c.sub hB₂c)
      (hB₁.sub hB₂)]
  have h0 : ∀ x ∈ Set.Icc a b, |(0 : ℝ → ℝ) x| ≤ 0 := fun _ _ ↦ by simp
  obtain ⟨K, hK0, hK_spec⟩ := norm_rkhsStieltjesDeriv_le hab hφ_cont hφ_bv A hAc hAbv hB₁
  have hK := hK_spec (hB₁c.sub hB₂c) h0 hδB
  refine ⟨K, hK0, ?_⟩
  rw [rkhsStieltjesDeriv_def] at hK
  simpa using hK

omit [RKHS ℝ H ℝ ℝ] in
private lemma norm_setIntegral_singleton_le {p : ℝ} {α : ℝ → ℝ} {φext : ℝ → H}
    {M_α C_φ δ : ℝ} (hM : |α p| ≤ M_α) (hC : ‖φext p‖ ≤ C_φ)
    {Δ : ℝ → ℝ} (hΔc : IsCadlag Δ) (hΔ : BoundedVariationOn Δ Set.univ)
    (hδ : ∀ x : ℝ, |Δ x| ≤ δ) :
    ‖∫ᵛ x in ({p} : Set ℝ), (α x • φext x) ∂<•hΔ.vectorMeasure‖ ≤
      2 * M_α * C_φ * δ := by
  rw [VectorMeasure.setIntegral_congr_fun (g := fun _ ↦ α p • φext p)
    (fun x hx ↦ by rw [hx]), VectorMeasure.setIntegral_const, flip_apply, lsmul_apply,
    hΔ.vectorMeasure_singleton, isCadlag_rightLim_eq hΔc p, norm_smul, Real.norm_eq_abs,
    norm_smul, Real.norm_eq_abs]
  have hdiff : |Δ p - Δ.leftLim p| ≤ 2 * δ :=
    (abs_sub_le (Δ p) 0 (Δ.leftLim p)).trans (by
      simp only [sub_zero, zero_sub, abs_neg]
      linarith [hδ p, leftLim_bound_all hΔc hδ p])
  have hM0 : 0 ≤ M_α := (abs_nonneg _).trans hM
  have hC0 : 0 ≤ C_φ := (norm_nonneg _).trans hC
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ p)
  calc |Δ p - Δ.leftLim p| * (|α p| * ‖φext p‖)
      ≤ (2 * δ) * (M_α * C_φ) := by gcongr
    _ = 2 * M_α * C_φ * δ := by ring

omit [RKHS ℝ H ℝ ℝ] in
private lemma norm_setIntegral_Ioo_step_le {u v : ℝ} (huv : u < v)
    {α : ℝ → ℝ} (hαs : StronglyMeasurable α) {c η M_α : ℝ}
    (hc : |c| ≤ M_α + η) (hstep : ∀ x ∈ Set.Ioo u v, |α x - c| ≤ η)
    {φext : ℝ → H} (hφc : Continuous φext) (hφbv : BoundedVariationOn φext Set.univ)
    {C_φ : ℝ} (hC : ∀ x ∈ Set.Icc u v, ‖φext x‖ ≤ C_φ)
    {Δ : ℝ → ℝ} (hΔc : IsCadlag Δ) (hΔ : BoundedVariationOn Δ Set.univ)
    {δ : ℝ} (hδ : ∀ x : ℝ, |Δ x| ≤ δ) :
    ‖∫ᵛ x in Set.Ioo u v, (α x • φext x) ∂<•hΔ.vectorMeasure‖ ≤
      η * C_φ * hΔ.vectorMeasure.variation.real (Set.Ioo u v) +
        (M_α + η) * (2 * C_φ + hφbv.vectorMeasure.variation.real (Set.Ioo u v)) * δ := by
  have hη0 : 0 ≤ η := by
    have hz : (u + v) / 2 ∈ Set.Ioo u v := ⟨by linarith, by linarith⟩
    exact (abs_nonneg _).trans (hstep _ hz)
  have hC0 : 0 ≤ C_φ := by
    have hz : (u + v) / 2 ∈ Set.Icc u v := ⟨by linarith, by linarith⟩
    exact (norm_nonneg _).trans (hC _ hz)
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ u)
  have hsplit : (fun x ↦ α x • φext x) = (fun x ↦ (α x - c) • φext x) + (fun x ↦ c • φext x) := by
    ext x; rw [Pi.add_apply, sub_smul, sub_add_cancel]
  have hi1 : (hΔ.vectorMeasure.restrict (Set.Ioo u v)).Integrable
      (fun x ↦ (α x - c) • φext x) := by
    refine Integrable.of_bound
      ((hαs.sub stronglyMeasurable_const).smul hφc.stronglyMeasurable).aestronglyMeasurable
      (η * C_φ) ?_
    rw [VectorMeasure.variation_restrict measurableSet_Ioo]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hstep x hx) (hC x (Set.Ioo_subset_Icc_self hx)) (norm_nonneg _) hη0
  have hi2 : (hΔ.vectorMeasure.restrict (Set.Ioo u v)).Integrable (fun x ↦ c • φext x) := by
    refine Integrable.of_bound
      (stronglyMeasurable_const.smul hφc.stronglyMeasurable).aestronglyMeasurable
      ((M_α + η) * C_φ) ?_
    rw [VectorMeasure.variation_restrict measurableSet_Ioo]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hc (hC x (Set.Ioo_subset_Icc_self hx)) (norm_nonneg _)
      ((abs_nonneg c).trans hc)
  rw [hsplit, VectorMeasure.integral_add hi1 hi2]
  have hT1 : ‖∫ᵛ x in Set.Ioo u v, (α x - c) • φext x ∂<•hΔ.vectorMeasure‖ ≤
      η * C_φ * hΔ.vectorMeasure.variation.real (Set.Ioo u v) := by
    have hle := VectorMeasure.norm_setIntegral_le_of_norm_le_const (μ := hΔ.vectorMeasure)
      (B := (lsmul ℝ ℝ).flip) (s := Set.Ioo u v) (f := fun x ↦ (α x - c) • φext x)
      (C := η * C_φ) fun x hx ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hstep x hx) (hC x (Set.Ioo_subset_Icc_self hx)) (norm_nonneg _) hη0
    exact hle.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left norm_lsmul_flip_le_one (mul_nonneg hη0 hC0)).trans_eq
        (mul_one _)) measureReal_nonneg)
  have hT2 : ‖∫ᵛ x in Set.Ioo u v, c • φext x ∂<•hΔ.vectorMeasure‖ ≤
      (M_α + η) * (2 * C_φ + hφbv.vectorMeasure.variation.real (Set.Ioo u v)) * δ := by
    have hibp := BoundedVariationOn.setIntegral_Ioo_rightLim_smul_vectorMeasure_eq_sub
      (α := ℝ) (f := Δ) (g := φext) hΔ hφbv huv
    have hφl : ∀ x : ℝ, φext.leftLim x = φext x := fun x ↦
      have : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨x - 1, sub_one_lt x⟩
      _root_.leftLim_eq_of_tendsto hφc.continuousAt.continuousWithinAt
    have hφr : ∀ x : ℝ, φext.rightLim x = φext x := fun x ↦
      isCadlag_rightLim_eq hφc.isCadlag x
    have hint_eq : ∫ᵛ x in Set.Ioo u v, φext x ∂<•hΔ.vectorMeasure =
        Δ.leftLim v • φext v - Δ.rightLim u • φext u -
          ∫ᵛ x in Set.Ioo u v, Δ.rightLim x ∂•hφbv.vectorMeasure := by
      have hcongr : ∫ᵛ x in Set.Ioo u v, φext.leftLim x ∂<•hΔ.vectorMeasure =
          ∫ᵛ x in Set.Ioo u v, φext x ∂<•hΔ.vectorMeasure :=
        VectorMeasure.setIntegral_congr_fun fun x _ ↦ hφl x
      rw [hφl v, hφr u] at hibp
      rw [← hcongr, hibp]
      abel
    have hc_pull : ∫ᵛ x in Set.Ioo u v, c • φext x ∂<•hΔ.vectorMeasure =
        c • ∫ᵛ x in Set.Ioo u v, φext x ∂<•hΔ.vectorMeasure :=
      VectorMeasure.integral_smul φext (hΔ.vectorMeasure.restrict (Set.Ioo u v))
        (lsmul ℝ ℝ).flip c
    have hΔr : ∀ x : ℝ, |Δ.rightLim x| ≤ δ := fun x ↦ by
      rw [isCadlag_rightLim_eq hΔc x]; exact hδ x
    have hI_φ : ‖∫ᵛ x in Set.Ioo u v, Δ.rightLim x ∂•hφbv.vectorMeasure‖ ≤
        δ * hφbv.vectorMeasure.variation.real (Set.Ioo u v) := by
      have hle := VectorMeasure.norm_setIntegral_le_of_norm_le_const (μ := hφbv.vectorMeasure)
        (B := lsmul ℝ ℝ) (s := Set.Ioo u v) (f := Δ.rightLim) (C := δ) fun x _ ↦ by
          simpa [Real.norm_eq_abs] using hΔr x
      exact hle.trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left norm_lsmul_le_one hδ0).trans_eq (mul_one _))
        measureReal_nonneg)
    have hbv : ‖Δ.leftLim v • φext v - Δ.rightLim u • φext u‖ ≤ 2 * C_φ * δ := by
      have h1 : ‖Δ.leftLim v • φext v‖ ≤ δ * C_φ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (leftLim_bound_all hΔc hδ v)
          (hC v ⟨huv.le, le_rfl⟩) (norm_nonneg _) hδ0
      have h2 : ‖Δ.rightLim u • φext u‖ ≤ δ * C_φ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hΔr u) (hC u ⟨le_rfl, huv.le⟩) (norm_nonneg _) hδ0
      exact (norm_sub_le _ _).trans (by linarith)
    rw [hc_pull, hint_eq, norm_smul, Real.norm_eq_abs]
    have hnorm_int : ‖Δ.leftLim v • φext v - Δ.rightLim u • φext u -
        ∫ᵛ x in Set.Ioo u v, Δ.rightLim x ∂•hφbv.vectorMeasure‖ ≤
        (2 * C_φ + hφbv.vectorMeasure.variation.real (Set.Ioo u v)) * δ := by
      refine (norm_sub_le _ _).trans ?_
      linarith [hbv, hI_φ]
    calc |c| * ‖Δ.leftLim v • φext v - Δ.rightLim u • φext u -
          ∫ᵛ x in Set.Ioo u v, Δ.rightLim x ∂•hφbv.vectorMeasure‖
        ≤ (M_α + η) * ((2 * C_φ + hφbv.vectorMeasure.variation.real (Set.Ioo u v)) * δ) :=
          mul_le_mul hc hnorm_int (norm_nonneg _) ((abs_nonneg c).trans hc)
      _ = (M_α + η) * (2 * C_φ + hφbv.vectorMeasure.variation.real (Set.Ioo u v)) * δ := by ring
  exact (norm_add_le _ _).trans (add_le_add hT1 hT2)

omit [RKHS ℝ H ℝ ℝ] in
private lemma norm_setIntegral_Icc_step_le {a b : ℝ} (hab : a ≤ b)
    {α : ℝ → ℝ} (hαc : IsCadlag α) {M_α : ℝ} (hMA : ∀ x ∈ Set.Icc a b, |α x| ≤ M_α)
    {φext : ℝ → H} (hφc : Continuous φext) (hφbv : BoundedVariationOn φext Set.univ)
    {C_φ : ℝ} (hC : ∀ x ∈ Set.Icc a b, ‖φext x‖ ≤ C_φ) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Δ : ℝ → ℝ} (_hΔc : IsCadlag Δ) (hΔ : BoundedVariationOn Δ Set.univ)
      {δ : ℝ}, (∀ x : ℝ, |Δ x| ≤ δ) →
        ‖∫ᵛ x in Set.Icc a b, (α x • φext x) ∂<•hΔ.vectorMeasure‖ ≤
          η * C_φ * hΔ.vectorMeasure.variation.real (Set.Icc a b) + K * δ := by
  have hαs := isCadlag_stronglyMeasurable hαc
  have hM0 : 0 ≤ M_α := (abs_nonneg _).trans (hMA a (Set.left_mem_Icc.mpr hab))
  have hC0 : 0 ≤ C_φ := (norm_nonneg _).trans (hC a (Set.left_mem_Icc.mpr hab))
  obtain ⟨m, p, c, hp0, hpm, hp_mono, hstep⟩ := cadlag_step_approx hαc hab hη
  have hp_mono_le : ∀ {j k : ℕ}, j ≤ k → k ≤ m → p j ≤ p k := by
    intro j k hjk hkm
    induction k with
    | zero => rw [Nat.le_zero.mp hjk]
    | succ k ih =>
      rcases eq_or_lt_of_le hjk with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hkm)).trans
          (hp_mono k (Nat.lt_of_succ_le hkm)).le
  let K : ℝ := ((m : ℝ) + 1) * (2 * M_α * C_φ) + (m : ℝ) * ((M_α + η) * (2 * C_φ)) +
    (M_α + η) * hφbv.vectorMeasure.variation.real (Set.Icc a b)
  refine ⟨K, by positivity, fun {Δ} hΔc hΔ {δ} hδ ↦ ?_⟩
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ a)
  have hint_sub : ∀ {s : Set ℝ}, MeasurableSet s → s ⊆ Set.Icc a b →
      hΔ.vectorMeasure.IntegrableOn (fun x ↦ α x • φext x) s := fun {s} hs hsub ↦ by
    refine Integrable.of_bound (hαs.smul hφc.stronglyMeasurable).aestronglyMeasurable
      (M_α * C_φ) ?_
    rw [VectorMeasure.variation_restrict hs]
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hMA x (hsub hx)) (hC x (hsub hx)) (norm_nonneg _) hM0
  have h_ind : ∀ k ≤ m,
      ‖∫ᵛ x in Set.Icc a (p k), (α x • φext x) ∂<•hΔ.vectorMeasure‖ ≤
        η * C_φ * hΔ.vectorMeasure.variation.real (Set.Icc a (p k)) +
          (((k : ℝ) + 1) * (2 * M_α * C_φ) + (k : ℝ) * ((M_α + η) * (2 * C_φ)) +
            (M_α + η) * hφbv.vectorMeasure.variation.real (Set.Icc a (p k))) * δ := by
    intro k hk
    induction k with
    | zero =>
      rw [hp0, Set.Icc_self]
      have hs := norm_setIntegral_singleton_le (hMA a (Set.left_mem_Icc.mpr hab))
        (hC a (Set.left_mem_Icc.mpr hab)) hΔc hΔ hδ
      have h1 : 0 ≤ η * C_φ * hΔ.vectorMeasure.variation.real ({a} : Set ℝ) := by positivity
      have h2 : 0 ≤ (M_α + η) * hφbv.vectorMeasure.variation.real ({a} : Set ℝ) * δ := by
        positivity
      push_cast
      linarith
    | succ k ih =>
      have hk_lt : k < m := Nat.lt_of_succ_le hk
      have ih' := ih hk_lt.le
      have hap : a ≤ p k := hp0 ▸ hp_mono_le (Nat.zero_le k) hk_lt.le
      have hpk_succ : p k < p (k + 1) := hp_mono k hk_lt
      have hpsucc_b : p (k + 1) ≤ b := hpm ▸ hp_mono_le hk le_rfl
      have hmid_mem : (p k + p (k + 1)) / 2 ∈ Set.Icc a b :=
        ⟨by linarith, by linarith⟩
      have hmid_oo : (p k + p (k + 1)) / 2 ∈ Set.Ioo (p k) (p (k + 1)) :=
        ⟨by linarith, by linarith⟩
      have hc_bd : |c k| ≤ M_α + η := by
        have h1 := abs_sub_le (c k) (α ((p k + p (k + 1)) / 2)) 0
        have h2 := hstep k hk_lt ((p k + p (k + 1)) / 2) hmid_oo
        rw [abs_sub_comm] at h2
        simp only [sub_zero] at h1
        linarith [hMA _ hmid_mem, h2]
      have hIoo_le := norm_setIntegral_Ioo_step_le hpk_succ hαs hc_bd (hstep k hk_lt) hφc hφbv
        (fun x hx ↦ hC x ⟨hap.trans hx.1, hx.2.trans hpsucc_b⟩) hΔc hΔ hδ
      have hpt_le := norm_setIntegral_singleton_le (hMA (p (k + 1)) ⟨by linarith, hpsucc_b⟩)
        (hC (p (k + 1)) ⟨by linarith, hpsucc_b⟩) hΔc hΔ hδ
      have hs_eq : Set.Icc a (p (k + 1)) =
          Set.Icc a (p k) ∪ (Set.Ioo (p k) (p (k + 1)) ∪ {p (k + 1)}) := by
        ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hax, hxp⟩
          rcases le_or_gt x (p k) with hxle | hxgt
          · exact Or.inl ⟨hax, hxle⟩
          · rcases lt_or_eq_of_le hxp with hxlt | rfl
            · exact Or.inr (Or.inl ⟨hxgt, hxlt⟩)
            · exact Or.inr (Or.inr rfl)
        · rintro (⟨hax, hxle⟩ | ⟨hxgt, hxlt⟩ | rfl)
          · exact ⟨hax, hxle.trans hpk_succ.le⟩
          · exact ⟨hap.trans hxgt.le, hxlt.le⟩
          · exact ⟨hap.trans hpk_succ.le, le_rfl⟩
      have hdisj1 : Disjoint (Set.Icc a (p k)) (Set.Ioo (p k) (p (k + 1)) ∪ {p (k + 1)}) := by
        rw [Set.disjoint_left]
        rintro x ⟨_, hxle⟩ (⟨hxgt, _⟩ | rfl) <;> linarith
      have hdisj2 : Disjoint (Set.Ioo (p k) (p (k + 1))) ({p (k + 1)} : Set ℝ) := by
        rw [Set.disjoint_left]
        rintro x ⟨_, hxlt⟩ rfl; linarith
      have hi_Icc := hint_sub measurableSet_Icc fun x hx ↦ ⟨hx.1, hx.2.trans (hp_mono_le hk_lt.le
        le_rfl |>.trans (by rw [hpm]))⟩
      have hi_Ioo := hint_sub measurableSet_Ioo fun x hx ↦ ⟨hap.trans hx.1.le, hx.2.le.trans
        hpsucc_b⟩
      have hi_pt := hint_sub (measurableSet_singleton _) fun x hx ↦ by
        rw [Set.mem_singleton_iff.mp hx]; exact ⟨hap.trans hpk_succ.le, hpsucc_b⟩
      have hsub_oo_pt : Set.Ioo (p k) (p (k + 1)) ∪ {p (k + 1)} ⊆ Set.Icc a b := by
        rintro x (⟨hx1, hx2⟩ | rfl)
        · exact ⟨hap.trans hx1.le, hx2.le.trans hpsucc_b⟩
        · exact ⟨hap.trans hpk_succ.le, hpsucc_b⟩
      have hi_tail := hint_sub (measurableSet_Ioo.union (measurableSet_singleton _)) hsub_oo_pt
      conv_lhs =>
        rw [hs_eq, VectorMeasure.setIntegral_union hdisj1 measurableSet_Icc
            (measurableSet_Ioo.union (measurableSet_singleton _)) hi_Icc hi_tail,
          VectorMeasure.setIntegral_union hdisj2 measurableSet_Ioo (measurableSet_singleton _)
            hi_Ioo hi_pt]
      have htri : ‖(∫ᵛ x in Set.Icc a (p k), α x • φext x ∂<•hΔ.vectorMeasure) +
          ((∫ᵛ x in Set.Ioo (p k) (p (k + 1)), α x • φext x ∂<•hΔ.vectorMeasure) +
            ∫ᵛ x in ({p (k + 1)} : Set ℝ), α x • φext x ∂<•hΔ.vectorMeasure)‖ ≤
          ‖∫ᵛ x in Set.Icc a (p k), α x • φext x ∂<•hΔ.vectorMeasure‖ +
          ‖∫ᵛ x in Set.Ioo (p k) (p (k + 1)), α x • φext x ∂<•hΔ.vectorMeasure‖ +
          ‖∫ᵛ x in ({p (k + 1)} : Set ℝ), α x • φext x ∂<•hΔ.vectorMeasure‖ := by
        refine (norm_add_le _ _).trans ?_
        linarith [norm_add_le (∫ᵛ x in Set.Ioo (p k) (p (k + 1)), α x • φext x ∂<•hΔ.vectorMeasure)
          (∫ᵛ x in ({p (k + 1)} : Set ℝ), α x • φext x ∂<•hΔ.vectorMeasure)]
      have hdisj_Icc_Ioo : Disjoint (Set.Icc a (p k)) (Set.Ioo (p k) (p (k + 1))) :=
        hdisj1.mono_right Set.subset_union_left
      have hsub_union : Set.Icc a (p k) ∪ Set.Ioo (p k) (p (k + 1)) ⊆ Set.Icc a (p (k + 1)) := by
        rw [hs_eq]; exact Set.union_subset Set.subset_union_left
          (Set.subset_union_left.trans Set.subset_union_right)
      have hvar_Δ : hΔ.vectorMeasure.variation.real (Set.Icc a (p k)) +
          hΔ.vectorMeasure.variation.real (Set.Ioo (p k) (p (k + 1))) ≤
          hΔ.vectorMeasure.variation.real (Set.Icc a (p (k + 1))) := by
        rw [← measureReal_union hdisj_Icc_Ioo measurableSet_Ioo]
        exact measureReal_mono hsub_union
      have hvar_φ : hφbv.vectorMeasure.variation.real (Set.Icc a (p k)) +
          hφbv.vectorMeasure.variation.real (Set.Ioo (p k) (p (k + 1))) ≤
          hφbv.vectorMeasure.variation.real (Set.Icc a (p (k + 1))) := by
        rw [← measureReal_union hdisj_Icc_Ioo measurableSet_Ioo]
        exact measureReal_mono hsub_union
      have h1 : η * C_φ * hΔ.vectorMeasure.variation.real (Set.Icc a (p k)) +
          η * C_φ * hΔ.vectorMeasure.variation.real (Set.Ioo (p k) (p (k + 1))) ≤
          η * C_φ * hΔ.vectorMeasure.variation.real (Set.Icc a (p (k + 1))) := by
        nlinarith [mul_nonneg hη.le hC0, hvar_Δ]
      have h2 : ((M_α + η) * hφbv.vectorMeasure.variation.real (Set.Icc a (p k)) +
          (M_α + η) * hφbv.vectorMeasure.variation.real (Set.Ioo (p k) (p (k + 1)))) * δ ≤
          (M_α + η) * hφbv.vectorMeasure.variation.real (Set.Icc a (p (k + 1))) * δ :=
        mul_le_mul_of_nonneg_right (by nlinarith [add_nonneg hM0 hη.le, hvar_φ]) hδ0
      have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hk_cast]
      linarith
  have hm_res := h_ind m le_rfl
  rw [hpm] at hm_res
  exact hm_res

private lemma leftLim_sub_of_isCadlag {f g : ℝ → ℝ} (hf : IsCadlag f) (hg : IsCadlag g)
    (x : ℝ) : (f - g).leftLim x = f.leftLim x - g.leftLim x := by
  have : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨x - 1, sub_one_lt x⟩
  exact _root_.leftLim_eq_of_tendsto
    ((hf.tendsto_nhdsLT_leftLim x).sub (hg.tendsto_nhdsLT_leftLim x))

private lemma rkhsStieltjesDeriv_sub_dir {a b : ℝ} (hab : a ≤ b)
    (hφ_cont : ContinuousOn (fun x : ℝ ↦ RKHS.kerFun H x 1) (Set.Icc a b))
    (hφ_bv : BoundedVariationOn (fun x : ℝ ↦ RKHS.kerFun H x 1) (Set.Icc a b))
    (A : ℝ → ℝ) (hAbv : BoundedVariationOn A Set.univ)
    {B : ℝ → ℝ} (hBbv : BoundedVariationOn B Set.univ)
    {α₁ α₂ β₁ β₂ : ℝ → ℝ} (hβ₁ : IsCadlag β₁) (hβ₂ : IsCadlag β₂)
    (hα₁s : StronglyMeasurable α₁) (hα₂s : StronglyMeasurable α₂)
    (hα₁bd : ∃ M₁ : ℝ, ∀ x ∈ Set.Icc a b, |α₁ x| ≤ M₁)
    (hα₂bd : ∃ M₂ : ℝ, ∀ x ∈ Set.Icc a b, |α₂ x| ≤ M₂)
    (hβ₁bd : ∃ N₁ : ℝ, ∀ x : ℝ, |β₁ x| ≤ N₁) (hβ₂bd : ∃ N₂ : ℝ, ∀ x : ℝ, |β₂ x| ≤ N₂) :
    rkhsStieltjesDeriv H hab hφ_bv A hAbv hBbv α₁ β₁ -
        rkhsStieltjesDeriv H hab hφ_bv A hAbv hBbv α₂ β₂ =
      rkhsStieltjesDeriv H hab hφ_bv A hAbv hBbv (α₁ - α₂) (β₁ - β₂) := by
  let φ0 : Set.Icc a b → H := (fun x : ℝ ↦ RKHS.kerFun H x 1) ∘ Subtype.val
  let φext : ℝ → H := Set.IccExtend hab φ0
  let hg : BoundedVariationOn (fun x ↦ A x • φext x) Set.univ := hAbv.smul (hφ_bv.IccExtend hab)
  obtain ⟨N₁, hN₁⟩ := hβ₁bd
  obtain ⟨N₂, hN₂⟩ := hβ₂bd
  have hi_β₁ : hg.vectorMeasure.IntegrableOn β₁.leftLim (Set.Icc a b) :=
    Integrable.of_bound (isCadlag_stronglyMeasurable_leftLim hβ₁).aestronglyMeasurable (max N₁ 0)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact (leftLim_bound_all hβ₁ hN₁ x).trans (le_max_left _ _))
  have hi_β₂ : hg.vectorMeasure.IntegrableOn β₂.leftLim (Set.Icc a b) :=
    Integrable.of_bound (isCadlag_stronglyMeasurable_leftLim hβ₂).aestronglyMeasurable (max N₂ 0)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact (leftLim_bound_all hβ₂ hN₂ x).trans (le_max_left _ _))
  have hIβ : ∫ᵛ x in Set.Icc a b, (β₁ - β₂).leftLim x ∂•hg.vectorMeasure =
      (∫ᵛ x in Set.Icc a b, β₁.leftLim x ∂•hg.vectorMeasure) -
        ∫ᵛ x in Set.Icc a b, β₂.leftLim x ∂•hg.vectorMeasure := by
    rw [VectorMeasure.setIntegral_congr_fun fun x _ ↦ leftLim_sub_of_isCadlag hβ₁ hβ₂ x]
    exact VectorMeasure.integral_fun_sub hi_β₁ hi_β₂
  have hIα : rkhsStieltjesInt H a b (α₁ - α₂) hBbv =
      rkhsStieltjesInt H a b α₁ hBbv - rkhsStieltjesInt H a b α₂ hBbv := by
    simp only [rkhsStieltjesInt_def, Pi.sub_apply, sub_smul]
    exact VectorMeasure.integral_fun_sub
      (vectorMeasure_integrable_smul_kerFun hφ_cont hα₁s hα₁bd hBbv)
      (vectorMeasure_integrable_smul_kerFun hφ_cont hα₂s hα₂bd hBbv)
  have hIα' : ∫ᵛ x in Set.Icc a b, ((α₁ - α₂) x • RKHS.kerFun H x 1) ∂<•hBbv.vectorMeasure =
      (∫ᵛ x in Set.Icc a b, (α₁ x • RKHS.kerFun H x 1) ∂<•hBbv.vectorMeasure) -
        ∫ᵛ x in Set.Icc a b, (α₂ x • RKHS.kerFun H x 1) ∂<•hBbv.vectorMeasure := hIα
  rw [rkhsStieltjesDeriv_def, rkhsStieltjesDeriv_def, rkhsStieltjesDeriv_def]
  change _ = ((β₁ b - β₂ b) • (A b • RKHS.kerFun H b 1) -
      (β₁ - β₂).leftLim a • (A.leftLim a • RKHS.kerFun H a 1) -
      ∫ᵛ x in Set.Icc a b, (β₁ - β₂).leftLim x ∂•hg.vectorMeasure) +
    ∫ᵛ x in Set.Icc a b, ((α₁ - α₂) x • RKHS.kerFun H x 1) ∂<•hBbv.vectorMeasure
  rw [leftLim_sub_of_isCadlag hβ₁ hβ₂ a, sub_smul, sub_smul, hIβ, hIα']
  abel

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℝ ℝ] in
private lemma bddAbove_abs_Icc_of_isCadlag {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hαc : IsCadlag α) : ∃ M_α : ℝ, 0 ≤ M_α ∧ ∀ x ∈ Set.Icc a b, |α x| ≤ M_α := by
  obtain ⟨m, p, c, hp0, hpm, hp_mono, hstep⟩ := cadlag_step_approx hαc hab zero_lt_one
  let S : Finset ℝ := (Finset.range (m + 1)).image (fun j ↦ |α (p j)|) ∪
    (Finset.range m).image (fun j ↦ |c j| + 1)
  have hS_ne : S.Nonempty := ⟨|α (p 0)|, Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ m)))⟩
  let M_α : ℝ := S.sup' hS_ne id
  refine ⟨max M_α 0, le_max_right _ _, fun x hx ↦ ?_⟩
  let J : Finset ℕ := (Finset.range (m + 1)).filter (fun j ↦ p j ≤ x)
  have h0J : 0 ∈ J := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ m), hp0.symm ▸ hx.1⟩
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ : ∃ j₀ ∈ J, ∀ j ∈ J, j ≤ j₀ :=
    ⟨J.max' ⟨0, h0J⟩, Finset.max'_mem J ⟨0, h0J⟩, fun j hj ↦ Finset.le_max' J j hj⟩
  have hj₀_lt : j₀ < m + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj₀_mem).1
  have hpj₀ : p j₀ ≤ x := (Finset.mem_filter.mp hj₀_mem).2
  by_cases hpx_eq : p j₀ = x
  · rw [← hpx_eq]
    have hle : |α (p j₀)| ≤ M_α := S.le_sup' (f := id) (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj₀_lt)))
    exact hle.trans (le_max_left M_α 0)
  · have hpx : p j₀ < x := lt_of_le_of_ne hpj₀ hpx_eq
    have hj₀_m : j₀ < m := by
      by_cases hjm_eq : j₀ = m
      · exact absurd hx.2 (not_le_of_gt (hpm ▸ hjm_eq ▸ hpx))
      · omega
    have hxp_succ : x < p (j₀ + 1) := by
      by_contra hge
      have hmem : j₀ + 1 ∈ J := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.add_lt_add_right hj₀_m 1), le_of_not_gt hge⟩
      exact absurd (hj₀_max (j₀ + 1) hmem) (by omega)
    have hbd : |α x| ≤ |c j₀| + 1 := by
      have h1 := hstep j₀ hj₀_m x ⟨hpx, hxp_succ⟩
      have h2 := abs_sub_le (α x) (c j₀) 0
      simp only [sub_zero] at h2
      linarith
    have hle : |c j₀| + 1 ≤ M_α := S.le_sup' (f := id) (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj₀_m)))
    exact (hbd.trans hle).trans (le_max_left M_α 0)

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℝ ℝ] in
private lemma leftLim_smul_of_isCadlag (c : ℝ) {f : ℝ → ℝ} (hf : IsCadlag f) (x : ℝ) :
    (c • f).leftLim x = c * f.leftLim x := by
  have : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨x - 1, sub_one_lt x⟩
  exact _root_.leftLim_eq_of_tendsto ((hf.tendsto_nhdsLT_leftLim x).const_mul c)

end TangentialHadamard

/-- **Repaired Lemma 6 (`Chapter1.tex` L667--698, Erratum 7 sharp repair)**:
When `x ↦ RKHS.kerFun H x 1` has `ContinuousOn` and `BoundedVariationOn` on `[a, b]`,
`rkhsStieltjesInt H a b` is tangentially Hadamard differentiable with respect to the uniform norm
along sequences `(A + t_k • α_k, B + t_k • β_k)` staying in `BV_M` with `t_k → 0` and
`(α_k, β_k) → (α, β)` uniformly. -/
theorem hadamard_tangential_rkhsStieltjesInt (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℝ ℝ] {a b : ℝ} (hab : a ≤ b)
    (hφ_cont : ContinuousOn (fun x : ℝ ↦ RKHS.kerFun H x 1) (Set.Icc a b))
    (hφ_bv : BoundedVariationOn (fun x : ℝ ↦ RKHS.kerFun H x 1) (Set.Icc a b))
    {A : ℝ → ℝ} (hAc : IsCadlag A) (hAbv : BoundedVariationOn A Set.univ)
    {B : ℝ → ℝ} (hBc : IsCadlag B) (hBbv : BoundedVariationOn B Set.univ)
    {M : ℝ} (hBM : eVariationOn B Set.univ ≤ ENNReal.ofReal M)
    {t : ℕ → ℝ} (ht0 : ∀ k, t k ≠ 0) (ht_lim : Tendsto t atTop (𝓝 0))
    {α β : ℝ → ℝ} (hαc : IsCadlag α) (hβc : IsCadlag β)
    {α_seq β_seq : ℕ → ℝ → ℝ}
    (hαc_seq : ∀ k, IsCadlag (α_seq k)) (hβc_seq : ∀ k, IsCadlag (β_seq k))
    (hBk_bv : ∀ k, BoundedVariationOn (B + t k • β_seq k) Set.univ)
    (hBk_M : ∀ k, eVariationOn (B + t k • β_seq k) Set.univ ≤ ENNReal.ofReal M)
    (hα_unif : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ Set.Icc a b, |α_seq k x - α x| ≤ ε)
    (hβ_unif : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x : ℝ, |β_seq k x - β x| ≤ ε) :
    Tendsto (fun k ↦
      (t k)⁻¹ • (rkhsStieltjesInt H a b (A + t k • α_seq k) (hBk_bv k) -
        rkhsStieltjesInt H a b A hBbv) -
      rkhsStieltjesDeriv H hab hφ_bv A hAbv hBbv (α_seq k) (β_seq k)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦
      (t k)⁻¹ • (rkhsStieltjesInt H a b (A + t k • α_seq k) (hBk_bv k) -
        rkhsStieltjesInt H a b A hBbv) -
      rkhsStieltjesDeriv H hab hφ_bv A hAbv hBbv α β) atTop (𝓝 0) := by
  have _ := hBc
  obtain ⟨C_φ, hCφ0, hCφ⟩ := kerFun_bound_on_Icc a b hφ_cont
  obtain ⟨M_A, _, hMA⟩ := bddAbove_abs_of_bv hAbv
  obtain ⟨M_α, hMα0, hMα⟩ := bddAbove_abs_Icc_of_isCadlag hab hαc
  obtain ⟨k₀, hk₀⟩ := (hβ_unif 1 zero_lt_one).exists
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := bddAbove_abs_of_bv ((hBk_bv k₀).sub hBbv)
  let M_β : ℝ := M₀ / |t k₀| + 1
  have hMβ_nn : 0 ≤ M_β := by positivity
  have hMβ : ∀ x : ℝ, |β x| ≤ M_β := fun x ↦ by
    have htk₀_pos : 0 < |t k₀| := abs_pos.mpr (ht0 k₀)
    have h1 : |t k₀| * |β_seq k₀ x| ≤ M₀ := by
      have hx := hM₀ x
      simpa only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        add_sub_cancel_left, abs_mul] using hx
    have h2 : |β_seq k₀ x| ≤ M₀ / |t k₀| := (le_div_iff₀' htk₀_pos).mpr h1
    have h3 := abs_sub_le (β x) (β_seq k₀ x) 0
    have h4 := hk₀ x
    rw [abs_sub_comm] at h4
    simp only [sub_zero] at h3
    linarith
  have hvar_Δk : ∀ k, ((hBk_bv k).sub hBbv).vectorMeasure.variation.real (Set.Icc a b) ≤
      2 * max M 0 := fun k ↦ by
    let hΔk := (hBk_bv k).sub hBbv
    have hsub_vm : hΔk.vectorMeasure = (hBk_bv k).vectorMeasure + -hBbv.vectorMeasure := by
      rw [vectorMeasure_sub, sub_eq_add_neg]
    have hv1 : (hBk_bv k).vectorMeasure.variation (Set.Icc a b) ≤ ENNReal.ofReal (max M 0) :=
      (measure_mono (Set.subset_univ _)).trans (((hBk_bv k).variation_vectorMeasure_univ_le.trans
        (hBk_M k)).trans (ENNReal.ofReal_le_ofReal (le_max_left M 0)))
    have hv2 : (-hBbv.vectorMeasure).variation (Set.Icc a b) ≤ ENNReal.ofReal (max M 0) := by
      rw [VectorMeasure.variation_neg]
      exact (measure_mono (Set.subset_univ _)).trans
        ((hBbv.variation_vectorMeasure_univ_le.trans hBM).trans
          (ENNReal.ofReal_le_ofReal (le_max_left M 0)))
    have hv_le : hΔk.vectorMeasure.variation (Set.Icc a b) ≤ ENNReal.ofReal (2 * max M 0) := by
      calc hΔk.vectorMeasure.variation (Set.Icc a b)
          = ((hBk_bv k).vectorMeasure + -hBbv.vectorMeasure).variation (Set.Icc a b) := by
              rw [hsub_vm]
        _ ≤ ((hBk_bv k).vectorMeasure.variation + (-hBbv.vectorMeasure).variation)
              (Set.Icc a b) := VectorMeasure.variation_add_le (Set.Icc a b)
        _ = (hBk_bv k).vectorMeasure.variation (Set.Icc a b) +
              (-hBbv.vectorMeasure).variation (Set.Icc a b) := add_apply _ _ _
        _ ≤ ENNReal.ofReal (max M 0) + ENNReal.ofReal (max M 0) := add_le_add hv1 hv2
        _ = ENNReal.ofReal (2 * max M 0) := by
              rw [← ENNReal.ofReal_add (le_max_right M 0) (le_max_right M 0), two_mul]
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv_le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hquot_eq : ∀ k,
      (t k)⁻¹ • (rkhsStieltjesInt H a b (A + t k • α_seq k) (hBk_bv k) -
        rkhsStieltjesInt H a b A hBbv) -
      rkhsStieltjesDeriv H hab hφ_bv A hAbv hBbv (α_seq k) (β_seq k) =
      rkhsStieltjesInt H a b (α_seq k) ((hBk_bv k).sub hBbv) := fun k ↦ by
    obtain ⟨M_αk, _, hMαk⟩ := bddAbove_abs_Icc_of_isCadlag hab (hαc_seq k)
    have hαk_sm : StronglyMeasurable (α_seq k) := isCadlag_stronglyMeasurable (hαc_seq k)
    have htαk_bd : ∃ M_tα : ℝ, ∀ x ∈ Set.Icc a b, |(t k • α_seq k) x| ≤ M_tα :=
      ⟨|t k| * M_αk, fun x hx ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hMαk x hx) (abs_nonneg _)⟩
    have hadd_A := rkhsStieltjesInt_add_left hφ_cont (isCadlag_stronglyMeasurable hAc)
      (hαk_sm.const_smul (t k)) ⟨M_A, fun x _ ↦ hMA x⟩ htαk_bd (hBk_bv k)
    have hsmul_α := rkhsStieltjesInt_smul_left (H := H) (a := a) (b := b) (t k) (α_seq k)
      (hBk_bv k)
    have hsub_A := rkhsStieltjesInt_sub_right hφ_cont (isCadlag_stronglyMeasurable hAc)
      ⟨M_A, fun x _ ↦ hMA x⟩ (hBk_bv k) hBbv
    have hsub_α := rkhsStieltjesInt_sub_right hφ_cont hαk_sm ⟨M_αk, hMαk⟩ (hBk_bv k) hBbv
    let Δk : ℝ → ℝ := (B + t k • β_seq k) - B
    have hΔk_eq : Δk = t k • β_seq k := by ext x; simp [Δk, add_sub_cancel_left]
    have hΔk_cad : IsCadlag Δk := by
      rw [hΔk_eq]
      exact (continuous_const (y := t k)).isCadlag.continuous_comp₂ (hβc_seq k) continuous_mul
    have hibp_k := rkhsStieltjesInt_eq_deriv_right_of_bv hab hφ_cont hφ_bv hAc hAbv hΔk_cad
      ((hBk_bv k).sub hBbv)
    let hg := hAbv.smul (hφ_bv.IccExtend hab)
    have hΔk_b : Δk b = t k * β_seq k b := by simp [hΔk_eq]
    have hΔk_la : Δk.leftLim a = t k * (β_seq k).leftLim a := by
      rw [hΔk_eq, leftLim_smul_of_isCadlag (t k) (hβc_seq k) a]
    have hΔk_int : ∫ᵛ x in Set.Icc a b, Δk.leftLim x ∂•hg.vectorMeasure =
        t k • ∫ᵛ x in Set.Icc a b, (β_seq k).leftLim x ∂•hg.vectorMeasure := by
      have hcongr : ∫ᵛ x in Set.Icc a b, Δk.leftLim x ∂•hg.vectorMeasure =
          ∫ᵛ x in Set.Icc a b, (t k • (β_seq k).leftLim) x ∂•hg.vectorMeasure :=
        VectorMeasure.setIntegral_congr_fun fun x _ ↦ by
          rw [hΔk_eq, leftLim_smul_of_isCadlag (t k) (hβc_seq k) x]; rfl
      rw [hcongr]
      exact VectorMeasure.integral_smul (β_seq k).leftLim (hg.vectorMeasure.restrict (Set.Icc a b))
        (lsmul ℝ ℝ) (t k)
    have hibp_smul : rkhsStieltjesInt H a b A ((hBk_bv k).sub hBbv) =
        t k • (β_seq k b • (A b • RKHS.kerFun H b 1) -
          (β_seq k).leftLim a • (A.leftLim a • RKHS.kerFun H a 1) -
          ∫ᵛ x in Set.Icc a b, (β_seq k).leftLim x ∂•hg.vectorMeasure) := by
      rw [hibp_k, hΔk_b, hΔk_la, hΔk_int, smul_sub, smul_sub, ← mul_smul (t k) (β_seq k b),
        ← mul_smul (t k) ((β_seq k).leftLim a)]
    rw [hadd_A, hsmul_α, add_sub_right_comm, ← hsub_A, hibp_smul, smul_add,
      inv_smul_smul₀ (ht0 k), inv_smul_smul₀ (ht0 k), rkhsStieltjesDeriv_def,
      ← rkhsStieltjesInt_def, hsub_α]
    abel
  have htend1 : Tendsto (fun k ↦
      (t k)⁻¹ • (rkhsStieltjesInt H a b (A + t k • α_seq k) (hBk_bv k) -
        rkhsStieltjesInt H a b A hBbv) -
      rkhsStieltjesDeriv H hab hφ_bv A hAbv hBbv (α_seq k) (β_seq k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let D_var : ℝ := C_φ * (2 * max M 0) + 1
    have hD_pos : 0 < D_var := by positivity
    let η : ℝ := ε / (3 * D_var)
    have hη_pos : 0 < η := div_pos hε (by positivity)
    let φ0 : Set.Icc a b → H := (fun x : ℝ ↦ RKHS.kerFun H x 1) ∘ Subtype.val
    let φext : ℝ → H := Set.IccExtend hab φ0
    have hφ_ext_cont : Continuous φext :=
      continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hφ_cont)
    have hφ_ext_bv : BoundedVariationOn φext Set.univ := hφ_bv.IccExtend hab
    have hφ_ext_bd : ∀ x ∈ Set.Icc a b, ‖φext x‖ ≤ C_φ := fun x hx ↦ by
      simpa [φext, φ0, Set.IccExtend_of_mem hab φ0 hx] using hCφ x hx
    obtain ⟨K_η, hKη0, hKη⟩ := norm_setIntegral_Icc_step_le hab hαc hMα hφ_ext_cont hφ_ext_bv
      hφ_ext_bd hη_pos
    have ht_small : ∀ᶠ k in atTop, |t k| < ε / (3 * ((K_η + 1) * (M_β + 1))) := by
      have hr : 0 < ε / (3 * ((K_η + 1) * (M_β + 1))) := div_pos hε (by positivity)
      exact (Metric.tendsto_nhds.mp ht_lim _ hr).mono fun k hk ↦ by simpa [Real.dist_eq] using hk
    filter_upwards [hα_unif η hη_pos, hβ_unif 1 zero_lt_one, ht_small] with k hαk hβk htk
    rw [dist_zero_right, hquot_eq k]
    let hΔk := (hBk_bv k).sub hBbv
    obtain ⟨M_αk, _, hMαk⟩ := bddAbove_abs_Icc_of_isCadlag hab (hαc_seq k)
    have hsplit : rkhsStieltjesInt H a b (α_seq k) hΔk =
        rkhsStieltjesInt H a b (α_seq k - α) hΔk + rkhsStieltjesInt H a b α hΔk := by
      have heq_fn : α_seq k = (α_seq k - α) + α := by ext x; simp
      conv_lhs => rw [heq_fn]
      exact rkhsStieltjesInt_add_left hφ_cont
        ((isCadlag_stronglyMeasurable (hαc_seq k)).sub (isCadlag_stronglyMeasurable hαc))
        (isCadlag_stronglyMeasurable hαc) ⟨η, hαk⟩ ⟨M_α, hMα⟩ hΔk
    have hterm1 : ‖rkhsStieltjesInt H a b (α_seq k - α) hΔk‖ ≤ ε / 3 := by
      have h1 : ‖rkhsStieltjesInt H a b (α_seq k - α) hΔk‖ ≤
          η * C_φ * hΔk.vectorMeasure.variation.real (Set.Icc a b) :=
        norm_rkhsStieltjesInt_le hCφ (fun x hx ↦ hαk x hx) hΔk
      have h2 : η * C_φ * hΔk.vectorMeasure.variation.real (Set.Icc a b) ≤
          η * (C_φ * (2 * max M 0)) := by
        have hv := hvar_Δk k
        calc η * C_φ * hΔk.vectorMeasure.variation.real (Set.Icc a b)
            ≤ η * C_φ * (2 * max M 0) :=
              mul_le_mul_of_nonneg_left hv (mul_nonneg hη_pos.le hCφ0)
          _ = η * (C_φ * (2 * max M 0)) := mul_assoc _ _ _
      have h3 : η * (C_φ * (2 * max M 0)) ≤ η * D_var :=
        mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
      have h4 : η * D_var = ε / 3 := by
        dsimp [η]; field_simp [hD_pos.ne']
      linarith
    have hΔk_cad : IsCadlag ((B + t k • β_seq k) - B) := by
      have heq : (B + t k • β_seq k) - B = t k • β_seq k := by ext x; simp [add_sub_cancel_left]
      rw [heq]
      exact (continuous_const (y := t k)).isCadlag.continuous_comp₂ (hβc_seq k) continuous_mul
    have hΔk_bd : ∀ x : ℝ, |((B + t k • β_seq k) - B) x| ≤ |t k| * (M_β + 1) := fun x ↦ by
      have hβx : |β_seq k x| ≤ M_β + 1 := by
        have h1 := abs_sub_le (β_seq k x) (β x) 0
        simp only [sub_zero] at h1
        linarith [hβk x, hMβ x]
      calc |((B + t k • β_seq k) - B) x|
          = |t k| * |β_seq k x| := by
              simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                add_sub_cancel_left, abs_mul]
        _ ≤ |t k| * (M_β + 1) := mul_le_mul_of_nonneg_left hβx (abs_nonneg _)
    have hcongr_α : rkhsStieltjesInt H a b α hΔk =
        ∫ᵛ x in Set.Icc a b, (α x • φext x) ∂<•hΔk.vectorMeasure := by
      rw [rkhsStieltjesInt_def]
      refine VectorMeasure.setIntegral_congr_fun fun x hx ↦ ?_
      simp [φext, φ0, Set.IccExtend_of_mem hab φ0 hx]
    have hterm2 : ‖rkhsStieltjesInt H a b α hΔk‖ < 2 * (ε / 3) := by
      rw [hcongr_α]
      have hstep_le := hKη hΔk_cad hΔk hΔk_bd
      have hpart1 : η * C_φ * hΔk.vectorMeasure.variation.real (Set.Icc a b) ≤ ε / 3 := by
        calc η * C_φ * hΔk.vectorMeasure.variation.real (Set.Icc a b)
            ≤ η * C_φ * (2 * max M 0) :=
              mul_le_mul_of_nonneg_left (hvar_Δk k) (mul_nonneg hη_pos.le hCφ0)
          _ ≤ η * D_var := by nlinarith [hη_pos.le]
          _ = ε / 3 := by dsimp [η]; field_simp [hD_pos.ne']
      have hpart2 : K_η * (|t k| * (M_β + 1)) < ε / 3 := by
        have hpos_den : 0 < (K_η + 1) * (M_β + 1) := by positivity
        calc K_η * (|t k| * (M_β + 1))
            ≤ (K_η + 1) * (M_β + 1) * |t k| := by nlinarith [abs_nonneg (t k)]
          _ < (K_η + 1) * (M_β + 1) * (ε / (3 * ((K_η + 1) * (M_β + 1)))) :=
              mul_lt_mul_of_pos_left htk hpos_den
          _ = ε / 3 := by field_simp [hpos_den.ne']
      linarith
    rw [hsplit]
    exact (norm_add_le _ _).trans_lt (by linarith)
  refine ⟨htend1, ?_⟩
  have htend_deriv : Tendsto (fun k ↦
      rkhsStieltjesDeriv H hab hφ_bv A hAbv hBbv (α_seq k) (β_seq k) -
        rkhsStieltjesDeriv H hab hφ_bv A hAbv hBbv α β) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K_d, hKd0, hKd_spec⟩ := norm_rkhsStieltjesDeriv_le hab hφ_cont hφ_bv A hAc hAbv hBbv
    let η : ℝ := ε / (3 * (K_d + 1))
    have hη_pos : 0 < η := div_pos hε (by positivity)
    filter_upwards [hα_unif η hη_pos, hβ_unif η hη_pos] with k hαk hβk
    have hαk_bd : ∃ M₁ : ℝ, ∀ x ∈ Set.Icc a b, |α_seq k x| ≤ M₁ :=
      ⟨M_α + η, fun x hx ↦ by
        have h1 := abs_sub_le (α_seq k x) (α x) 0
        simp only [sub_zero] at h1
        linarith [hαk x hx, hMα x hx]⟩
    have hβk_bd : ∃ N₁ : ℝ, ∀ x : ℝ, |β_seq k x| ≤ N₁ :=
      ⟨M_β + η, fun x ↦ by
        have h1 := abs_sub_le (β_seq k x) (β x) 0
        simp only [sub_zero] at h1
        linarith [hβk x, hMβ x]⟩
    rw [dist_zero_right, rkhsStieltjesDeriv_sub_dir hab hφ_cont hφ_bv A hAbv (hBbv := hBbv)
      (hβc_seq k) hβc (isCadlag_stronglyMeasurable (hαc_seq k)) (isCadlag_stronglyMeasurable hαc)
      hαk_bd ⟨M_α, hMα⟩ hβk_bd ⟨M_β, hMβ⟩]
    have hbd := hKd_spec ((hβc_seq k).sub hβc) hαk hβk
    have hlt : K_d * (η + η) < ε := by
      have hpos : 0 < K_d + 1 := by positivity
      calc K_d * (η + η) ≤ (K_d + 1) * (2 * η) := by nlinarith
        _ = 2 * ε / 3 := by dsimp [η]; field_simp [hpos.ne']
        _ < ε := by linarith
    exact hbd.trans_lt hlt
  have hsum := htend1.add htend_deriv
  rw [add_zero] at hsum
  exact hsum.congr fun k ↦ by abel

end RepairedLemma6

end

end Papers.arxiv_2306_11704

