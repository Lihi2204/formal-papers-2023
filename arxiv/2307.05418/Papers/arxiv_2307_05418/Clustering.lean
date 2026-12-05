module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, Gerd Wachsmuth,
   "Stability and Genericity of Bang-Bang Controls in Affine Problems", arXiv:2307.05418,
   https://arxiv.org/abs/2307.05418, DOI: https://doi.org/10.1137/23m1586446. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.MeasureTheory.Measure.Atomless

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import PaperLib.MeasureTheory.Function.DunfordPettis
import PaperLib.MeasureTheory.VectorMeasure.UhlLyapunov
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.MeasureTheory.Function.L1Space.Dual
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Weak Clustering Principle for $L^p$ Measurable Selections

This module formalizes Appendix A.2 of Domínguez Corella and Wachsmuth (`arXiv:2307.05418`),
establishing the characterization of extreme points of $L^p$ measurable selections, weak
approximation by extreme-point selections under an $L^p$-integrable bound, and the weak
clustering principle in $L^1(X; \mathbb R^m)$ around non-bang-bang controls.

## Main declarations

* `lpSelectionSet`, `lpSelectionSet_def`, `mem_lpSelectionSet_iff`, `convex_lpSelectionSet`,
  `isClosed_lpSelectionSet`: the $L^p$ selection set $\mathcal S^p_F$ and its basic geometric and
  topological properties.
* `exists_distinct_midpoint_mem_lpSelectionSet`, `extremePoints_lpSelectionSet_eq`: Lemma
  `extpointlem` and the identity $\mathrm{ext}\,\mathcal S^p_F = \mathcal S^p_{\mathrm{ext}\,F}$.
* `exists_seq_extremePoints_tendsto_toWeakSpace`: repaired Lemma `exissequ` under an
  $L^p$-integrable domination hypothesis on $F$ for $p \in [1, \infty)$.
* `exists_seq_norm_sub_eq_and_tendsto_toWeakSpace`: Theorem `Clustering`, producing weakly
  convergent sequences in $\mathcal S^1_F$ at every small prescribed $L^1$-distance $\delta$.

## Source correspondence

* `stability_bang_bang.tex` (`arXiv:2307.05418`, Appendix A.2):
  - Eq. (`\label{S_G^p}`, L1276–1279): `lpSelectionSet`.
  - Lemma `\label{extpointlem}` (L1281–1291): `exists_distinct_midpoint_mem_lpSelectionSet`,
    `extremePoints_lpSelectionSet_eq`.
  - Lemma `\label{exissequ}` (L1295–1306): `exists_seq_extremePoints_tendsto_toWeakSpace`.
  - Theorem `\label{Clustering}` (L1310–1336): `exists_seq_norm_sub_eq_and_tendsto_toWeakSpace`.

## Formalization notes

Lemma `exissequ` in `arXiv:2307.05418` omits an $L^p$-integrable domination hypothesis on $F$,
which is required for weak compactness of $\mathcal S^p_F$; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2307_05418

section SelectionSet

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

/-- The $L^p$ selection set
$\mathcal S^p_F := \{g \in L^p(X; \mathbb R^m) : g(x) \in F(x) \text{ for a.e. } x \in X\}$. -/
@[expose] def lpSelectionSet (F : X → Set (EuclideanSpace ℝ (Fin m))) (p : ℝ≥0∞)
    (μ : Measure X) : Set (Lp (EuclideanSpace ℝ (Fin m)) p μ) :=
  {g | ∀ᵐ x ∂μ, (g : X → EuclideanSpace ℝ (Fin m)) x ∈ F x}

/-- Definitional unfolding of `lpSelectionSet`. -/
theorem lpSelectionSet_def (F : X → Set (EuclideanSpace ℝ (Fin m))) (p : ℝ≥0∞)
    (μ : Measure X) :
    lpSelectionSet F p μ =
      {g : Lp (EuclideanSpace ℝ (Fin m)) p μ |
        ∀ᵐ x ∂μ, (g : X → EuclideanSpace ℝ (Fin m)) x ∈ F x} :=
  rfl

/-- Membership characterization for `lpSelectionSet`. -/
@[simp]
theorem mem_lpSelectionSet_iff {F : X → Set (EuclideanSpace ℝ (Fin m))} {p : ℝ≥0∞}
    {μ : Measure X} {g : Lp (EuclideanSpace ℝ (Fin m)) p μ} :
    g ∈ lpSelectionSet F p μ ↔ ∀ᵐ x ∂μ, (g : X → EuclideanSpace ℝ (Fin m)) x ∈ F x :=
  Iff.rfl

/-- If `F` is pointwise convex, then `lpSelectionSet F p μ` is convex. -/
theorem convex_lpSelectionSet {F : X → Set (EuclideanSpace ℝ (Fin m))}
    (hFconv : ∀ x, Convex ℝ (F x)) (p : ℝ≥0∞) (μ : Measure X) :
    Convex ℝ (lpSelectionSet F p μ) := by
  intro u hu v hv a b ha hb hab
  rw [mem_lpSelectionSet_iff] at hu hv ⊢
  filter_upwards [hu, hv, Lp.coeFn_add (a • u) (b • v),
    Lp.coeFn_smul a u, Lp.coeFn_smul b v] with x hxu hxv hadd ha_smul hb_smul
  rw [hadd, Pi.add_apply, ha_smul, Pi.smul_apply, hb_smul, Pi.smul_apply]
  exact hFconv x hxu hxv ha hb hab

/-- If `F` is pointwise closed and `1 ≤ p`, then `lpSelectionSet F p μ` is closed in `L^p`. -/
theorem isClosed_lpSelectionSet {F : X → Set (EuclideanSpace ℝ (Fin m))}
    (hFcl : ∀ x, IsClosed (F x)) (p : ℝ≥0∞) (μ : Measure X) [Fact (1 ≤ p)] :
    IsClosed (lpSelectionSet F p μ) := by
  refine isSeqClosed_iff_isClosed.mp fun u u₀ hu hlim ↦ ?_
  have hin : TendstoInMeasure μ (fun n ↦ (u n : X → EuclideanSpace ℝ (Fin m))) atTop
      (u₀ : X → EuclideanSpace ℝ (Fin m)) :=
    tendstoInMeasure_of_tendsto_Lp hlim
  obtain ⟨ns, -, hae⟩ := hin.exists_seq_tendsto_ae
  have hmem : ∀ᵐ x ∂μ, ∀ i, (u (ns i) : X → EuclideanSpace ℝ (Fin m)) x ∈ F x :=
    ae_all_iff.mpr fun i ↦ hu (ns i)
  rw [mem_lpSelectionSet_iff]
  filter_upwards [hae, hmem] with x hx hxi
  exact (hFcl x).mem_of_tendsto hx (Eventually.of_forall hxi)

end SelectionSet

section ExtremePointLemma

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

private lemma isEffrosMeasurable_of_measurableSet_preimage_closedBall
    {Φ : X → Set (EuclideanSpace ℝ (Fin m))}
    (hΦ : ∀ (c : EuclideanSpace ℝ (Fin m)) (r : ℝ), 0 < r →
      MeasurableSet (SetValuedMap.preimage Φ (Metric.closedBall c r))) :
    IsEffrosMeasurable Φ := by
  intro U hU
  obtain ⟨c, hc⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin m))
  let B : ℕ × ℕ → Set (EuclideanSpace ℝ (Fin m)) :=
    fun p ↦ Metric.closedBall (c p.1) (1 / ((p.2 : ℝ) + 1))
  let I : Set (ℕ × ℕ) := {p : ℕ × ℕ | B p ⊆ U}
  have hU_eq : U = ⋃ p ∈ I, B p := by
    refine Subset.antisymm (fun y hy ↦ ?_) (iUnion₂_subset fun _ hp ↦ hp)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hy
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < ε / 3)
    obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp (hc y) (1 / ((k : ℝ) + 1)) (by positivity)
    refine mem_biUnion (x := (n, k)) (fun z hz ↦ hball ?_) ?_
    · rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hz
      have hd := (dist_triangle z (c n) y).trans_eq (by rw [dist_comm (c n) y])
      linarith [hn.le]
    · rw [Metric.mem_closedBall]; exact hn.le
  have hpre : SetValuedMap.preimage Φ U = ⋃ p ∈ I, SetValuedMap.preimage Φ (B p) := by
    ext x; simp only [SetValuedMap.mem_preimage_iff, mem_iUnion]
    refine ⟨fun ⟨y, hyΦ, hyU⟩ ↦ ?_, fun ⟨p, hp, y, hyΦ, hyB⟩ ↦ ⟨y, hyΦ, hU_eq ▸ mem_biUnion hp hyB⟩⟩
    obtain ⟨p, hp, hyB⟩ := mem_iUnion₂.mp (hU_eq ▸ hyU)
    exact ⟨p, hp, y, hyΦ, hyB⟩
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable I) fun p _ ↦
    hΦ (c p.1) (1 / ((p.2 : ℝ) + 1)) (by positivity)

private lemma measurableSet_nonempty_inter_le_of_isCompact
    (C : Set (EuclideanSpace ℝ (Fin m))) (hC : IsCompact C)
    (φ : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (hφ_meas : ∀ q, Measurable (fun x ↦ φ x q)) (hφ_cont : ∀ x, Continuous (φ x)) :
    MeasurableSet {x : X | (C ∩ {v | φ x v ≤ 0}).Nonempty} := by
  obtain ⟨D₀, hD₀_count, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense C
  let D : Set (EuclideanSpace ℝ (Fin m)) := Subtype.val '' D₀
  have hD_sub : D ⊆ C := Subtype.coe_image_subset C D₀
  have hD_dense : C ⊆ closure D := fun v hv ↦
    image_closure_subset_closure_image continuous_subtype_val ⟨⟨v, hv⟩, hD₀_dense ⟨v, hv⟩, rfl⟩
  have h_eq : {x : X | (C ∩ {v | φ x v ≤ 0}).Nonempty} =
      ⋂ j : ℕ, ⋃ q ∈ D, {x : X | φ x q < 1 / ((j : ℝ) + 1)} := by
    ext x; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, Set.Nonempty, mem_inter_iff]
    refine ⟨fun ⟨v, hvC, hvφ⟩ j ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨q, hqD, hq_lt⟩ := (closure_inter_open_nonempty_iff (isOpen_lt (hφ_cont x)
          continuous_const)).mp
        ⟨v, hD_dense hvC, lt_of_le_of_lt hvφ (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1))⟩
      exact ⟨q, hqD, hq_lt⟩
    · choose q hqD hq_lt using h
      obtain ⟨v, hvC, ψ, hψ_mono, hψ_lim⟩ := hC.tendsto_subseq fun j ↦ hD_sub (hqD j)
      exact ⟨v, hvC, le_of_tendsto_of_tendsto' ((hφ_cont x).continuousAt.tendsto.comp hψ_lim)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop)
        fun r ↦ (hq_lt (ψ r)).le⟩
  rw [h_eq]
  exact MeasurableSet.iInter fun j ↦
    MeasurableSet.biUnion (hD₀_count.image Subtype.val) fun q _ ↦ (hφ_meas q) measurableSet_Iio

private lemma measurable_infDist_shift_castaing
    {F : X → Set (EuclideanSpace ℝ (Fin m))}
    (hF_ne : ∀ x, (F x).Nonempty) (hF_closed : ∀ x, IsClosed (F x))
    (hF_meas : IsEffrosMeasurable F) {g : X → EuclideanSpace ℝ (Fin m)} (hg : Measurable g)
    (v : EuclideanSpace ℝ (Fin m)) :
    Measurable (fun x ↦ Metric.infDist (g x + v) (F x)) := by
  let σ := castaingSeq hF_ne hF_closed hF_meas
  have h_eq : (fun x ↦ Metric.infDist (g x + v) (F x)) =
      fun x ↦ ENNReal.toReal (⨅ k : ℕ, edist (g x + v) (σ k x)) := by
    ext x
    change ENNReal.toReal (Metric.infEDist (g x + v) (F x)) = _
    rw [← closure_range_castaingSeq_eq hF_ne hF_closed hF_meas x, Metric.infEDist_closure]
    congr 1
    refine le_antisymm (le_iInf fun k ↦ Metric.infEDist_le_edist_of_mem (mem_range_self k)) ?_
    exact le_iInf₂ fun y ⟨k, hk⟩ ↦ hk ▸ iInf_le (fun i ↦ edist (g x + v) (σ i x)) k
  rw [h_eq]
  exact (Measurable.iInf fun k ↦
    (hg.add measurable_const).edist
      (measurable_castaingSeq hF_ne hF_closed hF_meas k)).ennreal_toReal

private lemma mem_symmPerturb_iff_not_mem_extremePoints
    {F : Set (EuclideanSpace ℝ (Fin m))} (hFconv : Convex ℝ F)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ F) :
    y ∉ Set.extremePoints ℝ F ↔
      ∃ k : ℕ, ∃ v : EuclideanSpace ℝ (Fin m), 1 / ((k : ℝ) + 1) ≤ ‖v‖ ∧ y + v ∈ F ∧ y - v ∈ F := by
  constructor
  · intro hnot
    rw [mem_extremePoints] at hnot; push Not at hnot
    obtain ⟨x₁, hx₁, x₂, hx₂, ⟨a, b, ha, hb, hab, hxy⟩, hne⟩ := hnot hy
    have hx₁₂ : x₁ ≠ x₂ := by
      rintro rfl
      have hxy1 : x₁ = y := by rw [← hxy, ← add_smul, hab, one_smul]
      exact hne hxy1 hxy1
    let t : ℝ := min a b
    let v : EuclideanSpace ℝ (Fin m) := t • (x₁ - x₂)
    have ht_pos : 0 < t := lt_min ha hb
    have hv_pos : 0 < ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact mul_pos ht_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx₁₂))
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hv_pos
    refine ⟨k, v, hk.le, ?_, ?_⟩
    · rw [show y + v = (a + t) • x₁ + (b - t) • x₂ by dsimp [v]; rw [← hxy, smul_sub]; module]
      exact hFconv hx₁ hx₂ (by linarith) (by linarith [min_le_right a b]) (by linarith)
    · rw [show y - v = (a - t) • x₁ + (b + t) • x₂ by dsimp [v]; rw [← hxy, smul_sub]; module]
      exact hFconv hx₁ hx₂ (by linarith [min_le_left a b]) (by linarith) (by linarith)
  · rintro ⟨k, v, hv_norm, hadd, hsub⟩ hext
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hv_norm
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    have hopen : y ∈ openSegment ℝ (y + v) (y - v) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    exact hv_ne (add_eq_left.mp ((mem_extremePoints.mp hext).2 (y + v) hadd (y - v) hsub hopen).1)

private def symmPerturbSet (k : ℕ) (f₀ : X → EuclideanSpace ℝ (Fin m))
    (F : X → Set (EuclideanSpace ℝ (Fin m))) (x : X) : Set (EuclideanSpace ℝ (Fin m)) :=
  {v | 1 / ((k : ℝ) + 1) ≤ ‖v‖ ∧ f₀ x + v ∈ F x ∧ f₀ x - v ∈ F x}

private lemma symmPerturbSet_props
    {F : X → Set (EuclideanSpace ℝ (Fin m))} (hFm : IsEffrosMeasurable F)
    (hFne : ∀ x, (F x).Nonempty) (hFcl : ∀ x, IsClosed (F x))
    {f₀ : X → EuclideanSpace ℝ (Fin m)} (hf₀ : Measurable f₀) (k : ℕ) :
    (∀ x, IsClosed (symmPerturbSet k f₀ F x)) ∧
      IsEffrosMeasurable (symmPerturbSet k f₀ F) ∧
      MeasurableSet {x : X | (symmPerturbSet k f₀ F x).Nonempty} := by
  let φ : X → EuclideanSpace ℝ (Fin m) → ℝ := fun x v ↦
    max (1 / ((k : ℝ) + 1) - ‖v‖)
      (max (Metric.infDist (f₀ x + v) (F x)) (Metric.infDist (f₀ x - v) (F x)))
  have hV_eq : ∀ x, symmPerturbSet k f₀ F x = {v | φ x v ≤ 0} := fun x ↦ by
    ext v; simp only [symmPerturbSet, φ, mem_ofPred_eq, max_le_iff, sub_nonpos]
    have h0 : ∀ y, Metric.infDist y (F x) ≤ 0 ↔ y ∈ F x := fun y ↦
      ⟨fun h ↦ ((hFcl x).mem_iff_infDist_zero (hFne x)).mpr (le_antisymm h Metric.infDist_nonneg),
        fun h ↦ (((hFcl x).mem_iff_infDist_zero (hFne x)).mp h).le⟩
    rw [h0, h0]
  have hφ_cont : ∀ x, Continuous (φ x) := fun x ↦
    (continuous_const.sub continuous_norm).max
      (((Metric.continuous_infDist_pt (F x)).comp (continuous_const.add continuous_id)).max
        ((Metric.continuous_infDist_pt (F x)).comp (continuous_const.sub continuous_id)))
  have hφ_meas : ∀ v, Measurable (fun x ↦ φ x v) := fun v ↦
    (measurable_const.sub measurable_const).max
      ((measurable_infDist_shift_castaing hFne hFcl hFm hf₀ v).max
        (by simpa only [sub_eq_add_neg] using
          measurable_infDist_shift_castaing hFne hFcl hFm hf₀ (-v)))
  have h_eff : IsEffrosMeasurable (symmPerturbSet k f₀ F) :=
    isEffrosMeasurable_of_measurableSet_preimage_closedBall fun c r _ ↦ by
      rw [show SetValuedMap.preimage (symmPerturbSet k f₀ F) (Metric.closedBall c r) =
          {x : X | (Metric.closedBall c r ∩ {v | φ x v ≤ 0}).Nonempty} by
        ext x; simp [SetValuedMap.mem_preimage_iff, hV_eq x, inter_comm]]
      exact measurableSet_nonempty_inter_le_of_isCompact (Metric.closedBall c r)
        (isCompact_closedBall c r) φ hφ_meas hφ_cont
  refine ⟨fun x ↦ ?_, h_eff, ?_⟩
  · rw [hV_eq x]; exact isClosed_le (hφ_cont x) continuous_const
  · rw [show {x : X | (symmPerturbSet k f₀ F x).Nonempty} =
        SetValuedMap.preimage (symmPerturbSet k f₀ F) univ by ext x; simp]
    exact h_eff univ isOpen_univ

/-- **Lemma `extpointlem`**: if $F$ is Effros measurable with nonempty compact convex values and
$f \in \mathcal S^p_F$ fails to lie in $\mathrm{ext}\,F(x)$ on a set of positive measure, then $f$
is the midpoint of two distinct selections $\alpha, \beta \in \mathcal S^p_F$ (retaining the
source hypothesis $1 \le p$, though the algebraic selection argument works for all $p$). -/
@[nolint unusedArguments]
theorem exists_distinct_midpoint_mem_lpSelectionSet
    {μ : Measure X} [SigmaFinite μ]
    {F : X → Set (EuclideanSpace ℝ (Fin m))} (hFm : IsEffrosMeasurable F)
    (hFne : ∀ x, (F x).Nonempty) (hFcomp : ∀ x, IsCompact (F x))
    (hFconv : ∀ x, Convex ℝ (F x)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : Lp (EuclideanSpace ℝ (Fin m)) p μ} (hf : f ∈ lpSelectionSet F p μ)
    {E : Set X} (hEpos : 0 < μ E)
    (hE : ∀ᵐ x ∂(μ.restrict E),
      (f : X → EuclideanSpace ℝ (Fin m)) x ∉ Set.extremePoints ℝ (F x)) :
    ∃ α ∈ lpSelectionSet F p μ, ∃ β ∈ lpSelectionSet F p μ,
      α ≠ β ∧ f = (1 / 2 : ℝ) • (α + β) := by
  let f₀ : X → EuclideanSpace ℝ (Fin m) := (Lp.aestronglyMeasurable f).mk f
  have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hf₀_ae : (f : X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hFcl : ∀ x, IsClosed (F x) := fun x ↦ (hFcomp x).isClosed
  let V : ℕ → X → Set (EuclideanSpace ℝ (Fin m)) := fun k ↦ symmPerturbSet k f₀ F
  have hprops := fun k ↦ symmPerturbSet_props hFm hFne hFcl hf₀_meas k
  let D : ℕ → Set X := fun k ↦ {x | (V k x).Nonempty}
  have hD_meas : ∀ k, MeasurableSet (D k) := fun k ↦ (hprops k).2.2
  have hU_pos : 0 < μ (⋃ k, D k) := by
    have h_ae_E : ∀ᵐ x ∂(μ.restrict E), x ∈ ⋃ k, D k := by
      filter_upwards [hE, ae_restrict_of_ae hf, ae_restrict_of_ae hf₀_ae] with x hxE hxf hxf₀
      rw [hxf₀] at hxE hxf
      exact mem_iUnion.mpr ((mem_symmPerturb_iff_not_mem_extremePoints (hFconv x) hxf).mp hxE)
    have h_null : μ ((⋃ k, D k)ᶜ ∩ E) = 0 := by
      rw [← Measure.restrict_apply (MeasurableSet.iUnion hD_meas).compl]; exact ae_iff.mp h_ae_E
    refine hEpos.trans_le ((measure_mono (t := (⋃ k, D k) ∪ ((⋃ k, D k)ᶜ ∩ E)) fun x hx ↦ ?_).trans
      ((measure_union_le _ _).trans_eq (by rw [h_null, add_zero])))
    by_cases hxU : x ∈ ⋃ k, D k <;> [exact Or.inl hxU; exact Or.inr ⟨hxU, hx⟩]
  obtain ⟨k, hk_pos⟩ : ∃ k, 0 < μ (D k) := by
    by_contra! hzero
    exact hU_pos.ne' (measure_iUnion_null_iff.mpr fun k ↦ le_antisymm (hzero k) bot_le)
  obtain ⟨n, hn_pos⟩ : ∃ n, 0 < μ (spanningSets μ n ∩ D k) := by
    by_contra! hzero
    have h_cov : D k = ⋃ n, spanningSets μ n ∩ D k := by
      rw [← iUnion_inter, iUnion_spanningSets, univ_inter]
    exact hk_pos.ne' (h_cov ▸ measure_iUnion_null_iff.mpr fun n ↦ le_antisymm (hzero n) bot_le)
  let B : Set X := spanningSets μ n ∩ D k
  have hBm : MeasurableSet B := (measurableSet_spanningSets μ n).inter (hD_meas k)
  have hB_fin : μ B < ∞ :=
    (measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top μ n)
  classical
  let W : X → Set (EuclideanSpace ℝ (Fin m)) := fun x ↦ if x ∈ B then V k x else {0}
  have hW_ne : ∀ x, (W x).Nonempty := fun x ↦ by
    by_cases hx : x ∈ B
    · simp only [W, hx, ↓reduceIte]; exact (inter_subset_right : B ⊆ D k) hx
    · simp only [W, hx, ↓reduceIte, singleton_nonempty]
  have hW_cl : ∀ x, IsClosed (W x) := fun x ↦ by
    by_cases hx : x ∈ B <;> simp only [W, hx, ↓reduceIte]
    exacts [(hprops k).1 x, isClosed_singleton]
  have hW_eff : IsEffrosMeasurable W := fun U hU ↦ by
    have hpre : SetValuedMap.preimage W U =
        (B ∩ SetValuedMap.preimage (V k) U) ∪ (Bᶜ ∩ SetValuedMap.preimage (fun _ ↦ {0}) U) := by
      ext x; by_cases hx : x ∈ B <;> simp [W, hx, SetValuedMap.mem_preimage_iff]
    rw [hpre]
    exact (hBm.inter ((hprops k).2.1 U hU)).union
      (hBm.compl.inter ((isEffrosMeasurable_const {0}) U hU))
  let v : X → EuclideanSpace ℝ (Fin m) := measurableSelection hW_ne hW_cl hW_eff
  have hv_meas : Measurable v := measurable_measurableSelection hW_ne hW_cl hW_eff
  obtain ⟨R, hR_pos⟩ : ∃ R : ℕ, 0 < μ (B ∩ {x | ‖v x‖ ≤ (R : ℝ)}) := by
    by_contra! hzero
    have h_cov : B ⊆ ⋃ R : ℕ, (B ∩ {x | ‖v x‖ ≤ (R : ℝ)}) := fun x hx ↦
      let ⟨R, hR⟩ := exists_nat_ge ‖v x‖; mem_iUnion.mpr ⟨R, hx, hR⟩
    exact hn_pos.not_ge ((measure_mono h_cov).trans_eq
      (measure_iUnion_null_iff.mpr fun R ↦ le_antisymm (hzero R) bot_le))
  let B' : Set X := B ∩ {x | ‖v x‖ ≤ (R : ℝ)}
  have hB'm : MeasurableSet B' := hBm.inter (measurableSet_le hv_meas.norm measurable_const)
  have hB'_fin : μ B' < ∞ := (measure_mono inter_subset_left).trans_lt hB_fin
  let w : X → EuclideanSpace ℝ (Fin m) := B'.indicator v
  have hw_memLp : MemLp w p μ := by
    have : IsFiniteMeasure (μ.restrict B') := ⟨by simpa using hB'_fin⟩
    refine (memLp_indicator_iff_restrict hB'm.nullMeasurableSet).mpr
      (MemLp.of_bound hv_meas.aestronglyMeasurable (R : ℝ) ?_)
    rw [ae_restrict_iff' hB'm]; exact ae_of_all _ fun _ hx ↦ hx.2
  let wLp : Lp (EuclideanSpace ℝ (Fin m)) p μ := hw_memLp.toLp w
  have hwLp_ae : (wLp : X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ] w := hw_memLp.coeFn_toLp
  refine ⟨f + wLp, ?_, f - wLp, ?_, ?_, by module⟩
  · rw [mem_lpSelectionSet_iff]
    filter_upwards [hf, hf₀_ae, hwLp_ae, Lp.coeFn_add f wLp] with x hfx hfx₀ hwx hadd
    rw [hadd, Pi.add_apply, hwx]
    by_cases hx : x ∈ B'
    · have hvW := measurableSelection_mem hW_ne hW_cl hW_eff x
      simp only [W, (inter_subset_left : B' ⊆ B) hx, ↓reduceIte] at hvW
      rw [hfx₀, show w x = v x from indicator_of_mem hx v]; exact hvW.2.1
    · rw [show w x = 0 from indicator_of_notMem hx v, add_zero]; exact hfx
  · rw [mem_lpSelectionSet_iff]
    filter_upwards [hf, hf₀_ae, hwLp_ae, Lp.coeFn_sub f wLp] with x hfx hfx₀ hwx hsub
    rw [hsub, Pi.sub_apply, hwx]
    by_cases hx : x ∈ B'
    · have hvW := measurableSelection_mem hW_ne hW_cl hW_eff x
      simp only [W, (inter_subset_left : B' ⊆ B) hx, ↓reduceIte] at hvW
      rw [hfx₀, show w x = v x from indicator_of_mem hx v]; exact hvW.2.2
    · rw [show w x = 0 from indicator_of_notMem hx v, sub_zero]; exact hfx
  · intro heq
    have hw0 : wLp = 0 := (smul_eq_zero.mp (show (2 : ℝ) • wLp = 0 by
      calc (2 : ℝ) • wLp = f + wLp - (f - wLp) := by module
        _ = 0 := sub_eq_zero.mpr heq)).resolve_left (by norm_num)
    have h_ae0 : (wLp : X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ] 0 := by
      rw [hw0]; exact Lp.coeFn_zero _ p μ
    have hsub : B' ⊆ {x | ¬((wLp : X → EuclideanSpace ℝ (Fin m)) x = w x ∧
        (wLp : X → EuclideanSpace ℝ (Fin m)) x = 0)} := fun x hx ⟨h1, h2⟩ ↦ by
      have hv0 : v x = 0 := by rw [← show w x = v x from indicator_of_mem hx v, ← h1, h2]
      have hvW := measurableSelection_mem hW_ne hW_cl hW_eff x
      simp only [W, (inter_subset_left : B' ⊆ B) hx, ↓reduceIte] at hvW
      have hnorm : 1 / ((k : ℝ) + 1) ≤ ‖v x‖ := hvW.1
      rw [hv0, norm_zero] at hnorm
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    exact hR_pos.ne' (measure_mono_null hsub (ae_iff.mp (hwLp_ae.and h_ae0)))

/-- **Extreme points of `lpSelectionSet`**: for a compact-convex-valued Effros-measurable
multifunction $F$ on a $\sigma$-finite measure space,
$\mathrm{ext}\,\mathcal S^p_F = \mathcal S^p_{\mathrm{ext}\,F}$. -/
theorem extremePoints_lpSelectionSet_eq
    {μ : Measure X} [SigmaFinite μ]
    {F : X → Set (EuclideanSpace ℝ (Fin m))} (hFm : IsEffrosMeasurable F)
    (hFne : ∀ x, (F x).Nonempty) (hFcomp : ∀ x, IsCompact (F x))
    (hFconv : ∀ x, Convex ℝ (F x)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Set.extremePoints ℝ (lpSelectionSet F p μ) =
      lpSelectionSet (fun x ↦ Set.extremePoints ℝ (F x)) p μ := by
  ext f; constructor
  · intro hf_ext
    have hf : f ∈ lpSelectionSet F p μ := hf_ext.1
    by_contra hnot
    rw [mem_lpSelectionSet_iff] at hnot
    let f₀ : X → EuclideanSpace ℝ (Fin m) := (Lp.aestronglyMeasurable f).mk f
    have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
    have hf₀_ae : (f : X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ] f₀ :=
      (Lp.aestronglyMeasurable f).ae_eq_mk
    let E : Set X := ⋃ k, {x | (symmPerturbSet k f₀ F x).Nonempty}
    have hEm : MeasurableSet E := MeasurableSet.iUnion fun k ↦
      (symmPerturbSet_props hFm hFne (fun x ↦ (hFcomp x).isClosed) hf₀_meas k).2.2
    have hE_pos : 0 < μ E := by
      by_contra! hzero
      apply hnot
      filter_upwards [hf, hf₀_ae, compl_mem_ae_iff.mpr (le_antisymm hzero bot_le)] with
        x hfx hfx₀ hxE
      rw [hfx₀] at hfx ⊢
      by_contra hnot_ext
      exact hxE (mem_iUnion.mpr ((mem_symmPerturb_iff_not_mem_extremePoints (hFconv x) hfx).mp
        hnot_ext))
    have hE_ae : ∀ᵐ x ∂(μ.restrict E),
        (f : X → EuclideanSpace ℝ (Fin m)) x ∉ Set.extremePoints ℝ (F x) := by
      rw [ae_restrict_iff' hEm]
      filter_upwards [hf, hf₀_ae] with x hfx hfx₀ hxE
      rw [hfx₀] at hfx ⊢
      exact (mem_symmPerturb_iff_not_mem_extremePoints (hFconv x) hfx).mpr (mem_iUnion.mp hxE)
    obtain ⟨α, hα, β, hβ, hne, hmid⟩ :=
      exists_distinct_midpoint_mem_lpSelectionSet hFm hFne hFcomp hFconv hf hE_pos hE_ae
    have hopen : f ∈ openSegment ℝ α β :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simpa [smul_add] using hmid.symm⟩
    have h_eq := (mem_extremePoints.mp hf_ext).2 α hα β hβ hopen
    exact hne (h_eq.1.trans h_eq.2.symm)
  · intro hf_ext
    refine mem_extremePoints.mpr ⟨?_, fun α hα β hβ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    · rw [mem_lpSelectionSet_iff]
      exact (mem_lpSelectionSet_iff.mp hf_ext).mono fun _ hx ↦ hx.1
    · have hae : ∀ᵐ x ∂μ, ((α : X → EuclideanSpace ℝ (Fin m)) x = f x ∧
          (β : X → EuclideanSpace ℝ (Fin m)) x = f x) := by
        filter_upwards [mem_lpSelectionSet_iff.mp hf_ext, hα, hβ,
          Lp.coeFn_add (a • α) (b • β), Lp.coeFn_smul a α, Lp.coeFn_smul b β] with
          x hfx hαx hβx hadd has hbs
        refine (mem_extremePoints.mp hfx).2 _ hαx _ hβx ⟨a, b, ha, hb, hab, ?_⟩
        rw [← Pi.smul_apply, ← has, ← Pi.smul_apply, ← hbs, ← Pi.add_apply, ← hadd, hcomb]
      exact ⟨Lp.ext (hae.mono fun _ h ↦ h.1), Lp.ext (hae.mono fun _ h ↦ h.2)⟩

end ExtremePointLemma

section WeakCompactnessSelection

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

private def coordCLM (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin m) :
    Lp (EuclideanSpace ℝ (Fin m)) p μ →L[ℝ] Lp ℝ p μ :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) i).compLpL p μ

private lemma coordCLM_coeFn (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin m)
    (f : Lp (EuclideanSpace ℝ (Fin m)) p μ) :
    ((coordCLM μ p i f : Lp ℝ p μ) : X → ℝ) =ᵐ[μ]
      fun x ↦ (f : X → EuclideanSpace ℝ (Fin m)) x i :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) i).coeFn_compLpL f

private def embedCLM (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin m) :
    Lp ℝ p μ →L[ℝ] Lp (EuclideanSpace ℝ (Fin m)) p μ :=
  (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
    (EuclideanSpace.single i (1 : ℝ))).compLpL p μ

private lemma embedCLM_coeFn (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin m)
    (g : Lp ℝ p μ) :
    ((embedCLM μ p i g : Lp (EuclideanSpace ℝ (Fin m)) p μ) : X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ]
      fun x ↦ (g : X → ℝ) x • EuclideanSpace.single i (1 : ℝ) :=
  (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
    (EuclideanSpace.single i (1 : ℝ))).coeFn_compLpL g

private lemma lp_coeFn_finset_sum {E : Type*} [NormedAddCommGroup E] {μ : Measure X}
    {p : ℝ≥0∞} {ι : Type*} (s : Finset ι) (f : ι → Lp E p μ) :
    ((∑ i ∈ s, f i : Lp E p μ) : X → E) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : X → E) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using show ((0 : Lp E p μ) : X → E) =ᵐ[μ] fun _ ↦ 0 from
      Lp.coeFn_zero E p μ
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

private lemma sum_embedCLM_coordCLM (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp (EuclideanSpace ℝ (Fin m)) p μ) :
    ∑ i : Fin m, embedCLM μ p i (coordCLM μ p i f) = f := by
  refine Lp.ext ?_
  have h1 := lp_coeFn_finset_sum Finset.univ (fun i ↦ embedCLM μ p i (coordCLM μ p i f))
  have h2 : ∀ᵐ x ∂μ, ∀ i : Fin m,
      ((embedCLM μ p i (coordCLM μ p i f) : Lp (EuclideanSpace ℝ (Fin m)) p μ) :
        X → EuclideanSpace ℝ (Fin m)) x =
      (f : X → EuclideanSpace ℝ (Fin m)) x i • EuclideanSpace.single i (1 : ℝ) :=
    ae_all_iff.mpr fun i ↦ by
      filter_upwards [embedCLM_coeFn μ p i (coordCLM μ p i f),
        coordCLM_coeFn μ p i f] with x hx1 hx2
      rw [hx1, hx2]
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1]
  simp_rw [hx2]
  ext j
  simp [WithLp.ofLp_sum, WithLp.ofLp_smul, EuclideanSpace.single, Pi.single_apply]

private def indicatorLpCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Set X) (hS : MeasurableSet S) :
    Lp E p μ →L[ℝ] Lp E p μ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ((Lp.memLp u).indicator hS.nullMeasurableSet).toLp (S.indicator u)
      map_add' := fun u v ↦ by
        have hu := (Lp.memLp u).indicator hS.nullMeasurableSet
        have hv := (Lp.memLp v).indicator hS.nullMeasurableSet
        rw [← hu.toLp_add hv]
        refine MemLp.toLp_congr ((Lp.memLp (u + v)).indicator hS.nullMeasurableSet) (hu.add hv) ?_
        filter_upwards [Lp.coeFn_add u v] with x hx
        by_cases hxS : x ∈ S
        · simp only [indicator_of_mem hxS, hx, Pi.add_apply]
        · simp only [indicator_of_notMem hxS, Pi.add_apply, add_zero]
      map_smul' := fun c u ↦ by
        have hu := (Lp.memLp u).indicator hS.nullMeasurableSet
        rw [RingHom.id_apply, ← hu.toLp_const_smul c]
        refine MemLp.toLp_congr ((Lp.memLp (c • u)).indicator hS.nullMeasurableSet)
          (hu.const_smul c) ?_
        filter_upwards [Lp.coeFn_smul c u] with x hx
        by_cases hxS : x ∈ S
        · simp only [indicator_of_mem hxS, hx, Pi.smul_apply]
        · simp only [indicator_of_notMem hxS, Pi.smul_apply, smul_zero] }
    1 fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hu := (Lp.memLp u).indicator hS.nullMeasurableSet
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) ?_
      rw [eLpNorm_congr_ae hu.coeFn_toLp]
      exact eLpNorm_indicator_le _ hS.nullMeasurableSet

private lemma indicatorLpCLM_coeFn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)] {S : Set X} (hS : MeasurableSet S)
    (u : Lp E p μ) :
    (indicatorLpCLM μ p S hS u : X → E) =ᵐ[μ] S.indicator u :=
  ((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp

private lemma indicatorLpCLM_add_compl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)] {S : Set X} (hS : MeasurableSet S)
    (u : Lp E p μ) :
    indicatorLpCLM μ p S hS u + indicatorLpCLM μ p Sᶜ hS.compl u = u := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (indicatorLpCLM μ p S hS u) (indicatorLpCLM μ p Sᶜ hS.compl u),
    indicatorLpCLM_coeFn μ p hS u, indicatorLpCLM_coeFn μ p hS.compl u] with x hadd h1 h2
  rw [hadd, Pi.add_apply, h1, h2]
  by_cases hx : x ∈ S <;> simp [hx]

private lemma indicatorLpCLM_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)] {A S : Set X}
    (hA : MeasurableSet A) (hS : MeasurableSet S) (hAS : A ⊆ S) (u : Lp E p μ) :
    indicatorLpCLM μ p (S \ A) (hS.diff hA) u =
      indicatorLpCLM μ p S hS u - indicatorLpCLM μ p A hA u := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (indicatorLpCLM μ p S hS u) (indicatorLpCLM μ p A hA u),
    indicatorLpCLM_coeFn μ p (hS.diff hA) u,
    indicatorLpCLM_coeFn μ p hS u, indicatorLpCLM_coeFn μ p hA u] with x hsub h1 h2 h3
  rw [hsub, Pi.sub_apply, h1, h2, h3]
  by_cases hxA : x ∈ A
  · simp [hxA, hAS hxA]
  · by_cases hxS : x ∈ S <;> simp [hxA, hxS]

private lemma indicatorLpCLM_embedCLM (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {S : Set X} (hS : MeasurableSet S) (i : Fin m) (g : Lp ℝ p μ) :
    indicatorLpCLM μ p S hS (embedCLM μ p i g) = embedCLM μ p i (indicatorLpCLM μ p S hS g) := by
  refine Lp.ext ?_
  filter_upwards [indicatorLpCLM_coeFn μ p hS (embedCLM μ p i g),
    embedCLM_coeFn μ p i (indicatorLpCLM μ p S hS g),
    embedCLM_coeFn μ p i g, indicatorLpCLM_coeFn μ p hS g] with x h1 h2 h3 h4
  rw [h1, h2]
  by_cases hx : x ∈ S <;> simp [hx, h3, h4]

private def zeroExtendLpCLM (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {B : Set X} (hB : MeasurableSet B) : Lp ℝ p (μ.restrict B) →L[ℝ] Lp ℝ p μ :=
  LinearMap.mkContinuous
    { toFun := fun w ↦
        ((memLp_indicator_iff_restrict hB.nullMeasurableSet).2
          (Lp.memLp (μ := μ.restrict B) w)).toLp (B.indicator w)
      map_add' := fun w₁ w₂ ↦ by
        have hm₁ := (memLp_indicator_iff_restrict hB.nullMeasurableSet).2
          (Lp.memLp (μ := μ.restrict B) w₁)
        have hm₂ := (memLp_indicator_iff_restrict hB.nullMeasurableSet).2
          (Lp.memLp (μ := μ.restrict B) w₂)
        rw [← hm₁.toLp_add hm₂]
        refine MemLp.toLp_congr ((memLp_indicator_iff_restrict hB.nullMeasurableSet).2
          (Lp.memLp (μ := μ.restrict B) (w₁ + w₂))) (hm₁.add hm₂) ?_
        filter_upwards [(ae_restrict_iff' hB).1 (Lp.coeFn_add w₁ w₂)] with x hx
        by_cases hxB : x ∈ B
        · simp only [indicator_of_mem hxB, hx hxB, Pi.add_apply]
        · simp only [indicator_of_notMem hxB, Pi.add_apply, add_zero]
      map_smul' := fun c w ↦ by
        have hm := (memLp_indicator_iff_restrict hB.nullMeasurableSet).2
          (Lp.memLp (μ := μ.restrict B) w)
        rw [RingHom.id_apply, ← hm.toLp_const_smul c]
        refine MemLp.toLp_congr ((memLp_indicator_iff_restrict hB.nullMeasurableSet).2
          (Lp.memLp (μ := μ.restrict B) (c • w))) (hm.const_smul c) ?_
        filter_upwards [(ae_restrict_iff' hB).1 (Lp.coeFn_smul c w)] with x hx
        by_cases hxB : x ∈ B
        · simp only [indicator_of_mem hxB, hx hxB, Pi.smul_apply]
        · simp only [indicator_of_notMem hxB, Pi.smul_apply, smul_zero] }
    1 fun w ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hm := (memLp_indicator_iff_restrict hB.nullMeasurableSet).2
        (Lp.memLp (μ := μ.restrict B) w)
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top w) ?_
      rw [eLpNorm_congr_ae hm.coeFn_toLp,
        eLpNorm_indicator_eq_eLpNorm_restrict hB.nullMeasurableSet]

private lemma zeroExtendLpCLM_coeFn (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {B : Set X} (hB : MeasurableSet B) (w : Lp ℝ p (μ.restrict B)) :
    (zeroExtendLpCLM μ p hB w : X → ℝ) =ᵐ[μ] B.indicator w :=
  ((memLp_indicator_iff_restrict hB.nullMeasurableSet).2
    (Lp.memLp (μ := μ.restrict B) w)).coeFn_toLp

private def restrictLp (μ : Measure X) (p : ℝ≥0∞) (B : Set X) (u : Lp ℝ p μ) :
    Lp ℝ p (μ.restrict B) :=
  ((Lp.memLp (μ := μ) u).restrict B).toLp u

private lemma zeroExtendLpCLM_indicator_restrictLp (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) (u : Lp ℝ p μ) :
    zeroExtendLpCLM μ p hB (indicatorLpCLM (μ.restrict B) p A hA (restrictLp μ p B u)) =
      indicatorLpCLM μ p A hA u := by
  refine Lp.ext ?_
  have h1 := zeroExtendLpCLM_coeFn μ p hB
    (indicatorLpCLM (μ.restrict B) p A hA (restrictLp μ p B u))
  have h2 := (ae_restrict_iff' hB).mp
    (indicatorLpCLM_coeFn (μ.restrict B) p hA (restrictLp μ p B u))
  have h3 := (ae_restrict_iff' hB).mp ((Lp.memLp (μ := μ) u).restrict B).coeFn_toLp
  filter_upwards [h1, h2, h3, indicatorLpCLM_coeFn μ p hA u] with x hx1 hx2 hx3 hx4
  rw [hx1, hx4]
  by_cases hxB : x ∈ B
  · rw [indicator_of_mem hxB, hx2 hxB]
    by_cases hxA : x ∈ A
    · simp [hxA, show (restrictLp μ p B u : X → ℝ) x = u x from hx3 hxB]
    · simp [hxA]
  · have hxA : x ∉ A := fun h ↦ hxB (hAB h)
    simp [hxB, hxA]

private lemma bounded_lpSelectionSet {μ : Measure X} {F : X → Set (EuclideanSpace ℝ (Fin m))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hbound : ∃ h : Lp ℝ p μ, ∀ᵐ x ∂μ, ∀ v ∈ F x, ‖v‖ ≤ (h : X → ℝ) x) :
    Bornology.IsBounded (lpSelectionSet F p μ) := by
  obtain ⟨h, hh⟩ := hbound
  refine isBounded_iff_forall_norm_le.mpr ⟨‖h‖, fun g hg ↦ ?_⟩
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top h) (eLpNorm_mono_ae (Lp.aestronglyMeasurable g) ?_)
  filter_upwards [hg, hh] with x hgx hhx
  exact (hhx _ hgx).trans (le_abs_self _)

private lemma isSeqCompact_toWeakSpace_lpSelectionSet_one {μ : Measure X}
    {F : X → Set (EuclideanSpace ℝ (Fin m))} (hFcl : ∀ x, IsClosed (F x))
    (hFconv : ∀ x, Convex ℝ (F x))
    (hbound : ∃ h : Lp ℝ 1 μ, ∀ᵐ x ∂μ, ∀ v ∈ F x, ‖v‖ ≤ (h : X → ℝ) x) :
    IsSeqCompact (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) '' lpSelectionSet F 1 μ) := by
  obtain ⟨h, hh⟩ := hbound
  have hg_int : Integrable (fun x ↦ |(h : X → ℝ) x|) μ :=
    (memLp_one_iff_integrable.mp (Lp.memLp h)).norm
  have hcoord : ∀ (i : Fin m) (w : ℕ → Lp (EuclideanSpace ℝ (Fin m)) 1 μ),
      (∀ n, w n ∈ lpSelectionSet F 1 μ) →
      ∃ v : Lp ℝ 1 μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (coordCLM μ 1 i (w (φ k)))) atTop
          (𝓝 (toWeakSpace ℝ (Lp ℝ 1 μ) v)) := by
    intro i w hw
    let y : ℕ → Lp ℝ 1 μ := fun n ↦ coordCLM μ 1 i (w n)
    have hy_ae : ∀ n, ∀ᵐ x ∂μ, ‖(y n : X → ℝ) x‖ ≤ |(h : X → ℝ) x| := fun n ↦ by
      filter_upwards [coordCLM_coeFn μ 1 i (w n), hw n, hh] with x hxy hxw hxh
      rw [hxy, Real.norm_eq_abs]
      exact (Real.norm_eq_abs _ ▸
        PiLp.norm_apply_le ((w n : X → EuclideanSpace ℝ (Fin m)) x) i).trans
        ((hxh _ hxw).trans (le_abs_self _))
    have hy_bdd : Bornology.IsBounded (Set.range y) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨‖h‖, ?_⟩
      rintro _ ⟨n, rfl⟩
      rw [Lp.norm_def, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top h) (eLpNorm_mono_ae (Lp.aestronglyMeasurable _)
        ((hy_ae n).mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx))
    have hy_ui : IsL1UniformIntegrable (fun n x ↦ (y n : X → ℝ) x) μ :=
      (isL1UniformIntegrable_def _ _).mpr fun ε hε ↦ by
        obtain ⟨δ, hδ, hδp⟩ :=
          (isL1UniformIntegrable_def _ _).mp (isL1UniformIntegrable_single (ι := ℕ) hg_int) ε hε
        refine ⟨δ, hδ, fun A hA hμA n ↦ (integral_mono_ae
          (memLp_one_iff_integrable.mp (Lp.memLp (y n))).norm.integrableOn hg_int.norm.integrableOn
          (ae_restrict_of_ae ((hy_ae n).mono fun x hx ↦ by
            simpa [Real.norm_eq_abs] using hx))).trans_lt (hδp A hA hμA n)⟩
    have hy_tight : IsL1Tight (fun n x ↦ (y n : X → ℝ) x) μ :=
      (isL1Tight_def _ _).mpr fun ε hε ↦ by
        obtain ⟨E₀, hE₀m, hE₀fin, hE₀p⟩ :=
          (isL1Tight_def _ _).mp (isL1Tight_single (ι := ℕ) hg_int) ε hε
        refine ⟨E₀, hE₀m, hE₀fin, fun n ↦ (integral_mono_ae
          (memLp_one_iff_integrable.mp (Lp.memLp (y n))).norm.integrableOn hg_int.norm.integrableOn
          (ae_restrict_of_ae ((hy_ae n).mono fun x hx ↦ by
            simpa [Real.norm_eq_abs] using hx))).trans_lt (hE₀p n)⟩
    exact TauCeti.isCompact_closure_toWeakSpace_iff.mp
      ((MeasureTheory.Lp.isCompact_closure_toWeakSpace_range_iff y).mpr ⟨hy_bdd, hy_ui, hy_tight⟩)
      y (fun n ↦ mem_range_self n)
  intro u_w hu_w
  choose u hu_mem hu_eq using hu_w
  have hind : ∀ k : ℕ, (hk : k ≤ m) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ v : Fin k → Lp ℝ 1 μ, ∀ j : Fin k,
        Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 μ)
          (coordCLM μ 1 ⟨j.1, lt_of_lt_of_le j.2 hk⟩ (u (φ n)))) atTop
          (𝓝 (toWeakSpace ℝ (Lp ℝ 1 μ) (v j))) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨id, strictMono_id, Fin.elim0, fun j ↦ j.elim0⟩
    | succ k ih =>
      intro hk
      obtain ⟨φ, hφ, v, hv⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨vk, ψ, hψ, hvk⟩ := hcoord ⟨k, hk⟩ (fun n ↦ u (φ n)) (fun n ↦ hu_mem (φ n))
      refine ⟨φ ∘ ψ, hφ.comp hψ, Fin.snoc (α := fun _ ↦ Lp ℝ 1 μ) v vk, fun j ↦ ?_⟩
      induction j using Fin.lastCases with
      | last => simpa [Fin.snoc_last] using hvk
      | cast j =>
        simpa [Fin.snoc_castSucc, Function.comp_def] using (hv j).comp hψ.tendsto_atTop
  obtain ⟨φ, hφ, v, hv⟩ := hind m le_rfl
  let u₀ : Lp (EuclideanSpace ℝ (Fin m)) 1 μ := ∑ i : Fin m, embedCLM μ 1 i (v i)
  have hlim : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (u (φ n)))
      atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) u₀)) := by
    have hsum : ∀ n, toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (u (φ n)) =
        ∑ i : Fin m, WeakSpace.map (embedCLM μ 1 i)
          (toWeakSpace ℝ (Lp ℝ 1 μ) (coordCLM μ 1 i (u (φ n)))) := fun n ↦ by
      conv_lhs => rw [← sum_embedCLM_coordCLM μ 1 (u (φ n)), map_sum]
      rfl
    have hsum₀ : toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) u₀ =
        ∑ i : Fin m, WeakSpace.map (embedCLM μ 1 i) (toWeakSpace ℝ (Lp ℝ 1 μ) (v i)) := by
      dsimp only [u₀]; rw [map_sum]; rfl
    simp_rw [hsum]; rw [hsum₀]
    exact tendsto_finsetSum Finset.univ fun i _ ↦
      ((WeakSpace.map (embedCLM μ 1 i)).continuous.tendsto _).comp (hv i)
  have hu₀_mem : u₀ ∈ lpSelectionSet F 1 μ :=
    (convex_lpSelectionSet hFconv 1 μ).mem_of_tendsto_weak (isClosed_lpSelectionSet hFcl 1 μ)
      (fun n ↦ hu_mem (φ n)) hlim
  exact ⟨toWeakSpace ℝ _ u₀, mem_image_of_mem _ hu₀_mem, φ, hφ,
    hlim.congr' (Eventually.of_forall fun k ↦ by simp [hu_eq])⟩

private lemma isCompact_closure_toWeakSpace_of_surjective {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (hsurj : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {S : Set E} (hbd : Bornology.IsBounded S) :
    IsCompact (closure (toWeakSpace ℝ E '' S)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbd
  let J := NormedSpace.inclusionInDoubleDualWeak ℝ E
  have hJ_emb : Topology.IsEmbedding J :=
    NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ E
  have hba : IsCompact (WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) C) :=
    WeakDual.isCompact_closedBall (𝕜 := ℝ) 0 C
  have hsub : J '' (toWeakSpace ℝ E '' S) ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) C := by
    rintro _ ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun f ↦
      (f.le_opNorm x).trans_eq (mul_comm _ _)).trans (hC x hxS)
  have hcl_sub : closure (J '' (toWeakSpace ℝ E '' S)) ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) C :=
    closure_minimal hsub hba.isClosed
  have hcomp_img : IsCompact (closure (J '' (toWeakSpace ℝ E '' S))) :=
    hba.of_isClosed_subset isClosed_closure hcl_sub
  have hJ_surj : Function.Surjective J := fun y ↦ hsurj y
  have hcomp_pre : IsCompact (J ⁻¹' closure (J '' (toWeakSpace ℝ E '' S))) := by
    refine hJ_emb.isCompact_iff.mpr ?_
    rwa [hJ_surj.image_preimage]
  exact hcomp_pre.of_isClosed_subset isClosed_closure
    (image_subset_iff.mp (image_closure_subset_closure_image hJ_emb.continuous))

private lemma isCompact_and_isSeqCompact_toWeakSpace_lpSelectionSet {μ : Measure X}
    {F : X → Set (EuclideanSpace ℝ (Fin m))} (hFcl : ∀ x, IsClosed (F x))
    (hFconv : ∀ x, Convex ℝ (F x)) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hbound : ∃ h : Lp ℝ p μ, ∀ᵐ x ∂μ, ∀ v ∈ F x, ‖v‖ ≤ (h : X → ℝ) x) :
    IsCompact (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) p μ) '' lpSelectionSet F p μ) ∧
      IsSeqCompact (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) p μ) '' lpSelectionSet F p μ) := by
  rcases eq_or_lt_of_le (Fact.out : 1 ≤ p) with rfl | hp_gt
  · have hseq := isSeqCompact_toWeakSpace_lpSelectionSet_one hFcl hFconv hbound
    exact ⟨TauCeti.isCompact_toWeakSpace_iff_isSeqCompact.mpr hseq, hseq⟩
  · have hcl_comp := isCompact_closure_toWeakSpace_of_surjective
      (MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) hp_gt hp)
      (bounded_lpSelectionSet hbound)
    have hcomp : IsCompact
        (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) p μ) '' lpSelectionSet F p μ) := by
      rwa [← (convex_lpSelectionSet hFconv p μ).toWeakSpace_closure ℝ,
        (isClosed_lpSelectionSet hFcl p μ).closure_eq] at hcl_comp
    exact ⟨hcomp, TauCeti.isCompact_toWeakSpace_iff_isSeqCompact.mp hcomp⟩

end WeakCompactnessSelection

section ExtremePointApproximation

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

private lemma exists_dual_rep_finite {ν : Measure X} [IsFiniteMeasure ν]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (φ : StrongDual ℝ (Lp ℝ p ν)) :
    ∃ g : X → ℝ, ∀ u : Lp ℝ p ν,
      Integrable (fun x ↦ g x * u x) ν ∧ φ u = ∫ x, g x * u x ∂ν := by
  rcases eq_or_lt_of_le (Fact.out : 1 ≤ p) with rfl | hp_gt
  · let g : Lp ℝ ∞ ν := (MeasureTheory.Lp.dualOneEquiv ℝ ν).symm φ
    have htop1 : (∞ : ℝ≥0∞).HolderConjugate 1 := ENNReal.HolderConjugate.one_top.symm
    exact ⟨(g : X → ℝ), fun u ↦ ⟨(Lp.memLp g).integrable_mul (Lp.memLp u),
      (MeasureTheory.Lp.integral_dualOneEquiv_symm_mul φ u).symm⟩⟩
  · let q : ℝ≥0∞ := p.conjExponent
    have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
    have hqp : q.HolderConjugate p := hpq.symm
    have hq1 : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
    let g : Lp ℝ q ν := (MeasureTheory.Lp.dualEquiv ℝ ν q p hp_gt hp).symm φ
    exact ⟨(g : X → ℝ), fun u ↦ ⟨(Lp.memLp g).integrable_mul (Lp.memLp u),
      (MeasureTheory.Lp.integral_dualEquiv_symm_mul hp_gt hp φ u).symm⟩⟩

private lemma exists_split_approx_dual {μ : Measure X} [IsAtomless μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {N : ℕ} (Λ : Fin N → StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin m)) p μ))
    {B : Set X} (hBm : MeasurableSet B) (hBfin : μ B < ∞)
    (g : Fin N → Fin m → X → ℝ)
    (hg_int : ∀ j r (w : Lp ℝ p (μ.restrict B)), Integrable (fun x ↦ g j r x * w x) (μ.restrict B))
    (hg_rep : ∀ j r (w : Lp ℝ p (μ.restrict B)),
      Λ j (embedCLM μ p r (zeroExtendLpCLM μ p hBm w)) = ∫ x, g j r x * w x ∂(μ.restrict B))
    {S : Set X} (hSm : MeasurableSet S) (hSB : S ⊆ B)
    (u : Lp (EuclideanSpace ℝ (Fin m)) p μ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set X, ∃ hAm : MeasurableSet A, A ⊆ S ∧
      ∀ j : Fin N,
        |Λ j (indicatorLpCLM μ p A hAm u) - t * Λ j (indicatorLpCLM μ p S hSm u)| < ε := by
  let Φ : X → Fin N → ℝ :=
    fun x j ↦ ∑ r : Fin m, g j r x * (restrictLp μ p B (coordCLM μ p r u) : X → ℝ) x
  have hΦ_comp : ∀ j, Integrable (fun x ↦ Φ x j) (μ.restrict B) := fun j ↦
    integrable_finsetSum Finset.univ fun r _ ↦ hg_int j r _
  have hΦ_intB : Integrable Φ (μ.restrict B) := by
    have hsum : Φ = fun x ↦ ∑ j : Fin N, Φ x j • Pi.single j (1 : ℝ) := by
      ext x j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      (hΦ_comp j).smul_const (Pi.single j (1 : ℝ) : Fin N → ℝ)
  have hΦ_intS : Integrable Φ (μ.restrict S) :=
    hΦ_intB.mono_measure (Measure.restrict_mono hSB le_rfl)
  have hfinS : IsFiniteMeasure (μ.restrict S) :=
    ⟨by simpa using (measure_mono hSB).trans_lt hBfin⟩
  have hatomS : IsAtomless (μ.restrict S) := IsAtomless.restrict hSm
  have := IsAtomless.isNonatomic_withDensityᵥ (μ := μ.restrict S) hΦ_intS
  have hconv := VectorMeasure.convex_closure_range_withDensityᵥ (μ := μ.restrict S) hΦ_intS
  have h0_mem : (0 : Fin N → ℝ) ∈
      closure ((fun A ↦ (μ.restrict S).withDensityᵥ Φ A) '' {A | MeasurableSet A}) :=
    subset_closure ⟨∅, MeasurableSet.empty, by simp⟩
  have ht_mem : t • (μ.restrict S).withDensityᵥ Φ S ∈
      closure ((fun A ↦ (μ.restrict S).withDensityᵥ Φ A) '' {A | MeasurableSet A}) := by
    simpa only [smul_zero, add_zero] using hconv
      (subset_closure ⟨S, hSm, rfl⟩) h0_mem ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
  obtain ⟨_, ⟨A₀, hA₀m, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp ht_mem ε hε
  let A : Set X := A₀ ∩ S
  have hAm : MeasurableSet A := hA₀m.inter hSm
  have hAS : A ⊆ S := inter_subset_right
  have heval : ∀ (T : Set X) (hTm : MeasurableSet T) (hTB : T ⊆ B) (j : Fin N),
      ∫ x in T, Φ x j ∂(μ.restrict B) = Λ j (indicatorLpCLM μ p T hTm u) := fun T hTm hTB j ↦ by
    have hsum : indicatorLpCLM μ p T hTm u = ∑ r : Fin m, embedCLM μ p r (zeroExtendLpCLM μ p hBm
        (indicatorLpCLM (μ.restrict B) p T hTm (restrictLp μ p B (coordCLM μ p r u)))) := by
      conv_lhs => rw [← sum_embedCLM_coordCLM μ p u, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [indicatorLpCLM_embedCLM μ p hTm r, zeroExtendLpCLM_indicator_restrictLp μ p hTm hBm hTB]
    rw [hsum, map_sum, integral_finsetSum Finset.univ fun r _ ↦ (hg_int j r _).integrableOn]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hg_rep j r (indicatorLpCLM (μ.restrict B) p T hTm (restrictLp μ p B (coordCLM μ p r u)))]
    have hmul : (fun x ↦ g j r x * (indicatorLpCLM (μ.restrict B) p T hTm
          (restrictLp μ p B (coordCLM μ p r u)) : X → ℝ) x) =ᵐ[μ.restrict B]
        T.indicator (fun x ↦ g j r x *
          (restrictLp μ p B (coordCLM μ p r u) : X → ℝ) x) := by
      filter_upwards [indicatorLpCLM_coeFn (μ.restrict B) p hTm
        (restrictLp μ p B (coordCLM μ p r u))] with x hx
      by_cases hxT : x ∈ T <;> simp [hx, hxT]
    rw [integral_congr_ae hmul, integral_indicator hTm]
  have hval : ∀ (T : Set X) (hTm : MeasurableSet T) (j : Fin N),
      ((μ.restrict S).withDensityᵥ Φ T) j =
        Λ j (indicatorLpCLM μ p (T ∩ S) (hTm.inter hSm) u) := fun T hTm j ↦ by
    rw [withDensityᵥ_apply hΦ_intS hTm]
    have hcomm := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).integral_comp_comm
      (hΦ_intS.integrableOn (s := T))).symm
    dsimp only [ContinuousLinearMap.proj_apply] at hcomm
    have hrest : (μ.restrict S).restrict T = (μ.restrict B).restrict (T ∩ S) := by
      rw [Measure.restrict_restrict hTm, Measure.restrict_restrict (hTm.inter hSm),
        inter_eq_left.mpr (inter_subset_right.trans hSB)]
    rw [hcomm, hrest]
    exact heval (T ∩ S) (hTm.inter hSm) (inter_subset_right.trans hSB) j
  refine ⟨A, hAm, hAS, fun j ↦ ?_⟩
  have hj := (norm_le_pi_norm (t • (μ.restrict S).withDensityᵥ Φ S -
    (μ.restrict S).withDensityᵥ Φ A₀) j).trans_lt (by simpa [dist_eq_norm] using hdist)
  have hval_S : ((μ.restrict S).withDensityᵥ Φ S) j = Λ j (indicatorLpCLM μ p S hSm u) := by
    simpa [inter_self] using hval S hSm j
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hval A₀ hA₀m j, hval_S,
    Real.norm_eq_abs, abs_sub_comm] at hj
  exact hj

private lemma exists_partition_approx_dual {μ : Measure X} [IsAtomless μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {N : ℕ} (Λ : Fin N → StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin m)) p μ))
    {B : Set X} (hBm : MeasurableSet B) (hBfin : μ B < ∞)
    (g : Fin N → Fin m → X → ℝ)
    (hg_int : ∀ j r (w : Lp ℝ p (μ.restrict B)), Integrable (fun x ↦ g j r x * w x) (μ.restrict B))
    (hg_rep : ∀ j r (w : Lp ℝ p (μ.restrict B)),
      Λ j (embedCLM μ p r (zeroExtendLpCLM μ p hBm w)) = ∫ x, g j r x * w x ∂(μ.restrict B)) :
    ∀ k : ℕ, ∀ (S : Set X) (hSm : MeasurableSet S), S ⊆ B →
      ∀ (e : Fin (k + 1) → Lp (EuclideanSpace ℝ (Fin m)) p μ)
        (w : Fin (k + 1) → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ (P : Fin (k + 1) → Set X) (hPm : ∀ i, MeasurableSet (P i)),
          (∀ i, P i ⊆ S) ∧ (Pairwise fun i j ↦ Disjoint (P i) (P j)) ∧ (⋃ i, P i) = S ∧
          ∀ j : Fin N, |Λ j ((∑ i, indicatorLpCLM μ p (P i) (hPm i) (e i)) -
            indicatorLpCLM μ p S hSm (∑ i, w i • e i))| < ε := by
  intro k
  induction k with
  | zero =>
    intro S hSm _ e w _ hw1 ε hε
    have hw_eq : w 0 = 1 := by simpa using hw1
    refine ⟨fun _ ↦ S, fun _ ↦ hSm, fun _ ↦ Subset.rfl, fun i j hij ↦
      absurd (Fin.ext (by omega) : i = j) hij, iUnion_const S, fun j ↦ by simp [hw_eq, hε]⟩
  | succ k ih =>
    intro S hSm hSB e w hw0 hw1 ε hε
    by_cases hw_top : w 0 = 1
    · have hw_rest : ∀ i : Fin (k + 1), w i.succ = 0 := fun i ↦ by
        have hsum : w 0 + ∑ i : Fin (k + 1), w i.succ = 1 := by
          simpa [Fin.sum_univ_succ] using hw1
        exact (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hw0 r.succ).mp (by linarith) i
          (Finset.mem_univ i)
      let P : Fin (k + 2) → Set X := fun i ↦ if i = 0 then S else ∅
      have hPm : ∀ i, MeasurableSet (P i) := fun i ↦ by by_cases hi : i = 0 <;> simp [P, hi, hSm]
      refine ⟨P, hPm, fun i ↦ by by_cases hi : i = 0 <;> simp [P, hi],
        fun i j hij ↦ by by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp_all [P],
        by ext x; simp [P], fun j ↦ ?_⟩
      have he1 : ∑ i : Fin (k + 2), indicatorLpCLM μ p (P i) (hPm i) (e i) =
          indicatorLpCLM μ p S hSm (e 0) := by
        rw [Fin.sum_univ_succ]
        have hP0 : indicatorLpCLM μ p (P 0) (hPm 0) (e 0) = indicatorLpCLM μ p S hSm (e 0) :=
          Lp.ext (by filter_upwards [indicatorLpCLM_coeFn μ p (hPm 0) (e 0),
            indicatorLpCLM_coeFn μ p hSm (e 0)] with x h1 h2; rw [h1, h2]; simp [P])
        have hrest0 : ∑ i : Fin (k + 1), indicatorLpCLM μ p (P i.succ) (hPm i.succ) (e i.succ) =
            0 := Finset.sum_eq_zero fun i _ ↦ Lp.ext (by
          filter_upwards [indicatorLpCLM_coeFn μ p (hPm i.succ) (e i.succ),
            Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) p μ] with x h1 h2
          have hPi : P i.succ = ∅ :=
            ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero i)
          rw [h1, h2, hPi, indicator_empty, Pi.zero_apply])
        rw [hP0, hrest0, add_zero]
      have he2 : ∑ i : Fin (k + 2), w i • e i = e 0 := by
        rw [Fin.sum_univ_succ]; simp [hw_top, hw_rest]
      rw [he1, he2, sub_self, map_zero, abs_zero]; exact hε
    · have hw_le : w 0 ≤ 1 := by
        rw [← hw1]; exact Finset.single_le_sum (fun i _ ↦ hw0 i) (Finset.mem_univ 0)
      have hs_pos : 0 < 1 - w 0 := sub_pos.mpr (lt_of_le_of_ne hw_le hw_top)
      let w' : Fin (k + 1) → ℝ := fun i ↦ w i.succ / (1 - w 0)
      have hw'0 : ∀ i, 0 ≤ w' i := fun i ↦ div_nonneg (hw0 i.succ) hs_pos.le
      have hw'1 : ∑ i : Fin (k + 1), w' i = 1 := by
        have hsum : w 0 + ∑ i : Fin (k + 1), w i.succ = 1 := by simpa [Fin.sum_univ_succ] using hw1
        rw [← Finset.sum_div, show ∑ i : Fin (k + 1), w i.succ = 1 - w 0 by linarith,
          div_self hs_pos.ne']
      let e' : Lp (EuclideanSpace ℝ (Fin m)) p μ := ∑ i : Fin (k + 1), w' i • e i.succ
      obtain ⟨A, hAm, hAS, hA⟩ := exists_split_approx_dual Λ hBm hBfin g hg_int hg_rep
        hSm hSB (e 0 - e') (hw0 0) hw_le (half_pos hε)
      obtain ⟨P', hP'm, hP'sub, hP'disj, hP'union, hP'approx⟩ :=
        ih (S \ A) (hSm.diff hAm) (sdiff_subset.trans hSB) (fun i ↦ e i.succ) w' hw'0 hw'1
          (half_pos hε)
      let P : Fin (k + 2) → Set X := Fin.cons A P'
      have hPm : ∀ i, MeasurableSet (P i) := Fin.cases hAm hP'm
      refine ⟨P, hPm, Fin.cases hAS (fun i ↦ (hP'sub i).trans sdiff_subset), ?_, ?_, fun j ↦ ?_⟩
      · intro i₁ i₂ hij
        induction i₁ using Fin.cases <;> induction i₂ using Fin.cases
        · exact absurd rfl hij
        · exact disjoint_sdiff_self_right.mono_right (hP'sub _)
        · exact (disjoint_sdiff_self_right.mono_right (hP'sub _)).symm
        · exact hP'disj (fun h ↦ hij (congrArg Fin.succ h))
      · ext x
        rw [mem_iUnion]
        refine ⟨fun ⟨i, hi⟩ ↦ Fin.cases (fun h ↦ hAS h) (fun j h ↦ sdiff_subset (hP'sub j h)) i hi,
          fun hxS ↦ ?_⟩
        by_cases hxA : x ∈ A
        · exact ⟨0, hxA⟩
        · have hx_diff : x ∈ ⋃ i, P' i := hP'union.symm ▸ ⟨hxS, hxA⟩
          obtain ⟨j, hj⟩ := mem_iUnion.mp hx_diff
          exact ⟨j.succ, hj⟩
      · have hcomb : ∑ i : Fin (k + 2), w i • e i = w 0 • e 0 + (1 - w 0) • e' := by
          rw [Fin.sum_univ_succ]; congr 1
          simp only [e', Finset.smul_sum, smul_smul]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_div_cancel₀ _ hs_pos.ne']
        have hdiff_id : (∑ i : Fin (k + 2), indicatorLpCLM μ p (P i) (hPm i) (e i)) -
              indicatorLpCLM μ p S hSm (∑ i : Fin (k + 2), w i • e i) =
            (indicatorLpCLM μ p A hAm (e 0 - e') - w 0 • indicatorLpCLM μ p S hSm (e 0 - e')) +
              ((∑ i : Fin (k + 1), indicatorLpCLM μ p (P' i) (hP'm i) (e i.succ)) -
                indicatorLpCLM μ p (S \ A) (hSm.diff hAm) e') := by
          rw [Fin.sum_univ_succ, hcomb, map_add, map_smul, map_smul, map_sub, map_sub,
            indicatorLpCLM_diff μ p hAm hSm hAS e']
          simp only [P, Fin.cons_zero, Fin.cons_succ]; module
        rw [hdiff_id, map_add]
        calc |Λ j (indicatorLpCLM μ p A hAm (e 0 - e') - w 0 • indicatorLpCLM μ p S hSm (e 0 - e'))
              + Λ j ((∑ i, indicatorLpCLM μ p (P' i) (hP'm i) (e i.succ)) -
                indicatorLpCLM μ p (S \ A) (hSm.diff hAm) e')|
            ≤ |Λ j (indicatorLpCLM μ p A hAm (e 0 - e') -
                w 0 • indicatorLpCLM μ p S hSm (e 0 - e'))| +
              |Λ j ((∑ i, indicatorLpCLM μ p (P' i) (hP'm i) (e i.succ)) -
                indicatorLpCLM μ p (S \ A) (hSm.diff hAm) e')| := abs_add_le _ _
          _ = |Λ j (indicatorLpCLM μ p A hAm (e 0 - e')) -
                w 0 * Λ j (indicatorLpCLM μ p S hSm (e 0 - e'))| +
              |Λ j ((∑ i, indicatorLpCLM μ p (P' i) (hP'm i) (e i.succ)) -
                indicatorLpCLM μ p (S \ A) (hSm.diff hAm) e')| := by
                rw [map_sub, map_smul, smul_eq_mul]
          _ < ε / 2 + ε / 2 := add_lt_add (hA j) (hP'approx j)
          _ = ε := add_halves ε

private lemma convexHull_lpSelectionSet_subset_weak_closure {μ : Measure X} [IsAtomless μ]
    {F : X → Set (EuclideanSpace ℝ (Fin m))} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) p μ) ''
        convexHull ℝ (lpSelectionSet (fun x ↦ Set.extremePoints ℝ (F x)) p μ) ⊆
      closure (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) p μ) ''
        lpSelectionSet (fun x ↦ Set.extremePoints ℝ (F x)) p μ) := by
  let E := Lp (EuclideanSpace ℝ (Fin m)) p μ
  let S_ext := lpSelectionSet (fun x ↦ Set.extremePoints ℝ (F x)) p μ
  rintro _ ⟨g, hg_hull, rfl⟩
  rw [mem_convexHull_iff_exists_fintype] at hg_hull
  obtain ⟨ι, _, w, z, hw0, hw1, hz_mem, hz_sum⟩ := hg_hull
  have hne_ι : Nonempty ι := by by_contra hemp; rw [not_nonempty_iff] at hemp; simp at hw1
  let k := Fintype.card ι - 1
  let eqv : ι ≃ Fin (k + 1) :=
    (Fintype.equivFin ι).trans (finCongr (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm)
  let e : Fin (k + 1) → E := fun i ↦ z (eqv.symm i)
  let w' : Fin (k + 1) → ℝ := fun i ↦ w (eqv.symm i)
  have hw'0 : ∀ i, 0 ≤ w' i := fun i ↦ hw0 _
  have hw'1 : ∑ i, w' i = 1 := (Equiv.sum_comp eqv.symm w).trans hw1
  have he_sum : ∑ i, w' i • e i = g := (Equiv.sum_comp eqv.symm (fun a ↦ w a • z a)).trans hz_sum
  rw [mem_closure_iff_nhds]
  intro U hU
  let qf : SeminormFamily ℝ (WeakSpace ℝ E) (StrongDual ℝ E) :=
    LinearMap.toSeminormFamily (topDualPairing ℝ E).flip
  have hws : WithSeminorms qf := LinearMap.weakBilin_withSeminorms (topDualPairing ℝ E).flip
  obtain ⟨s, ε, hε_pos, hsU⟩ := (WithSeminorms.mem_nhds_iff hws (toWeakSpace ℝ E g) U).mp hU
  let N := Fintype.card s
  let eqvS : s ≃ Fin N := Fintype.equivFin s
  let Λ : Fin N → StrongDual ℝ E := fun j ↦ (eqvS.symm j).1
  let M : ℝ := 1 + ∑ j : Fin N, ‖Λ j‖
  have hM_pos : 0 < M :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ ↦ norm_nonneg _)
  let η : ℝ := ε / (8 * M)
  have hη_pos : 0 < η := div_pos hε_pos (by positivity)
  have h_tail : ∀ i : Fin (k + 1), ∃ Bᵢ : Set X, MeasurableSet Bᵢ ∧ μ Bᵢ < ∞ ∧
      eLpNorm (Bᵢᶜ.indicator (e i : X → EuclideanSpace ℝ (Fin m))) p μ < ENNReal.ofReal η :=
    fun i ↦
      (Lp.memLp (e i)).exists_eLpNorm_indicator_compl_lt hp (ENNReal.ofReal_pos.mpr hη_pos).ne'
  choose Bᵢ hBᵢm hBᵢfin hBᵢ_lt using h_tail
  let B : Set X := ⋃ i, Bᵢ i
  have hBm : MeasurableSet B := MeasurableSet.iUnion hBᵢm
  have hBfin : μ B < ∞ := (measure_iUnion_le Bᵢ).trans_lt
    (by rw [tsum_fintype]; exact ENNReal.sum_lt_top.mpr fun i _ ↦ hBᵢfin i)
  have h_compl_norm : ∀ i : Fin (k + 1), ‖indicatorLpCLM μ p Bᶜ hBm.compl (e i)‖ ≤ η := fun i ↦ by
    rw [Lp.norm_def, eLpNorm_congr_ae (indicatorLpCLM_coeFn μ p hBm.compl (e i))]
    have hmono : eLpNorm (Bᶜ.indicator (e i : X → EuclideanSpace ℝ (Fin m))) p μ ≤
        eLpNorm ((Bᵢ i)ᶜ.indicator (e i : X → EuclideanSpace ℝ (Fin m))) p μ :=
      eLpNorm_mono_eNorm (Lp.aestronglyMeasurable _ |>.indicator hBm.compl) fun x ↦ by
        by_cases hx : x ∈ Bᶜ
        · have hx' : x ∈ (Bᵢ i)ᶜ := compl_subset_compl.mpr (subset_iUnion Bᵢ i) hx
          simp [hx, hx']
        · simp [hx]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmono.trans_lt (hBᵢ_lt i)).le).trans_eq
      (ENNReal.toReal_ofReal hη_pos.le)
  let _ : IsFiniteMeasure (μ.restrict B) := ⟨by simpa using hBfin⟩
  have h_rep : ∀ (j : Fin N) (r : Fin m), ∃ g_jr : X → ℝ,
      (∀ w : Lp ℝ p (μ.restrict B), Integrable (fun x ↦ g_jr x * w x) (μ.restrict B) ∧
        Λ j (embedCLM μ p r (zeroExtendLpCLM μ p hBm w)) = ∫ x, g_jr x * w x ∂(μ.restrict B)) :=
    fun j r ↦
      exists_dual_rep_finite hp ((Λ j).comp ((embedCLM μ p r).comp (zeroExtendLpCLM μ p hBm)))
  choose g_rep hg_rep using h_rep
  obtain ⟨P, hPm, hPsub, hPdisj, hPunion, hPapprox⟩ :=
    exists_partition_approx_dual Λ hBm hBfin g_rep
      (fun j r w ↦ (hg_rep j r w).1) (fun j r w ↦ (hg_rep j r w).2)
      k B hBm Subset.rfl e w' hw'0 hw'1 (half_pos hε_pos)
  let uP : E := (∑ i : Fin (k + 1), indicatorLpCLM μ p (P i) (hPm i) (e i)) +
    indicatorLpCLM μ p Bᶜ hBm.compl (e 0)
  have huP_mem : uP ∈ S_ext := by
    rw [mem_lpSelectionSet_iff]
    filter_upwards [Lp.coeFn_add _ (indicatorLpCLM μ p Bᶜ hBm.compl (e 0)),
      lp_coeFn_finset_sum Finset.univ (fun i ↦ indicatorLpCLM μ p (P i) (hPm i) (e i)),
      ae_all_iff.mpr fun i ↦ indicatorLpCLM_coeFn μ p (hPm i) (e i),
      indicatorLpCLM_coeFn μ p hBm.compl (e 0), ae_all_iff.mpr fun i ↦ hz_mem (eqv.symm i)] with
      x hadd hsum hind hcompl he
    rw [hadd, Pi.add_apply, hsum, hcompl]; simp_rw [hind]
    by_cases hxB : x ∈ B
    · obtain ⟨i₀, hxi₀⟩ := mem_iUnion.mp (hPunion ▸ hxB)
      rw [Finset.sum_eq_single i₀
        (fun i _ hi ↦ indicator_of_notMem (Disjoint.notMem_of_mem_left (hPdisj hi.symm) hxi₀) _)
        (fun h ↦ absurd (Finset.mem_univ i₀) h),
        indicator_of_mem hxi₀, indicator_of_notMem (notMem_compl_iff.mpr hxB), add_zero]
      exact he i₀
    · rw [Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (fun h ↦ hxB (hPsub i h)) _,
        zero_add, indicator_of_mem hxB]
      exact he 0
  have huP_close : ∀ j : Fin N, |Λ j uP - Λ j g| < ε := fun j ↦ by
    have hsplit : uP - g = ((∑ i, indicatorLpCLM μ p (P i) (hPm i) (e i)) -
        indicatorLpCLM μ p B hBm g) +
        (indicatorLpCLM μ p Bᶜ hBm.compl (e 0) - indicatorLpCLM μ p Bᶜ hBm.compl g) := by
      have hg_split := indicatorLpCLM_add_compl μ p hBm g
      calc uP - g = ((∑ i, indicatorLpCLM μ p (P i) (hPm i) (e i)) +
            indicatorLpCLM μ p Bᶜ hBm.compl (e 0)) -
            (indicatorLpCLM μ p B hBm g + indicatorLpCLM μ p Bᶜ hBm.compl g) := by
              dsimp only [uP]; rw [hg_split]
        _ = _ := by abel
    have htail_bound : ‖indicatorLpCLM μ p Bᶜ hBm.compl (e 0) -
        indicatorLpCLM μ p Bᶜ hBm.compl g‖ ≤ 2 * η := by
      have hg_norm : ‖indicatorLpCLM μ p Bᶜ hBm.compl g‖ ≤ η := by
        rw [← he_sum, map_sum]; simp_rw [map_smul]
        calc ‖∑ i, w' i • indicatorLpCLM μ p Bᶜ hBm.compl (e i)‖
            ≤ ∑ i, ‖w' i • indicatorLpCLM μ p Bᶜ hBm.compl (e i)‖ := norm_sum_le _ _
          _ ≤ ∑ i, w' i * η := Finset.sum_le_sum fun i _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (hw'0 i)]
              exact mul_le_mul_of_nonneg_left (h_compl_norm i) (hw'0 i)
          _ = η := by rw [← Finset.sum_mul, hw'1, one_mul]
      linarith [norm_sub_le (indicatorLpCLM μ p Bᶜ hBm.compl (e 0))
        (indicatorLpCLM μ p Bᶜ hBm.compl g), h_compl_norm 0]
    have h2 : |Λ j (indicatorLpCLM μ p Bᶜ hBm.compl (e 0) -
        indicatorLpCLM μ p Bᶜ hBm.compl g)| < ε / 2 := by
      have hle := ((Λ j).le_opNorm _).trans (mul_le_mul_of_nonneg_left htail_bound (norm_nonneg _))
      have hMle : ‖Λ j‖ ≤ M := by
        linarith [Finset.single_le_sum (fun r _ ↦ norm_nonneg (Λ r)) (Finset.mem_univ j)]
      calc |Λ j _| ≤ ‖Λ j‖ * (2 * η) := hle
        _ ≤ M * (2 * η) := mul_le_mul_of_nonneg_right hMle (by positivity)
        _ = ε / 4 := by dsimp only [η]; field_simp [hM_pos.ne']; ring
        _ < ε / 2 := by linarith [hε_pos]
    have h1 := hPapprox j
    rw [he_sum] at h1
    calc |Λ j uP - Λ j g| = |Λ j (uP - g)| := by rw [map_sub]
      _ ≤ |Λ j ((∑ i, indicatorLpCLM μ p (P i) (hPm i) (e i)) - indicatorLpCLM μ p B hBm g)| +
            |Λ j (indicatorLpCLM μ p Bᶜ hBm.compl (e 0) -
              indicatorLpCLM μ p Bᶜ hBm.compl g)| := by rw [hsplit, map_add]; exact abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  refine ⟨toWeakSpace ℝ E uP, hsU ?_, mem_image_of_mem _ huP_mem⟩
  rw [Seminorm.mem_ball, Seminorm.finset_sup_apply]
  refine (NNReal.coe_lt_coe (r₂ := ⟨ε, hε_pos.le⟩)).mpr
    ((Finset.sup_lt_iff (show (⊥ : ℝ≥0) < ⟨ε, hε_pos.le⟩ from hε_pos)).mpr fun φ hφ ↦ ?_)
  refine NNReal.coe_lt_coe.mp ?_
  have hφ_lt : |φ uP - φ g| < ε := by simpa [Λ, eqvS] using huP_close (eqvS ⟨φ, hφ⟩)
  change ‖φ (uP - g)‖ < ε; rw [map_sub, Real.norm_eq_abs]; exact hφ_lt

/-- **Repaired Lemma `exissequ`**: on a $\sigma$-finite atomless measure space, if $F$ is Effros
measurable with nonempty compact convex values and dominated pointwise a.e. in norm by an $L^p$
function ($1 \le p < \infty$), then every $f \in \mathcal S^p_F$ is the weak limit of a sequence
in $\mathcal S^p_{\mathrm{ext}\,F}$. -/
theorem exists_seq_extremePoints_tendsto_toWeakSpace
    {μ : Measure X} [IsAtomless μ] [SigmaFinite μ]
    {F : X → Set (EuclideanSpace ℝ (Fin m))} (hFm : IsEffrosMeasurable F)
    (hFne : ∀ x, (F x).Nonempty) (hFcomp : ∀ x, IsCompact (F x))
    (hFconv : ∀ x, Convex ℝ (F x))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hbound : ∃ h : Lp ℝ p μ, ∀ᵐ x ∂μ, ∀ v ∈ F x, ‖v‖ ≤ (h : X → ℝ) x)
    (f : Lp (EuclideanSpace ℝ (Fin m)) p μ) (hf : f ∈ lpSelectionSet F p μ) :
    ∃ fSeq : ℕ → Lp (EuclideanSpace ℝ (Fin m)) p μ,
      (∀ n, fSeq n ∈ lpSelectionSet (fun x ↦ Set.extremePoints ℝ (F x)) p μ) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) p μ) (fSeq n))
        atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) p μ) f)) := by
  let E := Lp (EuclideanSpace ℝ (Fin m)) p μ
  let S_F := lpSelectionSet F p μ
  let S_ext := lpSelectionSet (fun x ↦ Set.extremePoints ℝ (F x)) p μ
  obtain ⟨hK_comp, hK_seq⟩ := isCompact_and_isSeqCompact_toWeakSpace_lpSelectionSet
    (fun x ↦ (hFcomp x).isClosed) hFconv hp hbound
  let _ : LocallyConvexSpace ℝ (WeakSpace ℝ E) :=
    inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ E).flip))
  have hkm : closure (convexHull ℝ ((toWeakSpace ℝ E '' S_F).extremePoints ℝ)) =
      toWeakSpace ℝ E '' S_F :=
    closure_convexHull_extremePoints hK_comp
      ((convex_lpSelectionSet hFconv p μ).linear_image (toWeakSpace ℝ E).toLinearMap)
  have hext_img : (toWeakSpace ℝ E '' S_F).extremePoints ℝ = toWeakSpace ℝ E '' S_ext := by
    rw [← image_extremePoints (toWeakSpace ℝ E) S_F,
      extremePoints_lpSelectionSet_eq hFm hFne hFcomp hFconv p]
  have hf_hull : toWeakSpace ℝ E f ∈ closure (toWeakSpace ℝ E '' convexHull ℝ S_ext) := by
    have h1 : toWeakSpace ℝ E f ∈ toWeakSpace ℝ E '' S_F := mem_image_of_mem _ hf
    have himg : (toWeakSpace ℝ E : E → WeakSpace ℝ E) '' convexHull ℝ S_ext =
        convexHull ℝ (toWeakSpace ℝ E '' S_ext) :=
      LinearMap.image_convexHull (toWeakSpace ℝ E).toLinearMap S_ext
    rw [← hkm, hext_img] at h1
    rwa [himg]
  have hf_cl : toWeakSpace ℝ E f ∈ closure (toWeakSpace ℝ E '' S_ext) :=
    closure_minimal (convexHull_lpSelectionSet_subset_weak_closure hp) isClosed_closure hf_hull
  let Jw := NormedSpace.inclusionInDoubleDualWeak ℝ E
  obtain ⟨fSeq, hfSeq_mem, huniq⟩ := TauCeti.exists_seq_inclusionInDoubleDualWeak_eq_of_mem_closure
    (mem_closure_image
      (NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ E).continuous.continuousAt hf_cl)
  refine ⟨fSeq, hfSeq_mem, ?_⟩
  rw [tendsto_nhds]
  intro U hU_open hfU
  by_contra hnot
  obtain ⟨τ, hτ_mono, hτ_not⟩ := extraction_of_frequently_atTop
    (by simpa [Filter.Eventually, Filter.Frequently] using hnot :
      ∃ᶠ n in atTop, toWeakSpace ℝ E (fSeq n) ∉ U)
  obtain ⟨_, ⟨x, -, rfl⟩, ρ, hρ_mono, hx_lim⟩ := hK_seq fun k ↦ mem_image_of_mem _
    ((mem_lpSelectionSet_iff.mp (hfSeq_mem (τ k))).mono fun _ hx ↦ hx.1)
  have hxf : x = f := (toWeakSpace ℝ E).injective
    ((NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ E).injective
      (huniq x (τ ∘ ρ) (hτ_mono.comp hρ_mono) hx_lim))
  rw [hxf] at hx_lim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx_lim.eventually (hU_open.mem_nhds hfU))
  exact hτ_not (ρ N) (hN N le_rfl)

end ExtremePointApproximation

section WeakClusteringPrinciple

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

private lemma isEffrosMeasurable_segment {α₀ β₀ : X → EuclideanSpace ℝ (Fin m)}
    (hα₀ : Measurable α₀) (hβ₀ : Measurable β₀) :
    IsEffrosMeasurable (fun x ↦ segment ℝ (α₀ x) (β₀ x)) := by
  have hne : ∀ x, (segment ℝ (α₀ x) (β₀ x)).Nonempty := fun x ↦ ⟨α₀ x, left_mem_segment ℝ _ _⟩
  have hcl : ∀ x, IsClosed (segment ℝ (α₀ x) (β₀ x)) := fun x ↦ by
    rw [segment_eq_image']; exact (isCompact_Icc.image (by fun_prop)).isClosed
  rw [isEffrosMeasurable_iff_exists_castaing_seq hne hcl]
  obtain ⟨t, ht_dense⟩ := TopologicalSpace.exists_dense_seq (Set.Icc (0 : ℝ) 1)
  let σ : ℕ → X → EuclideanSpace ℝ (Fin m) := fun k x ↦ α₀ x + (t k : ℝ) • (β₀ x - α₀ x)
  refine ⟨σ, fun k ↦ hα₀.add ((hβ₀.sub hα₀).const_smul (t k : ℝ)),
    fun k x ↦ by rw [segment_eq_image']; exact ⟨(t k : ℝ), (t k).2, rfl⟩, fun x ↦ ?_⟩
  refine Subset.antisymm ?_ ((hcl x).closure_subset_iff.mpr ?_)
  · rw [segment_eq_image']
    rintro _ ⟨θ, hθ, rfl⟩
    let ψ : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin m) := fun s ↦ α₀ x + (s : ℝ) • (β₀ x - α₀ x)
    have h_mem : ψ ⟨θ, hθ⟩ ∈ ψ '' Set.univ := ⟨⟨θ, hθ⟩, mem_univ _, rfl⟩
    rw [← ht_dense.closure_range] at h_mem
    simpa [ψ, ← Set.range_comp, Function.comp_def, σ] using
      image_closure_subset_closure_image (by fun_prop : Continuous ψ) h_mem
  · rintro _ ⟨k, rfl⟩; rw [segment_eq_image']; exact ⟨(t k : ℝ), (t k).2, rfl⟩

private lemma norm_le_add_of_mem_segment {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {u w v : E} (hv : v ∈ segment ℝ u w) : ‖v‖ ≤ ‖u‖ + ‖w‖ := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hv
  calc ‖a • u + b • w‖ ≤ ‖a • u‖ + ‖b • w‖ := norm_add_le _ _
    _ = a * ‖u‖ + b * ‖w‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ 1 * ‖u‖ + 1 * ‖w‖ := add_le_add
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    _ = ‖u‖ + ‖w‖ := by ring

private lemma norm_sub_midpoint_eq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {u w z : E} (hz : z = u ∨ z = w) :
    ‖z - (1 / 2 : ℝ) • (u + w)‖ = ‖(1 / 2 : ℝ) • (w - u)‖ := by
  rcases hz with h | h
  · rw [h, show u - (1 / 2 : ℝ) • (u + w) = -((1 / 2 : ℝ) • (w - u)) by module, norm_neg]
  · rw [h, show w - (1 / 2 : ℝ) • (u + w) = (1 / 2 : ℝ) • (w - u) by module]

private lemma clustering_gSeq_norm {μ : Measure X}
    {α β f g : Lp (EuclideanSpace ℝ (Fin m)) 1 μ}
    {α₀ β₀ : X → EuclideanSpace ℝ (Fin m)}
    (hα₀_ae : (α : X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ] α₀)
    (hβ₀_ae : (β : X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ] β₀)
    (hf_mid : f = (1 / 2 : ℝ) • (α + β))
    (hg_ext : g ∈ lpSelectionSet (fun x ↦ Set.extremePoints ℝ (segment ℝ (α₀ x) (β₀ x))) 1 μ) :
    ‖g - f‖ = (1 / 2 : ℝ) * ‖β - α‖ := by
  have hae : ∀ᵐ x ∂μ, ‖((g - f : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
      X → EuclideanSpace ℝ (Fin m)) x‖ =
      ‖((1 / 2 : ℝ) • (β - α) : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) x‖ := by
    filter_upwards [mem_lpSelectionSet_iff.mp hg_ext, hα₀_ae, hβ₀_ae,
      Lp.coeFn_sub g f, Lp.coeFn_smul (1 / 2 : ℝ) (α + β), Lp.coeFn_add α β,
      Lp.coeFn_smul (1 / 2 : ℝ) (β - α), Lp.coeFn_sub β α] with
      x hgx hαx hβx hgsub hf_smul hf_add h2_smul h2_sub
    have h_ext : (g : X → EuclideanSpace ℝ (Fin m)) x = α₀ x ∨
        (g : X → EuclideanSpace ℝ (Fin m)) x = β₀ x :=
      ((mem_extremePoints_iff_forall_segment.mp hgx).2 (α₀ x) (left_mem_segment _ _ _)
        (β₀ x) (right_mem_segment _ _ _) hgx.1).imp Eq.symm Eq.symm
    rw [hgsub, Pi.sub_apply, h2_smul, Pi.smul_apply, h2_sub, Pi.sub_apply, hf_mid, hf_smul,
      Pi.smul_apply, hf_add, Pi.add_apply, hαx, hβx]
    exact norm_sub_midpoint_eq h_ext
  rw [Lp.norm_def,
    eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hae,
    ← Lp.norm_def, norm_smul, Real.norm_of_nonneg (by norm_num)]

private lemma clustering_fSeq_spec {μ : Measure X}
    {F : X → Set (EuclideanSpace ℝ (Fin m))} (hFconv : ∀ x, Convex ℝ (F x))
    {α β f : Lp (EuclideanSpace ℝ (Fin m)) 1 μ}
    (hα : α ∈ lpSelectionSet F 1 μ) (hβ : β ∈ lpSelectionSet F 1 μ)
    {α₀ β₀ : X → EuclideanSpace ℝ (Fin m)}
    (hα₀_ae : (α : X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ] α₀)
    (hβ₀_ae : (β : X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ] β₀)
    (hf : f ∈ lpSelectionSet F 1 μ)
    {gSeq : ℕ → Lp (EuclideanSpace ℝ (Fin m)) 1 μ}
    (hgSeq_ext : ∀ n,
      gSeq n ∈ lpSelectionSet (fun x ↦ Set.extremePoints ℝ (segment ℝ (α₀ x) (β₀ x))) 1 μ)
    (hgSeq_lim : Tendsto (fun n ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (gSeq n))
      atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) f)))
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hgSeq_norm : ∀ n, ‖gSeq n - f‖ = δ₀)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ δ₀) :
    ∃ fSeq : ℕ → Lp (EuclideanSpace ℝ (Fin m)) 1 μ,
      (∀ n, fSeq n ∈ lpSelectionSet F 1 μ) ∧
      (∀ n, ‖fSeq n - f‖ = δ) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (fSeq n))
        atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) f)) := by
  let t : ℝ := δ / δ₀
  have ht_pos : 0 < t := div_pos hδ_pos hδ₀_pos
  let fSeq : ℕ → Lp (EuclideanSpace ℝ (Fin m)) 1 μ := fun n ↦ f + t • (gSeq n - f)
  refine ⟨fSeq, fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · have hg_F : ∀ᵐ x ∂μ, (gSeq n : X → EuclideanSpace ℝ (Fin m)) x ∈ F x := by
      filter_upwards [mem_lpSelectionSet_iff.mp (hgSeq_ext n), hα₀_ae, hβ₀_ae, hα, hβ] with
        x hgx hαx hβx hαF hβF
      rcases (mem_extremePoints_iff_forall_segment.mp hgx).2 (α₀ x) (left_mem_segment _ _ _)
          (β₀ x) (right_mem_segment _ _ _) hgx.1 with hx | hx
      · rwa [← hx, ← hαx]
      · rwa [← hx, ← hβx]
    rw [mem_lpSelectionSet_iff]
    filter_upwards [hf, hg_F, Lp.coeFn_add f (t • (gSeq n - f)),
      Lp.coeFn_smul t (gSeq n - f), Lp.coeFn_sub (gSeq n) f] with x hfx hgx hadd hsmul hsub
    have hpt : (fSeq n : X → EuclideanSpace ℝ (Fin m)) x =
        (1 - t) • (f : X → EuclideanSpace ℝ (Fin m)) x +
          t • (gSeq n : X → EuclideanSpace ℝ (Fin m)) x := by
      dsimp only [fSeq]; rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hsub, Pi.sub_apply]; module
    rw [hpt]
    exact hFconv x hfx hgx (sub_nonneg.mpr ((div_le_one hδ₀_pos).mpr hδ_le)) ht_pos.le
      (sub_add_cancel 1 t)
  · dsimp only [fSeq]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, hgSeq_norm n]
    exact div_mul_cancel₀ δ hδ₀_pos.ne'
  · have hlim : Tendsto (fun n ↦ toWeakSpace ℝ _ f +
        t • (toWeakSpace ℝ _ (gSeq n) - toWeakSpace ℝ _ f))
        atTop (𝓝 (toWeakSpace ℝ _ f + t • (toWeakSpace ℝ _ f - toWeakSpace ℝ _ f))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.smul (hgSeq_lim.sub tendsto_const_nhds))
    simpa only [fSeq, map_add, map_smul, map_sub, sub_self, smul_zero, add_zero] using hlim

/-- **Theorem `Clustering`**: on a $\sigma$-finite atomless measure space, if $F$ is Effros
measurable with nonempty compact convex values and $f \in \mathcal S^1_F$ fails to lie in
$\mathrm{ext}\,F(x)$ on a set of positive measure, then there exists $\delta_0 > 0$ such that
every sphere of radius $\delta \in (0, \delta_0]$ around $f$ contains a sequence in
$\mathcal S^1_F$ converging weakly to $f$. -/
theorem exists_seq_norm_sub_eq_and_tendsto_toWeakSpace
    {μ : Measure X} [IsAtomless μ] [SigmaFinite μ]
    {F : X → Set (EuclideanSpace ℝ (Fin m))} (hFm : IsEffrosMeasurable F)
    (hFne : ∀ x, (F x).Nonempty) (hFcomp : ∀ x, IsCompact (F x))
    (hFconv : ∀ x, Convex ℝ (F x))
    (f : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (hf : f ∈ lpSelectionSet F 1 μ)
    (E : Set X) (hEpos : 0 < μ E)
    (hE : ∀ᵐ x ∂(μ.restrict E),
      (f : X → EuclideanSpace ℝ (Fin m)) x ∉ Set.extremePoints ℝ (F x)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ fSeq : ℕ → Lp (EuclideanSpace ℝ (Fin m)) 1 μ,
        (∀ n, fSeq n ∈ lpSelectionSet F 1 μ) ∧
        (∀ n, ‖fSeq n - f‖ = δ) ∧
        Tendsto (fun n ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (fSeq n))
          atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) f)) := by
  obtain ⟨α, hα, β, hβ, hαβ, hf_mid⟩ :=
    exists_distinct_midpoint_mem_lpSelectionSet hFm hFne hFcomp hFconv hf hEpos hE
  let α₀ : X → EuclideanSpace ℝ (Fin m) := (Lp.aestronglyMeasurable α).mk α
  let β₀ : X → EuclideanSpace ℝ (Fin m) := (Lp.aestronglyMeasurable β).mk β
  have hα₀_ae : (α : X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ] α₀ := (Lp.aestronglyMeasurable α).ae_eq_mk
  have hβ₀_ae : (β : X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ] β₀ := (Lp.aestronglyMeasurable β).ae_eq_mk
  let G : X → Set (EuclideanSpace ℝ (Fin m)) := fun x ↦ segment ℝ (α₀ x) (β₀ x)
  have hGne : ∀ x, (G x).Nonempty := fun x ↦ ⟨α₀ x, left_mem_segment ℝ _ _⟩
  have hGcomp : ∀ x, IsCompact (G x) := fun x ↦ by
    dsimp only [G]; rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)
  have hGm : IsEffrosMeasurable G := isEffrosMeasurable_segment
    (Lp.aestronglyMeasurable α).stronglyMeasurable_mk.measurable
    (Lp.aestronglyMeasurable β).stronglyMeasurable_mk.measurable
  have hboundG : ∃ h : Lp ℝ 1 μ, ∀ᵐ x ∂μ, ∀ v ∈ G x, ‖v‖ ≤ (h : X → ℝ) x := by
    let hm := (Lp.memLp α).norm.add (Lp.memLp β).norm
    refine ⟨hm.toLp _, ?_⟩
    filter_upwards [hm.coeFn_toLp, hα₀_ae, hβ₀_ae] with x hx hαx hβx v hv
    rw [hx, Pi.add_apply]
    exact (norm_le_add_of_mem_segment hv).trans (by rw [hαx, hβx])
  have hfG : f ∈ lpSelectionSet G 1 μ := by
    rw [mem_lpSelectionSet_iff]
    filter_upwards [hα₀_ae, hβ₀_ae, Lp.coeFn_smul (1 / 2 : ℝ) (α + β),
      Lp.coeFn_add α β] with x hαx hβx hsmul hadd
    change (f : X → EuclideanSpace ℝ (Fin m)) x ∈ segment ℝ (α₀ x) (β₀ x)
    rw [hf_mid, hsmul, Pi.smul_apply, hadd, Pi.add_apply, ← hαx, ← hβx]
    exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [smul_add]⟩
  obtain ⟨gSeq, hgSeq_ext, hgSeq_lim⟩ := exists_seq_extremePoints_tendsto_toWeakSpace
    hGm hGne hGcomp (fun x ↦ convex_segment _ _) (by norm_num) hboundG f hfG
  let δ₀ : ℝ := (1 / 2 : ℝ) * ‖β - α‖
  have hδ₀_pos : 0 < δ₀ := mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr hαβ.symm))
  exact ⟨δ₀, hδ₀_pos, fun δ hδ_pos hδ_le ↦ clustering_fSeq_spec hFconv hα hβ hα₀_ae hβ₀_ae hf
    hgSeq_ext hgSeq_lim hδ₀_pos
    (fun n ↦ clustering_gSeq_norm hα₀_ae hβ₀_ae hf_mid (hgSeq_ext n)) hδ_pos hδ_le⟩

end WeakClusteringPrinciple

end Papers.arxiv_2307_05418
