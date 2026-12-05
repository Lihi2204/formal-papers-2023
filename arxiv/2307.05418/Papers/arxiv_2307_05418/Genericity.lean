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

public import Mathlib.Topology.EMetricSpace.Diam
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2307_05418.Defs

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Papers.arxiv_2307_05418.BangBang
import Papers.arxiv_2307_05418.WeakCompactness

/-!
# Radon-Nikodým Property, Strong Minimizers, and Residual Sets

This module formalizes Sections 3.1–3.2 and the residuality/genericity definitions of Section 3.3
of Domínguez Corella and Wachsmuth (`arXiv:2307.05418`).

## Main declarations

* `slice`, `IsDentable`, `HasRNP`: slices of subsets of $L^1(X)^m$, dentability, and the
  Radon-Nikodým Property (RNP).
* `hasRNP_feasibleSet`, `StandingAssumption.hasRNP_feasibleSet`: Proposition `RNPconset`, proved
  directly via $L^2(X)^m$-norm maximization and Cauchy-Schwarz without external RNP axioms.
* `IsStrongMinimizer`, `isStrongMinimizer_iff_isBangBang_and_isStrictGlobalMinimizer`:
  Tikhonov strong minimizers and Proposition `strongmin`.
* `IsWellPosed`, `isWellPosed_iff_exists_isBangBang_isStrictGlobalMinimizer`,
  `StandingAssumption.isWellPosed_iff`: Tikhonov well-posedness and Corollary `wpbb`.
* `IsResidualSet`, `IsGenericSet`, `isGenericSet_iff_mem_residual`, `IsGenericSet.dense`:
  residual and generic subsets of $L^\infty(X)^m$ and density via the Baire Category Theorem.

## Source correspondence

* `stability_bang_bang.tex` (`arXiv:2307.05418`):
  - Section 3.1 (L365–404): `slice`, `IsDentable`, `HasRNP`, `hasRNP_feasibleSet` (`RNPconset`).
  - Section 3.2 (L411–447): `IsStrongMinimizer`,
    `isStrongMinimizer_iff_isBangBang_and_isStrictGlobalMinimizer` (`strongmin`), `IsWellPosed`,
    `isWellPosed_iff_exists_isBangBang_isStrictGlobalMinimizer` (`wpbb`).
  - Section 3.3 definitions (L454–464): `IsResidualSet`, `IsGenericSet`,
    `isGenericSet_iff_mem_residual`, `IsGenericSet.dense`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2307_05418

section RadonNikodymProperty

variable {X : Type*} [MeasurableSpace X] {m : ℕ} {μ : Measure X}

/-- The slice $S(\mathcal W, \xi, \delta)$ of a subset $\mathcal W \subseteq L^1(X)^m$ determined
by $\xi \in L^\infty(X)^m$ and $\delta \in \mathbb R$. -/
@[expose] noncomputable def slice (W : Set (Lp (EuclideanSpace ℝ (Fin m)) 1 μ))
    (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) (δ : ℝ) :
    Set (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :=
  {w ∈ W | dualityPairing ξ w ≤ sInf ((fun v ↦ dualityPairing ξ v) '' W) + δ}

/-- Definitional unfolding of `slice`. -/
theorem slice_def (W : Set (Lp (EuclideanSpace ℝ (Fin m)) 1 μ))
    (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) (δ : ℝ) :
    slice W ξ δ =
      {w ∈ W | dualityPairing ξ w ≤ sInf ((fun v ↦ dualityPairing ξ v) '' W) + δ} :=
  rfl

/-- Membership characterization for `slice`. -/
@[simp]
theorem mem_slice_iff {W : Set (Lp (EuclideanSpace ℝ (Fin m)) 1 μ)}
    {ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ} {δ : ℝ}
    {w : Lp (EuclideanSpace ℝ (Fin m)) 1 μ} :
    w ∈ slice W ξ δ ↔
      w ∈ W ∧ dualityPairing ξ w ≤ sInf ((fun v ↦ dualityPairing ξ v) '' W) + δ :=
  Iff.rfl

/-- A subset $\mathcal W \subseteq L^1(X)^m$ is dentable if it admits slices of arbitrarily small
extended diameter. -/
@[expose] def IsDentable (W : Set (Lp (EuclideanSpace ℝ (Fin m)) 1 μ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ,
    Metric.ediam (slice W ξ δ) ≤ ENNReal.ofReal ε

/-- Definitional unfolding of `IsDentable`. -/
theorem isDentable_def (W : Set (Lp (EuclideanSpace ℝ (Fin m)) 1 μ)) :
    IsDentable W =
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ,
        Metric.ediam (slice W ξ δ) ≤ ENNReal.ofReal ε :=
  rfl

/-- On a bounded subset $\mathcal W \subseteq L^1(X)^m$, dentability is equivalent to admitting
slices of `Metric.diam` at most $\varepsilon$. -/
theorem isDentable_iff_diam_le_of_isBounded {W : Set (Lp (EuclideanSpace ℝ (Fin m)) 1 μ)}
    (hW : Bornology.IsBounded W) :
    IsDentable W ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ,
        Metric.diam (slice W ξ δ) ≤ ε := by
  refine forall₂_congr fun ε hε ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    exists_congr fun ξ ↦ ?_
  have hslice_bd : Bornology.IsBounded (slice W ξ δ) := hW.subset fun _ h ↦ h.1
  exact ENNReal.le_ofReal_iff_toReal_le hslice_bd.ediam_ne_top hε.le

/-- A subset $\mathcal V \subseteq L^1(X)^m$ has the Radon-Nikodým Property if every nonempty
bounded subset $\mathcal W \subseteq \mathcal V$ is dentable. -/
@[expose] def HasRNP (V : Set (Lp (EuclideanSpace ℝ (Fin m)) 1 μ)) : Prop :=
  ∀ W : Set (Lp (EuclideanSpace ℝ (Fin m)) 1 μ),
    W.Nonempty → Bornology.IsBounded W → W ⊆ V → IsDentable W

/-- Definitional unfolding of `HasRNP`. -/
theorem hasRNP_def (V : Set (Lp (EuclideanSpace ℝ (Fin m)) 1 μ)) :
    HasRNP V =
      ∀ W : Set (Lp (EuclideanSpace ℝ (Fin m)) 1 μ),
        W.Nonempty → Bornology.IsBounded W → W ⊆ V → IsDentable W :=
  rfl

/-- Characterization of `HasRNP` in terms of `Metric.diam` of slices. -/
theorem hasRNP_iff_diam_le {V : Set (Lp (EuclideanSpace ℝ (Fin m)) 1 μ)} :
    HasRNP V ↔
      ∀ W : Set (Lp (EuclideanSpace ℝ (Fin m)) 1 μ),
        W.Nonempty → Bornology.IsBounded W → W ⊆ V →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ,
          Metric.diam (slice W ξ δ) ≤ ε := by
  refine forall₄_congr fun W _ hWbd _ ↦ ?_
  exact isDentable_iff_diam_le_of_isBounded hWbd

private lemma ae_norm_le_of_mem_feasibleSet {U : Set (EuclideanSpace ℝ (Fin m))}
    {M : ℝ} (hM : ∀ y ∈ U, ‖y‖ ≤ M) {w : Lp (EuclideanSpace ℝ (Fin m)) 1 μ}
    (hw : w ∈ feasibleSet U μ) :
    ∀ᵐ x ∂μ, ‖(w : X → EuclideanSpace ℝ (Fin m)) x‖ ≤ M := by
  filter_upwards [mem_feasibleSet_iff.mp hw] with x hx
  exact hM _ hx

private noncomputable def toL2OfMem [IsFiniteMeasure μ]
    {U : Set (EuclideanSpace ℝ (Fin m))} {M : ℝ} (hM : ∀ y ∈ U, ‖y‖ ≤ M)
    {w : Lp (EuclideanSpace ℝ (Fin m)) 1 μ} (hw : w ∈ feasibleSet U μ) :
    Lp (EuclideanSpace ℝ (Fin m)) 2 μ :=
  (MemLp.of_bound (Lp.aestronglyMeasurable w) M
    (ae_norm_le_of_mem_feasibleSet hM hw)).toLp (w : X → EuclideanSpace ℝ (Fin m))

private theorem toL2OfMem_coeFn_ae [IsFiniteMeasure μ]
    {U : Set (EuclideanSpace ℝ (Fin m))} {M : ℝ} (hM : ∀ y ∈ U, ‖y‖ ≤ M)
    {w : Lp (EuclideanSpace ℝ (Fin m)) 1 μ} (hw : w ∈ feasibleSet U μ) :
    (toL2OfMem hM hw : X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ]
      (w : X → EuclideanSpace ℝ (Fin m)) :=
  MemLp.coeFn_toLp _

private noncomputable def toLinfOfMem [IsFiniteMeasure μ]
    {U : Set (EuclideanSpace ℝ (Fin m))} {M : ℝ} (hM : ∀ y ∈ U, ‖y‖ ≤ M)
    {w : Lp (EuclideanSpace ℝ (Fin m)) 1 μ} (hw : w ∈ feasibleSet U μ) :
    Lp (EuclideanSpace ℝ (Fin m)) ∞ μ :=
  (MemLp.of_bound (Lp.aestronglyMeasurable w) M
    (ae_norm_le_of_mem_feasibleSet hM hw)).toLp (w : X → EuclideanSpace ℝ (Fin m))

private theorem toLinfOfMem_coeFn_ae [IsFiniteMeasure μ]
    {U : Set (EuclideanSpace ℝ (Fin m))} {M : ℝ} (hM : ∀ y ∈ U, ‖y‖ ≤ M)
    {w : Lp (EuclideanSpace ℝ (Fin m)) 1 μ} (hw : w ∈ feasibleSet U μ) :
    (toLinfOfMem hM hw : X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ]
      (w : X → EuclideanSpace ℝ (Fin m)) :=
  MemLp.coeFn_toLp _

private theorem dualityPairing_neg_toLinfOfMem [IsFiniteMeasure μ]
    {U : Set (EuclideanSpace ℝ (Fin m))} {M : ℝ} (hM : ∀ y ∈ U, ‖y‖ ≤ M)
    {w₀ w : Lp (EuclideanSpace ℝ (Fin m)) 1 μ}
    (hw₀ : w₀ ∈ feasibleSet U μ) (hw : w ∈ feasibleSet U μ) :
    dualityPairing (-toLinfOfMem hM hw₀) w = -⟪toL2OfMem hM hw₀, toL2OfMem hM hw⟫_ℝ := by
  rw [dualityPairing_def, MeasureTheory.L2.inner_def, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg (toLinfOfMem hM hw₀), toLinfOfMem_coeFn_ae hM hw₀,
    toL2OfMem_coeFn_ae hM hw₀, toL2OfMem_coeFn_ae hM hw] with x hneg hinf₀ h2₀ h2
  rw [hneg, Pi.neg_apply, hinf₀, ← h2₀, ← h2, inner_neg_left]

private theorem norm_sub_le_sqrt_measure_mul_norm_toL2 [IsFiniteMeasure μ]
    {U : Set (EuclideanSpace ℝ (Fin m))} {M : ℝ} (hM : ∀ y ∈ U, ‖y‖ ≤ M)
    {w w₀ : Lp (EuclideanSpace ℝ (Fin m)) 1 μ}
    (hw : w ∈ feasibleSet U μ) (hw₀ : w₀ ∈ feasibleSet U μ) :
    ‖w - w₀‖ ≤ Real.sqrt (μ Set.univ).toReal * ‖toL2OfMem hM hw - toL2OfMem hM hw₀‖ := by
  set f := toL2OfMem hM hw - toL2OfMem hM hw₀
  have hae : (⇑(w - w₀) : X → EuclideanSpace ℝ (Fin m)) =ᵐ[μ]
      (f : X → EuclideanSpace ℝ (Fin m)) := by
    filter_upwards [Lp.coeFn_sub w w₀, Lp.coeFn_sub (toL2OfMem hM hw) (toL2OfMem hM hw₀),
      toL2OfMem_coeFn_ae hM hw, toL2OfMem_coeFn_ae hM hw₀] with x hx1 hx2 h2 h2₀
    rw [hx1, Pi.sub_apply, ← h2, ← h2₀, ← Pi.sub_apply, ← hx2]
  have hel : eLpNorm (⇑(w - w₀) : X → EuclideanSpace ℝ (Fin m)) 1 μ =
      eLpNorm (f : X → EuclideanSpace ℝ (Fin m)) 1 μ :=
    eLpNorm_congr_ae hae
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.aestronglyMeasurable f)
  have h2_ne : eLpNorm (f : X → EuclideanSpace ℝ (Fin m)) 2 μ ≠ ∞ :=
    (Lp.memLp f).eLpNorm_lt_top.ne
  have hexp : (1 : ℝ≥0∞).toReal⁻¹ - (2 : ℝ≥0∞).toReal⁻¹ = 1 / (2 : ℝ) := by norm_num
  have hμ_ne : μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ∞ := by
    rw [one_div, one_div, hexp]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ)
  rw [Lp.norm_def, hel, Lp.norm_def, mul_comm]
  calc
    (eLpNorm (f : X → EuclideanSpace ℝ (Fin m)) 1 μ).toReal
      ≤ (eLpNorm (f : X → EuclideanSpace ℝ (Fin m)) 2 μ *
          μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top h2_ne hμ_ne) hcmp
    _ = (eLpNorm (f : X → EuclideanSpace ℝ (Fin m)) 2 μ).toReal *
          (μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal :=
        ENNReal.toReal_mul
    _ = (eLpNorm (f : X → EuclideanSpace ℝ (Fin m)) 2 μ).toReal *
          Real.sqrt (μ Set.univ).toReal := by
        simp only [one_div, hexp, ENNReal.toReal_rpow, Real.sqrt_eq_rpow]

private theorem norm_sq_toL2OfMem_le [IsFiniteMeasure μ]
    {U : Set (EuclideanSpace ℝ (Fin m))} {M : ℝ} (hM : ∀ y ∈ U, ‖y‖ ≤ M)
    {w : Lp (EuclideanSpace ℝ (Fin m)) 1 μ} (hw : w ∈ feasibleSet U μ) :
    ‖toL2OfMem hM hw‖ ^ 2 ≤ (μ Set.univ).toReal * M ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  have hint_l := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (toL2OfMem hM hw) (toL2OfMem hM hw)
  have hint_r : Integrable (fun _ : X ↦ M ^ 2) μ := integrable_const (M ^ 2)
  have hae : ∀ᵐ x ∂μ,
      ⟪(toL2OfMem hM hw : X → EuclideanSpace ℝ (Fin m)) x,
        (toL2OfMem hM hw : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ ≤ M ^ 2 := by
    filter_upwards [toL2OfMem_coeFn_ae hM hw, ae_norm_le_of_mem_feasibleSet hM hw] with x h2 hx
    rw [h2, real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  calc
    ∫ x, ⟪(toL2OfMem hM hw : X → EuclideanSpace ℝ (Fin m)) x,
        (toL2OfMem hM hw : X → EuclideanSpace ℝ (Fin m)) x⟫_ℝ ∂μ
      ≤ ∫ _ : X, M ^ 2 ∂μ := integral_mono_ae hint_l hint_r hae
    _ = (μ Set.univ).toReal * M ^ 2 := by
        simp [MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.Measure.real_def]

/-- When `μ` is finite and `U` is bounded in $\mathbb R^m$, the feasible control set
`feasibleSet U μ` has the Radon-Nikodým Property. -/
theorem hasRNP_feasibleSet [IsFiniteMeasure μ] {U : Set (EuclideanSpace ℝ (Fin m))}
    (hUbd : Bornology.IsBounded U) : HasRNP (feasibleSet U μ) := by
  intro W hWne hWbd hWV ε hε
  set C₀ : ℝ := (μ Set.univ).toReal
  by_cases hC₀ : C₀ = 0
  · have hμ0 : μ Set.univ = 0 :=
      ((ENNReal.toReal_eq_zero_iff (μ Set.univ)).mp hC₀).resolve_right (measure_ne_top μ Set.univ)
    refine ⟨1, one_pos, 0, Metric.ediam_le fun w₁ _ w₂ _ ↦ ?_⟩
    have heq : w₁ = w₂ := by
      refine Lp.ext ?_
      filter_upwards [ae_iff.mpr (measure_mono_null (subset_univ _) hμ0)] with x hx
      exact absurd (mem_univ x) hx
    rw [heq, edist_self]
    exact zero_le
  have hC₀_pos : 0 < C₀ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hC₀)
  obtain ⟨M₀, hM₀⟩ := hUbd.exists_norm_le
  set M : ℝ := max M₀ 0
  have hM : ∀ y ∈ U, ‖y‖ ≤ M := fun y hy ↦ (hM₀ y hy).trans (le_max_left M₀ 0)
  let S : Set ℝ :=
    {r : ℝ | ∃ w : Lp (EuclideanSpace ℝ (Fin m)) 1 μ,
      ∃ hw : w ∈ W, r = ‖toL2OfMem hM (hWV hw)‖ ^ 2}
  have hSne : S.Nonempty := by
    obtain ⟨w₁, hw₁⟩ := hWne
    exact ⟨‖toL2OfMem hM (hWV hw₁)‖ ^ 2, w₁, hw₁, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨C₀ * M ^ 2, ?_⟩
    rintro r ⟨w, hw, rfl⟩
    exact norm_sq_toL2OfMem_le hM (hWV hw)
  set η : ℝ := ε ^ 2 / (12 * C₀)
  have hη : 0 < η := by positivity
  set R : ℝ := sSup S
  obtain ⟨r₀, ⟨w₀, hw₀, rfl⟩, hr₀_lt⟩ := (lt_csSup_iff hSbdd hSne).mp (sub_lt_self R hη)
  set ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ := -toLinfOfMem hM (hWV hw₀)
  refine ⟨η, hη, ξ, Metric.ediam_le_of_forall_dist_le fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  have hinf_bdd : BddBelow ((fun v ↦ dualityPairing ξ v) '' W) := by
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hWbd
    refine ⟨-(‖ξ‖ * max B 0), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have hv_le : ‖v‖ ≤ max B 0 := (hB v hv).trans (le_max_left B 0)
    have habs : |dualityPairing ξ v| ≤ ‖ξ‖ * max B 0 :=
      (abs_dualityPairing_le ξ v).trans (mul_le_mul_of_nonneg_left hv_le (norm_nonneg ξ))
    linarith [abs_le.mp habs]
  have hinf_le : sInf ((fun v ↦ dualityPairing ξ v) '' W) ≤ -‖toL2OfMem hM (hWV hw₀)‖ ^ 2 := by
    have hmem : dualityPairing ξ w₀ ∈ (fun v ↦ dualityPairing ξ v) '' W :=
      mem_image_of_mem _ hw₀
    have hcs := csInf_le hinf_bdd hmem
    have heq : dualityPairing ξ w₀ = -‖toL2OfMem hM (hWV hw₀)‖ ^ 2 := by
      rw [dualityPairing_neg_toLinfOfMem hM (hWV hw₀) (hWV hw₀), real_inner_self_eq_norm_sq]
    rwa [heq] at hcs
  have hdist_le : ∀ w ∈ slice W ξ η, ‖w - w₀‖ ≤ ε / 2 := by
    intro w hw_slice
    obtain ⟨hwW, hpair⟩ := mem_slice_iff.mp hw_slice
    have hinner :
        ‖toL2OfMem hM (hWV hw₀)‖ ^ 2 - ⟪toL2OfMem hM (hWV hw₀), toL2OfMem hM (hWV hwW)⟫_ℝ ≤
          η := by
      have hpair' : -⟪toL2OfMem hM (hWV hw₀), toL2OfMem hM (hWV hwW)⟫_ℝ ≤
          -‖toL2OfMem hM (hWV hw₀)‖ ^ 2 + η := by
        rw [← dualityPairing_neg_toLinfOfMem hM (hWV hw₀) (hWV hwW)]
        exact hpair.trans (add_le_add hinf_le le_rfl)
      linarith
    have hnorm_le_R : ‖toL2OfMem hM (hWV hwW)‖ ^ 2 ≤ R :=
      le_csSup hSbdd ⟨w, hwW, rfl⟩
    have hl2_sq : ‖toL2OfMem hM (hWV hwW) - toL2OfMem hM (hWV hw₀)‖ ^ 2 ≤ 3 * η := by
      rw [norm_sub_sq_real, real_inner_comm]
      linarith
    have hprod_sq :
        (Real.sqrt C₀ * ‖toL2OfMem hM (hWV hwW) - toL2OfMem hM (hWV hw₀)‖) ^ 2 ≤
          (ε / 2) ^ 2 := by
      calc
        (Real.sqrt C₀ * ‖toL2OfMem hM (hWV hwW) - toL2OfMem hM (hWV hw₀)‖) ^ 2
          = (Real.sqrt C₀) ^ 2 * ‖toL2OfMem hM (hWV hwW) - toL2OfMem hM (hWV hw₀)‖ ^ 2 := by
              ring
        _ = C₀ * ‖toL2OfMem hM (hWV hwW) - toL2OfMem hM (hWV hw₀)‖ ^ 2 := by
              rw [Real.sq_sqrt hC₀_pos.le]
        _ ≤ C₀ * (3 * η) := mul_le_mul_of_nonneg_left hl2_sq hC₀_pos.le
        _ = (ε / 2) ^ 2 := by
              dsimp only [η]
              field_simp [hC₀]
              ring
    have hprod_le :
        Real.sqrt C₀ * ‖toL2OfMem hM (hWV hwW) - toL2OfMem hM (hWV hw₀)‖ ≤ ε / 2 :=
      le_of_sq_le_sq hprod_sq (by positivity)
    exact (norm_sub_le_sqrt_measure_mul_norm_toL2 hM (hWV hwW) (hWV hw₀)).trans hprod_le
  calc
    dist w₁ w₂ = ‖w₁ - w₂‖ := dist_eq_norm w₁ w₂
    _ ≤ ‖w₁ - w₀‖ + ‖w₀ - w₂‖ := norm_sub_le_norm_sub_add_norm_sub w₁ w₀ w₂
    _ = ‖w₁ - w₀‖ + ‖w₂ - w₀‖ := by rw [norm_sub_rev w₀ w₂]
    _ ≤ ε / 2 + ε / 2 := add_le_add (hdist_le w₁ hw₁) (hdist_le w₂ hw₂)
    _ = ε := add_halves ε

/-- Under `StandingAssumption U μ J`, the feasible control set `feasibleSet U μ` has the
Radon-Nikodým Property. -/
theorem StandingAssumption.hasRNP_feasibleSet {U : Set (EuclideanSpace ℝ (Fin m))}
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J) :
    HasRNP (feasibleSet U μ) := by
  have := hSA.isFiniteMeasure
  exact Papers.arxiv_2307_05418.hasRNP_feasibleSet hSA.isCompact.isBounded

end RadonNikodymProperty

section StrongMinimizersAndWellPosedness

variable {X : Type*} [MeasurableSpace X] {m : ℕ}
variable {U : Set (EuclideanSpace ℝ (Fin m))} {μ : Measure X}

/-- A feasible control $u^* \in \mathcal U$ is a strong minimizer of $\mathcal F$ if it is a
global minimizer and every minimizing sequence $\{u_n\} \subset \mathcal U$ converges strongly in
$L^1(X)^m$ to $u^*$. -/
@[expose] def IsStrongMinimizer (F : feasibleSet U μ → ℝ) (uStar : feasibleSet U μ) : Prop :=
  (∀ u, F uStar ≤ F u) ∧
    ∀ uSeq : ℕ → feasibleSet U μ,
      Tendsto (fun n ↦ F (uSeq n)) atTop (𝓝 (F uStar)) →
      Tendsto (fun n ↦ (uSeq n).1) atTop (𝓝 uStar.1)

/-- Definitional unfolding of `IsStrongMinimizer`. -/
theorem isStrongMinimizer_def (F : feasibleSet U μ → ℝ) (uStar : feasibleSet U μ) :
    IsStrongMinimizer F uStar =
      ((∀ u, F uStar ≤ F u) ∧
        ∀ uSeq : ℕ → feasibleSet U μ,
          Tendsto (fun n ↦ F (uSeq n)) atTop (𝓝 (F uStar)) →
          Tendsto (fun n ↦ (uSeq n).1) atTop (𝓝 uStar.1)) :=
  rfl

/-- Any strong minimizer is a global minimizer. -/
theorem IsStrongMinimizer.isGlobalMinimizer {F : feasibleSet U μ → ℝ} {uStar : feasibleSet U μ}
    (h : IsStrongMinimizer F uStar) : IsGlobalMinimizer F uStar :=
  isGlobalMinimizer_iff.mpr h.1

/-- Any strong minimizer is a strict global minimizer. -/
theorem IsStrongMinimizer.isStrictGlobalMinimizer {F : feasibleSet U μ → ℝ}
    {uStar : feasibleSet U μ} (h : IsStrongMinimizer F uStar) :
    IsStrictGlobalMinimizer F uStar := by
  rw [isStrictGlobalMinimizer_iff]
  intro u hu
  refine lt_of_le_of_ne (h.1 u) fun heq ↦ hu ?_
  have hlim := h.2 (fun _ ↦ u) (by simp [← heq])
  exact Subtype.ext (tendsto_const_nhds_iff.mp hlim)

/-- Characterization of strong minimizers: when $\mu$ is finite and atomless, $U$ is compact and
convex, and $\mathcal F$ is weakly sequentially continuous on $\mathcal U$, $u^* \in \mathcal U$ is
a strong minimizer of $\mathcal F$ if and only if $u^*$ is a bang-bang strict global minimizer. -/
theorem isStrongMinimizer_iff_isBangBang_and_isStrictGlobalMinimizer
    [IsFiniteMeasure μ] [IsAtomless μ] (hUc : IsCompact U) (hUconv : Convex ℝ U)
    {F : feasibleSet U μ → ℝ} (hF : IsWeakSeqContinuousOn (feasibleSet U μ) F)
    (uStar : feasibleSet U μ) :
    IsStrongMinimizer F uStar ↔
      IsBangBang U μ uStar.1 ∧ IsStrictGlobalMinimizer F uStar := by
  constructor
  · intro hstrong
    refine ⟨?_, hstrong.isStrictGlobalMinimizer⟩
    refine (isBangBang_iff_forall_tendsto_of_tendsto_toWeakSpace hUc hUconv uStar).mpr ?_
    intro uSeq hweak
    exact hstrong.2 uSeq (hF uSeq uStar hweak)
  · rintro ⟨hbb, hstrict⟩
    rw [isStrictGlobalMinimizer_iff] at hstrict
    refine ⟨fun u ↦ ?_, fun uSeq hFlim ↦ ?_⟩
    · rcases eq_or_ne u uStar with rfl | hne
      · exact le_rfl
      · exact (hstrict u hne).le
    · refine (isBangBang_iff_forall_tendsto_of_tendsto_toWeakSpace hUc hUconv uStar).mp
        hbb uSeq ?_
      rw [tendsto_nhds]
      intro V hV_open hV_mem
      by_contra hnot
      have hfreq : ∃ᶠ n in atTop,
          toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (uSeq n).1 ∉ V :=
        Filter.not_eventually.mp hnot
      obtain ⟨φ, hφ_mono, hφ_out⟩ := extraction_of_frequently_atTop hfreq
      obtain ⟨uHat, ψ, hψ_mono, hψ_weak⟩ :=
        extract_weak_subseq_feasibleSet hUc hUconv (fun k ↦ uSeq (φ k))
      have hF_hat : Tendsto (fun j ↦ F (uSeq (φ (ψ j)))) atTop (𝓝 (F uHat)) :=
        hF (fun j ↦ uSeq (φ (ψ j))) uHat hψ_weak
      have hF_star : Tendsto (fun j ↦ F (uSeq (φ (ψ j)))) atTop (𝓝 (F uStar)) :=
        hFlim.comp (hφ_mono.comp hψ_mono).tendsto_atTop
      have heq_val : F uHat = F uStar := tendsto_nhds_unique hF_hat hF_star
      have huHat_eq : uHat = uStar := by
        by_contra hne
        exact (hstrict uHat hne).ne' heq_val
      have hψ_weak' :
          Tendsto (fun j ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (uSeq (φ (ψ j))).1)
            atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) uStar.1)) := by
        simpa only [huHat_eq] using hψ_weak
      obtain ⟨j, hj⟩ := (hψ_weak'.eventually (hV_open.mem_nhds hV_mem)).exists
      exact hφ_out (ψ j) hj

/-- Under `StandingAssumption U μ J`, $u^* \in \mathcal U$ is a strong minimizer of $\mathcal J$
if and only if $u^*$ is a bang-bang strict global minimizer. -/
theorem StandingAssumption.isStrongMinimizer_iff_isBangBang_and_isStrictGlobalMinimizer
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J) (uStar : feasibleSet U μ) :
    IsStrongMinimizer J uStar ↔
      IsBangBang U μ uStar.1 ∧ IsStrictGlobalMinimizer J uStar := by
  have := hSA.isFiniteMeasure
  have := hSA.isAtomless
  exact Papers.arxiv_2307_05418.isStrongMinimizer_iff_isBangBang_and_isStrictGlobalMinimizer
    hSA.isCompact hSA.convex hSA.weakSeqContinuous uStar

/-- The optimization problem $\min_{u \in \mathcal U} \mathcal F(u)$ is Tikhonov well-posed if
$\mathcal F$ admits a strong minimizer. -/
@[expose] def IsWellPosed (F : feasibleSet U μ → ℝ) : Prop :=
  ∃ uStar : feasibleSet U μ, IsStrongMinimizer F uStar

/-- Definitional unfolding of `IsWellPosed`. -/
theorem isWellPosed_def (F : feasibleSet U μ → ℝ) :
    IsWellPosed F = ∃ uStar : feasibleSet U μ, IsStrongMinimizer F uStar :=
  rfl

/-- Well-posedness characterization: when $\mu$ is finite and atomless, $U$ is compact and convex,
and $\mathcal F$ is weakly sequentially continuous on $\mathcal U$, minimizing $\mathcal F$ over
$\mathcal U$ is well-posed if and only if $\mathcal F$ possesses a bang-bang strict global
minimizer. -/
theorem isWellPosed_iff_exists_isBangBang_isStrictGlobalMinimizer
    [IsFiniteMeasure μ] [IsAtomless μ] (hUc : IsCompact U) (hUconv : Convex ℝ U)
    {F : feasibleSet U μ → ℝ} (hF : IsWeakSeqContinuousOn (feasibleSet U μ) F) :
    IsWellPosed F ↔
      ∃ uStar : feasibleSet U μ, IsBangBang U μ uStar.1 ∧ IsStrictGlobalMinimizer F uStar := by
  simp only [isWellPosed_def,
    isStrongMinimizer_iff_isBangBang_and_isStrictGlobalMinimizer hUc hUconv hF]

/-- Under `StandingAssumption U μ J`, the optimal control problem is well-posed if and only if it
possesses a bang-bang strict global minimizer. -/
theorem StandingAssumption.isWellPosed_iff {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) :
    IsWellPosed J ↔
      ∃ uStar : feasibleSet U μ, IsBangBang U μ uStar.1 ∧ IsStrictGlobalMinimizer J uStar := by
  have := hSA.isFiniteMeasure
  have := hSA.isAtomless
  exact isWellPosed_iff_exists_isBangBang_isStrictGlobalMinimizer
    hSA.isCompact hSA.convex hSA.weakSeqContinuous

end StrongMinimizersAndWellPosedness

section GenericityDefs

variable {X : Type*} [MeasurableSpace X] {m : ℕ} {μ : Measure X}

/-- A subset $\Theta \subseteq L^\infty(X)^m$ is residual if it is the intersection of a countable
family of open dense subsets of $L^\infty(X)^m$. -/
@[expose] def IsResidualSet (Θ : Set (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)) : Prop :=
  ∃ D : ℕ → Set (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ),
    (∀ n, IsOpen (D n)) ∧ (∀ n, Dense (D n)) ∧ Θ = ⋂ n, D n

/-- Definitional unfolding of `IsResidualSet`. -/
theorem isResidualSet_def (Θ : Set (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)) :
    IsResidualSet Θ =
      ∃ D : ℕ → Set (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ),
        (∀ n, IsOpen (D n)) ∧ (∀ n, Dense (D n)) ∧ Θ = ⋂ n, D n :=
  rfl

/-- Every `IsResidualSet` belongs to Mathlib's `residual` filter on $L^\infty(X)^m$. -/
theorem IsResidualSet.mem_residual {Θ : Set (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)}
    (hΘ : IsResidualSet Θ) : Θ ∈ residual (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) := by
  obtain ⟨D, hopen, hdense, rfl⟩ := hΘ
  exact countable_iInter_mem.mpr fun n ↦ residual_of_dense_open (hopen n) (hdense n)

/-- Every `IsResidualSet` in $L^\infty(X)^m$ is dense by the Baire Category Theorem. -/
theorem IsResidualSet.dense {Θ : Set (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)}
    (hΘ : IsResidualSet Θ) : Dense Θ := by
  have : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
  have : BaireSpace (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) :=
    BaireSpace.of_completelyPseudoMetrizable
  obtain ⟨D, hopen, hdense, rfl⟩ := hΘ
  exact dense_iInter_of_isOpen_nat hopen hdense

/-- Equivalence between Mathlib's `residual` filter on $L^\infty(X)^m$ and containing an
`IsResidualSet`. -/
theorem mem_residual_iff_exists_isResidualSet_subset
    {S : Set (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)} :
    S ∈ residual (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) ↔
      ∃ Θ, IsResidualSet Θ ∧ Θ ⊆ S := by
  constructor
  · intro hS
    rw [mem_residual_iff] at hS
    obtain ⟨T, hTopen, hTdense, hTcount, hTsub⟩ := hS
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · refine ⟨Set.univ, ⟨fun _ ↦ Set.univ, fun _ ↦ isOpen_univ, fun _ ↦ dense_univ, ?_⟩, ?_⟩
      · simp
      · simpa using hTsub
    · obtain ⟨D, rfl⟩ := hTcount.exists_eq_range hTne
      refine ⟨⋂ n, D n, ⟨D, fun n ↦ hTopen _ (mem_range_self n),
        fun n ↦ hTdense _ (mem_range_self n), rfl⟩, ?_⟩
      simpa only [sInter_range] using hTsub
  · rintro ⟨Θ, hΘ, hΘS⟩
    exact mem_of_superset hΘ.mem_residual hΘS

/-- A subset $S \subseteq L^\infty(X)^m$ is generic if it contains a residual set. -/
@[expose] def IsGenericSet (S : Set (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)) : Prop :=
  ∃ Θ, IsResidualSet Θ ∧ Θ ⊆ S

/-- Definitional unfolding of `IsGenericSet`. -/
theorem isGenericSet_def (S : Set (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)) :
    IsGenericSet S = ∃ Θ, IsResidualSet Θ ∧ Θ ⊆ S :=
  rfl

/-- Characterization of `IsGenericSet` as membership in Mathlib's `residual` filter. -/
theorem isGenericSet_iff_mem_residual {S : Set (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)} :
    IsGenericSet S ↔ S ∈ residual (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) :=
  mem_residual_iff_exists_isResidualSet_subset.symm

/-- Every `IsGenericSet` belongs to Mathlib's `residual` filter. -/
theorem IsGenericSet.mem_residual {S : Set (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)}
    (hS : IsGenericSet S) : S ∈ residual (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) :=
  isGenericSet_iff_mem_residual.mp hS

/-- Any superset of a generic set in $L^\infty(X)^m$ is generic. -/
theorem IsGenericSet.mono {S T : Set (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)}
    (hS : IsGenericSet S) (hST : S ⊆ T) : IsGenericSet T :=
  let ⟨Θ, hΘ, hΘS⟩ := hS
  ⟨Θ, hΘ, hΘS.trans hST⟩

/-- Any residual set in $L^\infty(X)^m$ is generic. -/
theorem IsResidualSet.isGenericSet {Θ : Set (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)}
    (hΘ : IsResidualSet Θ) : IsGenericSet Θ :=
  ⟨Θ, hΘ, Subset.rfl⟩

/-- Every generic subset of $L^\infty(X)^m$ is dense by the Baire Category Theorem. -/
theorem IsGenericSet.dense {S : Set (Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)}
    (hS : IsGenericSet S) : Dense S := by
  obtain ⟨Θ, hΘ, hΘS⟩ := hS
  exact hΘ.dense.mono hΘS

end GenericityDefs

end Papers.arxiv_2307_05418
