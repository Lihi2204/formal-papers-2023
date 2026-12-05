module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Nash, "A formalisation of
   Gallagher's ergodic theorem", arXiv:2302.00448 (v1), https://arxiv.org/abs/2302.00448v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Doubling Measures, Lebesgue's Density Theorem, and Cassels's Lemma

Formalizes Sections 3 and 4 of Oliver Nash, *"A formalisation of Gallagher's ergodic theorem"*
(`arXiv:2302.00448v1`, `paper.tex`), covering uniformly locally
doubling measures, the Haar measure on the additive circle, Lebesgue's density theorem for
shrinking closed balls with moving centers, and Cassels's thickening invariance lemma.

## Main declarations

- `Papers.arxiv_2302_00448.isUnifLocDoublingMeasure_iff_exists_delta`: equivalence between
  `IsUnifLocDoublingMeasure μ` and the explicit $(\exists C \ge 0,\ \exists \delta > 0,\
  \forall \varepsilon \in (0, \delta],\ \forall x,\ \mu(\overline{B}(x, 2\varepsilon)) \le
  C\mu(\overline{B}(x, \varepsilon)))$ definition in Section 3.1.
- `Papers.arxiv_2302_00448.addCircle_volume_closedBall`,
  `Papers.arxiv_2302_00448.unitAddCircle_volume_closedBall`,
  `Papers.arxiv_2302_00448.addCircle_isUnifLocDoublingMeasure_of_formula`: arc-length volume
  formulas $\mu(\overline{B}(x, \varepsilon)) = \min(T, 2\varepsilon)$ and explicit doubling
  constant $C = 2$ on `AddCircle T`.
- `Papers.arxiv_2302_00448.lebesgue_density_ae_tendsto_measure_inter_div`,
  `Papers.arxiv_2302_00448.exists_density_one_of_measure_ne_zero`,
  `Papers.arxiv_2302_00448.real_Icc_zero_one_density_one_at_Ioo`,
  `Papers.arxiv_2302_00448.real_Icc_zero_one_density_one_iff`,
  `Papers.arxiv_2302_00448.real_Icc_zero_one_density_one_eq_Ioo`: Lebesgue's density theorem for
  uniformly locally doubling measures,
  existence of density-1 points in sets of positive measure, and exact characterization of the
  density-1 points of $[0, 1] \subseteq \mathbb{R}$ as $(0, 1)$.
- `Papers.arxiv_2302_00448.cassels_limsup_thickening_mul_ae_eq`,
  `Papers.arxiv_2302_00448.cassels_blimsup_thickening_mul_ae_eq`,
  `Papers.arxiv_2302_00448.cassels_blimsup_thickening_mul_ae_eq_unitAddCircle`: Cassels's lemma
  $W_M =_{\mathrm{a.e.}} W_1$ for positive rescalings of vanishing thickening radii in both the
  unfiltered `Filter.limsup` and filtered `Filter.blimsup` formulations.

## Source correspondence

- Section 3.1 (, , lines 377–416):
  `isUnifLocDoublingMeasure_iff_exists_delta`, `addCircle_volume_closedBall`,
  `unitAddCircle_volume_closedBall`, `addCircle_isUnifLocDoublingMeasure_of_formula`.
- Section 3.2 (, , lines 417–464):
  `lebesgue_density_ae_tendsto_measure_inter_div`, `exists_density_one_of_measure_ne_zero`,
  `real_Icc_zero_one_density_one_at_Ioo`, `real_Icc_zero_one_density_one_iff`,
  `real_Icc_zero_one_density_one_eq_Ioo`.
- Section 4 (, , lines 465–536):
  `cassels_limsup_thickening_mul_ae_eq`, `cassels_blimsup_thickening_mul_ae_eq`,
  `cassels_blimsup_thickening_mul_ae_eq_unitAddCircle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00448

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-- Equivalence between `IsUnifLocDoublingMeasure μ` and the explicit $\delta$-scale doubling
condition from Section 3.1 (lines 380–396): there exist $C \ge 0$ and $\delta > 0$ such that
$\mu(\overline{B}(x, 2\varepsilon)) \le C \mu(\overline{B}(x, \varepsilon))$ for all
$0 < \varepsilon \le \delta$ and all $x \in X$. -/
theorem isUnifLocDoublingMeasure_iff_exists_delta {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] (μ : Measure α) :
    IsUnifLocDoublingMeasure μ ↔
      ∃ (C : ℝ≥0) (δ : ℝ), 0 < δ ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ x : α,
          μ (closedBall x (2 * ε)) ≤ C * μ (closedBall x ε) := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := h.exists_measure_closedBall_le_mul
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hC
    exact ⟨C, δ, hδ, fun ε hε0 hεδ x ↦ hsub ⟨hε0, hεδ⟩ x⟩
  · rintro ⟨C, δ, hδ, hbound⟩
    refine ⟨⟨C, ?_⟩⟩
    filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε x
    exact hbound ε hε.1 hε.2 x

/-- Volume of a closed ball of radius $\varepsilon$ on `AddCircle T` (`T > 0`) with respect to the
Haar measure of total mass `T`: $\mu(\overline{B}(x, \varepsilon)) = \min(T, 2\varepsilon)$
(Section 3.1, line 406). -/
theorem addCircle_volume_closedBall {T : ℝ} [Fact (0 < T)] (x : AddCircle T) (ε : ℝ) :
    volume (closedBall x ε) = ENNReal.ofReal (min T (2 * ε)) :=
  AddCircle.volume_closedBall T (x := x) ε

/-- Volume of a closed ball of radius $\varepsilon$ on `UnitAddCircle`
($\mathbb{S} = \mathbb{R}/\mathbb{Z}$):
$\mu(\overline{B}(x, \varepsilon)) = \min(1, 2\varepsilon)$ (Section 3.1, line 406). -/
theorem unitAddCircle_volume_closedBall (x : UnitAddCircle) (ε : ℝ) :
    volume (closedBall x ε) = ENNReal.ofReal (min 1 (2 * ε)) :=
  AddCircle.volume_closedBall 1 (x := x) ε

/-- Direct verification from the ball-volume formula that Haar measure on `AddCircle T` (`T > 0`)
satisfies the doubling inequality with constant $C = 2$ at every scale $\varepsilon > 0$
(Section 3.1, lines 408–415, ). -/
theorem addCircle_isUnifLocDoublingMeasure_of_formula {T : ℝ} [Fact (0 < T)] :
    IsUnifLocDoublingMeasure (volume : Measure (AddCircle T)) := by
  refine ⟨⟨(2 : ℝ≥0), Eventually.of_forall fun ε x ↦ ?_⟩⟩
  rw [addCircle_volume_closedBall, addCircle_volume_closedBall, ENNReal.coe_ofNat,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_min_of_nonneg _ _ zero_le_two]
  exact min_le_min (by linarith [Fact.out (p := 0 < T)]) le_rfl

/-- **Lebesgue's density theorem** for uniformly locally doubling, locally finite measures on
second-countable metric spaces (, , lines 419–463):
for almost all $x \in S$, along any filter $l$ and families $w_j \in X$, $\delta_j \to 0^+$ with
$x \in \overline{B}(w_j, K \delta_j)$ eventually,
$\mu(S \cap \overline{B}(w_j, \delta_j)) / \mu(\overline{B}(w_j, \delta_j)) \to 1$. -/
theorem lebesgue_density_ae_tendsto_measure_inter_div {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] (μ : Measure α) [IsUnifLocDoublingMeasure μ]
    [SecondCountableTopology α] [BorelSpace α] [IsLocallyFiniteMeasure μ]
    (S : Set α) (K : ℝ) :
    ∀ᵐ x ∂μ.restrict S, ∀ {ι : Type*} {l : Filter ι} (w : ι → α) (δ : ι → ℝ)
      (_ : Tendsto δ l (𝓝[>] 0)) (_ : ∀ᶠ j in l, x ∈ closedBall (w j) (K * δ j)),
      Tendsto (fun j ↦ μ (S ∩ closedBall (w j) (δ j)) / μ (closedBall (w j) (δ j))) l (𝓝 1) := by
  have hv := VitaliFamily.ae_tendsto_measure_inter_div
    (IsUnifLocDoublingMeasure.vitaliFamily μ K) S
  filter_upwards [hv] with x hx ι l w δ δlim xmem using
    hx.comp (IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt μ w δ δlim xmem)

/-- Existence of a point of density 1 in any set $S$ of positive measure (Section 3.2,
lines 438–439). -/
theorem exists_density_one_of_measure_ne_zero {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] (μ : Measure α) [IsUnifLocDoublingMeasure μ]
    [SecondCountableTopology α] [BorelSpace α] [IsLocallyFiniteMeasure μ]
    {S : Set α} (hS : μ S ≠ 0) (K : ℝ) :
    ∃ x ∈ S, ∀ {ι : Type*} {l : Filter ι} (w : ι → α) (δ : ι → ℝ)
      (_ : Tendsto δ l (𝓝[>] 0)) (_ : ∀ᶠ j in l, x ∈ closedBall (w j) (K * δ j)),
      Tendsto (fun j ↦ μ (S ∩ closedBall (w j) (δ j)) / μ (closedBall (w j) (δ j))) l (𝓝 1) :=
  MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hS
    (lebesgue_density_ae_tendsto_measure_inter_div μ S K)

/-- Benchmark check from Section 3.2 (lines 440–441): for $S = [0, 1] \subseteq \mathbb{R}$, every
interior point $x \in (0, 1)$ has centered ball density $1$ as $r \to 0^+$. -/
theorem real_Icc_zero_one_density_one_at_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto
      (fun r : ℝ ↦ volume (Icc (0 : ℝ) 1 ∩ closedBall x r) / volume (closedBall x r))
      (𝓝[>] 0) (𝓝 1) := by
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
      volume (Icc (0 : ℝ) 1 ∩ closedBall x r) / volume (closedBall x r) = 1 := by
    have hpos : 0 < min x (1 - x) := lt_min hx.1 (sub_pos.mpr hx.2)
    filter_upwards [Ioo_mem_nhdsGT hpos] with r hr
    have hr1 : r < x := lt_of_lt_of_le hr.2 (min_le_left _ _)
    have hr2 : r < 1 - x := lt_of_lt_of_le hr.2 (min_le_right _ _)
    have hsub : closedBall x r ⊆ Icc (0 : ℝ) 1 := by
      rw [Real.closedBall_eq_Icc]
      exact Icc_subset_Icc (by linarith) (by linarith)
    rw [Set.inter_eq_right.mpr hsub, Real.volume_closedBall]
    have hne0 : ENNReal.ofReal (2 * r) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]
      linarith [hr.1]
    exact ENNReal.div_self hne0 ENNReal.ofReal_ne_top
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Characterization of the points of density $1$ for $[0, 1] \subseteq \mathbb{R}$: the
centered closed-ball density at $x$ converges to $1$ as $r \to 0^+$ if and only if
$x \in (0, 1)$. -/
theorem real_Icc_zero_one_density_one_iff (x : ℝ) :
    Tendsto
        (fun r : ℝ ↦ volume (Icc (0 : ℝ) 1 ∩ closedBall x r) / volume (closedBall x r))
        (𝓝[>] 0) (𝓝 1) ↔
      x ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨fun ht ↦ ?_, real_Icc_zero_one_density_one_at_Ioo⟩
  have hzero_contra : ∀ {δ : ℝ}, 0 < δ →
      (∀ r ∈ Ioo 0 δ, Icc (0 : ℝ) 1 ∩ closedBall x r = ∅) → False := by
    intro δ hδ hEmpty
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
        volume (Icc (0 : ℝ) 1 ∩ closedBall x r) / volume (closedBall x r) = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
      simp [hEmpty r hr]
    exact one_ne_zero <| tendsto_nhds_unique ht <|
      tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hhalf_contra :
      (∀ r ∈ Ioo (0 : ℝ) 1,
        volume (Icc (0 : ℝ) 1 ∩ closedBall x r) = ENNReal.ofReal r) → False := by
    intro hvol
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
        volume (Icc (0 : ℝ) 1 ∩ closedBall x r) / volume (closedBall x r) = (2 : ℝ≥0∞)⁻¹ := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
      rw [hvol r hr, Real.volume_closedBall, ← ENNReal.ofReal_div_of_pos (mul_pos two_pos hr.1)]
      have hdiv : r / (2 * r) = 2⁻¹ := by
        have hr0 : r ≠ 0 := hr.1.ne'
        field_simp [hr0]
      rw [hdiv, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    have h12 : (1 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ :=
      tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    exact absurd (ENNReal.inv_eq_one.mp h12.symm) (by norm_num)
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · exfalso
    refine hzero_contra (neg_pos.mpr hx0) fun r hr ↦ ?_
    ext y
    simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false, Real.closedBall_eq_Icc]
    rintro ⟨⟨hy0, -⟩, -, hyx⟩
    linarith [hr.2]
  · exfalso
    refine hhalf_contra fun r hr ↦ ?_
    rw [Real.closedBall_eq_Icc, Set.Icc_inter_Icc, zero_sub, zero_add,
      sup_of_le_left (neg_nonpos.mpr hr.1.le), inf_of_le_right hr.2.le, Real.volume_Icc, sub_zero]
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · exact ⟨hx0, hx1⟩
    · exfalso
      refine hhalf_contra fun r hr ↦ ?_
      rw [Real.closedBall_eq_Icc, Set.Icc_inter_Icc,
        sup_of_le_right (sub_nonneg.mpr hr.2.le),
        inf_of_le_left (le_add_of_nonneg_right hr.1.le), Real.volume_Icc, sub_sub_cancel]
    · exfalso
      refine hzero_contra (sub_pos.mpr hx1) fun r hr ↦ ?_
      ext y
      simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false, Real.closedBall_eq_Icc]
      rintro ⟨⟨-, hy1⟩, hyx, -⟩
      linarith [hr.2]

/-- The set of points of density $1$ for $[0, 1] \subseteq \mathbb{R}$ is the open interval
$(0, 1)$. -/
theorem real_Icc_zero_one_density_one_eq_Ioo :
    {x : ℝ | Tendsto
      (fun r : ℝ ↦ volume (Icc (0 : ℝ) 1 ∩ closedBall x r) / volume (closedBall x r))
      (𝓝[>] 0) (𝓝 1)} = Ioo (0 : ℝ) 1 :=
  Set.ext real_Icc_zero_one_density_one_iff

private theorem cassels_blimsup_cthickening_ae_le_of_eventually_mul_le_aux
    {α : Type*} [PseudoMetricSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [BorelSpace α] (μ : Measure α) [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    (p : ℕ → Prop) {s : ℕ → Set α} (hs : ∀ i, IsClosed (s i)) {r₁ r₂ : ℕ → ℝ}
    (hr : Tendsto r₁ atTop (𝓝[>] 0)) (hrp : ∀ i, 0 ≤ r₁ i) {M : ℝ} (hM : 0 < M) (hM' : M < 1)
    (hMr : ∀ᶠ i in atTop, M * r₁ i ≤ r₂ i) :
    (Filter.blimsup (fun i ↦ cthickening (r₁ i) (s i)) atTop p : Set α) ≤ᵐ[μ]
      (Filter.blimsup (fun i ↦ cthickening (r₂ i) (s i)) atTop p : Set α) := by
  set Y₁ : ℕ → Set α := fun i ↦ cthickening (r₁ i) (s i)
  set Y₂ : ℕ → Set α := fun i ↦ cthickening (r₂ i) (s i)
  let Z : ℕ → Set α := fun i ↦ ⋃ (j) (_ : p j ∧ i ≤ j), Y₂ j
  suffices ∀ i, μ (atTop.blimsup Y₁ p \ Z i) = 0 by
    rwa [ae_subset, @Filter.blimsup_eq_iInf_biSup_of_nat _ _ _ Y₂, iInf_eq_iInter, sdiff_iInter,
      measure_iUnion_null_iff]
  intro i
  set W := atTop.blimsup Y₁ p \ Z i
  by_contra contra
  obtain ⟨d, hd, hd'⟩ := exists_density_one_of_measure_ne_zero μ contra 2
  replace hd : d ∈ Filter.blimsup Y₁ atTop p := hd.1
  obtain ⟨f : ℕ → ℕ, hf⟩ := exists_forall_mem_of_hasBasis_mem_blimsup' atTop_basis hd
  simp only [forall_and] at hf
  obtain ⟨hf₀ : ∀ j, d ∈ cthickening (r₁ (f j)) (s (f j)), hf₁, hf₂ : ∀ j, j ≤ f j⟩ := hf
  have hf₃ : Tendsto f atTop atTop :=
    tendsto_atTop_atTop.mpr fun j ↦ ⟨f j, fun k hk ↦ (hf₂ j).trans (hk.trans <| hf₂ k)⟩
  replace hr : Tendsto (r₁ ∘ f) atTop (𝓝[>] 0) := hr.comp hf₃
  replace hMr : ∀ᶠ j in atTop, M * r₁ (f j) ≤ r₂ (f j) := hf₃.eventually hMr
  replace hf₀ : ∀ j, ∃ w ∈ s (f j), d ∈ closedBall w (2 * r₁ (f j)) := by
    intro j
    rcases eq_or_lt_of_le (hrp (f j)) with (hr0 | hrp')
    · specialize hf₀ j
      rw [← hr0, cthickening_zero, (hs (f j)).closure_eq] at hf₀
      exact ⟨d, hf₀, by simp [← hr0]⟩
    · simpa using mem_iUnion₂.mp (cthickening_subset_iUnion_closedBall_of_lt (s (f j))
        (by positivity) (lt_two_mul_self hrp') (hf₀ j))
  choose w hw hw' using hf₀
  let C := IsUnifLocDoublingMeasure.scalingConstantOf μ M⁻¹
  have hC : 0 < C :=
    lt_of_lt_of_le zero_lt_one (IsUnifLocDoublingMeasure.one_le_scalingConstantOf μ M⁻¹)
  suffices ∃ η < (1 : ℝ≥0), ∀ᶠ j in atTop,
      μ (W ∩ closedBall (w j) (r₁ (f j))) / μ (closedBall (w j) (r₁ (f j))) ≤ η by
    obtain ⟨η, hη, hη'⟩ := this
    replace hη' : 1 ≤ η := by
      simpa only [ENNReal.one_le_coe_iff] using
        le_of_tendsto (hd' w (fun j ↦ r₁ (f j)) hr <| Eventually.of_forall hw') hη'
    exact (lt_self_iff_false _).mp (lt_of_lt_of_le hη hη')
  refine ⟨1 - C⁻¹, tsub_lt_self zero_lt_one (inv_pos.mpr hC), ?_⟩
  replace hC : C ≠ 0 := ne_of_gt hC
  let b : ℕ → Set α := fun j ↦ closedBall (w j) (M * r₁ (f j))
  let B : ℕ → Set α := fun j ↦ closedBall (w j) (r₁ (f j))
  have h₁ : ∀ j, b j ⊆ B j := fun j ↦
    closedBall_subset_closedBall (mul_le_of_le_one_left (hrp (f j)) hM'.le)
  have h₂ : ∀ j, W ∩ B j ⊆ B j := fun j ↦ inter_subset_right
  have h₃ : ∀ᶠ j in atTop, Disjoint (b j) (W ∩ B j) := by
    apply hMr.mp
    rw [eventually_atTop]
    refine ⟨i, fun j hj hj' ↦ .inf_right (B j) <|
      .inf_right' (c := Filter.blimsup Y₁ atTop p) (?_ : Disjoint (b j) (Z i)ᶜ)⟩
    rw [disjoint_compl_right_iff_subset]
    refine (closedBall_subset_cthickening (hw j) (M * r₁ (f j))).trans
      ((cthickening_mono hj' _).trans fun a ha ↦ ?_)
    simp only [Z, mem_iUnion, exists_prop]
    exact ⟨f j, ⟨hf₁ j, hj.trans (hf₂ j)⟩, ha⟩
  have h₄ : ∀ᶠ j in atTop, μ (B j) ≤ C * μ (b j) :=
    (hr.eventually (IsUnifLocDoublingMeasure.eventually_measure_le_scaling_constant_mul'
      μ M hM)).mono fun j hj ↦ hj (w j)
  refine (h₃.and h₄).mono fun j hj₀ ↦ ?_
  change μ (W ∩ B j) / μ (B j) ≤ ↑(1 - C⁻¹)
  rcases eq_or_ne (μ (B j)) ∞ with (hB | hB)
  · simp [hB]
  apply ENNReal.div_le_of_le_mul
  rw [ENNReal.coe_sub, ENNReal.coe_one, ENNReal.sub_mul fun _ _ ↦ hB, one_mul]
  replace hB : ↑C⁻¹ * μ (B j) ≠ ∞ := by finiteness
  obtain ⟨hj₁ : Disjoint (b j) (W ∩ B j), hj₂ : μ (B j) ≤ C * μ (b j)⟩ := hj₀
  replace hj₂ : ↑C⁻¹ * μ (B j) ≤ μ (b j) := by
    rw [ENNReal.coe_inv hC, ← ENNReal.div_eq_inv_mul]
    exact ENNReal.div_le_of_le_mul' hj₂
  have hj₃ : ↑C⁻¹ * μ (B j) + μ (W ∩ B j) ≤ μ (B j) := by
    grw [hj₂]
    rw [← measure_union' hj₁ measurableSet_closedBall]
    grw [union_subset (h₁ j) (h₂ j)]
  replace hj₃ := tsub_le_tsub_right hj₃ (↑C⁻¹ * μ (B j))
  rwa [ENNReal.add_sub_cancel_left hB] at hj₃

private theorem cassels_blimsup_cthickening_ae_le_of_eventually_mul_le
    {α : Type*} [PseudoMetricSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [BorelSpace α] (μ : Measure α) [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    (p : ℕ → Prop) {s : ℕ → Set α} {M : ℝ} (hM : 0 < M) {r₁ r₂ : ℕ → ℝ}
    (hr : Tendsto r₁ atTop (𝓝[>] 0)) (hMr : ∀ᶠ i in atTop, M * r₁ i ≤ r₂ i) :
    (Filter.blimsup (fun i ↦ cthickening (r₁ i) (s i)) atTop p : Set α) ≤ᵐ[μ]
      (Filter.blimsup (fun i ↦ cthickening (r₂ i) (s i)) atTop p : Set α) := by
  let R₁ : ℕ → ℝ := fun i ↦ max 0 (r₁ i)
  let R₂ : ℕ → ℝ := fun i ↦ max 0 (r₂ i)
  have hRp : ∀ i, 0 ≤ R₁ i := fun i ↦ le_max_left 0 (r₁ i)
  replace hMr : ∀ᶠ i in atTop, M * R₁ i ≤ R₂ i := by
    refine hMr.mono fun i hi ↦ ?_
    rw [mul_max_of_nonneg _ _ hM.le, mul_zero]
    exact max_le_max (le_refl 0) hi
  simp_rw [← cthickening_max_zero (r₁ _), ← cthickening_max_zero (r₂ _)]
  rcases le_or_gt 1 M with hM' | hM'
  · refine .of_subset <| mono_blimsup' <| hMr.mono fun i hi _ ↦ cthickening_mono ?_ (s i)
    exact (le_mul_of_one_le_left (hRp i) hM').trans hi
  · simp only [← @cthickening_closure _ _ _ (s _)]
    have hs : ∀ i, IsClosed (closure (s i)) := fun i ↦ isClosed_closure
    exact cassels_blimsup_cthickening_ae_le_of_eventually_mul_le_aux μ p hs
      (tendsto_nhds_max_right hr) hRp hM hM' hMr

private theorem cassels_blimsup_cthickening_mul_ae_eq
    {α : Type*} [PseudoMetricSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [BorelSpace α] (μ : Measure α) [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    (p : ℕ → Prop) (s : ℕ → Set α) {M : ℝ} (hM : 0 < M)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) :
    (Filter.blimsup (fun i ↦ cthickening (M * r i) (s i)) atTop p : Set α) =ᵐ[μ]
      (Filter.blimsup (fun i ↦ cthickening (r i) (s i)) atTop p : Set α) := by
  have hpos : ∀ (p : ℕ → Prop) {r : ℕ → ℝ} (_ : Tendsto r atTop (𝓝[>] 0)),
      (Filter.blimsup (fun i ↦ cthickening (M * r i) (s i)) atTop p : Set α) =ᵐ[μ]
        (Filter.blimsup (fun i ↦ cthickening (r i) (s i)) atTop p : Set α) := by
    intro q r' hr'
    have hr'' : Tendsto (fun i ↦ M * r' i) atTop (𝓝[>] 0) := by
      have hmul := TendstoNhdsWithinIoi.const_mul hM hr'
      rwa [mul_zero] at hmul
    refine eventuallySubset_antisymm_iff.mpr ⟨?_, ?_⟩
    · exact cassels_blimsup_cthickening_ae_le_of_eventually_mul_le μ q (inv_pos.mpr hM) hr''
        (Eventually.of_forall fun i ↦ by rw [inv_mul_cancel_left₀ hM.ne' (r' i)])
    · exact cassels_blimsup_cthickening_ae_le_of_eventually_mul_le μ q hM hr'
        (Eventually.of_forall fun i ↦ le_refl _)
  let r' : ℕ → ℝ := fun i ↦ if 0 < r i then r i else 1 / ((i : ℝ) + 1)
  have hr' : Tendsto r' atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨Tendsto.if' hr tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun i ↦ ?_⟩
    by_cases hi : 0 < r i
    · simp [r', hi]
    · simp only [r', hi, one_div, mem_Ioi, ite_false, inv_pos]
      positivity
  have h₀ : ∀ i, p i ∧ 0 < r i → cthickening (r i) (s i) = cthickening (r' i) (s i) := by
    rintro i ⟨-, hi⟩
    simp only [r', hi, ite_true]
  have h₁ : ∀ i, p i ∧ 0 < r i →
      cthickening (M * r i) (s i) = cthickening (M * r' i) (s i) := by
    rintro i ⟨-, hi⟩
    simp only [r', hi, ite_true]
  have h₂ : ∀ i, p i ∧ r i ≤ 0 →
      cthickening (M * r i) (s i) = cthickening (r i) (s i) := by
    rintro i ⟨-, hi⟩
    have hi' : M * r i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM.le hi
    rw [cthickening_of_nonpos hi, cthickening_of_nonpos hi']
  have hp : p = fun i ↦ p i ∧ 0 < r i ∨ p i ∧ r i ≤ 0 := by
    ext i
    simp [← and_or_left, lt_or_ge 0 (r i)]
  rw [hp, blimsup_or_eq_sup, blimsup_or_eq_sup,
    blimsup_congr (Eventually.of_forall h₀), blimsup_congr (Eventually.of_forall h₁),
    blimsup_congr (Eventually.of_forall h₂)]
  exact ae_eq_set_union (hpos (fun i ↦ p i ∧ 0 < r i) hr') (by rfl)

private theorem cassels_blimsup_cthickening_ae_eq_blimsup_thickening
    {α : Type*} [PseudoMetricSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [BorelSpace α] (μ : Measure α) [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    {p : ℕ → Prop} {s : ℕ → Set α} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hr' : ∀ᶠ i in atTop, p i → 0 < r i) :
    (Filter.blimsup (fun i ↦ cthickening (r i) (s i)) atTop p : Set α) =ᵐ[μ]
      (Filter.blimsup (fun i ↦ thickening (r i) (s i)) atTop p : Set α) := by
  refine eventuallySubset_antisymm_iff.mpr ⟨?_, .of_subset ?_⟩
  · refine (cassels_blimsup_cthickening_mul_ae_eq μ p s
      (one_half_pos (α := ℝ)) r hr).superset.trans (.of_subset ?_)
    refine mono_blimsup' (hr'.mono fun i hi pi ↦
      cthickening_subset_thickening' (hi pi) ?_ (s i))
    nlinarith [hi pi]
  · exact mono_blimsup fun i _ ↦ thickening_subset_cthickening _ _

private theorem cassels_blimsup_thickening_mul_ae_eq_aux
    {α : Type*} [PseudoMetricSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [BorelSpace α] (μ : Measure α) [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    (p : ℕ → Prop) (s : ℕ → Set α) {M : ℝ} (hM : 0 < M)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (hr' : ∀ᶠ i in atTop, p i → 0 < r i) :
    (Filter.blimsup (fun i ↦ thickening (M * r i) (s i)) atTop p : Set α) =ᵐ[μ]
      (Filter.blimsup (fun i ↦ thickening (r i) (s i)) atTop p : Set α) := by
  have h₁ := cassels_blimsup_cthickening_ae_eq_blimsup_thickening (s := s) μ hr hr'
  have h₂ := cassels_blimsup_cthickening_mul_ae_eq μ p s hM r hr
  replace hr : Tendsto (fun i ↦ M * r i) atTop (𝓝 0) := by
    have hmul := hr.const_mul M
    rwa [mul_zero] at hmul
  replace hr' : ∀ᶠ i in atTop, p i → 0 < M * r i := hr'.mono fun i hi hip ↦ mul_pos hM (hi hip)
  have h₃ := cassels_blimsup_cthickening_ae_eq_blimsup_thickening (s := s) μ hr hr'
  exact h₃.symm.trans (h₂.trans h₁)

/-- **Cassels's lemma** (, , lines 467–527):
for a second-countable metric space carrying a locally finite uniformly locally doubling measure
$\mu$, any sequence of subsets $s_n \subseteq X$, predicate $p : \mathbb{N} \to \mathrm{Prop}$,
scale $M > 0$, and radii $r_n \to 0$, we have
$\limsup_{p(n)} \mathrm{Th}(M r_n, s_n) =_{\mathrm{a.e.}} \limsup_{p(n)} \mathrm{Th}(r_n, s_n)$. -/
theorem cassels_blimsup_thickening_mul_ae_eq {α : Type*} [PseudoMetricSpace α]
    [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
    (μ : Measure α) [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    (p : ℕ → Prop) (s : ℕ → Set α) {M : ℝ} (hM : 0 < M)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) :
    (Filter.blimsup (fun i ↦ thickening (M * r i) (s i)) atTop p : Set α) =ᵐ[μ]
      (Filter.blimsup (fun i ↦ thickening (r i) (s i)) atTop p : Set α) := by
  let q : ℕ → Prop := fun i ↦ p i ∧ 0 < r i
  have hq {u : ℕ → Set α} (hu : ∀ i, u i ≠ ∅ → 0 < r i) :
      Filter.blimsup u atTop p = Filter.blimsup u atTop q :=
    blimsup_congr' <| Eventually.of_forall fun i hi ↦ by simp [q, hu i hi]
  rw [hq fun i hi ↦ (thickening_nonempty_iff.1 <| nonempty_iff_ne_empty.2 hi).1,
    hq fun i hi ↦ (mul_pos_iff_of_pos_left hM).1
      (thickening_nonempty_iff.1 <| nonempty_iff_ne_empty.2 hi).1]
  exact cassels_blimsup_thickening_mul_ae_eq_aux μ q s hM r hr
    (Eventually.of_forall fun i hi ↦ hi.2)

/-- **Cassels's lemma** in its unfiltered `Filter.limsup` formulation: for a second-countable
metric space carrying a locally finite uniformly locally doubling measure $\mu$, any sequence of
subsets $s_n \subseteq \alpha$, scale $M > 0$, and radii $r_n \to 0$,
$\limsup_{n \to \infty} \mathrm{Th}(M r_n, s_n) =_{\mathrm{a.e.}}
  \limsup_{n \to \infty} \mathrm{Th}(r_n, s_n)$. -/
theorem cassels_limsup_thickening_mul_ae_eq {α : Type*} [PseudoMetricSpace α]
    [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
    (μ : Measure α) [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    (s : ℕ → Set α) {M : ℝ} (hM : 0 < M)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) :
    Filter.limsup (fun i ↦ thickening (M * r i) (s i)) atTop =ᵐ[μ]
      Filter.limsup (fun i ↦ thickening (r i) (s i)) atTop := by
  simpa only [Filter.blimsup_true] using
    cassels_blimsup_thickening_mul_ae_eq μ (fun _ ↦ True) s hM r hr

/-- Specialization of Cassels's lemma to `UnitAddCircle` ($\mathbb{S} = \mathbb{R}/\mathbb{Z}$),
used directly in the proof of Gallagher's theorem (Section 6.2). -/
theorem cassels_blimsup_thickening_mul_ae_eq_unitAddCircle
    (p : ℕ → Prop) (s : ℕ → Set UnitAddCircle) {M : ℝ} (hM : 0 < M)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) :
    (Filter.blimsup (fun i ↦ thickening (M * r i) (s i)) atTop p : Set UnitAddCircle) =ᵐ[volume]
      (Filter.blimsup (fun i ↦ thickening (r i) (s i)) atTop p : Set UnitAddCircle) :=
  cassels_blimsup_thickening_mul_ae_eq volume p s hM r hr

end Papers.arxiv_2302_00448
