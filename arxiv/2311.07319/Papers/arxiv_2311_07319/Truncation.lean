module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Foghem, "Banach-Saks Theorem for $L^1$
   revisited", arXiv:2311.07319, https://arxiv.org/abs/2311.07319. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07319.Definitions

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Function.L1Space.Dual
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Section 2: Uniform Cesàro Truncation in `L¹`

This module formalizes the truncation and `L²`-reduction theorem (Section 2,
`\label{thm:eps-uniform-cesaro}`) of Guy Foghem's *Banach-Saks Theorem for $L^1$ revisited*
(`arXiv:2311.07319`).

Given a weakly null sequence `(uₙ)` in `Lp ℝ 1 μ` and `ε > 0`, Dunford--Pettis compactness
provides a finite-measure set `X₀` outside which the `L¹`-tails are `< ε / 6`, together with an
equi-integrability threshold `δ > 0`. Truncating `uₙ` at level `m₀` inside `X₀` splits `uₙ` into
an `L¹`-small tail `vₙ` (`‖vₙ‖ < ε / 3`) and an `L²`-bounded part `uₙ - vₙ` supported on `X₀`.
Applying the Hilbert-space uniform Banach--Saks theorem in `Lp ℝ 2 μ` to `uₙ - vₙ` yields a
subsequence whose uniform Cesàro limit `w` satisfies `v_{nⱼ} ⇀ -w` weakly in `Lp ℝ 1 μ`, whence
`‖w‖ ≤ ε / 3` and the uniform `L¹` Cesàro averages along the subsequence are `< ε` for all
sufficiently large `j`.

## Main declarations

* `Papers.arxiv_2311_07319.eps_uniform_cesaro_exists`: existence of a strictly increasing
  subsequence `φ` and threshold `j₀` for which all uniform Cesàro averages of length `j ≥ j₀` have
  `L¹`-norm `< ε`.
* `Papers.arxiv_2311_07319.eps_uniform_cesaro_l1`: `limsup` formulation of the `ε`-uniform
  Cesàro bound in `Lp ℝ 1 μ`.

## Source correspondence

* Section 2, Theorem (`\label{thm:eps-uniform-cesaro}`, lines 261–341):
  `eps_uniform_cesaro_exists` and `eps_uniform_cesaro_l1`.
-/

public section

noncomputable section

universe u

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2311_07319

/-! ### Auxiliary `L¹` and `L²` Restriction, Comparison, and Weak-Limit Helpers -/

private lemma integrable_coeFn {α : Type u} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 1 μ) : Integrable (f : α → ℝ) μ :=
  memLp_one_iff_integrable.mp (Lp.memLp (μ := μ) f)

private lemma setIntegral_norm_mono_set {α : Type u} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) {S T : Set α} (hST : S ⊆ T) :
    ∫ x in S, ‖f x‖ ∂μ ≤ ∫ x in T, ‖f x‖ ∂μ :=
  setIntegral_mono_set (s := S) (t := T) hf.norm.integrableOn
    (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ fun _ hx ↦ hST hx)

private lemma setIntegral_norm_union_le {α : Type u} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) {A B : Set α} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    ∫ x in A ∪ B, ‖f x‖ ∂μ ≤ ∫ x in A, ‖f x‖ ∂μ + ∫ x in B, ‖f x‖ ∂μ := by
  rw [← union_sdiff_self (s := A) (t := B),
    setIntegral_union disjoint_sdiff_self_right (hB.diff hA)
      hf.norm.integrableOn hf.norm.integrableOn]
  linarith [setIntegral_norm_mono_set hf (sdiff_subset (s := B) (t := A))]

private lemma coeFn_finset_sum_l1 {α : Type u} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 1 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 1 μ) : α → ℝ) =ᵐ[μ] ∑ i ∈ s, (f i : α → ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (Lp.coeFn_zero ℝ 1 μ)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    simp only [hx1, Pi.add_apply, hx2, Finset.sum_apply]

private lemma coeFn_finset_sum_l2 {α : Type u} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] ∑ i ∈ s, (f i : α → ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (Lp.coeFn_zero ℝ 2 μ)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    simp only [hx1, Pi.add_apply, hx2, Finset.sum_apply]

private def zeroExtendL1CLM {α : Type u} [MeasurableSpace α] (μ : Measure α)
    {X₀ : Set α} (hX₀ : MeasurableSet X₀) :
    Lp ℝ 1 (μ.restrict X₀) →L[ℝ] Lp ℝ 1 μ :=
  LinearMap.mkContinuous
    { toFun := fun w ↦
        ((memLp_indicator_iff_restrict hX₀.nullMeasurableSet).2
          (Lp.memLp (μ := μ.restrict X₀) w)).toLp (X₀.indicator w)
      map_add' := fun w₁ w₂ ↦ by
        have hm₁ := (memLp_indicator_iff_restrict hX₀.nullMeasurableSet).2
          (Lp.memLp (μ := μ.restrict X₀) w₁)
        have hm₂ := (memLp_indicator_iff_restrict hX₀.nullMeasurableSet).2
          (Lp.memLp (μ := μ.restrict X₀) w₂)
        have hm₁₂ := (memLp_indicator_iff_restrict hX₀.nullMeasurableSet).2
          (Lp.memLp (μ := μ.restrict X₀) (w₁ + w₂))
        rw [← hm₁.toLp_add hm₂]
        refine MemLp.toLp_congr hm₁₂ (hm₁.add hm₂) ?_
        filter_upwards [(ae_restrict_iff' hX₀).1 (Lp.coeFn_add w₁ w₂)] with x hx
        by_cases hxX : x ∈ X₀
        · simp only [indicator_of_mem hxX, hx hxX, Pi.add_apply]
        · simp [hxX]
      map_smul' := fun c w ↦ by
        have hm := (memLp_indicator_iff_restrict hX₀.nullMeasurableSet).2
          (Lp.memLp (μ := μ.restrict X₀) w)
        have hmc := (memLp_indicator_iff_restrict hX₀.nullMeasurableSet).2
          (Lp.memLp (μ := μ.restrict X₀) (c • w))
        rw [RingHom.id_apply, ← hm.toLp_const_smul c]
        refine MemLp.toLp_congr hmc (hm.const_smul c) ?_
        filter_upwards [(ae_restrict_iff' hX₀).1 (Lp.coeFn_smul c w)] with x hx
        by_cases hxX : x ∈ X₀
        · simp only [indicator_of_mem hxX, hx hxX, Pi.smul_apply]
        · simp [hxX] }
    1 fun w ↦ by
      dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      have hm := (memLp_indicator_iff_restrict hX₀.nullMeasurableSet).2
        (Lp.memLp (μ := μ.restrict X₀) w)
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top w) ?_
      rw [eLpNorm_congr_ae hm.coeFn_toLp,
        eLpNorm_indicator_eq_eLpNorm_restrict hX₀.nullMeasurableSet]

private theorem zeroExtendL1CLM_coeFn {α : Type u} [MeasurableSpace α] (μ : Measure α)
    {X₀ : Set α} (hX₀ : MeasurableSet X₀) (w : Lp ℝ 1 (μ.restrict X₀)) :
    (zeroExtendL1CLM μ hX₀ w : α → ℝ) =ᵐ[μ] X₀.indicator w :=
  ((memLp_indicator_iff_restrict hX₀.nullMeasurableSet).2
    (Lp.memLp (μ := μ.restrict X₀) w)).coeFn_toLp

private def restrictL1 {α : Type u} [MeasurableSpace α] (μ : Measure α) (X₀ : Set α)
    (f : Lp ℝ 1 μ) : Lp ℝ 1 (μ.restrict X₀) :=
  ((Lp.memLp (μ := μ) f).restrict X₀).toLp f

private lemma zeroExtendL1CLM_restrictL1_of_ae_indicator {α : Type u} [MeasurableSpace α]
    (μ : Measure α) {X₀ : Set α} (hX₀ : MeasurableSet X₀) {f : Lp ℝ 1 μ}
    (hf : (f : α → ℝ) =ᵐ[μ] X₀.indicator (f : α → ℝ)) :
    zeroExtendL1CLM μ hX₀ (restrictL1 μ X₀ f) = f := by
  refine Lp.ext ?_
  filter_upwards [zeroExtendL1CLM_coeFn μ hX₀ (restrictL1 μ X₀ f),
    (ae_restrict_iff' (μ := μ) hX₀).1 ((Lp.memLp (μ := μ) f).restrict X₀).coeFn_toLp, hf]
    with x hext hr hfx
  dsimp only [restrictL1] at hext hr ⊢
  by_cases hx : x ∈ X₀
  · rw [hext, indicator_of_mem hx, hr hx]
  · rw [hext, indicator_of_notMem hx, hfx, indicator_of_notMem hx]

private lemma memLp_one_of_memLp_two_ae_indicator {α : Type u} [MeasurableSpace α]
    {μ : Measure α} {X₀ : Set α} (hX₀ : MeasurableSet X₀) (hX₀fin : μ X₀ < ⊤)
    {g : α → ℝ} (hg2 : MemLp g 2 μ) (hg_supp : g =ᵐ[μ] X₀.indicator g) :
    MemLp g 1 μ := by
  have : IsFiniteMeasure (μ.restrict X₀) := isFiniteMeasure_restrict.2 hX₀fin.ne
  have hg2_rest : MemLp g 2 (μ.restrict X₀) := hg2.restrict X₀
  have hg1_rest : MemLp g 1 (μ.restrict X₀) := hg2_rest.mono_exponent (by norm_num)
  exact ((memLp_indicator_iff_restrict hX₀.nullMeasurableSet).2 hg1_rest).ae_eq hg_supp.symm

private lemma norm_l1_le_sqrt_mul_norm_l2 {α : Type u} [MeasurableSpace α]
    {μ : Measure α} {X₀ : Set α} (hX₀ : MeasurableSet X₀) (hX₀fin : μ X₀ < ⊤)
    {f₁ : Lp ℝ 1 μ} {f₂ : Lp ℝ 2 μ}
    (h12 : (f₁ : α → ℝ) =ᵐ[μ] (f₂ : α → ℝ))
    (hsupp : (f₂ : α → ℝ) =ᵐ[μ] X₀.indicator (f₂ : α → ℝ)) :
    ‖f₁‖ ≤ Real.sqrt (μ.real X₀) * ‖f₂‖ := by
  have h1_eq : eLpNorm (f₁ : α → ℝ) 1 μ = eLpNorm (f₂ : α → ℝ) 1 (μ.restrict X₀) := by
    rw [eLpNorm_congr_ae h12, eLpNorm_congr_ae hsupp,
      eLpNorm_indicator_eq_eLpNorm_restrict hX₀.nullMeasurableSet]
  have h2_eq : eLpNorm (f₂ : α → ℝ) 2 (μ.restrict X₀) = eLpNorm (f₂ : α → ℝ) 2 μ := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hX₀.nullMeasurableSet, ← eLpNorm_congr_ae hsupp]
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := μ.restrict X₀) (f := (f₂ : α → ℝ)) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    ((Lp.aestronglyMeasurable f₂).restrict)
  simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat, Measure.restrict_apply_univ] at hcmp
  norm_num at hcmp
  rw [h2_eq] at hcmp
  rw [Lp.norm_def, Lp.norm_def, h1_eq]
  have htoReal : (eLpNorm (f₂ : α → ℝ) 1 (μ.restrict X₀)).toReal ≤
      (eLpNorm (f₂ : α → ℝ) 2 μ * μ X₀ ^ (1 / 2 : ℝ)).toReal :=
    ENNReal.toReal_mono
      (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f₂)
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hX₀fin.ne))
      hcmp
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Measure.real_def,
    ← Real.sqrt_eq_rpow, mul_comm] at htoReal
  exact htoReal

private lemma exists_strictMono_of_frequently {P : ℕ → Prop}
    (hP : ∀ N : ℕ, ∃ j ≥ N, P j) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∀ k : ℕ, P (θ k) := by
  choose next hnext_ge hnext_P using hP
  let θ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
  refine ⟨θ, strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hnext_ge _), fun k ↦ ?_⟩
  cases k with
  | zero => exact hnext_P 0
  | succ k => exact hnext_P _

private lemma tendsto_inner_zero_of_uniform_cesaro
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {y : ℕ → H} {w : H} (g : H)
    (hunif : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ m ≥ N, ∀ θ : ℕ → ℕ, StrictMono θ →
      ‖(m : ℝ)⁻¹ • (∑ k ∈ Finset.range m, y (θ k)) - w‖ < η) :
    Tendsto (fun j ↦ ⟪g, y j - w⟫_ℝ) atTop (nhds 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hfreq⟩ := hnot
  have hsplit : (∀ N : ℕ, ∃ j ≥ N, δ ≤ ⟪g, y j - w⟫_ℝ) ∨
      (∀ N : ℕ, ∃ j ≥ N, δ ≤ -⟪g, y j - w⟫_ℝ) := by
    by_contra hneither
    rw [not_or] at hneither
    push Not at hneither
    obtain ⟨⟨N₁, hN₁⟩, ⟨N₂, hN₂⟩⟩ := hneither
    obtain ⟨j, hj, hge⟩ := hfreq (max N₁ N₂)
    rw [Real.dist_eq, sub_zero] at hge
    rcases le_abs.mp hge with hpos | hneg
    · linarith [hN₁ j (le_trans (le_max_left _ _) hj)]
    · linarith [hN₂ j (le_trans (le_max_right _ _) hj)]
  have havg_eq (θ : ℕ → ℕ) (m : ℕ) (hm : 1 ≤ m) :
      ⟪g, (m : ℝ)⁻¹ • (∑ k ∈ Finset.range m, y (θ k)) - w⟫_ℝ =
        (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, ⟪g, y (θ k) - w⟫_ℝ := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiff : (m : ℝ)⁻¹ • (∑ k ∈ Finset.range m, y (θ k)) - w =
        (m : ℝ)⁻¹ • ∑ k ∈ Finset.range m, (y (θ k) - w) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
    rw [hdiff, inner_smul_right, inner_sum]
  obtain ⟨N, hN⟩ := hunif (δ / (‖g‖ + 1)) (by positivity)
  let m : ℕ := max N 1
  have hm1 : 1 ≤ m := le_max_right N 1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  rcases hsplit with hpos | hneg
  · obtain ⟨θ, hθ, hθP⟩ := exists_strictMono_of_frequently hpos
    have hlower : δ ≤ ⟪g, (m : ℝ)⁻¹ • (∑ k ∈ Finset.range m, y (θ k)) - w⟫_ℝ := by
      rw [havg_eq θ m hm1]
      calc δ = (m : ℝ)⁻¹ * ∑ _k ∈ Finset.range m, δ := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hm_pos.ne']
        _ ≤ (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, ⟪g, y (θ k) - w⟫_ℝ := by
            gcongr with k _
            exact hθP k
    have hupper : ⟪g, (m : ℝ)⁻¹ • (∑ k ∈ Finset.range m, y (θ k)) - w⟫_ℝ ≤
        ‖g‖ * ‖(m : ℝ)⁻¹ • (∑ k ∈ Finset.range m, y (θ k)) - w‖ :=
      real_inner_le_norm _ _
    have hlt : ‖g‖ * ‖(m : ℝ)⁻¹ • (∑ k ∈ Finset.range m, y (θ k)) - w‖ < δ := by
      have h1 := hN m (le_max_left N 1) θ hθ
      calc ‖g‖ * ‖(m : ℝ)⁻¹ • (∑ k ∈ Finset.range m, y (θ k)) - w‖
          ≤ ‖g‖ * (δ / (‖g‖ + 1)) := by gcongr
        _ < δ := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            linarith
    linarith
  · obtain ⟨θ, hθ, hθP⟩ := exists_strictMono_of_frequently hneg
    have hlower : δ ≤ -⟪g, (m : ℝ)⁻¹ • (∑ k ∈ Finset.range m, y (θ k)) - w⟫_ℝ := by
      rw [havg_eq θ m hm1, ← mul_neg, ← Finset.sum_neg_distrib]
      calc δ = (m : ℝ)⁻¹ * ∑ _k ∈ Finset.range m, δ := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hm_pos.ne']
        _ ≤ (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, (-⟪g, y (θ k) - w⟫_ℝ) := by
            gcongr with k _
            exact hθP k
    have hupper : -⟪g, (m : ℝ)⁻¹ • (∑ k ∈ Finset.range m, y (θ k)) - w⟫_ℝ ≤
        ‖g‖ * ‖(m : ℝ)⁻¹ • (∑ k ∈ Finset.range m, y (θ k)) - w‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hlt : ‖g‖ * ‖(m : ℝ)⁻¹ • (∑ k ∈ Finset.range m, y (θ k)) - w‖ < δ := by
      have h1 := hN m (le_max_left N 1) θ hθ
      calc ‖g‖ * ‖(m : ℝ)⁻¹ • (∑ k ∈ Finset.range m, y (θ k)) - w‖
          ≤ ‖g‖ * (δ / (‖g‖ + 1)) := by gcongr
        _ < δ := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            linarith
    linarith

/-! ### Section 2 Truncation Theorem (`\label{thm:eps-uniform-cesaro}`) -/

/-- **Uniform `ε`-Cesàro subsequence theorem in `L¹`** (Foghem, Section 2): for every weakly null
sequence `(uₙ)` in `Lp ℝ 1 μ` and every `ε > 0`, there exist a strictly increasing subsequence `φ`
and an index `j₀` such that for all `j ≥ j₀` and every strictly increasing `θ : ℕ → ℕ`, the
uniform Cesàro mean of `u (φ (θ k))` has `L¹`-norm strictly less than `ε`. -/
theorem eps_uniform_cesaro_exists {α : Type u} [MeasurableSpace α] {μ : Measure α}
    (u : ℕ → Lp ℝ 1 μ)
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (u n)) atTop
      (nhds (toWeakSpace ℝ (Lp ℝ 1 μ) 0)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : ℕ → ℕ) (j₀ : ℕ), StrictMono φ ∧
      ∀ j ≥ j₀, ∀ θ : ℕ → ℕ, StrictMono θ →
        ‖(j : ℝ)⁻¹ • ∑ k ∈ Finset.range j, u (φ (θ k))‖ < ε := by
  -- Step 1: Boundedness, uniform integrability, and tightness via Dunford--Pettis.
  have hbdd : Bornology.IsBounded (Set.range u) := hu.isBounded_range_of_toWeakSpace
  obtain ⟨r₀, hr₀⟩ := hbdd.exists_norm_le
  set r : ℝ := max r₀ 1
  have hr_pos : 0 < r := by positivity
  have hu_norm : ∀ n, ‖u n‖ ≤ r := fun n ↦ (hr₀ (u n) ⟨n, rfl⟩).trans (le_max_left _ _)
  have hcomp : IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 μ) '' Set.range u)) := by
    have hcomp_ins :
        IsCompact (insert (toWeakSpace ℝ (Lp ℝ 1 μ) 0)
          (Set.range (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (u n)))) :=
      hu.isCompact_insert_range
    refine hcomp_ins.of_isClosed_subset isClosed_closure (closure_minimal ?_ hcomp_ins.isClosed)
    rw [← Set.range_comp]
    exact Set.subset_insert _ _
  obtain ⟨_, hui, htight⟩ := (dunford_pettis u).mp hcomp
  simp only [isUniformlyIntegrable_iff, isTight_iff,
    MeasureTheory.isL1UniformIntegrable_def, MeasureTheory.isL1Tight_def] at hui htight
  -- Step 2: Choose finite-measure set `X₀` and equi-integrability threshold `δ`.
  obtain ⟨X₀, hX₀m, hX₀fin, hX₀_tail⟩ := htight (ε / 6) (by positivity)
  obtain ⟨δ, hδ_pos, hui_bound⟩ := hui (ε / 6) (by positivity)
  -- Step 3: Measurable representatives `u₀ n` and level sets `A n m` via Markov's inequality.
  let u₀ : ℕ → α → ℝ := fun n ↦ (Lp.aestronglyMeasurable (u n)).mk (u n)
  have hu₀_meas (n : ℕ) : Measurable (u₀ n) :=
    (Lp.aestronglyMeasurable (u n)).stronglyMeasurable_mk.measurable
  have hu₀_ae (n : ℕ) : (u n : α → ℝ) =ᵐ[μ] u₀ n := (Lp.aestronglyMeasurable (u n)).ae_eq_mk
  have hu₀_mem (n : ℕ) : MemLp (u₀ n) 1 μ := (Lp.memLp (u n)).ae_eq (hu₀_ae n)
  let A : ℕ → ℕ → Set α := fun n m ↦ X₀ ∩ {x | (m : ℝ) ≤ ‖u₀ n x‖}
  have hAm (n m : ℕ) : MeasurableSet (A n m) :=
    hX₀m.inter (measurableSet_le measurable_const (hu₀_meas n).norm)
  have hmarkov (n m : ℕ) (hm : 1 ≤ m) : μ (A n m) ≤ ENNReal.ofReal (r / (m : ℝ)) := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hsub : A n m ⊆ {x | ENNReal.ofReal (m : ℝ) ≤ ‖u₀ n x‖ₑ} := by
      intro x hx
      simp only [A, mem_inter_iff, mem_ofPred_eq] at hx ⊢
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hx.2
    have hmk := mul_meas_ge_le_lintegral₀ (μ := μ) (hu₀_meas n).eNorm.aemeasurable
      (ENNReal.ofReal (m : ℝ))
    have hlint : ∫⁻ x, ‖u₀ n x‖ₑ ∂μ ≤ ENNReal.ofReal r := by
      rw [← eLpNorm_one_eq_lintegral_eNorm (hu₀_meas n).aestronglyMeasurable,
        ← eLpNorm_congr_ae (hu₀_ae n), ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (u n)),
        ← Lp.norm_def]
      exact ENNReal.ofReal_le_ofReal (hu_norm n)
    have hmul : ENNReal.ofReal (m : ℝ) * μ (A n m) ≤ ENNReal.ofReal r :=
      ((mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le).trans hmk).trans hlint
    rw [ENNReal.ofReal_div_of_pos hm_pos]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hm_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt (r / δ)
  set m₀ : ℕ := max m₁ 1
  have hm₀_ge : 1 ≤ m₀ := le_max_right m₁ 1
  have hm₀_pos : (0 : ℝ) < m₀ := by exact_mod_cast hm₀_ge
  have hA_small (n : ℕ) : ∫ x in A n m₀, ‖u n x‖ ∂μ < ε / 6 := by
    have hr_div : r / (m₀ : ℝ) < δ := by
      have h1 : r / δ < (m₀ : ℝ) := lt_of_lt_of_le hm₁ (by exact_mod_cast le_max_left m₁ 1)
      rw [div_lt_iff₀ hδ_pos] at h1
      rw [div_lt_iff₀ hm₀_pos]
      linarith
    exact hui_bound (A n m₀) (hAm n m₀)
      ((hmarkov n m₀ hm₀_ge).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr hr_div)) n
  -- Step 4: Truncate `u n` into `v n` (`L¹`-small) and `u n - v n` (`L²`-bounded on `X₀`).
  let B : ℕ → Set α := fun n ↦ A n m₀ ∪ X₀ᶜ
  have hBm (n : ℕ) : MeasurableSet (B n) := (hAm n m₀).union hX₀m.compl
  have hv_mem (n : ℕ) : MemLp ((B n).indicator (u₀ n)) 1 μ :=
    (hu₀_mem n).indicator (hBm n).nullMeasurableSet
  let v : ℕ → Lp ℝ 1 μ := fun n ↦ (hv_mem n).toLp ((B n).indicator (u₀ n))
  have hv_norm (n : ℕ) : ‖v n‖ < ε / 3 := by
    have hnorm_eq : ‖v n‖ = ∫ x in B n, ‖u n x‖ ∂μ := by
      rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (v n)),
        ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable (v n))]
      have h1 : ∫ x, ‖(v n : α → ℝ) x‖ ∂μ = ∫ x, ‖(B n).indicator (u₀ n) x‖ ∂μ :=
        integral_congr_ae ((hv_mem n).coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
      have h2 : ∫ x, ‖(B n).indicator (u₀ n) x‖ ∂μ = ∫ x in B n, ‖u₀ n x‖ ∂μ := by
        simp_rw [norm_indicator_eq_indicator_norm]
        exact integral_indicator (hBm n)
      have h3 : ∫ x in B n, ‖u₀ n x‖ ∂μ = ∫ x in B n, ‖u n x‖ ∂μ :=
        integral_congr_ae (ae_restrict_of_ae ((hu₀_ae n).symm.mono fun x hx ↦ by
          dsimp only; rw [hx]))
      rw [h1, h2, h3]
    rw [hnorm_eq]
    calc ∫ x in A n m₀ ∪ X₀ᶜ, ‖u n x‖ ∂μ
        ≤ ∫ x in A n m₀, ‖u n x‖ ∂μ + ∫ x in X₀ᶜ, ‖u n x‖ ∂μ :=
          setIntegral_norm_union_le (integrable_coeFn (u n)) (hAm n m₀) hX₀m.compl
      _ < ε / 6 + ε / 6 := add_lt_add (hA_small n) (hX₀_tail n)
      _ = ε / 3 := by ring
  let f₂ : ℕ → α → ℝ := fun n ↦ (X₀ \ A n m₀).indicator (u₀ n)
  have huv_ae (n : ℕ) : (⇑(u n - v n) : α → ℝ) =ᵐ[μ] f₂ n := by
    filter_upwards [Lp.coeFn_sub (u n) (v n), hu₀_ae n, (hv_mem n).coeFn_toLp]
      with x hsub hu0 hv0
    simp only [Pi.sub_apply] at hsub
    dsimp only [f₂]
    rw [hsub, hv0]
    by_cases hxB : x ∈ B n
    · have hnot : x ∉ X₀ \ A n m₀ := by
        simp only [B, mem_union, mem_compl_iff, Set.mem_sdiff] at hxB ⊢
        tauto
      rw [indicator_of_mem hxB, hu0, sub_self, indicator_of_notMem hnot]
    · have hmem : x ∈ X₀ \ A n m₀ := by
        simp only [B, mem_union, mem_compl_iff, not_or, not_not, Set.mem_sdiff] at hxB ⊢
        exact ⟨hxB.2, hxB.1⟩
      rw [indicator_of_notMem hxB, sub_zero, indicator_of_mem hmem, hu0]
  have hf₂_mem2 (n : ℕ) : MemLp (f₂ n) 2 μ := by
    rw [memLp_indicator_iff_restrict (hX₀m.diff (hAm n m₀)).nullMeasurableSet]
    have : IsFiniteMeasure (μ.restrict (X₀ \ A n m₀)) :=
      isFiniteMeasure_restrict.2 ((measure_mono sdiff_subset).trans_lt hX₀fin).ne
    refine MemLp.of_bound (hu₀_meas n).aestronglyMeasurable (m₀ : ℝ) ?_
    filter_upwards [ae_restrict_mem (hX₀m.diff (hAm n m₀))] with x hx
    have hnotA : x ∉ A n m₀ := hx.2
    simp only [A, mem_inter_iff, hx.1, true_and, mem_ofPred_eq, not_le] at hnotA
    exact hnotA.le
  let w₂Seq : ℕ → Lp ℝ 2 μ := fun n ↦ (hf₂_mem2 n).toLp (f₂ n)
  have huv_w₂Seq (n : ℕ) : (⇑(u n - v n) : α → ℝ) =ᵐ[μ] (w₂Seq n : α → ℝ) :=
    (huv_ae n).trans (hf₂_mem2 n).coeFn_toLp.symm
  have hw₂Seq_bound (n : ℕ) : ‖w₂Seq n‖ ≤ Real.sqrt (μ.real X₀) * (m₀ : ℝ) := by
    rw [Lp.norm_def, eLpNorm_congr_ae (hf₂_mem2 n).coeFn_toLp,
      eLpNorm_indicator_eq_eLpNorm_restrict (hX₀m.diff (hAm n m₀)).nullMeasurableSet]
    have hae_b : ∀ᵐ x ∂μ.restrict (X₀ \ A n m₀), ‖u₀ n x‖ ≤ (m₀ : ℝ) := by
      filter_upwards [ae_restrict_mem (hX₀m.diff (hAm n m₀))] with x hx
      have hnotA : x ∉ A n m₀ := hx.2
      simp only [A, mem_inter_iff, hx.1, true_and, mem_ofPred_eq, not_le] at hnotA
      exact hnotA.le
    have hcmp := eLpNorm_le_of_ae_bound (p := 2) (hu₀_meas n).aestronglyMeasurable hae_b
    simp only [ENNReal.toReal_ofNat, Measure.restrict_apply_univ] at hcmp
    have hsub_le : μ (X₀ \ A n m₀) ^ (2 : ℝ)⁻¹ * ENNReal.ofReal (m₀ : ℝ) ≤
        μ X₀ ^ (2 : ℝ)⁻¹ * ENNReal.ofReal (m₀ : ℝ) :=
      mul_le_mul_of_nonneg_right
        (ENNReal.rpow_le_rpow (measure_mono sdiff_subset) (by positivity)) bot_le
    have htoReal : (eLpNorm (u₀ n) 2 (μ.restrict (X₀ \ A n m₀))).toReal ≤
        (μ X₀ ^ (2 : ℝ)⁻¹ * ENNReal.ofReal (m₀ : ℝ)).toReal :=
      ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hX₀fin.ne)
          ENNReal.ofReal_ne_top)
        (hcmp.trans hsub_le)
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hm₀_pos.le,
      ← Measure.real_def] at htoReal
    norm_num at htoReal
    rw [← Real.sqrt_eq_rpow] at htoReal
    exact htoReal
  -- Step 5: Apply the Hilbert-space uniform Banach--Saks theorem to `w₂Seq` in `Lp ℝ 2 μ`.
  have hw₂_bdd : Bornology.IsBounded (Set.range w₂Seq) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (μ.real X₀) * (m₀ : ℝ), ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hw₂Seq_bound n
  obtain ⟨φ, w₂, hφ, hw₂_unif⟩ :=
    (NormedSpace.hasUniformBanachSaksProperty_iff_forall_strictMono (Lp ℝ 2 μ)).mp
      ((hasUniformBanachSaks_iff _).mp hilbert_uniform_banach_saks) w₂Seq hw₂_bdd
  -- Step 6: Show `w₂` vanishes a.e. outside `X₀`, lift to `w : Lp ℝ 1 μ`, and transfer to `L¹`.
  have hw₂_supp : (w₂ : α → ℝ) =ᵐ[μ] X₀.indicator (w₂ : α → ℝ) := by
    let R_compl : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.restrict X₀ᶜ) :=
      LpToLpRestrictCLM α ℝ ℝ μ 2 X₀ᶜ
    have hzero_term (n : ℕ) : R_compl (w₂Seq n) = 0 := by
      refine Lp.ext ?_
      have hae_f2 : ∀ᵐ x ∂μ.restrict X₀ᶜ, (w₂Seq n : α → ℝ) x = f₂ n x :=
        ae_restrict_of_ae (hf₂_mem2 n).coeFn_toLp
      filter_upwards [LpToLpRestrictCLM_coeFn (X := α) (F := ℝ) (𝕜 := ℝ) X₀ᶜ (w₂Seq n),
        hae_f2, ae_restrict_mem hX₀m.compl, Lp.coeFn_zero ℝ 2 (μ.restrict X₀ᶜ)]
        with x hr hf2 hx_compl hz0
      rw [hr, hf2, hz0]
      exact indicator_of_notMem (fun hx_diff : x ∈ X₀ \ A n m₀ ↦ hx_compl hx_diff.1) _
    have hces_lim : Tendsto (fun j : ℕ ↦ (j : ℝ)⁻¹ • ∑ k ∈ Finset.range j, w₂Seq (φ k))
        atTop (nhds w₂) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N, hN⟩ := hw₂_unif η hη
      exact ⟨N, fun j hj ↦ by simpa [dist_eq_norm] using hN j hj id strictMono_id⟩
    have hR_lim : Tendsto (fun j : ℕ ↦ R_compl ((j : ℝ)⁻¹ • ∑ k ∈ Finset.range j, w₂Seq (φ k)))
        atTop (nhds (R_compl w₂)) :=
      (R_compl.continuous.tendsto w₂).comp hces_lim
    have hR_zero : (fun j : ℕ ↦ R_compl ((j : ℝ)⁻¹ • ∑ k ∈ Finset.range j, w₂Seq (φ k))) =
        fun _ ↦ 0 := funext fun j ↦ by
      simp [map_smul, map_sum, hzero_term]
    rw [hR_zero] at hR_lim
    have hRw₂ : R_compl w₂ = 0 := tendsto_nhds_unique hR_lim tendsto_const_nhds
    have hae_compl : ∀ᵐ x ∂μ, x ∈ X₀ᶜ → (w₂ : α → ℝ) x = 0 := by
      rw [← ae_restrict_iff' hX₀m.compl]
      have h1 := LpToLpRestrictCLM_coeFn (X := α) (F := ℝ) (𝕜 := ℝ) X₀ᶜ w₂
      have h2 := Lp.coeFn_zero ℝ 2 (μ.restrict X₀ᶜ)
      filter_upwards [h1, h2] with x hx1 hx2
      have h0 : (R_compl w₂ : α → ℝ) x = (0 : Lp ℝ 2 (μ.restrict X₀ᶜ)) x := by rw [hRw₂]
      rw [hx1, hx2] at h0
      exact h0
    filter_upwards [hae_compl] with x hx
    by_cases hxX : x ∈ X₀
    · rw [indicator_of_mem hxX]
    · rw [indicator_of_notMem hxX, hx hxX]
  have hw_mem1 : MemLp (w₂ : α → ℝ) 1 μ :=
    memLp_one_of_memLp_two_ae_indicator hX₀m hX₀fin (Lp.memLp w₂) hw₂_supp
  let w : Lp ℝ 1 μ := hw_mem1.toLp (w₂ : α → ℝ)
  have hw_ae : (w : α → ℝ) =ᵐ[μ] (w₂ : α → ℝ) := hw_mem1.coeFn_toLp
  have hw_supp : (w : α → ℝ) =ᵐ[μ] X₀.indicator (w : α → ℝ) := by
    filter_upwards [hw_ae, hw₂_supp] with x hx1 hx2
    rw [hx1, hx2]
    by_cases hxX : x ∈ X₀
    · simp [hxX, hx1]
    · simp [hxX]
  obtain ⟨j₀, hj₀_l2⟩ := hw₂_unif ((ε / 3) / (Real.sqrt (μ.real X₀) + 1)) (by positivity)
  have hj₀_l1 : ∀ j ≥ j₀, ∀ θ : ℕ → ℕ, StrictMono θ →
      ‖(j : ℝ)⁻¹ • (∑ k ∈ Finset.range j, (u (φ (θ k)) - v (φ (θ k)))) - w‖ ≤ ε / 3 := by
    intro j hj θ hθ
    let avg₁ : Lp ℝ 1 μ := (j : ℝ)⁻¹ • (∑ k ∈ Finset.range j, (u (φ (θ k)) - v (φ (θ k)))) - w
    let avg₂ : Lp ℝ 2 μ := (j : ℝ)⁻¹ • (∑ k ∈ Finset.range j, w₂Seq (φ (θ k))) - w₂
    have h12_all : ∀ᵐ x ∂μ, ∀ k ∈ Finset.range j,
        (⇑(u (φ (θ k)) - v (φ (θ k))) : α → ℝ) x = (w₂Seq (φ (θ k)) : α → ℝ) x :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ huv_w₂Seq (φ (θ k))
    have h12 : (avg₁ : α → ℝ) =ᵐ[μ] (avg₂ : α → ℝ) := by
      filter_upwards [Lp.coeFn_sub
          ((j : ℝ)⁻¹ • ∑ k ∈ Finset.range j, (u (φ (θ k)) - v (φ (θ k)))) w,
        Lp.coeFn_smul ((j : ℝ)⁻¹) (∑ k ∈ Finset.range j, (u (φ (θ k)) - v (φ (θ k)))),
        coeFn_finset_sum_l1 (Finset.range j) (fun k ↦ u (φ (θ k)) - v (φ (θ k))),
        Lp.coeFn_sub ((j : ℝ)⁻¹ • ∑ k ∈ Finset.range j, w₂Seq (φ (θ k))) w₂,
        Lp.coeFn_smul ((j : ℝ)⁻¹) (∑ k ∈ Finset.range j, w₂Seq (φ (θ k))),
        coeFn_finset_sum_l2 (Finset.range j) (fun k ↦ w₂Seq (φ (θ k))),
        hw_ae, h12_all] with x h1 h2 h3 h4 h5 h6 h7 h8
      dsimp only [avg₁, avg₂]
      simp only [h1, h2, h3, h4, h5, h6, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply, h7]
      congr 2
      exact Finset.sum_congr rfl fun k hk ↦ h8 k hk
    have hsupp_all : ∀ᵐ x ∂μ, ∀ k ∈ Finset.range j,
        (w₂Seq (φ (θ k)) : α → ℝ) x = f₂ (φ (θ k)) x :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ (hf₂_mem2 (φ (θ k))).coeFn_toLp
    have havg₂_supp : (avg₂ : α → ℝ) =ᵐ[μ] X₀.indicator (avg₂ : α → ℝ) := by
      filter_upwards [Lp.coeFn_sub ((j : ℝ)⁻¹ • ∑ k ∈ Finset.range j, w₂Seq (φ (θ k))) w₂,
        Lp.coeFn_smul ((j : ℝ)⁻¹) (∑ k ∈ Finset.range j, w₂Seq (φ (θ k))),
        coeFn_finset_sum_l2 (Finset.range j) (fun k ↦ w₂Seq (φ (θ k))),
        hw₂_supp, hsupp_all] with x h1 h2 h3 h4 h5
      by_cases hxX : x ∈ X₀
      · rw [indicator_of_mem hxX]
      · rw [indicator_of_notMem hxX]
        dsimp only [avg₂]
        simp only [h1, h2, h3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        have hw₂x : (w₂ : α → ℝ) x = 0 := by rw [h4, indicator_of_notMem hxX]
        have hsumx : ∑ k ∈ Finset.range j, (w₂Seq (φ (θ k)) : α → ℝ) x = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [h5 k hk]
          exact indicator_of_notMem (fun hx_diff : x ∈ X₀ \ A (φ (θ k)) m₀ ↦ hxX hx_diff.1) _
        rw [hw₂x, hsumx, mul_zero, sub_zero]
    have hbound := (norm_l1_le_sqrt_mul_norm_l2 hX₀m hX₀fin h12 havg₂_supp).trans
      (mul_le_mul_of_nonneg_left (hj₀_l2 j hj θ hθ).le (Real.sqrt_nonneg _))
    have hsqrt_le : Real.sqrt (μ.real X₀) * ((ε / 3) / (Real.sqrt (μ.real X₀) + 1)) ≤ ε / 3 := by
      have hs : 0 ≤ Real.sqrt (μ.real X₀) := Real.sqrt_nonneg _
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    exact hbound.trans hsqrt_le
  -- Step 7: Show `v (φ j) ⇀ -w` weakly in `Lp ℝ 1 μ`, so `‖w‖ ≤ ε / 3`.
  have hw_norm : ‖w‖ ≤ ε / 3 := by
    obtain ⟨Λ, hΛ_norm, hΛ_apply⟩ := exists_dual_vector'' (𝕜 := ℝ) (-w)
    let d : ℕ → Lp ℝ 1 μ := fun j ↦ u (φ j) - v (φ j) - w
    have hd_supp (j : ℕ) : (d j : α → ℝ) =ᵐ[μ] X₀.indicator (d j : α → ℝ) := by
      filter_upwards [Lp.coeFn_sub (u (φ j) - v (φ j)) w, huv_ae (φ j), hw_supp]
        with x hsub huv hwx
      by_cases hxX : x ∈ X₀
      · rw [indicator_of_mem hxX]
      · rw [indicator_of_notMem hxX]
        dsimp only [d]
        simp only [hsub, Pi.sub_apply, huv]
        change (X₀ \ A (φ j) m₀).indicator (u₀ (φ j)) x - (w : α → ℝ) x = 0
        rw [indicator_of_notMem (fun hx_diff : x ∈ X₀ \ A (φ j) m₀ ↦ hxX hx_diff.1),
          hwx, indicator_of_notMem hxX, sub_zero]
    have hd_l2 (j : ℕ) : (d j : α → ℝ) =ᵐ[μ] (⇑(w₂Seq (φ j) - w₂) : α → ℝ) := by
      filter_upwards [Lp.coeFn_sub (u (φ j) - v (φ j)) w, huv_w₂Seq (φ j), hw_ae,
        Lp.coeFn_sub (w₂Seq (φ j)) w₂] with x h1 h2 h3 h4
      dsimp only [d]
      simp only [h1, h4, Pi.sub_apply, h2, h3]
    have : IsFiniteMeasure (μ.restrict X₀) := isFiniteMeasure_restrict.2 hX₀fin.ne
    obtain ⟨g, hg⟩ := MeasureTheory.Lp.exists_toDual_eq (Λ.comp (zeroExtendL1CLM μ hX₀m))
    have hg₂_mem : MemLp (X₀.indicator (g : α → ℝ)) 2 μ :=
      (memLp_indicator_iff_restrict hX₀m.nullMeasurableSet).2
        ((Lp.memLp (μ := μ.restrict X₀) g).mono_exponent le_top)
    let g₂ : Lp ℝ 2 μ := hg₂_mem.toLp (X₀.indicator (g : α → ℝ))
    have hΛ_eq_inner (j : ℕ) : Λ (d j) = ⟪g₂, w₂Seq (φ j) - w₂⟫_ℝ := by
      have h1 : Λ (d j) = Λ (zeroExtendL1CLM μ hX₀m (restrictL1 μ X₀ (d j))) := by
        rw [zeroExtendL1CLM_restrictL1_of_ae_indicator μ hX₀m (hd_supp j)]
      have h2 : Λ (zeroExtendL1CLM μ hX₀m (restrictL1 μ X₀ (d j))) =
          (MeasureTheory.Lp.toDual ℝ (μ.restrict X₀) ∞ 1 g) (restrictL1 μ X₀ (d j)) := by
        rw [hg]; rfl
      have h3 : (MeasureTheory.Lp.toDual ℝ (μ.restrict X₀) ∞ 1 g) (restrictL1 μ X₀ (d j)) =
          ∫ x in X₀, g x * d j x ∂μ := by
        rw [MeasureTheory.Lp.toDual_apply]
        dsimp only [restrictL1]
        exact integral_congr_ae (((Lp.memLp (μ := μ) (d j)).restrict X₀).coeFn_toLp.mono
          fun x hx ↦ by dsimp only; rw [hx])
      have h4 : ⟪g₂, w₂Seq (φ j) - w₂⟫_ℝ = ∫ x in X₀, g x * d j x ∂μ := by
        rw [MeasureTheory.L2.inner_def, ← integral_indicator hX₀m]
        refine integral_congr_ae ?_
        filter_upwards [hg₂_mem.coeFn_toLp, hd_l2 j] with x hgx hdx
        dsimp only [g₂]
        rw [RCLike.inner_apply, conj_trivial, hgx, ← hdx]
        by_cases hxX : x ∈ X₀
        · simp [hxX, mul_comm]
        · simp [hxX]
      rw [h1, h2, h3, h4]
    have hd_lim : Tendsto (fun j ↦ Λ (d j)) atTop (nhds 0) := by
      simp_rw [hΛ_eq_inner]
      exact tendsto_inner_zero_of_uniform_cesaro g₂ hw₂_unif
    have hu_lim : Tendsto (fun j ↦ Λ (u (φ j))) atTop (nhds 0) := by
      simpa [Function.comp_def] using
        ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu Λ).comp hφ.tendsto_atTop)
    have hv_lim : Tendsto (fun j ↦ Λ (v (φ j))) atTop (nhds (-Λ w)) := by
      have hid : ∀ j, Λ (v (φ j)) = Λ (u (φ j)) - Λ (d j) + (-Λ w) := fun j ↦ by
        dsimp only [d]
        simp only [map_sub]
        ring
      simp_rw [hid]
      simpa using (hu_lim.sub hd_lim).add_const (-Λ w)
    have hv_le (j : ℕ) : Λ (v (φ j)) ≤ ε / 3 := by
      calc Λ (v (φ j)) ≤ ‖Λ (v (φ j))‖ := Real.le_norm_self _
        _ ≤ ‖Λ‖ * ‖v (φ j)‖ := Λ.le_opNorm _
        _ ≤ 1 * (ε / 3) :=
            mul_le_mul hΛ_norm (hv_norm (φ j)).le (norm_nonneg _) zero_le_one
        _ = ε / 3 := one_mul _
    have hΛw_le : -Λ w ≤ ε / 3 := le_of_tendsto' hv_lim hv_le
    have hΛ_eq : -Λ w = ‖w‖ := by
      rw [← map_neg]
      simpa using hΛ_apply
    linarith
  -- Step 8: Combine the three estimates to obtain the uniform `L¹` Cesàro bound `< ε`.
  refine ⟨φ, j₀, hφ, fun j hj θ hθ ↦ ?_⟩
  have hdecomp : (j : ℝ)⁻¹ • ∑ k ∈ Finset.range j, u (φ (θ k)) =
      ((j : ℝ)⁻¹ • (∑ k ∈ Finset.range j, (u (φ (θ k)) - v (φ (θ k)))) - w) +
        ((j : ℝ)⁻¹ • ∑ k ∈ Finset.range j, v (φ (θ k))) + w := by
    simp only [Finset.sum_sub_distrib, smul_sub]
    abel
  have hv_avg_lt : ‖(j : ℝ)⁻¹ • ∑ k ∈ Finset.range j, v (φ (θ k))‖ < ε / 3 := by
    by_cases hj0 : j = 0
    · subst hj0; simp [hε]
    · have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)
      have hne : (Finset.range j).Nonempty := Finset.nonempty_range_iff.mpr hj0
      rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
      calc (j : ℝ)⁻¹ * ‖∑ k ∈ Finset.range j, v (φ (θ k))‖
          ≤ (j : ℝ)⁻¹ * ∑ k ∈ Finset.range j, ‖v (φ (θ k))‖ := by
            gcongr; exact norm_sum_le _ _
        _ < (j : ℝ)⁻¹ * ∑ _k ∈ Finset.range j, (ε / 3) := by
            gcongr with k _
            exact hv_norm (φ (θ k))
        _ = ε / 3 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hj_pos.ne']
  rw [hdecomp]
  calc ‖((j : ℝ)⁻¹ • (∑ k ∈ Finset.range j, (u (φ (θ k)) - v (φ (θ k)))) - w) +
          ((j : ℝ)⁻¹ • ∑ k ∈ Finset.range j, v (φ (θ k))) + w‖
      ≤ ‖((j : ℝ)⁻¹ • (∑ k ∈ Finset.range j, (u (φ (θ k)) - v (φ (θ k)))) - w) +
          ((j : ℝ)⁻¹ • ∑ k ∈ Finset.range j, v (φ (θ k)))‖ + ‖w‖ := norm_add_le _ _
    _ ≤ ‖(j : ℝ)⁻¹ • (∑ k ∈ Finset.range j, (u (φ (θ k)) - v (φ (θ k)))) - w‖ +
          ‖(j : ℝ)⁻¹ • ∑ k ∈ Finset.range j, v (φ (θ k))‖ + ‖w‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith [hj₀_l1 j hj θ hθ]
    _ = ε := by ring

/-- **Theorem 2.3 (`\label{thm:eps-uniform-cesaro}`)**: for every weakly null sequence `(uₙ)` in
`Lp ℝ 1 μ` and every `ε > 0`, there is a strictly increasing subsequence `(φ j)` whose `limsup`
of uniform `L¹` Cesàro averages is at most `ε`. -/
theorem eps_uniform_cesaro_l1 {α : Type u} [MeasurableSpace α] {μ : Measure α}
    (u : ℕ → Lp ℝ 1 μ)
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (u n)) atTop
      (nhds (toWeakSpace ℝ (Lp ℝ 1 μ) 0)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Filter.limsup (fun j : ℕ ↦
        sSup { ‖(j : ℝ)⁻¹ • ∑ k ∈ Finset.range j, u (φ (θ k))‖ |
          (θ : ℕ → ℕ) (_ : StrictMono θ) }) atTop ≤ ε := by
  obtain ⟨φ, j₀, hφ, hbound⟩ := eps_uniform_cesaro_exists u hu hε
  refine ⟨φ, hφ, ?_⟩
  let S (j : ℕ) : Set ℝ :=
    { ‖(j : ℝ)⁻¹ • ∑ k ∈ Finset.range j, u (φ (θ k))‖ | (θ : ℕ → ℕ) (_ : StrictMono θ) }
  have hSne (j : ℕ) : (S j).Nonempty := ⟨_, ⟨id, strictMono_id, rfl⟩⟩
  have hSnonneg (j : ℕ) : 0 ≤ sSup (S j) :=
    Real.sSup_nonneg (by rintro _ ⟨θ, _, rfl⟩; exact norm_nonneg _)
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun j ↦ sSup (S j)) :=
    Filter.isCoboundedUnder_le_of_le atTop (x := 0) fun j ↦ hSnonneg j
  refine Filter.limsup_le_of_le hcobdd ?_
  rw [Filter.eventually_atTop]
  refine ⟨j₀, fun j hj ↦ csSup_le (hSne j) ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  exact (hbound j hj θ hθ).le

end Papers.arxiv_2311_07319
