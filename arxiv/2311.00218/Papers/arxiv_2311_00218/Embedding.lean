module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingding Li, Chao Zhang, "On the solutions
   of nonlocal 1-Laplacian equation with $L^1$-data", arXiv:2311.00218v1,
   https://arxiv.org/abs/2311.00218, DOI: https://doi.org/10.3934/dcds.2023148. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.GagliardoWsp

import Papers.arxiv_2311_00218.Defs
import PaperLib.Analysis.Sobolev.FractionalEmbedding
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Fractional Sobolev Embeddings and Reversed-Inclusion Counterexamples

Fractional Sobolev embeddings and reversed-inclusion counterexamples for Dingding Li and Chao
Zhang, *On the solutions of nonlocal 1-Laplacian equation with `L¹`-data* (`arXiv:2311.00218v1`,
Section 3 Lemma 3.1 and Remark 3.2), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_00218.lem_3_1_memWspZero_one_Icc`, `lem_3_1_memWspZero_one`: uniform
  embedding `W_0^{s,p}(Ω) ↪ W_0^{s',1}(Ω)` for `0 < s' < s < 1` and `p ∈ [1, 2]` (resp.
  `1 < p < 2`).
* `Papers.arxiv_2311_00218.rem_3_1_not_continuous_wsp`: scaling disproof of continuous embedding
  `W_0^{s',1}(B₁(0)) ↪ W_0^{s,p}(B₁(0))` for `1 < p` and `0 < s' < s < 1`.
* `Papers.arxiv_2311_00218.rem_3_1_not_subset_wsp`: witness in
  `W_0^{s',1}(B₁(0)) \ W_0^{s,p}(B₁(0))` for `1 < p` and `0 < s' < s < 1`.

## Source correspondence & notes

* `main.tex`: Section 3, Lemma 3.1 (lines 344–413) and
  Remark 3.2 (lines 415–421), whose reversed inclusion claim fails on `B₁(0)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_00218

open Bornology Filter Function MeasureTheory Metric Module Set TauCeti
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Uniform Embedding `W_0^{s,p}(Ω) ↪ W_0^{s',1}(Ω)` -/

section UniformEmbedding

private lemma mul_le_rpow_add {a b p : ℝ} (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hp : 1 ≤ p) : a * b ≤ a ^ p + b := by
  rcases le_total a 1 with ha1 | ha1
  · exact (mul_le_of_le_one_left hb0 ha1).trans (le_add_of_nonneg_left (Real.rpow_nonneg ha p))
  · exact (mul_le_of_le_one_right ha hb1).trans
      ((Real.self_le_rpow_of_one_le ha1 hp).trans (le_add_of_nonneg_right hb0))

private lemma le_one_add_rpow {t p : ℝ} (ht : 0 ≤ t) (hp : 1 ≤ p) : t ≤ 1 + t ^ p := by
  simpa [add_comm] using mul_le_rpow_add ht zero_le_one le_rfl hp

private lemma enorm_div_rpow_le_of_dist_le_one {E : Type*} [NormedAddCommGroup E]
    {N : ℕ} {p s s' : ℝ} (hp : 1 ≤ p) (hs's : s' < s) (u : E → ℝ) {x y : E}
    (hxy : ‖x - y‖ ≤ 1) :
    ‖u x - u y‖ₑ / ‖x - y‖ₑ ^ ((N : ℝ) + s') ≤
      ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ ((N : ℝ) + p * s) + ‖x - y‖ₑ ^ ((s - s') - (N : ℝ)) := by
  by_cases hxy0 : x = y; · subst hxy0; simp
  have hd0 : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy0)
  have hreal := mul_le_rpow_add (div_nonneg (abs_nonneg (u x - u y)) (Real.rpow_nonneg hd0.le s))
    (Real.rpow_nonneg hd0.le (s - s')) (Real.rpow_le_one hd0.le hxy (sub_pos.mpr hs's).le) hp
  rw [show |u x - u y| / ‖x - y‖ ^ s * ‖x - y‖ ^ (s - s') = |u x - u y| / ‖x - y‖ ^ s' by
      rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hd0.le, ← Real.rpow_add hd0,
        show -s + (s - s') = -s' by ring, Real.rpow_neg hd0.le, ← div_eq_mul_inv],
    Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hd0.le s), ← Real.rpow_mul hd0.le,
    mul_comm s p] at hreal
  have hdiv := div_le_div_of_nonneg_right hreal (Real.rpow_nonneg hd0.le (N : ℝ))
  rw [div_div, add_div, div_div, ← Real.rpow_add hd0, ← Real.rpow_add hd0, add_comm s' (N : ℝ),
    add_comm (p * s) (N : ℝ), ← Real.rpow_sub hd0] at hdiv
  simpa only [ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hd0 _),
    ← ENNReal.ofReal_rpow_of_pos hd0, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
      (zero_lt_one.trans_le hp).le, ← Real.eNorm_eq_ofReal_abs, ofReal_norm] using
    (ENNReal.ofReal_le_ofReal hdiv).trans ENNReal.ofReal_add_le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma lintegral_compl_closedBall_enorm_rpow_lt_top [Nontrivial E] {α R : ℝ}
    (hα : 0 < α) (hR : 0 < R) :
    ∫⁻ v in (closedBall (0 : E) R)ᶜ, ‖v‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + α)) ∂volume < ⊤ := by
  have hint := (integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume) hR).mpr
    (by linarith : -((Module.finrank ℝ E : ℝ) + α) < -(Module.finrank ℝ E : ℝ))
  refine (lintegral_congr_ae ?_).trans_lt (by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_lt_top)
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with v hv
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos
    (hR.trans (by simpa [mem_closedBall_zero_iff] using hv))]

private lemma lintegral_prod_slice {S : Set (E × E)} {T : Set E} (hT : MeasurableSet T)
    {f : E × E → ℝ≥0∞} {g : E → ℝ≥0∞} {x : E} (hslice : ∀ y, (x, y) ∈ S ↔ y ∈ T)
    (hfg : ∀ y ∈ T, f (x, y) = g y) :
    ∫⁻ y : E, S.indicator f (x, y) ∂volume = ∫⁻ y in T, g y ∂volume := by
  rw [← lintegral_indicator hT]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ T
  · rw [indicator_of_mem ((hslice y).mpr hy), indicator_of_mem hy, hfg y hy]
  · rw [indicator_of_notMem (mt (hslice y).mp hy), indicator_of_notMem hy]

private lemma gagliardoEnergy_one_le_split [Nontrivial E] {Ω : Set E} (hΩ : MeasurableSet Ω)
    {p s s' : ℝ} (hp : 1 ≤ p) (hs' : 0 < s') (hs's : s' < s) {v : E → ℝ} (hv_m : Measurable v)
    (hv_compl : ∀ x ∈ Ωᶜ, v x = 0) :
    gagliardoEnergy 1 s' Set.univ v ≤ gagliardoEnergy p s Set.univ v + volume (interactionNbr Ω) *
        ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) / (s - s')) +
      2 * (∫⁻ w in (closedBall (0 : E) (1 / 2))ᶜ,
          ‖w‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + s')) ∂volume) * ∫⁻ x in Ω, ‖v x‖ₑ ∂volume := by
  set N : ℕ := Module.finrank ℝ E
  let A_near : Set (E × E) := {z | z.1 ∈ interactionNbr Ω ∧ ‖z.1 - z.2‖ ≤ 1}
  let A_x : Set (E × E) := {z | z.1 ∈ Ω ∧ 1 / 2 < ‖z.1 - z.2‖}
  let A_y : Set (E × E) := {z | z.2 ∈ Ω ∧ 1 / 2 < ‖z.1 - z.2‖}
  have hm_near : MeasurableSet A_near := (measurable_fst (measurableSet_interactionNbr Ω)).inter
    (measurableSet_le (continuous_fst.sub continuous_snd).norm.measurable measurable_const)
  have hm_x : MeasurableSet A_x := (measurable_fst hΩ).inter
    (measurableSet_lt measurable_const (continuous_fst.sub continuous_snd).norm.measurable)
  have hm_y : MeasurableSet A_y := (measurable_snd hΩ).inter
    (measurableSet_lt measurable_const (continuous_fst.sub continuous_snd).norm.measurable)
  let T₁ : E × E → ℝ≥0∞ := fun z ↦ ‖v z.1 - v z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + p * s)
  let T₂ : E × E → ℝ≥0∞ := A_near.indicator fun z ↦ ‖z.1 - z.2‖ₑ ^ ((s - s') - (N : ℝ))
  let T₃ : E × E → ℝ≥0∞ := A_x.indicator fun z ↦ ‖v z.1‖ₑ * ‖z.1 - z.2‖ₑ ^ (-((N : ℝ) + s'))
  let T₄ : E × E → ℝ≥0∞ := A_y.indicator fun z ↦ ‖v z.2‖ₑ * ‖z.1 - z.2‖ₑ ^ (-((N : ℝ) + s'))
  have hm_T₁ : Measurable T₁ := by fun_prop
  have hm_T₂ : Measurable T₂ := Measurable.indicator (by fun_prop) hm_near
  have hm_T₃ : Measurable T₃ := by fun_prop
  have hm_T₄ : Measurable T₄ := by fun_prop
  have hpt : ∀ z : E × E, ‖v z.1 - v z.2‖ₑ ^ (1 : ℝ) / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + 1 * s') ≤
      T₁ z + T₂ z + (T₃ z + T₄ z) := by
    rintro ⟨x, y⟩; rw [ENNReal.rpow_one, one_mul]
    by_cases hdist : ‖x - y‖ < 1
    · by_cases hxy : x ∈ Ω ∨ y ∈ Ω
      · dsimp only [T₁, T₂]; rw [indicator_of_mem (⟨hxy.elim (fun hx ↦ subset_interactionNbr Ω hx)
          fun hy ↦ mem_interactionNbr.mpr ⟨y, hy, hdist⟩, hdist.le⟩ : (x, y) ∈ A_near)]
        exact (enorm_div_rpow_le_of_dist_le_one hp hs's v hdist.le).trans le_self_add
      · rw [not_or] at hxy; simp [hv_compl x hxy.1, hv_compl y hxy.2]
    · rw [not_lt] at hdist; have hhalf : 1 / 2 < ‖x - y‖ := by linarith
      refine ((ENNReal.div_le_div_right eNorm_sub_le _).trans_eq ENNReal.add_div).trans
        (le_add_of_nonneg_of_le (by positivity) (add_le_add ?_ ?_))
      · by_cases hx : x ∈ Ω
        · dsimp only [T₃]; rw [indicator_of_mem (⟨hx, hhalf⟩ : (x, y) ∈ A_x), div_eq_mul_inv,
            ← ENNReal.rpow_neg]
        · simp [hv_compl x hx]
      · by_cases hy : y ∈ Ω
        · dsimp only [T₄]; rw [indicator_of_mem (⟨hy, hhalf⟩ : (x, y) ∈ A_y), div_eq_mul_inv,
            ← ENNReal.rpow_neg]
        · simp [hv_compl y hy]
  have hI₂ : ∫⁻ z : E × E, T₂ z ∂(volume.prod volume) ≤ volume (interactionNbr Ω) *
      ENNReal.ofReal ((N : ℝ) * volume.real (ball (0 : E) 1) / (s - s')) := by
    rw [lintegral_prod _ hm_T₂.aemeasurable]
    refine (lintegral_mono (g := (interactionNbr Ω).indicator fun _ ↦ ENNReal.ofReal
      ((N : ℝ) * volume.real (ball (0 : E) 1) / (s - s'))) fun x ↦ ?_).trans_eq (by
        rw [lintegral_indicator (measurableSet_interactionNbr Ω), setLIntegral_const, mul_comm])
    by_cases hx : x ∈ interactionNbr Ω
    · have hslice : ∫⁻ y : E, T₂ (x, y) ∂volume =
          ∫⁻ y in closedBall x 1, ‖x - y‖ₑ ^ ((s - s') - (N : ℝ)) ∂volume :=
        lintegral_prod_slice isClosed_closedBall.measurableSet
          (fun y ↦ by
            dsimp only [A_near]
            rw [mem_ofPred_eq, mem_closedBall, dist_eq_norm, norm_sub_rev]
            exact and_iff_right hx) (fun _ _ ↦ rfl)
      rw [indicator_of_mem hx, hslice]
      have hb := setLIntegral_closedBall_enorm_sub_rpow (E := E) (mu := volume)
        (s := (s - s') - (N : ℝ)) (by linarith) zero_le_one x
      rw [show (N : ℝ) + ((s - s') - (N : ℝ)) = s - s' by ring, Real.one_rpow, one_div,
        ← div_eq_mul_inv] at hb; exact hb.le
    · simp_rw [show ∀ y : E, T₂ (x, y) = 0 from fun y ↦
        indicator_of_notMem (fun h : x ∈ interactionNbr Ω ∧ ‖x - y‖ ≤ 1 ↦ hx h.1) _]
      rw [indicator_of_notMem hx, lintegral_zero]
  set C_far : ℝ≥0∞ :=
    ∫⁻ w in (closedBall (0 : E) (1 / 2))ᶜ, ‖w‖ₑ ^ (-((N : ℝ) + s')) ∂volume
  have hI₃ : ∫⁻ z : E × E, T₃ z ∂(volume.prod volume) = C_far * ∫⁻ x in Ω, ‖v x‖ₑ ∂volume := by
    rw [lintegral_prod _ hm_T₃.aemeasurable, ← lintegral_indicator hΩ, ← lintegral_const_mul' _ _
      (lintegral_compl_closedBall_enorm_rpow_lt_top hs' (by norm_num)).ne]
    refine lintegral_congr fun x ↦ ?_; by_cases hx : x ∈ Ω
    · have hsub :
          ∫⁻ y in (closedBall x (1 / 2))ᶜ, ‖x - y‖ₑ ^ (-((N : ℝ) + s')) ∂volume = C_far := by
        dsimp only [C_far]; rw [← lintegral_indicator isClosed_closedBall.measurableSet.compl,
          ← lintegral_indicator isClosed_closedBall.measurableSet.compl,
          ← lintegral_sub_left_eq_self (μ := (volume : Measure E))
            ((closedBall (0 : E) (1 / 2))ᶜ.indicator fun w ↦ ‖w‖ₑ ^ (-((N : ℝ) + s'))) x]
        exact lintegral_congr fun y ↦ by simp [Set.indicator, dist_eq_norm, norm_sub_rev]
      have hslice : ∫⁻ y : E, T₃ (x, y) ∂volume =
          ∫⁻ y in (closedBall x (1 / 2))ᶜ, ‖v x‖ₑ * ‖x - y‖ₑ ^ (-((N : ℝ) + s')) ∂volume :=
        lintegral_prod_slice isClosed_closedBall.measurableSet.compl
          (fun y ↦ by
            dsimp only [A_x]
            rw [mem_ofPred_eq, mem_compl_iff, mem_closedBall, not_le, dist_eq_norm, norm_sub_rev]
            exact and_iff_right hx) (fun _ _ ↦ rfl)
      rw [indicator_of_mem hx, hslice, lintegral_const_mul _ (by fun_prop), hsub, mul_comm]
    · simp_rw [show ∀ y : E, T₃ (x, y) = 0 from fun y ↦
        indicator_of_notMem (fun h : x ∈ Ω ∧ 1 / 2 < ‖x - y‖ ↦ hx h.1) _]
      rw [indicator_of_notMem hx, lintegral_zero, mul_zero]
  have hI₄ : ∫⁻ z : E × E, T₄ z ∂(volume.prod volume) =
      ∫⁻ z : E × E, T₃ z ∂(volume.prod volume) := by
    rw [lintegral_prod_symm' _ hm_T₄, lintegral_prod _ hm_T₃.aemeasurable]
    refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_
    dsimp only [T₃, T₄, A_x, A_y]; by_cases h : y ∈ Ω ∧ 1 / 2 < ‖y - x‖
    · rw [indicator_of_mem (⟨h.1, by rw [norm_sub_rev]; exact h.2⟩ : y ∈ Ω ∧ 1 / 2 < ‖x - y‖),
        indicator_of_mem h, eNorm_sub_rev x y]
    · rw [indicator_of_notMem (fun h' : y ∈ Ω ∧ 1 / 2 < ‖x - y‖ ↦
          h ⟨h'.1, by rw [norm_sub_rev]; exact h'.2⟩), indicator_of_notMem h]
  have hm_T₀ : Measurable (fun z : E × E ↦
      ‖v z.1 - v z.2‖ₑ ^ (1 : ℝ) / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + 1 * s')) := by fun_prop
  rw [gagliardoEnergy_def, Measure.restrict_univ, show (∫⁻ x : E, ∫⁻ y : E,
      ‖v x - v y‖ₑ ^ (1 : ℝ) / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 1 * s') ∂volume ∂volume) =
        ∫⁻ z : E × E, ‖v z.1 - v z.2‖ₑ ^ (1 : ℝ) / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + 1 * s')
          ∂(volume.prod volume) from (lintegral_prod _ hm_T₀.aemeasurable).symm]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (by fun_prop : Measurable fun z ↦ T₁ z + T₂ z), lintegral_add_left hm_T₁,
    lintegral_add_left hm_T₃, hI₄, hI₃, ← two_mul, mul_assoc,
    show ∫⁻ z : E × E, T₁ z ∂(volume.prod volume) = gagliardoEnergy p s Set.univ v by
      rw [gagliardoEnergy_def, Measure.restrict_univ, lintegral_prod _ hm_T₁.aemeasurable]]
  exact add_le_add (add_le_add le_rfl hI₂) le_rfl

/-- Uniform embedding `W_0^{s,p}(Ω) ↪ W_0^{s',1}(Ω)` across `p ∈ [1, 2]` for bounded measurable
domains `Ω`: every `u ∈ W_0^{s,p}(Ω)` lies in `W_0^{s',1}(Ω)` and satisfies
`[u]_{W^{s',1}(E)} ≤ C [u]_{W^{s,p}(E)}^p + C` with `C > 0` independent of `p` and `u`. -/
theorem lem_3_1_memWspZero_one_Icc [Nontrivial E] {Ω : Set E} (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) {s s' : ℝ} (hs' : 0 < s') (hs's : s' < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ p ∈ Set.Icc (1 : ℝ) 2, ∀ u : E → ℝ, MemWspZero p s Ω u →
        MemWspZero 1 s' Ω u ∧
          gagliardoSeminorm 1 s' Set.univ u ≤ C * gagliardoSeminorm p s Set.univ u ^ p + C := by
  obtain ⟨C_P, _, _, hpoinc⟩ := exists_fracPoincareConst_le_on_Icc (E := E) hb (hs'.trans hs's) hs1
  set N : ℕ := Module.finrank ℝ E
  set C_near : ℝ :=
    volume.real (interactionNbr Ω) * ((N : ℝ) * volume.real (ball (0 : E) 1) / (s - s'))
  have hC_far_lt := lintegral_compl_closedBall_enorm_rpow_lt_top (E := E) (α := s') (R := 1 / 2)
    hs' (by norm_num)
  set C_far : ℝ :=
    (∫⁻ w in (closedBall (0 : E) (1 / 2))ᶜ, ‖w‖ₑ ^ (-((N : ℝ) + s')) ∂volume).toReal
  set C : ℝ := max (1 + 2 * C_far * C_P) (C_near + 2 * C_far * volume.real Ω) + 1
  refine ⟨C, by have : 0 ≤ C_far := ENNReal.toReal_nonneg; positivity, fun p hp u hu ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp.1; have hu_m := memWspZero_aemeasurable hu
  set v : E → ℝ := Ω.indicator (hu_m.mk u)
  have hv_m : Measurable v := hu_m.measurable_mk.indicator hΩ
  have huv : u =ᵐ[volume] v := by
    filter_upwards [hu_m.ae_eq_mk, (ae_restrict_iff' hΩ.compl).mp hu.ae_eq_zero_compl] with x hmk hc
    dsimp only [v]
    by_cases hx : x ∈ Ω <;> [rw [hmk, indicator_of_mem hx]; rw [hc hx, indicator_of_notMem hx]]
  have hv_compl (x : E) (hx : x ∈ Ωᶜ) : v x = 0 := indicator_of_notMem hx _
  have hv_p_int : Integrable (fun x : E ↦ |v x| ^ p) volume := by
    have hvp : MemLp v (ENNReal.ofReal p) volume :=
      (by simpa [Measure.restrict_univ] using hu.memWsp_univ.memLp : MemLp u _ volume).ae_eq huv
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
      hvp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have h1_int : IntegrableOn (fun _ : E ↦ (1 : ℝ)) Ω volume :=
    integrableOn_const (C := (1 : ℝ)) (hs := hb.measure_lt_top.ne)
  have hv_intOn : IntegrableOn v Ω volume := Integrable.mono' (h1_int.add hv_p_int.integrableOn)
    hv_m.aestronglyMeasurable.restrict (Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using le_one_add_rpow (abs_nonneg (v x)) hp.1)
  have hu_lp1 : MemLp u (ENNReal.ofReal 1) (volume.restrict Set.univ) := by
    have hv_int := hv_intOn.integrable_indicator hΩ
    rw [show Ω.indicator v = v from by ext x; by_cases hx : x ∈ Ω <;> simp [hx, hv_compl]]
      at hv_int
    rw [Measure.restrict_univ, ENNReal.ofReal_one]
    exact (memLp_one_iff_integrable.mpr hv_int).ae_eq huv.symm
  have hv1_bd : ∫ x in Ω, |v x| ∂volume ≤
      volume.real Ω + C_P * gagliardoSeminorm p s Set.univ u ^ p := by
    have hint1 : ∫ x in Ω, |v x| ∂volume ≤ ∫ x in Ω, (1 + |v x| ^ p) ∂volume :=
      setIntegral_mono_on hv_intOn.abs (h1_int.add hv_p_int.integrableOn) hΩ
        fun x _ ↦ le_one_add_rpow (abs_nonneg _) hp.1
    have hadd : ∫ x in Ω, (1 + |v x| ^ p) ∂volume = volume.real Ω + ∫ x in Ω, |v x| ^ p ∂volume :=
      by rw [integral_add h1_int hv_p_int.integrableOn]; simp [measureReal_def]
    have hup_eq : ∫ x in Ω, |v x| ^ p ∂volume = ∫ x in Ω, |u x| ^ p ∂volume :=
      integral_congr_ae (ae_restrict_of_ae (huv.symm.mono fun x hx ↦ by dsimp only; rw [hx]))
    linarith [hpoinc p hp u hu]
  have hsem_nn := gagliardoSeminorm_nonneg p s Set.univ u
  have hbound_e : gagliardoEnergy 1 s' Set.univ u ≤
      ENNReal.ofReal (gagliardoSeminorm p s Set.univ u ^ p + C_near +
        2 * C_far * (volume.real Ω + C_P * gagliardoSeminorm p s Set.univ u ^ p)) := by
    have he_p : gagliardoEnergy p s Set.univ v =
        ENNReal.ofReal (gagliardoSeminorm p s Set.univ u ^ p) := by
      rw [← gagliardoEnergy_congr_ae (by simpa [Measure.restrict_univ] using huv),
        gagliardoSeminorm_def, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp0.ne',
        Real.rpow_one, ENNReal.ofReal_toReal hu.memWsp_univ.gagliardoEnergy_ne_top]
    have he_v1 : ∫⁻ x in Ω, ‖v x‖ₑ ∂volume = ENNReal.ofReal (∫ x in Ω, |v x| ∂volume) := by
      simp_rw [Real.eNorm_eq_ofReal_abs]; exact (ofReal_integral_eq_lintegral_ofReal hv_intOn.abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm
    have hnear_eq : volume (interactionNbr Ω) * ENNReal.ofReal
        ((N : ℝ) * volume.real (ball (0 : E) 1) / (s - s')) = ENNReal.ofReal C_near := by
      rw [← ENNReal.ofReal_toReal (isBounded_interactionNbr hb).measure_lt_top.ne,
        ← measureReal_def, ← ENNReal.ofReal_mul measureReal_nonneg]
    rw [gagliardoEnergy_congr_ae (by simpa [Measure.restrict_univ] using huv)]
    refine (gagliardoEnergy_one_le_split hΩ hp.1 hs' hs's hv_m hv_compl).trans ?_
    rw [he_p, show (Module.finrank ℝ E : ℝ) = (N : ℝ) from rfl, hnear_eq,
      (ENNReal.ofReal_toReal hC_far_lt.ne).symm, he_v1,
      ← ENNReal.ofReal_add (Real.rpow_nonneg hsem_nn _) (by positivity),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      linarith [mul_le_mul_of_nonneg_left hv1_bd (by positivity : 0 ≤ 2 * C_far)])
  refine ⟨(memWspZero_iff 1 s' Ω u).mpr ⟨(memWsp_iff 1 s' Set.univ u).mpr
    ⟨hu_lp1, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound_e⟩, hu.ae_eq_zero_compl⟩, ?_⟩
  rw [gagliardoSeminorm_def, div_one, Real.rpow_one]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound_e).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hA : 1 + 2 * C_far * C_P ≤ C := (le_max_left _ _).trans (by linarith)
  have hB : C_near + 2 * C_far * volume.real Ω ≤ C := (le_max_right _ _).trans (by linarith)
  nlinarith [Real.rpow_nonneg hsem_nn p]

/-- For `1 < p < 2` and `0 < s' < s < 1` on a bounded measurable domain `Ω`, `W_0^{s,p}(Ω)` embeds
into `W_0^{s',1}(Ω)` with `[u]_{W^{s',1}(E)} ≤ C [u]_{W^{s,p}(E)}^p + C`, where `C > 0` depends
only on `E`, `Ω`, `s`, and `s'`. -/
theorem lem_3_1_memWspZero_one [Nontrivial E] {Ω : Set E} (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) {s s' : ℝ} (hs' : 0 < s') (hs's : s' < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ p : ℝ, 1 < p → p < 2 → ∀ u : E → ℝ, MemWspZero p s Ω u →
        MemWspZero 1 s' Ω u ∧
          gagliardoSeminorm 1 s' Set.univ u ≤ C * gagliardoSeminorm p s Set.univ u ^ p + C :=
  let ⟨C, hC0, hC⟩ := lem_3_1_memWspZero_one_Icc (E := E) hΩ hb hs' hs's hs1
  ⟨C, hC0, fun p hp1 hp2 u hu ↦ hC p ⟨hp1.le, hp2.le⟩ u hu⟩

end UniformEmbedding

/-! ### 2. Scaling and Disjoint-Bubble Counterexamples to Reversed Embedding -/

section ReversedEmbeddingCounterexamples

private lemma exists_unit_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨‖v‖⁻¹ • v, by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

private def unitBump (E : Type*) [NormedAddCommGroup E] : ContDiffBump (0 : E) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma unitBump_eq_zero_of_one_half_lt {x : E} (hx : 1 / 2 < ‖x‖) :
    unitBump E x = 0 :=
  image_eq_zero_of_notMem_tsupport
    (by rw [(unitBump E).tsupport_eq, mem_closedBall_zero_iff]; dsimp only [unitBump]; linarith)

private lemma rpow_pow_comm {a x : ℝ} (ha : 0 ≤ a) (k : ℕ) : (a ^ k) ^ x = (a ^ x) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_comm, Real.rpow_mul ha, Real.rpow_natCast]

private lemma setLIntegral_comp_affine_smul {S T : Set E} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (c : E) {r : ℝ} (hr : 0 < r)
    (hST : ∀ x : E, x ∈ S ↔ r • (x - c) ∈ T) (g : E → ℝ≥0∞) :
    ∫⁻ x in S, g (r • (x - c)) ∂volume =
      ENNReal.ofReal (r ^ (-(Module.finrank ℝ E : ℝ))) * ∫⁻ x in T, g x ∂volume := by
  rw [← lintegral_indicator hS, ← lintegral_indicator hT,
    show S.indicator (fun x ↦ g (r • (x - c))) = fun x ↦ T.indicator g (r • (x - c)) from by
      ext x; by_cases hx : x ∈ S <;>
        [rw [indicator_of_mem hx, indicator_of_mem ((hST x).mp hx)];
         rw [indicator_of_notMem hx, indicator_of_notMem (mt (hST x).mpr hx)]],
    lintegral_sub_right_eq_self (μ := (volume : Measure E)) (fun y : E ↦ T.indicator g (r • y)) c,
    Measure.lintegral_comp_smul (μ := (volume : Measure E)) (T.indicator g) hr.ne',
    abs_of_pos (inv_pos.mpr (pow_pos hr _)), ← Real.rpow_natCast r _, ← Real.rpow_neg hr.le]

private lemma gagliardoEnergy_comp_affine_set {S T : Set E} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (c : E) (κ : ℝ) {r : ℝ} (hr : 0 < r)
    (hST : ∀ x : E, x ∈ S ↔ r • (x - c) ∈ T) {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s)
    (f : E → ℝ) :
    gagliardoEnergy p s S (fun x ↦ κ * f (r • (x - c))) =
      ENNReal.ofReal (|κ| ^ p * r ^ (p * s - (Module.finrank ℝ E : ℝ))) *
        gagliardoEnergy p s T f := by
  set N : ℕ := Module.finrank ℝ E
  let K : E → E → ℝ≥0∞ := fun a b ↦ ‖f a - f b‖ₑ ^ p / ‖a - b‖ₑ ^ ((N : ℝ) + p * s)
  have hrp : 0 < r ^ ((N : ℝ) + p * s) := Real.rpow_pos_of_pos hr _
  have hker (x y : E) : ‖f (r • (x - c)) - f (r • (y - c))‖ₑ ^ p / ‖x - y‖ₑ ^ ((N : ℝ) + p * s) =
      ENNReal.ofReal (r ^ ((N : ℝ) + p * s)) * K (r • (x - c)) (r • (y - c)) := by
    dsimp only [K]
    rw [show ‖r • (x - c) - r • (y - c)‖ₑ = ENNReal.ofReal r * ‖x - y‖ₑ by
        rw [← smul_sub, sub_sub_sub_cancel_right, eNorm_smul, Real.eNorm_eq_ofReal_abs,
          abs_of_pos hr], ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_pos hr, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hrp).ne') (Or.inl ENNReal.ofReal_ne_top),
      ← mul_assoc (ENNReal.ofReal _), ← mul_assoc (ENNReal.ofReal _),
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hrp).ne' ENNReal.ofReal_ne_top, one_mul]
  have hinner (x : E) : (∫⁻ y in S, ‖f (r • (x - c)) - f (r • (y - c))‖ₑ ^ p /
        ‖x - y‖ₑ ^ ((N : ℝ) + p * s) ∂volume) =
      ENNReal.ofReal (r ^ (p * s)) * ∫⁻ y' in T, K (r • (x - c)) y' ∂volume := by
    simp_rw [hker x]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_comp_affine_smul hS hT c hr hST, ← mul_assoc, ← ENNReal.ofReal_mul hrp.le,
      ← Real.rpow_add hr]; congr 3; dsimp only [N]; ring
  have hbase : gagliardoEnergy p s S (fun x ↦ f (r • (x - c))) =
      ENNReal.ofReal (r ^ (p * s - (N : ℝ))) * gagliardoEnergy p s T f := by
    rw [gagliardoEnergy_def, gagliardoEnergy_def]
    simp_rw [show (Module.finrank ℝ E : ℝ) = (N : ℝ) from rfl, hinner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_comp_affine_smul hS hT c hr hST (fun w ↦ ∫⁻ y' in T, K w y'), ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le, ← Real.rpow_add hr, sub_eq_add_neg]
  rw [show (fun x ↦ κ * f (r • (x - c))) = κ • fun x ↦ f (r • (x - c)) from rfl,
    gagliardoEnergy_smul hp, hbase, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg κ) hp, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg κ) p)]

private lemma memWspZero_one_lintegral_enorm_lt_top {Ω : Set E} {s : ℝ} {f : E → ℝ}
    (hf : MemWspZero 1 s Ω f) : ∫⁻ x : E, ‖f x‖ₑ ∂volume < ⊤ := by
  have h := hf.memWsp_univ.memLp; rw [Measure.restrict_univ, ENNReal.ofReal_one] at h
  have ht := h.eLpNorm_lt_top; rwa [eLpNorm_one_eq_lintegral_eNorm h.aestronglyMeasurable] at ht

private lemma bump_memWspZero_and_pos_energy [Nontrivial E] {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s)
    (hs1 : s < 1) :
    MemWspZero p s (ball (0 : E) 1) (unitBump E) ∧
      0 < gagliardoEnergy p s (ball (0 : E) 1) (unitBump E) ∧
      0 < gagliardoSeminorm p s Set.univ (unitBump E) := by
  have hts : tsupport (unitBump E) ⊆ ball (0 : E) 1 := by
    rw [(unitBump E).tsupport_eq]; dsimp only [unitBump]; exact closedBall_subset_ball (by norm_num)
  have hb_wsp := (isW1InftyZero_of_contDiff_tsupport_subset (unitBump E).contDiff
    (unitBump E).hasCompactSupport hts).memWspZero isOpen_ball.measurableSet isBounded_ball hp hs0
    hs1
  obtain ⟨e, he⟩ := exists_unit_vec (E := E)
  let A : Set E := ball (0 : E) (1 / 4); let B : Set E := ball ((3 / 4 : ℝ) • e) (1 / 8)
  have h34 : ‖(3 / 4 : ℝ) • e‖ = 3 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), he, mul_one]
  have hA_sub : A ⊆ ball (0 : E) 1 := ball_subset_ball (by norm_num)
  have hB_sub : B ⊆ ball (0 : E) 1 := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm] at hy; rw [mem_ball_zero_iff]
    simpa [sub_add_cancel] using (norm_add_le (y - (3 / 4 : ℝ) • e) ((3 / 4 : ℝ) • e)).trans_lt
      (by linarith)
  have hB_zero (y : E) (hy : y ∈ B) : unitBump E y = 0 := by
    rw [mem_ball, dist_eq_norm] at hy
    have htri : ‖(3 / 4 : ℝ) • e‖ ≤ ‖(3 / 4 : ℝ) • e - y‖ + ‖y‖ := by
      simpa [sub_add_cancel] using norm_add_le ((3 / 4 : ℝ) • e - y) y
    rw [norm_sub_rev] at htri; exact unitBump_eq_zero_of_one_half_lt (by linarith : 1 / 2 < ‖y‖)
  have hge_E : (volume A * volume B) * (2 ^ ((Module.finrank ℝ E : ℝ) + p * s))⁻¹ ≤
      gagliardoEnergy p s (ball (0 : E) 1) (unitBump E) := by
    calc (volume A * volume B) * (2 ^ ((Module.finrank ℝ E : ℝ) + p * s))⁻¹
        = ∫⁻ _ in A, ∫⁻ _ in B, (2 : ℝ≥0∞) ^ (-((Module.finrank ℝ E : ℝ) + p * s))
            ∂volume ∂volume := by
          rw [setLIntegral_const, setLIntegral_const, ENNReal.rpow_neg]; ring
      _ ≤ ∫⁻ x in A, ∫⁻ y in B, ‖unitBump E x - unitBump E y‖ₑ ^ p /
            ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume ∂volume :=
          setLIntegral_mono_ae' isOpen_ball.measurableSet (Eventually.of_forall fun x hx ↦
            setLIntegral_mono_ae' isOpen_ball.measurableSet (Eventually.of_forall fun y hy ↦ by
              have h1 := mem_ball_zero_iff.mp (hA_sub hx)
              have h2 := mem_ball_zero_iff.mp (hB_sub hy)
              have hxy2 : ‖x - y‖ₑ ≤ 2 := by
                rw [← ofReal_norm]; exact (ENNReal.ofReal_le_ofReal
                  ((norm_sub_le x y).trans (by linarith : ‖x‖ + ‖y‖ ≤ 2))).trans (by norm_num)
              rw [(unitBump E).one_of_mem_closedBall (ball_subset_closedBall hx), hB_zero y hy,
                sub_zero, eNorm_one, ENNReal.one_rpow, one_div, ENNReal.rpow_neg]
              exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hxy2 (by positivity))))
      _ ≤ gagliardoEnergy p s (ball (0 : E) 1) (unitBump E) := by
          rw [gagliardoEnergy_def]
          exact (lintegral_mono fun _ ↦ lintegral_mono_set hB_sub).trans (lintegral_mono_set hA_sub)
  have hpos_E : 0 < gagliardoEnergy p s (ball (0 : E) 1) (unitBump E) := lt_of_lt_of_le
    (ENNReal.mul_pos (ENNReal.mul_pos (measure_ball_pos volume (0 : E) (by norm_num)).ne'
      (measure_ball_pos volume _ (by norm_num)).ne').ne' (ENNReal.inv_ne_zero.mpr
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)))) hge_E
  exact ⟨hb_wsp, hpos_E, by
    rw [gagliardoSeminorm_def]; exact Real.rpow_pos_of_pos (ENNReal.toReal_pos
      (lt_of_lt_of_le hpos_E (gagliardoEnergy_mono (subset_univ _) _)).ne'
      hb_wsp.memWsp_univ.gagliardoEnergy_ne_top) _⟩

/-- Disproof of continuity in the reversed direction on `B₁(0)`: for any `1 < p` and
`0 < s' < s < 1`, there is no constant `C` such that
`[u]_{W^{s,p}(E)} ≤ C ‖u‖_{W^{s',1}(E)}` for all `u ∈ W_0^{s',1}(B₁(0))`. -/
theorem rem_3_1_not_continuous_wsp [Nontrivial E] {p s s' : ℝ} (hp : 1 < p) (hs' : 0 < s')
    (hs's : s' < s) (hs1 : s < 1) :
    ¬ ∃ C : ℝ, ∀ u : E → ℝ, MemWspZero 1 s' (ball (0 : E) 1) u →
      gagliardoSeminorm p s Set.univ u ≤ C * wspNorm 1 s' Set.univ u := by
  rintro ⟨C, hC⟩
  have hs0 : 0 < s := hs'.trans hs's; have hp0 : 0 < p := zero_lt_one.trans hp
  set N : ℕ := Module.finrank ℝ E
  obtain ⟨_, _, hsem_pos⟩ := bump_memWspZero_and_pos_energy (E := E) hp.le hs0 hs1
  obtain ⟨hb_1, _, _⟩ := bump_memWspZero_and_pos_energy (E := E) le_rfl hs' (hs's.trans hs1)
  have hb1_l1 := memWspZero_one_lintegral_enorm_lt_top hb_1
  set W₀ : ℝ := wspNorm 1 s' Set.univ (unitBump E)
  set S₀ : ℝ := gagliardoSeminorm p s Set.univ (unitBump E)
  set δ : ℝ := (s - (N : ℝ) / p) - (s' - (N : ℝ))
  have hδ_pos : 0 < δ := by
    have : 0 ≤ (N : ℝ) * (1 - 1 / p) :=
      mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr ((div_le_one hp0).mpr hp.le))
    linarith [show δ = (s - s') + (N : ℝ) * (1 - 1 / p) by dsimp only [δ]; ring]
  set M₀ : ℝ := max C 0 * W₀ / S₀ + 1; set r : ℝ := max 1 ((M₀ + 1) ^ (1 / δ))
  have hr1 : 1 ≤ r := le_max_left _ _; have hr0 : 0 < r := zero_lt_one.trans_le hr1
  let u_r : E → ℝ := fun x ↦ unitBump E (r • x)
  have hsupp_r : support u_r ⊆ closedBall (0 : E) (1 / 2) := fun x hx ↦ by
    by_contra hnot; rw [mem_closedBall_zero_iff, not_le] at hnot
    exact hx (unitBump_eq_zero_of_one_half_lt (x := r • x) (by
      rw [norm_smul, Real.norm_of_nonneg hr0.le]
      exact hnot.trans_le (le_mul_of_one_le_left (by positivity) hr1)))
  have hur_mem1 : MemWspZero 1 s' (ball (0 : E) 1) u_r :=
    (isW1InftyZero_of_contDiff_tsupport_subset (φ := u_r)
      ((unitBump E).contDiff.comp (contDiff_id.const_smul r))
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (1 / 2)) hsupp_r)
      ((closure_minimal hsupp_r isClosed_closedBall).trans (closedBall_subset_ball (by norm_num)))
      ).memWspZero isOpen_ball.measurableSet isBounded_ball le_rfl hs' (hs's.trans hs1)
  have hW_r : wspNorm 1 s' Set.univ u_r ≤ r ^ (s' - (N : ℝ)) * W₀ := by
    have hL1 : ∫⁻ x in Set.univ, ‖u_r x‖ₑ ^ (1 : ℝ) ∂volume =
        ENNReal.ofReal (r ^ (-(N : ℝ))) *
          ∫⁻ x in Set.univ, ‖unitBump E x‖ₑ ^ (1 : ℝ) ∂volume := by
      simpa [ENNReal.rpow_one, sub_zero] using setLIntegral_comp_affine_smul MeasurableSet.univ
        MeasurableSet.univ (0 : E) hr0 (fun _ ↦ Iff.rfl) (fun x ↦ ‖unitBump E x‖ₑ)
    have hE1 : gagliardoEnergy 1 s' Set.univ u_r =
        ENNReal.ofReal (r ^ (s' - (N : ℝ))) * gagliardoEnergy 1 s' Set.univ (unitBump E) := by
      simpa only [one_mul, sub_zero, abs_one, Real.one_rpow] using
        gagliardoEnergy_comp_affine_set MeasurableSet.univ MeasurableSet.univ (0 : E) 1 hr0
          (fun _ ↦ Iff.rfl) zero_le_one hs'.le (unitBump E)
    have hsum_le : ∫⁻ x in Set.univ, ‖u_r x‖ₑ ^ (1 : ℝ) ∂volume + gagliardoEnergy 1 s' Set.univ u_r
        ≤ ENNReal.ofReal (r ^ (s' - (N : ℝ))) *
          (∫⁻ x in Set.univ, ‖unitBump E x‖ₑ ^ (1 : ℝ) ∂volume +
            gagliardoEnergy 1 s' Set.univ (unitBump E)) := by
      rw [hL1, hE1, mul_add]
      exact add_le_add (mul_le_mul (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))) le_rfl zero_le zero_le) le_rfl
    dsimp only [W₀]; rw [wspNorm_def, wspNorm_def, div_one, Real.rpow_one, Real.rpow_one]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
      ⟨by simpa [Measure.restrict_univ] using hb1_l1.ne,
        hb_1.memWsp_univ.gagliardoEnergy_ne_top⟩)) hsum_le).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hr0 _).le]
  have hS_r : gagliardoSeminorm p s Set.univ u_r = r ^ (s - (N : ℝ) / p) * S₀ := by
    have hE_r : gagliardoEnergy p s Set.univ u_r =
        ENNReal.ofReal (r ^ (p * s - (N : ℝ))) * gagliardoEnergy p s Set.univ (unitBump E) := by
      simpa only [one_mul, sub_zero, abs_one, Real.one_rpow] using
        gagliardoEnergy_comp_affine_set MeasurableSet.univ MeasurableSet.univ (0 : E) 1 hr0
          (fun _ ↦ Iff.rfl) hp0.le hs0.le (unitBump E)
    rw [gagliardoSeminorm_def, hE_r, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hr0 _).le,
      Real.mul_rpow (Real.rpow_pos_of_pos hr0 _).le ENNReal.toReal_nonneg, ← Real.rpow_mul hr0.le]
    dsimp only [S₀, N]; rw [gagliardoSeminorm_def]; congr 1; congr 1; field_simp [hp0.ne']
  have hle := (hC u_r hur_mem1).trans
    (mul_le_mul (le_max_left C 0) hW_r (wspNorm_nonneg _ _ _ _) (le_max_right C 0))
  have hrδ_le : r ^ δ ≤ M₀ := by
    have h1 : r ^ (s - (N : ℝ) / p) = r ^ δ * r ^ (s' - (N : ℝ)) := by
      rw [← Real.rpow_add hr0]; congr 1; dsimp only [δ]; ring
    have h2 : max C 0 * W₀ ≤ M₀ * S₀ := by dsimp only [M₀]; field_simp [hsem_pos.ne']; linarith
    rw [hS_r, h1, mul_assoc] at hle; exact le_of_mul_le_mul_right
      (hle.trans (by nlinarith [Real.rpow_pos_of_pos hr0 (s' - (N : ℝ))]))
      (mul_pos (Real.rpow_pos_of_pos hr0 _) hsem_pos)
  have hM1 : 0 ≤ M₀ + 1 := by
    dsimp only [M₀]; have := wspNorm_nonneg 1 s' Set.univ (unitBump E); positivity
  have hrδ_ge : M₀ + 1 ≤ r ^ δ := (by
    rw [← Real.rpow_mul hM1, one_div_mul_cancel hδ_pos.ne', Real.rpow_one] :
    M₀ + 1 = ((M₀ + 1) ^ (1 / δ)) ^ δ).trans_le
    (Real.rpow_le_rpow (Real.rpow_nonneg hM1 _) (le_max_right _ _) hδ_pos.le)
  linarith

/-- Disproof of the reversed set inclusion on `B₁(0)`: for every `1 < p` and `0 < s' < s < 1`,
there exists a function `u ∈ W_0^{s',1}(B₁(0))` with `u ∉ W_0^{s,p}(B₁(0))`. -/
theorem rem_3_1_not_subset_wsp [Nontrivial E] {p s s' : ℝ} (hp : 1 < p) (hs' : 0 < s')
    (hs's : s' < s) (hs1 : s < 1) :
    ∃ u : E → ℝ, MemWspZero 1 s' (ball (0 : E) 1) u ∧ ¬ MemWspZero p s (ball (0 : E) 1) u := by
  have hs0 : 0 < s := hs'.trans hs's; have hp0 : 0 < p := zero_lt_one.trans hp
  set N : ℕ := Module.finrank ℝ E
  obtain ⟨hb_1, _, _⟩ := bump_memWspZero_and_pos_energy (E := E) le_rfl hs' (hs's.trans hs1)
  obtain ⟨_, hE_b₀_pos, _⟩ := bump_memWspZero_and_pos_energy (E := E) hp.le hs0 hs1
  obtain ⟨e, he_norm⟩ := exists_unit_vec (E := E)
  let c : ℕ → E := fun n ↦ ((3 / 4 : ℝ) * (1 - (2⁻¹ : ℝ) ^ n)) • e
  let r_B : ℕ → ℝ := fun n ↦ (1 / 8 : ℝ) * (2⁻¹ : ℝ) ^ n
  let B : ℕ → Set E := fun n ↦ ball (c n) (r_B n)
  have hB_sub (n : ℕ) : B n ⊆ ball (0 : E) 1 := fun x hx ↦ by
    have h2 : (2⁻¹ : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hc : ‖c n‖ ≤ 3 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [show 0 ≤ (2⁻¹ : ℝ) ^ n by positivity]),
        he_norm, mul_one]; linarith [show 0 ≤ (2⁻¹ : ℝ) ^ n by positivity]
    simpa [sub_add_cancel] using (norm_add_le (x - c n) (c n)).trans_lt
      (by rw [mem_ball, dist_eq_norm] at hx; dsimp only [r_B] at hx; linarith)
  have hB_disj_lt {m n : ℕ} (hmn : m < n) : Disjoint (B m) (B n) :=
    disjoint_left.mpr fun x hxm hxn ↦ by
      rw [mem_ball] at hxm hxn
      have hpow : (2⁻¹ : ℝ) ^ n ≤ (1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ m :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn).trans_eq
          (by rw [pow_succ']; norm_num)
      have hdist_ge : (3 / 8 : ℝ) * (2⁻¹ : ℝ) ^ m ≤ dist (c m) (c n) := by
        rw [dist_comm, dist_eq_norm, show c n - c m =
            ((3 / 4 : ℝ) * ((2⁻¹ : ℝ) ^ m - (2⁻¹ : ℝ) ^ n)) • e by
          dsimp only [c]; rw [← sub_smul]; congr 1; ring, norm_smul, Real.norm_of_nonneg
            (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) n]), he_norm, mul_one]; linarith
      have htri := dist_triangle (c m) x (c n); rw [dist_comm (c m) x] at htri
      dsimp only [r_B] at hxm hxn; linarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) m]
  have hB_disj : Pairwise (Disjoint on B) :=
    fun _ _ hne ↦ hne.lt_or_gt.elim hB_disj_lt fun h ↦ (hB_disj_lt h).symm
  set α : ℝ := (N : ℝ) * (p - 1) + p * (s - s')
  have hα_pos : 0 < α := add_pos_of_nonneg_of_pos
    (mul_nonneg (Nat.cast_nonneg N) (sub_pos.mpr hp).le) (mul_pos hp0 (sub_pos.mpr hs's))
  set M : ℝ := max 16 (2 ^ ((p + 1) / α))
  have hM16 : (16 : ℝ) ≤ M := le_max_left _ _; have hM1 : (1 : ℝ) ≤ M := by linarith
  let R : ℕ → ℝ := fun n ↦ M ^ (n + 1)
  have hR_pos (n : ℕ) : 0 < R n := pow_pos (by linarith) _
  have hR_le_rB (n : ℕ) : 1 / R n ≤ r_B n := by
    have hpow : 16 * (2 : ℝ) ^ n ≤ R n := by
      dsimp only [R]; rw [pow_succ']
      exact mul_le_mul hM16 (pow_le_pow_left₀ (by norm_num) (by linarith) n) (by positivity)
        (by positivity)
    refine (one_div_le_one_div_of_le (by positivity) hpow).trans ?_
    rw [one_div, mul_inv, ← inv_pow, ← one_div]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  let κ : ℕ → ℝ := fun n ↦ (2⁻¹ : ℝ) ^ n * R n ^ ((N : ℝ) - s')
  let v : ℕ → E → ℝ := fun n x ↦ κ n * unitBump E (R n • (x - c n))
  have hv_supp (n : ℕ) (x : E) (hx : x ∉ B n) : v n x = 0 := by
    rw [mem_ball, dist_eq_norm, not_lt] at hx
    dsimp only [v]; rw [unitBump_eq_zero_of_one_half_lt (x := R n • (x - c n)) (by
      rw [norm_smul, Real.norm_of_nonneg (hR_pos n).le]
      linarith [(div_le_iff₀' (hR_pos n)).mp ((hR_le_rB n).trans hx)]), mul_zero]
  have hv_m (n : ℕ) : Measurable (v n) := (continuous_const.mul
    ((unitBump E).continuous.comp ((continuous_id.sub continuous_const).const_smul _))).measurable
  have hv_fin (x : E) : ∃ S : Finset ℕ, ∀ m ∉ S, v m x = 0 := by
    by_cases h : ∃ n : ℕ, x ∈ B n
    · obtain ⟨n, hxn⟩ := h; exact ⟨{n}, fun m hm ↦ hv_supp m x fun hxm ↦
        (hB_disj (Finset.mem_singleton.not.mp hm)).notMem_of_mem_left hxm hxn⟩
    · push Not at h; exact ⟨∅, fun m _ ↦ hv_supp m x (h m)⟩
  let u : E → ℝ := fun x ↦ ∑' n : ℕ, v n x
  have hu_eq_on (n : ℕ) (x : E) (hx : x ∈ B n) : u x = v n x :=
    tsum_eq_single n fun m hm ↦ hv_supp m x fun hxm ↦ (hB_disj hm).notMem_of_mem_left hxm hx
  have hu_compl (x : E) (hx : x ∈ (ball (0 : E) 1)ᶜ) : u x = 0 := by
    simp [u, fun n ↦ hv_supp n x fun hxn ↦ hx (hB_sub n hxn)]
  have hu_m : Measurable u := measurable_of_tendsto_metrizable
    (fun K ↦ Finset.measurable_sum _ fun n _ ↦ hv_m n) (tendsto_pi_nhds.mpr fun x ↦
      (summable_of_ne_finset_zero (hv_fin x).choose_spec).hasSum.tendsto_sum_nat)
  have hu_lp1 : MemLp u (ENNReal.ofReal 1) (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ, ENNReal.ofReal_one, memLp_iff,
      eLpNorm_one_eq_lintegral_eNorm hu_m.aestronglyMeasurable]
    have hL1_term (n : ℕ) : ∫⁻ x : E, ‖v n x‖ₑ ∂volume ≤
        (2⁻¹ : ℝ≥0∞) ^ n * ∫⁻ x : E, ‖unitBump E x‖ₑ ∂volume := by
      have hkn : 0 ≤ κ n := by dsimp only [κ]; positivity
      have hle : κ n * R n ^ (-(N : ℝ)) ≤ (2⁻¹ : ℝ) ^ n := by
        dsimp only [κ]; rw [mul_assoc, ← Real.rpow_add (hR_pos n),
          show (N : ℝ) - s' + -(N : ℝ) = -s' by ring]
        exact mul_le_of_le_one_right (by positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ hM1) (neg_nonpos.mpr hs'.le))
      simp_rw [v, eNorm_mul]; rw [lintegral_const_mul' _ _ eNorm_ne_top,
        ← Measure.restrict_univ (μ := (volume : Measure E)),
        setLIntegral_comp_affine_smul MeasurableSet.univ MeasurableSet.univ (c n) (hR_pos n)
          (fun _ ↦ Iff.rfl) (fun x ↦ ‖unitBump E x‖ₑ), Measure.restrict_univ,
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg hkn, ← mul_assoc, ← ENNReal.ofReal_mul hkn]
      refine mul_le_mul ((ENNReal.ofReal_le_ofReal hle).trans_eq ?_) le_rfl zero_le zero_le
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos zero_lt_two]; norm_num
    have h1 : ∫⁻ x : E, ‖u x‖ₑ ∂volume ≤ ∫⁻ x : E, ∑' n : ℕ, ‖v n x‖ₑ ∂volume :=
      lintegral_mono fun x ↦ by
        obtain ⟨S, hS⟩ := hv_fin x; rw [show u x = ∑ n ∈ S, v n x from tsum_eq_sum hS]
        exact (eNorm_sum_le S fun n ↦ v n x).trans (sum_le_tsum S)
    exact (h1.trans_eq (lintegral_tsum fun n ↦ (hv_m n).eNorm.aemeasurable)).trans_lt <|
      (tsum_le_tsum hL1_term).trans_lt <| by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
        exact ENNReal.mul_lt_top (by norm_num) (memWspZero_one_lintegral_enorm_lt_top hb_1)
  have hu_g1 : gagliardoEnergy 1 s' Set.univ u ≠ ⊤ := by
    let F : ℕ → E × E → ℝ≥0∞ := fun n z ↦
      ‖v n z.1 - v n z.2‖ₑ ^ (1 : ℝ) / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + 1 * s')
    have hm_F (n : ℕ) : Measurable (F n) := by have := hv_m n; fun_prop
    have hm_u : Measurable (fun z : E × E ↦
        ‖u z.1 - u z.2‖ₑ ^ (1 : ℝ) / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + 1 * s')) := by fun_prop
    have hpt_diff (z : E × E) :
        ‖u z.1 - u z.2‖ₑ ^ (1 : ℝ) / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + 1 * s') ≤ ∑' n : ℕ, F n z := by
      rcases z with ⟨x, y⟩; obtain ⟨Sx, hSx⟩ := hv_fin x; obtain ⟨Sy, hSy⟩ := hv_fin y
      have hnorm_le : ‖u x - u y‖ₑ ^ (1 : ℝ) ≤ ∑' n : ℕ, ‖v n x - v n y‖ₑ ^ (1 : ℝ) := by
        dsimp only [u]; rw [ENNReal.rpow_one,
          tsum_eq_sum (fun m hm ↦ hSx m (mt (Finset.mem_union_left Sy) hm)),
          tsum_eq_sum (fun m hm ↦ hSy m (mt (Finset.mem_union_right Sx) hm)),
          ← Finset.sum_sub_distrib]
        exact (eNorm_sum_le (Sx ∪ Sy) fun n ↦ v n x - v n y).trans
          (by simpa [ENNReal.rpow_one] using sum_le_tsum (f := fun n ↦ ‖v n x - v n y‖ₑ) _)
      exact (ENNReal.div_le_div_right hnorm_le _).trans_eq
        (by simp_rw [F, ENNReal.div_eq_inv_mul]; exact ENNReal.tsum_mul_left.symm)
    have hF_term (n : ℕ) : ∫⁻ z : E × E, F n z ∂(volume.prod volume) =
        (2⁻¹ : ℝ≥0∞) ^ n * gagliardoEnergy 1 s' Set.univ (unitBump E) := by
      rw [show ∫⁻ z : E × E, F n z ∂(volume.prod volume) = gagliardoEnergy 1 s' Set.univ (v n) by
          rw [gagliardoEnergy_def, Measure.restrict_univ, lintegral_prod _ (hm_F n).aemeasurable],
        show v n = fun x ↦ κ n * unitBump E (R n • (x - c n)) from rfl,
        gagliardoEnergy_comp_affine_set MeasurableSet.univ MeasurableSet.univ (c n) (κ n)
          (hR_pos n) (fun _ ↦ Iff.rfl) zero_le_one hs'.le (unitBump E),
        Real.rpow_one, abs_of_nonneg (by dsimp only [κ]; positivity),
        show κ n * R n ^ (1 * s' - (Module.finrank ℝ E : ℝ)) = (2⁻¹ : ℝ) ^ n by
          dsimp only [κ]; rw [one_mul, mul_assoc, ← Real.rpow_add (hR_pos n),
            show (N : ℝ) - s' + (s' - (Module.finrank ℝ E : ℝ)) = 0 by dsimp only [N]; ring,
            Real.rpow_zero, mul_one], ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_inv_of_pos zero_lt_two]; norm_num
    refine ne_of_lt ?_
    rw [gagliardoEnergy_def, Measure.restrict_univ, show (∫⁻ x : E, ∫⁻ y : E,
        ‖u x - u y‖ₑ ^ (1 : ℝ) / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 1 * s') ∂volume ∂volume) =
        ∫⁻ z : E × E, ‖u z.1 - u z.2‖ₑ ^ (1 : ℝ) / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + 1 * s')
          ∂(volume.prod volume) from (lintegral_prod _ hm_u.aemeasurable).symm]
    refine (lintegral_mono hpt_diff).trans_lt ?_
    rw [lintegral_tsum fun n ↦ (hm_F n).aemeasurable]; simp_rw [hF_term]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_lt_top (by norm_num) hb_1.memWsp_univ.gagliardoEnergy_ne_top.lt_top
  refine ⟨u, (memWspZero_iff 1 s' (ball (0 : E) 1) u).mpr ⟨(memWsp_iff 1 s' Set.univ u).mpr
    ⟨hu_lp1, hu_g1⟩, (ae_restrict_mem isOpen_ball.measurableSet.compl).mono hu_compl⟩,
    fun hu_p ↦ ?_⟩
  have hm_up : Measurable (fun z : E × E ↦
      ‖u z.1 - u z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + p * s)) := by fun_prop
  have hlower_term (n : ℕ) : gagliardoEnergy p s (ball (0 : E) 1) (unitBump E) ≤
      ∫⁻ z in B n ×ˢ B n, ‖u z.1 - u z.2‖ₑ ^ p /
        ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + p * s) ∂(volume.prod volume) := by
    rw [← Measure.prod_restrict, lintegral_prod _ hm_up.aemeasurable]
    have heq_sub : gagliardoEnergy p s (ball (c n) (1 / R n)) (v n) =
        ENNReal.ofReal (κ n ^ p * R n ^ (p * s - (N : ℝ))) *
          gagliardoEnergy p s (ball (0 : E) 1) (unitBump E) := by
      simpa only [abs_of_nonneg (show 0 ≤ κ n by dsimp only [κ]; positivity)] using
        gagliardoEnergy_comp_affine_set isOpen_ball.measurableSet isOpen_ball.measurableSet
          (c n) (κ n) (hR_pos n) (fun x ↦ by
            simp only [mem_ball, dist_eq_norm, sub_zero, norm_smul,
              Real.norm_of_nonneg (hR_pos n).le, lt_div_iff₀' (hR_pos n)]) hp0.le hs0.le
          (unitBump E)
    have h2p_le : (2 : ℝ) ^ p ≤ M ^ α :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans <|
        (show (2 : ℝ) ^ (p + 1) = ((2 : ℝ) ^ ((p + 1) / α)) ^ α by
          rw [← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hα_pos.ne']).trans_le
          (Real.rpow_le_rpow (by positivity) (le_max_right _ _) hα_pos.le)
    have hge1 : 1 ≤ κ n ^ p * R n ^ (p * s - (N : ℝ)) := by
      have hid : κ n ^ p * R n ^ (p * s - (N : ℝ)) =
          M ^ α * ((2 : ℝ) ^ p)⁻¹ ^ n * (M ^ α) ^ n := by
        dsimp only [κ]; rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (hR_pos n).le _),
          ← Real.rpow_mul (hR_pos n).le, mul_assoc, ← Real.rpow_add (hR_pos n),
          show ((N : ℝ) - s') * p + (p * s - (N : ℝ)) = α by dsimp only [α]; ring]
        dsimp only [R]; rw [rpow_pow_comm (by linarith) (n + 1), rpow_pow_comm (by norm_num) n,
          Real.inv_rpow zero_le_two, pow_succ']; ring
      rw [hid, mul_assoc, ← mul_pow]
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hM1 hα_pos.le)
        (one_le_pow₀ (by rw [← div_eq_inv_mul]; exact (one_le_div (by positivity)).mpr h2p_le))
    have hle1 : gagliardoEnergy p s (ball (0 : E) 1) (unitBump E) ≤
        gagliardoEnergy p s (ball (c n) (1 / R n)) (v n) := by
      rw [heq_sub]
      exact le_mul_of_one_le_left zero_le (by simpa using ENNReal.ofReal_le_ofReal hge1)
    refine (hle1.trans (gagliardoEnergy_mono (ball_subset_ball (hR_le_rB n)) _)).trans_eq ?_
    rw [gagliardoEnergy_def]
    exact setLIntegral_congr_fun isOpen_ball.measurableSet fun x hx ↦
      setLIntegral_congr_fun isOpen_ball.measurableSet fun y hy ↦ by
        rw [hu_eq_on n x hx, hu_eq_on n y hy]
  have hE_top : gagliardoEnergy p s Set.univ u = ⊤ := eq_top_iff.mpr <|
    (ENNReal.tsum_const_eq_top_of_ne_zero hE_b₀_pos.ne').symm.trans_le <|
      ((tsum_le_tsum hlower_term).trans_eq (lintegral_iUnion
        (fun _ ↦ isOpen_ball.measurableSet.prod isOpen_ball.measurableSet)
        (fun m n hmn ↦ disjoint_left.mpr fun z hz1 hz2 ↦
          (hB_disj hmn).notMem_of_mem_left hz1.1 hz2.1) _).symm).trans <|
      (setLIntegral_le_lintegral _ _).trans_eq
        (by rw [gagliardoEnergy_def, Measure.restrict_univ, lintegral_prod _ hm_up.aemeasurable])
  exact hu_p.memWsp_univ.gagliardoEnergy_ne_top hE_top

end ReversedEmbeddingCounterexamples

end Papers.arxiv_2311_00218

end
end
