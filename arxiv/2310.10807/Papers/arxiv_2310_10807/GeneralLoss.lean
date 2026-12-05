module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antônio H. Ribeiro, Dave Zachariah, Francis
   Bach, Thomas B. Schön, "Regularization properties of adversarially-trained linear
   regression", arXiv:2310.10807 (v1), https://arxiv.org/abs/2310.10807. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2310_10807.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# General Convex Losses and Closed-Form Adversarial Risks

Rewriting theorems for adversarial risks with general convex loss functions in Banach spaces and
coordinate spaces (`thm:rewriting-adv-error`), regression and classification specializations, the
closed-form empirical and population adversarial squared-error risk formulas
(`thm:advtraining-closeform`), linear-map extensions (`thm:rewriting-adv-error-linmap` and
`thm:advtraining-closeform-proj-linmap`), and concrete `Fin 2` and `StrongDual ℝ ℝ` non-vacuity
witnesses, proved under standard Lean axioms.

## Main declarations

- **General convex loss rewriting**: `rewriting_adv_error`, `rewriting_adv_error_attained`,
  `isGreatest_rewriting_adv_error_coord`, `rewriting_adv_error_coord`.
- **Regression and classification specializations**: `rewriting_adv_error_regression`,
  `isGreatest_rewriting_adv_error_regression_coord`, `rewriting_adv_error_regression_coord`,
  `rewriting_adv_error_classification`, `isGreatest_rewriting_adv_error_classification_coord`,
  `rewriting_adv_error_classification_coord`.
- **Closed-form empirical & population risks**: `advtraining_closeform`, `advRisk_nonneg`,
  `convexOn_advRisk`, `popAdvRisk_eq_integral`.
- **Linear maps**: `isGreatest_rewriting_adv_error_linmap`, `rewriting_adv_error_linmap`,
  `advtraining_closeform_proj_linmap`, `advRiskLinMap_nonneg`, `convexOn_advRiskLinMap`.
- **Witnesses**: `generalLoss_finTwo_witness`, `rewriting_adv_error_real_witness`,
  `rewriting_adv_error_linmap_witness`.

## Source correspondence

- `thm:advtraining-closeform`, `eq:advtraining-closeform` (`main.tex:128-135`)
- `thm:rewriting-adv-error`, `eq:adversarial-risk`, Section 6 (`main.tex:531-557`)
- `thm:advtraining-closeform-proj-linmap`, `eq:advtraining-closeform-linmap` (`main.tex:734-741`)
- Appendix C.1 & C.2, `thm:rewriting-adv-error-linmap`, `eq:adversarial-risk-linmap`
  (`main.tex:1222-1252`)
-/

public section

noncomputable section

namespace Papers.arxiv_2310_10807

open Matrix MeasureTheory Set

/-! ### Private helper lemmas -/

private lemma continuous_of_convexOn_univ {L : ℝ → ℝ} (hL : ConvexOn ℝ Set.univ L) :
    Continuous L := by
  have hcont : ContinuousOn L Set.univ := by
    simpa only [interior_univ] using hL.continuousOn_interior
  exact continuousOn_univ.mp hcont

private lemma convexOn_abs_sub (y : ℝ) : ConvexOn ℝ Set.univ (fun z : ℝ ↦ |z - y|) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have hlin : a • z₁ + b • z₂ - y = a * (z₁ - y) + b * (z₂ - y) := by
    simp only [smul_eq_mul]
    calc
      a * z₁ + b * z₂ - y = a * z₁ + b * z₂ - (a + b) * y := by rw [hab, one_mul]
      _ = a * (z₁ - y) + b * (z₂ - y) := by ring
  calc
    |a • z₁ + b • z₂ - y| = |a * (z₁ - y) + b * (z₂ - y)| := by rw [hlin]
    _ ≤ |a * (z₁ - y)| + |b * (z₂ - y)| := abs_add_le _ _
    _ = a • |z₁ - y| + b • |z₂ - y| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul, smul_eq_mul]

private lemma image_abs_sub_univ (y : ℝ) :
    (fun z : ℝ ↦ |z - y|) '' Set.univ = Set.Ici (0 : ℝ) := by
  ext r
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ici]
  exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ abs_nonneg _, fun hr ↦ ⟨y + r, by simp [abs_of_nonneg hr]⟩⟩

private lemma convexOn_abs_sub_comp {ℓ : ℝ → ℝ} (hℓ_mono : MonotoneOn ℓ (Set.Ici 0))
    (hℓ_conv : ConvexOn ℝ (Set.Ici 0) ℓ) (y : ℝ) :
    ConvexOn ℝ Set.univ (fun z : ℝ ↦ ℓ |z - y|) := by
  have hconv_img : ConvexOn ℝ ((fun z : ℝ ↦ |z - y|) '' Set.univ) ℓ := by
    rw [image_abs_sub_univ y]
    exact hℓ_conv
  have hmono_img : MonotoneOn ℓ ((fun z : ℝ ↦ |z - y|) '' Set.univ) := by
    rw [image_abs_sub_univ y]
    exact hℓ_mono
  exact hconv_img.comp (convexOn_abs_sub y) hmono_img

private lemma max_abs_sub_eq_of_monotoneOn {ℓ : ℝ → ℝ} (hℓ_mono : MonotoneOn ℓ (Set.Ici 0))
    {a b : ℝ} (hb : 0 ≤ b) :
    max (ℓ |a - b|) (ℓ |a + b|) = ℓ (|a| + b) := by
  have h1 : |a - b| ≤ |a| + b := by
    simpa [abs_of_nonneg hb] using abs_sub a b
  have h2 : |a + b| ≤ |a| + b := by
    simpa [abs_of_nonneg hb] using abs_add_le a b
  have hsum_nonneg : 0 ≤ |a| + b := add_nonneg (abs_nonneg a) hb
  have hm1 : ℓ |a - b| ≤ ℓ (|a| + b) := hℓ_mono (abs_nonneg _) hsum_nonneg h1
  have hm2 : ℓ |a + b| ≤ ℓ (|a| + b) := hℓ_mono (abs_nonneg _) hsum_nonneg h2
  refine le_antisymm (max_le hm1 hm2) ?_
  rcases le_total 0 a with ha | ha
  · have heq : |a + b| = |a| + b := by
      rw [abs_of_nonneg (add_nonneg ha hb), abs_of_nonneg ha]
    exact heq ▸ le_max_right _ _
  · have heq : |a - b| = |a| + b := by
      have hsub : a - b ≤ 0 := sub_nonpos.mpr (ha.trans hb)
      rw [abs_of_nonpos hsub, abs_of_nonpos ha]
      ring
    exact heq ▸ le_max_left _ _

private lemma convexOn_sq_nonneg_comp {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hf0 : ∀ x, 0 ≤ f x) :
    ConvexOn ℝ Set.univ (fun x ↦ f x ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hle : f (a • x + b • y) ≤ a * f x + b * f y := by
    simpa only [smul_eq_mul] using hf.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hsq : f (a • x + b • y) ^ 2 ≤ (a * f x + b * f y) ^ 2 :=
    pow_le_pow_left₀ (hf0 _) hle 2
  have hexp : a * f x ^ 2 + b * f y ^ 2 - (a * f x + b * f y) ^ 2 =
      a * b * (f x - f y) ^ 2 := by
    calc
      a * f x ^ 2 + b * f y ^ 2 - (a * f x + b * f y) ^ 2
          = a * (a + b) * f x ^ 2 + b * (a + b) * f y ^ 2 - (a * f x + b * f y) ^ 2 := by
            rw [hab, mul_one, mul_one]
      _ = a * b * (f x - f y) ^ 2 := by ring
  have hquad : 0 ≤ a * b * (f x - f y) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  simp only [smul_eq_mul]
  linarith

private lemma convexOn_finset_sum {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) convex_univ
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x
      simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Section 1: General convex losses (`thm:rewriting-adv-error`) -/

section GeneralBanach

/-- **General adversarial loss rewriting (`thm:rewriting-adv-error`)**: for any normed space `E`,
convex loss `L : ℝ → ℝ`, `x : E`, `β : StrongDual ℝ E`, and `δ ≥ 0`, the worst-case adversarial
loss over `{Δx | ‖Δx‖ ≤ δ}` equals `max (L (β x - δ * ‖β‖)) (L (β x + δ * ‖β‖))`. -/
theorem rewriting_adv_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ → ℝ} (hL : ConvexOn ℝ Set.univ L) (x : E) (β : StrongDual ℝ E)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    sSup ((fun Δx : E ↦ L (β (x + Δx))) '' {Δx : E | ‖Δx‖ ≤ δ}) =
      max (L (β x - δ * ‖β‖)) (L (β x + δ * ‖β‖)) := by
  let S : Set ℝ := (fun Δx : E ↦ L (β (x + Δx))) '' {Δx : E | ‖Δx‖ ≤ δ}
  let M : ℝ := max (L (β x - δ * ‖β‖)) (L (β x + δ * ‖β‖))
  have hS_ne : S.Nonempty := ⟨L (β (x + 0)), 0, by simpa using hδ, rfl⟩
  have hS_ub : ∀ z ∈ S, z ≤ M := by
    rintro z ⟨Δx, hΔx, rfl⟩
    have hbd : |β Δx| ≤ δ * ‖β‖ := by
      rw [← Real.norm_eq_abs, mul_comm]
      exact (β.le_opNorm Δx).trans (mul_le_mul_of_nonneg_left hΔx (norm_nonneg β))
    have hmem : β (x + Δx) ∈ Set.Icc (β x - δ * ‖β‖) (β x + δ * ‖β‖) := by
      rw [map_add]
      have habs := abs_le.mp hbd
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    exact hL.le_max_of_mem_Icc (Set.mem_univ _) (Set.mem_univ _) hmem
  have hS_bdd : BddAbove S := ⟨M, hS_ub⟩
  refine le_antisymm (csSup_le hS_ne hS_ub) ?_
  by_cases hδ0 : δ = 0
  · subst hδ0
    simp
  by_cases hβ0 : ‖β‖ = 0
  · have hmem0 : L (β x) ∈ S := ⟨0, by simpa using hδ, by simp⟩
    simp only [hβ0, mul_zero, sub_zero, add_zero, max_self]
    exact le_csSup hS_bdd hmem0
  have hβ_pos : 0 < ‖β‖ := lt_of_le_of_ne (norm_nonneg β) (Ne.symm hβ0)
  have hL_cont : Continuous L := continuous_of_convexOn_univ hL
  let rseq : ℕ → ℝ := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) * ‖β‖
  have hr_pos : ∀ n : ℕ, 0 < rseq n ∧ rseq n < ‖β‖ := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
      have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hn
      linarith
    have h2 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr (by linarith)
      linarith
    exact ⟨mul_pos h1 hβ_pos, (mul_lt_iff_lt_one_left hβ_pos).mpr h2⟩
  have hr_mem : ∀ n : ℕ,
      L (β x + δ * rseq n) ≤ sSup S ∧ L (β x - δ * rseq n) ≤ sSup S := fun n ↦ by
    obtain ⟨hr0, hrlt⟩ := hr_pos n
    obtain ⟨v, hv_lt, hrv⟩ := β.exists_lt_apply_of_lt_opNorm hrlt
    let v' : E := if 0 ≤ β v then v else -v
    have hv'_norm : ‖v'‖ < 1 := by
      dsimp [v']
      split_ifs <;> simpa using hv_lt
    have hv'_val : rseq n < β v' := by
      dsimp [v']
      split_ifs with h
      · simpa [Real.norm_eq_abs, abs_of_nonneg h] using hrv
      · have hlt : β v < 0 := lt_of_not_ge h
        simpa [Real.norm_eq_abs, abs_of_neg hlt] using hrv
    have hv'_pos : 0 < β v' := hr0.trans hv'_val
    let t : ℝ := δ * rseq n / β v'
    have ht_nonneg : 0 ≤ t := div_nonneg (mul_nonneg hδ hr0.le) hv'_pos.le
    have ht_le : t ≤ δ := by
      have hdiv : rseq n / β v' ≤ 1 := (div_le_one hv'_pos).mpr hv'_val.le
      calc
        t = δ * (rseq n / β v') := by ring
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hdiv hδ
        _ = δ := mul_one δ
    let Δx : E := t • v'
    have hΔx_norm : ‖Δx‖ ≤ δ := by
      rw [norm_smul, Real.norm_of_nonneg ht_nonneg]
      calc
        t * ‖v'‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hv'_norm.le ht_nonneg
        _ = t := mul_one t
        _ ≤ δ := ht_le
    have hΔx_val : β Δx = δ * rseq n := by
      simp only [Δx, map_smul, smul_eq_mul, t]
      field_simp [hv'_pos.ne']
    have hpos_mem : L (β x + δ * rseq n) ∈ S :=
      ⟨Δx, hΔx_norm, by dsimp only; rw [map_add, hΔx_val]⟩
    have hneg_mem : L (β x - δ * rseq n) ∈ S :=
      ⟨-Δx, by simpa using hΔx_norm,
        by dsimp only; rw [map_add, map_neg, hΔx_val, ← sub_eq_add_neg]⟩
    exact ⟨le_csSup hS_bdd hpos_mem, le_csSup hS_bdd hneg_mem⟩
  have hr_tend : Filter.Tendsto rseq Filter.atTop (nhds ‖β‖) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [rseq] using h0.mul tendsto_const_nhds
  have hplus_tend : Filter.Tendsto (fun n : ℕ ↦ L (β x + δ * rseq n))
      Filter.atTop (nhds (L (β x + δ * ‖β‖))) :=
    hL_cont.continuousAt.tendsto.comp
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hr_tend))
  have hminus_tend : Filter.Tendsto (fun n : ℕ ↦ L (β x - δ * rseq n))
      Filter.atTop (nhds (L (β x - δ * ‖β‖))) :=
    hL_cont.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hr_tend))
  have hplus_le : L (β x + δ * ‖β‖) ≤ sSup S :=
    le_of_tendsto hplus_tend (Filter.Eventually.of_forall fun n ↦ (hr_mem n).1)
  have hminus_le : L (β x - δ * ‖β‖) ≤ sSup S :=
    le_of_tendsto hminus_tend (Filter.Eventually.of_forall fun n ↦ (hr_mem n).2)
  exact max_le hminus_le hplus_le

/-- Finite-dimensional attainment of `thm:rewriting-adv-error`: when `FiniteDimensional ℝ E`,
the adversarial supremum over `{Δx | ‖Δx‖ ≤ δ}` is attained and witnesses `IsGreatest`. -/
theorem rewriting_adv_error_attained {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : ℝ → ℝ} (hL : ConvexOn ℝ Set.univ L)
    (x : E) (β : StrongDual ℝ E) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsGreatest ((fun Δx : E ↦ L (β (x + Δx))) '' {Δx : E | ‖Δx‖ ≤ δ})
      (max (L (β x - δ * ‖β‖)) (L (β x + δ * ‖β‖))) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hball_eq : {Δx : E | ‖Δx‖ ≤ δ} = Metric.closedBall (0 : E) δ := by
    ext Δx
    simp [Metric.mem_closedBall, dist_zero_right]
  have hcomp : IsCompact {Δx : E | ‖Δx‖ ≤ δ} := by
    rw [hball_eq]
    exact isCompact_closedBall (0 : E) δ
  have hne : {Δx : E | ‖Δx‖ ≤ δ}.Nonempty := ⟨0, by simpa using hδ⟩
  have hcont : Continuous (fun Δx : E ↦ L (β (x + Δx))) :=
    (continuous_of_convexOn_univ hL).comp (β.continuous.comp (continuous_const.add continuous_id))
  obtain ⟨Δx₀, hΔx₀_mem, hsup_eq, hmax⟩ :=
    hcomp.exists_sSup_image_eq_and_ge hne hcont.continuousOn
  have heq : max (L (β x - δ * ‖β‖)) (L (β x + δ * ‖β‖)) = L (β (x + Δx₀)) := by
    rw [← rewriting_adv_error hL x β hδ, hsup_eq]
  rw [heq]
  refine ⟨⟨Δx₀, hΔx₀_mem, rfl⟩, ?_⟩
  rintro _ ⟨Δx, hΔx, rfl⟩
  exact hmax Δx hΔx

end GeneralBanach

section CoordinateGeneral

/-- Coordinate-space attainment for `thm:rewriting-adv-error` under an arbitrary definite
seminorm `ν` on `p → ℝ`. -/
theorem isGreatest_rewriting_adv_error_coord {p : Type*} [Fintype p]
    (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ Set.univ L) (x β : p → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsGreatest ((fun Δx : p → ℝ ↦ L ((x + Δx) ⬝ᵥ β)) '' {Δx : p → ℝ | ν Δx ≤ δ})
      (max (L (x ⬝ᵥ β - δ * Seminorm.coordDual ν hν β))
        (L (x ⬝ᵥ β + δ * Seminorm.coordDual ν hν β))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u, hu_norm, hu_eq⟩ := Seminorm.exists_dotProduct_eq_coordDual hν β
    have hdu_norm : ν (δ • u) ≤ δ := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg hδ]
      exact mul_le_of_le_one_right hδ hu_norm
    have hdu_dot : (δ • u) ⬝ᵥ β = δ * Seminorm.coordDual ν hν β := by
      rw [smul_dotProduct, smul_eq_mul, dotProduct_comm u β, hu_eq]
    rcases le_total (L (x ⬝ᵥ β - δ * Seminorm.coordDual ν hν β))
        (L (x ⬝ᵥ β + δ * Seminorm.coordDual ν hν β)) with hle | hge
    · refine ⟨δ • u, hdu_norm, ?_⟩
      dsimp only
      rw [add_dotProduct, hdu_dot]
      exact (max_eq_right hle).symm
    · refine ⟨-(δ • u), ?_, ?_⟩
      · change ν (-(δ • u)) ≤ δ
        rw [map_neg_eq_map]
        exact hdu_norm
      · dsimp only
        rw [add_dotProduct, neg_dotProduct, hdu_dot, ← sub_eq_add_neg]
        exact (max_eq_left hge).symm
  · rintro z ⟨Δx, hΔx, rfl⟩
    have hbd : |Δx ⬝ᵥ β| ≤ δ * Seminorm.coordDual ν hν β :=
      (Seminorm.abs_dotProduct_le_mul_coordDual ν hν Δx β).trans
        (mul_le_mul_of_nonneg_right hΔx (apply_nonneg (Seminorm.coordDual ν hν) β))
    have hmem : (x + Δx) ⬝ᵥ β ∈ Set.Icc (x ⬝ᵥ β - δ * Seminorm.coordDual ν hν β)
        (x ⬝ᵥ β + δ * Seminorm.coordDual ν hν β) := by
      rw [add_dotProduct]
      have habs := abs_le.mp hbd
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    exact hL.le_max_of_mem_Icc (Set.mem_univ _) (Set.mem_univ _) hmem

/-- Coordinate-space supremum identity for `thm:rewriting-adv-error` under a definite seminorm
`ν` on `p → ℝ`. -/
theorem rewriting_adv_error_coord {p : Type*} [Fintype p]
    (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ Set.univ L) (x β : p → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    sSup ((fun Δx : p → ℝ ↦ L ((x + Δx) ⬝ᵥ β)) '' {Δx : p → ℝ | ν Δx ≤ δ}) =
      max (L (x ⬝ᵥ β - δ * Seminorm.coordDual ν hν β))
        (L (x ⬝ᵥ β + δ * Seminorm.coordDual ν hν β)) :=
  (isGreatest_rewriting_adv_error_coord ν hν hL x β hδ).csSup_eq

end CoordinateGeneral

/-! ### Section 2: Regression and classification specializations (`main.tex:547-550`) -/

section Specializations

/-- **Regression specialization (`main.tex:547-548`)** in a normed space: for monotone convex
`ℓ` on `[0, ∞)`, `sup_{‖Δx‖ ≤ δ} ℓ(|β(x + Δx) - y|) = ℓ(|y - β x| + δ ‖β‖)`. -/
theorem rewriting_adv_error_regression {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℓ : ℝ → ℝ} (hℓ_mono : MonotoneOn ℓ (Set.Ici 0)) (hℓ_conv : ConvexOn ℝ (Set.Ici 0) ℓ)
    (y : ℝ) (x : E) (β : StrongDual ℝ E) {δ : ℝ} (hδ : 0 ≤ δ) :
    sSup ((fun Δx : E ↦ ℓ |β (x + Δx) - y|) '' {Δx : E | ‖Δx‖ ≤ δ}) =
      ℓ (|y - β x| + δ * ‖β‖) := by
  have hrew := rewriting_adv_error (convexOn_abs_sub_comp hℓ_mono hℓ_conv y) x β hδ
  have hmax : max (ℓ |β x - δ * ‖β‖ - y|) (ℓ |β x + δ * ‖β‖ - y|) =
      ℓ (|y - β x| + δ * ‖β‖) := by
    have h1 : β x - δ * ‖β‖ - y = (β x - y) - δ * ‖β‖ := by ring
    have h2 : β x + δ * ‖β‖ - y = (β x - y) + δ * ‖β‖ := by ring
    rw [h1, h2, max_abs_sub_eq_of_monotoneOn hℓ_mono (mul_nonneg hδ (norm_nonneg β)),
      abs_sub_comm]
  exact hrew.trans hmax

/-- Coordinate-space attainment for the regression specialization of `thm:rewriting-adv-error`. -/
theorem isGreatest_rewriting_adv_error_regression_coord {p : Type*} [Fintype p]
    (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite)
    {ℓ : ℝ → ℝ} (hℓ_mono : MonotoneOn ℓ (Set.Ici 0)) (hℓ_conv : ConvexOn ℝ (Set.Ici 0) ℓ)
    (y : ℝ) (x β : p → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsGreatest ((fun Δx : p → ℝ ↦ ℓ |(x + Δx) ⬝ᵥ β - y|) '' {Δx : p → ℝ | ν Δx ≤ δ})
      (ℓ (|y - x ⬝ᵥ β| + δ * Seminorm.coordDual ν hν β)) := by
  have hrew := isGreatest_rewriting_adv_error_coord ν hν
    (convexOn_abs_sub_comp hℓ_mono hℓ_conv y) x β hδ
  have hmax : max (ℓ |x ⬝ᵥ β - δ * Seminorm.coordDual ν hν β - y|)
      (ℓ |x ⬝ᵥ β + δ * Seminorm.coordDual ν hν β - y|) =
      ℓ (|y - x ⬝ᵥ β| + δ * Seminorm.coordDual ν hν β) := by
    have h1 : x ⬝ᵥ β - δ * Seminorm.coordDual ν hν β - y =
        (x ⬝ᵥ β - y) - δ * Seminorm.coordDual ν hν β := by ring
    have h2 : x ⬝ᵥ β + δ * Seminorm.coordDual ν hν β - y =
        (x ⬝ᵥ β - y) + δ * Seminorm.coordDual ν hν β := by ring
    rw [h1, h2, max_abs_sub_eq_of_monotoneOn hℓ_mono
      (mul_nonneg hδ (apply_nonneg (Seminorm.coordDual ν hν) β)), abs_sub_comm]
  exact hmax ▸ hrew

/-- Coordinate-space regression specialization (`main.tex:547-548`):
`sup_{ν(Δx) ≤ δ} ℓ(|(x + Δx) ⬝ᵥ β - y|) = ℓ(|y - x ⬝ᵥ β| + δ * coordDual ν hν β)`. -/
theorem rewriting_adv_error_regression_coord {p : Type*} [Fintype p]
    (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite)
    {ℓ : ℝ → ℝ} (hℓ_mono : MonotoneOn ℓ (Set.Ici 0)) (hℓ_conv : ConvexOn ℝ (Set.Ici 0) ℓ)
    (y : ℝ) (x β : p → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    sSup ((fun Δx : p → ℝ ↦ ℓ |(x + Δx) ⬝ᵥ β - y|) '' {Δx : p → ℝ | ν Δx ≤ δ}) =
      ℓ (|y - x ⬝ᵥ β| + δ * Seminorm.coordDual ν hν β) :=
  (isGreatest_rewriting_adv_error_regression_coord ν hν hℓ_mono hℓ_conv y x β hδ).csSup_eq

/-- **Classification specialization (`main.tex:549-550`)** in a normed space: for `y ∈ {1, -1}`
and antitone convex `ℓ : ℝ → ℝ`, `sup_{‖Δx‖ ≤ δ} ℓ(y * β(x + Δx)) = ℓ(y * β x - δ ‖β‖)`. -/
theorem rewriting_adv_error_classification {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℝ} (hy : y = 1 ∨ y = -1) {ℓ : ℝ → ℝ} (hℓ_anti : Antitone ℓ)
    (hℓ_conv : ConvexOn ℝ Set.univ ℓ) (x : E) (β : StrongDual ℝ E) {δ : ℝ} (hδ : 0 ≤ δ) :
    sSup ((fun Δx : E ↦ ℓ (y * β (x + Δx))) '' {Δx : E | ‖Δx‖ ≤ δ}) =
      ℓ (y * β x - δ * ‖β‖) := by
  have hL_conv : ConvexOn ℝ Set.univ (fun z : ℝ ↦ ℓ (y * z)) := by
    simpa [Function.comp_def, smul_eq_mul] using
      hℓ_conv.comp_linearMap (y • LinearMap.id (R := ℝ) (M := ℝ))
  have hrew := rewriting_adv_error hL_conv x β hδ
  have hb : 0 ≤ δ * ‖β‖ := mul_nonneg hδ (norm_nonneg β)
  refine hrew.trans ?_
  rcases hy with rfl | rfl
  · simp only [one_mul]
    exact max_eq_left (hℓ_anti (by linarith))
  · simp only [neg_one_mul]
    have hle : -(β x + δ * ‖β‖) ≤ -(β x - δ * ‖β‖) := by linarith
    have hmax : max (ℓ (-(β x - δ * ‖β‖))) (ℓ (-(β x + δ * ‖β‖))) = ℓ (-(β x + δ * ‖β‖)) :=
      max_eq_right (hℓ_anti hle)
    rw [hmax]
    congr 1
    ring

/-- Coordinate-space attainment for the classification specialization of
`thm:rewriting-adv-error`. -/
theorem isGreatest_rewriting_adv_error_classification_coord {p : Type*} [Fintype p]
    (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite)
    {y : ℝ} (hy : y = 1 ∨ y = -1) {ℓ : ℝ → ℝ} (hℓ_anti : Antitone ℓ)
    (hℓ_conv : ConvexOn ℝ Set.univ ℓ) (x β : p → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsGreatest ((fun Δx : p → ℝ ↦ ℓ (y * ((x + Δx) ⬝ᵥ β))) '' {Δx : p → ℝ | ν Δx ≤ δ})
      (ℓ (y * (x ⬝ᵥ β) - δ * Seminorm.coordDual ν hν β)) := by
  have hL_conv : ConvexOn ℝ Set.univ (fun z : ℝ ↦ ℓ (y * z)) := by
    simpa [Function.comp_def, smul_eq_mul] using
      hℓ_conv.comp_linearMap (y • LinearMap.id (R := ℝ) (M := ℝ))
  have hrew := isGreatest_rewriting_adv_error_coord ν hν hL_conv x β hδ
  have hb : 0 ≤ δ * Seminorm.coordDual ν hν β :=
    mul_nonneg hδ (apply_nonneg (Seminorm.coordDual ν hν) β)
  have hmax : max (ℓ (y * (x ⬝ᵥ β - δ * Seminorm.coordDual ν hν β)))
      (ℓ (y * (x ⬝ᵥ β + δ * Seminorm.coordDual ν hν β))) =
      ℓ (y * (x ⬝ᵥ β) - δ * Seminorm.coordDual ν hν β) := by
    rcases hy with rfl | rfl
    · simp only [one_mul]
      exact max_eq_left (hℓ_anti (by linarith))
    · simp only [neg_one_mul]
      have hle : -(x ⬝ᵥ β + δ * Seminorm.coordDual ν hν β) ≤
          -(x ⬝ᵥ β - δ * Seminorm.coordDual ν hν β) := by linarith
      rw [max_eq_right (hℓ_anti hle)]
      congr 1
      ring
  exact hmax ▸ hrew

/-- Coordinate-space classification specialization (`main.tex:549-550`):
`sup_{ν(Δx) ≤ δ} ℓ(y * ((x + Δx) ⬝ᵥ β)) = ℓ(y * (x ⬝ᵥ β) - δ * coordDual ν hν β)`. -/
theorem rewriting_adv_error_classification_coord {p : Type*} [Fintype p]
    (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite)
    {y : ℝ} (hy : y = 1 ∨ y = -1) {ℓ : ℝ → ℝ} (hℓ_anti : Antitone ℓ)
    (hℓ_conv : ConvexOn ℝ Set.univ ℓ) (x β : p → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    sSup ((fun Δx : p → ℝ ↦ ℓ (y * ((x + Δx) ⬝ᵥ β))) '' {Δx : p → ℝ | ν Δx ≤ δ}) =
      ℓ (y * (x ⬝ᵥ β) - δ * Seminorm.coordDual ν hν β) :=
  (isGreatest_rewriting_adv_error_classification_coord ν hν hy hℓ_anti hℓ_conv x β hδ).csSup_eq

end Specializations

/-! ### Section 3: Closed-form empirical and population adversarial risks -/

section ClosedFormRisks

private lemma monotoneOn_sq_Ici : MonotoneOn (fun z : ℝ ↦ z ^ 2) (Set.Ici 0) :=
  fun _ ha _ _ hab ↦ pow_le_pow_left₀ ha hab 2

private lemma convexOn_sq_Ici : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun z : ℝ ↦ z ^ 2) :=
  convexOn_pow 2

/-- **Dual formulation of adversarial squared-error risk (`thm:advtraining-closeform`)**:
for `δ ≥ 0` and definite seminorm `ν`,
`advRisk X y δ ν β = (Fintype.card m : ℝ)⁻¹ * ∑ i, (|y i - X i ⬝ᵥ β| + δ * coordDual ν hν β)²`.
-/
theorem advtraining_closeform {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) (y : m → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite) (β : p → ℝ) :
    advRisk X y δ ν β =
      (Fintype.card m : ℝ)⁻¹ *
        ∑ i : m, (|y i - X i ⬝ᵥ β| + δ * Seminorm.coordDual ν hν β) ^ 2 := by
  rw [advRisk_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [abs_sub_comm (y i)] using
    rewriting_adv_error_regression_coord ν hν monotoneOn_sq_Ici convexOn_sq_Ici
      (y i) (X i) β hδ

/-- Nonnegativity of `advRisk X y δ ν β` for `δ ≥ 0` and definite `ν`. -/
theorem advRisk_nonneg {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) (y : m → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite) (β : p → ℝ) :
    0 ≤ advRisk X y δ ν β := by
  rw [advtraining_closeform X y hδ ν hν β]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Convexity of `advRisk X y δ ν` on `p → ℝ` for `δ ≥ 0` and definite `ν`. -/
theorem convexOn_advRisk {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) (y : m → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite) :
    ConvexOn ℝ Set.univ (advRisk X y δ ν) := by
  have heq : advRisk X y δ ν = fun β : p → ℝ ↦
      (Fintype.card m : ℝ)⁻¹ *
        ∑ i : m, (|y i - X i ⬝ᵥ β| + δ * Seminorm.coordDual ν hν β) ^ 2 :=
    funext fun β ↦ advtraining_closeform X y hδ ν hν β
  rw [heq]
  have hterm : ∀ i : m, ConvexOn ℝ Set.univ
      (fun β : p → ℝ ↦ (|y i - X i ⬝ᵥ β| + δ * Seminorm.coordDual ν hν β) ^ 2) := by
    intro i
    have hres : ConvexOn ℝ Set.univ (fun β : p → ℝ ↦ |y i - X i ⬝ᵥ β|) := by
      refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
      have hlin : y i - X i ⬝ᵥ (a • β₁ + b • β₂) =
          a * (y i - X i ⬝ᵥ β₁) + b * (y i - X i ⬝ᵥ β₂) := by
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        calc
          y i - (a * (X i ⬝ᵥ β₁) + b * (X i ⬝ᵥ β₂))
              = (a + b) * y i - (a * (X i ⬝ᵥ β₁) + b * (X i ⬝ᵥ β₂)) := by rw [hab, one_mul]
          _ = a * (y i - X i ⬝ᵥ β₁) + b * (y i - X i ⬝ᵥ β₂) := by ring
      calc
        |y i - X i ⬝ᵥ (a • β₁ + b • β₂)|
            = |a * (y i - X i ⬝ᵥ β₁) + b * (y i - X i ⬝ᵥ β₂)| := by rw [hlin]
        _ ≤ |a * (y i - X i ⬝ᵥ β₁)| + |b * (y i - X i ⬝ᵥ β₂)| := abs_add_le _ _
        _ = a • |y i - X i ⬝ᵥ β₁| + b • |y i - X i ⬝ᵥ β₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul, smul_eq_mul]
    have hdual : ConvexOn ℝ Set.univ (fun β : p → ℝ ↦ δ * Seminorm.coordDual ν hν β) := by
      simpa only [smul_eq_mul] using (Seminorm.coordDual ν hν).convexOn.smul hδ
    have hsum : ConvexOn ℝ Set.univ
        (fun β : p → ℝ ↦ |y i - X i ⬝ᵥ β| + δ * Seminorm.coordDual ν hν β) :=
      hres.add hdual
    have hnn : ∀ β : p → ℝ, 0 ≤ |y i - X i ⬝ᵥ β| + δ * Seminorm.coordDual ν hν β := fun β ↦
      add_nonneg (abs_nonneg _) (mul_nonneg hδ (apply_nonneg (Seminorm.coordDual ν hν) β))
    exact convexOn_sq_nonneg_comp hsum hnn
  have hsum_m := convexOn_finset_sum (Finset.univ : Finset m) fun i _ ↦ hterm i
  simpa only [smul_eq_mul] using hsum_m.smul (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card m)))

/-- **Closed-form population adversarial risk (`main.tex:637`)**:
`popAdvRisk μ δ ν β = ∫ xy, (|xy.2 - xy.1 ⬝ᵥ β| + δ * coordDual ν hν β)² ∂μ`. -/
theorem popAdvRisk_eq_integral {p : Type*} [Fintype p]
    (μ : Measure ((p → ℝ) × ℝ)) {δ : ℝ} (hδ : 0 ≤ δ)
    (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite) (β : p → ℝ) :
    popAdvRisk μ δ ν β =
      ∫ xy : (p → ℝ) × ℝ, (|xy.2 - xy.1 ⬝ᵥ β| + δ * Seminorm.coordDual ν hν β) ^ 2 ∂μ := by
  rw [popAdvRisk_apply]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun xy ↦ ?_)
  dsimp only
  have hinner :
      (fun Δx : p → ℝ ↦ (xy.2 - (xy.1 + Δx) ⬝ᵥ β) ^ 2) =
        fun Δx : p → ℝ ↦ |(xy.1 + Δx) ⬝ᵥ β - xy.2| ^ 2 := by
    ext Δx
    rw [abs_sub_comm, sq_abs]
  rw [hinner]
  exact rewriting_adv_error_regression_coord ν hν monotoneOn_sq_Ici convexOn_sq_Ici
    xy.2 xy.1 β hδ

end ClosedFormRisks

/-! ### Section 4: Linear maps and random projections -/

section LinearMaps

/-- Attainment form of `thm:rewriting-adv-error-linmap` (`main.tex:1243-1250`). -/
theorem isGreatest_rewriting_adv_error_linmap {p d : Type*} [Fintype p] [Fintype d]
    (ν : Seminorm ℝ (d → ℝ)) (hν : ν.IsDefinite)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ Set.univ L) (S : Matrix p d ℝ)
    (x : d → ℝ) (β : p → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsGreatest
      ((fun Δx : d → ℝ ↦ L ((x + Δx) ⬝ᵥ (Sᵀ *ᵥ β))) '' {Δx : d → ℝ | ν Δx ≤ δ})
      (max (L (x ⬝ᵥ (Sᵀ *ᵥ β) - δ * Seminorm.coordDual ν hν (Sᵀ *ᵥ β)))
        (L (x ⬝ᵥ (Sᵀ *ᵥ β) + δ * Seminorm.coordDual ν hν (Sᵀ *ᵥ β)))) :=
  isGreatest_rewriting_adv_error_coord ν hν hL x (Sᵀ *ᵥ β) hδ

/-- **General loss rewriting under a linear map (`thm:rewriting-adv-error-linmap`)**. -/
theorem rewriting_adv_error_linmap {p d : Type*} [Fintype p] [Fintype d]
    (ν : Seminorm ℝ (d → ℝ)) (hν : ν.IsDefinite)
    {L : ℝ → ℝ} (hL : ConvexOn ℝ Set.univ L) (S : Matrix p d ℝ)
    (x : d → ℝ) (β : p → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    sSup ((fun Δx : d → ℝ ↦ L ((x + Δx) ⬝ᵥ (Sᵀ *ᵥ β))) '' {Δx : d → ℝ | ν Δx ≤ δ}) =
      max (L (x ⬝ᵥ (Sᵀ *ᵥ β) - δ * Seminorm.coordDual ν hν (Sᵀ *ᵥ β)))
        (L (x ⬝ᵥ (Sᵀ *ᵥ β) + δ * Seminorm.coordDual ν hν (Sᵀ *ᵥ β))) :=
  rewriting_adv_error_coord ν hν hL x (Sᵀ *ᵥ β) hδ

/-- **Dual formulation for linear maps (`thm:advtraining-closeform-proj-linmap`)**:
`advRiskLinMap S X y δ ν β` equals
`(Fintype.card m : ℝ)⁻¹ * ∑ i, (|y i - X i ⬝ᵥ (Sᵀ *ᵥ β)| + δ * coordDual ν hν (Sᵀ *ᵥ β))²`. -/
theorem advtraining_closeform_proj_linmap {m p d : Type*} [Fintype m] [Fintype p] [Fintype d]
    (S : Matrix p d ℝ) (X : Matrix m d ℝ) (y : m → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ν : Seminorm ℝ (d → ℝ)) (hν : ν.IsDefinite) (β : p → ℝ) :
    advRiskLinMap S X y δ ν β =
      (Fintype.card m : ℝ)⁻¹ *
        ∑ i : m, (|y i - X i ⬝ᵥ (Sᵀ *ᵥ β)| + δ * Seminorm.coordDual ν hν (Sᵀ *ᵥ β)) ^ 2 :=
  (advRiskLinMap_eq_advRisk S X y δ ν β).trans (advtraining_closeform X y hδ ν hν (Sᵀ *ᵥ β))

/-- Nonnegativity of `advRiskLinMap S X y δ ν β` for `δ ≥ 0` and definite `ν`. -/
theorem advRiskLinMap_nonneg {m p d : Type*} [Fintype m] [Fintype p] [Fintype d]
    (S : Matrix p d ℝ) (X : Matrix m d ℝ) (y : m → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ν : Seminorm ℝ (d → ℝ)) (hν : ν.IsDefinite) (β : p → ℝ) :
    0 ≤ advRiskLinMap S X y δ ν β :=
  (advRiskLinMap_eq_advRisk S X y δ ν β).symm ▸ advRisk_nonneg X y hδ ν hν (Sᵀ *ᵥ β)

/-- Convexity of `advRiskLinMap S X y δ ν` on `p → ℝ` for `δ ≥ 0` and definite `ν`. -/
theorem convexOn_advRiskLinMap {m p d : Type*} [Fintype m] [Fintype p] [Fintype d]
    (S : Matrix p d ℝ) (X : Matrix m d ℝ) (y : m → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ν : Seminorm ℝ (d → ℝ)) (hν : ν.IsDefinite) :
    ConvexOn ℝ Set.univ (advRiskLinMap S X y δ ν) := by
  have heq : advRiskLinMap S X y δ ν =
      (advRisk X y δ ν) ∘ (Matrix.mulVecLin Sᵀ) := by
    ext β
    exact advRiskLinMap_eq_advRisk S X y δ ν β
  rw [heq]
  simpa only [Set.preimage_univ] using
    (convexOn_advRisk X y hδ ν hν).comp_linearMap (Matrix.mulVecLin Sᵀ)

end LinearMaps

/-! ### Section 5: Non-vacuity witnesses -/

section Witnesses

/-- Concrete `Fin 2` non-vacuity witness evaluating `advRisk`, `advRiskLinMap`, regression
squared-loss rewriting, and classification hinge-loss rewriting under `ℓ^∞` perturbations. -/
theorem generalLoss_finTwo_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 2, -1]
    let y : Fin 2 → ℝ := ![1, 10]
    let β : Fin 2 → ℝ := ![3, -4]
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]
    let ν := Seminorm.lInfCoord (Fin 2)
    advRisk X y 1 ν β = 65 ∧
      advRiskLinMap S X y 1 ν β = 145 ∧
      sSup ((fun Δx : Fin 2 → ℝ ↦ |(![(1 : ℝ), 1] + Δx) ⬝ᵥ β - 1| ^ 2) ''
        {Δx : Fin 2 → ℝ | ν Δx ≤ 1}) = 81 ∧
      sSup ((fun Δx : Fin 2 → ℝ ↦ max (0 : ℝ) (1 - (-1 : ℝ) * ((![(1 : ℝ), 1] + Δx) ⬝ᵥ β))) ''
        {Δx : Fin 2 → ℝ | ν Δx ≤ 1}) = 7 := by
  intro X y β S ν
  have hν := Seminorm.isDefinite_lInfCoord (Fin 2)
  have hdual_eq : Seminorm.coordDual ν hν = Seminorm.l1Coord (Fin 2) :=
    Seminorm.coordDual_lInfCoord (Fin 2)
  have hβ_norm : Seminorm.coordDual ν hν β = 7 := by
    rw [hdual_eq, Seminorm.l1Coord_apply, Fin.sum_univ_two]
    norm_num [β]
  have hSβ_norm : Seminorm.coordDual ν hν (Sᵀ *ᵥ β) = 5 := by
    rw [hdual_eq, Seminorm.l1Coord_apply, Fin.sum_univ_two]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, S, β]
    norm_num
  have hadv : advRisk X y 1 ν β = 65 := by
    rw [advtraining_closeform X y zero_le_one ν hν β, hβ_norm, Fintype.card_fin, Fin.sum_univ_two]
    simp [dotProduct, Fin.sum_univ_two, X, y, β]
    norm_num
  have hlin : advRiskLinMap S X y 1 ν β = 145 := by
    rw [advtraining_closeform_proj_linmap S X y zero_le_one ν hν β, hSβ_norm, Fintype.card_fin,
      Fin.sum_univ_two]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, S, X, y, β]
    norm_num
  have hreg : sSup ((fun Δx : Fin 2 → ℝ ↦ |(![(1 : ℝ), 1] + Δx) ⬝ᵥ β - 1| ^ 2) ''
      {Δx : Fin 2 → ℝ | ν Δx ≤ 1}) = 81 := by
    rw [rewriting_adv_error_regression_coord ν hν monotoneOn_sq_Ici convexOn_sq_Ici 1
      ![(1 : ℝ), 1] β zero_le_one, hβ_norm]
    simp [dotProduct, Fin.sum_univ_two, β]
    norm_num
  have hhinge_conv : ConvexOn ℝ Set.univ (fun z : ℝ ↦ max (0 : ℝ) (1 - z)) := by
    have haff : ConvexOn ℝ Set.univ (fun z : ℝ ↦ 1 - z) := by
      refine ⟨convex_univ, fun z₁ _ z₂ _ a b _ _ hab ↦ ?_⟩
      simp only [smul_eq_mul]
      calc
        1 - (a * z₁ + b * z₂) = (a + b) * 1 - (a * z₁ + b * z₂) := by rw [hab, one_mul]
        _ ≤ a * (1 - z₁) + b * (1 - z₂) := by linarith
    exact (convexOn_const (0 : ℝ) convex_univ).sup haff
  have hhinge_anti : Antitone (fun z : ℝ ↦ max (0 : ℝ) (1 - z)) := fun z₁ z₂ h ↦
    max_le_max_left 0 (sub_le_sub_left h 1)
  have hcls : sSup ((fun Δx : Fin 2 → ℝ ↦
      max (0 : ℝ) (1 - (-1 : ℝ) * ((![(1 : ℝ), 1] + Δx) ⬝ᵥ β))) ''
      {Δx : Fin 2 → ℝ | ν Δx ≤ 1}) = 7 := by
    rw [rewriting_adv_error_classification_coord ν hν (Or.inr rfl) hhinge_anti hhinge_conv
      ![(1 : ℝ), 1] β zero_le_one, hβ_norm]
    simp [dotProduct, Fin.sum_univ_two, β]
    norm_num
  exact ⟨hadv, hlin, hreg, hcls⟩

/-- Concrete Banach-space witness on `StrongDual ℝ ℝ` evaluating both `rewriting_adv_error` and
`rewriting_adv_error_attained`. -/
theorem rewriting_adv_error_real_witness :
    let β : StrongDual ℝ ℝ := (3 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let L : ℝ → ℝ := fun z ↦ z ^ 2
    sSup ((fun Δx : ℝ ↦ L (β (2 + Δx))) '' {Δx : ℝ | ‖Δx‖ ≤ 1}) = 81 ∧
      IsGreatest ((fun Δx : ℝ ↦ L (β (2 + Δx))) '' {Δx : ℝ | ‖Δx‖ ≤ 1}) 81 := by
  intro β L
  have hL : ConvexOn ℝ Set.univ L := Even.convexOn_pow (by decide : Even 2)
  have hβ_norm : ‖β‖ = 3 := by
    dsimp [β]
    rw [norm_smul, ContinuousLinearMap.norm_id, Real.norm_of_nonneg (by norm_num), mul_one]
  have hmax : max (L (β 2 - 1 * ‖β‖)) (L (β 2 + 1 * ‖β‖)) = 81 := by
    have hβ2 : β 2 = 6 := by simp [β]; norm_num
    rw [hβ2, hβ_norm]
    dsimp [L]
    norm_num
  refine ⟨?_, ?_⟩
  · exact (rewriting_adv_error hL 2 β zero_le_one).trans hmax
  · exact hmax ▸ rewriting_adv_error_attained hL 2 β zero_le_one

/-- Concrete `Fin 2` linear-map witness evaluating `rewriting_adv_error_linmap` and
`isGreatest_rewriting_adv_error_linmap` (`thm:rewriting-adv-error-linmap`). -/
theorem rewriting_adv_error_linmap_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]
    let x : Fin 2 → ℝ := ![1, 1]
    let β : Fin 2 → ℝ := ![3, -4]
    let ν := Seminorm.lInfCoord (Fin 2)
    let L : ℝ → ℝ := fun z ↦ z ^ 2
    sSup ((fun Δx : Fin 2 → ℝ ↦ L ((x + Δx) ⬝ᵥ (Sᵀ *ᵥ β))) '' {Δx : Fin 2 → ℝ | ν Δx ≤ 1}) =
        100 ∧
      IsGreatest
        ((fun Δx : Fin 2 → ℝ ↦ L ((x + Δx) ⬝ᵥ (Sᵀ *ᵥ β))) '' {Δx : Fin 2 → ℝ | ν Δx ≤ 1})
        100 := by
  intro S x β ν L
  have hν := Seminorm.isDefinite_lInfCoord (Fin 2)
  have hL : ConvexOn ℝ Set.univ L := Even.convexOn_pow (by decide : Even 2)
  have hSβ_norm : Seminorm.coordDual ν hν (Sᵀ *ᵥ β) = 5 := by
    rw [Seminorm.coordDual_lInfCoord (Fin 2), Seminorm.l1Coord_apply, Fin.sum_univ_two]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, S, β]
    norm_num
  have hdot : x ⬝ᵥ (Sᵀ *ᵥ β) = -5 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, S, x, β]
    norm_num
  have hmax : max (L (x ⬝ᵥ (Sᵀ *ᵥ β) - 1 * Seminorm.coordDual ν hν (Sᵀ *ᵥ β)))
      (L (x ⬝ᵥ (Sᵀ *ᵥ β) + 1 * Seminorm.coordDual ν hν (Sᵀ *ᵥ β))) = 100 := by
    rw [hdot, hSβ_norm]
    dsimp [L]
    norm_num
  exact ⟨(rewriting_adv_error_linmap ν hν hL S x β zero_le_one).trans hmax,
    hmax ▸ isGreatest_rewriting_adv_error_linmap ν hν hL S x β zero_le_one⟩

end Witnesses

end Papers.arxiv_2310_10807

end
