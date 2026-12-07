module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitrios Los and Thomas Sauerwald, "Balanced Allocations in Batches: The Tower of Two Choices",
arXiv:2302.04399 (v2), https://arxiv.org/abs/2302.04399 (SPAA 2023,
https://doi.org/10.1145/3558481.3591088). Original paper copyright (c) 2023 Dimitrios Los and
Thomas Sauerwald, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Concentration.BoundedDifferences

import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Moments.Azuma

/-!
# Kutin's Strongly Difference-Bounded Concentration Inequality (Appendix A.2)

This module formalizes Definition A.5 (`\label{def:strongly_dif_bounded}`, lines 1468–1476) and
Theorem A.6 (`\label{lem:kutlin_3_3}`, lines 1478–1483; Kutin 2002, Definition 1.6 and
Theorem 3.3) of Dimitrios Los and Thomas Sauerwald, *Balanced Allocations in Batches: The Tower of
Two Choices* (`arXiv:2302.04399`), under standard Lean axioms.

## Main declarations

- **Definition A.5 (`\label{def:strongly_dif_bounded}`)**:
  `Papers.«arxiv-2302.04399».IsStronglyDifferenceBounded`,
  `Papers.«arxiv-2302.04399».isStronglyDifferenceBounded_def`,
  `Papers.«arxiv-2302.04399».isStronglyDifferenceBounded_iff`,
  `Papers.«arxiv-2302.04399».IsStronglyDifferenceBounded.hasBoundedDifferences`.
- **Theorem A.6 (`\label{lem:kutlin_3_3}`)**:
  `Papers.«arxiv-2302.04399».measureReal_ge_add_le_of_isStronglyDifferenceBounded`,
  `Papers.«arxiv-2302.04399».kutin_3_3`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Nat Topology unitInterval

namespace Papers.arxiv_2302_04399

/-! ### Definition A.5 & Theorem A.6: Kutin's Strongly Difference-Bounded Inequality -/

section KutinBoundedDifferences

/-- **Definition A.5 (`\label{def:strongly_dif_bounded}`, lines 1468–1476; Kutin 2002,
Definition 1.6)**:
on a finite product of probability spaces `Ω = ∀ k : Fin N, Ω k` with product measure
`Measure.pi P`, a real random variable `X` is *strongly difference-bounded by `(η₁, η₂, ξ)`* with
respect to a measurable bad set `B ⊆ ∀ k, Ω k` if `(Measure.pi P).real B = ξ`, changing a single
coordinate `k` from `ω ∉ B` changes `X` by at most `η₂`, and changing a single coordinate `k` from
any `ω` changes `X` by at most `η₁`. -/
def IsStronglyDifferenceBounded {N : ℕ} {Ω : Fin N → Type*}
    [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k))
    (X : (∀ k, Ω k) → ℝ) (B : Set (∀ k, Ω k)) (η₁ η₂ ξ : ℝ) : Prop :=
  MeasurableSet B ∧ (Measure.pi P).real B = ξ ∧
    (∀ (k : Fin N) (ω ω' : ∀ j, Ω j), (∀ j, j ≠ k → ω j = ω' j) →
      ω ∉ B → |X ω - X ω'| ≤ η₂) ∧
    (∀ (k : Fin N) (ω ω' : ∀ j, Ω j), (∀ j, j ≠ k → ω j = ω' j) →
      |X ω - X ω'| ≤ η₁)

/-- Definitional unfolding of `IsStronglyDifferenceBounded`. -/
theorem isStronglyDifferenceBounded_def {N : ℕ} {Ω : Fin N → Type*}
    [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k))
    (X : (∀ k, Ω k) → ℝ) (B : Set (∀ k, Ω k)) (η₁ η₂ ξ : ℝ) :
    IsStronglyDifferenceBounded P X B η₁ η₂ ξ =
      (MeasurableSet B ∧ (Measure.pi P).real B = ξ ∧
        (∀ (k : Fin N) (ω ω' : ∀ j, Ω j), (∀ j, j ≠ k → ω j = ω' j) →
          ω ∉ B → |X ω - X ω'| ≤ η₂) ∧
        (∀ (k : Fin N) (ω ω' : ∀ j, Ω j), (∀ j, j ≠ k → ω j = ω' j) →
          |X ω - X ω'| ≤ η₁)) := rfl

/-- Characterization of `IsStronglyDifferenceBounded`. -/
@[simp, grind =]
theorem isStronglyDifferenceBounded_iff {N : ℕ} {Ω : Fin N → Type*}
    [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k))
    (X : (∀ k, Ω k) → ℝ) (B : Set (∀ k, Ω k)) (η₁ η₂ ξ : ℝ) :
    IsStronglyDifferenceBounded P X B η₁ η₂ ξ ↔
      MeasurableSet B ∧ (Measure.pi P).real B = ξ ∧
        (∀ (k : Fin N) (ω ω' : ∀ j, Ω j), (∀ j, j ≠ k → ω j = ω' j) →
          ω ∉ B → |X ω - X ω'| ≤ η₂) ∧
        (∀ (k : Fin N) (ω ω' : ∀ j, Ω j), (∀ j, j ≠ k → ω j = ω' j) →
          |X ω - X ω'| ≤ η₁) := Iff.rfl

/-- Every strongly difference-bounded observable `X` has global bounded differences with constant
`η₁` in each coordinate. -/
theorem IsStronglyDifferenceBounded.hasBoundedDifferences {N : ℕ} {Ω : Fin N → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    {X : (∀ k, Ω k) → ℝ} {B : Set (∀ k, Ω k)} {η₁ η₂ ξ : ℝ}
    (h : IsStronglyDifferenceBounded P X B η₁ η₂ ξ) :
    HasBoundedDifferences X (fun _ ↦ η₁) :=
  hasBoundedDifferences_iff.mpr h.2.2.2

private lemma piFinSuccAbove_zero_symm_same {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (a : α 0) (w : ∀ j : Fin n, α (Fin.succAbove 0 j)) :
    (MeasurableEquiv.piFinSuccAbove α 0).symm (a, w) 0 = a := by
  change (Fin.insertNthEquiv α 0 (a, w)) 0 = a
  rw [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]

private lemma piFinSuccAbove_zero_symm_succAbove {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (a : α 0) (w : ∀ j : Fin n, α (Fin.succAbove 0 j)) (k : Fin n) :
    (MeasurableEquiv.piFinSuccAbove α 0).symm (a, w) (Fin.succAbove 0 k) = w k := by
  change (Fin.insertNthEquiv α 0 (a, w)) (Fin.succAbove 0 k) = w k
  rw [Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]

private lemma measureReal_pi_succ_eq_integral {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    {S : Set (∀ i, α i)} (hS : MeasurableSet S) :
    (Measure.pi P).real S =
      ∫ a, (Measure.pi (fun j : Fin n ↦ P (Fin.succAbove 0 j))).real
        {w | (MeasurableEquiv.piFinSuccAbove α 0).symm (a, w) ∈ S} ∂P 0 ∧
    Integrable (fun a ↦ (Measure.pi (fun j : Fin n ↦ P (Fin.succAbove 0 j))).real
      {w | (MeasurableEquiv.piFinSuccAbove α 0).symm (a, w) ∈ S}) (P 0) := by
  set e := MeasurableEquiv.piFinSuccAbove α 0
  set P' : ∀ j : Fin n, Measure (α (Fin.succAbove 0 j)) := fun j ↦ P (Fin.succAbove 0 j)
  set μ_pi' := Measure.pi P'
  let ind : (∀ i, α i) → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hind_meas : Measurable ind := measurable_const.indicator hS
  have hind_int : Integrable ind (Measure.pi P) :=
    (integrable_const (1 : ℝ)).mono' hind_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by by_cases hx : x ∈ S <;> simp [ind, hx])
  have hprod_meas : Measurable (Function.uncurry
      (fun (a : α 0) (w : ∀ j : Fin n, α (Fin.succAbove 0 j)) ↦ ind (e.symm (a, w)))) :=
    hind_meas.comp e.symm.measurable
  have hprod_int : Integrable (fun p ↦ ind (e.symm p)) ((P 0).prod μ_pi') :=
    TauCeti.integrable_pi_succ P hind_int
  have hslice_eq : ∀ a : α 0,
      (∫ w, ind (e.symm (a, w)) ∂μ_pi') = μ_pi'.real {w | e.symm (a, w) ∈ S} := fun a ↦ by
    have hS_a : MeasurableSet {w | e.symm (a, w) ∈ S} :=
      (e.symm.measurable.comp (measurable_const.prodMk measurable_id)) hS
    have hfun : (fun w ↦ ind (e.symm (a, w))) =
        {w | e.symm (a, w) ∈ S}.indicator (fun _ ↦ (1 : ℝ)) := by
      funext w
      dsimp only [ind]
      by_cases hw : e.symm (a, w) ∈ S
      · rw [Set.indicator_of_mem hw,
          Set.indicator_of_mem (show w ∈ {w' | e.symm (a, w') ∈ S} from hw)]
      · rw [Set.indicator_of_notMem hw,
          Set.indicator_of_notMem (show w ∉ {w' | e.symm (a, w') ∈ S} from hw)]
    rw [hfun, integral_indicator_const (1 : ℝ) hS_a, smul_eq_mul, mul_one]
  have hsec_meas : Measurable (fun a : α 0 ↦ μ_pi'.real {w | e.symm (a, w) ∈ S}) := by
    have hm : Measurable (fun a : α 0 ↦ ∫ w, ind (e.symm (a, w)) ∂μ_pi') :=
      hprod_meas.stronglyMeasurable.integral_prod_right.measurable
    simpa only [hslice_eq] using hm
  have hsec_int : Integrable (fun a : α 0 ↦ μ_pi'.real {w | e.symm (a, w) ∈ S}) (P 0) :=
    (integrable_const (1 : ℝ)).mono' hsec_meas.aestronglyMeasurable
      (ae_of_all _ fun a ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  refine ⟨?_, hsec_int⟩
  have htotal : (∫ x, ind x ∂Measure.pi P) = (Measure.pi P).real S := by
    dsimp only [ind]; rw [integral_indicator_const (1 : ℝ) hS, smul_eq_mul, mul_one]
  rw [← htotal, TauCeti.integral_pi_succ P ind, integral_prod _ hprod_int]
  exact integral_congr_ae (ae_of_all _ hslice_eq)

private lemma kutin_peeling_step {n : ℕ} {Ω : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    {X : (∀ k, Ω k) → ℝ} (hX : Measurable X) {B : Set (∀ k, Ω k)} (hB : MeasurableSet B)
    {η₁ η₂ : ℝ} (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) {γ : Fin (n + 1) → ℝ} (hγ : ∀ k, 0 < γ k)
    (h_good : ∀ (k : Fin (n + 1)) (ω ω' : ∀ j, Ω j), (∀ j, j ≠ k → ω j = ω' j) →
      ω ∉ B → |X ω - X ω'| ≤ η₂)
    (h_all : ∀ (k : Fin (n + 1)) (ω ω' : ∀ j, Ω j), (∀ j, j ≠ k → ω j = ω' j) →
      |X ω - X ω'| ≤ η₁) {t s : ℝ}
    (ih : ∀ (X' : (∀ j : Fin n, Ω (Fin.succAbove 0 j)) → ℝ), Measurable X' →
      ∀ (B' : Set (∀ j : Fin n, Ω (Fin.succAbove 0 j))), MeasurableSet B' →
      (∀ (j : Fin n) (w w' : ∀ l : Fin n, Ω (Fin.succAbove 0 l)),
        (∀ l, l ≠ j → w l = w' l) → w ∉ B' → |X' w - X' w'| ≤ η₂) →
      (∀ (j : Fin n) (w w' : ∀ l : Fin n, Ω (Fin.succAbove 0 l)),
        (∀ l, l ≠ j → w l = w' l) → |X' w - X' w'| ≤ η₁) →
      ∀ t' : ℝ,
        (Measure.pi (fun j : Fin n ↦ P (Fin.succAbove 0 j))).real
          {w | (∫ w', X' w' ∂Measure.pi (fun j : Fin n ↦ P (Fin.succAbove 0 j))) + t' ≤ X' w} ≤
        Real.exp (-s * t') *
          Real.exp ((∑ j : Fin n, (η₂ + η₁ * γ (Fin.succAbove 0 j)) ^ 2) * s ^ 2 / 2) +
        (Measure.pi (fun j : Fin n ↦ P (Fin.succAbove 0 j))).real B' *
          ∑ j : Fin n, (1 / γ (Fin.succAbove 0 j))) :
    (Measure.pi P).real {ω | (∫ ω', X ω' ∂Measure.pi P) + t ≤ X ω} ≤
      Real.exp (-s * t) *
        Real.exp ((∑ k : Fin (n + 1), (η₂ + η₁ * γ k) ^ 2) * s ^ 2 / 2) +
      (Measure.pi P).real B * ∑ k : Fin (n + 1), (1 / γ k) := by
  rcases lt_or_ge (γ 0) ((Measure.pi P).real B) with hξ_gt | hξ_le
  · have h1 : 1 ≤ (Measure.pi P).real B * (1 / γ 0) := by
      rw [mul_one_div, one_le_div (hγ 0)]
      exact hξ_gt.le
    have hsum_ge : (Measure.pi P).real B * (1 / γ 0) ≤
        (Measure.pi P).real B * ∑ k : Fin (n + 1), (1 / γ k) := by
      refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      rw [Fin.sum_univ_succAbove _ 0]
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
        one_div_nonneg.mpr (hγ (Fin.succAbove 0 j)).le]
    have hexp_nn : 0 ≤ Real.exp (-s * t) *
        Real.exp ((∑ k : Fin (n + 1), (η₂ + η₁ * γ k) ^ 2) * s ^ 2 / 2) := by positivity
    linarith [(measureReal_le_one :
      (Measure.pi P).real {ω | (∫ ω', X ω' ∂Measure.pi P) + t ≤ X ω} ≤ 1)]
  · have hne : ∀ k, Nonempty (Ω k) := fun k ↦ nonempty_of_isProbabilityMeasure (P k)
    let x₀ : ∀ k, Ω k := fun k ↦ Classical.choice (hne k)
    have hbd : HasBoundedDifferences X (fun _ ↦ η₁) := hasBoundedDifferences_iff.mpr h_all
    set M : ℝ := (∑ _k : Fin (n + 1), η₁) + |X x₀|
    have hMX : ∀ ω, |X ω| ≤ M := fun ω ↦ hbd.abs_le_sum_add_abs x₀ ω
    set e := MeasurableEquiv.piFinSuccAbove Ω 0
    set P' : ∀ j : Fin n, Measure (Ω (Fin.succAbove 0 j)) := fun j ↦ P (Fin.succAbove 0 j)
    set μ_pi' := Measure.pi P'
    set μ_X : ℝ := ∫ ω', X ω' ∂Measure.pi P with hμ_X_def
    have hX_prod_meas : Measurable (Function.uncurry
        (fun (a : Ω 0) (w : ∀ j : Fin n, Ω (Fin.succAbove 0 j)) ↦ X (e.symm (a, w)))) :=
      hX.comp e.symm.measurable
    have hX_prod_int : Integrable (fun p ↦ X (e.symm p)) ((P 0).prod μ_pi') :=
      TauCeti.integrable_pi_succ P (hbd.integrable P hX)
    set g : Ω 0 → ℝ := fun a ↦ ∫ w, X (e.symm (a, w)) ∂μ_pi' with hg_def
    have hg_meas : Measurable g :=
      hX_prod_meas.stronglyMeasurable.integral_prod_right.measurable
    have hμ_X_eq : μ_X = ∫ a, g a ∂P 0 := by
      rw [hμ_X_def, TauCeti.integral_pi_succ P X, integral_prod _ hX_prod_int]
    set ξ_slice : Ω 0 → ℝ := fun a ↦ μ_pi'.real {w | e.symm (a, w) ∈ B}
    obtain ⟨hB_int_eq, hξ_int⟩ := measureReal_pi_succ_eq_integral P hB
    have hslice_meas : ∀ a : Ω 0, Measurable (fun w ↦ X (e.symm (a, w))) := fun a ↦
      (hX.comp e.symm.measurable).comp (measurable_const.prodMk measurable_id)
    have hslice_int : ∀ a : Ω 0, Integrable (fun w ↦ X (e.symm (a, w))) μ_pi' := fun a ↦
      (integrable_const M).mono' (hslice_meas a).aestronglyMeasurable
        (ae_of_all _ fun w ↦ by simpa only [Real.norm_eq_abs] using hMX (e.symm (a, w)))
    have hg_diff_le : ∀ a a' : Ω 0, |g a - g a'| ≤ η₂ + η₁ * ξ_slice a' := fun a a' ↦ by
      have hB_a' : MeasurableSet {w | e.symm (a', w) ∈ B} :=
        (e.symm.measurable.comp (measurable_const.prodMk measurable_id)) hB
      let ind_a' : (∀ j : Fin n, Ω (Fin.succAbove 0 j)) → ℝ :=
        {w | e.symm (a', w) ∈ B}.indicator (fun _ ↦ (1 : ℝ))
      have hind_int : Integrable (fun w ↦ η₂ + η₁ * ind_a' w) μ_pi' :=
        (integrable_const η₂).add
          (((integrable_const (1 : ℝ)).indicator hB_a').const_mul η₁)
      have hpt : ∀ w, |X (e.symm (a, w)) - X (e.symm (a', w))| ≤ η₂ + η₁ * ind_a' w := fun w ↦ by
        have hcoord : ∀ l : Fin (n + 1), l ≠ 0 →
            e.symm (a', w) l = e.symm (a, w) l := fun l hl ↦ by
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hl
          simp only [e, piFinSuccAbove_zero_symm_succAbove]
        by_cases hw : e.symm (a', w) ∈ B
        · have hind1 : ind_a' w = 1 :=
            Set.indicator_of_mem (show w ∈ {w' | e.symm (a', w') ∈ B} from hw) _
          rw [hind1, mul_one, abs_sub_comm]
          linarith [h_all 0 (e.symm (a', w)) (e.symm (a, w)) hcoord]
        · have hind0 : ind_a' w = 0 :=
            Set.indicator_of_notMem (show w ∉ {w' | e.symm (a', w') ∈ B} from hw) _
          rw [hind0, mul_zero, add_zero, abs_sub_comm]
          exact h_good 0 (e.symm (a', w)) (e.symm (a, w)) hcoord hw
      rw [hg_def, ← integral_sub (hslice_int a) (hslice_int a')]
      calc
        |∫ w, (X (e.symm (a, w)) - X (e.symm (a', w))) ∂μ_pi'|
          ≤ ∫ w, |X (e.symm (a, w)) - X (e.symm (a', w))| ∂μ_pi' :=
            abs_integral_le_integral_abs
        _ ≤ ∫ w, (η₂ + η₁ * ind_a' w) ∂μ_pi' :=
            integral_mono ((hslice_int a).sub (hslice_int a')).abs hind_int hpt
        _ = η₂ + η₁ * ξ_slice a' := by
            rw [integral_add (integrable_const η₂)
              (((integrable_const (1 : ℝ)).indicator hB_a').const_mul η₁),
              integral_const, probReal_univ, one_smul, integral_const_mul]
            dsimp only [ind_a', ξ_slice]
            rw [integral_indicator_const (1 : ℝ) hB_a', smul_eq_mul, mul_one]
    set c₀ : ℝ := η₂ + η₁ * γ 0
    have hc₀_nn : 0 ≤ c₀ := add_nonneg hη₂ (mul_nonneg hη₁ (hγ 0).le)
    have hg_osc : ∀ a a' : Ω 0, |g a - g a'| ≤ 2 * c₀ := fun a a' ↦ by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hden_pos : 0 < 2 * η₁ + 1 := by linarith
      set ε : ℝ := δ / (2 * η₁ + 1)
      have hε : 0 < ε := div_pos hδ hden_pos
      have hex : ∃ a₀ : Ω 0, ξ_slice a₀ < γ 0 + ε := by
        by_contra! hall
        have hint_le : ∫ _b, (γ 0 + ε) ∂P 0 ≤ ∫ b, ξ_slice b ∂P 0 :=
          integral_mono (integrable_const _) hξ_int hall
        rw [integral_const, probReal_univ, one_smul, ← hB_int_eq] at hint_le
        linarith
      obtain ⟨a₀, ha₀⟩ := hex
      have h1 := hg_diff_le a a₀
      have h2 := hg_diff_le a' a₀
      have h3 : |g a - g a'| ≤ |g a - g a₀| + |g a' - g a₀| := by
        rw [abs_sub_comm (g a') (g a₀)]
        exact abs_sub_le (g a) (g a₀) (g a')
      have h2ε : 2 * η₁ * ε ≤ δ := by
        dsimp only [ε]
        rw [mul_div_assoc', div_le_iff₀ hden_pos]
        nlinarith
      dsimp only [c₀]
      nlinarith
    have hHoeff : ∫ a, Real.exp (s * (g a - μ_X)) ∂P 0 ≤ Real.exp (c₀ ^ 2 * s ^ 2 / 2) := by
      rw [hμ_X_eq]
      have h := (P 0).integral_exp_mul_sub_integral_le_of_abs_sub_le
        hg_meas.aemeasurable hg_osc s
      rwa [show (2 * c₀ / 2) ^ 2 = c₀ ^ 2 by ring] at h
    have hg_abs_sub_I : ∀ a : Ω 0, |g a - μ_X| ≤ 2 * c₀ := fun a ↦ by
      have ha₀ : Ω 0 := Classical.choice (hne 0)
      have hg_int : Integrable g (P 0) :=
        (integrable_const (2 * c₀ + |g ha₀|)).mono' hg_meas.aestronglyMeasurable
          (ae_of_all _ fun b ↦ by
            rw [Real.norm_eq_abs]
            have := hg_osc b ha₀
            linarith [abs_sub_abs_le_abs_sub (g b) (g ha₀)])
      have hsub_eq : g a - μ_X = ∫ a', (g a - g a') ∂P 0 := by
        rw [hμ_X_eq, integral_sub (integrable_const (g a)) hg_int, integral_const,
          probReal_univ, one_smul]
      rw [hsub_eq]
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const
          (ae_of_all (P 0) fun a' ↦ (Real.norm_eq_abs _).trans_le (hg_osc a a'))
    have hexp_g_int : Integrable (fun a ↦ Real.exp (s * (g a - μ_X))) (P 0) :=
      integrable_exp_mul_of_mem_Icc (a := -(2 * c₀)) (b := 2 * c₀)
        (hg_meas.sub_const μ_X).aemeasurable
        (ae_of_all _ fun a ↦ abs_le.mp (hg_abs_sub_I a))
    have hE_meas : MeasurableSet {ω | μ_X + t ≤ X ω} :=
      measurableSet_le measurable_const hX
    obtain ⟨hE_eq, hE_int⟩ := measureReal_pi_succ_eq_integral P hE_meas
    set V' : ℝ := ∑ j : Fin n, (η₂ + η₁ * γ (Fin.succAbove 0 j)) ^ 2
    set S' : ℝ := ∑ j : Fin n, (1 / γ (Fin.succAbove 0 j))
    have hslice_bound : ∀ a : Ω 0,
        μ_pi'.real {w | e.symm (a, w) ∈ {ω | μ_X + t ≤ X ω}} ≤
          (Real.exp (-s * t) * Real.exp (V' * s ^ 2 / 2)) * Real.exp (s * (g a - μ_X)) +
            ξ_slice a * S' := fun a ↦ by
      have hB_a : MeasurableSet {w | e.symm (a, w) ∈ B} :=
        (e.symm.measurable.comp (measurable_const.prodMk measurable_id)) hB
      have hgood_a : ∀ (j : Fin n) (w w' : ∀ l : Fin n, Ω (Fin.succAbove 0 l)),
          (∀ l, l ≠ j → w l = w' l) → w ∉ {w'' | e.symm (a, w'') ∈ B} →
          |X (e.symm (a, w)) - X (e.symm (a, w'))| ≤ η₂ := fun j w w' hww' hw ↦ by
        refine h_good (Fin.succAbove 0 j) (e.symm (a, w)) (e.symm (a, w')) (fun l hl ↦ ?_) hw
        rcases eq_or_ne l 0 with rfl | hl0
        · simp only [e, piFinSuccAbove_zero_symm_same]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl0
          have hkj : k ≠ j := fun h ↦ hl (congrArg (Fin.succAbove 0) h)
          simp only [e, piFinSuccAbove_zero_symm_succAbove]
          exact hww' k hkj
      have hall_a : ∀ (j : Fin n) (w w' : ∀ l : Fin n, Ω (Fin.succAbove 0 l)),
          (∀ l, l ≠ j → w l = w' l) →
          |X (e.symm (a, w)) - X (e.symm (a, w'))| ≤ η₁ := fun j w w' hww' ↦ by
        refine h_all (Fin.succAbove 0 j) (e.symm (a, w)) (e.symm (a, w')) fun l hl ↦ ?_
        rcases eq_or_ne l 0 with rfl | hl0
        · simp only [e, piFinSuccAbove_zero_symm_same]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl0
          have hkj : k ≠ j := fun h ↦ hl (congrArg (Fin.succAbove 0) h)
          simp only [e, piFinSuccAbove_zero_symm_succAbove]
          exact hww' k hkj
      have hset_eq : {w | e.symm (a, w) ∈ {ω | μ_X + t ≤ X ω}} =
          {w | g a + (t - (g a - μ_X)) ≤ X (e.symm (a, w))} := by
        ext w; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
      rw [hset_eq]
      have hih := ih (fun w ↦ X (e.symm (a, w))) (hslice_meas a)
        {w | e.symm (a, w) ∈ B} hB_a hgood_a hall_a (t - (g a - μ_X))
      refine hih.trans_eq ?_
      congr 1; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hR_int : Integrable (fun a : Ω 0 ↦
        (Real.exp (-s * t) * Real.exp (V' * s ^ 2 / 2)) * Real.exp (s * (g a - μ_X)) +
          ξ_slice a * S') (P 0) :=
      (hexp_g_int.const_mul _).add (hξ_int.mul_const S')
    rw [hE_eq]
    calc
      ∫ a, μ_pi'.real {w | e.symm (a, w) ∈ {ω | μ_X + t ≤ X ω}} ∂P 0
        ≤ ∫ a, ((Real.exp (-s * t) * Real.exp (V' * s ^ 2 / 2)) * Real.exp (s * (g a - μ_X)) +
            ξ_slice a * S') ∂P 0 := integral_mono hE_int hR_int hslice_bound
      _ = (Real.exp (-s * t) * Real.exp (V' * s ^ 2 / 2)) *
            (∫ a, Real.exp (s * (g a - μ_X)) ∂P 0) + (∫ a, ξ_slice a ∂P 0) * S' := by
          rw [integral_add (hexp_g_int.const_mul _) (hξ_int.mul_const S'),
            integral_const_mul, integral_mul_const]
      _ ≤ (Real.exp (-s * t) * Real.exp (V' * s ^ 2 / 2)) * Real.exp (c₀ ^ 2 * s ^ 2 / 2) +
            (Measure.pi P).real B * S' := by rw [← hB_int_eq]; gcongr
      _ ≤ Real.exp (-s * t) *
            Real.exp ((∑ k : Fin (n + 1), (η₂ + η₁ * γ k) ^ 2) * s ^ 2 / 2) +
            (Measure.pi P).real B * ∑ k : Fin (n + 1), (1 / γ k) := by
          have hexp_eq : (Real.exp (-s * t) * Real.exp (V' * s ^ 2 / 2)) *
              Real.exp (c₀ ^ 2 * s ^ 2 / 2) =
              Real.exp (-s * t) *
                Real.exp ((∑ k : Fin (n + 1), (η₂ + η₁ * γ k) ^ 2) * s ^ 2 / 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 1
            rw [Fin.sum_univ_succAbove (fun k ↦ (η₂ + η₁ * γ k) ^ 2) 0]
            dsimp only [c₀, V']; congr 1; ring
          have hS_le : (Measure.pi P).real B * S' ≤
              (Measure.pi P).real B * ∑ k : Fin (n + 1), (1 / γ k) := by
            refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
            rw [Fin.sum_univ_succAbove (fun k ↦ 1 / γ k) 0]
            dsimp only [S']; linarith [one_div_pos.mpr (hγ 0)]
          linarith

private lemma kutin_laplace_bound :
    ∀ {N : ℕ} {Ω : Fin N → Type*} [∀ k, MeasurableSpace (Ω k)]
      (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
      {X : (∀ k, Ω k) → ℝ}, Measurable X →
      ∀ {B : Set (∀ k, Ω k)}, MeasurableSet B →
      ∀ {η₁ η₂ : ℝ}, 0 ≤ η₁ → 0 ≤ η₂ →
      ∀ {γ : Fin N → ℝ}, (∀ k, 0 < γ k) →
      (∀ (k : Fin N) (ω ω' : ∀ j, Ω j), (∀ j, j ≠ k → ω j = ω' j) →
        ω ∉ B → |X ω - X ω'| ≤ η₂) →
      (∀ (k : Fin N) (ω ω' : ∀ j, Ω j), (∀ j, j ≠ k → ω j = ω' j) →
        |X ω - X ω'| ≤ η₁) →
      ∀ {t s : ℝ}, 0 ≤ s →
        (Measure.pi P).real {ω | (∫ ω', X ω' ∂Measure.pi P) + t ≤ X ω} ≤
          Real.exp (-s * t) *
            Real.exp ((∑ k : Fin N, (η₂ + η₁ * γ k) ^ 2) * s ^ 2 / 2) +
          (Measure.pi P).real B * ∑ k : Fin N, (1 / γ k)
  | 0, Ω, _, P, _, X, _, B, _, η₁, η₂, _, _, γ, _, _, _, t, s, hs => by
      have hconst : ∀ ω ω' : ∀ k : Fin 0, Ω k, X ω = X ω' := fun ω ω' ↦ by
        rw [Subsingleton.elim ω ω']
      have hInt : ∀ ω : ∀ k : Fin 0, Ω k, (∫ ω', X ω' ∂Measure.pi P) = X ω := fun ω ↦ by
        have hfun : (fun ω' ↦ X ω') = fun _ ↦ X ω := funext fun y ↦ hconst y ω
        rw [hfun]; simp
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_mul, zero_div, Real.exp_zero,
        mul_one, mul_zero, add_zero]
      rcases le_or_gt t 0 with ht | ht
      · refine measureReal_le_one.trans (Real.one_le_exp ?_); nlinarith
      · have hemp : {ω : ∀ k : Fin 0, Ω k | (∫ ω', X ω' ∂Measure.pi P) + t ≤ X ω} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hInt ω]; linarith
        rw [hemp, measureReal_empty]; exact (Real.exp_pos _).le
  | n + 1, Ω, _, P, _, X, hX, B, hB, η₁, η₂, hη₁, hη₂, γ, hγ, h_good, h_all, t, s, hs =>
      kutin_peeling_step P hX hB hη₁ hη₂ hγ h_good h_all
        (fun _ hX' _ hB' hgood' hall' _ ↦
          kutin_laplace_bound (fun j ↦ P (Fin.succAbove 0 j)) hX' hB' hη₁ hη₂
            (fun j ↦ hγ (Fin.succAbove 0 j)) hgood' hall' hs)

/-- **Theorem A.6 (`\label{lem:kutlin_3_3}`, lines 1478–1483; Kutin 2002, Theorem 3.3)**:
if `X` is a measurable random variable on `∀ k : Fin N, Ω k` that is strongly difference-bounded
by `(η₁, η₂, ξ)` with `0 ≤ η₁` and `0 ≤ η₂`, then for any `t_val > 0` (`λ > 0`) and any
`γ : Fin N → ℝ` with `∀ k, 0 < γ k`,
`(Measure.pi P).real {ω | (∫ ω', X ω' ∂Measure.pi P) + t_val ≤ X ω} ≤
  Real.exp (-t_val ^ 2 / (2 * ∑ k : Fin N, (η₂ + η₁ * γ k) ^ 2)) + ξ * ∑ k : Fin N, (1 / γ k)`. -/
theorem measureReal_ge_add_le_of_isStronglyDifferenceBounded {N : ℕ} {Ω : Fin N → Type*}
    [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    {X : (∀ k, Ω k) → ℝ} (hX : Measurable X) {B : Set (∀ k, Ω k)} {η₁ η₂ ξ : ℝ}
    (hsdb : IsStronglyDifferenceBounded P X B η₁ η₂ ξ)
    (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) {t_val : ℝ} (ht : 0 < t_val)
    {γ : Fin N → ℝ} (hγ : ∀ k, 0 < γ k) :
    (Measure.pi P).real {ω | (∫ ω', X ω' ∂Measure.pi P) + t_val ≤ X ω} ≤
      Real.exp (-t_val ^ 2 / (2 * ∑ k : Fin N, (η₂ + η₁ * γ k) ^ 2)) +
        ξ * ∑ k : Fin N, (1 / γ k) := by
  obtain ⟨hB, hB_prob, h_good, h_all⟩ := hsdb
  rw [← hB_prob]
  set V : ℝ := ∑ k : Fin N, (η₂ + η₁ * γ k) ^ 2
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hV_nn.eq_or_lt with hV0 | hV_pos
  · have hzero : ∀ k : Fin N, η₁ = 0 := fun k ↦ by
      have hk_sq : (η₂ + η₁ * γ k) ^ 2 = 0 :=
        le_antisymm (by
          rw [hV0]
          exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (η₂ + η₁ * γ i)) (Finset.mem_univ k))
          (sq_nonneg _)
      nlinarith [sq_eq_zero_iff.mp hk_sq, hγ k]
    have hbd0 : HasBoundedDifferences X (fun _ ↦ 0) :=
      hasBoundedDifferences_iff.mpr fun k ω ω' hω ↦ by rw [← hzero k]; exact h_all k ω ω' hω
    have hconst : ∀ ω ω' : ∀ k : Fin N, Ω k, X ω = X ω' := fun ω ω' ↦ by
      have h := hbd0.abs_sub_le_sum ω ω'
      simp only [Finset.sum_const_zero, abs_nonpos_iff, sub_eq_zero] at h; exact h
    have hne : ∀ k, Nonempty (Ω k) := fun k ↦ nonempty_of_isProbabilityMeasure (P k)
    let ω₀ : ∀ k, Ω k := fun k ↦ Classical.choice (hne k)
    have hInt : (∫ ω', X ω' ∂Measure.pi P) = X ω₀ := by
      have hfun : (fun ω' ↦ X ω') = fun _ ↦ X ω₀ := funext fun ω ↦ hconst ω ω₀
      rw [hfun, integral_const, probReal_univ, one_smul]
    have hemp : {ω : ∀ k : Fin N, Ω k | (∫ ω', X ω' ∂Measure.pi P) + t_val ≤ X ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hInt, hconst ω ω₀]
      linarith
    rw [hemp, measureReal_empty]
    exact add_nonneg (Real.exp_nonneg _)
      (mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun k _ ↦ (one_div_pos.mpr (hγ k)).le))
  · set s : ℝ := t_val / V
    have hs : 0 ≤ s := div_nonneg ht.le hV_pos.le
    have h := kutin_laplace_bound P hX hB hη₁ hη₂ hγ h_good h_all (t := t_val) hs
    refine h.trans_eq ?_
    congr 1; rw [← Real.exp_add]; congr 1
    dsimp only [s, V] at hV_pos ⊢; field_simp [hV_pos.ne']; ring

/-- **Theorem A.6, paper alias (`\label{lem:kutlin_3_3}`, lines 1478–1483)**:
Kutin's (2002) Theorem 3.3 bounded-differences inequality with a bad event. -/
theorem kutin_3_3 {N : ℕ} {Ω : Fin N → Type*}
    [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    {X : (∀ k, Ω k) → ℝ} (hX : Measurable X) {B : Set (∀ k, Ω k)} {η₁ η₂ ξ : ℝ}
    (hsdb : IsStronglyDifferenceBounded P X B η₁ η₂ ξ)
    (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) {t_val : ℝ} (ht : 0 < t_val)
    {γ : Fin N → ℝ} (hγ : ∀ k, 0 < γ k) :
    (Measure.pi P).real {ω | (∫ ω', X ω' ∂Measure.pi P) + t_val ≤ X ω} ≤
      Real.exp (-t_val ^ 2 / (2 * ∑ k : Fin N, (η₂ + η₁ * γ k) ^ 2)) +
        ξ * ∑ k : Fin N, (1 / γ k) :=
  measureReal_ge_add_le_of_isStronglyDifferenceBounded P hX hsdb hη₁ hη₂ ht hγ

end KutinBoundedDifferences

end Papers.arxiv_2302_04399
