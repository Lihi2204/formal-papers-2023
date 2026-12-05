module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. del Carmen Listán-García, María Pilar
   Romero de la Rosa, "Korovkin-type approximation results through summability methods in the
   Applied Science", arXiv:2307.02515, https://arxiv.org/abs/2307.02515v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02515.SummabilityPreservers
public import Papers.arxiv_2307_02515.KorovkinAlgebraic
public import Papers.arxiv_2307_02515.KorovkinPeriodic

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Lorentz Almost Convergence and Order-Inequality Preservation for Korovkin Theorems

This module formalizes Theorem 3.8 and Corollary 3.9 of `main.tex`
(`arXiv:2307.02515v1`, Section 3, lines 503–538):

* Two-sided `ε`-relaxed linear order-inequality preservation
  `SummabilityMethod.PreservesRelaxedLinearOrderInequalities` on ordered real normed spaces;
* Lorentz almost convergence `almostSummabilityMethod` on real normed spaces, together with its
  regularity and shift-invariance;
* Preservation of relaxed linear order-inequalities and strict order-inequalities on any solid
  normed vector lattice (Theorem 3.8);
* Both algebraic (`C([0, 1], ℝ)`) and trigonometric (`C(AddCircle (2 * Real.pi), ℝ)`) Korovkin
  approximation theorems for almost convergence (Corollary 3.9).

## Main declarations

* `Papers.arxiv_2307_02515.SummabilityMethod.PreservesRelaxedLinearOrderInequalities`,
  `Papers.arxiv_2307_02515.SummabilityMethod.PreservesRelaxedLinearOrderInequalities`
  `.preservesOrderInequalities`: `ε`-relaxed linear order-inequality preservation and
  implication of strict order preservation.
* `Papers.arxiv_2307_02515.almostSummabilityMethod`: Lorentz almost convergence as a linear
  summability method on real normed spaces.
* `Papers.arxiv_2307_02515.almostSummabilityMethod_isRegular`,
  `Papers.arxiv_2307_02515.almostSummabilityMethod_isShiftInvariant`: regularity and
  shift-invariance of almost convergence.
* `Papers.arxiv_2307_02515.almostSummabilityMethod_preservesRelaxedLinearOrderInequalities`,
  `Papers.arxiv_2307_02515.almostSummabilityMethod_preservesOrderInequalities`: Theorem 3.8.
* `Papers.arxiv_2307_02515.korovkin_algebraic_almost`,
  `Papers.arxiv_2307_02515.korovkin_periodic_almost`: Corollary 3.9.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.02515v1`, Section 3,
lines 503–538):
* Almost convergence definition (lines 506–510): `almostSummabilityMethod`.
* Theorem 3.8 (lines 512–535): `almostSummabilityMethod_preservesOrderInequalities`.
* Corollary 3.9 (lines 536–538): `korovkin_algebraic_almost`, `korovkin_periodic_almost`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_02515

open Filter Set
open scoped Topology unitInterval

local instance instFactPosTwoMulPi_almostApps : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private lemma norm_sub_tri {X : Type*} [NormedAddCommGroup X] (x L₁ L₂ : X) :
    ‖L₁ - L₂‖ ≤ ‖x - L₁‖ + ‖x - L₂‖ := by
  simpa only [sub_add_sub_cancel, norm_sub_rev] using norm_add_le (L₁ - x) (x - L₂)

private lemma norm_sub_lt_korovkin_unitInterval
    {T : C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ)} (f : C(unitInterval, ℝ)) {ε C : ℝ}
    (hC : 0 < C)
    (hb : ‖T f - f‖ ≤ ε / 2 + C * (‖T algTestZero - algTestZero‖ +
      ‖T algTestOne - algTestOne‖ + ‖T algTestTwo - algTestTwo‖))
    (h0 : ‖T algTestZero - algTestZero‖ < ε / (6 * C))
    (h1 : ‖T algTestOne - algTestOne‖ < ε / (6 * C))
    (h2 : ‖T algTestTwo - algTestTwo‖ < ε / (6 * C)) : ‖T f - f‖ < ε := by
  calc
    ‖T f - f‖ ≤ ε / 2 + C * (‖T algTestZero - algTestZero‖ +
      ‖T algTestOne - algTestOne‖ + ‖T algTestTwo - algTestTwo‖) := hb
    _ < ε / 2 + C * (ε / (6 * C) + ε / (6 * C) + ε / (6 * C)) := by gcongr
    _ = ε := by field_simp; ring

private lemma norm_sub_lt_korovkin_periodic
    {T : C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] C(AddCircle (2 * Real.pi), ℝ)}
    (f : C(AddCircle (2 * Real.pi), ℝ)) {ε C : ℝ} (hC : 0 < C)
    (hb : ‖T f - f‖ ≤ ε / 2 + C * (‖T 1 - 1‖ +
      ‖T periodicCos - periodicCos‖ + ‖T periodicSin - periodicSin‖))
    (h1 : ‖T 1 - 1‖ < ε / (6 * C))
    (hcos : ‖T periodicCos - periodicCos‖ < ε / (6 * C))
    (hsin : ‖T periodicSin - periodicSin‖ < ε / (6 * C)) : ‖T f - f‖ < ε := by
  calc
    ‖T f - f‖ ≤ ε / 2 + C * (‖T 1 - 1‖ +
      ‖T periodicCos - periodicCos‖ + ‖T periodicSin - periodicSin‖) := hb
    _ < ε / 2 + C * (ε / (6 * C) + ε / (6 * C) + ε / (6 * C)) := by gcongr
    _ = ε := by field_simp; ring

/-! ### Almost Convergence (Theorem 3.8 & Corollary 3.9) -/

section AlmostMethods

private lemma norm_le_of_neg_le_and_le {E : Type*} [NormedAddCommGroup E] [Lattice E]
    [HasSolidNorm E] [IsOrderedAddMonoid E] {a b : E} (hlo : -b ≤ a) (hhi : a ≤ b) : ‖a‖ ≤ ‖b‖ :=
  HasSolidNorm.solid (sup_le (hhi.trans (le_abs_self b)) ((neg_le.mp hlo).trans (le_abs_self b)))

/-- Two-sided `ε`-relaxed linear order-inequality preservation on an ordered real normed space
`E`: if for every `ε > 0` there exist `u : E` with `‖u‖ ≤ ε` and `C > 0` such that
`-(u + C • ((x_n - x) + (y_n - y) + (z_n - z))) ≤ w_n - w ≤ u + C • ((x_n - x) + (y_n - y) +
(z_n - z))` for all `n`, and `x_n →^R x`, `y_n →^R y`, `z_n →^R z`, then `w_n →^R w`. -/
@[expose] def SummabilityMethod.PreservesRelaxedLinearOrderInequalities {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E] (R : SummabilityMethod E) : Prop :=
  ∀ {w_seq x_seq y_seq z_seq : ℕ → E} {w x y z : E},
    (∀ ε > 0, ∃ (u : E) (C : ℝ), ‖u‖ ≤ ε ∧ 0 < C ∧ ∀ n,
      -(u + C • ((x_seq n - x) + (y_seq n - y) + (z_seq n - z))) ≤ w_seq n - w ∧
        w_seq n - w ≤ u + C • ((x_seq n - x) + (y_seq n - y) + (z_seq n - z))) →
    R.ConvergesTo x_seq x → R.ConvergesTo y_seq y → R.ConvergesTo z_seq z →
    R.ConvergesTo w_seq w

/-- Preserving relaxed linear order-inequalities implies preserving strict order-inequalities. -/
theorem SummabilityMethod.PreservesRelaxedLinearOrderInequalities.preservesOrderInequalities
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E]
    {R : SummabilityMethod E} (h : R.PreservesRelaxedLinearOrderInequalities) :
    R.PreservesOrderInequalities := by
  intro w_seq x_seq y_seq z_seq w x y z C hC hbound hx hy hz
  refine h (fun ε hε ↦ ⟨0, C, by simp [hε.le], hC, fun n ↦ ?_⟩) hx hy hz
  obtain ⟨hlo, hhi⟩ := hbound n
  rw [zero_add]
  rw [neg_smul] at hlo
  exact ⟨hlo, hhi⟩

section AlmostNormed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private noncomputable def almostAvg (x : ℕ → X) (m n : ℕ) : X :=
  ((m + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (m + 1), x (n + i)

private lemma almostAvg_const (v : X) (m : ℕ) :
    ((m + 1 : ℝ)⁻¹) • ∑ _i ∈ Finset.range (m + 1), v = v := by
  have hm : (m + 1 : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add_one,
    smul_smul, inv_mul_cancel₀ hm, one_smul]

private lemma almostAvg_sub_const (x : ℕ → X) (L : X) (m n : ℕ) :
    almostAvg x m n - L = ((m + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (m + 1), (x (n + i) - L) := by
  dsimp [almostAvg]; rw [Finset.sum_sub_distrib, smul_sub, almostAvg_const]

/-- Lorentz almost convergence on a real normed space `X`: `x_n →^f L` iff the Cesàro means
`(m + 1)⁻¹ • ∑ i ∈ Finset.range (m + 1), x (n + i)` converge to `L` as `m → ∞` uniformly in
`n : ℕ`. -/
@[expose] noncomputable def almostSummabilityMethod : SummabilityMethod X where
  ConvergesTo x L :=
    ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℕ,
      ‖((m + 1 : ℝ)⁻¹) • (∑ i ∈ Finset.range (m + 1), x (n + i)) - L‖ < ε
  unique_limit {x L₁ L₂} h₁ h₂ := by
    by_contra hne
    have hpos : 0 < ‖L₁ - L₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨M₁, hM₁⟩ := h₁ (‖L₁ - L₂‖ / 2) (half_pos hpos)
    obtain ⟨M₂, hM₂⟩ := h₂ (‖L₁ - L₂‖ / 2) (half_pos hpos)
    set m : ℕ := max M₁ M₂
    linarith [hM₁ m (le_max_left _ _) 0, hM₂ m (le_max_right _ _) 0,
      norm_sub_tri (((m + 1 : ℝ)⁻¹) • (∑ i ∈ Finset.range (m + 1), x (0 + i))) L₁ L₂]
  convergesTo_zero ε hε := ⟨0, fun m _ n ↦ by simpa using hε⟩
  convergesTo_add {x y L₁ L₂} hx hy ε hε := by
    obtain ⟨M₁, hM₁⟩ := hx (ε / 2) (half_pos hε)
    obtain ⟨M₂, hM₂⟩ := hy (ε / 2) (half_pos hε)
    refine ⟨max M₁ M₂, fun m hm n ↦ ?_⟩
    have hsplit :
        ((m + 1 : ℝ)⁻¹) • (∑ i ∈ Finset.range (m + 1), (x + y) (n + i)) - (L₁ + L₂) =
          (((m + 1 : ℝ)⁻¹) • (∑ i ∈ Finset.range (m + 1), x (n + i)) - L₁) +
            (((m + 1 : ℝ)⁻¹) • (∑ i ∈ Finset.range (m + 1), y (n + i)) - L₂) := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, smul_add, add_sub_add_comm]
    rw [hsplit]
    exact (norm_add_le _ _).trans_lt (by
      linarith [hM₁ m (le_of_max_le_left hm) n, hM₂ m (le_of_max_le_right hm) n])
  convergesTo_smul c {x L} hx ε hε := by
    by_cases hc : c = 0
    · subst hc; exact ⟨0, fun m _ n ↦ by simpa using hε⟩
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      obtain ⟨M, hM⟩ := hx (ε / ‖c‖) (div_pos hε hcpos)
      refine ⟨M, fun m hm n ↦ ?_⟩
      have hsplit :
          ((m + 1 : ℝ)⁻¹) • (∑ i ∈ Finset.range (m + 1), (c • x) (n + i)) - c • L =
            c • (((m + 1 : ℝ)⁻¹) • (∑ i ∈ Finset.range (m + 1), x (n + i)) - L) := by
        simp only [Pi.smul_apply, ← Finset.smul_sum, smul_comm ((m + 1 : ℝ)⁻¹) c, smul_sub]
      rw [hsplit, norm_smul, ← lt_div_iff₀' hcpos]
      exact hM m hm n

/-- Definitional unfolding of `almostSummabilityMethod.ConvergesTo`. -/
lemma almostSummabilityMethod_convergesTo_def (x : ℕ → X) (L : X) :
    (almostSummabilityMethod (X := X)).ConvergesTo x L =
      (∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℕ,
        ‖((m + 1 : ℝ)⁻¹) • (∑ i ∈ Finset.range (m + 1), x (n + i)) - L‖ < ε) := rfl

/-- Characterization of `almostSummabilityMethod.ConvergesTo`. -/
@[simp, grind =]
lemma almostSummabilityMethod_convergesTo_iff {x : ℕ → X} {L : X} :
    (almostSummabilityMethod (X := X)).ConvergesTo x L ↔
      ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℕ,
        ‖((m + 1 : ℝ)⁻¹) • (∑ i ∈ Finset.range (m + 1), x (n + i)) - L‖ < ε := Iff.rfl

/-- Almost convergence is regular: every norm-convergent sequence almost-converges to its norm
limit. -/
theorem almostSummabilityMethod_isRegular :
    (almostSummabilityMethod (X := X)).IsRegular := by
  intro x L hx ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx (ε / 2) (half_pos hε)
  set B : ℝ := ∑ k ∈ Finset.range N, ‖x k - L‖
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * B / ε)
  refine ⟨M, fun m hm n ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m + 1 := by positivity
  have himg : ((Finset.range (m + 1)).filter (fun i ↦ n + i < N)).image (fun i ↦ n + i) ⊆
      Finset.range N := by
    intro k hk; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  have hhead :
      ∑ i ∈ (Finset.range (m + 1)).filter (fun i ↦ n + i < N), ‖x (n + i) - L‖ ≤ B := by
    rw [← Finset.sum_image (f := fun k ↦ ‖x k - L‖) (g := fun i ↦ n + i)
      (fun i₁ _ i₂ _ h12 ↦ Nat.add_left_cancel h12)]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ norm_nonneg _
  have htail :
      ∑ i ∈ (Finset.range (m + 1)).filter (fun i ↦ ¬n + i < N), ‖x (n + i) - L‖ ≤
        (m + 1 : ℝ) * (ε / 2) := by
    calc
      ∑ i ∈ (Finset.range (m + 1)).filter (fun i ↦ ¬n + i < N), ‖x (n + i) - L‖
        ≤ ∑ _i ∈ (Finset.range (m + 1)).filter (fun i ↦ ¬n + i < N), (ε / 2) :=
            Finset.sum_le_sum fun i hi ↦ by
              have hlt : ‖x (n + i) - L‖ < ε / 2 := by
                simpa [dist_eq_norm] using hN (n + i) (Nat.not_lt.mp (Finset.mem_filter.mp hi).2)
              exact hlt.le
      _ ≤ ∑ _i ∈ Finset.range (m + 1), (ε / 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ by positivity
      _ = (m + 1 : ℝ) * (ε / 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add_one]
  have hsum_split :
      ∑ i ∈ Finset.range (m + 1), ‖x (n + i) - L‖ ≤ B + (m + 1 : ℝ) * (ε / 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) (fun i ↦ n + i < N)]
    linarith
  have hB_lt : ((m + 1 : ℝ)⁻¹) * B < ε / 2 := by
    have h1 : 2 * B / ε < (m + 1 : ℝ) := by
      have hm_le : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith
    rw [inv_mul_eq_div, div_lt_iff₀ hm_pos]; linarith [(div_lt_iff₀ hε).mp h1]
  change ‖almostAvg x m n - L‖ < ε
  rw [almostAvg_sub_const, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
  calc
    ((m + 1 : ℝ)⁻¹) * ‖∑ i ∈ Finset.range (m + 1), (x (n + i) - L)‖
      ≤ ((m + 1 : ℝ)⁻¹) * ∑ i ∈ Finset.range (m + 1), ‖x (n + i) - L‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hm_pos.le)
    _ ≤ ((m + 1 : ℝ)⁻¹) * (B + (m + 1 : ℝ) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hsum_split (inv_nonneg.mpr hm_pos.le)
    _ = ((m + 1 : ℝ)⁻¹) * B + ε / 2 := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
    _ < ε := by linarith

/-- Almost convergence is shift-invariant. -/
theorem almostSummabilityMethod_isShiftInvariant :
    (almostSummabilityMethod (X := X)).IsShiftInvariant := by
  intro x L hx n₀ ε hε
  obtain ⟨M, hM⟩ := hx ε hε
  refine ⟨M, fun m hm n ↦ ?_⟩
  have hshift : ∑ i ∈ Finset.range (m + 1), x ((n + i) + n₀) =
      ∑ i ∈ Finset.range (m + 1), x ((n + n₀) + i) :=
    Finset.sum_congr rfl fun i _ ↦ by ring_nf
  rw [hshift]; exact hM m hm (n + n₀)

end AlmostNormed

/-- Almost convergence preserves relaxed linear order-inequalities on any solid normed vector
lattice `E`. -/
theorem almostSummabilityMethod_preservesRelaxedLinearOrderInequalities
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [HasSolidNorm E]
    [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] :
    (almostSummabilityMethod (X := E)).PreservesRelaxedLinearOrderInequalities := by
  intro w_seq x_seq y_seq z_seq w x y z hrel hx hy hz δ hδ
  obtain ⟨u, C, hu, hC, hbound⟩ := hrel (δ / 2) (half_pos hδ)
  have hη : 0 < δ / (6 * C) := by positivity
  obtain ⟨Mx, hMx⟩ := hx (δ / (6 * C)) hη
  obtain ⟨My, hMy⟩ := hy (δ / (6 * C)) hη
  obtain ⟨Mz, hMz⟩ := hz (δ / (6 * C)) hη
  refine ⟨max Mx (max My Mz), fun m hm n ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m + 1 := by positivity
  have hlo_sum :
      -(u + C • ((almostAvg x_seq m n - x) + (almostAvg y_seq m n - y) +
        (almostAvg z_seq m n - z))) ≤ almostAvg w_seq m n - w := by
    have hsmul := smul_le_smul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.range (m + 1)) fun i _ ↦ (hbound (n + i)).1)
      (inv_nonneg.mpr hm_pos.le)
    rw [← almostAvg_sub_const] at hsmul
    have hlin : ((m + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (m + 1),
        -(u + C • ((x_seq (n + i) - x) + (y_seq (n + i) - y) + (z_seq (n + i) - z))) =
        -(u + C • ((almostAvg x_seq m n - x) + (almostAvg y_seq m n - y) +
          (almostAvg z_seq m n - z))) := by
      simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, smul_neg,
        smul_add, almostAvg_const, smul_comm ((m + 1 : ℝ)⁻¹) C, almostAvg_sub_const]
    rwa [hlin] at hsmul
  have hhi_sum :
      almostAvg w_seq m n - w ≤
        u + C • ((almostAvg x_seq m n - x) + (almostAvg y_seq m n - y) +
          (almostAvg z_seq m n - z)) := by
    have hsmul := smul_le_smul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.range (m + 1)) fun i _ ↦ (hbound (n + i)).2)
      (inv_nonneg.mpr hm_pos.le)
    rw [← almostAvg_sub_const] at hsmul
    have hlin : ((m + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (m + 1),
        (u + C • ((x_seq (n + i) - x) + (y_seq (n + i) - y) + (z_seq (n + i) - z))) =
        u + C • ((almostAvg x_seq m n - x) + (almostAvg y_seq m n - y) +
          (almostAvg z_seq m n - z)) := by
      simp only [Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, almostAvg_const,
        smul_comm ((m + 1 : ℝ)⁻¹) C, almostAvg_sub_const]
    rwa [hlin] at hsmul
  have hnorm_le : ‖almostAvg w_seq m n - w‖ ≤ ‖u‖ +
      C * (‖almostAvg x_seq m n - x‖ + ‖almostAvg y_seq m n - y‖ +
        ‖almostAvg z_seq m n - z‖) := by
    calc
      ‖almostAvg w_seq m n - w‖
        ≤ ‖u + C • ((almostAvg x_seq m n - x) + (almostAvg y_seq m n - y) +
              (almostAvg z_seq m n - z))‖ := norm_le_of_neg_le_and_le hlo_sum hhi_sum
      _ ≤ ‖u‖ + C * ‖(almostAvg x_seq m n - x) + (almostAvg y_seq m n - y) +
              (almostAvg z_seq m n - z)‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hC.le])
      _ ≤ ‖u‖ + C * (‖almostAvg x_seq m n - x‖ + ‖almostAvg y_seq m n - y‖ +
              ‖almostAvg z_seq m n - z‖) := by
          gcongr; exact (norm_add_le (_ + _) _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hx_lt : ‖almostAvg x_seq m n - x‖ < δ / (6 * C) := hMx m (le_of_max_le_left hm) n
  have hy_lt : ‖almostAvg y_seq m n - y‖ < δ / (6 * C) :=
    hMy m (le_of_max_le_left (le_of_max_le_right hm)) n
  have hz_lt : ‖almostAvg z_seq m n - z‖ < δ / (6 * C) :=
    hMz m (le_of_max_le_right (le_of_max_le_right hm)) n
  have hC_lt : C * (‖almostAvg x_seq m n - x‖ + ‖almostAvg y_seq m n - y‖ +
      ‖almostAvg z_seq m n - z‖) < δ / 2 := by
    calc
      C * (‖almostAvg x_seq m n - x‖ + ‖almostAvg y_seq m n - y‖ +
            ‖almostAvg z_seq m n - z‖)
        < C * (δ / (6 * C) + δ / (6 * C) + δ / (6 * C)) := by gcongr
      _ = δ / 2 := by field_simp; ring
  change ‖almostAvg w_seq m n - w‖ < δ
  linarith

/-- Theorem 3.8: Lorentz almost convergence preserves order-inequalities on any solid normed
vector lattice `E`. -/
theorem almostSummabilityMethod_preservesOrderInequalities
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [HasSolidNorm E]
    [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] :
    (almostSummabilityMethod (X := E)).PreservesOrderInequalities :=
  SummabilityMethod.PreservesRelaxedLinearOrderInequalities.preservesOrderInequalities
    almostSummabilityMethod_preservesRelaxedLinearOrderInequalities

private noncomputable def almostAvgPosOp {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (L : ℕ → C(K, ℝ) →ₚ[ℝ] C(K, ℝ)) (m n : ℕ) : C(K, ℝ) →ₚ[ℝ] C(K, ℝ) where
  toFun g := almostAvg (fun k ↦ L k g) m n
  map_add' _ _ := by rw [almostAvg, almostAvg, almostAvg]; ext x; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by
    rw [almostAvg, almostAvg]; ext x; simp [Finset.mul_sum, smul_eq_mul, mul_left_comm]
  monotone' _ _ hg := ContinuousMap.le_def.mpr fun x ↦ by
    have hm_pos : (0 : ℝ) < m + 1 := by positivity
    simp only [almostAvg, ContinuousMap.smul_apply, ContinuousMap.sum_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ (L (n + i)).monotone hg x) (inv_nonneg.mpr hm_pos.le)

/-- Corollary 3.9 (algebraic Korovkin theorem for almost convergence on `C([0, 1], ℝ)`). -/
theorem korovkin_algebraic_almost
    (L : ℕ → C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ)) :
    (∀ f : C(unitInterval, ℝ),
        almostSummabilityMethod.ConvergesTo (fun n ↦ L n f) f) ↔
      almostSummabilityMethod.ConvergesTo (fun n ↦ L n algTestZero) algTestZero ∧
        almostSummabilityMethod.ConvergesTo (fun n ↦ L n algTestOne) algTestOne ∧
        almostSummabilityMethod.ConvergesTo (fun n ↦ L n algTestTwo) algTestTwo := by
  refine ⟨fun h ↦ ⟨h _, h _, h _⟩, ?_⟩
  rintro ⟨h0, h1, h2⟩ f ε hε
  obtain ⟨C, hC, hbound⟩ := norm_apply_sub_le_korovkin_unitInterval f (half_pos hε)
  have hη : 0 < ε / (6 * C) := by positivity
  obtain ⟨M0, hM0⟩ := h0 (ε / (6 * C)) hη
  obtain ⟨M1, hM1⟩ := h1 (ε / (6 * C)) hη
  obtain ⟨M2, hM2⟩ := h2 (ε / (6 * C)) hη
  refine ⟨max M0 (max M1 M2), fun m hm n ↦ ?_⟩
  exact norm_sub_lt_korovkin_unitInterval (T := almostAvgPosOp L m n) f hC
    (hbound (almostAvgPosOp L m n)) (hM0 m (le_of_max_le_left hm) n)
    (hM1 m (le_of_max_le_left (le_of_max_le_right hm)) n)
    (hM2 m (le_of_max_le_right (le_of_max_le_right hm)) n)

/-- Corollary 3.9 (periodic Korovkin theorem for almost convergence on
`C(AddCircle (2 * Real.pi), ℝ)`). -/
theorem korovkin_periodic_almost
    (L : ℕ → C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] C(AddCircle (2 * Real.pi), ℝ)) :
    (∀ f : C(AddCircle (2 * Real.pi), ℝ),
        almostSummabilityMethod.ConvergesTo (fun n ↦ L n f) f) ↔
      almostSummabilityMethod.ConvergesTo (fun n ↦ L n 1) 1 ∧
        almostSummabilityMethod.ConvergesTo (fun n ↦ L n periodicSin) periodicSin ∧
        almostSummabilityMethod.ConvergesTo (fun n ↦ L n periodicCos) periodicCos := by
  refine ⟨fun h ↦ ⟨h _, h _, h _⟩, ?_⟩
  rintro ⟨h1, hsin, hcos⟩ f ε hε
  obtain ⟨C, hC, hbound⟩ := norm_apply_sub_le_korovkin_periodic f (half_pos hε)
  have hη : 0 < ε / (6 * C) := by positivity
  obtain ⟨M1, hM1⟩ := h1 (ε / (6 * C)) hη
  obtain ⟨Mcos, hMcos⟩ := hcos (ε / (6 * C)) hη
  obtain ⟨Msin, hMsin⟩ := hsin (ε / (6 * C)) hη
  refine ⟨max M1 (max Mcos Msin), fun m hm n ↦ ?_⟩
  exact norm_sub_lt_korovkin_periodic (T := almostAvgPosOp L m n) f hC
    (hbound (almostAvgPosOp L m n)) (hM1 m (le_of_max_le_left hm) n)
    (hMcos m (le_of_max_le_left (le_of_max_le_right hm)) n)
    (hMsin m (le_of_max_le_right (le_of_max_le_right hm)) n)

end AlmostMethods

end Papers.arxiv_2307_02515
