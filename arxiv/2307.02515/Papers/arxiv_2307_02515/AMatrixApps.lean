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
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# `A`-Statistical and `A`-Strong Cesàro Convergence for Korovkin Theorems

This module formalizes Corollary 3.6 of `main.tex`
(`arXiv:2307.02515v1`, Section 3, lines 442–465):

* `A`-strong Cesàro summability and `A`-statistical convergence induced by a non-negative
  row-summable infinite matrix `A : ℕ → ℕ → ℝ` whose row sums are uniformly bounded above and
  eventually bounded below by a positive constant;
* Preservation of relaxed and strict norm inequalities by both methods;
* Connor's (1988) equivalence between `A`-strong Cesàro convergence and `A`-statistical
  convergence on norm-bounded sequences;
* Both algebraic (`C([0, 1], ℝ)`) and trigonometric (`C(AddCircle (2 * Real.pi), ℝ)`) Korovkin
  approximation theorems for `A`-strong Cesàro and `A`-statistical convergence.

## Main declarations

* `Papers.arxiv_2307_02515.IsNonnegRowSummableMatrix`: non-negative row-summable infinite matrix
  with uniformly bounded row sums and eventually positive row-sum lower bound.
* `Papers.arxiv_2307_02515.aStrongSummabilityMethod`,
  `Papers.arxiv_2307_02515.aStatSummabilityMethod`: `A`-strong Cesàro and `A`-statistical
  linear summability methods on real normed spaces.
* `Papers.arxiv_2307_02515.aStrongSummabilityMethod_preservesRelaxedInequalities`,
  `Papers.arxiv_2307_02515.aStrongSummabilityMethod_preservesInequalities`,
  `Papers.arxiv_2307_02515.aStatSummabilityMethod_preservesRelaxedInequalities`,
  `Papers.arxiv_2307_02515.aStatSummabilityMethod_preservesInequalities`: inequality-preservation
  properties.
* `Papers.arxiv_2307_02515.aStrongSummabilityMethod_convergesTo_iff_aStat_of_bounded`: Connor's
  (1988) equivalence on norm-bounded sequences.
* `Papers.arxiv_2307_02515.korovkin_algebraic_aStrong`,
  `Papers.arxiv_2307_02515.korovkin_periodic_aStrong`,
  `Papers.arxiv_2307_02515.korovkin_algebraic_aStat`,
  `Papers.arxiv_2307_02515.korovkin_periodic_aStat`: Corollary 3.6.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.02515v1`, Section 3,
lines 442–465):
* `A`-strong summability and `A`-statistical convergence definitions (lines 442–448):
  `IsNonnegRowSummableMatrix`, `aStrongSummabilityMethod`, `aStatSummabilityMethod`.
* Connor's (1988) equivalence on bounded sequences (line 448):
  `aStrongSummabilityMethod_convergesTo_iff_aStat_of_bounded`.
* Corollary 3.6 (lines 449–465): `aStrongSummabilityMethod_preservesInequalities`,
  `aStatSummabilityMethod_preservesInequalities`, `korovkin_algebraic_aStrong`,
  `korovkin_periodic_aStrong`, `korovkin_algebraic_aStat`, `korovkin_periodic_aStat`.

## Formalization Notes

See `README.md#formalization-notes` (Section 3, Corollary 3.6, line 450: non-vanishing row sums
and row summability are required for uniqueness of `A`-strong and `A`-statistical limits).
-/

public section

namespace Papers.arxiv_2307_02515

open Filter Set
open scoped Topology unitInterval

local instance instFactPosTwoMulPi_aMatrixApps : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private lemma ite_nonneg_of_nonneg {a : ℝ} (ha : 0 ≤ a) (p : Prop) [Decidable p] :
    0 ≤ if p then a else 0 := by split_ifs <;> [exact ha; exact le_rfl]

private lemma norm_sub_tri {X : Type*} [NormedAddCommGroup X] (x L₁ L₂ : X) :
    ‖L₁ - L₂‖ ≤ ‖x - L₁‖ + ‖x - L₂‖ := by
  simpa only [sub_add_sub_cancel, norm_sub_rev] using norm_add_le (L₁ - x) (x - L₂)

private lemma norm_add_sub_tri {X : Type*} [NormedAddCommGroup X] (x y L₁ L₂ : X) :
    ‖(x + y) - (L₁ + L₂)‖ ≤ ‖x - L₁‖ + ‖y - L₂‖ := by
  simpa only [add_sub_add_comm] using norm_add_le (x - L₁) (y - L₂)

/-! ### `A`-Statistical and `A`-Strong Cesàro Convergence (Corollary 3.6) -/

section AMatrixMethods

/-- A non-negative infinite matrix `A : ℕ → ℕ → ℝ` whose rows are summable, uniformly bounded
above in row sum, and eventually bounded below by a positive constant (ensuring uniqueness of
`A`-strong and `A`-statistical limits and well-defined infinite series). -/
structure IsNonnegRowSummableMatrix (A : ℕ → ℕ → ℝ) : Prop where
  /-- All entries of `A` are non-negative. -/
  nonneg : ∀ i j, 0 ≤ A i j
  /-- Every row of `A` is summable. -/
  row_summable : ∀ n, Summable (A n)
  /-- Row sums of `A` are uniformly bounded above. -/
  row_sum_bdd : ∃ M : ℝ, ∀ n, ∑' j, A n j ≤ M
  /-- Row sums of `A` are eventually bounded below by a positive constant. -/
  row_sum_pos_eventually : ∃ c > 0, ∀ᶠ n in Filter.atTop, c ≤ ∑' j, A n j

/-- Definitional unfolding of `IsNonnegRowSummableMatrix`. -/
lemma isNonnegRowSummableMatrix_def (A : ℕ → ℕ → ℝ) :
    IsNonnegRowSummableMatrix A ↔
      (∀ i j, 0 ≤ A i j) ∧ (∀ n, Summable (A n)) ∧ (∃ M : ℝ, ∀ n, ∑' j, A n j ≤ M) ∧
        (∃ c > 0, ∀ᶠ n in Filter.atTop, c ≤ ∑' j, A n j) :=
  ⟨fun h ↦ ⟨h.nonneg, h.row_summable, h.row_sum_bdd, h.row_sum_pos_eventually⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

private lemma IsNonnegRowSummableMatrix.exists_row_sum_pos_bound {A : ℕ → ℕ → ℝ}
    (hA : IsNonnegRowSummableMatrix A) : ∃ M > 0, ∀ n, ∑' j, A n j ≤ M := by
  obtain ⟨M, hM⟩ := hA.row_sum_bdd
  exact ⟨max M 1, zero_lt_one.trans_le (le_max_right _ _), fun n ↦ (hM n).trans (le_max_left _ _)⟩

private lemma IsNonnegRowSummableMatrix.summable_indicator {A : ℕ → ℕ → ℝ}
    (hA : IsNonnegRowSummableMatrix A) (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    Summable (fun j ↦ if P j then A n j else 0) :=
  Summable.of_nonneg_of_le (fun j ↦ ite_nonneg_of_nonneg (hA.nonneg n j) (P j))
    (fun j ↦ by split_ifs <;> [exact le_rfl; exact hA.nonneg n j]) (hA.row_summable n)

private lemma IsNonnegRowSummableMatrix.summable_mul_of_bdd {A : ℕ → ℕ → ℝ}
    (hA : IsNonnegRowSummableMatrix A) {g : ℕ → ℝ} {B : ℝ} (hg0 : ∀ j, 0 ≤ g j)
    (hgB : ∀ j, g j ≤ B) (n : ℕ) : Summable (fun j ↦ A n j * g j) :=
  Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hA.nonneg n j) (hg0 j))
    (fun j ↦ mul_le_mul_of_nonneg_left (hgB j) (hA.nonneg n j)) ((hA.row_summable n).mul_right B)

section AMethodsNormed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `A`-strong Cesàro summability on a real normed space `X`: `x_j →^{w(A)} L` iff for every `n`,
`j ↦ A n j * ‖x j - L‖` is summable and `∑' j, A n j * ‖x j - L‖ → 0` as `n → ∞`. -/
@[expose] noncomputable def aStrongSummabilityMethod (A : ℕ → ℕ → ℝ)
    (hA : IsNonnegRowSummableMatrix A) : SummabilityMethod X where
  ConvergesTo x L :=
    (∀ n, Summable (fun j ↦ A n j * ‖x j - L‖)) ∧
      Filter.Tendsto (fun n ↦ ∑' j, A n j * ‖x j - L‖) Filter.atTop (nhds 0)
  unique_limit {x L₁ L₂} h₁ h₂ := by
    by_contra hne
    have hpos : 0 < ‖L₁ - L₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨c, hc, hev⟩ := hA.row_sum_pos_eventually
    have hsum_le : ∀ n, (∑' j, A n j) * ‖L₁ - L₂‖ ≤
        (∑' j, A n j * ‖x j - L₁‖) + (∑' j, A n j * ‖x j - L₂‖) := fun n ↦ by
      rw [← tsum_mul_right, ← (h₁.1 n).tsum_add (h₂.1 n)]
      refine ((hA.row_summable n).mul_right ‖L₁ - L₂‖).tsum_le_tsum (fun j ↦ ?_)
        ((h₁.1 n).add (h₂.1 n))
      linarith [mul_le_mul_of_nonneg_left (norm_sub_tri (x j) L₁ L₂) (hA.nonneg n j)]
    have hle0 : c * ‖L₁ - L₂‖ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using h₁.2.add h₂.2)
        (hev.mono fun n hn ↦ (mul_le_mul_of_nonneg_right hn hpos.le).trans (hsum_le n))
    linarith [mul_pos hc hpos]
  convergesTo_zero := ⟨fun _ ↦ by simp, by simp⟩
  convergesTo_add {x y L₁ L₂} hx hy := by
    have hpt : ∀ n j,
        A n j * ‖(x + y) j - (L₁ + L₂)‖ ≤ A n j * ‖x j - L₁‖ + A n j * ‖y j - L₂‖ := fun n j ↦ by
      simpa only [Pi.add_apply, mul_add] using
        mul_le_mul_of_nonneg_left (norm_add_sub_tri (x j) (y j) L₁ L₂) (hA.nonneg n j)
    have hsum : ∀ n, Summable (fun j ↦ A n j * ‖(x + y) j - (L₁ + L₂)‖) := fun n ↦
      Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hA.nonneg n j) (norm_nonneg _))
        (hpt n) ((hx.1 n).add (hy.1 n))
    refine ⟨hsum, squeeze_zero (fun n ↦ tsum_nonneg fun j ↦ mul_nonneg (hA.nonneg n j)
      (norm_nonneg _)) (fun n ↦ ?_) (by simpa using hx.2.add hy.2)⟩
    rw [← (hx.1 n).tsum_add (hy.1 n)]
    exact (hsum n).tsum_le_tsum (hpt n) ((hx.1 n).add (hy.1 n))
  convergesTo_smul c {x L} hx := by
    have hrew : ∀ n j, A n j * ‖(c • x) j - c • L‖ = ‖c‖ * (A n j * ‖x j - L‖) := fun n j ↦ by
      simp only [Pi.smul_apply, ← smul_sub, norm_smul]; ring
    refine ⟨fun n ↦ ?_, ?_⟩
    · simp_rw [hrew]; exact (hx.1 n).mul_left ‖c‖
    · simp_rw [hrew, tsum_mul_left]; simpa using hx.2.const_mul ‖c‖

/-- Definitional unfolding of `(aStrongSummabilityMethod A hA).ConvergesTo`. -/
lemma aStrongSummabilityMethod_convergesTo_def (A : ℕ → ℕ → ℝ) (hA : IsNonnegRowSummableMatrix A)
    (x : ℕ → X) (L : X) :
    (aStrongSummabilityMethod A hA).ConvergesTo x L =
      ((∀ n, Summable (fun j ↦ A n j * ‖x j - L‖)) ∧
        Filter.Tendsto (fun n ↦ ∑' j, A n j * ‖x j - L‖) Filter.atTop (nhds 0)) := rfl

/-- Characterization of `(aStrongSummabilityMethod A hA).ConvergesTo`. -/
@[simp, grind =]
lemma aStrongSummabilityMethod_convergesTo_iff {A : ℕ → ℕ → ℝ} {hA : IsNonnegRowSummableMatrix A}
    {x : ℕ → X} {L : X} :
    (aStrongSummabilityMethod A hA).ConvergesTo x L ↔
      (∀ n, Summable (fun j ↦ A n j * ‖x j - L‖)) ∧
        Filter.Tendsto (fun n ↦ ∑' j, A n j * ‖x j - L‖) Filter.atTop (nhds 0) := Iff.rfl

/-- `A`-statistical convergence on a real normed space `X`: `x_j →^{S_A} L` iff for every `ε > 0`,
`∑' j, (if ε ≤ ‖x j - L‖ then A n j else 0) → 0` as `n → ∞`. -/
@[expose] noncomputable def aStatSummabilityMethod (A : ℕ → ℕ → ℝ)
    (hA : IsNonnegRowSummableMatrix A) : SummabilityMethod X where
  ConvergesTo x L :=
    ∀ ε > 0,
      (∀ n, Summable (fun j ↦ if ε ≤ ‖x j - L‖ then A n j else 0)) ∧
        Filter.Tendsto (fun n ↦ ∑' j, if ε ≤ ‖x j - L‖ then A n j else 0) Filter.atTop (nhds 0)
  unique_limit {x L₁ L₂} h₁ h₂ := by
    by_contra hne
    have hpos : 0 < ‖L₁ - L₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    set ε : ℝ := ‖L₁ - L₂‖ / 2 with hε_def
    have hε : 0 < ε := half_pos hpos
    obtain ⟨c, hc, hev⟩ := hA.row_sum_pos_eventually
    have hsum_le : ∀ n, ∑' j, A n j ≤
        (∑' j, if ε ≤ ‖x j - L₁‖ then A n j else 0) +
          (∑' j, if ε ≤ ‖x j - L₂‖ then A n j else 0) := fun n ↦ by
      rw [← ((h₁ ε hε).1 n).tsum_add ((h₂ ε hε).1 n)]
      refine (hA.row_summable n).tsum_le_tsum (fun j ↦ ?_) (((h₁ ε hε).1 n).add ((h₂ ε hε).1 n))
      have h1nn := ite_nonneg_of_nonneg (hA.nonneg n j) (ε ≤ ‖x j - L₁‖)
      have h2nn := ite_nonneg_of_nonneg (hA.nonneg n j) (ε ≤ ‖x j - L₂‖)
      by_cases h1 : ε ≤ ‖x j - L₁‖
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim)]; linarith
      · by_cases h2 : ε ≤ ‖x j - L₂‖
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h h2).elim)]; linarith
        · exfalso; push Not at h1 h2; linarith [norm_sub_tri (x j) L₁ L₂, hε_def]
    have hle0 : c ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds
        (by simpa using (h₁ ε hε).2.add (h₂ ε hε).2) (hev.mono fun n hn ↦ hn.trans (hsum_le n))
    linarith
  convergesTo_zero ε hε := by
    have h0 : ∀ n j, (if ε ≤ ‖(0 : ℕ → X) j - 0‖ then A n j else 0) = 0 := fun n j ↦ by
      simp [not_le_of_gt hε]
    refine ⟨fun n ↦ ?_, ?_⟩
    · simp_rw [h0]; exact summable_zero
    · simp_rw [h0]; simp
  convergesTo_add {x y L₁ L₂} hx hy ε hε := by
    have hε2 : 0 < ε / 2 := half_pos hε
    refine ⟨fun n ↦ hA.summable_indicator _ n, squeeze_zero
      (fun n ↦ tsum_nonneg fun j ↦ ite_nonneg_of_nonneg (hA.nonneg n j) _) (fun n ↦ ?_)
      (by simpa using (hx (ε / 2) hε2).2.add (hy (ε / 2) hε2).2)⟩
    rw [← ((hx (ε / 2) hε2).1 n).tsum_add ((hy (ε / 2) hε2).1 n)]
    refine (hA.summable_indicator _ n).tsum_le_tsum (fun j ↦ ?_)
      (((hx (ε / 2) hε2).1 n).add ((hy (ε / 2) hε2).1 n))
    have h1nn := ite_nonneg_of_nonneg (hA.nonneg n j) (ε / 2 ≤ ‖x j - L₁‖)
    have h2nn := ite_nonneg_of_nonneg (hA.nonneg n j) (ε / 2 ≤ ‖y j - L₂‖)
    by_cases hxy : ε ≤ ‖(x + y) j - (L₁ + L₂)‖
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hxy).elim)]
      by_cases h1 : ε / 2 ≤ ‖x j - L₁‖
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim)]; linarith
      · by_cases h2 : ε / 2 ≤ ‖y j - L₂‖
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h h2).elim)]; linarith
        · exfalso; push Not at h1 h2; simp only [Pi.add_apply] at hxy
          linarith [norm_add_sub_tri (x j) (y j) L₁ L₂]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hxy h).elim)]; linarith
  convergesTo_smul c {x L} hx ε hε := by
    by_cases hc : c = 0
    · subst hc
      have h0 : ∀ n j, (if ε ≤ ‖((0 : ℝ) • x) j - (0 : ℝ) • L‖ then A n j else 0) = 0 :=
        fun n j ↦ by simp [not_le_of_gt hε]
      refine ⟨fun n ↦ ?_, ?_⟩
      · simp_rw [h0]; exact summable_zero
      · simp_rw [h0]; simp
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hcond : ∀ j, (ε ≤ ‖(c • x) j - c • L‖) ↔ (ε / ‖c‖ ≤ ‖x j - L‖) := fun j ↦ by
        simp only [Pi.smul_apply, ← smul_sub, norm_smul, div_le_iff₀ hcpos, mul_comm]
      simpa only [hcond] using hx (ε / ‖c‖) (div_pos hε hcpos)

/-- Definitional unfolding of `(aStatSummabilityMethod A hA).ConvergesTo`. -/
lemma aStatSummabilityMethod_convergesTo_def (A : ℕ → ℕ → ℝ) (hA : IsNonnegRowSummableMatrix A)
    (x : ℕ → X) (L : X) :
    (aStatSummabilityMethod A hA).ConvergesTo x L =
      (∀ ε > 0,
        (∀ n, Summable (fun j ↦ if ε ≤ ‖x j - L‖ then A n j else 0)) ∧
          Filter.Tendsto (fun n ↦ ∑' j, if ε ≤ ‖x j - L‖ then A n j else 0)
            Filter.atTop (nhds 0)) := rfl

/-- Characterization of `(aStatSummabilityMethod A hA).ConvergesTo`. -/
@[simp, grind =]
lemma aStatSummabilityMethod_convergesTo_iff {A : ℕ → ℕ → ℝ} {hA : IsNonnegRowSummableMatrix A}
    {x : ℕ → X} {L : X} :
    (aStatSummabilityMethod A hA).ConvergesTo x L ↔
      ∀ ε > 0,
        (∀ n, Summable (fun j ↦ if ε ≤ ‖x j - L‖ then A n j else 0)) ∧
          Filter.Tendsto (fun n ↦ ∑' j, if ε ≤ ‖x j - L‖ then A n j else 0)
            Filter.atTop (nhds 0) := Iff.rfl

/-- `A`-strong Cesàro summability preserves relaxed norm inequalities. -/
theorem aStrongSummabilityMethod_preservesRelaxedInequalities (A : ℕ → ℕ → ℝ)
    (hA : IsNonnegRowSummableMatrix A) :
    (aStrongSummabilityMethod (X := X) A hA).PreservesRelaxedInequalities := by
  intro w_seq x_seq y_seq z_seq w x y z hrel hx hy hz
  obtain ⟨C₁, hC₁, hbound₁⟩ := hrel 1 zero_lt_one
  have hsum_w : ∀ n, Summable (fun j ↦ A n j * ‖w_seq j - w‖) := fun n ↦
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hA.nonneg n j) (norm_nonneg _))
      (fun j ↦ by linarith [mul_le_mul_of_nonneg_left (hbound₁ j) (hA.nonneg n j)])
      ((hA.row_summable n).add (((hx.1 n).add (hy.1 n)).add (hz.1 n) |>.mul_left C₁))
  refine ⟨hsum_w, Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
  obtain ⟨M, hMpos, hM⟩ := hA.exists_row_sum_pos_bound
  set ε : ℝ := δ / (2 * M)
  have hε : 0 < ε := by positivity
  obtain ⟨C, hC, hbound⟩ := hrel ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (by simpa using ((hx.2.add hy.2).add hz.2).const_mul C :
      Filter.Tendsto (fun n ↦ C * ((∑' j, A n j * ‖x_seq j - x‖) +
        (∑' j, A n j * ‖y_seq j - y‖) + (∑' j, A n j * ‖z_seq j - z‖)))
        Filter.atTop (nhds 0)) (δ / 2) (half_pos hδ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnn : 0 ≤ (∑' j, A n j * ‖x_seq j - x‖) + (∑' j, A n j * ‖y_seq j - y‖) +
      (∑' j, A n j * ‖z_seq j - z‖) := by
    have h0 : ∀ s : ℕ → X, ∀ l : X, 0 ≤ ∑' j, A n j * ‖s j - l‖ := fun _ _ ↦
      tsum_nonneg fun j ↦ mul_nonneg (hA.nonneg n j) (norm_nonneg _)
    linarith [h0 x_seq x, h0 y_seq y, h0 z_seq z]
  have hrhs_lt : C * ((∑' j, A n j * ‖x_seq j - x‖) + (∑' j, A n j * ‖y_seq j - y‖) +
      (∑' j, A n j * ‖z_seq j - z‖)) < δ / 2 := by
    simpa [Real.dist_eq, abs_of_pos hC, abs_of_nonneg hnn] using hN n hn
  have htsum_bound : ∑' j, A n j * ‖w_seq j - w‖ ≤ ε * (∑' j, A n j) +
      C * ((∑' j, A n j * ‖x_seq j - x‖) + (∑' j, A n j * ‖y_seq j - y‖) +
        (∑' j, A n j * ‖z_seq j - z‖)) := by
    calc
      ∑' j, A n j * ‖w_seq j - w‖
        ≤ ∑' j, (ε * A n j +
            C * (A n j * ‖x_seq j - x‖ + A n j * ‖y_seq j - y‖ + A n j * ‖z_seq j - z‖)) :=
          (hsum_w n).tsum_le_tsum
            (fun j ↦ by linarith [mul_le_mul_of_nonneg_left (hbound j) (hA.nonneg n j)])
            (((hA.row_summable n).mul_left ε).add
              ((((hx.1 n).add (hy.1 n)).add (hz.1 n)).mul_left C))
      _ = ε * (∑' j, A n j) + C * ((∑' j, A n j * ‖x_seq j - x‖) +
            (∑' j, A n j * ‖y_seq j - y‖) + (∑' j, A n j * ‖z_seq j - z‖)) := by
          rw [((hA.row_summable n).mul_left ε).tsum_add
            ((((hx.1 n).add (hy.1 n)).add (hz.1 n)).mul_left C),
            tsum_mul_left, tsum_mul_left,
            ((hx.1 n).add (hy.1 n)).tsum_add (hz.1 n), (hx.1 n).tsum_add (hy.1 n)]
  have hεM : ε * (∑' j, A n j) ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_left (hM n) hε.le).trans_eq (by dsimp [ε]; field_simp)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (tsum_nonneg fun j ↦ mul_nonneg (hA.nonneg n j) (norm_nonneg _))]
  linarith

/-- `A`-strong Cesàro summability preserves norm inequalities (Corollary 3.6). -/
theorem aStrongSummabilityMethod_preservesInequalities (A : ℕ → ℕ → ℝ)
    (hA : IsNonnegRowSummableMatrix A) :
    (aStrongSummabilityMethod (X := X) A hA).PreservesInequalities :=
  SummabilityMethod.PreservesRelaxedInequalities.preservesInequalities
    (aStrongSummabilityMethod_preservesRelaxedInequalities A hA)

/-- `A`-statistical convergence preserves relaxed norm inequalities. -/
theorem aStatSummabilityMethod_preservesRelaxedInequalities (A : ℕ → ℕ → ℝ)
    (hA : IsNonnegRowSummableMatrix A) :
    (aStatSummabilityMethod (X := X) A hA).PreservesRelaxedInequalities := by
  intro w_seq x_seq y_seq z_seq w x y z hrel hx hy hz ε hε
  obtain ⟨C, hC, hbound⟩ := hrel (ε / 2) (half_pos hε)
  set δ : ℝ := ε / (6 * C)
  have hδ : 0 < δ := by positivity
  refine ⟨fun n ↦ hA.summable_indicator _ n, squeeze_zero
    (fun n ↦ tsum_nonneg fun j ↦ ite_nonneg_of_nonneg (hA.nonneg n j) _) (fun n ↦ ?_)
    (by simpa using ((hx δ hδ).2.add (hy δ hδ).2).add (hz δ hδ).2)⟩
  rw [← ((hx δ hδ).1 n).tsum_add ((hy δ hδ).1 n),
    ← (((hx δ hδ).1 n).add ((hy δ hδ).1 n)).tsum_add ((hz δ hδ).1 n)]
  refine (hA.summable_indicator _ n).tsum_le_tsum (fun j ↦ ?_)
    ((((hx δ hδ).1 n).add ((hy δ hδ).1 n)).add ((hz δ hδ).1 n))
  have h1nn := ite_nonneg_of_nonneg (hA.nonneg n j) (δ ≤ ‖x_seq j - x‖)
  have h2nn := ite_nonneg_of_nonneg (hA.nonneg n j) (δ ≤ ‖y_seq j - y‖)
  have h3nn := ite_nonneg_of_nonneg (hA.nonneg n j) (δ ≤ ‖z_seq j - z‖)
  by_cases hw : ε ≤ ‖w_seq j - w‖
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hw).elim)]
    by_cases h1 : δ ≤ ‖x_seq j - x‖
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim)]; linarith
    · by_cases h2 : δ ≤ ‖y_seq j - y‖
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h h2).elim)]; linarith
      · by_cases h3 : δ ≤ ‖z_seq j - z‖
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h h3).elim)]; linarith
        · exfalso; push Not at h1 h2 h3
          have hle : ‖w_seq j - w‖ < ε := by
            calc
              ‖w_seq j - w‖ ≤ ε / 2 + C * (‖x_seq j - x‖ + ‖y_seq j - y‖ + ‖z_seq j - z‖) :=
                hbound j
              _ < ε / 2 + C * (δ + δ + δ) := by gcongr
              _ = ε := by dsimp [δ]; field_simp; ring
          linarith
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hw h).elim)]; linarith

/-- `A`-statistical convergence preserves norm inequalities (Corollary 3.6). -/
theorem aStatSummabilityMethod_preservesInequalities (A : ℕ → ℕ → ℝ)
    (hA : IsNonnegRowSummableMatrix A) :
    (aStatSummabilityMethod (X := X) A hA).PreservesInequalities :=
  SummabilityMethod.PreservesRelaxedInequalities.preservesInequalities
    (aStatSummabilityMethod_preservesRelaxedInequalities A hA)

/-- Every `A`-strong Cesàro limit is an `A`-statistical limit. -/
theorem aStrongSummabilityMethod_convergesTo_aStat {A : ℕ → ℕ → ℝ}
    {hA : IsNonnegRowSummableMatrix A} {x : ℕ → X} {L : X}
    (h : (aStrongSummabilityMethod A hA).ConvergesTo x L) :
    (aStatSummabilityMethod A hA).ConvergesTo x L := by
  intro ε hε
  refine ⟨fun n ↦ hA.summable_indicator _ n, squeeze_zero
    (fun n ↦ tsum_nonneg fun j ↦ ite_nonneg_of_nonneg (hA.nonneg n j) _) (fun n ↦ ?_)
    (by simpa using h.2.const_mul (ε⁻¹))⟩
  rw [← tsum_mul_left]
  refine (hA.summable_indicator _ n).tsum_le_tsum (fun j ↦ ?_) ((h.1 n).mul_left ε⁻¹)
  split_ifs with hj
  · rw [mul_comm ε⁻¹, le_mul_inv_iff₀ hε]; exact mul_le_mul_of_nonneg_left hj (hA.nonneg n j)
  · exact mul_nonneg (inv_nonneg.mpr hε.le) (mul_nonneg (hA.nonneg n j) (norm_nonneg _))

/-- Connor's (1988) equivalence: on norm-bounded sequences, `A`-strong Cesàro convergence and
`A`-statistical convergence coincide. -/
theorem aStrongSummabilityMethod_convergesTo_iff_aStat_of_bounded {A : ℕ → ℕ → ℝ}
    (hA : IsNonnegRowSummableMatrix A) {x : ℕ → X} (hbdd : Bornology.IsBounded (Set.range x))
    (L : X) :
    (aStrongSummabilityMethod A hA).ConvergesTo x L ↔
      (aStatSummabilityMethod A hA).ConvergesTo x L := by
  refine ⟨aStrongSummabilityMethod_convergesTo_aStat, fun hstat ↦ ?_⟩
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall L).mp hbdd
  set K : ℝ := max B 1
  have hK_pos : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  have hK_bound : ∀ j, ‖x j - L‖ ≤ K := fun j ↦ by
    have hj : x j ∈ Metric.closedBall L B := hB (mem_range_self j)
    rw [Metric.mem_closedBall, dist_eq_norm] at hj; exact hj.trans (le_max_left _ _)
  have hsum : ∀ n, Summable (fun j ↦ A n j * ‖x j - L‖) := fun n ↦
    hA.summable_mul_of_bdd (fun _ ↦ norm_nonneg _) hK_bound n
  refine ⟨hsum, Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
  obtain ⟨M, hMpos, hM⟩ := hA.exists_row_sum_pos_bound
  set ε : ℝ := δ / (2 * M)
  have hε : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (by simpa using (hstat ε hε).2.const_mul K :
      Filter.Tendsto (fun n ↦ K * ∑' j, if ε ≤ ‖x j - L‖ then A n j else 0)
        Filter.atTop (nhds 0)) (δ / 2) (half_pos hδ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnn : 0 ≤ ∑' j, if ε ≤ ‖x j - L‖ then A n j else 0 :=
    tsum_nonneg fun j ↦ ite_nonneg_of_nonneg (hA.nonneg n j) _
  have hK_lt : K * (∑' j, if ε ≤ ‖x j - L‖ then A n j else 0) < δ / 2 := by
    simpa [Real.dist_eq, abs_of_pos hK_pos, abs_of_nonneg hnn] using hN n hn
  have hle : ∑' j, A n j * ‖x j - L‖ ≤
      K * (∑' j, if ε ≤ ‖x j - L‖ then A n j else 0) + ε * (∑' j, A n j) := by
    calc
      ∑' j, A n j * ‖x j - L‖
        ≤ ∑' j, (K * (if ε ≤ ‖x j - L‖ then A n j else 0) + ε * A n j) := by
          refine (hsum n).tsum_le_tsum (fun j ↦ ?_)
            ((((hstat ε hε).1 n).mul_left K).add ((hA.row_summable n).mul_left ε))
          by_cases hj : ε ≤ ‖x j - L‖
          · rw [ite_eq_left_iff.mpr (fun h ↦ (h hj).elim)]
            have h1 : A n j * ‖x j - L‖ ≤ K * A n j := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hK_bound j) (hA.nonneg n j)
            linarith [mul_nonneg hε.le (hA.nonneg n j)]
          · rw [ite_eq_right_iff.mpr (fun h ↦ (hj h).elim), mul_zero, zero_add, mul_comm]
            push Not at hj; exact mul_le_mul_of_nonneg_right hj.le (hA.nonneg n j)
      _ = K * (∑' j, if ε ≤ ‖x j - L‖ then A n j else 0) + ε * (∑' j, A n j) := by
          rw [(((hstat ε hε).1 n).mul_left K).tsum_add ((hA.row_summable n).mul_left ε),
            tsum_mul_left, tsum_mul_left]
  have hεM : ε * (∑' j, A n j) ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_left (hM n) hε.le).trans_eq (by dsimp [ε]; field_simp)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (tsum_nonneg fun j ↦ mul_nonneg (hA.nonneg n j) (norm_nonneg _))]
  linarith

end AMethodsNormed

/-- Corollary 3.6 (algebraic Korovkin theorem for `A`-strong Cesàro summability on
`C([0, 1], ℝ)`). -/
theorem korovkin_algebraic_aStrong (A : ℕ → ℕ → ℝ) (hA : IsNonnegRowSummableMatrix A)
    (L : ℕ → C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ)) :
    (∀ f : C(unitInterval, ℝ),
        (aStrongSummabilityMethod A hA).ConvergesTo (fun n ↦ L n f) f) ↔
      (aStrongSummabilityMethod A hA).ConvergesTo (fun n ↦ L n algTestZero) algTestZero ∧
        (aStrongSummabilityMethod A hA).ConvergesTo (fun n ↦ L n algTestOne) algTestOne ∧
        (aStrongSummabilityMethod A hA).ConvergesTo (fun n ↦ L n algTestTwo) algTestTwo :=
  korovkin_algebraic_iff (aStrongSummabilityMethod A hA)
    (Or.inl (aStrongSummabilityMethod_preservesRelaxedInequalities A hA)) L

/-- Corollary 3.6 (periodic Korovkin theorem for `A`-strong Cesàro summability on
`C(AddCircle (2 * Real.pi), ℝ)`). -/
theorem korovkin_periodic_aStrong (A : ℕ → ℕ → ℝ) (hA : IsNonnegRowSummableMatrix A)
    (L : ℕ → C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] C(AddCircle (2 * Real.pi), ℝ)) :
    (∀ f : C(AddCircle (2 * Real.pi), ℝ),
        (aStrongSummabilityMethod A hA).ConvergesTo (fun n ↦ L n f) f) ↔
      (aStrongSummabilityMethod A hA).ConvergesTo (fun n ↦ L n 1) 1 ∧
        (aStrongSummabilityMethod A hA).ConvergesTo (fun n ↦ L n periodicSin) periodicSin ∧
        (aStrongSummabilityMethod A hA).ConvergesTo (fun n ↦ L n periodicCos) periodicCos :=
  korovkin_periodic_iff (Or.inl (aStrongSummabilityMethod_preservesRelaxedInequalities A hA)) L

/-- Corollary 3.6 (algebraic Korovkin theorem for `A`-statistical convergence on
`C([0, 1], ℝ)`). -/
theorem korovkin_algebraic_aStat (A : ℕ → ℕ → ℝ) (hA : IsNonnegRowSummableMatrix A)
    (L : ℕ → C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ)) :
    (∀ f : C(unitInterval, ℝ),
        (aStatSummabilityMethod A hA).ConvergesTo (fun n ↦ L n f) f) ↔
      (aStatSummabilityMethod A hA).ConvergesTo (fun n ↦ L n algTestZero) algTestZero ∧
        (aStatSummabilityMethod A hA).ConvergesTo (fun n ↦ L n algTestOne) algTestOne ∧
        (aStatSummabilityMethod A hA).ConvergesTo (fun n ↦ L n algTestTwo) algTestTwo :=
  korovkin_algebraic_iff (aStatSummabilityMethod A hA)
    (Or.inl (aStatSummabilityMethod_preservesRelaxedInequalities A hA)) L

/-- Corollary 3.6 (periodic Korovkin theorem for `A`-statistical convergence on
`C(AddCircle (2 * Real.pi), ℝ)`). -/
theorem korovkin_periodic_aStat (A : ℕ → ℕ → ℝ) (hA : IsNonnegRowSummableMatrix A)
    (L : ℕ → C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] C(AddCircle (2 * Real.pi), ℝ)) :
    (∀ f : C(AddCircle (2 * Real.pi), ℝ),
        (aStatSummabilityMethod A hA).ConvergesTo (fun n ↦ L n f) f) ↔
      (aStatSummabilityMethod A hA).ConvergesTo (fun n ↦ L n 1) 1 ∧
        (aStatSummabilityMethod A hA).ConvergesTo (fun n ↦ L n periodicSin) periodicSin ∧
        (aStatSummabilityMethod A hA).ConvergesTo (fun n ↦ L n periodicCos) periodicCos :=
  korovkin_periodic_iff (Or.inl (aStatSummabilityMethod_preservesRelaxedInequalities A hA)) L

end AMatrixMethods

end Papers.arxiv_2307_02515
