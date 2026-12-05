module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Brown-Sarre, Gerardo González Robert,
   Mumtaz Hussain, "Metrical properties of weighted products of consecutive L\"uroth digits",
   arXiv:2306.06886 (arXiv:2306.06886v1), https://arxiv.org/abs/2306.06886v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2306_06886.CantorConstruction

import Mathlib.Topology.Order.DenselyOrdered

/-!
# Cantor Probability Measure and Fundamental Interval Formulas

This module constructs the coordinate probability mass functions, the infinite product measure $\nu$
on $\mathscr{D}^{\mathbb{N}}$, and its pushforward $\mu = \Lambda_* \nu$ supported on the
parameterized two-weight Lüroth Cantor set $E$, and establishes exact fundamental interval measure
formulas from Section 5.2.4 of Brown-Sarre, González Robert, and Hussain (`arXiv:2306.06886v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_06886.balanceBase_alpha0_rpow_eq`,
  `Papers.arxiv_2306_06886.sum_normalWeight_eq_finitePressure`: equivalence between the
  normal-coordinate Cantor weights and `finitePressure t B M s`.
* `Papers.arxiv_2306_06886.cantorCoordWeightReal`,
  `Papers.arxiv_2306_06886.cantorCoordWeight`,
  `Papers.arxiv_2306_06886.cantorCoordPMF`: coordinate weights and probability mass functions on
  `LurothDigit` at jump and normal positions.
* `Papers.arxiv_2306_06886.cantorSymMeasure`,
  `Papers.arxiv_2306_06886.cantorMeasure`,
  `Papers.arxiv_2306_06886.isProbabilityMeasure_cantorMeasure`,
  `Papers.arxiv_2306_06886.cantorMeasure_cantorSet`: infinite product probability measure $\nu$,
  pushforward measure $\mu = \Lambda_* \nu$, closedness/measurability of $E$, and $\mu(E) = 1$.
* `Papers.arxiv_2306_06886.cantorMeasure_fundamentalInterval`,
  `Papers.arxiv_2306_06886.cantorMeasureReal_fundamentalInterval`,
  `Papers.arxiv_2306_06886.cantorMeasureReal_fundamentalInterval_snoc`,
  `Papers.arxiv_2306_06886.cantorMeasureReal_fundamentalInterval_jump_first`,
  `Papers.arxiv_2306_06886.cantorMeasureReal_fundamentalInterval_jump_second`,
  `Papers.arxiv_2306_06886.cantorMeasure_fundamentalInterval_jump_sibling_eq`: exact formulas for
  $\mu(J_n(\mathbf{d}))$ at normal and jump levels and sibling invariance.

## Source correspondence

* Section 5.2.4 (lines 1244–1330): symbolic tree structure
  (`cantorSet_eq_iInter_biUnion_fundamentalInterval`, `lurothSeries_mem_fundamentalInterval_iff`),
  coordinate probability measure construction (`cantorSymMeasure`, `cantorMeasure`), and
  fundamental interval measure identities (`cantorMeasure_fundamentalInterval`,
  `cantorMeasureReal_fundamentalInterval_jump_first`,
  `cantorMeasureReal_fundamentalInterval_jump_second`).
-/

public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_06886

/-! ### 1. Normal-Coordinate Pressure Sum and Coordinate PMFs -/

/-- Power identity $\alpha_0^s = B^{f_{t_0, t_1}(s)}$ for $\alpha_0 = A^{1 / t_0}$ with
$A = \mathrm{balanceBase}\,\mathbf{t}\,B\,s$. -/
theorem balanceBase_alpha0_rpow_eq {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i) {B s : ℝ} (hB : 1 < B)
    (hs : s ∈ Set.Ioo (1 / 2) 1) :
    ((balanceBase t B s) ^ (1 / t 0)) ^ s = B ^ (twoWeightExp (t 0) (t 1) s) := by
  have hA : 0 < balanceBase t B s := zero_lt_one.trans (one_lt_balanceBase_and_lt_B ht hB hs).1
  rw [← Real.rpow_mul hA.le, show 1 / t 0 * s = s / t 0 by ring, balanceBase_rpow_div ht hB hs]

/-- Equivalence between the normal-coordinate Cantor weights and `finitePressure t B M s`. -/
theorem sum_normalWeight_eq_finitePressure {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i) {B s : ℝ}
    (hB : 1 < B) (hs : s ∈ Set.Ioo (1 / 2) 1) (M : ℕ) :
    (∑ d ∈ Finset.Icc 2 M,
        1 / (((d : ℝ) * ((d : ℝ) - 1) * (balanceBase t B s) ^ (1 / t 0)) ^ s)) =
      finitePressure t B M s := by
  have hα₀ : 0 < (balanceBase t B s) ^ (1 / t 0) :=
    Real.rpow_pos_of_pos (zero_lt_one.trans (one_lt_balanceBase_and_lt_B ht hB hs).1) _
  rw [finitePressure_def, genFinitePressure_def]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hd).1
  rw [Real.mul_rpow (by nlinarith) hα₀.le, Real.mul_rpow (by linarith) (by linarith),
    balanceBase_alpha0_rpow_eq ht hB hs]

/-- Real-valued coordinate weight at `1`-indexed position $m$ and digit $a \in \mathbb{N}$:
uniform on `cantorDigitFinset` at jump positions $m \in \{n_k, n_k + 1\}$ and proportional to
$(a (a - 1) \alpha_0)^{-s}$ on $\{2, \dots, M\}$ at normal positions. -/
noncomputable def cantorCoordWeightReal (α₀ α₁ s : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) (m a : ℕ) : ℝ :=
  @ite _ ((∃ k ≥ 1, m = nSeq k) ∨ (∃ k ≥ 1, m = nSeq k + 1)) (Classical.propDecidable _)
    (if a ∈ cantorDigitFinset α₀ α₁ M nSeq m then
      1 / ((cantorDigitFinset α₀ α₁ M nSeq m).card : ℝ) else 0)
    (if a ∈ Finset.Icc 2 M then 1 / (((a : ℝ) * ((a : ℝ) - 1) * α₀) ^ s) else 0)

theorem cantorCoordWeightReal_def (α₀ α₁ s : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) (m a : ℕ) :
    cantorCoordWeightReal α₀ α₁ s M nSeq m a =
      @ite _ ((∃ k ≥ 1, m = nSeq k) ∨ (∃ k ≥ 1, m = nSeq k + 1)) (Classical.propDecidable _)
        (if a ∈ cantorDigitFinset α₀ α₁ M nSeq m then
          1 / ((cantorDigitFinset α₀ α₁ M nSeq m).card : ℝ) else 0)
        (if a ∈ Finset.Icc 2 M then
          1 / (((a : ℝ) * ((a : ℝ) - 1) * α₀) ^ s) else 0) := by rfl

/-- Coordinate weight in $\mathbb{R}_{\ge 0}^\infty$ at `1`-indexed position $m$ on
`LurothDigit`. -/
noncomputable def cantorCoordWeight (α₀ α₁ s : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) (m : ℕ)
    (d : LurothDigit) : ℝ≥0∞ :=
  ENNReal.ofReal (cantorCoordWeightReal α₀ α₁ s M nSeq m d.1)

theorem cantorCoordWeight_def (α₀ α₁ s : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) (m : ℕ) (d : LurothDigit) :
    cantorCoordWeight α₀ α₁ s M nSeq m d =
      ENNReal.ofReal (cantorCoordWeightReal α₀ α₁ s M nSeq m d.1) := by rfl

theorem cantorCoordWeightReal_jump_first {α₀ α₁ : ℝ} (s : ℝ) {M : ℕ} {nSeq : ℕ → ℕ}
    {k a : ℕ} (hk : 1 ≤ k) (ha : a ∈ cantorDigitFinset α₀ α₁ M nSeq (nSeq k)) :
    cantorCoordWeightReal α₀ α₁ s M nSeq (nSeq k) a =
      1 / ((cantorDigitFinset α₀ α₁ M nSeq (nSeq k)).card : ℝ) := by
  rw [cantorCoordWeightReal_def, ite_eq_left (Or.inl ⟨k, hk, rfl⟩), ite_eq_left ha]

theorem cantorCoordWeightReal_jump_second {α₀ α₁ : ℝ} (s : ℝ) {M : ℕ} {nSeq : ℕ → ℕ}
    {k a : ℕ} (hk : 1 ≤ k) (ha : a ∈ cantorDigitFinset α₀ α₁ M nSeq (nSeq k + 1)) :
    cantorCoordWeightReal α₀ α₁ s M nSeq (nSeq k + 1) a =
      1 / ((cantorDigitFinset α₀ α₁ M nSeq (nSeq k + 1)).card : ℝ) := by
  rw [cantorCoordWeightReal_def, ite_eq_left (Or.inr ⟨k, hk, rfl⟩), ite_eq_left ha]

theorem cantorCoordWeightReal_normal {α₀ α₁ : ℝ} (s : ℝ) {M : ℕ} {nSeq : ℕ → ℕ} {m a : ℕ}
    (h1 : ∀ k ≥ 1, m ≠ nSeq k) (h2 : ∀ k ≥ 1, m ≠ nSeq k + 1) (ha : a ∈ Finset.Icc 2 M) :
    cantorCoordWeightReal α₀ α₁ s M nSeq m a = 1 / (((a : ℝ) * ((a : ℝ) - 1) * α₀) ^ s) := by
  have hnot : ¬ ((∃ k ≥ 1, m = nSeq k) ∨ (∃ k ≥ 1, m = nSeq k + 1)) :=
    fun h ↦ h.elim (fun ⟨k, hk, he⟩ ↦ h1 k hk he) (fun ⟨k, hk, he⟩ ↦ h2 k hk he)
  rw [cantorCoordWeightReal_def, ite_eq_right hnot, ite_eq_left ha]

theorem cantorCoordWeightReal_pos {α₀ α₁ : ℝ} (s : ℝ) {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {m a : ℕ}
    (ha : a ∈ cantorDigitFinset α₀ α₁ M nSeq m) :
    0 < cantorCoordWeightReal α₀ α₁ s M nSeq m a := by
  have hα₀ : 0 < α₀ := zero_lt_one.trans ((IsAdmissibleJumpSeq_def α₀ α₁ nSeq).mp hn).1
  rw [cantorCoordWeightReal_def]
  by_cases hj : (∃ k ≥ 1, m = nSeq k) ∨ (∃ k ≥ 1, m = nSeq k + 1)
  · rw [ite_eq_left hj, ite_eq_left ha]
    have := four_le_card_cantorDigitFinset hn hM m; positivity
  · have hnorm : cantorDigitFinset α₀ α₁ M nSeq m = Finset.Icc 2 M :=
      cantorDigitFinset_normal M (fun k hk h ↦ hj (Or.inl ⟨k, hk, h⟩))
        (fun k hk h ↦ hj (Or.inr ⟨k, hk, h⟩))
    have haIcc : a ∈ Finset.Icc 2 M := hnorm ▸ ha
    have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 haIcc).1
    rw [ite_eq_right hj, ite_eq_left haIcc]
    exact one_div_pos.2 (Real.rpow_pos_of_pos (mul_pos (by nlinarith) hα₀) s)

theorem cantorCoordWeight_eq_zero_of_notMem {α₀ α₁ : ℝ} (s : ℝ) {M : ℕ} {nSeq : ℕ → ℕ}
    {m : ℕ} {d : LurothDigit} (hd : d.1 ∉ cantorDigitFinset α₀ α₁ M nSeq m) :
    cantorCoordWeight α₀ α₁ s M nSeq m d = 0 := by
  rw [cantorCoordWeight_def, cantorCoordWeightReal_def]
  by_cases hj : (∃ k ≥ 1, m = nSeq k) ∨ (∃ k ≥ 1, m = nSeq k + 1)
  · rw [ite_eq_left hj, ite_eq_right hd, ENNReal.ofReal_zero]
  · have hnorm : cantorDigitFinset α₀ α₁ M nSeq m = Finset.Icc 2 M :=
      cantorDigitFinset_normal M (fun k hk h ↦ hj (Or.inl ⟨k, hk, h⟩))
        (fun k hk h ↦ hj (Or.inr ⟨k, hk, h⟩))
    rw [ite_eq_right hj, ite_eq_right (hnorm ▸ hd), ENNReal.ofReal_zero]

private noncomputable def cantorDigitSubtypeFinset {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (m : ℕ) : Finset LurothDigit :=
  (cantorDigitFinset α₀ α₁ M nSeq m).attach.map
    ⟨fun x ↦ ⟨x.1, two_le_of_mem_cantorDigitFinset hn x.2⟩,
     fun _ _ h ↦ Subtype.ext (by simpa using congr_arg Subtype.val h)⟩

private lemma mem_cantorDigitSubtypeFinset_iff {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (m : ℕ) (d : LurothDigit) :
    d ∈ cantorDigitSubtypeFinset (M := M) hn m ↔ d.1 ∈ cantorDigitFinset α₀ α₁ M nSeq m := by
  simp only [cantorDigitSubtypeFinset, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun hd ↦ ⟨d.1, hd, rfl⟩⟩

/-- Every coordinate weight family sums to `1` in $\mathbb{R}_{\ge 0}^\infty$ whenever the
normal-coordinate pressure sum equals `1`. -/
theorem hasSum_cantorCoordWeight {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1) (m : ℕ) :
    HasSum (cantorCoordWeight α₀ α₁ s M nSeq m) 1 := by
  rw [CompleteLattice.summable.hasSum_iff,
    tsum_eq_sum (s := cantorDigitSubtypeFinset (M := M) hn m) fun d hd ↦
      cantorCoordWeight_eq_zero_of_notMem s ((mem_cantorDigitSubtypeFinset_iff hn m d).not.1 hd),
    cantorDigitSubtypeFinset, Finset.sum_map]
  change (∑ x ∈ (cantorDigitFinset α₀ α₁ M nSeq m).attach,
    ENNReal.ofReal (cantorCoordWeightReal α₀ α₁ s M nSeq m x.1)) = 1
  rw [Finset.sum_attach (cantorDigitFinset α₀ α₁ M nSeq m)
      (fun a ↦ ENNReal.ofReal (cantorCoordWeightReal α₀ α₁ s M nSeq m a)),
    ← ENNReal.ofReal_sum_of_nonneg fun a ha ↦ (cantorCoordWeightReal_pos s hn hM ha).le]
  suffices h1 : (∑ a ∈ cantorDigitFinset α₀ α₁ M nSeq m,
      cantorCoordWeightReal α₀ α₁ s M nSeq m a) = 1 by rw [h1, ENNReal.ofReal_one]
  by_cases hj : (∃ k ≥ 1, m = nSeq k) ∨ (∃ k ≥ 1, m = nSeq k + 1)
  · rw [Finset.sum_congr rfl fun a ha ↦ by
        rw [cantorCoordWeightReal_def, ite_eq_left hj, ite_eq_left ha],
      Finset.sum_const, nsmul_eq_mul]
    have hne : ((cantorDigitFinset α₀ α₁ M nSeq m).card : ℝ) ≠ 0 := by
      have := four_le_card_cantorDigitFinset hn hM m; positivity
    exact mul_one_div_cancel hne
  · have hnorm : cantorDigitFinset α₀ α₁ M nSeq m = Finset.Icc 2 M :=
      cantorDigitFinset_normal M (fun k hk h ↦ hj (Or.inl ⟨k, hk, h⟩))
        (fun k hk h ↦ hj (Or.inr ⟨k, hk, h⟩))
    rw [Finset.sum_congr rfl fun a ha ↦ by
        rw [cantorCoordWeightReal_def, ite_eq_right hj, ite_eq_left (hnorm ▸ ha)], hnorm, hsum]

/-- Coordinate `PMF` on `LurothDigit` at `1`-indexed position $m$. -/
noncomputable def cantorCoordPMF {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1)
    (m : ℕ) : PMF LurothDigit :=
  ⟨cantorCoordWeight α₀ α₁ s M nSeq m, hasSum_cantorCoordWeight hn hM hsum m⟩

@[simp]
theorem cantorCoordPMF_apply {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1)
    (m : ℕ) (d : LurothDigit) :
    cantorCoordPMF hn hM hsum m d = cantorCoordWeight α₀ α₁ s M nSeq m d := by rfl

/-! ### 2. Product Measure $\nu$, Pushforward $\mu$, and Fundamental Interval Measure -/

/-- Coordinate probability measure on `LurothDigit` at `1`-indexed position $m$. -/
noncomputable def cantorCoordMeasure (α₀ α₁ s : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) (m : ℕ) :
    MeasureTheory.Measure LurothDigit :=
  @dite _ (HasSum (cantorCoordWeight α₀ α₁ s M nSeq m) 1) (Classical.propDecidable _)
    (fun h ↦ PMF.toMeasure (⟨cantorCoordWeight α₀ α₁ s M nSeq m, h⟩ : PMF LurothDigit))
    (fun _ ↦ 0)

theorem cantorCoordMeasure_def (α₀ α₁ s : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) (m : ℕ) :
    cantorCoordMeasure α₀ α₁ s M nSeq m =
      @dite _ (HasSum (cantorCoordWeight α₀ α₁ s M nSeq m) 1) (Classical.propDecidable _)
        (fun h ↦ PMF.toMeasure (⟨cantorCoordWeight α₀ α₁ s M nSeq m, h⟩ : PMF LurothDigit))
        (fun _ ↦ 0) := by rfl

/-- Infinite product measure $\nu$ on $\mathscr{D}^{\mathbb{N}}$. -/
noncomputable def cantorSymMeasure (α₀ α₁ s : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) :
    MeasureTheory.Measure (ℕ → LurothDigit) :=
  MeasureTheory.Measure.infinitePi fun j : ℕ ↦ cantorCoordMeasure α₀ α₁ s M nSeq (j + 1)

theorem cantorSymMeasure_def (α₀ α₁ s : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) :
    cantorSymMeasure α₀ α₁ s M nSeq =
      MeasureTheory.Measure.infinitePi fun j : ℕ ↦
        cantorCoordMeasure α₀ α₁ s M nSeq (j + 1) := by rfl

/-- Pushforward measure $\mu = \Lambda_* \nu$ on $\mathbb{R}$. -/
noncomputable def cantorMeasure (α₀ α₁ s : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) :
    MeasureTheory.Measure ℝ :=
  MeasureTheory.Measure.map lurothSeries (cantorSymMeasure α₀ α₁ s M nSeq)

theorem cantorMeasure_def (α₀ α₁ s : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) :
    cantorMeasure α₀ α₁ s M nSeq =
      MeasureTheory.Measure.map lurothSeries (cantorSymMeasure α₀ α₁ s M nSeq) := by rfl

theorem cantorSymMeasure_eq_infinitePi_pmf {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1) :
    cantorSymMeasure α₀ α₁ s M nSeq =
      MeasureTheory.Measure.infinitePi fun j : ℕ ↦
        (cantorCoordPMF hn hM hsum (j + 1)).toMeasure := by
  rw [cantorSymMeasure_def]; congr 1; funext j
  rw [cantorCoordMeasure_def, dite_eq_left (hasSum_cantorCoordWeight hn hM hsum (j + 1))]; rfl

/-- The symbolic product measure $\nu$ is a probability measure. -/
theorem isProbabilityMeasure_cantorSymMeasure {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1) :
    MeasureTheory.IsProbabilityMeasure (cantorSymMeasure α₀ α₁ s M nSeq) := by
  rw [cantorSymMeasure_eq_infinitePi_pmf hn hM hsum]; infer_instance

/-- The pushforward Cantor measure $\mu$ on $\mathbb{R}$ is a probability measure. -/
theorem isProbabilityMeasure_cantorMeasure {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1) :
    MeasureTheory.IsProbabilityMeasure (cantorMeasure α₀ α₁ s M nSeq) := by
  have := isProbabilityMeasure_cantorSymMeasure hn hM hsum
  exact ⟨by rw [cantorMeasure_def, MeasureTheory.Measure.map_apply measurable_lurothSeries
    MeasurableSet.univ, Set.preimage_univ, MeasureTheory.measure_univ]⟩

/-- Strict inclusion $J_n(\mathbf{d}) \subseteq I_n(\mathbf{d})$ for $n \ge 1$ and $d_j \ge 2$. -/
theorem fundamentalInterval_subset_lurothCylinder {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {n : ℕ} (hn1 : 1 ≤ n)
    {d : Fin n → ℕ} (hd : ∀ j : Fin n, 2 ≤ d j) :
    fundamentalInterval α₀ α₁ M nSeq d ⊆ lurothCylinder d := by
  rw [fundamentalInterval_eq_Icc hn hM hd, lurothCylinder_eq_Ioc hn1 hd]
  let S := cantorDigitFinset α₀ α₁ M nSeq (n + 1)
  let hS := cantorDigitFinset_nonempty hn hM (n + 1)
  have hcMin : (2 : ℝ) ≤ ((S.min' hS : ℕ) : ℝ) := by
    exact_mod_cast two_le_of_mem_cantorDigitFinset hn (Finset.min'_mem S hS)
  have hcMax : (2 : ℝ) ≤ ((S.max' hS : ℕ) : ℝ) := by
    exact_mod_cast two_le_of_mem_cantorDigitFinset hn (Finset.max'_mem S hS)
  have hL := lurothCylinderLength_pos hd
  have hsub := lurothUpperEndpoint_sub_lurothConvergent hn1 hd
  exact fun _ hx ↦ ⟨by linarith [div_pos hL (by linarith : (0 : ℝ) < (S.max' hS : ℝ)), hx.1],
    by linarith [div_le_self hL.le (by linarith : (1 : ℝ) ≤ (S.min' hS : ℝ) - 1), hx.2]⟩

/-- For $\omega \in D$, $n \ge 1$, and $\mathbf{d} \in D_n$, $\Lambda(\omega) \in J_n(\mathbf{d})$
iff the length-$n$ prefix of $\omega$ equals $\mathbf{d}$. -/
theorem lurothSeries_mem_fundamentalInterval_iff {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {ω : ℕ → LurothDigit}
    (hω : ω ∈ cantorSymSet α₀ α₁ M nSeq) {n : ℕ} (hn1 : 1 ≤ n) {d : Fin n → ℕ}
    (hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq n) :
    lurothSeries ω ∈ fundamentalInterval α₀ α₁ M nSeq d ↔ ∀ j : Fin n, (ω j.1).1 = d j := by
  refine ⟨fun hmem j ↦ ?_, fun hpre ↦ ?_⟩
  · have hcyl := fundamentalInterval_subset_lurothCylinder hn hM hn1
      (two_le_of_mem_cantorPrefixSet hn hd) hmem
    simpa [lurothDigit_lurothSeries ω (Nat.succ_pos j.1)] using (mem_lurothCylinder_iff.1 hcyl).2 j
  · rw [mem_cantorSymSet_iff_zero_idx] at hω
    rw [fundamentalInterval_def]
    refine Set.mem_biUnion (hω n) (subset_closure (mem_lurothCylinder_iff.2
      ⟨lurothSeries_mem_Ioc ω, fun j ↦ ?_⟩))
    rw [lurothDigit_lurothSeries ω (Nat.succ_pos j.1), Nat.succ_sub_one]
    cases j using Fin.lastCases with
    | last => simp
    | cast i => simpa using hpre i

/-- Levelwise intersection $E = \bigcap_{n \ge 0} \bigcup_{\mathbf{d} \in D_{n+1}}
J_{n+1}(\mathbf{d})$. -/
theorem cantorSet_eq_iInter_biUnion_fundamentalInterval {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) :
    cantorSet α₀ α₁ M nSeq =
      ⋂ n : ℕ, ⋃ d ∈ cantorPrefixSet α₀ α₁ M nSeq (n + 1),
        fundamentalInterval α₀ α₁ M nSeq d := by
  ext x; simp only [Set.mem_iInter, Set.mem_iUnion, exists_prop]
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [cantorSet_def]; rintro ⟨ω, hω, rfl⟩ n
    have hd : (fun j : Fin (n + 1) ↦ (ω j.1).1) ∈ cantorPrefixSet α₀ α₁ M nSeq (n + 1) :=
      mem_cantorPrefixSet_iff.2 fun j ↦ mem_cantorSymSet_iff_zero_idx.1 hω j.1
    exact ⟨_, hd, (lurothSeries_mem_fundamentalInterval_iff hn hM hω (Nat.succ_pos n) hd).2
      fun _ ↦ rfl⟩
  · rw [mem_cantorSet_iff]
    obtain ⟨d₀, hd₀, hx₀⟩ := h 0
    refine ⟨(mem_lurothCylinder_iff.1 (fundamentalInterval_subset_lurothCylinder hn hM le_rfl
      (two_le_of_mem_cantorPrefixSet hn hd₀) hx₀)).1, fun m hm ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨d, hd, hxd⟩ := h n
    have hdig := (mem_lurothCylinder_iff.1 (fundamentalInterval_subset_lurothCylinder hn hM
      (Nat.succ_pos n) (two_le_of_mem_cantorPrefixSet hn hd) hxd)).2 (Fin.last n)
    rw [Fin.val_last] at hdig; rw [hdig]; exact mem_cantorPrefixSet_iff.1 hd (Fin.last n)

/-- The Cantor set $E$ is closed in $\mathbb{R}$. -/
theorem isClosed_cantorSet {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) :
    IsClosed (cantorSet α₀ α₁ M nSeq) := by
  rw [cantorSet_eq_iInter_biUnion_fundamentalInterval hn hM]
  exact isClosed_iInter fun n ↦
    (finite_cantorPrefixSet α₀ α₁ M nSeq (n + 1)).isClosed_biUnion fun _ _ ↦
      isClosed_fundamentalInterval α₀ α₁ M nSeq _

/-- The Cantor set $E$ is Borel measurable. -/
theorem measurableSet_cantorSet {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) :
    MeasurableSet (cantorSet α₀ α₁ M nSeq) := (isClosed_cantorSet hn hM).measurableSet

private lemma cantorSymSet_eq_univ_pi (α₀ α₁ : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) :
    cantorSymSet α₀ α₁ M nSeq = Set.univ.pi fun j : ℕ ↦
      {d : LurothDigit | d.1 ∈ cantorDigitFinset α₀ α₁ M nSeq (j + 1)} := by
  ext ω; rw [mem_cantorSymSet_iff_zero_idx, Set.mem_univ_pi]; rfl

/-- Full symbolic measure $\nu(D) = 1$. -/
theorem cantorSymMeasure_cantorSymSet {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1) :
    cantorSymMeasure α₀ α₁ s M nSeq (cantorSymSet α₀ α₁ M nSeq) = 1 := by
  rw [cantorSymMeasure_eq_infinitePi_pmf hn hM hsum, cantorSymSet_eq_univ_pi,
    MeasureTheory.Measure.infinitePi_pi_univ _ fun _ ↦ MeasurableSet.of_discrete]
  have h1 : ∀ j : ℕ, (cantorCoordPMF hn hM hsum (j + 1)).toMeasure
      {d : LurothDigit | d.1 ∈ cantorDigitFinset α₀ α₁ M nSeq (j + 1)} = 1 := fun j ↦ by
    rw [PMF.toMeasure_apply_eq_one_iff _ MeasurableSet.of_discrete]
    exact fun d hd ↦ by_contra fun hnot ↦ hd (cantorCoordWeight_eq_zero_of_notMem s hnot)
  simp [h1]

/-- Full pushforward measure $\mu(E) = 1$. -/
theorem cantorMeasure_cantorSet {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1) :
    cantorMeasure α₀ α₁ s M nSeq (cantorSet α₀ α₁ M nSeq) = 1 := by
  rw [cantorMeasure_def, MeasureTheory.Measure.map_apply measurable_lurothSeries
    (measurableSet_cantorSet hn hM), cantorSet_def, Set.preimage_image_eq _ injective_lurothSeries]
  exact cantorSymMeasure_cantorSymSet hn hM hsum

private lemma cantorSymMeasure_compl_cantorSymSet {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1) :
    cantorSymMeasure α₀ α₁ s M nSeq (cantorSymSet α₀ α₁ M nSeq)ᶜ = 0 := by
  have := isProbabilityMeasure_cantorSymMeasure hn hM hsum
  have hmeas : MeasurableSet (cantorSymSet α₀ α₁ M nSeq) := by
    rw [cantorSymSet_eq_univ_pi]; exact MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete
  rw [MeasureTheory.prob_compl_eq_one_sub hmeas, cantorSymMeasure_cantorSymSet hn hM hsum,
    tsub_self]

/-- Exact fundamental interval measure formula in $\mathbb{R}_{\ge 0}^\infty$: for every $n \ge 1$
and $\mathbf{d} \in D_n$, $\mu(J_n(\mathbf{d})) = \prod_{j < n} w_{j+1}(d_j)$. -/
theorem cantorMeasure_fundamentalInterval {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1)
    {n : ℕ} (hn1 : 1 ≤ n) {d : Fin n → ℕ} (hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq n) :
    cantorMeasure α₀ α₁ s M nSeq (fundamentalInterval α₀ α₁ M nSeq d) =
      ∏ j : Fin n, cantorCoordWeight α₀ α₁ s M nSeq (j.1 + 1)
        ⟨d j, two_le_of_mem_cantorPrefixSet hn hd j⟩ := by
  classical
  have := isProbabilityMeasure_cantorSymMeasure hn hM hsum
  let ν := cantorSymMeasure α₀ α₁ s M nSeq
  let D := cantorSymSet α₀ α₁ M nSeq
  let cyl : Set (ℕ → LurothDigit) := (Finset.range n : Set ℕ).pi fun j ↦
    if hj : j < n then {⟨d ⟨j, hj⟩, two_le_of_mem_cantorPrefixSet hn hd ⟨j, hj⟩⟩} else Set.univ
  have hnull : ν Dᶜ = 0 := cantorSymMeasure_compl_cantorSymSet hn hM hsum
  have hinter : (lurothSeries ⁻¹' fundamentalInterval α₀ α₁ M nSeq d) ∩ D = cyl ∩ D := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨fun ⟨h1, hD⟩ ↦ ⟨fun j hj ↦ ?_, hD⟩, fun ⟨h1, hD⟩ ↦ ⟨?_, hD⟩⟩
    · have hj' : j < n := Finset.mem_range.1 hj
      simp only [dite_eq_left hj', Set.mem_singleton_iff]
      exact Subtype.ext ((lurothSeries_mem_fundamentalInterval_iff hn hM hD hn1 hd).1 h1 ⟨j, hj'⟩)
    · refine (lurothSeries_mem_fundamentalInterval_iff hn hM hD hn1 hd).2 fun j ↦ ?_
      have hj := h1 j.1 (Finset.mem_range.2 j.2)
      simp only [dite_eq_left j.2, Set.mem_singleton_iff] at hj; exact congr_arg Subtype.val hj
  have hmeas_eq : ∀ S : Set (ℕ → LurothDigit), ν S = ν (S ∩ D) := fun S ↦
    le_antisymm ((MeasureTheory.measure_mono (show S ⊆ (S ∩ D) ∪ Dᶜ from fun x hx ↦
      if hxD : x ∈ D then Or.inl ⟨hx, hxD⟩ else Or.inr hxD)).trans
      ((MeasureTheory.measure_union_le _ _).trans (by rw [hnull, add_zero])))
      (MeasureTheory.measure_mono Set.inter_subset_left)
  rw [cantorMeasure_def, MeasureTheory.Measure.map_apply measurable_lurothSeries
    (isClosed_fundamentalInterval α₀ α₁ M nSeq d).measurableSet]
  change ν (lurothSeries ⁻¹' fundamentalInterval α₀ α₁ M nSeq d) = _
  rw [hmeas_eq _, hinter, ← hmeas_eq cyl]
  dsimp only [ν, cyl]
  rw [cantorSymMeasure_eq_infinitePi_pmf hn hM hsum,
    MeasureTheory.Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete,
    show (∏ j : Fin n, cantorCoordWeight α₀ α₁ s M nSeq (j.1 + 1)
        ⟨d j, two_le_of_mem_cantorPrefixSet hn hd j⟩) =
      ∏ j ∈ Finset.range n, if hj : j < n then cantorCoordWeight α₀ α₁ s M nSeq (j + 1)
        ⟨d ⟨j, hj⟩, two_le_of_mem_cantorPrefixSet hn hd ⟨j, hj⟩⟩ else 1 by
      rw [← Fin.prod_univ_eq_prod_range]; exact Finset.prod_congr rfl fun j _ ↦ by simp [j.2]]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj' : j < n := Finset.mem_range.1 hj
  rw [dite_eq_left hj', dite_eq_left hj']
  exact (cantorCoordPMF hn hM hsum (j + 1)).toMeasure_apply_singleton _ (measurableSet_singleton _)

/-- Exact fundamental interval measure formula in $\mathbb{R}$. -/
theorem cantorMeasureReal_fundamentalInterval {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1)
    {n : ℕ} (hn1 : 1 ≤ n) {d : Fin n → ℕ} (hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq n) :
    (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) =
      ∏ j : Fin n, cantorCoordWeightReal α₀ α₁ s M nSeq (j.1 + 1) (d j) := by
  have hnn : ∀ j : Fin n, 0 ≤ cantorCoordWeightReal α₀ α₁ s M nSeq (j.1 + 1) (d j) := fun j ↦
    (cantorCoordWeightReal_pos s hn hM (mem_cantorPrefixSet_iff.1 hd j)).le
  rw [MeasureTheory.measureReal_def, cantorMeasure_fundamentalInterval hn hM hsum hn1 hd]
  simp only [cantorCoordWeight_def]
  rw [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hnn j,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ hnn j)]

/-- Positivity of $\mu(J_n(\mathbf{d}))$ for $n \ge 1$ and $\mathbf{d} \in D_n$. -/
theorem cantorMeasureReal_fundamentalInterval_pos {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1)
    {n : ℕ} (hn1 : 1 ≤ n) {d : Fin n → ℕ} (hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq n) :
    0 < (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) := by
  rw [cantorMeasureReal_fundamentalInterval hn hM hsum hn1 hd]
  exact Finset.prod_pos fun j _ ↦ cantorCoordWeightReal_pos s hn hM (mem_cantorPrefixSet_iff.1 hd j)

/-- One-step multiplicativity $\mu(J_{n+1}(\mathbf{d} a)) = \mu(J_n(\mathbf{d})) \cdot
w_{n+1}(a)$ for $n \ge 1$. -/
theorem cantorMeasureReal_fundamentalInterval_snoc {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1)
    {n : ℕ} (hn1 : 1 ≤ n) {d : Fin n → ℕ} (hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq n)
    {a : ℕ} (ha : a ∈ cantorDigitFinset α₀ α₁ M nSeq (n + 1)) :
    (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq (Fin.snoc d a)) =
      (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) *
        cantorCoordWeightReal α₀ α₁ s M nSeq (n + 1) a := by
  rw [cantorMeasureReal_fundamentalInterval hn hM hsum (Nat.succ_pos n)
      (mem_cantorPrefixSet_snoc_iff.2 ⟨hd, ha⟩),
    cantorMeasureReal_fundamentalInterval hn hM hsum hn1 hd, Fin.prod_univ_castSucc]; simp

/-- Real-valued measure at the first jump level $n + 1 = n_k$:
$\mu(J_{n_k}(\mathbf{d})) = \mu(J_{n_k - 1}(\mathrm{init}\,\mathbf{d})) / \#D(n_k)$. -/
theorem cantorMeasureReal_fundamentalInterval_jump_first {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1)
    {k n : ℕ} (hk : 1 ≤ k) (hnk : n + 1 = nSeq k) {d : Fin (n + 1) → ℕ}
    (hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq (n + 1)) :
    (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) =
      (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq (Fin.init d)) /
        ((cantorDigitFinset α₀ α₁ M nSeq (nSeq k)).card : ℝ) := by
  have hn1 : 1 ≤ n := by have := three_mul_le_admissibleJumpSeq hn hk; omega
  have hlast : d (Fin.last n) ∈ cantorDigitFinset α₀ α₁ M nSeq (n + 1) := by
    simpa [Fin.val_last] using mem_cantorPrefixSet_iff.1 hd (Fin.last n)
  have hw : cantorCoordWeightReal α₀ α₁ s M nSeq (n + 1) (d (Fin.last n)) =
      1 / ((cantorDigitFinset α₀ α₁ M nSeq (nSeq k)).card : ℝ) := by
    rw [hnk]; exact cantorCoordWeightReal_jump_first s hk (hnk ▸ hlast)
  conv_lhs => rw [← Fin.snoc_init_self d]
  rw [cantorMeasureReal_fundamentalInterval_snoc hn hM hsum hn1 (init_mem_cantorPrefixSet hd) hlast,
    hw, mul_one_div]

/-- $\mathbb{R}_{\ge 0}^\infty$ version of `cantorMeasureReal_fundamentalInterval_jump_first`. -/
theorem cantorMeasure_fundamentalInterval_jump_first {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1)
    {k n : ℕ} (hk : 1 ≤ k) (hnk : n + 1 = nSeq k) {d : Fin (n + 1) → ℕ}
    (hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq (n + 1)) :
    cantorMeasure α₀ α₁ s M nSeq (fundamentalInterval α₀ α₁ M nSeq d) =
      cantorMeasure α₀ α₁ s M nSeq (fundamentalInterval α₀ α₁ M nSeq (Fin.init d)) /
        ((cantorDigitFinset α₀ α₁ M nSeq (nSeq k)).card : ℝ≥0∞) := by
  have := isProbabilityMeasure_cantorMeasure hn hM hsum
  have hcard : 0 < ((cantorDigitFinset α₀ α₁ M nSeq (nSeq k)).card : ℝ) := by
    have := four_le_card_cantorDigitFinset hn hM (nSeq k); positivity
  have hm1 : cantorMeasure α₀ α₁ s M nSeq (fundamentalInterval α₀ α₁ M nSeq d) =
      ENNReal.ofReal ((cantorMeasure α₀ α₁ s M nSeq).real
        (fundamentalInterval α₀ α₁ M nSeq d)) := by
    rw [MeasureTheory.measureReal_def, ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top _ _)]
  have hm2 : cantorMeasure α₀ α₁ s M nSeq (fundamentalInterval α₀ α₁ M nSeq (Fin.init d)) =
      ENNReal.ofReal ((cantorMeasure α₀ α₁ s M nSeq).real
        (fundamentalInterval α₀ α₁ M nSeq (Fin.init d))) := by
    rw [MeasureTheory.measureReal_def, ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top _ _)]
  rw [hm1, hm2, cantorMeasureReal_fundamentalInterval_jump_first hn hM hsum hk hnk hd,
    ENNReal.ofReal_div_of_pos hcard, ENNReal.ofReal_natCast]

/-- Real-valued measure at the second jump level $n + 2 = n_k + 1$:
$\mu(J_{n_k + 1}(\mathbf{d})) = \mu(J_{n_k - 1}(\mathrm{init}(\mathrm{init}\,\mathbf{d}))) /
(\#D(n_k) \cdot \#D(n_k + 1))$. -/
theorem cantorMeasureReal_fundamentalInterval_jump_second {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1)
    {k n : ℕ} (hk : 1 ≤ k) (hnk : n + 1 = nSeq k) {d : Fin (n + 2) → ℕ}
    (hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq (n + 2)) :
    (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq d) =
      (cantorMeasure α₀ α₁ s M nSeq).real
          (fundamentalInterval α₀ α₁ M nSeq (Fin.init (Fin.init d))) /
        (((cantorDigitFinset α₀ α₁ M nSeq (nSeq k)).card : ℝ) *
          ((cantorDigitFinset α₀ α₁ M nSeq (nSeq k + 1)).card : ℝ)) := by
  have hlast : d (Fin.last (n + 1)) ∈ cantorDigitFinset α₀ α₁ M nSeq (n + 2) := by
    simpa [Fin.val_last] using mem_cantorPrefixSet_iff.1 hd (Fin.last (n + 1))
  have hlast' : d (Fin.last (n + 1)) ∈ cantorDigitFinset α₀ α₁ M nSeq (nSeq k + 1) := by
    rwa [show n + 2 = nSeq k + 1 by omega] at hlast
  have hw : cantorCoordWeightReal α₀ α₁ s M nSeq (n + 2) (d (Fin.last (n + 1))) =
      1 / ((cantorDigitFinset α₀ α₁ M nSeq (nSeq k + 1)).card : ℝ) := by
    rw [show n + 2 = nSeq k + 1 by omega]
    exact cantorCoordWeightReal_jump_second s hk hlast'
  conv_lhs => rw [← Fin.snoc_init_self d]
  rw [cantorMeasureReal_fundamentalInterval_snoc hn hM hsum (Nat.succ_pos n)
      (init_mem_cantorPrefixSet hd) hlast,
    cantorMeasureReal_fundamentalInterval_jump_first hn hM hsum hk hnk
      (init_mem_cantorPrefixSet hd),
    hw]
  ring

/-- $\mathbb{R}_{\ge 0}^\infty$ version of `cantorMeasureReal_fundamentalInterval_jump_second`. -/
theorem cantorMeasure_fundamentalInterval_jump_second {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1)
    {k n : ℕ} (hk : 1 ≤ k) (hnk : n + 1 = nSeq k) {d : Fin (n + 2) → ℕ}
    (hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq (n + 2)) :
    cantorMeasure α₀ α₁ s M nSeq (fundamentalInterval α₀ α₁ M nSeq d) =
      cantorMeasure α₀ α₁ s M nSeq (fundamentalInterval α₀ α₁ M nSeq (Fin.init (Fin.init d))) /
        (((cantorDigitFinset α₀ α₁ M nSeq (nSeq k)).card : ℝ≥0∞) *
          ((cantorDigitFinset α₀ α₁ M nSeq (nSeq k + 1)).card : ℝ≥0∞)) := by
  have := isProbabilityMeasure_cantorMeasure hn hM hsum
  have hpos : 0 < ((cantorDigitFinset α₀ α₁ M nSeq (nSeq k)).card : ℝ) *
      ((cantorDigitFinset α₀ α₁ M nSeq (nSeq k + 1)).card : ℝ) := by
    have := four_le_card_cantorDigitFinset hn hM (nSeq k)
    have := four_le_card_cantorDigitFinset hn hM (nSeq k + 1); positivity
  have hm1 : cantorMeasure α₀ α₁ s M nSeq (fundamentalInterval α₀ α₁ M nSeq d) =
      ENNReal.ofReal ((cantorMeasure α₀ α₁ s M nSeq).real
        (fundamentalInterval α₀ α₁ M nSeq d)) := by
    rw [MeasureTheory.measureReal_def, ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top _ _)]
  have hm2 : cantorMeasure α₀ α₁ s M nSeq
        (fundamentalInterval α₀ α₁ M nSeq (Fin.init (Fin.init d))) =
      ENNReal.ofReal ((cantorMeasure α₀ α₁ s M nSeq).real
        (fundamentalInterval α₀ α₁ M nSeq (Fin.init (Fin.init d)))) := by
    rw [MeasureTheory.measureReal_def, ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top _ _)]
  rw [hm1, hm2, cantorMeasureReal_fundamentalInterval_jump_second hn hM hsum hk hnk hd,
    ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- Sibling invariance of $\mu$ across all allowed final digits at jump levels $n_k$ and
$n_k + 1$. -/
theorem cantorMeasure_fundamentalInterval_jump_sibling_eq {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1)
    {k n : ℕ} (hk : 1 ≤ k) (hnk : n + 1 = nSeq k ∨ n + 1 = nSeq k + 1) {d : Fin n → ℕ}
    (hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq n) {a b : ℕ}
    (ha : a ∈ cantorDigitFinset α₀ α₁ M nSeq (n + 1))
    (hb : b ∈ cantorDigitFinset α₀ α₁ M nSeq (n + 1)) :
    cantorMeasure α₀ α₁ s M nSeq (fundamentalInterval α₀ α₁ M nSeq (Fin.snoc d a)) =
      cantorMeasure α₀ α₁ s M nSeq (fundamentalInterval α₀ α₁ M nSeq (Fin.snoc d b)) := by
  have := isProbabilityMeasure_cantorMeasure hn hM hsum
  have hn1 : 1 ≤ n := by have := three_mul_le_admissibleJumpSeq hn hk; omega
  have hj : (∃ j ≥ 1, n + 1 = nSeq j) ∨ (∃ j ≥ 1, n + 1 = nSeq j + 1) :=
    hnk.imp (fun h ↦ ⟨k, hk, h⟩) (fun h ↦ ⟨k, hk, h⟩)
  have hm1 : cantorMeasure α₀ α₁ s M nSeq (fundamentalInterval α₀ α₁ M nSeq (Fin.snoc d a)) =
      ENNReal.ofReal ((cantorMeasure α₀ α₁ s M nSeq).real
        (fundamentalInterval α₀ α₁ M nSeq (Fin.snoc d a))) := by
    rw [MeasureTheory.measureReal_def, ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top _ _)]
  have hm2 : cantorMeasure α₀ α₁ s M nSeq (fundamentalInterval α₀ α₁ M nSeq (Fin.snoc d b)) =
      ENNReal.ofReal ((cantorMeasure α₀ α₁ s M nSeq).real
        (fundamentalInterval α₀ α₁ M nSeq (Fin.snoc d b))) := by
    rw [MeasureTheory.measureReal_def, ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top _ _)]
  rw [hm1, hm2,
    cantorMeasureReal_fundamentalInterval_snoc hn hM hsum hn1 hd ha,
    cantorMeasureReal_fundamentalInterval_snoc hn hM hsum hn1 hd hb,
    cantorCoordWeightReal_def, cantorCoordWeightReal_def, ite_eq_left hj, ite_eq_left hj,
    ite_eq_left ha, ite_eq_left hb]

end Papers.arxiv_2306_06886
end
