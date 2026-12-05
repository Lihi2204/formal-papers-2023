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

public import Papers.arxiv_2302_00448.GallagherTheorem

import Papers.arxiv_2302_00448.NonDecayingRadii

/-!
# Unconditional Gallagher's Ergodic Theorem and Convergent Borel–Cantelli Half

Assembles the decaying-radius proof (`Papers.arxiv_2302_00448.GallagherTheorem`) and the
non-decaying-radius proof (`Papers.arxiv_2302_00448.NonDecayingRadii`) to establish
Gallagher's ergodic theorem unconditionally on `AddCircle T`, `UnitAddCircle`, and `ℝ` without
assuming $\delta_n \to 0$, together with the convergent Borel–Cantelli half of the
Duffin–Schaeffer dichotomy from Section 7.2 of Oliver Nash, *"A formalisation of Gallagher's
ergodic theorem"* (`arXiv:2302.00448v1`, `paper.tex`), all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_00448.addCircle_addWellApproximable_ae_empty_or_univ_unconditional`:
  unconditional dichotomy $\mathbb{WA}(\mathbb{R}/T\mathbb{Z}, \delta) =_{\mathrm{a.e.}}
  \emptyset$ or $\mathbb{R}/T\mathbb{Z}$ for arbitrary $\delta : \mathbb{N} \to \mathbb{R}$.
- `Papers.arxiv_2302_00448.unitAddCircle_addWellApproximable_ae_empty_or_univ_unconditional`,
  `Papers.arxiv_2302_00448.unitAddCircle_ae_notMem_or_mem_addWellApproximable`:
  unconditional unit-circle forms of Gallagher's ergodic theorem.
- `Papers.arxiv_2302_00448.gallagher_reals`,
  `Papers.arxiv_2302_00448.gallagher_reals_ae_empty_or_univ`,
  `Papers.arxiv_2302_00448.gallagher_reals_rat_set`: unconditional Gallagher's theorem on
  $\mathbb{R}$ in `wellApproximableSet`, pointwise a.e., and
  explicit rational-approximation set-builder forms.
- `Papers.arxiv_2302_00448.addCircle_addWellApproximable_ae_empty_of_summable`,
  `Papers.arxiv_2302_00448.addCircle_addWellApproximable_ae_empty_of_nonneg_of_summable`,
  `Papers.arxiv_2302_00448.unitAddCircle_addWellApproximable_ae_empty_of_summable`,
  `Papers.arxiv_2302_00448.unitAddCircle_addWellApproximable_ae_empty_of_nonneg_of_summable`,
  `Papers.arxiv_2302_00448.gallagher_reals_ae_empty_of_summable`,
  `Papers.arxiv_2302_00448.gallagher_reals_ae_empty_of_nonneg_of_summable`: convergent
  Borel–Cantelli half showing measure zero when $\sum_n \varphi(n) \max(\delta_n, 0) < \infty$.

## Source correspondence

- Sections 1, 2.4, and 7.1 (, ,
  , `paper.tex`, lines 126–164, 330–338, 861–869):
  `addCircle_addWellApproximable_ae_empty_or_univ_unconditional`,
  `unitAddCircle_addWellApproximable_ae_empty_or_univ_unconditional`,
  `unitAddCircle_ae_notMem_or_mem_addWellApproximable`,
  `gallagher_reals`, `gallagher_reals_ae_empty_or_univ`, `gallagher_reals_rat_set`.
- Section 7.2 (`paper.tex`, lines 880–898):
  `addCircle_addWellApproximable_ae_empty_of_summable`,
  `addCircle_addWellApproximable_ae_empty_of_nonneg_of_summable`,
  `unitAddCircle_addWellApproximable_ae_empty_of_summable`,
  `unitAddCircle_addWellApproximable_ae_empty_of_nonneg_of_summable`,
  `gallagher_reals_ae_empty_of_summable`, `gallagher_reals_ae_empty_of_nonneg_of_summable`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_00448

open Filter MeasureTheory Set
open scoped Topology

/-- Unconditional form of Gallagher's ergodic theorem on `AddCircle T`: for any sequence
`δ : ℕ → ℝ`, `addWellApproximable (AddCircle T) δ` is almost equal to either `∅` or `Set.univ`. -/
theorem addCircle_addWellApproximable_ae_empty_or_univ_unconditional
    {T : ℝ} [Fact (0 < T)] (δ : ℕ → ℝ) :
    addWellApproximable (AddCircle T) δ =ᵐ[volume] (∅ : Set (AddCircle T)) ∨
      addWellApproximable (AddCircle T) δ =ᵐ[volume] Set.univ := by
  rw [← addWellApproximable_max_zero (AddCircle T) δ]
  by_cases hδ : Tendsto (fun n ↦ max (δ n) 0) atTop (𝓝 0)
  · exact addCircle_addWellApproximable_ae_empty_or_univ _ hδ
  · rw [addCircle_addWellApproximable_eq_univ_of_not_tendsto (T := T)
      (fun n ↦ le_max_right (δ n) 0) hδ]
    exact Or.inr EventuallyEqSet.rfl

/-- Unconditional form of Gallagher's ergodic theorem on `UnitAddCircle`: for any sequence
`δ : ℕ → ℝ`, `addWellApproximable UnitAddCircle δ` is almost equal to either `∅` or
`Set.univ`. -/
theorem unitAddCircle_addWellApproximable_ae_empty_or_univ_unconditional (δ : ℕ → ℝ) :
    addWellApproximable UnitAddCircle δ =ᵐ[volume] (∅ : Set UnitAddCircle) ∨
      addWellApproximable UnitAddCircle δ =ᵐ[volume] Set.univ :=
  addCircle_addWellApproximable_ae_empty_or_univ_unconditional (T := 1) δ

/-- Unconditional pointwise almost-everywhere form of Gallagher's ergodic theorem on
`UnitAddCircle`: almost every point fails to be `δ`-well-approximable, or almost every point is
`δ`-well-approximable. -/
theorem unitAddCircle_ae_notMem_or_mem_addWellApproximable (δ : ℕ → ℝ) :
    (∀ᵐ x : UnitAddCircle, x ∉ addWellApproximable UnitAddCircle δ) ∨
      ∀ᵐ x : UnitAddCircle, x ∈ addWellApproximable UnitAddCircle δ := by
  rw [← Filter.eventuallyEqSet_empty]
  exact (unitAddCircle_addWellApproximable_ae_empty_or_univ_unconditional δ).imp_right
    fun h ↦ Filter.eventuallyEqSet_univ.mp h

/-- Unconditional form of Gallagher's ergodic theorem on `ℝ`: for any sequence `δ : ℕ → ℝ`,
`wellApproximableSet δ` is almost equal to either `∅` or `Set.univ` with respect to Lebesgue
measure. -/
theorem gallagher_reals (δ : ℕ → ℝ) :
    wellApproximableSet δ =ᵐ[volume] (∅ : Set ℝ) ∨
      wellApproximableSet δ =ᵐ[volume] (Set.univ : Set ℝ) := by
  rw [← wellApproximableSet_max_zero δ]
  by_cases hδ : Tendsto (fun n ↦ max (δ n) 0) atTop (𝓝 0)
  · exact gallagher_reals_decaying _ hδ
  · rw [wellApproximableSet_eq_univ_of_not_tendsto (fun n ↦ le_max_right (δ n) 0) hδ]
    exact Or.inr EventuallyEqSet.rfl

/-- Unconditional pointwise almost-everywhere form of Gallagher's ergodic theorem on `ℝ`. -/
theorem gallagher_reals_ae_empty_or_univ (δ : ℕ → ℝ) :
    (∀ᵐ x : ℝ, x ∉ wellApproximableSet δ) ∨ ∀ᵐ x : ℝ, x ∈ wellApproximableSet δ := by
  rw [← Filter.eventuallyEqSet_empty]
  exact (gallagher_reals δ).imp_right fun h ↦ Filter.eventuallyEqSet_univ.mp h

/-- Explicit rational-approximation form of Gallagher's ergodic theorem on `ℝ`: the set of real
numbers `x` having infinitely many rationals `q : ℚ` with `|x - q| < δ q.den` is almost equal to
either `∅` or `Set.univ` with respect to Lebesgue measure. -/
theorem gallagher_reals_rat_set (δ : ℕ → ℝ) :
    {x : ℝ | {q : ℚ | |x - (q : ℝ)| < δ q.den}.Infinite} =ᵐ[volume] (∅ : Set ℝ) ∨
      {x : ℝ | {q : ℚ | |x - (q : ℝ)| < δ q.den}.Infinite} =ᵐ[volume] (Set.univ : Set ℝ) := by
  have heq : {x : ℝ | {q : ℚ | |x - (q : ℝ)| < δ q.den}.Infinite} = wellApproximableSet δ := by
    ext x
    exact mem_wellApproximableSet_iff_infinite_rat.symm
  rw [heq]
  exact gallagher_reals δ

/-- Convergent Borel–Cantelli half on `AddCircle T`: if
$\sum_n \varphi(n) \max(\delta_n, 0) < \infty$, then `addWellApproximable (AddCircle T) δ` has
Haar measure zero and is almost equal to `∅`. -/
theorem addCircle_addWellApproximable_ae_empty_of_summable
    {T : ℝ} [Fact (0 < T)] {δ : ℕ → ℝ}
    (hsum : Summable (fun n : ℕ ↦ (Nat.totient n : ℝ) * max (δ n) 0)) :
    addWellApproximable (AddCircle T) δ =ᵐ[volume] (∅ : Set (AddCircle T)) := by
  rw [← addWellApproximable_max_zero (AddCircle T) δ, MeasureTheory.ae_eq_empty]
  let δ' : ℕ → ℝ := fun n ↦ max (δ n) 0
  let s : ℕ → Set (AddCircle T) :=
    fun n ↦ if 0 < n then approxAddOrderOf (AddCircle T) n (δ' n) else ∅
  have hsub : addWellApproximable (AddCircle T) δ' ⊆ Filter.limsup s Filter.atTop := by
    rw [addWellApproximable_def,
      Filter.blimsup_congr (v := s) (Eventually.of_forall fun n hn ↦ by simp [s, hn]),
      Filter.blimsup_eq_limsup]
    exact Filter.limsup_le_limsup_of_le inf_le_left
  have hmeas_le : ∀ n : ℕ,
      volume (s n) ≤ ENNReal.ofReal ((Nat.totient n : ℝ) * (2 * δ' n)) := by
    intro n
    by_cases hn : 0 < n
    · simp only [s, hn, ↓reduceIte]
      exact addCircle_volume_approxAddOrderOf_le hn (le_max_right (δ n) 0)
    · simp only [s, hn, ↓reduceIte, measure_empty, zero_le]
  have hsum2 : Summable (fun n : ℕ ↦ (Nat.totient n : ℝ) * (2 * δ' n)) := by
    have hmul : Summable (fun n : ℕ ↦ 2 * ((Nat.totient n : ℝ) * δ' n)) := hsum.mul_left 2
    refine hmul.congr fun n ↦ ?_
    ring
  have htop : (∑' n : ℕ, volume (s n)) ≠ ⊤ := by
    have htsum_le : (∑' n : ℕ, volume (s n)) ≤
        ∑' n : ℕ, ENNReal.ofReal ((Nat.totient n : ℝ) * (2 * δ' n)) :=
      tsum_le_tsum hmeas_le
    have htsum_ne_top :
        (∑' n : ℕ, ENNReal.ofReal ((Nat.totient n : ℝ) * (2 * δ' n))) ≠ ⊤ :=
      ENNReal.tsum_coe_ne_top_iff_summable.mpr hsum2.toNNReal
    exact ne_top_of_le_ne_top htsum_ne_top htsum_le
  exact measure_mono_null hsub (MeasureTheory.measure_limsup_atTop_eq_zero htop)

/-- Nonnegative-radii convergent Borel–Cantelli half on `AddCircle T`: if `0 ≤ δ n` for all
`n` and $\sum_n \varphi(n) \delta_n < \infty$, then
`addWellApproximable (AddCircle T) δ =ᵐ[volume] ∅`. -/
theorem addCircle_addWellApproximable_ae_empty_of_nonneg_of_summable
    {T : ℝ} [Fact (0 < T)] {δ : ℕ → ℝ} (hδ : ∀ n, 0 ≤ δ n)
    (hsum : Summable (fun n : ℕ ↦ (Nat.totient n : ℝ) * δ n)) :
    addWellApproximable (AddCircle T) δ =ᵐ[volume] (∅ : Set (AddCircle T)) := by
  refine addCircle_addWellApproximable_ae_empty_of_summable (hsum.congr fun n ↦ ?_)
  rw [max_eq_left (hδ n)]

/-- Convergent Borel–Cantelli half on `UnitAddCircle`: if
$\sum_n \varphi(n) \max(\delta_n, 0) < \infty$, then `addWellApproximable UnitAddCircle δ` is
almost equal to `∅`. -/
theorem unitAddCircle_addWellApproximable_ae_empty_of_summable {δ : ℕ → ℝ}
    (hsum : Summable (fun n : ℕ ↦ (Nat.totient n : ℝ) * max (δ n) 0)) :
    addWellApproximable UnitAddCircle δ =ᵐ[volume] (∅ : Set UnitAddCircle) :=
  addCircle_addWellApproximable_ae_empty_of_summable (T := 1) hsum

/-- Nonnegative-radii convergent Borel–Cantelli half on `UnitAddCircle`: if `0 ≤ δ n` for all
`n` and $\sum_n \varphi(n) \delta_n < \infty$, then
`addWellApproximable UnitAddCircle δ =ᵐ[volume] ∅`. -/
theorem unitAddCircle_addWellApproximable_ae_empty_of_nonneg_of_summable {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 ≤ δ n) (hsum : Summable (fun n : ℕ ↦ (Nat.totient n : ℝ) * δ n)) :
    addWellApproximable UnitAddCircle δ =ᵐ[volume] (∅ : Set UnitAddCircle) :=
  addCircle_addWellApproximable_ae_empty_of_nonneg_of_summable (T := 1) hδ hsum

/-- Convergent Borel–Cantelli half on `ℝ`: if $\sum_n \varphi(n) \max(\delta_n, 0) < \infty$, then
`wellApproximableSet δ` is almost equal to `∅` with respect to Lebesgue measure. -/
theorem gallagher_reals_ae_empty_of_summable {δ : ℕ → ℝ}
    (hsum : Summable (fun n : ℕ ↦ (Nat.totient n : ℝ) * max (δ n) 0)) :
    wellApproximableSet δ =ᵐ[volume] (∅ : Set ℝ) :=
  (addWellApproximable_ae_empty_iff_real δ).mp
    (unitAddCircle_addWellApproximable_ae_empty_of_summable hsum)

/-- Nonnegative-radii convergent Borel–Cantelli half on `ℝ`: if `0 ≤ δ n` for all `n` and
$\sum_n \varphi(n) \delta_n < \infty$, then `wellApproximableSet δ` is almost equal to `∅` with
respect to Lebesgue measure. -/
theorem gallagher_reals_ae_empty_of_nonneg_of_summable {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 ≤ δ n) (hsum : Summable (fun n : ℕ ↦ (Nat.totient n : ℝ) * δ n)) :
    wellApproximableSet δ =ᵐ[volume] (∅ : Set ℝ) :=
  (addWellApproximable_ae_empty_iff_real δ).mp
    (unitAddCircle_addWellApproximable_ae_empty_of_nonneg_of_summable hδ hsum)

end Papers.arxiv_2302_00448
