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
public import Papers.arxiv_2307_02515.AlmostConvergenceApps
public import PaperLib.Analysis.SpecificLimits.StolzCesaro
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Regular Non-Negative Matrix Summability for Korovkin Theorems

This module formalizes Theorem 3.10 and Corollary 3.11 of `main.tex`
(`arXiv:2307.02515v1`, Section 3, lines 540–584):

* Non-negative regular infinite matrices `IsNonnegRegularInfMatrix` satisfying the
  Silverman–Toeplitz conditions, together with an embedding from lower-triangular
  `Filter.IsRegularMatrix`;
* Ordinary `A`-matrix summability `regularMatrixSummabilityMethod` on real normed spaces and
  Silverman–Toeplitz regularity on Banach spaces;
* Preservation of relaxed and strict order-inequalities on solid Banach lattices (Theorem 3.10);
* Both algebraic (`C([0, 1], ℝ)`) and trigonometric (`C(AddCircle (2 * Real.pi), ℝ)`) Korovkin
  approximation theorems for regular non-negative matrix summability (Corollary 3.11).

## Main declarations

* `Papers.arxiv_2307_02515.IsNonnegRegularInfMatrix`,
  `Papers.arxiv_2307_02515.IsNonnegRegularInfMatrix.of_isRegularMatrix`: non-negative regular
  infinite matrices and bridge from `Filter.IsRegularMatrix`.
* `Papers.arxiv_2307_02515.regularMatrixSummabilityMethod`,
  `Papers.arxiv_2307_02515.regularMatrixSummabilityMethod_isRegular`: `A`-matrix summability
  method and Silverman–Toeplitz regularity.
* `Papers.arxiv_2307_02515.regularMatrixSummabilityMethod_`
  `preservesRelaxedLinearOrderInequalities_of_summable`,
  `Papers.arxiv_2307_02515.regularMatrixSummabilityMethod_`
  `preservesOrderInequalities_of_summable`,
  `Papers.arxiv_2307_02515.regularMatrixSummabilityMethod_`
  `preservesOrderInequalities_of_finSupport`,
  `Papers.arxiv_2307_02515.regularMatrixSummabilityMethod_`
  `preservesOrderInequalities_of_bounded`:
  Theorem 3.10.
* `Papers.arxiv_2307_02515.korovkin_algebraic_regularMatrix_of_finSupport`,
  `Papers.arxiv_2307_02515.korovkin_periodic_regularMatrix_of_finSupport`,
  `Papers.arxiv_2307_02515.korovkin_algebraic_regularMatrix_of_bounded`,
  `Papers.arxiv_2307_02515.korovkin_periodic_regularMatrix_of_bounded`: Corollary 3.11.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.02515v1`, Section 3,
lines 540–584):
* Regular non-negative matrix conditions (lines 540–546): `IsNonnegRegularInfMatrix`,
  `regularMatrixSummabilityMethod`.
* Theorem 3.10 (lines 548–581):
  `regularMatrixSummabilityMethod_preservesOrderInequalities_of_summable`,
  `regularMatrixSummabilityMethod_preservesOrderInequalities_of_finSupport`,
  `regularMatrixSummabilityMethod_preservesOrderInequalities_of_bounded`.
* Corollary 3.11 (lines 582–584): `korovkin_algebraic_regularMatrix_of_finSupport`,
  `korovkin_periodic_regularMatrix_of_finSupport`,
  `korovkin_algebraic_regularMatrix_of_bounded`, `korovkin_periodic_regularMatrix_of_bounded`.

## Formalization Notes

None. (For infinite matrices `A`, summability of each row `j ↦ A n j • w_j` is stated explicitly
where needed in infinite-dimensional Banach lattices, and automatically holds when `(w_j)` is
norm-bounded or each row of `A` is finitely supported.)
-/

public section

namespace Papers.arxiv_2307_02515

open Filter Set
open scoped Topology unitInterval

local instance instFactPosTwoMulPi_regularMatrixApps : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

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

/-! ### Regular Non-Negative Matrix Convergence (Theorem 3.10 & Corollary 3.11) -/

section RegularMatrixMethods

/-- A non-negative regular infinite matrix `A : ℕ → ℕ → ℝ` (Silverman–Toeplitz conditions for
non-negative infinite matrices). -/
structure IsNonnegRegularInfMatrix (A : ℕ → ℕ → ℝ) : Prop where
  /-- All entries of `A` are non-negative. -/
  nonneg : ∀ i j, 0 ≤ A i j
  /-- Every row of `A` is summable. -/
  row_summable : ∀ n, Summable (A n)
  /-- Row sums of `A` are uniformly bounded above. -/
  row_sum_bdd : ∃ M : ℝ, ∀ n, ∑' j, A n j ≤ M
  /-- Every column of `A` converges to `0`. -/
  col_tendsto_zero : ∀ j, Filter.Tendsto (fun n ↦ A n j) Filter.atTop (nhds 0)
  /-- Row sums of `A` converge to `1`. -/
  row_sum_tendsto_one : Filter.Tendsto (fun n ↦ ∑' j, A n j) Filter.atTop (nhds 1)

/-- Definitional unfolding of `IsNonnegRegularInfMatrix`. -/
lemma isNonnegRegularInfMatrix_def (A : ℕ → ℕ → ℝ) :
    IsNonnegRegularInfMatrix A ↔
      (∀ i j, 0 ≤ A i j) ∧ (∀ n, Summable (A n)) ∧ (∃ M : ℝ, ∀ n, ∑' j, A n j ≤ M) ∧
        (∀ j, Filter.Tendsto (fun n ↦ A n j) Filter.atTop (nhds 0)) ∧
        Filter.Tendsto (fun n ↦ ∑' j, A n j) Filter.atTop (nhds 1) :=
  ⟨fun h ↦ ⟨h.nonneg, h.row_summable, h.row_sum_bdd, h.col_tendsto_zero, h.row_sum_tendsto_one⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

private lemma IsNonnegRegularInfMatrix.exists_row_sum_pos_bound {A : ℕ → ℕ → ℝ}
    (hA : IsNonnegRegularInfMatrix A) : ∃ M > 0, ∀ n, ∑' j, A n j ≤ M := by
  obtain ⟨M, hM⟩ := hA.row_sum_bdd
  exact ⟨max M 1, zero_lt_one.trans_le (le_max_right _ _), fun n ↦ (hM n).trans (le_max_left _ _)⟩

/-- Every non-negative lower-triangular regular matrix `W` (in the sense of
`Filter.IsRegularMatrix`) induces a non-negative regular infinite matrix via zero-padding
`fun n j ↦ if j < n then W n j else 0`. -/
theorem IsNonnegRegularInfMatrix.of_isRegularMatrix {W : ℕ → ℕ → ℝ}
    (hnonneg : ∀ n k, k < n → 0 ≤ W n k) [hW : Filter.IsRegularMatrix W] :
    IsNonnegRegularInfMatrix (fun n j ↦ if j < n then W n j else 0) where
  nonneg n j := by split_ifs with hj <;> [exact hnonneg n j hj; exact le_rfl]
  row_summable n :=
    summable_of_ne_finset_zero (s := Finset.range n) fun j hj ↦
      ite_eq_right_iff.mpr fun hlt ↦ (hj (Finset.mem_range.mpr hlt)).elim
  row_sum_bdd := by
    obtain ⟨M, hM⟩ := hW.exists_row_l1_le
    refine ⟨M, fun n ↦ ?_⟩
    rw [tsum_eq_sum (s := Finset.range n) fun j hj ↦
      ite_eq_right_iff.mpr fun hlt ↦ (hj (Finset.mem_range.mpr hlt)).elim]
    calc
      ∑ j ∈ Finset.range n, (if j < n then W n j else 0)
        = ∑ j ∈ Finset.range n, |W n j| := Finset.sum_congr rfl fun j hj ↦ by
            have hlt : j < n := Finset.mem_range.mp hj
            rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim), abs_of_nonneg (hnonneg n j hlt)]
      _ ≤ M := hM n
  col_tendsto_zero j :=
    (hW.tendsto_col_zero j).congr'
      ((eventually_gt_atTop j).mono fun n hn ↦ (ite_eq_left_iff.mpr (fun h ↦ (h hn).elim)).symm)
  row_sum_tendsto_one :=
    hW.tendsto_row_sum_one.congr fun n ↦ by
      rw [tsum_eq_sum (s := Finset.range n) fun j hj ↦
        ite_eq_right_iff.mpr fun hlt ↦ (hj (Finset.mem_range.mpr hlt)).elim]
      exact Finset.sum_congr rfl fun j hj ↦
        (ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_range.mp hj)).elim)).symm

private lemma tendsto_finset_sum_zero {α : Type*} {f : ℕ → α → ℝ} (s : Finset α)
    (hf : ∀ a ∈ s, Filter.Tendsto (fun n ↦ f n a) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ∑ a ∈ s, f n a) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun n ↦ ∑ b ∈ insert a s, f n b) = fun n ↦ f n a + ∑ b ∈ s, f n b := by
      ext n; exact Finset.sum_insert ha
    rw [heq]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tsum_smul_const_eq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a : ℕ → ℝ} (ha : Summable a) (v : Y) :
    ∑' j, a j • v = (∑' j, a j) • v :=
  (ha.hasSum.smul_const v).tsum_eq

private lemma isBounded_range_of_tendsto_nhds {Y : Type*} [NormedAddCommGroup Y] {x : ℕ → Y}
    {L : Y} (hx : Filter.Tendsto x Filter.atTop (nhds L)) :
    Bornology.IsBounded (Set.range x) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx 1 zero_lt_one
  refine (Metric.isBounded_iff_subset_closedBall (0 : Y)).mpr
    ⟨1 + ‖L‖ + ∑ k ∈ Finset.range N, ‖x k‖, ?_⟩
  rintro _ ⟨j, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hj : j < N
  · have hle : ‖x j‖ ≤ ∑ k ∈ Finset.range N, ‖x k‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hj)
    have hnn : 0 ≤ 1 + ‖L‖ := by positivity
    linarith
  · have hlt : ‖x j - L‖ < 1 := by simpa [dist_eq_norm] using hN j (Nat.not_lt.mp hj)
    have htri : ‖x j‖ ≤ ‖x j - L‖ + ‖L‖ := by simpa using norm_add_le (x j - L) L
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ‖x k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith

section RegularMatrixNormed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Ordinary `A`-matrix summability on a real normed space `X` for a non-negative regular infinite
matrix `A`: `x_j →^A L` iff for every `n`, `j ↦ A n j • x j` is summable and
`∑' j, A n j • x j → L` as `n → ∞`. -/
@[expose] noncomputable def regularMatrixSummabilityMethod (A : ℕ → ℕ → ℝ)
    (_hA : IsNonnegRegularInfMatrix A) : SummabilityMethod X where
  ConvergesTo x L :=
    (∀ n, Summable (fun j ↦ A n j • x j)) ∧
      Filter.Tendsto (fun n ↦ ∑' j, A n j • x j) Filter.atTop (nhds L)
  unique_limit h₁ h₂ := tendsto_nhds_unique h₁.2 h₂.2
  convergesTo_zero := ⟨fun _ ↦ by simp, by simp⟩
  convergesTo_add {x y L₁ L₂} hx hy := by
    refine ⟨fun n ↦ by simpa only [Pi.add_apply, smul_add] using (hx.1 n).add (hy.1 n), ?_⟩
    have heq : (fun n ↦ ∑' j, A n j • (x + y) j) =
        fun n ↦ (∑' j, A n j • x j) + (∑' j, A n j • y j) := by
      ext n; simpa only [Pi.add_apply, smul_add] using (hx.1 n).tsum_add (hy.1 n)
    rw [heq]; exact hx.2.add hy.2
  convergesTo_smul c {x L} hx := by
    refine ⟨fun n ↦ by
      simpa only [Pi.smul_apply, smul_comm (A n _)] using (hx.1 n).const_smul c, ?_⟩
    have heq : (fun n ↦ ∑' j, A n j • (c • x) j) = fun n ↦ c • (∑' j, A n j • x j) := by
      ext n; simpa only [Pi.smul_apply, smul_comm (A n _)] using (hx.1 n).tsum_const_smul c
    rw [heq]; exact Filter.Tendsto.const_smul hx.2 c

/-- Definitional unfolding of `(regularMatrixSummabilityMethod A hA).ConvergesTo`. -/
lemma regularMatrixSummabilityMethod_convergesTo_def (A : ℕ → ℕ → ℝ)
    (hA : IsNonnegRegularInfMatrix A) (x : ℕ → X) (L : X) :
    (regularMatrixSummabilityMethod A hA).ConvergesTo x L =
      ((∀ n, Summable (fun j ↦ A n j • x j)) ∧
        Filter.Tendsto (fun n ↦ ∑' j, A n j • x j) Filter.atTop (nhds L)) := rfl

/-- Characterization of `(regularMatrixSummabilityMethod A hA).ConvergesTo`. -/
@[simp, grind =]
lemma regularMatrixSummabilityMethod_convergesTo_iff {A : ℕ → ℕ → ℝ}
    {hA : IsNonnegRegularInfMatrix A} {x : ℕ → X} {L : X} :
    (regularMatrixSummabilityMethod A hA).ConvergesTo x L ↔
      (∀ n, Summable (fun j ↦ A n j • x j)) ∧
        Filter.Tendsto (fun n ↦ ∑' j, A n j • x j) Filter.atTop (nhds L) := Iff.rfl

private lemma IsNonnegRegularInfMatrix.summable_smul_of_bounded [CompleteSpace X]
    {A : ℕ → ℕ → ℝ} (hA : IsNonnegRegularInfMatrix A) {x : ℕ → X}
    (hbdd : Bornology.IsBounded (Set.range x)) (n : ℕ) :
    Summable (fun j ↦ A n j • x j) := by
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : X)).mp hbdd
  refine Summable.of_norm_bounded ((hA.row_summable n).mul_right B) fun j ↦ ?_
  have hj : ‖x j‖ ≤ B := by
    have hmem := hB (mem_range_self j); rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  rw [norm_smul, Real.norm_of_nonneg (hA.nonneg n j)]
  exact mul_le_mul_of_nonneg_left hj (hA.nonneg n j)

/-- Silverman–Toeplitz regularity: on any Banach space `X`, every norm-convergent sequence
`A`-converges to its norm limit for any non-negative regular infinite matrix `A`. -/
theorem regularMatrixSummabilityMethod_isRegular [CompleteSpace X] (A : ℕ → ℕ → ℝ)
    (hA : IsNonnegRegularInfMatrix A) :
    (regularMatrixSummabilityMethod (X := X) A hA).IsRegular := by
  intro x L hx
  have hbdd : Bornology.IsBounded (Set.range x) := isBounded_range_of_tendsto_nhds hx
  have hsum : ∀ n, Summable (fun j ↦ A n j • x j) := hA.summable_smul_of_bounded hbdd
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : X)).mp hbdd
  have hdiff_bdd : ∀ j, ‖x j - L‖ ≤ B + ‖L‖ := fun j ↦ by
    have hj : ‖x j‖ ≤ B := by
      have hmem := hB (mem_range_self j); rwa [Metric.mem_closedBall, dist_zero_right] at hmem
    exact (norm_sub_le _ _).trans (add_le_add hj le_rfl)
  refine ⟨hsum, tendsto_iff_norm_sub_tendsto_zero.mpr (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)⟩
  obtain ⟨M, hMpos, hM⟩ := hA.exists_row_sum_pos_bound
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hx (ε / (4 * M)) (by positivity)
  have hdiff_norm_sum : ∀ n, Summable (fun j ↦ A n j * ‖x j - L‖) := fun n ↦
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hA.nonneg n j) (norm_nonneg _))
      (fun j ↦ mul_le_mul_of_nonneg_left (hdiff_bdd j) (hA.nonneg n j))
      ((hA.row_summable n).mul_right (B + ‖L‖))
  have hdiff_norm_eq : ∀ n, Summable (fun j ↦ ‖A n j • (x j - L)‖) := fun n ↦ by
    simpa only [norm_smul, Real.norm_of_nonneg (hA.nonneg n _)] using hdiff_norm_sum n
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_finset_sum_zero (Finset.range N₀) fun j _ ↦ by
      simpa using (hA.col_tendsto_zero j).mul_const ‖x j - L‖) (ε / 4) (by positivity)
  have hrow_term :
      Filter.Tendsto (fun n ↦ ‖(∑' j, A n j - 1) • L‖) Filter.atTop (nhds 0) := by
    have hsub1 : Filter.Tendsto (fun n ↦ ∑' j, A n j - (1 : ℝ)) Filter.atTop (nhds 0) := by
      simpa using hA.row_sum_tendsto_one.sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using (hsub1.smul_const L).norm
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hrow_term (ε / 4) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hdecomp : ∑' j, A n j • x j - L =
      (∑' j, A n j • (x j - L)) + (∑' j, A n j - 1) • L := by
    have htsub := (hsum n).tsum_sub ((hA.row_summable n).smul_const L)
    rw [tsum_smul_const_eq (hA.row_summable n) L] at htsub
    simp only [smul_sub]; rw [htsub, sub_smul, one_smul]; abel
  have hhead_lt : ∑ j ∈ Finset.range N₀, A n j * ‖x j - L‖ < ε / 4 := by
    have hnn : 0 ≤ ∑ j ∈ Finset.range N₀, A n j * ‖x j - L‖ :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA.nonneg n j) (norm_nonneg _)
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hN₁ n (le_of_max_le_left hn)
  have htail_le : ∑' j : {j // j ∉ Finset.range N₀}, A n j * ‖x j - L‖ ≤ ε / 4 := by
    calc
      ∑' j : {j // j ∉ Finset.range N₀}, A n j * ‖x j - L‖
        ≤ ∑' j : {j // j ∉ Finset.range N₀}, A n j * (ε / (4 * M)) := by
          refine ((hdiff_norm_sum n).subtype _).tsum_le_tsum (fun j ↦ ?_)
            (((hA.row_summable n).mul_right (ε / (4 * M))).subtype _)
          have hj_ge : N₀ ≤ (j : ℕ) := by
            by_contra hlt; exact j.2 (Finset.mem_range.mpr (Nat.not_le.mp hlt))
          have hdist := hN₀ j hj_ge
          rw [dist_eq_norm] at hdist
          exact mul_le_mul_of_nonneg_left hdist.le (hA.nonneg n j)
      _ ≤ (∑ j ∈ Finset.range N₀, A n j * (ε / (4 * M))) +
            ∑' j : {j // j ∉ Finset.range N₀}, A n j * (ε / (4 * M)) :=
          le_add_of_nonneg_left
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA.nonneg n j) (by positivity))
      _ = ∑' j, A n j * (ε / (4 * M)) :=
          ((hA.row_summable n).mul_right (ε / (4 * M))).sum_add_tsum_compl
      _ = (∑' j, A n j) * (ε / (4 * M)) := tsum_mul_right
      _ ≤ M * (ε / (4 * M)) := mul_le_mul_of_nonneg_right (hM n) (by positivity)
      _ = ε / 4 := by field_simp
  have hdiff_le : ‖∑' j, A n j • (x j - L)‖ ≤ ε / 2 := by
    calc
      ‖∑' j, A n j • (x j - L)‖ ≤ ∑' j, ‖A n j • (x j - L)‖ :=
        norm_tsum_le_tsum_norm (hdiff_norm_eq n)
      _ = ∑' j, A n j * ‖x j - L‖ := by
          congr 1; ext j; rw [norm_smul, Real.norm_of_nonneg (hA.nonneg n j)]
      _ = (∑ j ∈ Finset.range N₀, A n j * ‖x j - L‖) +
            ∑' j : {j // j ∉ Finset.range N₀}, A n j * ‖x j - L‖ :=
          ((hdiff_norm_sum n).sum_add_tsum_compl).symm
      _ ≤ ε / 2 := by linarith
  have hrow_lt : ‖(∑' j, A n j - 1) • L‖ < ε / 4 := by
    simpa [Real.dist_eq] using hN₂ n (le_of_max_le_right hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hdecomp]
  exact (norm_add_le _ _).trans_lt (by linarith)

end RegularMatrixNormed

private lemma norm_le_of_neg_le_and_le {E : Type*} [NormedAddCommGroup E] [Lattice E]
    [HasSolidNorm E] [IsOrderedAddMonoid E] {a b : E} (hlo : -b ≤ a) (hhi : a ≤ b) : ‖a‖ ≤ ‖b‖ :=
  HasSolidNorm.solid (sup_le (hhi.trans (le_abs_self b)) ((neg_le.mp hlo).trans (le_abs_self b)))

private lemma tsum_nonneg_of_solid {E : Type*} [NormedAddCommGroup E]
    [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E] {c : ℕ → E}
    (hc : ∀ j, 0 ≤ c j) (hsum : Summable c) : 0 ≤ ∑' j, c j := by
  have hlip : LipschitzWith 1 (fun x : E ↦ |x|) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      have h1 : |x| - |y| ≤ |x - y| :=
        sub_le_iff_le_add.mpr (by simpa [sub_add_cancel] using abs_add_le (x - y) y)
      have h2 : -|x - y| ≤ |x| - |y| :=
        neg_le_sub_iff_le_add'.mpr
          (by simpa [sub_add_cancel, abs_sub_comm] using abs_add_le (y - x) x)
      exact (norm_le_of_neg_le_and_le h2 h1).trans_eq (norm_abs_eq_norm _)
  have h_eq : ∀ s : Finset ℕ, |∑ j ∈ s, c j| = ∑ j ∈ s, c j := fun s ↦
    abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ hc j)
  have ht1 : Tendsto (fun s : Finset ℕ ↦ |∑ j ∈ s, c j|) atTop (nhds |∑' j, c j|) :=
    (hlip.continuous.tendsto _).comp hsum.hasSum
  have ht2 : Tendsto (fun s : Finset ℕ ↦ |∑ j ∈ s, c j|) atTop (nhds (∑' j, c j)) :=
    hsum.hasSum.congr fun s ↦ (h_eq s).symm
  rw [← tendsto_nhds_unique ht1 ht2]
  exact abs_nonneg _

private lemma tsum_le_tsum_of_solid {E : Type*} [NormedAddCommGroup E]
    [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E] {a b : ℕ → E}
    (hab : ∀ j, a j ≤ b j) (ha : Summable a) (hb : Summable b) :
    ∑' j, a j ≤ ∑' j, b j := by
  have hnonneg : 0 ≤ ∑' j, (b j - a j) :=
    tsum_nonneg_of_solid (fun j ↦ sub_nonneg.mpr (hab j)) (hb.sub ha)
  rw [hb.tsum_sub ha] at hnonneg
  exact sub_nonneg.mp hnonneg

section RegularMatrixOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]

/-- Relaxed linear order-inequality preservation for `regularMatrixSummabilityMethod` when
`j ↦ A n j • w_seq j` is summable for every row `n`. -/
theorem regularMatrixSummabilityMethod_preservesRelaxedLinearOrderInequalities_of_summable
    {A : ℕ → ℕ → ℝ} (hA : IsNonnegRegularInfMatrix A)
    {w_seq x_seq y_seq z_seq : ℕ → E} {w x y z : E}
    (hrel : ∀ ε > 0, ∃ (u : E) (C : ℝ), ‖u‖ ≤ ε ∧ 0 < C ∧ ∀ j,
      -(u + C • ((x_seq j - x) + (y_seq j - y) + (z_seq j - z))) ≤ w_seq j - w ∧
        w_seq j - w ≤ u + C • ((x_seq j - x) + (y_seq j - y) + (z_seq j - z)))
    (hw_sum : ∀ n, Summable (fun j ↦ A n j • w_seq j))
    (hx : (regularMatrixSummabilityMethod A hA).ConvergesTo x_seq x)
    (hy : (regularMatrixSummabilityMethod A hA).ConvergesTo y_seq y)
    (hz : (regularMatrixSummabilityMethod A hA).ConvergesTo z_seq z) :
    (regularMatrixSummabilityMethod A hA).ConvergesTo w_seq w := by
  refine ⟨hw_sum, tendsto_iff_norm_sub_tendsto_zero.mpr (Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_)⟩
  obtain ⟨u, C, hu, hC, hbound⟩ := hrel (δ / 4) (by positivity)
  have hdiff_tendsto : ∀ {s : ℕ → E} {l : E},
      (regularMatrixSummabilityMethod A hA).ConvergesTo s l →
        Filter.Tendsto (fun n ↦ ∑' j, A n j • (s j - l)) Filter.atTop (nhds 0) := by
    intro s l hs
    have heq : (fun n ↦ ∑' j, A n j • (s j - l)) =
        fun n ↦ (∑' j, A n j • s j) - (∑' j, A n j) • l := by
      ext n; simp only [smul_sub]
      rw [(hs.1 n).tsum_sub ((hA.row_summable n).smul_const l),
        tsum_smul_const_eq (hA.row_summable n) l]
    rw [heq]; simpa using hs.2.sub (hA.row_sum_tendsto_one.smul_const l)
  have hx_diff := hdiff_tendsto hx
  have hy_diff := hdiff_tendsto hy
  have hz_diff := hdiff_tendsto hz
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (by simpa using ((hx_diff.norm.add hy_diff.norm).add hz_diff.norm).const_mul C :
      Filter.Tendsto (fun n ↦ C * (‖∑' j, A n j • (x_seq j - x)‖ +
        ‖∑' j, A n j • (y_seq j - y)‖ + ‖∑' j, A n j • (z_seq j - z)‖))
        Filter.atTop (nhds 0)) (δ / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hA.row_sum_tendsto_one.eventually (Iic_mem_nhds (by norm_num)) :
      ∀ᶠ n in Filter.atTop, ∑' j, A n j ≤ 2)
  have hw_tail :
      Filter.Tendsto (fun n ↦ ‖(∑' j, A n j - 1) • w‖) Filter.atTop (nhds 0) := by
    have hsub1 : Filter.Tendsto (fun n ↦ ∑' j, A n j - (1 : ℝ)) Filter.atTop (nhds 0) := by
      simpa using hA.row_sum_tendsto_one.sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using (hsub1.smul_const w).norm
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hw_tail (δ / 4) (by positivity)
  refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
  have hsum_x : Summable (fun j ↦ A n j • (x_seq j - x)) := by
    simpa only [smul_sub] using (hx.1 n).sub ((hA.row_summable n).smul_const x)
  have hsum_y : Summable (fun j ↦ A n j • (y_seq j - y)) := by
    simpa only [smul_sub] using (hy.1 n).sub ((hA.row_summable n).smul_const y)
  have hsum_z : Summable (fun j ↦ A n j • (z_seq j - z)) := by
    simpa only [smul_sub] using (hz.1 n).sub ((hA.row_summable n).smul_const z)
  have hsum_w_diff : Summable (fun j ↦ A n j • (w_seq j - w)) := by
    simpa only [smul_sub] using (hw_sum n).sub ((hA.row_summable n).smul_const w)
  have heq : (fun j ↦ A n j • (u + C • ((x_seq j - x) + (y_seq j - y) + (z_seq j - z)))) =
      fun j ↦ A n j • u + C • ((A n j • (x_seq j - x) + A n j • (y_seq j - y)) +
        A n j • (z_seq j - z)) := by
    ext j; simp only [smul_add, smul_comm (A n j) C]
  have hsum_maj : Summable (fun j ↦
      A n j • (u + C • ((x_seq j - x) + (y_seq j - y) + (z_seq j - z)))) := by
    rw [heq]
    exact ((hA.row_summable n).smul_const u).add (((hsum_x.add hsum_y).add hsum_z).const_smul C)
  have htsum_maj : ∑' j, A n j • (u + C • ((x_seq j - x) + (y_seq j - y) + (z_seq j - z))) =
      (∑' j, A n j) • u + C • ((∑' j, A n j • (x_seq j - x)) +
        (∑' j, A n j • (y_seq j - y)) + (∑' j, A n j • (z_seq j - z))) := by
    rw [heq,
      ((hA.row_summable n).smul_const u).tsum_add (((hsum_x.add hsum_y).add hsum_z).const_smul C),
      tsum_smul_const_eq (hA.row_summable n) u,
      ((hsum_x.add hsum_y).add hsum_z).tsum_const_smul C,
      (hsum_x.add hsum_y).tsum_add hsum_z, hsum_x.tsum_add hsum_y]
  have hlo : -(∑' j, A n j • (u + C • ((x_seq j - x) + (y_seq j - y) + (z_seq j - z)))) ≤
      ∑' j, A n j • (w_seq j - w) := by
    rw [← tsum_neg]
    refine tsum_le_tsum_of_solid (fun j ↦ ?_) hsum_maj.neg hsum_w_diff
    rw [← smul_neg]; exact smul_le_smul_of_nonneg_left (hbound j).1 (hA.nonneg n j)
  have hhi : ∑' j, A n j • (w_seq j - w) ≤
      ∑' j, A n j • (u + C • ((x_seq j - x) + (y_seq j - y) + (z_seq j - z))) :=
    tsum_le_tsum_of_solid (fun j ↦ smul_le_smul_of_nonneg_left (hbound j).2 (hA.nonneg n j))
      hsum_w_diff hsum_maj
  have hnorm_wdiff : ‖∑' j, A n j • (w_seq j - w)‖ ≤ (∑' j, A n j) * ‖u‖ +
      C * (‖∑' j, A n j • (x_seq j - x)‖ + ‖∑' j, A n j • (y_seq j - y)‖ +
        ‖∑' j, A n j • (z_seq j - z)‖) := by
    calc
      ‖∑' j, A n j • (w_seq j - w)‖
        ≤ ‖∑' j, A n j • (u + C • ((x_seq j - x) + (y_seq j - y) + (z_seq j - z)))‖ :=
          norm_le_of_neg_le_and_le hlo hhi
      _ = ‖(∑' j, A n j) • u + C • ((∑' j, A n j • (x_seq j - x)) +
            (∑' j, A n j • (y_seq j - y)) + (∑' j, A n j • (z_seq j - z)))‖ := by rw [htsum_maj]
      _ ≤ (∑' j, A n j) * ‖u‖ + C * ‖(∑' j, A n j • (x_seq j - x)) +
            (∑' j, A n j • (y_seq j - y)) + (∑' j, A n j • (z_seq j - z))‖ :=
          (norm_add_le _ _).trans (by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (tsum_nonneg fun j ↦ hA.nonneg n j),
              Real.norm_of_nonneg hC.le])
      _ ≤ (∑' j, A n j) * ‖u‖ + C * (‖∑' j, A n j • (x_seq j - x)‖ +
            ‖∑' j, A n j • (y_seq j - y)‖ + ‖∑' j, A n j • (z_seq j - z)‖) := by
          gcongr; exact (norm_add_le (_ + _) _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hd_lt : C * (‖∑' j, A n j • (x_seq j - x)‖ + ‖∑' j, A n j • (y_seq j - y)‖ +
      ‖∑' j, A n j • (z_seq j - z)‖) < δ / 4 := by
    have hnn : 0 ≤ ‖∑' j, A n j • (x_seq j - x)‖ + ‖∑' j, A n j • (y_seq j - y)‖ +
        ‖∑' j, A n j • (z_seq j - z)‖ := by positivity
    simpa [Real.dist_eq, abs_of_pos hC, abs_of_nonneg hnn] using hN₁ n (le_of_max_le_left hn)
  have hrow_u : (∑' j, A n j) * ‖u‖ ≤ δ / 2 :=
    (mul_le_mul (hN₂ n (le_of_max_le_left (le_of_max_le_right hn))) hu
      (norm_nonneg _) zero_le_two).trans_eq (by ring)
  have hw_tail_lt : ‖(∑' j, A n j - 1) • w‖ < δ / 4 := by
    simpa [Real.dist_eq] using hN₃ n (le_of_max_le_right (le_of_max_le_right hn))
  have hdecomp : ∑' j, A n j • w_seq j - w =
      (∑' j, A n j • (w_seq j - w)) + (∑' j, A n j - 1) • w := by
    have htsub := (hw_sum n).tsum_sub ((hA.row_summable n).smul_const w)
    rw [tsum_smul_const_eq (hA.row_summable n) w] at htsub
    simp only [smul_sub]; rw [htsub, sub_smul, one_smul]; abel
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hdecomp]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Theorem 3.10 (summable-row form): on any solid Banach lattice `E`, regular non-negative
matrix convergence preserves order-inequalities whenever `j ↦ A n j • w_seq j` is summable for
every row `n`. -/
theorem regularMatrixSummabilityMethod_preservesOrderInequalities_of_summable
    {A : ℕ → ℕ → ℝ} (hA : IsNonnegRegularInfMatrix A)
    {w_seq x_seq y_seq z_seq : ℕ → E} {w x y z : E} {C : ℝ} (hC : 0 < C)
    (hbound : ∀ j,
      -C • ((x_seq j - x) + (y_seq j - y) + (z_seq j - z)) ≤ w_seq j - w ∧
        w_seq j - w ≤ C • ((x_seq j - x) + (y_seq j - y) + (z_seq j - z)))
    (hw_sum : ∀ n, Summable (fun j ↦ A n j • w_seq j))
    (hx : (regularMatrixSummabilityMethod A hA).ConvergesTo x_seq x)
    (hy : (regularMatrixSummabilityMethod A hA).ConvergesTo y_seq y)
    (hz : (regularMatrixSummabilityMethod A hA).ConvergesTo z_seq z) :
    (regularMatrixSummabilityMethod A hA).ConvergesTo w_seq w :=
  regularMatrixSummabilityMethod_preservesRelaxedLinearOrderInequalities_of_summable hA
    (fun ε hε ↦ ⟨0, C, by simp [hε.le], hC, fun j ↦ by
      obtain ⟨hlo, hhi⟩ := hbound j; rw [zero_add]; rw [neg_smul] at hlo; exact ⟨hlo, hhi⟩⟩)
    hw_sum hx hy hz

/-- Unconditional relaxed linear order-inequality preservation when `A` has finitely supported
rows. -/
theorem regularMatrixSummabilityMethod_preservesRelaxedLinearOrderInequalities_of_finSupport
    {A : ℕ → ℕ → ℝ} (hA : IsNonnegRegularInfMatrix A)
    (hfin : ∀ n, ∃ N, ∀ j ≥ N, A n j = 0) :
    (regularMatrixSummabilityMethod (X := E) A hA).PreservesRelaxedLinearOrderInequalities := by
  intro w_seq x_seq y_seq z_seq w x y z hrel hx hy hz
  refine regularMatrixSummabilityMethod_preservesRelaxedLinearOrderInequalities_of_summable hA
    hrel (fun n ↦ ?_) hx hy hz
  obtain ⟨N, hN⟩ := hfin n
  refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦ ?_
  rw [hN j (Nat.not_lt.mp (by simpa [Finset.mem_range] using hj)), zero_smul]

/-- Theorem 3.10 (finitely supported rows): on any solid Banach lattice `E`, regular non-negative
matrix convergence unconditionally preserves order-inequalities when every row of `A` is finitely
supported. -/
theorem regularMatrixSummabilityMethod_preservesOrderInequalities_of_finSupport
    {A : ℕ → ℕ → ℝ} (hA : IsNonnegRegularInfMatrix A)
    (hfin : ∀ n, ∃ N, ∀ j ≥ N, A n j = 0) :
    (regularMatrixSummabilityMethod (X := E) A hA).PreservesOrderInequalities :=
  SummabilityMethod.PreservesRelaxedLinearOrderInequalities.preservesOrderInequalities
    (regularMatrixSummabilityMethod_preservesRelaxedLinearOrderInequalities_of_finSupport hA hfin)

/-- Theorem 3.10 (norm-bounded target sequence): on any solid Banach lattice `E`, regular
non-negative matrix convergence preserves order-inequalities whenever `(w_seq)` is norm-bounded. -/
theorem regularMatrixSummabilityMethod_preservesOrderInequalities_of_bounded [CompleteSpace E]
    {A : ℕ → ℕ → ℝ} (hA : IsNonnegRegularInfMatrix A)
    {w_seq x_seq y_seq z_seq : ℕ → E} {w x y z : E} {C : ℝ} (hC : 0 < C)
    (hbdd : Bornology.IsBounded (Set.range w_seq))
    (hbound : ∀ j,
      -C • ((x_seq j - x) + (y_seq j - y) + (z_seq j - z)) ≤ w_seq j - w ∧
        w_seq j - w ≤ C • ((x_seq j - x) + (y_seq j - y) + (z_seq j - z)))
    (hx : (regularMatrixSummabilityMethod A hA).ConvergesTo x_seq x)
    (hy : (regularMatrixSummabilityMethod A hA).ConvergesTo y_seq y)
    (hz : (regularMatrixSummabilityMethod A hA).ConvergesTo z_seq z) :
    (regularMatrixSummabilityMethod A hA).ConvergesTo w_seq w :=
  regularMatrixSummabilityMethod_preservesOrderInequalities_of_summable hA hC hbound
    (hA.summable_smul_of_bounded hbdd) hx hy hz

end RegularMatrixOrder

section RegularMatrixKorovkin

private lemma hasSolidNorm_continuousMap_real {K : Type*} [TopologicalSpace K] [CompactSpace K] :
    HasSolidNorm C(K, ℝ) where
  solid {f g} h := by
    rw [ContinuousMap.norm_le f (norm_nonneg g)]
    exact fun x ↦ (h x : |f x| ≤ |g x|).trans (g.norm_coe_le_norm x)

private lemma isOrderedAddMonoid_continuousMap_real {K : Type*} [TopologicalSpace K] :
    IsOrderedAddMonoid C(K, ℝ) where
  add_le_add_left _ _ hfg h x := add_le_add_left (hfg x) (h x)

private noncomputable def matrixPosOp {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : ℕ → ℕ → ℝ) (hA : IsNonnegRegularInfMatrix A)
    (L : ℕ → C(K, ℝ) →ₚ[ℝ] C(K, ℝ)) (n : ℕ)
    (hsum : ∀ g : C(K, ℝ), Summable (fun j ↦ A n j • L j g)) :
    C(K, ℝ) →ₚ[ℝ] C(K, ℝ) where
  toFun g := ∑' j, A n j • L j g
  map_add' g₁ g₂ := by simpa only [map_add, smul_add] using (hsum g₁).tsum_add (hsum g₂)
  map_smul' c g := by
    simpa only [map_smul, smul_comm (A n _), RingHom.id_apply] using (hsum g).tsum_const_smul c
  monotone' g₁ g₂ hg := by
    let _ : HasSolidNorm C(K, ℝ) := hasSolidNorm_continuousMap_real
    let _ : IsOrderedAddMonoid C(K, ℝ) := isOrderedAddMonoid_continuousMap_real
    refine tsum_le_tsum_of_solid (fun j ↦ ContinuousMap.le_def.mpr fun x ↦ ?_) (hsum g₁) (hsum g₂)
    exact mul_le_mul_of_nonneg_left ((L j).monotone hg x) (hA.nonneg n j)

private lemma matrixPosOp_apply {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : ℕ → ℕ → ℝ) (hA : IsNonnegRegularInfMatrix A)
    (L : ℕ → C(K, ℝ) →ₚ[ℝ] C(K, ℝ)) (n : ℕ)
    (hsum : ∀ g : C(K, ℝ), Summable (fun j ↦ A n j • L j g)) (g : C(K, ℝ)) :
    matrixPosOp A hA L n hsum g = ∑' j, A n j • L j g := rfl

private lemma summable_matrix_op_of_finSupport {K : Type*} [TopologicalSpace K]
    {A : ℕ → ℕ → ℝ} (hfin : ∀ n, ∃ N, ∀ j ≥ N, A n j = 0)
    (L : ℕ → C(K, ℝ) →ₚ[ℝ] C(K, ℝ)) (n : ℕ) (g : C(K, ℝ)) :
    Summable (fun j ↦ A n j • L j g) := by
  obtain ⟨N, hN⟩ := hfin n
  refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦ ?_
  rw [hN j (Nat.not_lt.mp (by simpa [Finset.mem_range] using hj)), zero_smul]

private lemma summable_matrix_op_of_bounded_one {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {A : ℕ → ℕ → ℝ} (hA : IsNonnegRegularInfMatrix A)
    (L : ℕ → C(K, ℝ) →ₚ[ℝ] C(K, ℝ))
    (hbdd1 : Bornology.IsBounded (Set.range fun j ↦ L j 1)) (n : ℕ) (g : C(K, ℝ)) :
    Summable (fun j ↦ A n j • L j g) := by
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : C(K, ℝ))).mp hbdd1
  have hB0 : 0 ≤ B := by
    have h0 := hB (mem_range_self 0); rw [Metric.mem_closedBall, dist_zero_right] at h0
    exact (norm_nonneg _).trans h0
  refine Summable.of_norm_bounded ((hA.row_summable n).mul_right (‖g‖ * B)) fun j ↦ ?_
  have hL1 : ‖L j 1‖ ≤ B := by
    have hmem := hB (mem_range_self j); rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  have hLg : ‖L j g‖ ≤ ‖g‖ * B := by
    have hpt : ∀ x : K, |L j g x| ≤ ‖g‖ * ‖L j 1‖ := fun x ↦ by
      have hle : g ≤ ‖g‖ • (1 : C(K, ℝ)) := ContinuousMap.le_def.mpr fun t ↦
        (le_abs_self _).trans ((g.norm_coe_le_norm t).trans (by simp))
      have hge : -(‖g‖ • (1 : C(K, ℝ))) ≤ g := ContinuousMap.le_def.mpr fun t ↦ by
        have habs : -‖g‖ ≤ g t := neg_le_of_abs_le (g.norm_coe_le_norm t); simpa using habs
      have h1x : L j g x ≤ ‖g‖ * L j 1 x := by
        have h : L j g x ≤ L j (‖g‖ • (1 : C(K, ℝ))) x := (L j).monotone hle x
        rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul] at h; exact h
      have h2x : -(‖g‖ * L j 1 x) ≤ L j g x := by
        have h : L j (-(‖g‖ • (1 : C(K, ℝ)))) x ≤ L j g x := (L j).monotone hge x
        rw [map_neg, map_smul, ContinuousMap.neg_apply, ContinuousMap.smul_apply,
          smul_eq_mul] at h
        exact h
      have habs1 : L j 1 x ≤ ‖L j 1‖ := (le_abs_self _).trans ((L j 1).norm_coe_le_norm x)
      exact (abs_le.mpr ⟨h2x, h1x⟩).trans (mul_le_mul_of_nonneg_left habs1 (norm_nonneg g))
    rw [ContinuousMap.norm_le _ (by positivity)]
    exact fun x ↦ (hpt x).trans (mul_le_mul_of_nonneg_left hL1 (norm_nonneg g))
  rw [norm_smul, Real.norm_of_nonneg (hA.nonneg n j)]
  exact mul_le_mul_of_nonneg_left hLg (hA.nonneg n j)

private theorem korovkin_algebraic_regularMatrix_of_summable (A : ℕ → ℕ → ℝ)
    (hA : IsNonnegRegularInfMatrix A)
    (L : ℕ → C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ))
    (hsum : ∀ (g : C(unitInterval, ℝ)) (n : ℕ), Summable (fun j ↦ A n j • L j g)) :
    (∀ f : C(unitInterval, ℝ),
        (regularMatrixSummabilityMethod A hA).ConvergesTo (fun n ↦ L n f) f) ↔
      (regularMatrixSummabilityMethod A hA).ConvergesTo (fun n ↦ L n algTestZero) algTestZero ∧
        (regularMatrixSummabilityMethod A hA).ConvergesTo (fun n ↦ L n algTestOne) algTestOne ∧
        (regularMatrixSummabilityMethod A hA).ConvergesTo (fun n ↦ L n algTestTwo) algTestTwo := by
  refine ⟨fun h ↦ ⟨h _, h _, h _⟩, ?_⟩
  rintro ⟨h0, h1, h2⟩ f
  refine ⟨hsum f, tendsto_iff_norm_sub_tendsto_zero.mpr (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)⟩
  obtain ⟨C, hC, hbound⟩ := norm_apply_sub_le_korovkin_unitInterval f (half_pos hε)
  have hη : 0 < ε / (6 * C) := by positivity
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp h0.2 (ε / (6 * C)) hη
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp h1.2 (ε / (6 * C)) hη
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp h2.2 (ε / (6 * C)) hη
  refine ⟨max N0 (max N1 N2), fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine norm_sub_lt_korovkin_unitInterval (T := matrixPosOp A hA L n (fun g ↦ hsum g n)) f hC
    (hbound (matrixPosOp A hA L n (fun g ↦ hsum g n))) ?_ ?_ ?_
  · rw [matrixPosOp_apply]; simpa [dist_eq_norm] using hN0 n (le_of_max_le_left hn)
  · rw [matrixPosOp_apply]
    simpa [dist_eq_norm] using hN1 n (le_of_max_le_left (le_of_max_le_right hn))
  · rw [matrixPosOp_apply]
    simpa [dist_eq_norm] using hN2 n (le_of_max_le_right (le_of_max_le_right hn))

private theorem korovkin_periodic_regularMatrix_of_summable (A : ℕ → ℕ → ℝ)
    (hA : IsNonnegRegularInfMatrix A)
    (L : ℕ → C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] C(AddCircle (2 * Real.pi), ℝ))
    (hsum : ∀ (g : C(AddCircle (2 * Real.pi), ℝ)) (n : ℕ), Summable (fun j ↦ A n j • L j g)) :
    (∀ f : C(AddCircle (2 * Real.pi), ℝ),
        (regularMatrixSummabilityMethod A hA).ConvergesTo (fun n ↦ L n f) f) ↔
      (regularMatrixSummabilityMethod A hA).ConvergesTo (fun n ↦ L n 1) 1 ∧
        (regularMatrixSummabilityMethod A hA).ConvergesTo (fun n ↦ L n periodicSin) periodicSin ∧
        (regularMatrixSummabilityMethod A hA).ConvergesTo
          (fun n ↦ L n periodicCos) periodicCos := by
  refine ⟨fun h ↦ ⟨h _, h _, h _⟩, ?_⟩
  rintro ⟨h1, hsin, hcos⟩ f
  refine ⟨hsum f, tendsto_iff_norm_sub_tendsto_zero.mpr (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)⟩
  obtain ⟨C, hC, hbound⟩ := norm_apply_sub_le_korovkin_periodic f (half_pos hε)
  have hη : 0 < ε / (6 * C) := by positivity
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp h1.2 (ε / (6 * C)) hη
  obtain ⟨Ncos, hNcos⟩ := Metric.tendsto_atTop.mp hcos.2 (ε / (6 * C)) hη
  obtain ⟨Nsin, hNsin⟩ := Metric.tendsto_atTop.mp hsin.2 (ε / (6 * C)) hη
  refine ⟨max N1 (max Ncos Nsin), fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine norm_sub_lt_korovkin_periodic (T := matrixPosOp A hA L n (fun g ↦ hsum g n)) f hC
    (hbound (matrixPosOp A hA L n (fun g ↦ hsum g n))) ?_ ?_ ?_
  · rw [matrixPosOp_apply]; simpa [dist_eq_norm] using hN1 n (le_of_max_le_left hn)
  · rw [matrixPosOp_apply]
    simpa [dist_eq_norm] using hNcos n (le_of_max_le_left (le_of_max_le_right hn))
  · rw [matrixPosOp_apply]
    simpa [dist_eq_norm] using hNsin n (le_of_max_le_right (le_of_max_le_right hn))

/-- Corollary 3.11 (algebraic Korovkin theorem on `C([0, 1], ℝ)` for regular non-negative
matrices with finitely supported rows). -/
theorem korovkin_algebraic_regularMatrix_of_finSupport (A : ℕ → ℕ → ℝ)
    (hA : IsNonnegRegularInfMatrix A) (hfin : ∀ n, ∃ N, ∀ j ≥ N, A n j = 0)
    (L : ℕ → C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ)) :
    (∀ f : C(unitInterval, ℝ),
        (regularMatrixSummabilityMethod A hA).ConvergesTo (fun n ↦ L n f) f) ↔
      (regularMatrixSummabilityMethod A hA).ConvergesTo (fun n ↦ L n algTestZero) algTestZero ∧
        (regularMatrixSummabilityMethod A hA).ConvergesTo (fun n ↦ L n algTestOne) algTestOne ∧
        (regularMatrixSummabilityMethod A hA).ConvergesTo (fun n ↦ L n algTestTwo) algTestTwo :=
  korovkin_algebraic_regularMatrix_of_summable A hA L
    fun g n ↦ summable_matrix_op_of_finSupport hfin L n g

/-- Corollary 3.11 (periodic Korovkin theorem on `C(AddCircle (2 * Real.pi), ℝ)` for regular
non-negative matrices with finitely supported rows). -/
theorem korovkin_periodic_regularMatrix_of_finSupport (A : ℕ → ℕ → ℝ)
    (hA : IsNonnegRegularInfMatrix A) (hfin : ∀ n, ∃ N, ∀ j ≥ N, A n j = 0)
    (L : ℕ → C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] C(AddCircle (2 * Real.pi), ℝ)) :
    (∀ f : C(AddCircle (2 * Real.pi), ℝ),
        (regularMatrixSummabilityMethod A hA).ConvergesTo (fun n ↦ L n f) f) ↔
      (regularMatrixSummabilityMethod A hA).ConvergesTo (fun n ↦ L n 1) 1 ∧
        (regularMatrixSummabilityMethod A hA).ConvergesTo (fun n ↦ L n periodicSin) periodicSin ∧
        (regularMatrixSummabilityMethod A hA).ConvergesTo
          (fun n ↦ L n periodicCos) periodicCos :=
  korovkin_periodic_regularMatrix_of_summable A hA L
    fun g n ↦ summable_matrix_op_of_finSupport hfin L n g

/-- Corollary 3.11 (algebraic Korovkin theorem on `C([0, 1], ℝ)` for any regular non-negative
infinite matrix `A` when `(L_n 1)` is norm-bounded). -/
theorem korovkin_algebraic_regularMatrix_of_bounded (A : ℕ → ℕ → ℝ)
    (hA : IsNonnegRegularInfMatrix A)
    (L : ℕ → C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ))
    (hbdd1 : Bornology.IsBounded (Set.range fun n ↦ L n 1)) :
    (∀ f : C(unitInterval, ℝ),
        (regularMatrixSummabilityMethod A hA).ConvergesTo (fun n ↦ L n f) f) ↔
      (regularMatrixSummabilityMethod A hA).ConvergesTo (fun n ↦ L n algTestZero) algTestZero ∧
        (regularMatrixSummabilityMethod A hA).ConvergesTo (fun n ↦ L n algTestOne) algTestOne ∧
        (regularMatrixSummabilityMethod A hA).ConvergesTo (fun n ↦ L n algTestTwo) algTestTwo :=
  korovkin_algebraic_regularMatrix_of_summable A hA L
    fun g n ↦ summable_matrix_op_of_bounded_one hA L hbdd1 n g

/-- Corollary 3.11 (periodic Korovkin theorem on `C(AddCircle (2 * Real.pi), ℝ)` for any regular
non-negative infinite matrix `A` when `(L_n 1)` is norm-bounded). -/
theorem korovkin_periodic_regularMatrix_of_bounded (A : ℕ → ℕ → ℝ)
    (hA : IsNonnegRegularInfMatrix A)
    (L : ℕ → C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] C(AddCircle (2 * Real.pi), ℝ))
    (hbdd1 : Bornology.IsBounded (Set.range fun n ↦ L n 1)) :
    (∀ f : C(AddCircle (2 * Real.pi), ℝ),
        (regularMatrixSummabilityMethod A hA).ConvergesTo (fun n ↦ L n f) f) ↔
      (regularMatrixSummabilityMethod A hA).ConvergesTo (fun n ↦ L n 1) 1 ∧
        (regularMatrixSummabilityMethod A hA).ConvergesTo (fun n ↦ L n periodicSin) periodicSin ∧
        (regularMatrixSummabilityMethod A hA).ConvergesTo
          (fun n ↦ L n periodicCos) periodicCos :=
  korovkin_periodic_regularMatrix_of_summable A hA L
    fun g n ↦ summable_matrix_op_of_bounded_one hA L hbdd1 n g

end RegularMatrixKorovkin

end RegularMatrixMethods

end Papers.arxiv_2307_02515
