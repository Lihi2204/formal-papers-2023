module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "A Block Coordinate Descent
   Method for Nonsmooth Composite Optimization under Orthogonality Constraints",
   arXiv:2304.03641v4, https://arxiv.org/abs/2304.03641. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Papers.arxiv_2304_03641.CompositeModel

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Row-Separable Subdifferential Calculus, Regularity, and Stiefel Critical Points

This module formalizes row-wise separable Fréchet and limiting subdifferential calculus,
smooth-plus-nonsmooth sum rules for `compositeObj`, subdifferential regularity of the
$\ell_0$, $\ell_1$, and $\mathcal{I}_{\ge 0}$ penalties (Section 1, Section 1.1, and Appendix G.1),
and Section 3 Definition 3.3 (Riemannian limiting subdifferential and critical points on
$\mathrm{St}(n, r)$) from Ganzhao Yuan, *"A Block Coordinate Descent Method for Nonsmooth Composite
Optimization under Orthogonality Constraints"* (`arXiv:2304.03641v4`).

## Main declarations

* `rowInnerFrechetSubdiff`, `rowInnerLimitingSubdiff`,
  `mem_innerFrechetSubdiff_rowSepPenalty_iff`, `mem_innerLimitingSubdiff_rowSepPenalty_iff`:
  exact row-by-row characterizations of the Euclidean Fréchet and limiting subdifferentials of
  `rowSepPenalty hRow`.
* `mem_innerFrechetSubdiff_compositeObj_iff`, `mem_innerLimitingSubdiff_compositeObj_iff`:
  smooth-plus-nonsmooth Fréchet and limiting subdifferential sum rules for `compositeObj f hRow`.
* `innerLimitingSubdiff_rowSepPenalty_eq_frechet`,
  `rowInnerLimitingSubdiff_l0RowPenalty_subset_frechet`,
  `rowInnerLimitingSubdiff_l1RowPenalty_subset_frechet`,
  `rowInnerLimitingSubdiff_nonnegRowIndicator_subset_frechet`: subdifferential regularity
  ($\partial h = \widehat{\partial} h$) for $\ell_0$, $\ell_1$, and $\mathcal{I}_{\ge 0}$ penalties.
* `riemSubdiff`, `IsCriticalPoint`, `isCriticalPoint_iff_mem_innerLimitingSubdiff_add_normal`,
  `isCriticalPoint_iff_stiefelTangentProj_eq_zero`, `isCriticalPoint_iff_exists_symm_mul`:
  Riemannian limiting subdifferential $\partial_{\mathcal{M}} \Phi(X)$, critical point condition
  (Section 3, Definition 3.3), and normal-cone / tangent-projection / symmetric-multiplier
  characterizations.

## Source correspondence

Corresponds to `iclr2026_conference.tex` (`arXiv:2304.03641v4`),
Section 3 (`L636–646`) and Appendix A.2–A.3 (`L1508–1510`, `L1693`):
* Definition 3.3 (`\label{lemma:c:and:local:point}`, `L640–646`) -> `riemSubdiff`,
  `IsCriticalPoint`, `isCriticalPoint_iff_mem_innerLimitingSubdiff_add_normal`,
  `isCriticalPoint_iff_stiefelTangentProj_eq_zero`, `isCriticalPoint_iff_exists_symm_mul`.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

namespace Papers.arxiv_2304_03641

attribute [local instance] Matrix.frobeniusInnerProductSpace

/-! ### 1. Row-Separable Subdifferential Calculus and Regularity -/

section SubdifferentialCalculus

private lemma finset_sum_ereal_ne_bot {ι : Type*} (s : Finset ι) {g : ι → EReal}
    (hg : ∀ i ∈ s, g i ≠ ⊥) : (∑ i ∈ s, g i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hg a (Finset.mem_insert_self a s), ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)⟩

private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma toReal_finset_sum_ereal {ι : Type*} (s : Finset ι) {g : ι → EReal}
    (hg : ∀ i ∈ s, g i ≠ ⊥ ∧ g i ≠ ⊤) :
    (∑ i ∈ s, g i).toReal = ∑ i ∈ s, (g i).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha' := hg a (Finset.mem_insert_self a s)
    have hs' : ∀ b ∈ s, g b ≠ ⊥ ∧ g b ≠ ⊤ := fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
    have hsum_bot : (∑ b ∈ s, g b) ≠ ⊥ := finset_sum_ereal_ne_bot s fun b hb ↦ (hs' b hb).1
    have hsum_top : (∑ b ∈ s, g b) ≠ ⊤ := by
      have hcoe : ((∑ b ∈ s, (g b).toReal : ℝ) : EReal) = ∑ b ∈ s, g b := by
        rw [coe_finset_sum_ereal]
        exact Finset.sum_congr rfl fun b hb ↦ EReal.coe_toReal (hs' b hb).2 (hs' b hb).1
      rw [← hcoe]
      exact EReal.coe_ne_top _
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      EReal.toReal_add ha'.2 ha'.1 hsum_top hsum_bot, ih hs']

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 (g i))) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) Filter.atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma matrix_inner_eq_sum_row_inner {m r : ℕ} (A B : Matrix (Fin m) (Fin r) ℝ) :
    ⟪A, B⟫_ℝ = ∑ i : Fin m, ⟪WithLp.toLp 2 (A i), WithLp.toLp 2 (B i)⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

private lemma matrix_norm_sq_eq_sum_row_norm_sq {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ‖WithLp.toLp 2 (A i)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, matrix_inner_eq_sum_row_inner]
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq _

private lemma norm_row_le_matrix_norm {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) (i : Fin m) :
    ‖WithLp.toLp 2 (A i)‖ ≤ ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [matrix_norm_sq_eq_sum_row_norm_sq]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖WithLp.toLp 2 (A j)‖)) (Finset.mem_univ i)

private lemma sum_row_norm_le_sqrt_mul_matrix_norm {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) :
    ∑ i : Fin m, ‖WithLp.toLp 2 (A i)‖ ≤ Real.sqrt m * ‖A‖ := by
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), matrix_norm_sq_eq_sum_row_norm_sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖WithLp.toLp 2 (A i)‖)
  simpa using hcs

private lemma continuous_matrix_row {m r : ℕ} (i : Fin m) :
    Continuous (fun A : Matrix (Fin m) (Fin r) ℝ ↦ WithLp.toLp 2 (A i)) := by
  have h1 : Continuous (fun A : Matrix (Fin m) (Fin r) ℝ ↦ A i) :=
    continuous_pi fun j ↦ Continuous.matrix_elem continuous_id i j
  exact (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toContinuousLinearEquiv.continuous.comp h1

/-- Row-space Euclidean Fréchet subdifferential of `hRow : (Fin r → ℝ) → EReal` at
`z : Fin r → ℝ`. -/
def rowInnerFrechetSubdiff {r : ℕ} (hRow : (Fin r → ℝ) → EReal) (z : Fin r → ℝ) :
    Set (Fin r → ℝ) :=
  {g | WithLp.toLp 2 g ∈
    VariationalAnalysis.innerFrechetSubdiff
      (fun u : EuclideanSpace ℝ (Fin r) ↦ hRow (WithLp.ofLp u)) (WithLp.toLp 2 z)}

theorem rowInnerFrechetSubdiff_def {r : ℕ} (hRow : (Fin r → ℝ) → EReal) (z : Fin r → ℝ) :
    rowInnerFrechetSubdiff hRow z =
      {g | WithLp.toLp 2 g ∈
        VariationalAnalysis.innerFrechetSubdiff
          (fun u : EuclideanSpace ℝ (Fin r) ↦ hRow (WithLp.ofLp u)) (WithLp.toLp 2 z)} := by
  unfold rowInnerFrechetSubdiff; rfl

@[simp]
theorem mem_rowInnerFrechetSubdiff_iff {r : ℕ} {hRow : (Fin r → ℝ) → EReal}
    {z g : Fin r → ℝ} :
    g ∈ rowInnerFrechetSubdiff hRow z ↔
      WithLp.toLp 2 g ∈
        VariationalAnalysis.innerFrechetSubdiff
          (fun u : EuclideanSpace ℝ (Fin r) ↦ hRow (WithLp.ofLp u)) (WithLp.toLp 2 z) := by
  unfold rowInnerFrechetSubdiff; rfl

/-- Row-space Euclidean limiting subdifferential of `hRow : (Fin r → ℝ) → EReal` at
`z : Fin r → ℝ`. -/
def rowInnerLimitingSubdiff {r : ℕ} (hRow : (Fin r → ℝ) → EReal) (z : Fin r → ℝ) :
    Set (Fin r → ℝ) :=
  {g | WithLp.toLp 2 g ∈
    VariationalAnalysis.innerLimitingSubdiff
      (fun u : EuclideanSpace ℝ (Fin r) ↦ hRow (WithLp.ofLp u)) (WithLp.toLp 2 z)}

theorem rowInnerLimitingSubdiff_def {r : ℕ} (hRow : (Fin r → ℝ) → EReal) (z : Fin r → ℝ) :
    rowInnerLimitingSubdiff hRow z =
      {g | WithLp.toLp 2 g ∈
        VariationalAnalysis.innerLimitingSubdiff
          (fun u : EuclideanSpace ℝ (Fin r) ↦ hRow (WithLp.ofLp u)) (WithLp.toLp 2 z)} := by
  unfold rowInnerLimitingSubdiff; rfl

@[simp]
theorem mem_rowInnerLimitingSubdiff_iff {r : ℕ} {hRow : (Fin r → ℝ) → EReal}
    {z g : Fin r → ℝ} :
    g ∈ rowInnerLimitingSubdiff hRow z ↔
      WithLp.toLp 2 g ∈
        VariationalAnalysis.innerLimitingSubdiff
          (fun u : EuclideanSpace ℝ (Fin r) ↦ hRow (WithLp.ofLp u)) (WithLp.toLp 2 z) := by
  unfold rowInnerLimitingSubdiff; rfl

/-- Separable row-by-row characterization of the Euclidean Fréchet subdifferential of
`rowSepPenalty hRow` (`∀ v, hRow v ≠ ⊥`). -/
theorem mem_innerFrechetSubdiff_rowSepPenalty_iff {m r : ℕ}
    {hRow : (Fin r → ℝ) → EReal} (hbot : ∀ v, hRow v ≠ ⊥)
    {X G : Matrix (Fin m) (Fin r) ℝ} :
    G ∈ VariationalAnalysis.innerFrechetSubdiff (rowSepPenalty hRow) X ↔
      ∀ i : Fin m, G i ∈ rowInnerFrechetSubdiff hRow (X i) := by
  classical
  refine ⟨fun hG i ↦ ?_, fun hG ↦ ?_⟩
  · rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos] at hG
    obtain ⟨hsum_bot, hsum_top, hpos⟩ := hG
    have hi_top : hRow (X i) ≠ ⊤ := by
      intro htop
      apply hsum_top
      rw [rowSepPenalty_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), htop,
        EReal.top_add_of_ne_bot]
      exact finset_sum_ereal_ne_bot _ fun j _ ↦ hbot _
    rw [mem_rowInnerFrechetSubdiff_iff,
      VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
    refine ⟨hbot (X i), hi_top, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := hpos ε hε
    refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
    let Y : Matrix (Fin m) (Fin r) ℝ := Matrix.of (Function.update (fun j ↦ X j) i y.ofLp)
    have hdiff_norm : ‖Y - X‖ = ‖y - WithLp.toLp 2 (X i)‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [matrix_norm_sq_eq_sum_row_norm_sq,
        Finset.sum_eq_single i
          (fun j _ hj ↦ by
            have hrow : WithLp.toLp 2 ((Y - X) j) = 0 := by
              ext l; simp [Y, hj]
            simp [hrow])
          (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
      have hrow : WithLp.toLp 2 ((Y - X) i) = y - WithLp.toLp 2 (X i) := by
        ext l; simp [Y]
      rw [hrow]
    have hY_lt : ‖Y - X‖ < δ := by rwa [hdiff_norm]
    have hstep := hδ Y hY_lt
    have hinner_eq : ⟪G, Y - X⟫_ℝ = ⟪WithLp.toLp 2 (G i), y - WithLp.toLp 2 (X i)⟫_ℝ := by
      rw [matrix_inner_eq_sum_row_inner,
        Finset.sum_eq_single i
          (fun j _ hj ↦ by
            have hrow : WithLp.toLp 2 ((Y - X) j) = 0 := by
              ext l; simp [Y, hj]
            simp [hrow])
          (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
      have hrow : WithLp.toLp 2 ((Y - X) i) = y - WithLp.toLp 2 (X i) := by
        ext l; simp [Y]
      rw [hrow]
    have hsum_rest_bot : (∑ j ∈ Finset.univ.erase i, hRow (X j)) ≠ ⊥ :=
      finset_sum_ereal_ne_bot _ fun j _ ↦ hbot _
    have hsum_rest_top : (∑ j ∈ Finset.univ.erase i, hRow (X j)) ≠ ⊤ := by
      intro htop
      apply hsum_top
      rw [rowSepPenalty_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), htop,
        EReal.add_top_of_ne_bot (hbot _)]
    have hsum_x : (rowSepPenalty hRow X).toReal =
        (hRow (X i)).toReal + (∑ j ∈ Finset.univ.erase i, hRow (X j)).toReal := by
      rw [rowSepPenalty_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        EReal.toReal_add hi_top (hbot _) hsum_rest_top hsum_rest_bot]
    have hsum_y : rowSepPenalty hRow Y =
        hRow y.ofLp + ∑ j ∈ Finset.univ.erase i, hRow (X j) := by
      rw [rowSepPenalty_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · congr 1; ext l; simp [Y]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        congr 1
        ext l
        simp [Y, hji]
    rw [hinner_eq, hdiff_norm, hsum_x, hsum_y,
      ← EReal.coe_toReal hsum_rest_top hsum_rest_bot] at hstep
    have hsplit_coe :
        (((hRow (X i)).toReal + (↑(∑ j ∈ Finset.univ.erase i, hRow (X j)).toReal : EReal).toReal +
          ⟪WithLp.toLp 2 (G i), y - WithLp.toLp 2 (X i)⟫_ℝ -
          ε * ‖y - WithLp.toLp 2 (X i)‖ : ℝ) : EReal) =
        (((hRow (X i)).toReal + ⟪WithLp.toLp 2 (G i), y - WithLp.toLp 2 (X i)⟫_ℝ -
          ε * ‖y - WithLp.toLp 2 (X i)‖ : ℝ) : EReal) +
        ((∑ j ∈ Finset.univ.erase i, hRow (X j)).toReal : EReal) := by
      rw [EReal.toReal_coe, ← EReal.coe_add]
      congr 1
      ring
    rw [hsplit_coe] at hstep
    cases hval : hRow y.ofLp with
    | bot => exact (hbot y.ofLp hval).elim
    | top => exact le_top
    | coe r =>
      rw [hval, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
      rw [EReal.coe_le_coe_iff]
      linarith
  · rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
    have hG' : ∀ i : Fin m, WithLp.toLp 2 (G i) ∈ VariationalAnalysis.innerFrechetSubdiff
        (fun u : EuclideanSpace ℝ (Fin r) ↦ hRow (WithLp.ofLp u)) (WithLp.toLp 2 (X i)) :=
      fun i ↦ (mem_rowInnerFrechetSubdiff_iff).mp (hG i)
    have hrow_fin : ∀ i : Fin m, hRow (X i) ≠ ⊥ ∧ hRow (X i) ≠ ⊤ := fun i ↦ by
      have hi := VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mp (hG' i)
      exact ⟨hi.1, hi.2.1⟩
    have hsum_bot : rowSepPenalty hRow X ≠ ⊥ := rowSepPenalty_ne_bot hbot X
    have hsum_top : rowSepPenalty hRow X ≠ ⊤ := by
      have hcoe : ((∑ i : Fin m, (hRow (X i)).toReal : ℝ) : EReal) = rowSepPenalty hRow X := by
        rw [rowSepPenalty_def, coe_finset_sum_ereal]
        exact Finset.sum_congr rfl fun i _ ↦ EReal.coe_toReal (hrow_fin i).2 (hrow_fin i).1
      rw [← hcoe]
      exact EReal.coe_ne_top _
    refine ⟨hsum_bot, hsum_top, fun ε hε ↦ ?_⟩
    set ε' : ℝ := ε / (Real.sqrt m + 1)
    have hε'_pos : 0 < ε' := by positivity
    have hδ_ex : ∀ i : Fin m, ∃ δ > (0 : ℝ), ∀ y : EuclideanSpace ℝ (Fin r),
        ‖y - WithLp.toLp 2 (X i)‖ < δ →
          (((hRow (X i)).toReal + ⟪WithLp.toLp 2 (G i), y - WithLp.toLp 2 (X i)⟫_ℝ -
            ε' * ‖y - WithLp.toLp 2 (X i)‖ : ℝ) : EReal) ≤ hRow y.ofLp :=
      fun i ↦ (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mp (hG' i)).2.2 ε' hε'_pos
    choose δi hδi_pos hδi using hδ_ex
    have hpos_all : ∃ δ > (0 : ℝ), ∀ i : Fin m, δ ≤ δi i := by
      by_cases hm0 : m = 0
      · subst hm0; exact ⟨1, one_pos, fun i ↦ i.elim0⟩
      · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
        refine ⟨Finset.univ.inf' hne δi, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hδi_pos i,
          fun i ↦ Finset.inf'_le δi (Finset.mem_univ i)⟩
    obtain ⟨δ, hδ_pos, hδ_le⟩ := hpos_all
    refine ⟨δ, hδ_pos, fun Y hY ↦ ?_⟩
    have hrow_step : ∀ i : Fin m,
        (((hRow (X i)).toReal + ⟪WithLp.toLp 2 (G i), WithLp.toLp 2 ((Y - X) i)⟫_ℝ -
          ε' * ‖WithLp.toLp 2 ((Y - X) i)‖ : ℝ) : EReal) ≤ hRow (Y i) := fun i ↦ by
      have hdiff_i : WithLp.toLp 2 (Y i) - WithLp.toLp 2 (X i) = WithLp.toLp 2 ((Y - X) i) := by
        ext l; rfl
      have hlt_i : ‖WithLp.toLp 2 (Y i) - WithLp.toLp 2 (X i)‖ < δi i := by
        rw [hdiff_i]
        exact (norm_row_le_matrix_norm (Y - X) i).trans_lt (hY.trans_le (hδ_le i))
      simpa only [hdiff_i] using hδi i (WithLp.toLp 2 (Y i)) hlt_i
    have hsum_le :
        (∑ i : Fin m, (((hRow (X i)).toReal +
          ⟪WithLp.toLp 2 (G i), WithLp.toLp 2 ((Y - X) i)⟫_ℝ -
          ε' * ‖WithLp.toLp 2 ((Y - X) i)‖ : ℝ) : EReal)) ≤ rowSepPenalty hRow Y := by
      rw [rowSepPenalty_def]
      exact Finset.sum_le_sum fun i _ ↦ hrow_step i
    rw [← coe_finset_sum_ereal] at hsum_le
    refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hsum_le
    have htoReal : (rowSepPenalty hRow X).toReal = ∑ i : Fin m, (hRow (X i)).toReal := by
      rw [rowSepPenalty_def]
      exact toReal_finset_sum_ereal Finset.univ fun i _ ↦ hrow_fin i
    have hinner_sum : ⟪G, Y - X⟫_ℝ =
        ∑ i : Fin m, ⟪WithLp.toLp 2 (G i), WithLp.toLp 2 ((Y - X) i)⟫_ℝ :=
      matrix_inner_eq_sum_row_inner G (Y - X)
    have hsum_alg : (∑ i : Fin m, ((hRow (X i)).toReal +
        ⟪WithLp.toLp 2 (G i), WithLp.toLp 2 ((Y - X) i)⟫_ℝ -
        ε' * ‖WithLp.toLp 2 ((Y - X) i)‖)) =
        (∑ i : Fin m, (hRow (X i)).toReal) +
          (∑ i : Fin m, ⟪WithLp.toLp 2 (G i), WithLp.toLp 2 ((Y - X) i)⟫_ℝ) -
          ε' * ∑ i : Fin m, ‖WithLp.toLp 2 ((Y - X) i)‖ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [htoReal, hinner_sum, hsum_alg]
    have hnorm_sum := sum_row_norm_le_sqrt_mul_matrix_norm (Y - X)
    have hε'_bound : ε' * ∑ i : Fin m, ‖WithLp.toLp 2 ((Y - X) i)‖ ≤ ε * ‖Y - X‖ := by
      calc ε' * ∑ i : Fin m, ‖WithLp.toLp 2 ((Y - X) i)‖
          ≤ ε' * (Real.sqrt m * ‖Y - X‖) :=
            mul_le_mul_of_nonneg_left hnorm_sum hε'_pos.le
        _ ≤ ε * ‖Y - X‖ := by
            have hle1 : ε' * Real.sqrt m ≤ ε := by
              dsimp only [ε']
              rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
              linarith [Real.sqrt_nonneg m]
            nlinarith [norm_nonneg (Y - X)]
    linarith

/-- Separable row-by-row characterization of the Euclidean limiting subdifferential of
`rowSepPenalty hRow` when `hRow` is lower semicontinuous and never takes `⊥`. -/
theorem mem_innerLimitingSubdiff_rowSepPenalty_iff {m r : ℕ}
    {hRow : (Fin r → ℝ) → EReal} (hlsc : LowerSemicontinuous hRow) (hbot : ∀ v, hRow v ≠ ⊥)
    {X G : Matrix (Fin m) (Fin r) ℝ} :
    G ∈ VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) X ↔
      ∀ i : Fin m, G i ∈ rowInnerLimitingSubdiff hRow (X i) := by
  classical
  refine ⟨fun hG i ↦ ?_, fun hG ↦ ?_⟩
  · rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq] at hG
    obtain ⟨hsum_bot, hsum_top, U, D, hDfrech, hUtend, hval_tend, hDtend⟩ := hG
    have hi_top : hRow (X i) ≠ ⊤ := by
      intro htop
      apply hsum_top
      rw [rowSepPenalty_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), htop,
        EReal.top_add_of_ne_bot]
      exact finset_sum_ereal_ne_bot _ fun j _ ↦ hbot _
    have hDrow : ∀ k : ℕ, D k i ∈ rowInnerFrechetSubdiff hRow (U k i) := fun k ↦
      (mem_innerFrechetSubdiff_rowSepPenalty_iff hbot).mp (hDfrech k) i
    have hUrow : Filter.Tendsto (fun k ↦ WithLp.toLp 2 (U k i)) Filter.atTop
        (𝓝 (WithLp.toLp 2 (X i))) :=
      (continuous_matrix_row i).continuousAt.tendsto.comp hUtend
    have hDrow_tend : Filter.Tendsto (fun k ↦ WithLp.toLp 2 (D k i)) Filter.atTop
        (𝓝 (WithLp.toLp 2 (G i))) :=
      (continuous_matrix_row i).continuousAt.tendsto.comp hDtend
    have hrow_val_tend : Filter.Tendsto (fun k ↦ (hRow (U k i)).toReal) Filter.atTop
        (𝓝 (hRow (X i)).toReal) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hlsc_each : ∀ j : Fin m, ∀ᶠ k in Filter.atTop,
          (((hRow (X j)).toReal - ε / (m + 2 : ℝ) : ℝ) : EReal) < hRow (U k j) := fun j ↦ by
        have hj_top : hRow (X j) ≠ ⊤ := by
          intro htop
          apply hsum_top
          rw [rowSepPenalty_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), htop,
            EReal.top_add_of_ne_bot]
          exact finset_sum_ereal_ne_bot _ fun l _ ↦ hbot _
        have hlt : (((hRow (X j)).toReal - ε / (m + 2 : ℝ) : ℝ) : EReal) < hRow (X j) := by
          conv_rhs => rw [← EReal.coe_toReal hj_top (hbot _)]
          rw [EReal.coe_lt_coe_iff]
          have : 0 < ε / (m + 2 : ℝ) := by positivity
          linarith
        have hj_tend : Filter.Tendsto (fun k ↦ U k j) Filter.atTop (𝓝 (X j)) := by
          have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin r) ↦ w.ofLp) :=
            (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).toContinuousLinearEquiv.continuous
          exact hcont.continuousAt.tendsto.comp
            ((continuous_matrix_row j).continuousAt.tendsto.comp hUtend)
        exact hj_tend.eventually (hlsc _ _ hlt)
      have hall_lsc : ∀ᶠ k in Filter.atTop,
          ∀ j : Fin m, (((hRow (X j)).toReal - ε / (m + 2 : ℝ) : ℝ) : EReal) < hRow (U k j) :=
        Filter.eventually_all.mpr hlsc_each
      have hsum_close : ∀ᶠ k in Filter.atTop,
          dist (rowSepPenalty hRow (U k)).toReal (rowSepPenalty hRow X).toReal <
            ε / (m + 2 : ℝ) :=
        Metric.tendsto_nhds.mp hval_tend (ε / (m + 2 : ℝ)) (by positivity)
      have hfin_ev : ∀ᶠ k in Filter.atTop,
          ∀ j : Fin m, hRow (U k j) ≠ ⊥ ∧ hRow (U k j) ≠ ⊤ := by
        filter_upwards [Filter.Eventually.of_forall fun k ↦
          (VariationalAnalysis.mem_innerFrechetSubdiff_iff.mp (hDfrech k)).2.1] with k hktop j
        refine ⟨hbot _, fun htop ↦ hktop ?_⟩
        rw [rowSepPenalty_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), htop,
          EReal.top_add_of_ne_bot]
        exact finset_sum_ereal_ne_bot _ fun l _ ↦ hbot _
      filter_upwards [hall_lsc, hsum_close, hfin_ev] with k hlow hsum hfin
      have hlow_real : ∀ j : Fin m,
          (hRow (X j)).toReal - ε / (m + 2 : ℝ) ≤ (hRow (U k j)).toReal := fun j ↦ by
        have hj := hlow j
        conv_rhs at hj => rw [← EReal.coe_toReal (hfin j).2 (hfin j).1]
        exact (EReal.coe_lt_coe_iff.mp hj).le
      have hsum_U_real : (rowSepPenalty hRow (U k)).toReal =
          ∑ j : Fin m, (hRow (U k j)).toReal := by
        rw [rowSepPenalty_def]
        exact toReal_finset_sum_ereal Finset.univ fun j _ ↦ hfin j
      have hsum_X_real : (rowSepPenalty hRow X).toReal = ∑ j : Fin m, (hRow (X j)).toReal := by
        rw [rowSepPenalty_def]
        exact toReal_finset_sum_ereal Finset.univ fun j _ ↦ ⟨hbot _, fun htop ↦ hsum_top (by
          rw [rowSepPenalty_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), htop,
            EReal.top_add_of_ne_bot]
          exact finset_sum_ereal_ne_bot _ fun l _ ↦ hbot _)⟩
      rw [Real.dist_eq, hsum_U_real, hsum_X_real, ← Finset.sum_sub_distrib] at hsum
      have hrest : -((m : ℝ) * (ε / (m + 2 : ℝ))) ≤
          ∑ j ∈ Finset.univ.erase i, ((hRow (U k j)).toReal - (hRow (X j)).toReal) := by
        have h1 : -((Finset.univ.erase i).card : ℝ) * (ε / (m + 2 : ℝ)) ≤
            ∑ j ∈ Finset.univ.erase i, ((hRow (U k j)).toReal - (hRow (X j)).toReal) := by
          calc -((Finset.univ.erase i).card : ℝ) * (ε / (m + 2 : ℝ))
              = ∑ _j ∈ Finset.univ.erase i, -(ε / (m + 2 : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ ∑ j ∈ Finset.univ.erase i, ((hRow (U k j)).toReal - (hRow (X j)).toReal) :=
                  Finset.sum_le_sum fun j _ ↦ by linarith [hlow_real j]
        have hcard_le : ((Finset.univ.erase i).card : ℝ) ≤ m := by
          exact_mod_cast (Finset.card_erase_le.trans (by simp))
        have hδ_pos : 0 < ε / (m + 2 : ℝ) := by positivity
        nlinarith
      have hsplit : ∑ j : Fin m, ((hRow (U k j)).toReal - (hRow (X j)).toReal) =
          ((hRow (U k i)).toReal - (hRow (X i)).toReal) +
            ∑ j ∈ Finset.univ.erase i, ((hRow (U k j)).toReal - (hRow (X j)).toReal) :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
      have habs := abs_lt.mp hsum
      have habs2 : ((hRow (U k i)).toReal - (hRow (X i)).toReal) +
          ∑ j ∈ Finset.univ.erase i, ((hRow (U k j)).toReal - (hRow (X j)).toReal) <
          ε / (m + 2 : ℝ) := by
        linarith [habs.2, hsplit]
      have hlow_i := hlow_real i
      have hδ_lt : ε / (m + 2 : ℝ) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hm1_lt : (m + 1 : ℝ) * (ε / (m + 2 : ℝ)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hexp : (m + 1 : ℝ) * (ε / (m + 2 : ℝ)) =
          (m : ℝ) * (ε / (m + 2 : ℝ)) + ε / (m + 2 : ℝ) := by ring
      rw [Real.dist_eq, abs_lt]
      refine ⟨by linarith, by linarith⟩
    rw [mem_rowInnerLimitingSubdiff_iff,
      VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq]
    exact ⟨hbot _, hi_top, fun k ↦ WithLp.toLp 2 (U k i), fun k ↦ WithLp.toLp 2 (D k i),
      fun k ↦ (mem_rowInnerFrechetSubdiff_iff).mp (hDrow k), hUrow, hrow_val_tend, hDrow_tend⟩
  · have hG' : ∀ i : Fin m, WithLp.toLp 2 (G i) ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun w : EuclideanSpace ℝ (Fin r) ↦ hRow w.ofLp) (WithLp.toLp 2 (X i)) :=
      fun i ↦ (mem_rowInnerLimitingSubdiff_iff).mp (hG i)
    have hrow_seq : ∀ i : Fin m, hRow (X i) ≠ ⊥ ∧ hRow (X i) ≠ ⊤ ∧
        ∃ (u d : ℕ → EuclideanSpace ℝ (Fin r)),
          (∀ k, d k ∈ VariationalAnalysis.innerFrechetSubdiff
            (fun w : EuclideanSpace ℝ (Fin r) ↦ hRow w.ofLp) (u k)) ∧
          Filter.Tendsto u Filter.atTop (𝓝 (WithLp.toLp 2 (X i))) ∧
          Filter.Tendsto (fun k ↦ (hRow (u k).ofLp).toReal) Filter.atTop
            (𝓝 (hRow (X i)).toReal) ∧
          Filter.Tendsto d Filter.atTop (𝓝 (WithLp.toLp 2 (G i))) := fun i ↦
      VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq.mp (hG' i)
    choose hrow_bot hrow_top u d hd_frech hu_tend hval_tend hd_tend using hrow_seq
    let U : ℕ → Matrix (Fin m) (Fin r) ℝ := fun k ↦ Matrix.of fun i j ↦ (u i k).ofLp j
    let D : ℕ → Matrix (Fin m) (Fin r) ℝ := fun k ↦ Matrix.of fun i j ↦ (d i k).ofLp j
    have hsum_bot : rowSepPenalty hRow X ≠ ⊥ := rowSepPenalty_ne_bot hbot X
    have hsum_top : rowSepPenalty hRow X ≠ ⊤ := by
      have hcoe : ((∑ i : Fin m, (hRow (X i)).toReal : ℝ) : EReal) = rowSepPenalty hRow X := by
        rw [rowSepPenalty_def, coe_finset_sum_ereal]
        exact Finset.sum_congr rfl fun i _ ↦ EReal.coe_toReal (hrow_top i) (hrow_bot i)
      rw [← hcoe]
      exact EReal.coe_ne_top _
    have hDfrech : ∀ k : ℕ,
        D k ∈ VariationalAnalysis.innerFrechetSubdiff (rowSepPenalty hRow) (U k) := fun k ↦ by
      rw [mem_innerFrechetSubdiff_rowSepPenalty_iff hbot]
      intro i
      rw [mem_rowInnerFrechetSubdiff_iff]
      change d i k ∈ VariationalAnalysis.innerFrechetSubdiff
        (fun w : EuclideanSpace ℝ (Fin r) ↦ hRow w.ofLp) (u i k)
      exact hd_frech i k
    have hmat_tend : ∀ (u_seq : Fin m → ℕ → EuclideanSpace ℝ (Fin r))
        (B : Matrix (Fin m) (Fin r) ℝ),
        (∀ i : Fin m, Filter.Tendsto (u_seq i) Filter.atTop (𝓝 (WithLp.toLp 2 (B i)))) →
        Filter.Tendsto (fun k ↦ Matrix.of fun i j ↦ (u_seq i k).ofLp j) Filter.atTop (𝓝 B) := by
      intro u_seq B hrows
      let Mk : (Fin m → EuclideanSpace ℝ (Fin r)) → Matrix (Fin m) (Fin r) ℝ :=
        fun f ↦ Matrix.of fun i j ↦ (f i).ofLp j
      have hMk_cont : Continuous Mk :=
        continuous_matrix fun i j ↦
          (continuous_apply j).comp
            ((WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).toContinuousLinearEquiv.continuous.comp
              (continuous_apply i))
      have hf_tend : Filter.Tendsto (fun k i ↦ u_seq i k) Filter.atTop
          (𝓝 (fun i ↦ WithLp.toLp 2 (B i))) :=
        tendsto_pi_nhds.mpr hrows
      have hMkB : Mk (fun i ↦ WithLp.toLp 2 (B i)) = B := by ext i j; rfl
      have hcomp := hMk_cont.continuousAt.tendsto.comp hf_tend
      rw [hMkB] at hcomp
      exact hcomp
    have hUtend : Filter.Tendsto U Filter.atTop (𝓝 X) :=
      hmat_tend u X fun i ↦ hu_tend i
    have hDtend : Filter.Tendsto D Filter.atTop (𝓝 G) :=
      hmat_tend d G fun i ↦ hd_tend i
    have hsum_val_tend : Filter.Tendsto (fun k ↦ (rowSepPenalty hRow (U k)).toReal) Filter.atTop
        (𝓝 (rowSepPenalty hRow X).toReal) := by
      have hX_real : (rowSepPenalty hRow X).toReal = ∑ i : Fin m, (hRow (X i)).toReal := by
        rw [rowSepPenalty_def]
        exact toReal_finset_sum_ereal Finset.univ fun i _ ↦ ⟨hrow_bot i, hrow_top i⟩
      have hU_real : ∀ k : ℕ,
          (rowSepPenalty hRow (U k)).toReal = ∑ i : Fin m, (hRow (u i k).ofLp).toReal := fun k ↦ by
        have hfin_k : ∀ i : Fin m, hRow (U k i) ≠ ⊥ ∧ hRow (U k i) ≠ ⊤ := fun i ↦ by
          have hi := VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mp (hd_frech i k)
          exact ⟨hi.1, hi.2.1⟩
        rw [rowSepPenalty_def]
        exact toReal_finset_sum_ereal Finset.univ fun i _ ↦ hfin_k i
      simp_rw [hU_real, hX_real]
      exact tendsto_finset_sum_real Finset.univ fun i _ ↦ hval_tend i
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq]
    exact ⟨hsum_bot, hsum_top, U, D, hDfrech, hUtend, hsum_val_tend, hDtend⟩

private lemma innerFrechetSubdiff_add_smooth_subset {n r : ℕ}
    {φ : Matrix (Fin n) (Fin r) ℝ → EReal}
    {g : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {Ggrad X G : Matrix (Fin n) (Fin r) ℝ}
    (hg : HasFDerivAt g (Matrix.frobeniusInnerCLM Ggrad) X)
    (hG : G ∈ VariationalAnalysis.innerFrechetSubdiff φ X) :
    G + Ggrad ∈ VariationalAnalysis.innerFrechetSubdiff (fun Y ↦ φ Y + (g Y : EReal)) X := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos] at hG ⊢
  obtain ⟨hbot, htop, hpos⟩ := hG
  have hbot' : φ X + (g X : EReal) ≠ ⊥ := EReal.add_ne_bot_iff.mpr ⟨hbot, EReal.coe_ne_bot _⟩
  have htop' : φ X + (g X : EReal) ≠ ⊤ := by
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add]
    exact EReal.coe_ne_top _
  refine ⟨hbot', htop', fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hpos (ε / 2) (by positivity)
  have hlittle := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hg).bound (show 0 < ε / 2 by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hlittle
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun Y hY ↦ ?_⟩
  have hY₁ : ‖Y - X‖ < δ₁ := lt_of_lt_of_le hY (min_le_left _ _)
  have hY₂ : dist (Y - X) 0 < δ₂ := by
    rw [dist_zero_right]
    exact lt_of_lt_of_le hY (min_le_right _ _)
  have hstep₁ := hδ₁ Y hY₁
  have hstep₂ := hδ₂ hY₂
  rw [show X + (Y - X) = Y from add_sub_cancel X Y] at hstep₂
  change ‖g Y - g X - Matrix.frobeniusInnerCLM Ggrad (Y - X)‖ ≤ (ε / 2) * ‖Y - X‖ at hstep₂
  rw [Matrix.frobeniusInnerCLM_apply, Real.norm_eq_abs] at hstep₂
  have hg_low : g X + ⟪Ggrad, Y - X⟫_ℝ - (ε / 2) * ‖Y - X‖ ≤ g Y := by
    have := (abs_le.mp hstep₂).1
    linarith
  have htoReal : (φ X + (g X : EReal)).toReal = (φ X).toReal + g X := by
    rw [EReal.toReal_add htop hbot (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe]
  rw [htoReal, inner_add_left]
  have hsplit : (((φ X).toReal + g X + (⟪G, Y - X⟫_ℝ + ⟪Ggrad, Y - X⟫_ℝ) -
      ε * ‖Y - X‖ : ℝ) : EReal) =
      (((φ X).toReal + ⟪G, Y - X⟫_ℝ - (ε / 2) * ‖Y - X‖ : ℝ) : EReal) +
        ((g X + ⟪Ggrad, Y - X⟫_ℝ - (ε / 2) * ‖Y - X‖ : ℝ) : EReal) := by
    rw [← EReal.coe_add]
    congr 1
    ring
  rw [hsplit]
  exact add_le_add hstep₁ (EReal.coe_le_coe_iff.mpr hg_low)

/-- Smooth-plus-nonsmooth Fréchet subdifferential sum rule for `compositeObj f hRow`. -/
theorem mem_innerFrechetSubdiff_compositeObj_iff {n r : ℕ}
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf)
    (hRow : (Fin r → ℝ) → EReal) (X G : Matrix (Fin n) (Fin r) ℝ) :
    G ∈ VariationalAnalysis.innerFrechetSubdiff (compositeObj f hRow) X ↔
      G - gradf X ∈ VariationalAnalysis.innerFrechetSubdiff (rowSepPenalty hRow) X := by
  have hcomp : compositeObj f hRow = fun Y ↦ rowSepPenalty hRow Y + (f Y : EReal) :=
    funext fun Y ↦ by rw [compositeObj_def, add_comm]
  refine ⟨fun hG ↦ ?_, fun hG ↦ ?_⟩
  · have hneg_fderiv :
        HasFDerivAt (fun Y ↦ -f Y) (Matrix.frobeniusInnerCLM (-gradf X)) X := by
      have hclm : -Matrix.frobeniusInnerCLM (gradf X) =
          Matrix.frobeniusInnerCLM (-gradf X) := by
        ext Δ
        simp [Matrix.frobeniusInnerCLM_apply, inner_neg_left]
      exact hclm ▸ (hf.hasFDerivAt X).neg
    have hsum := innerFrechetSubdiff_add_smooth_subset hneg_fderiv hG
    have hcancel : (fun Y ↦ compositeObj f hRow Y + ((-f Y : ℝ) : EReal)) = rowSepPenalty hRow := by
      ext Y
      rw [compositeObj_def, add_comm (f Y : EReal), add_assoc, ← EReal.coe_add, add_neg_cancel,
        EReal.coe_zero, add_zero]
    rw [hcancel, ← sub_eq_add_neg] at hsum
    exact hsum
  · have hsum := innerFrechetSubdiff_add_smooth_subset (hf.hasFDerivAt X) hG
    rw [sub_add_cancel, ← hcomp] at hsum
    exact hsum

/-- Smooth-plus-nonsmooth limiting subdifferential sum rule for `compositeObj f hRow`. -/
theorem mem_innerLimitingSubdiff_compositeObj_iff {n r : ℕ}
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf)
    (hRow : (Fin r → ℝ) → EReal) (X G : Matrix (Fin n) (Fin r) ℝ) :
    G ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) X ↔
      G - gradf X ∈ VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) X := by
  refine ⟨fun hG ↦ ?_, fun hG ↦ ?_⟩
  · rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq] at hG ⊢
    obtain ⟨hbot, htop, U, D, hDfrech, hUtend, hval_tend, hDtend⟩ := hG
    have hrow_bot : rowSepPenalty hRow X ≠ ⊥ := by
      intro hb
      apply hbot
      rw [compositeObj_def, hb, EReal.add_bot]
    have hrow_top : rowSepPenalty hRow X ≠ ⊤ := by
      intro ht
      apply htop
      rw [compositeObj_def, ht, EReal.coe_add_top]
    have hf_tend : Filter.Tendsto (fun k ↦ f (U k)) Filter.atTop (𝓝 (f X)) :=
      hf.contDiff.continuous.continuousAt.tendsto.comp hUtend
    have hgrad_tend : Filter.Tendsto (fun k ↦ gradf (U k)) Filter.atTop (𝓝 (gradf X)) :=
      hf.continuous_gradf.continuousAt.tendsto.comp hUtend
    have hval_row : Filter.Tendsto (fun k ↦ (rowSepPenalty hRow (U k)).toReal) Filter.atTop
        (𝓝 (rowSepPenalty hRow X).toReal) := by
      have heq : ∀ k : ℕ, (rowSepPenalty hRow (U k)).toReal =
          (compositeObj f hRow (U k)).toReal - f (U k) := fun k ↦ by
        have hk := VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mp (hDfrech k)
        have hk_bot : rowSepPenalty hRow (U k) ≠ ⊥ := by
          intro hb; exact hk.1 (by rw [compositeObj_def, hb, EReal.add_bot])
        have hk_top : rowSepPenalty hRow (U k) ≠ ⊤ := by
          intro ht; exact hk.2.1 (by rw [compositeObj_def, ht, EReal.coe_add_top])
        rw [compositeObj_def,
          EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hk_top hk_bot,
          EReal.toReal_coe]
        ring
      have heqX : (rowSepPenalty hRow X).toReal = (compositeObj f hRow X).toReal - f X := by
        rw [compositeObj_def,
          EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hrow_top hrow_bot,
          EReal.toReal_coe]
        ring
      simp_rw [heq, heqX]
      exact hval_tend.sub hf_tend
    exact ⟨hrow_bot, hrow_top, U, fun k ↦ D k - gradf (U k),
      fun k ↦ (mem_innerFrechetSubdiff_compositeObj_iff hf hRow (U k) (D k)).mp (hDfrech k),
      hUtend, hval_row, Filter.Tendsto.sub hDtend hgrad_tend⟩
  · rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq] at hG ⊢
    obtain ⟨hrow_bot, hrow_top, U, D, hDfrech, hUtend, hval_tend, hDtend⟩ := hG
    have hbot : compositeObj f hRow X ≠ ⊥ := by
      rw [compositeObj_def]
      exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hrow_bot⟩
    have htop : compositeObj f hRow X ≠ ⊤ := by
      rw [compositeObj_def, ← EReal.coe_toReal hrow_top hrow_bot, ← EReal.coe_add]
      exact EReal.coe_ne_top _
    have hf_tend : Filter.Tendsto (fun k ↦ f (U k)) Filter.atTop (𝓝 (f X)) :=
      hf.contDiff.continuous.continuousAt.tendsto.comp hUtend
    have hgrad_tend : Filter.Tendsto (fun k ↦ gradf (U k)) Filter.atTop (𝓝 (gradf X)) :=
      hf.continuous_gradf.continuousAt.tendsto.comp hUtend
    have hval_comp : Filter.Tendsto (fun k ↦ (compositeObj f hRow (U k)).toReal) Filter.atTop
        (𝓝 (compositeObj f hRow X).toReal) := by
      have heq : ∀ k : ℕ, (compositeObj f hRow (U k)).toReal =
          f (U k) + (rowSepPenalty hRow (U k)).toReal := fun k ↦ by
        have hk := VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mp (hDfrech k)
        rw [compositeObj_def,
          EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hk.2.1 hk.1,
          EReal.toReal_coe]
      have heqX : (compositeObj f hRow X).toReal = f X + (rowSepPenalty hRow X).toReal := by
        rw [compositeObj_def,
          EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hrow_top hrow_bot,
          EReal.toReal_coe]
      simp_rw [heq, heqX]
      exact hf_tend.add hval_tend
    have hD_add_tend : Filter.Tendsto (fun k ↦ D k + gradf (U k)) Filter.atTop (𝓝 G) := by
      have hsum : Filter.Tendsto (fun k ↦ D k + gradf (U k)) Filter.atTop
          (𝓝 ((G - gradf X) + gradf X)) := Filter.Tendsto.add hDtend hgrad_tend
      rwa [sub_add_cancel] at hsum
    exact ⟨hbot, htop, U, fun k ↦ D k + gradf (U k),
      fun k ↦ (mem_innerFrechetSubdiff_compositeObj_iff hf hRow (U k) (D k + gradf (U k))).mpr
        (by simpa only [add_sub_cancel_right] using hDfrech k),
      hUtend, hval_comp, hD_add_tend⟩

/-- Subdifferential regularity of `rowSepPenalty hRow`
(`innerLimitingSubdiff = innerFrechetSubdiff`) whenever `hRow` is subdifferentially regular. -/
theorem innerLimitingSubdiff_rowSepPenalty_eq_frechet {m r : ℕ}
    {hRow : (Fin r → ℝ) → EReal} (hlsc : LowerSemicontinuous hRow) (hbot : ∀ v, hRow v ≠ ⊥)
    (hreg : ∀ z : Fin r → ℝ, rowInnerLimitingSubdiff hRow z ⊆ rowInnerFrechetSubdiff hRow z)
    (X : Matrix (Fin m) (Fin r) ℝ) :
    VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) X =
      VariationalAnalysis.innerFrechetSubdiff (rowSepPenalty hRow) X := by
  apply Set.Subset.antisymm
  · intro G hG
    rw [mem_innerFrechetSubdiff_rowSepPenalty_iff hbot]
    exact fun i ↦ hreg (X i) ((mem_innerLimitingSubdiff_rowSepPenalty_iff hlsc hbot).mp hG i)
  · exact VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ _

/-- `l0RowPenalty lam` (`0 ≤ lam`) is lower semicontinuous on `Fin r → ℝ`. -/
theorem lowerSemicontinuous_l0RowPenalty {r : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    LowerSemicontinuous (l0RowPenalty lam : (Fin r → ℝ) → EReal) := by
  intro z a ha
  by_cases hlam0 : lam = 0
  · subst hlam0
    have hconst : (l0RowPenalty (0 : ℝ) : (Fin r → ℝ) → EReal) = fun _ ↦ 0 := by
      ext w; simp [l0RowPenalty_def]
    rw [hconst] at ha ⊢
    exact Filter.Eventually.of_forall fun _ ↦ ha
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
    have hU_open : IsOpen {w : Fin r → ℝ | ∀ j : Fin r, z j ≠ 0 → w j ≠ 0} := by
      have heq : {w : Fin r → ℝ | ∀ j : Fin r, z j ≠ 0 → w j ≠ 0} =
          ⋂ j : Fin r, {w : Fin r → ℝ | z j ≠ 0 → w j ≠ 0} := by ext w; simp
      rw [heq]
      refine isOpen_iInter_of_finite fun j ↦ ?_
      by_cases hzj : z j = 0
      · simp [hzj]
      · simpa [hzj] using isOpen_ne.preimage (continuous_apply j)
    filter_upwards [hU_open.mem_nhds fun j hj ↦ hj] with w hw
    have hcard_le : (∑ j : Fin r, if z j = 0 then (0 : ℝ) else 1) ≤
        ∑ j : Fin r, if w j = 0 then (0 : ℝ) else 1 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hzj : z j = 0
      · simp only [hzj, ↓reduceIte]; split_ifs <;> linarith
      · simp [hzj, hw j hzj]
    have hle : l0RowPenalty lam z ≤ l0RowPenalty lam w := by
      rw [l0RowPenalty_def, l0RowPenalty_def, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left hcard_le hlam_pos.le
    exact lt_of_lt_of_le ha hle

/-- `l0RowPenalty lam` (`0 ≤ lam`) is subdifferentially regular on every row `z : Fin r → ℝ`. -/
theorem rowInnerLimitingSubdiff_l0RowPenalty_subset_frechet {r : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (z : Fin r → ℝ) :
    rowInnerLimitingSubdiff (l0RowPenalty lam) z ⊆ rowInnerFrechetSubdiff (l0RowPenalty lam) z := by
  intro g hg
  by_cases hlam0 : lam = 0
  · subst hlam0
    have hconst : (fun u : EuclideanSpace ℝ (Fin r) ↦ l0RowPenalty (0 : ℝ) (WithLp.ofLp u)) =
        fun _ ↦ ((0 : ℝ) : EReal) := by
      ext u; simp [l0RowPenalty_def]
    rw [mem_rowInnerLimitingSubdiff_iff, hconst,
      VariationalAnalysis.mem_innerLimitingSubdiff_iff,
      VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt contDiffAt_const,
      Set.mem_singleton_iff] at hg
    rw [mem_rowInnerFrechetSubdiff_iff, hconst,
      VariationalAnalysis.mem_innerFrechetSubdiff_iff,
      VariationalAnalysis.mem_frechetSubdiff_coe_iff]
    intro ε hε
    refine Filter.Eventually.of_forall fun y ↦ ?_
    have hg0 : innerSL ℝ (WithLp.toLp 2 g) = 0 := by simpa using hg
    rw [hg0, zero_apply, zero_add, zero_sub]
    nlinarith [norm_nonneg (y - WithLp.toLp 2 z)]
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
    have hsupp : ∀ j : Fin r, z j ≠ 0 → g j = 0 := by
      intro j hzj
      rw [mem_rowInnerLimitingSubdiff_iff,
        VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq] at hg
      obtain ⟨_, _, u, d, hd_frech, hu_tend, _, hd_tend⟩ := hg
      have hcont_ofLp : Continuous (fun w : EuclideanSpace ℝ (Fin r) ↦ w.ofLp) :=
        (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).toContinuousLinearEquiv.continuous
      have hev : ∀ᶠ m in Filter.atTop, (d m).ofLp j = 0 := by
        have hne_ev : ∀ᶠ m in Filter.atTop, (u m).ofLp j ≠ 0 :=
          ((continuous_apply j).continuousAt.tendsto.comp
            (hcont_ofLp.continuousAt.tendsto.comp hu_tend)).eventually (isOpen_ne.mem_nhds hzj)
        filter_upwards [hne_ev] with m hmj
        obtain ⟨_, _, hpos⟩ := VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mp
          (hd_frech m)
        by_contra hdmj
        have hdmj_pos : 0 < |(d m).ofLp j| := abs_pos.mpr hdmj
        obtain ⟨δ, hδ_pos, hδ⟩ := hpos (|(d m).ofLp j| / 2) (by positivity)
        have hmin_nn : 0 ≤ min (|(u m).ofLp j| / 2) (δ / 2) :=
          le_min (by positivity) (by positivity)
        set t : ℝ := min (|(u m).ofLp j| / 2) (δ / 2) * if 0 ≤ (d m).ofLp j then 1 else -1
        have ht_abs : |t| = min (|(u m).ofLp j| / 2) (δ / 2) := by
          dsimp [t]; rw [abs_mul]; split_ifs <;> simp [abs_of_nonneg hmin_nn]
        have ht_pos : 0 < |t| := ht_abs ▸ lt_min (by positivity) (by positivity)
        let y : EuclideanSpace ℝ (Fin r) := u m + PiLp.single 2 j t
        have hy_norm : ‖y - u m‖ = |t| := by simp [y, PiLp.norm_single]
        have hy_lt : ‖y - u m‖ < δ := by
          rw [hy_norm, ht_abs]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have hy_nonzero : ∀ l : Fin r, (u m).ofLp l ≠ 0 → y.ofLp l ≠ 0 := by
          intro l hl
          by_cases hlj : l = j
          · subst hlj
            simp only [y, PiLp.add_apply, PiLp.single_apply, ↓reduceIte]
            intro hsum0
            have h1 : |(u m).ofLp l| = |t| := by
              have : (u m).ofLp l = -t := eq_neg_of_add_eq_zero_left hsum0
              rw [this, abs_neg]
            have h2 : |t| ≤ |(u m).ofLp l| / 2 := ht_abs ▸ min_le_left _ _
            linarith [abs_pos.mpr hl]
          · simp [y, hlj, hl]
        have hy_eq_zero : ∀ l : Fin r, (u m).ofLp l = 0 → y.ofLp l = 0 := by
          intro l hl
          have hlj : l ≠ j := fun h ↦ hmj (h ▸ hl)
          simp [y, hlj, hl]
        have hval_le : l0RowPenalty lam y.ofLp ≤ l0RowPenalty lam (u m).ofLp := by
          rw [l0RowPenalty_def, l0RowPenalty_def, EReal.coe_le_coe_iff]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) hlam_pos.le
          by_cases hul : (u m).ofLp l = 0
          · simp [hul, hy_eq_zero l hul]
          · simp [hul, hy_nonzero l hul]
        have hstep := hδ y hy_lt
        have hinner : ⟪d m, y - u m⟫_ℝ = (d m).ofLp j * t := by
          simp only [y, add_sub_cancel_left, PiLp.inner_apply, PiLp.single_apply]
          rw [Finset.sum_eq_single j
            (fun l _ hlj ↦ by simp [hlj])
            (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
          simp [mul_comm]
        have hdt_nonneg : 0 ≤ (d m).ofLp j * t := by
          by_cases hsign : 0 ≤ (d m).ofLp j
          · have ht_eq : t = min (|(u m).ofLp j| / 2) (δ / 2) * 1 := by
              dsimp only [t]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsign h)]
            rw [ht_eq, mul_one]
            exact mul_nonneg hsign hmin_nn
          · push Not at hsign
            have ht_eq : t = min (|(u m).ofLp j| / 2) (δ / 2) * -1 := by
              dsimp only [t]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hsign))]
            have h1 : 0 ≤ (-(d m).ofLp j) * min (|(u m).ofLp j| / 2) (δ / 2) :=
              mul_nonneg (by linarith) hmin_nn
            have hpos_eq : (d m).ofLp j * (min (|(u m).ofLp j| / 2) (δ / 2) * -1) =
                (-(d m).ofLp j) * min (|(u m).ofLp j| / 2) (δ / 2) := by ring
            rw [ht_eq, hpos_eq]
            exact h1
        have hdt_abs : (d m).ofLp j * t = |(d m).ofLp j| * |t| := by
          rw [← abs_mul, abs_of_nonneg hdt_nonneg]
        have hval_real : (l0RowPenalty lam y.ofLp).toReal ≤
            (l0RowPenalty lam (u m).ofLp).toReal := by
          rw [← EReal.coe_toReal (l0RowPenalty_ne_top _ _) (l0RowPenalty_ne_bot _ _),
            ← EReal.coe_toReal (l0RowPenalty_ne_top _ (u m).ofLp)
              (l0RowPenalty_ne_bot _ (u m).ofLp)] at hval_le
          exact EReal.coe_le_coe_iff.mp hval_le
        have hstep_real : (l0RowPenalty lam (u m).ofLp).toReal + ⟪d m, y - u m⟫_ℝ -
            (|(d m).ofLp j| / 2) * ‖y - u m‖ ≤ (l0RowPenalty lam y.ofLp).toReal := by
          rw [← EReal.coe_toReal (l0RowPenalty_ne_top _ y.ofLp)
            (l0RowPenalty_ne_bot _ y.ofLp)] at hstep
          exact EReal.coe_le_coe_iff.mp hstep
        have hhalf : (|(d m).ofLp j| / 2) * |t| = (|(d m).ofLp j| * |t|) / 2 := by ring
        rw [hinner, hy_norm, hdt_abs, hhalf] at hstep_real
        have hprod : 0 < |(d m).ofLp j| * |t| := mul_pos hdmj_pos ht_pos
        linarith
      have hlim_j : Filter.Tendsto (fun m ↦ (d m).ofLp j) Filter.atTop (𝓝 (g j)) :=
        (continuous_apply j).continuousAt.tendsto.comp
          (hcont_ofLp.continuousAt.tendsto.comp hd_tend)
      exact tendsto_nhds_unique hlim_j (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    rw [mem_rowInnerFrechetSubdiff_iff,
      VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
    refine ⟨l0RowPenalty_ne_bot _ _, l0RowPenalty_ne_top _ _, fun ε hε ↦ ?_⟩
    have hU_open : IsOpen {w : Fin r → ℝ | ∀ j : Fin r, z j ≠ 0 → w j ≠ 0} := by
      have heq : {w : Fin r → ℝ | ∀ j : Fin r, z j ≠ 0 → w j ≠ 0} =
          ⋂ j : Fin r, {w : Fin r → ℝ | z j ≠ 0 → w j ≠ 0} := by ext w; simp
      rw [heq]
      refine isOpen_iInter_of_finite fun j ↦ ?_
      by_cases hzj : z j = 0
      · simp [hzj]
      · simpa [hzj] using isOpen_ne.preimage (continuous_apply j)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.isOpen_iff.mp hU_open z (fun j hj ↦ hj)
    refine ⟨min δ₁ (lam / (‖WithLp.toLp 2 g‖ + 1)), lt_min hδ₁_pos (by positivity), fun y hy ↦ ?_⟩
    have hy_lt1 : ‖y - WithLp.toLp 2 z‖ < δ₁ := lt_of_lt_of_le hy (min_le_left _ _)
    have hy_lt2 : ‖y - WithLp.toLp 2 z‖ < lam / (‖WithLp.toLp 2 g‖ + 1) :=
      lt_of_lt_of_le hy (min_le_right _ _)
    have hy_mem : y.ofLp ∈ {w : Fin r → ℝ | ∀ j : Fin r, z j ≠ 0 → w j ≠ 0} := hδ₁ (by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (pi_norm_lt_iff hδ₁_pos).mpr fun j ↦
        lt_of_le_of_lt (by simpa using PiLp.norm_apply_le (y - WithLp.toLp 2 z) j) hy_lt1)
    by_cases hnew : ∃ j : Fin r, z j = 0 ∧ y.ofLp j ≠ 0
    · obtain ⟨j₀, hzj₀, hyj₀⟩ := hnew
      have hcard_jump : (∑ j : Fin r, if z j = 0 then (0 : ℝ) else 1) + 1 ≤
          ∑ j : Fin r, if y.ofLp j = 0 then (0 : ℝ) else 1 := by
        have hsplit_z := (Finset.add_sum_erase Finset.univ
          (fun j ↦ if z j = 0 then (0 : ℝ) else 1) (Finset.mem_univ j₀)).symm
        have hsplit_y := (Finset.add_sum_erase Finset.univ
          (fun j ↦ if y.ofLp j = 0 then (0 : ℝ) else 1) (Finset.mem_univ j₀)).symm
        rw [hsplit_z, hsplit_y]
        have hrest : (∑ j ∈ Finset.univ.erase j₀, if z j = 0 then (0 : ℝ) else 1) ≤
            ∑ j ∈ Finset.univ.erase j₀, if y.ofLp j = 0 then (0 : ℝ) else 1 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hzj : z j = 0
          · simp only [hzj, ↓reduceIte]; split_ifs <;> norm_num
          · simp [hzj, hy_mem j hzj]
        simp only [hzj₀, hyj₀, ↓reduceIte]
        linarith
      have hinner_le : ⟪WithLp.toLp 2 g, y - WithLp.toLp 2 z⟫_ℝ ≤ lam := by
        have hcs := real_inner_le_norm (WithLp.toLp 2 g) (y - WithLp.toLp 2 z)
        have hprod : ‖WithLp.toLp 2 g‖ * ‖y - WithLp.toLp 2 z‖ ≤
            ‖WithLp.toLp 2 g‖ * (lam / (‖WithLp.toLp 2 g‖ + 1)) :=
          mul_le_mul_of_nonneg_left hy_lt2.le (norm_nonneg _)
        have hfrac : ‖WithLp.toLp 2 g‖ * (lam / (‖WithLp.toLp 2 g‖ + 1)) ≤ lam := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith [norm_nonneg (WithLp.toLp 2 g)])]
          nlinarith [norm_nonneg (WithLp.toLp 2 g)]
        linarith
      simp only [l0RowPenalty_def, EReal.toReal_coe, EReal.coe_le_coe_iff]
      have hpen : lam * ∑ j : Fin r, (if z j = 0 then (0 : ℝ) else 1) + lam ≤
          lam * ∑ j : Fin r, (if y.ofLp j = 0 then (0 : ℝ) else 1) := by
        nlinarith
      nlinarith [norm_nonneg (y - WithLp.toLp 2 z)]
    · push Not at hnew
      have hval_le : l0RowPenalty lam z ≤ l0RowPenalty lam y.ofLp := by
        rw [l0RowPenalty_def, l0RowPenalty_def, EReal.coe_le_coe_iff]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hlam_pos.le
        by_cases hzj : z j = 0
        · simp only [hzj, ↓reduceIte]; split_ifs <;> norm_num
        · simp [hzj, hy_mem j hzj]
      have hinner0 : ⟪WithLp.toLp 2 g, y - WithLp.toLp 2 z⟫_ℝ = 0 := by
        rw [PiLp.inner_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hzj : z j = 0
        · simp [hzj, hnew j hzj]
        · simp [hsupp j hzj]
      simp only [l0RowPenalty_def, EReal.toReal_coe, EReal.coe_le_coe_iff] at hval_le ⊢
      rw [hinner0]
      nlinarith [norm_nonneg (y - WithLp.toLp 2 z)]

/-- `l1RowPenalty lam` (`0 ≤ lam`) is continuous (hence lower semicontinuous) on `Fin r → ℝ`. -/
theorem continuous_l1RowPenalty_toReal {r : ℕ} (lam : ℝ) :
    Continuous (fun z : Fin r → ℝ ↦ lam * ∑ j : Fin r, |z j|) := by
  refine continuous_const.mul ?_
  classical
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact ((continuous_apply a).abs).add ih

/-- `l1RowPenalty lam` is lower semicontinuous on `Fin r → ℝ` for every `lam : ℝ`. -/
theorem lowerSemicontinuous_l1RowPenalty {r : ℕ} (lam : ℝ) :
    LowerSemicontinuous (l1RowPenalty lam : (Fin r → ℝ) → EReal) := by
  have heq : (l1RowPenalty lam : (Fin r → ℝ) → EReal) =
      (fun x : ℝ ↦ (x : EReal)) ∘ (fun z : Fin r → ℝ ↦ lam * ∑ j : Fin r, |z j|) := by
    ext z; exact l1RowPenalty_def lam z
  rw [heq]
  exact (EReal.continuous_coe_iff.mpr continuous_id).comp
    (continuous_l1RowPenalty_toReal lam) |>.lowerSemicontinuous

/-- `l1RowPenalty lam` is subdifferentially regular on every row `z : Fin r → ℝ` when `0 ≤ lam`. -/
theorem rowInnerLimitingSubdiff_l1RowPenalty_subset_frechet {r : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (z : Fin r → ℝ) :
    rowInnerLimitingSubdiff (l1RowPenalty lam) z ⊆ rowInnerFrechetSubdiff (l1RowPenalty lam) z := by
  intro g hg
  let φ : EuclideanSpace ℝ (Fin r) → ℝ := fun u ↦ lam * ∑ j : Fin r, |u.ofLp j|
  have hconv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
    dsimp only [φ, smul_eq_mul]
    have hsum : ∑ j : Fin r, |(a • u + b • v).ofLp j| ≤
        a * ∑ j : Fin r, |u.ofLp j| + b * ∑ j : Fin r, |v.ofLp j| := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc |a * u.ofLp j + b * v.ofLp j|
          ≤ |a * u.ofLp j| + |b * v.ofLp j| := abs_add_le _ _
        _ = a * |u.ofLp j| + b * |v.ofLp j| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    calc lam * ∑ j : Fin r, |(a • u + b • v).ofLp j|
        ≤ lam * (a * ∑ j : Fin r, |u.ofLp j| + b * ∑ j : Fin r, |v.ofLp j|) :=
          mul_le_mul_of_nonneg_left hsum hlam
      _ = a * (lam * ∑ j : Fin r, |u.ofLp j|) + b * (lam * ∑ j : Fin r, |v.ofLp j|) := by ring
  have hepi : Convex ℝ {p : EuclideanSpace ℝ (Fin r) × ℝ | (φ p.1 : EReal) ≤ (p.2 : EReal)} := by
    have hset : {p : EuclideanSpace ℝ (Fin r) × ℝ | (φ p.1 : EReal) ≤ (p.2 : EReal)} =
        {p : EuclideanSpace ℝ (Fin r) × ℝ | p.1 ∈ Set.univ ∧ φ p.1 ≤ p.2} := by
      ext p; simp [EReal.coe_le_coe_iff]
    rw [hset]
    exact hconv.convex_epigraph
  have hcoe : (fun u : EuclideanSpace ℝ (Fin r) ↦ l1RowPenalty lam u.ofLp) =
      fun u ↦ (φ u : EReal) := by
    ext u; exact l1RowPenalty_def lam u.ofLp
  rw [mem_rowInnerLimitingSubdiff_iff, hcoe,
    VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.limitingSubdiff_eq_subdifferential_of_convex_epigraph hepi,
    ← VariationalAnalysis.frechetSubdiff_eq_subdifferential_of_convex_epigraph hepi] at hg
  rw [mem_rowInnerFrechetSubdiff_iff, hcoe, VariationalAnalysis.mem_innerFrechetSubdiff_iff]
  exact hg

/-- `nonnegRowIndicator` is lower semicontinuous on `Fin r → ℝ`. -/
theorem lowerSemicontinuous_nonnegRowIndicator {r : ℕ} :
    LowerSemicontinuous (nonnegRowIndicator : (Fin r → ℝ) → EReal) := by
  have hclosed : IsClosed {z : Fin r → ℝ | ∀ j, 0 ≤ z j} := by
    have heq : {z : Fin r → ℝ | ∀ j, 0 ≤ z j} = ⋂ j : Fin r, {z : Fin r → ℝ | 0 ≤ z j} := by
      ext z; simp
    rw [heq]
    exact isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)
  rw [nonnegRowIndicator_def, lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  induction a using EReal.rec with
  | bot =>
    have hpre : VariationalAnalysis.charIndicator {z : Fin r → ℝ | ∀ j, 0 ≤ z j} ⁻¹'
        Set.Iic (⊥ : EReal) = ∅ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      by_cases hz : z ∈ {z : Fin r → ℝ | ∀ j, 0 ≤ z j}
      · rw [VariationalAnalysis.charIndicator_of_mem hz]; exact not_le_of_gt (EReal.bot_lt_coe 0)
      · rw [VariationalAnalysis.charIndicator_of_notMem hz]
        exact not_le_of_gt ((EReal.bot_lt_coe 0).trans (EReal.coe_lt_top 0))
    rw [hpre]; exact isClosed_empty
  | top => simp
  | coe c =>
    by_cases hc : c < 0
    · have hpre : VariationalAnalysis.charIndicator {z : Fin r → ℝ | ∀ j, 0 ≤ z j} ⁻¹'
          Set.Iic (c : EReal) = ∅ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
        by_cases hz : z ∈ {z : Fin r → ℝ | ∀ j, 0 ≤ z j}
        · rw [VariationalAnalysis.charIndicator_of_mem hz]
          exact not_le.mpr (EReal.coe_lt_coe_iff.mpr hc)
        · rw [VariationalAnalysis.charIndicator_of_notMem hz]
          exact not_le_of_gt (EReal.coe_lt_top c)
      rw [hpre]; exact isClosed_empty
    · push Not at hc
      have hpre : VariationalAnalysis.charIndicator {z : Fin r → ℝ | ∀ j, 0 ≤ z j} ⁻¹'
          Set.Iic (c : EReal) = {z : Fin r → ℝ | ∀ j, 0 ≤ z j} := by
        ext z
        simp only [Set.mem_preimage, Set.mem_Iic]
        by_cases hz : z ∈ {z : Fin r → ℝ | ∀ j, 0 ≤ z j}
        · rw [VariationalAnalysis.charIndicator_of_mem hz]
          exact ⟨fun _ ↦ hz, fun _ ↦ EReal.coe_le_coe_iff.mpr hc⟩
        · rw [VariationalAnalysis.charIndicator_of_notMem hz]
          exact ⟨fun h ↦ absurd h (not_le_of_gt (EReal.coe_lt_top c)), fun h ↦ absurd h hz⟩
      rw [hpre]; exact hclosed

/-- `nonnegRowIndicator` is subdifferentially regular on every row `z : Fin r → ℝ`. -/
theorem rowInnerLimitingSubdiff_nonnegRowIndicator_subset_frechet {r : ℕ} (z : Fin r → ℝ) :
    rowInnerLimitingSubdiff nonnegRowIndicator z ⊆
      rowInnerFrechetSubdiff nonnegRowIndicator z := by
  intro g hg
  let S : Set (EuclideanSpace ℝ (Fin r)) := {u | ∀ j, 0 ≤ u.ofLp j}
  have hS_conv : Convex ℝ S := by
    intro u hu v hv a b ha hb _ j
    exact add_nonneg (mul_nonneg ha (hu j)) (mul_nonneg hb (hv j))
  have hcoe : (fun u : EuclideanSpace ℝ (Fin r) ↦ nonnegRowIndicator u.ofLp) =
      VariationalAnalysis.charIndicator S := by
    ext u
    by_cases hu : u ∈ S
    · have hu' : u.ofLp ∈ {z : Fin r → ℝ | ∀ j, 0 ≤ z j} := hu
      simp [nonnegRowIndicator_def, VariationalAnalysis.charIndicator_of_mem hu,
        VariationalAnalysis.charIndicator_of_mem hu']
    · have hu' : u.ofLp ∉ {z : Fin r → ℝ | ∀ j, 0 ≤ z j} := hu
      simp [nonnegRowIndicator_def, VariationalAnalysis.charIndicator_of_notMem hu,
        VariationalAnalysis.charIndicator_of_notMem hu']
  rw [mem_rowInnerLimitingSubdiff_iff, hcoe,
    VariationalAnalysis.mem_innerLimitingSubdiff_iff] at hg
  rw [mem_rowInnerFrechetSubdiff_iff, hcoe,
    VariationalAnalysis.mem_innerFrechetSubdiff_iff]
  by_cases hz : WithLp.toLp 2 z ∈ S
  · rw [VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hz,
      VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex hS_conv hz,
      ← VariationalAnalysis.mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone] at hg
    exact hg
  · rw [VariationalAnalysis.limitingSubdiff_eq_empty_of_eq_top
      (VariationalAnalysis.charIndicator_of_notMem hz)] at hg
    exact hg.elim

end SubdifferentialCalculus

/-! ### 2. Riemannian Limiting Subdifferential and Critical Points (Section 3, Definition 3.3) -/

section CriticalPoints

/-- The Riemannian limiting subdifferential $\partial_{\mathcal{M}} \Phi(X) =
\{G - X G^\top X \mid G \in \partial \Phi(X)\}$ on the Stiefel manifold (Section 3,
`iclr2026_conference.tex:636`, `640–642`). -/
noncomputable def riemSubdiff {n r : ℕ} (Φ : Matrix (Fin n) (Fin r) ℝ → EReal)
    (X : Matrix (Fin n) (Fin r) ℝ) : Set (Matrix (Fin n) (Fin r) ℝ) :=
  Matrix.stiefelCanonicalGrad X '' VariationalAnalysis.innerLimitingSubdiff Φ X

/-- Definitional expansion of `riemSubdiff`. -/
theorem riemSubdiff_def {n r : ℕ} (Φ : Matrix (Fin n) (Fin r) ℝ → EReal)
    (X : Matrix (Fin n) (Fin r) ℝ) :
    riemSubdiff Φ X =
      Matrix.stiefelCanonicalGrad X '' VariationalAnalysis.innerLimitingSubdiff Φ X := by
  unfold riemSubdiff; rfl

/-- Membership characterization for `riemSubdiff`:
$Y \in \partial_{\mathcal{M}} \Phi(X) \iff \exists G \in \partial \Phi(X),\ G - X G^\top X = Y$. -/
@[simp]
theorem mem_riemSubdiff_iff {n r : ℕ} {Φ : Matrix (Fin n) (Fin r) ℝ → EReal}
    {X Y : Matrix (Fin n) (Fin r) ℝ} :
    Y ∈ riemSubdiff Φ X ↔
      ∃ G ∈ VariationalAnalysis.innerLimitingSubdiff Φ X, G - X * Gᵀ * X = Y := by
  simp only [riemSubdiff_def, Set.mem_image, Matrix.stiefelCanonicalGrad_def]

/-- Every element of `riemSubdiff Φ X` lies in `Matrix.stiefelTangentSubspace X` when
$X \in \mathrm{St}(n, r)$. -/
theorem riemSubdiff_subset_stiefelTangentSubspace {n r : ℕ}
    (Φ : Matrix (Fin n) (Fin r) ℝ → EReal) {X : Matrix (Fin n) (Fin r) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) :
    riemSubdiff Φ X ⊆ (Matrix.stiefelTangentSubspace X : Set (Matrix (Fin n) (Fin r) ℝ)) := by
  rw [riemSubdiff_def]
  rintro _ ⟨G, _, rfl⟩
  exact Matrix.stiefelCanonicalGrad_mem_stiefelTangentSubspace hX G

/-- First-order critical point of $\min_{X \in \mathrm{St}(n, r)} \Phi(X)$ (Section 3,
Definition 3.3, `\label{lemma:c:and:local:point}`, `iclr2026_conference.tex:640–642`):
$X \in \mathrm{St}(n, r)$ and $0 \in \partial_{\mathcal{M}} \Phi(X)$. -/
noncomputable def IsCriticalPoint {n r : ℕ} (Φ : Matrix (Fin n) (Fin r) ℝ → EReal)
    (X : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧ 0 ∈ riemSubdiff Φ X

/-- Definitional expansion of `IsCriticalPoint`. -/
theorem isCriticalPoint_def {n r : ℕ} (Φ : Matrix (Fin n) (Fin r) ℝ → EReal)
    (X : Matrix (Fin n) (Fin r) ℝ) :
    IsCriticalPoint Φ X =
      (X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧ 0 ∈ riemSubdiff Φ X) := by
  unfold IsCriticalPoint; rfl

@[simp]
theorem isCriticalPoint_iff {n r : ℕ} {Φ : Matrix (Fin n) (Fin r) ℝ → EReal}
    {X : Matrix (Fin n) (Fin r) ℝ} :
    IsCriticalPoint Φ X ↔
      X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) ∧ 0 ∈ riemSubdiff Φ X := by
  unfold IsCriticalPoint; rfl

/-- Section 3, Definition 3.3 and Appendix A.3 (`\label{lemma:c:and:local:point}`,
`iclr2026_conference.tex:640–646`, `1693`): for $X \in \mathrm{St}(n, r)$, `IsCriticalPoint Φ X`
is equivalent to $0 \in \partial \Phi(X) + \mathcal{N}_{\mathrm{St}(n, r)}(X)$. -/
theorem isCriticalPoint_iff_mem_innerLimitingSubdiff_add_normal {n r : ℕ}
    (Φ : Matrix (Fin n) (Fin r) ℝ → EReal) {X : Matrix (Fin n) (Fin r) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) :
    IsCriticalPoint Φ X ↔
      ∃ G ∈ VariationalAnalysis.innerLimitingSubdiff Φ X,
        ∃ N ∈ VariationalAnalysis.innerLimitingNormalCone
          (Matrix.stiefelMatrixSet (Fin n) (Fin r)) X, G + N = 0 := by
  rw [isCriticalPoint_iff, mem_riemSubdiff_iff, innerLimitingNormalCone_stiefelMatrixSet hX]
  refine ⟨fun ⟨_, G, hG, hgrad0⟩ ↦ ?_, fun ⟨G, hG, N, hN, hGN0⟩ ↦ ?_⟩
  · have hG_norm : G ∈ Matrix.stiefelNormalSubspace X :=
      (Matrix.stiefelCanonicalGrad_eq_zero_iff_mem_stiefelNormalSubspace hX G).mp hgrad0
    exact ⟨G, hG, -G, (Matrix.stiefelNormalSubspace X).neg_mem hG_norm, add_neg_cancel G⟩
  · have hG_eq : G = -N := eq_neg_of_add_eq_zero_left hGN0
    have hG_norm : G ∈ Matrix.stiefelNormalSubspace X :=
      hG_eq ▸ (Matrix.stiefelNormalSubspace X).neg_mem hN
    exact ⟨hX, G, hG,
      (Matrix.stiefelCanonicalGrad_eq_zero_iff_mem_stiefelNormalSubspace hX G).mpr hG_norm⟩

/-- Section 3, Remark after Definition 3.3 (`iclr2026_conference.tex:644–646`):
`IsCriticalPoint Φ X` is equivalent to
$0 \in \mathcal{P}_{\mathrm{T}_X \mathcal{M}}(\partial \Phi(X))$. -/
theorem isCriticalPoint_iff_stiefelTangentProj_eq_zero {n r : ℕ}
    (Φ : Matrix (Fin n) (Fin r) ℝ → EReal) {X : Matrix (Fin n) (Fin r) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) :
    IsCriticalPoint Φ X ↔
      ∃ G ∈ VariationalAnalysis.innerLimitingSubdiff Φ X, Matrix.stiefelTangentProj X G = 0 := by
  rw [isCriticalPoint_iff, mem_riemSubdiff_iff]
  refine ⟨fun ⟨_, G, hG, h0⟩ ↦ ⟨G, hG,
      (Matrix.stiefelCanonicalGrad_eq_zero_iff_stiefelTangentProj_eq_zero hX G).mp h0⟩,
    fun ⟨G, hG, h0⟩ ↦ ⟨hX, G, hG,
      (Matrix.stiefelCanonicalGrad_eq_zero_iff_stiefelTangentProj_eq_zero hX G).mpr h0⟩⟩

/-- Section 3, Definition 3.3 symmetric Lagrange multiplier characterization
(`iclr2026_conference.tex:638–642`): `IsCriticalPoint Φ X` holds iff there exist
$G \in \partial \Phi(X)$ and symmetric $\Lambda \in \mathbb{R}^{r \times r}$ with
$G = X \Lambda$ (in which case $\Lambda = G^\top X$). -/
theorem isCriticalPoint_iff_exists_symm_mul {n r : ℕ}
    (Φ : Matrix (Fin n) (Fin r) ℝ → EReal) {X : Matrix (Fin n) (Fin r) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) :
    IsCriticalPoint Φ X ↔
      ∃ G ∈ VariationalAnalysis.innerLimitingSubdiff Φ X,
        ∃ Λ : Matrix (Fin r) (Fin r) ℝ, Λ.IsSymm ∧ G = X * Λ := by
  rw [isCriticalPoint_iff, mem_riemSubdiff_iff]
  refine ⟨fun ⟨_, G, hG, h0⟩ ↦ ?_, fun ⟨G, hG, Λ, hΛ, hG_eq⟩ ↦ ?_⟩
  · obtain ⟨Λ, hΛ, hG_eq⟩ := Matrix.mem_stiefelNormalSubspace_iff.mp
      ((Matrix.stiefelCanonicalGrad_eq_zero_iff_mem_stiefelNormalSubspace hX G).mp h0)
    exact ⟨G, hG, Λ, hΛ, hG_eq⟩
  · exact ⟨hX, G, hG,
      (Matrix.stiefelCanonicalGrad_eq_zero_iff_mem_stiefelNormalSubspace hX G).mpr
        (Matrix.mem_stiefelNormalSubspace_iff.mpr ⟨Λ, hΛ, hG_eq⟩)⟩

end CriticalPoints

end Papers.arxiv_2304_03641
