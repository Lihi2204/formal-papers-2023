module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando León-Saavedra, M. del Carmen
   Listán-García, María Pilar Romero de la Rosa, "Classical theorems through convergence
   methods", arXiv:2307.02237, https://arxiv.org/abs/2307.02237. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02237.SchurDefs

/-!
# Section 4 Main Theorems: Swartz's Theorem and Schur's Lemma for Multiplier Series

Formalization of the main Schur-type multiplier-series theorems and errata counterexamples in
Section 4 (`\label{seccion4}`, lines 435–548) of `arXiv:2307.02237v1` (*Classical theorems through
convergence methods*):

* `ucSeries_eq_multiplierSeries_top` and `isClosed_multiplierSeries`: equivalence between
  unconditionally convergent series `UcSeries X` (`Summable`) and bounded-multiplier
  norm-convergent series `MultiplierSeries X ⊤` in any real Banach space `X` (Diestel, Chapter V;
  line 435), and norm-closedness of `{x : WucSeries X | x.1 ∈ MultiplierSeries X S}` in
  `WucSeries X`.
* `schur_summableMethodSeries_of_h2Weak_of_isLInftyGrothendieck`,
  `schur_summableMethodSeries_ordinary_of_isLInftyGrothendieck`, and
  `schur_multiplierSeries_ordinary_of_isLInftyGrothendieck`: for any real Banach space `X` and any
  $\ell_\infty$-Grothendieck subspace $c_0 \subseteq S \subseteq \ell_\infty$, pointwise
  convergence of the $S$-multiplier evaluations for every $a \in S$ under `(h2)` and `(h3)` implies
  norm convergence of $(x^n)$ in $(X(c_0), \|\cdot\|_s)$ (`WucSeries X`).
* `swartz_1983_schur_ucSeries`: specialization to $S = \ell_\infty$ via Phillips's Lemma
  (`SequenceSpace.isLInftyGrothendieck_lp_infty`).
* `schur_multiplierSeries_matrix_of_isLInftyGrothendieck` and
  `schur_multiplierSeries_almost_of_isLInftyGrothendieck`: matrix summability and uniform almost
  convergence Schur theorems in `WucSeries X` with zero norm-boundedness assumptions on $(x^n)$
  and zero regularity assumptions on $A$.
* `exists_wucSeries_not_summable_linfty`, `exists_almostConvergent_multiplier_not_tendsto`, and
  `exists_statisticallyConvergent_multiplier_not_tendsto`: counterexamples to literal hypotheses
  and conclusion mode of Theorem 4.4.

## Source correspondence

* Section 4 (`main.tex:435-443`): `ucSeries_eq_multiplierSeries_top`, `isClosed_multiplierSeries`.
* Section 4, Theorem 4.1 (`\label{swartz}`, `main.tex:445-450`): `swartz_1983_schur_ucSeries`.
* Section 4, Theorem 4.4 (`\label{main}`, `main.tex:535-541`):
  `schur_summableMethodSeries_of_h2Weak_of_isLInftyGrothendieck`,
  `schur_summableMethodSeries_ordinary_of_isLInftyGrothendieck`,
  `schur_multiplierSeries_ordinary_of_isLInftyGrothendieck`,
  `schur_multiplierSeries_matrix_of_isLInftyGrothendieck`,
  `schur_multiplierSeries_almost_of_isLInftyGrothendieck`,
  `exists_wucSeries_not_summable_linfty`, `exists_almostConvergent_multiplier_not_tendsto`,
  `exists_statisticallyConvergent_multiplier_not_tendsto`.

## Formalization Notes

* Theorem 4.4: requires multiplier-series membership
  `(x n).1 ∈ MultiplierSeries X S` (or `SummableMethodSeries X S R`) rather than
  `(x n) ∈ WucSeries X` alone (`exists_wucSeries_not_summable_linfty`), and for generalized
  summability methods weaker than ordinary convergence `(x n)` `R`-converges rather than
  norm-converging in `WucSeries X` (`exists_almostConvergent_multiplier_not_tendsto`,
  `exists_statisticallyConvergent_multiplier_not_tendsto`). See `README.md#formalization-notes`.
-/

@[expose] public section

open Bornology Filter PaperLib Set Topology
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2307_02237

/-! ### Equivalence of `UcSeries X` and `MultiplierSeries X ⊤` and Closedness -/

section UcMultiplierEquiv

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma norm_sum_le_two_mul_of_subset_norm_le {t : Finset ℕ} {x : ℕ → X} {b : ℕ → ℝ} {δ : ℝ}
    (hb : ∀ k ∈ t, |b k| ≤ 1) (ht : ∀ s : Finset ℕ, s ⊆ t → ‖∑ k ∈ s, x k‖ ≤ δ) :
    ‖∑ k ∈ t, b k • x k‖ ≤ 2 * δ := by
  classical
  obtain ⟨f, hf_norm, hf_eq⟩ := exists_dual_vector'' ℝ (∑ k ∈ t, b k • x k)
  let tPos : Finset ℕ := t.filter fun k ↦ 0 ≤ f (x k)
  let tNeg : Finset ℕ := t.filter fun k ↦ f (x k) < 0
  have hpos_sum : ∑ k ∈ tPos, |f (x k)| ≤ δ := by
    have heq : ∑ k ∈ tPos, |f (x k)| = f (∑ k ∈ tPos, x k) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun k hk ↦ abs_of_nonneg (Finset.mem_filter.mp hk).2
    rw [heq]
    calc f (∑ k ∈ tPos, x k) ≤ ‖f (∑ k ∈ tPos, x k)‖ := le_abs_self _
      _ ≤ ‖f‖ * ‖∑ k ∈ tPos, x k‖ := f.le_opNorm _
      _ ≤ 1 * δ :=
          mul_le_mul hf_norm (ht tPos (Finset.filter_subset _ t)) (norm_nonneg _) zero_le_one
      _ = δ := one_mul δ
  have hneg_sum : ∑ k ∈ tNeg, |f (x k)| ≤ δ := by
    have heq : ∑ k ∈ tNeg, |f (x k)| = -f (∑ k ∈ tNeg, x k) := by
      rw [map_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ abs_of_neg (Finset.mem_filter.mp hk).2
    rw [heq]
    calc -f (∑ k ∈ tNeg, x k) ≤ ‖f (∑ k ∈ tNeg, x k)‖ := neg_le_abs _
      _ ≤ ‖f‖ * ‖∑ k ∈ tNeg, x k‖ := f.le_opNorm _
      _ ≤ 1 * δ :=
          mul_le_mul hf_norm (ht tNeg (Finset.filter_subset _ t)) (norm_nonneg _) zero_le_one
      _ = δ := one_mul δ
  have hsplit : ∑ k ∈ t, |f (x k)| = (∑ k ∈ tPos, |f (x k)|) + ∑ k ∈ tNeg, |f (x k)| := by
    dsimp [tPos, tNeg]
    have hnot : (t.filter fun k ↦ f (x k) < 0) = t.filter fun k ↦ ¬ 0 ≤ f (x k) := by
      ext k; simp [not_le]
    rw [hnot, Finset.sum_filter_add_sum_filter_not]
  rw [show ‖∑ k ∈ t, b k • x k‖ = f (∑ k ∈ t, b k • x k) by simpa using hf_eq.symm, map_sum]
  calc ∑ k ∈ t, f (b k • x k)
      ≤ ∑ k ∈ t, |f (b k • x k)| := Finset.sum_le_sum fun _ _ ↦ le_abs_self _
    _ ≤ ∑ k ∈ t, |f (x k)| := Finset.sum_le_sum fun k hk ↦ by
        rw [map_smul, smul_eq_mul, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hb k hk)
    _ ≤ 2 * δ := by linarith

/-- Finite-set bounded-multiplier bound for `WucSeries X`:
`‖∑ k ∈ t, a k • x.1 k‖ ≤ ‖a‖ * ‖x‖` for every `t : Finset ℕ` and `a : lp (fun _ : ℕ ↦ ℝ) ∞`. -/
theorem WucSeries.norm_sum_finset_lp_le (x : WucSeries X) (a : lp (fun _ : ℕ ↦ ℝ) ∞)
    (t : Finset ℕ) :
    ‖∑ k ∈ t, a k • x.1 k‖ ≤ ‖a‖ * ‖x‖ := by
  rcases eq_or_lt_of_le (norm_nonneg a) with ha0 | hapos
  · simp [norm_eq_zero.mp ha0.symm]
  · let b : ℕ → ℝ := fun k ↦ a k / ‖a‖
    have hb : ∀ k ∈ t, |b k| ≤ 1 := fun k _ ↦ by
      dsimp only [b]
      rw [abs_div, abs_of_pos hapos, div_le_one hapos, ← Real.norm_eq_abs]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero a k
    have hrew : ∑ k ∈ t, a k • x.1 k = ‖a‖ • ∑ k ∈ t, b k • x.1 k := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [b]; rw [smul_smul, mul_div_cancel₀ _ hapos.ne']
    rw [hrew, norm_smul, Real.norm_of_nonneg hapos.le]
    exact mul_le_mul_of_nonneg_left (x.norm_sum_finset_le t hb) hapos.le

/-- Coordinate evaluation of a finite sum in `WucSeries X`. -/
theorem WucSeries.val_sum {ι : Type*} (s : Finset ι) (f : ι → WucSeries X) (k : ℕ) :
    (∑ i ∈ s, f i).1 k = ∑ i ∈ s, (f i).1 k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

omit [NormedSpace ℝ X] in
/-- Finite-sum closure of `Summable` in an additive topological commutative group. -/
private lemma summable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → X}
    (hf : ∀ i ∈ s, Summable (f i)) :
    Summable (fun k : ℕ ↦ ∑ i ∈ s, f i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    exact (h1.add h2).congr fun k ↦ (Finset.sum_insert (f := fun j ↦ f j k) hi).symm

/-- Finite-sum closure of `MultiplierSeries X S` in `WucSeries X`. -/
private lemma multiplierSeries_finset_sum {ι : Type*}
    {S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} (s : Finset ι) {f : ι → WucSeries X}
    (hf : ∀ i ∈ s, (f i).1 ∈ MultiplierSeries X S) :
    (∑ i ∈ s, f i).1 ∈ MultiplierSeries X S := fun a ha ↦ by
  refine (summable_finset_sum s fun i hi ↦ hf i hi a ha).congr fun k ↦ ?_
  rw [WucSeries.val_sum, Finset.smul_sum]

/-- In any real Banach space `X`, a series is unconditionally (norm) summable if and only if every
bounded real multiplier sequence `a ∈ ℓ^∞(ℕ, ℝ)` produces a norm-summable series
`∑ k, a k • x k` (Diestel, Chapter V; line 435). -/
theorem ucSeries_eq_multiplierSeries_top [CompleteSpace X] :
    UcSeries X = MultiplierSeries X ⊤ := by
  ext x
  rw [mem_ucSeries_iff, mem_multiplierSeries_iff]
  constructor
  · intro hx a _
    refine cauchySeq_finset_iff_vanishing_norm.mpr (fun ε hε ↦ ?_) |>
      cauchySeq_tendsto_of_complete |> fun ⟨L, hL⟩ ↦ ⟨L, hL⟩
    have hpos : 0 < 2 * (‖a‖ + 1) := by positivity
    obtain ⟨s₀, hs₀⟩ := cauchySeq_finset_iff_vanishing_norm.mp hx.hasSum.cauchySeq
      (ε / (2 * (‖a‖ + 1))) (div_pos hε hpos)
    refine ⟨s₀, fun t ht ↦ ?_⟩
    by_cases ha0 : ‖a‖ = 0
    · have hzero : a = 0 := norm_eq_zero.mp ha0
      simp [hzero, hε]
    · have hapos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha0)
      let b : ℕ → ℝ := fun k ↦ a k / ‖a‖
      have hb : ∀ k ∈ t, |b k| ≤ 1 := fun k _ ↦ by
        dsimp only [b]
        rw [abs_div, abs_of_pos hapos, div_le_one hapos, ← Real.norm_eq_abs]
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero a k
      have hrew : ∑ k ∈ t, a k • x k = ‖a‖ • ∑ k ∈ t, b k • x k := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          dsimp only [b]; rw [smul_smul, mul_div_cancel₀ _ hapos.ne']
      have ht_le : ‖∑ k ∈ t, b k • x k‖ ≤ 2 * (ε / (2 * (‖a‖ + 1))) :=
        norm_sum_le_two_mul_of_subset_norm_le hb fun s hs ↦ (hs₀ s (Disjoint.mono_left hs ht)).le
      rw [hrew, norm_smul, Real.norm_of_nonneg hapos.le]
      calc ‖a‖ * ‖∑ k ∈ t, b k • x k‖
          ≤ ‖a‖ * (2 * (ε / (2 * (‖a‖ + 1)))) := mul_le_mul_of_nonneg_left ht_le hapos.le
        _ < (‖a‖ + 1) * (2 * (ε / (2 * (‖a‖ + 1)))) :=
            mul_lt_mul_of_pos_right (lt_add_one ‖a‖) (by positivity)
        _ = ε := by rw [← mul_assoc, mul_comm (‖a‖ + 1) 2, mul_div_cancel₀ ε hpos.ne']
  · intro h
    let ones : lp (fun _ : ℕ ↦ ℝ) ∞ := ⟨fun _ ↦ 1, memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩
    simpa [ones] using h ones trivial

/-- For any real Banach space `X` and subspace `S ≤ ℓ^∞(ℕ, ℝ)`, the set
`{x : WucSeries X | x.1 ∈ MultiplierSeries X S}` is closed in `(WucSeries X, ‖·‖_s)`. -/
theorem isClosed_multiplierSeries [CompleteSpace X]
    (S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) :
    IsClosed {x : WucSeries X | x.1 ∈ MultiplierSeries X S} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x₀ hu hlim a ha
  refine cauchySeq_finset_iff_vanishing_norm.mpr (fun ε hε ↦ ?_) |>
    cauchySeq_tendsto_of_complete |> fun ⟨L, hL⟩ ↦ ⟨L, hL⟩
  have hpos : 0 < ‖a‖ + 1 := by positivity
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim (ε / (2 * (‖a‖ + 1))) (by positivity)
  obtain ⟨s₀, hs₀⟩ := cauchySeq_finset_iff_vanishing_norm.mp (hu M a ha).hasSum.cauchySeq
    (ε / 2) (half_pos hε)
  refine ⟨s₀, fun t ht ↦ ?_⟩
  have hdiff_lt : ‖u M - x₀‖ < ε / (2 * (‖a‖ + 1)) := by simpa [dist_eq_norm] using hM M le_rfl
  have hdiff_sum : ‖∑ k ∈ t, a k • (x₀.1 k - (u M).1 k)‖ < ε / 2 := by
    have hle : ‖∑ k ∈ t, a k • (x₀ - u M).1 k‖ ≤ ‖a‖ * ‖x₀ - u M‖ :=
      (x₀ - u M).norm_sum_finset_lp_le a t
    have hnorm_symm : ‖x₀ - u M‖ = ‖u M - x₀‖ := norm_sub_rev x₀ (u M)
    calc ‖∑ k ∈ t, a k • (x₀.1 k - (u M).1 k)‖
        = ‖∑ k ∈ t, a k • (x₀ - u M).1 k‖ := rfl
      _ ≤ ‖a‖ * ‖u M - x₀‖ := hnorm_symm ▸ hle
      _ ≤ (‖a‖ + 1) * ‖u M - x₀‖ :=
          mul_le_mul_of_nonneg_right (lt_add_one ‖a‖).le (norm_nonneg _)
      _ < (‖a‖ + 1) * (ε / (2 * (‖a‖ + 1))) := mul_lt_mul_of_pos_left hdiff_lt hpos
      _ = ε / 2 := by field_simp
  have hrew : ∑ k ∈ t, a k • x₀.1 k =
      (∑ k ∈ t, a k • (u M).1 k) + ∑ k ∈ t, a k • (x₀.1 k - (u M).1 k) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_add, add_sub_cancel]
  rw [hrew]
  exact (norm_add_le _ _).trans_lt ((add_lt_add (hs₀ t ht) hdiff_sum).trans_eq (add_halves ε))

/-- Norm bound `‖∑' k, a k • x.1 k‖ ≤ ‖a‖ * ‖x‖` for `x.1 ∈ MultiplierSeries X S`. -/
theorem norm_tsum_multiplier_le {S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    {x : WucSeries X} (hx : x.1 ∈ MultiplierSeries X S) {a : lp (fun _ : ℕ ↦ ℝ) ∞} (ha : a ∈ S) :
    ‖∑' k : ℕ, a k • x.1 k‖ ≤ ‖a‖ * ‖x‖ :=
  le_of_tendsto (hx a ha).hasSum.tendsto_sum_nat.norm
    (Eventually.of_forall fun n ↦ x.norm_sum_range_lp_le a n)

end UcMultiplierEquiv

/-! ### Theorem 4.4 (Ordinary Convergence) and Theorem 4.1 (Swartz 1983) -/

section SchurOrdinaryAndSwartz

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma exists_strictMono_pair_of_not_cauchySeq {Y : Type*} [PseudoMetricSpace Y]
    {x : ℕ → Y} (hnc : ¬ CauchySeq x) :
    ∃ ε > 0, ∃ p q : ℕ → ℕ, StrictMono p ∧ StrictMono q ∧
      ∀ j : ℕ, ε ≤ dist (x (p j)) (x (q j)) := by
  rw [Metric.cauchySeq_iff] at hnc
  push Not at hnc
  obtain ⟨ε, hε, hbad⟩ := hnc
  have hstep : ∀ N : ℕ, ∃ a b : ℕ, N < a ∧ N < b ∧ ε ≤ dist (x a) (x b) := fun N ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := hbad (N + 1)
    exact ⟨a, b, Nat.lt_of_succ_le ha, Nat.lt_of_succ_le hb, hab⟩
  choose f g hfg using hstep
  let pair : ℕ → ℕ × ℕ := Nat.rec (f 0, g 0) fun _ pq ↦
    let M := max pq.1 pq.2
    (f M, g M)
  refine ⟨ε, hε, fun j ↦ (pair j).1, fun j ↦ (pair j).2,
    strictMono_nat_of_lt_succ fun j ↦ ?_, strictMono_nat_of_lt_succ fun j ↦ ?_, fun j ↦ ?_⟩
  · exact (le_max_left (pair j).1 (pair j).2).trans_lt (hfg (max (pair j).1 (pair j).2)).1
  · exact (le_max_right (pair j).1 (pair j).2).trans_lt (hfg (max (pair j).1 (pair j).2)).2.1
  · cases j with
    | zero => exact (hfg 0).2.2
    | succ j => exact (hfg (max (pair j).1 (pair j).2)).2.2

private lemma exists_dual_tsum_gt_of_lt_norm_wucSeries {w : WucSeries X} {c : ℝ} (hc : c < ‖w‖) :
    ∃ f : StrongDual ℝ X, ‖f‖ ≤ 1 ∧ c < ∑' k : ℕ, |f (w.1 k)| := by
  by_contra! hall
  exact not_le_of_gt hc (WucSeries.norm_le_of_forall_dual_tsum_le hall)

/-- Let `X` be a real Banach space, `ρ` a regular scalar summability method on `ℝ`, `R` a linear
summability method on `X` satisfying weak compatibility `SatisfiesH2Weak ρ R` and boundedness
`SatisfiesH3 R`, and `S` an `ℓ^∞`-Grothendieck subspace of `ℓ^∞(ℕ, ℝ)` containing `c₀`. If
`x : ℕ → WucSeries X` satisfies `(x n).1 ∈ SummableMethodSeries X S R` for every `n` and for every
`a : S` the `R`-multiplier evaluations `Σ_{x n}(a)` converge in norm in `X`, then `x` converges in
`(WucSeries X, ‖·‖_s)`. -/
theorem schur_summableMethodSeries_of_h2Weak_of_isLInftyGrothendieck [CompleteSpace X]
    {ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ} (hρ : IsRegularMethod ρ)
    {R : (ℕ → X) →ₗ.[ℝ] X} (h2 : SatisfiesH2Weak ρ R) (h3 : SatisfiesH3 R)
    {S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hc0 : Set.range (ZeroAtInftyContinuousMap.toLpInfty ℝ (α := ℕ) (E := ℝ)) ⊆ S)
    (hGroth : SequenceSpace.IsLInftyGrothendieck hc0)
    (x : ℕ → WucSeries X) (hx : ∀ n : ℕ, (x n).1 ∈ SummableMethodSeries X S R)
    (hlim : ∀ a : S, ∃ y : X, Tendsto (fun n : ℕ ↦ sigmaOp R h3 (x n) (hx n) a) atTop (𝓝 y)) :
    ∃ x₀ : WucSeries X, Tendsto x atTop (𝓝 x₀) := by
  have hcauchy : CauchySeq x := by
    by_contra hnc
    obtain ⟨ε, hε, p, q, hp, hq, hpq⟩ := exists_strictMono_pair_of_not_cauchySeq hnc
    have hgt : ∀ j : ℕ, ε / 2 < ‖x (p j) - x (q j)‖ := fun j ↦
      (half_lt_self hε).trans_le (by simpa [dist_eq_norm] using hpq j)
    choose f hf_norm hf_sum using fun j ↦ exists_dual_tsum_gt_of_lt_norm_wucSeries (hgt j)
    have hsub_mem : ∀ j : ℕ, (x (p j) - x (q j)).1 ∈ SummableMethodSeries X S R := fun j a ha ↦ by
      obtain ⟨Lp, hLp⟩ := hx (p j) a ha
      obtain ⟨Lq, hLq⟩ := hx (q j) a ha
      exact ⟨Lp - Lq, rConvergesTo_congr (hLp.sub hLq) fun n ↦ by
        simp [smul_sub, Finset.sum_sub_distrib]⟩
    let φ : ℕ → StrongDual ℝ S := fun j ↦
      (f j).comp (sigmaOp R h3 (x (p j) - x (q j)) (hsub_mem j))
    have hφ_lim : ∀ a : S, Tendsto (fun j : ℕ ↦ φ j a) atTop (𝓝 0) := fun a ↦ by
      obtain ⟨y, hy⟩ := hlim a
      have hdiff_lim : Tendsto
          (fun j : ℕ ↦ sigmaOp R h3 (x (p j)) (hx (p j)) a -
            sigmaOp R h3 (x (q j)) (hx (q j)) a) atTop (𝓝 0) := by
        simpa [sub_self] using (hy.comp hp.tendsto_atTop).sub (hy.comp hq.tendsto_atTop)
      have hnorm_lim : Tendsto
          (fun j : ℕ ↦ ‖sigmaOp R h3 (x (p j)) (hx (p j)) a -
            sigmaOp R h3 (x (q j)) (hx (q j)) a‖) atTop (𝓝 0) := by
        simpa using hdiff_lim.norm
      refine squeeze_zero_norm (fun j ↦ ?_) hnorm_lim
      dsimp only [φ, ContinuousLinearMap.comp_apply]
      rw [sigmaOp_sub R h3 (x (p j)) (x (q j)) (hx (p j)) (hx (q j)) (hsub_mem j), sub_apply]
      calc ‖f j (sigmaOp R h3 (x (p j)) (hx (p j)) a - sigmaOp R h3 (x (q j)) (hx (q j)) a)‖
          ≤ ‖f j‖ * ‖sigmaOp R h3 (x (p j)) (hx (p j)) a - sigmaOp R h3 (x (q j)) (hx (q j)) a‖ :=
            (f j).le_opNorm _
        _ ≤ 1 * ‖sigmaOp R h3 (x (p j)) (hx (p j)) a - sigmaOp R h3 (x (q j)) (hx (q j)) a‖ :=
            mul_le_mul_of_nonneg_right (hf_norm j) (norm_nonneg _)
        _ = ‖sigmaOp R h3 (x (p j)) (hx (p j)) a - sigmaOp R h3 (x (q j)) (hx (q j)) a‖ :=
            one_mul _
    have htsum_zero := hGroth.tendsto_tsum_norm_single_zero hφ_lim
    have htsum_eq : ∀ j : ℕ,
        (∑' k : ℕ, ‖φ j ⟨lp.single ∞ k 1, SequenceSpace.lp_single_mem_of_c0_subset hc0 k⟩‖) =
          ∑' k : ℕ, |f j ((x (p j) - x (q j)).1 k)| := fun j ↦ by
      refine tsum_congr fun k ↦ ?_
      dsimp only [φ, ContinuousLinearMap.comp_apply]
      rw [sigmaOp_apply_single_of_h2Weak hρ h2 h3 hc0 (x (p j) - x (q j)) (hsub_mem j) k,
        Real.norm_eq_abs]
    have hzero' : Tendsto (fun j : ℕ ↦ ∑' k : ℕ, |f j ((x (p j) - x (q j)).1 k)|) atTop (𝓝 0) :=
      htsum_zero.congr htsum_eq
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hzero' (ε / 2) (half_pos hε)
    have hlt_dist : dist (∑' k : ℕ, |f J ((x (p J) - x (q J)).1 k)|) 0 < ε / 2 := hJ J le_rfl
    have hge : 0 ≤ ∑' k : ℕ, |f J ((x (p J) - x (q J)).1 k)| := tsum_nonneg fun _ ↦ abs_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hge] at hlt_dist
    exact not_lt_of_ge hlt_dist.le (hf_sum J)
  exact cauchySeq_tendsto_of_complete hcauchy

/-- Strengthened limit-membership corollary when `R` also has closed bounded graph: under
`SatisfiesH2Weak ρ R`, `SatisfiesH3 R`, and `HasClosedBoundedGraph R`, the `WucSeries X` limit `x₀`
also satisfies `x₀.1 ∈ SummableMethodSeries X S R`. -/
theorem schur_summableMethodSeries_ordinary_of_isLInftyGrothendieck [CompleteSpace X]
    {ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ} (hρ : IsRegularMethod ρ)
    {R : (ℕ → X) →ₗ.[ℝ] X} (h2 : SatisfiesH2Weak ρ R) (h3 : SatisfiesH3 R)
    (hclosedR : HasClosedBoundedGraph R)
    {S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hc0 : Set.range (ZeroAtInftyContinuousMap.toLpInfty ℝ (α := ℕ) (E := ℝ)) ⊆ S)
    (hGroth : SequenceSpace.IsLInftyGrothendieck hc0)
    (x : ℕ → WucSeries X) (hx : ∀ n : ℕ, (x n).1 ∈ SummableMethodSeries X S R)
    (hlim : ∀ a : S, ∃ y : X, Tendsto (fun n : ℕ ↦ sigmaOp R h3 (x n) (hx n) a) atTop (𝓝 y)) :
    ∃ x₀ : WucSeries X, x₀.1 ∈ SummableMethodSeries X S R ∧ Tendsto x atTop (𝓝 x₀) := by
  obtain ⟨x₀, hx₀_lim⟩ := schur_summableMethodSeries_of_h2Weak_of_isLInftyGrothendieck
    hρ h2 h3 hc0 hGroth x hx hlim
  have hclosed := isClosed_summableMethodSeries_of_h3_closed (S := S) h3 hclosedR
  exact ⟨x₀, hclosed.mem_of_tendsto hx₀_lim (Eventually.of_forall hx), hx₀_lim⟩

/-- Let `X` be a real Banach space and `S` an `ℓ^∞`-Grothendieck subspace of `ℓ^∞(ℕ, ℝ)` containing
`c₀`. If `x : ℕ → WucSeries X` satisfies `(x n).1 ∈ MultiplierSeries X S` for all `n` and
`n ↦ ∑' k, a k • (x n).1 k` converges in norm in `X` for every `a ∈ S`, then `x` converges in
`(WucSeries X, ‖·‖_s)` to a limit `x₀` with `x₀.1 ∈ MultiplierSeries X S`. -/
theorem schur_multiplierSeries_ordinary_of_isLInftyGrothendieck [CompleteSpace X]
    {S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hc0 : Set.range (ZeroAtInftyContinuousMap.toLpInfty ℝ (α := ℕ) (E := ℝ)) ⊆ S)
    (hGroth : SequenceSpace.IsLInftyGrothendieck hc0)
    (x : ℕ → WucSeries X) (hx : ∀ n : ℕ, (x n).1 ∈ MultiplierSeries X S)
    (hlim : ∀ a ∈ S, ∃ y : X, Tendsto (fun n : ℕ ↦ ∑' k : ℕ, a k • (x n).1 k) atTop (𝓝 y)) :
    ∃ x₀ : WucSeries X, x₀.1 ∈ MultiplierSeries X S ∧ Tendsto x atTop (𝓝 x₀) := by
  have hx_ord : ∀ n : ℕ, (x n).1 ∈ SummableMethodSeries X S (ordinaryMethod X) := fun n ↦
    multiplierSeries_subset_summableMethodSeries isRegularMethod_ordinaryMethod (hx n)
  have hlim_op : ∀ a : S, ∃ y : X,
      Tendsto (fun n : ℕ ↦ sigmaOp (ordinaryMethod X) satisfiesH3_ordinaryMethod
        (x n) (hx_ord n) a) atTop (𝓝 y) := fun a ↦ by
    obtain ⟨y, hy⟩ := hlim a.1 a.2
    refine ⟨y, hy.congr fun n ↦ ?_⟩
    exact (sigmaOp_apply_eq_tsum isRegularMethod_ordinaryMethod satisfiesH3_ordinaryMethod
      (x n) (hx_ord n) a (hx n a.1 a.2)).symm
  obtain ⟨x₀, hx₀_lim⟩ := schur_summableMethodSeries_of_h2Weak_of_isLInftyGrothendieck
    isRegularMethod_ordinaryMethod satisfiesH2Weak_ordinaryMethod satisfiesH3_ordinaryMethod
    hc0 hGroth x hx_ord hlim_op
  exact ⟨x₀, (isClosed_multiplierSeries S).mem_of_tendsto hx₀_lim (Eventually.of_forall hx),
    hx₀_lim⟩

/-- Swartz's Schur theorem for unconditionally convergent series: let `X` be a real Banach space and
`x : ℕ → WucSeries X` a sequence with `(x n).1 ∈ UcSeries X` for every `n`. If for every
`a ∈ ℓ^∞(ℕ, ℝ)` the limit `lim_{n → ∞} ∑' k, a k • (x n).1 k` exists in `X`, then there exists
`x₀ : WucSeries X` with `x₀.1 ∈ UcSeries X` such that `lim_{n → ∞} ‖x n - x₀‖ = 0`. -/
theorem swartz_1983_schur_ucSeries [CompleteSpace X]
    (x : ℕ → WucSeries X) (hx : ∀ n : ℕ, (x n).1 ∈ UcSeries X)
    (hlim : ∀ a : lp (fun _ : ℕ ↦ ℝ) ∞,
      ∃ y : X, Tendsto (fun n : ℕ ↦ ∑' k : ℕ, a k • (x n).1 k) atTop (𝓝 y)) :
    ∃ x₀ : WucSeries X, x₀.1 ∈ UcSeries X ∧ Tendsto x atTop (𝓝 x₀) := by
  have hx_mult : ∀ n : ℕ, (x n).1 ∈ MultiplierSeries X ⊤ := fun n ↦
    ucSeries_eq_multiplierSeries_top (X := X) ▸ hx n
  obtain ⟨x₀, hx₀_mult, hx₀_lim⟩ := schur_multiplierSeries_ordinary_of_isLInftyGrothendieck
    (S := ⊤) (fun _ _ ↦ trivial) (SequenceSpace.isLInftyGrothendieck_lp_infty ℝ)
    x hx_mult (fun a _ ↦ hlim a)
  exact ⟨x₀, ucSeries_eq_multiplierSeries_top (X := X) ▸ hx₀_mult, hx₀_lim⟩

end SchurOrdinaryAndSwartz

/-! ### Theorem 4.4 for Regular Matrix Summability and Uniform Almost Convergence -/

section SchurMatrixAndAlmost

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma multiplier_tsum_finset_sum {ι : Type*}
    {S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} (s : Finset ι) {f : ι → WucSeries X}
    (hf : ∀ i ∈ s, (f i).1 ∈ MultiplierSeries X S) {a : lp (fun _ : ℕ ↦ ℝ) ∞} (ha : a ∈ S) :
    (∑' k : ℕ, a k • (∑ i ∈ s, f i).1 k) = ∑ i ∈ s, ∑' k : ℕ, a k • (f i).1 k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s) a ha
    have h2 := multiplierSeries_finset_sum s (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) a ha
    have hcongr : (fun k : ℕ ↦ a k • (∑ j ∈ insert i s, f j).1 k) =
        fun k : ℕ ↦ a k • (f i).1 k + a k • (∑ j ∈ s, f j).1 k :=
      funext fun k ↦ by simp [Finset.sum_insert hi, smul_add]
    rw [hcongr, h1.tsum_add h2, ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi]

/-- Let `X` be a real Banach space, `A` an infinite real matrix, and `S` an `ℓ^∞`-Grothendieck
subspace of `ℓ^∞(ℕ, ℝ)` containing `c₀`. If `x : ℕ → WucSeries X` satisfies
`(x n).1 ∈ MultiplierSeries X S` for all `n` and for every `a ∈ S` the multiplier sums
`n ↦ ∑' k, a k • (x n).1 k` are `A`-convergent (`matrixMethod A X`), then `x` is `A`-convergent in
`WucSeries X` to a limit `x₀` with `x₀.1 ∈ MultiplierSeries X S`. -/
theorem schur_multiplierSeries_matrix_of_isLInftyGrothendieck
    {A : ℕ → ℕ → ℝ}
    {S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hc0 : Set.range (ZeroAtInftyContinuousMap.toLpInfty ℝ (α := ℕ) (E := ℝ)) ⊆ S)
    (hGroth : SequenceSpace.IsLInftyGrothendieck hc0)
    (x : ℕ → WucSeries X)
    (hx : ∀ n : ℕ, (x n).1 ∈ MultiplierSeries X S)
    (hlim : ∀ a ∈ S, ∃ y : X, RConvergesTo (matrixMethod A X)
      (fun n : ℕ ↦ ∑' k : ℕ, a k • (x n).1 k) y) :
    ∃ x₀ : WucSeries X, x₀.1 ∈ MultiplierSeries X S ∧
      RConvergesTo (matrixMethod A (WucSeries X)) x x₀ := by
  have hterm_mem : ∀ i j : ℕ, (A i j • x j).1 ∈ MultiplierSeries X S := fun i j a ha ↦ by
    simpa [WucSeries.val_smul, Pi.smul_apply, smul_comm (a _)] using (hx j a ha).const_smul (A i j)
  have hpart_mem : ∀ i N : ℕ, (∑ j ∈ Finset.range N, A i j • x j).1 ∈ MultiplierSeries X S :=
    fun i N ↦ multiplierSeries_finset_sum (Finset.range N) fun j _ ↦ hterm_mem i j
  have hpart_tsum : ∀ (i N : ℕ) {a : lp (fun _ : ℕ ↦ ℝ) ∞} (_ : a ∈ S),
      (∑' k : ℕ, a k • (∑ j ∈ Finset.range N, A i j • x j).1 k) =
        ∑ j ∈ Finset.range N, A i j • ∑' k : ℕ, a k • (x j).1 k := by
    intro i N a ha
    rw [multiplier_tsum_finset_sum (Finset.range N) (fun j _ ↦ hterm_mem i j) ha]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsm : (fun k : ℕ ↦ a k • (A i j • x j).1 k) =
        fun k : ℕ ↦ A i j • (a k • (x j).1 k) :=
      funext fun k ↦ smul_comm (a k) (A i j) ((x j).1 k)
    rw [hsm, tsum_const_smul'' (A i j)]
  have hrow_exists : ∀ i : ℕ, ∃ σi : WucSeries X, σi.1 ∈ MultiplierSeries X S ∧
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, A i j • x j) atTop (𝓝 σi) := by
    intro i
    refine schur_multiplierSeries_ordinary_of_isLInftyGrothendieck hc0 hGroth
      (fun N ↦ ∑ j ∈ Finset.range N, A i j • x j) (hpart_mem i) fun a ha ↦ ?_
    obtain ⟨y, hy⟩ := hlim a ha
    obtain ⟨τ, hτ_row, -⟩ := (rConvergesTo_matrixMethod_iff A _ y).mp hy
    exact ⟨τ i, (hτ_row i).congr fun N ↦ (hpart_tsum i N ha).symm⟩
  choose σ hσ_mem hσ_tendsto using hrow_exists
  have htsum_cont : ∀ {u : ℕ → WucSeries X} {u₀ : WucSeries X}
      (hu : ∀ m : ℕ, (u m).1 ∈ MultiplierSeries X S) (hu₀ : u₀.1 ∈ MultiplierSeries X S)
      (hut : Tendsto u atTop (𝓝 u₀)) {a : lp (fun _ : ℕ ↦ ℝ) ∞} (ha : a ∈ S),
      Tendsto (fun m : ℕ ↦ ∑' k : ℕ, a k • (u m).1 k) atTop (𝓝 (∑' k : ℕ, a k • u₀.1 k)) := by
    intro u u₀ hu hu₀ hut a ha
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpos : 0 < ‖a‖ + 1 := by positivity
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hut (ε / (‖a‖ + 1)) (div_pos hε hpos)
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub_mem : (u m - u₀).1 ∈ MultiplierSeries X S :=
      fun b hb ↦ ((hu m b hb).sub (hu₀ b hb)).congr fun k ↦ by simp [smul_sub]
    have hsub_eq : (∑' k : ℕ, a k • (u m).1 k) - (∑' k : ℕ, a k • u₀.1 k) =
        ∑' k : ℕ, a k • (u m - u₀).1 k := by
      rw [← (hu m a ha).tsum_sub (hu₀ a ha)]
      exact tsum_congr fun k ↦ by simp [smul_sub]
    rw [hsub_eq]
    have hle := norm_tsum_multiplier_le hsub_mem ha
    have hlt : ‖u m - u₀‖ < ε / (‖a‖ + 1) := by simpa [dist_eq_norm] using hM m hm
    calc ‖∑' k : ℕ, a k • (u m - u₀).1 k‖
        ≤ ‖a‖ * ‖u m - u₀‖ := hle
      _ ≤ (‖a‖ + 1) * ‖u m - u₀‖ :=
          mul_le_mul_of_nonneg_right (lt_add_one ‖a‖).le (norm_nonneg _)
      _ < (‖a‖ + 1) * (ε / (‖a‖ + 1)) := mul_lt_mul_of_pos_left hlt hpos
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  have hσ_lim : ∀ a ∈ S, ∃ y : X, Tendsto (fun i : ℕ ↦ ∑' k : ℕ, a k • (σ i).1 k) atTop (𝓝 y) := by
    intro a ha
    obtain ⟨y, hy⟩ := hlim a ha
    obtain ⟨τ, hτ_row, hτ_lim⟩ := (rConvergesTo_matrixMethod_iff A _ y).mp hy
    refine ⟨y, hτ_lim.congr fun i ↦ ?_⟩
    have h1 := htsum_cont (hpart_mem i) (hσ_mem i) (hσ_tendsto i) ha
    have h2 : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, a k • (∑ j ∈ Finset.range N, A i j • x j).1 k)
        atTop (𝓝 (τ i)) := (hτ_row i).congr fun N ↦ (hpart_tsum i N ha).symm
    exact tendsto_nhds_unique h2 h1
  obtain ⟨x₀, hx₀_mem, hx₀_lim⟩ := schur_multiplierSeries_ordinary_of_isLInftyGrothendieck
    hc0 hGroth σ hσ_mem hσ_lim
  exact ⟨x₀, hx₀_mem, (rConvergesTo_matrixMethod_iff _ _ _).mpr ⟨σ, hσ_tendsto, hx₀_lim⟩⟩

/-- Let `X` be a real Banach space and `S` an `ℓ^∞`-Grothendieck subspace of `ℓ^∞(ℕ, ℝ)` containing
`c₀`. If `x : ℕ → WucSeries X` satisfies `(x n).1 ∈ MultiplierSeries X S` for all `n` and for every
`a ∈ S` the multiplier sums `n ↦ ∑' k, a k • (x n).1 k` are uniformly almost convergent in `X`,
then `x` is uniformly almost convergent (`almostMethod (WucSeries X)`) in `WucSeries X` to a limit
`x₀` with `x₀.1 ∈ MultiplierSeries X S`. -/
theorem schur_multiplierSeries_almost_of_isLInftyGrothendieck
    {S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hc0 : Set.range (ZeroAtInftyContinuousMap.toLpInfty ℝ (α := ℕ) (E := ℝ)) ⊆ S)
    (hGroth : SequenceSpace.IsLInftyGrothendieck hc0)
    (x : ℕ → WucSeries X)
    (hx : ∀ n : ℕ, (x n).1 ∈ MultiplierSeries X S)
    (hlim : ∀ a ∈ S, ∃ y : X, RConvergesTo (almostMethod X)
      (fun n : ℕ ↦ ∑' k : ℕ, a k • (x n).1 k) y) :
    ∃ x₀ : WucSeries X, x₀.1 ∈ MultiplierSeries X S ∧
      RConvergesTo (almostMethod (WucSeries X)) x x₀ := by
  let avg : ℕ → ℕ → WucSeries X := fun n m ↦ SequenceSpace.cesaroShiftAvg x n m
  have havg_mem : ∀ n m : ℕ, (avg n m).1 ∈ MultiplierSeries X S := fun n m a ha ↦ by
    have hsum_mem := multiplierSeries_finset_sum (Finset.range (m + 1))
      (fun i _ ↦ hx (n + i)) a ha
    refine (hsum_mem.const_smul ((m + 1 : ℝ)⁻¹)).congr fun k ↦ ?_
    change ((m + 1 : ℝ)⁻¹) • (a k • (∑ i ∈ Finset.range (m + 1), x (n + i)).1 k) =
      a k • (SequenceSpace.cesaroShiftAvg x n m).1 k
    rw [SequenceSpace.cesaroShiftAvg_def, WucSeries.val_smul, Pi.smul_apply,
      smul_comm ((m + 1 : ℝ)⁻¹) (a k)]
  have havg_tsum : ∀ (n m : ℕ) {a : lp (fun _ : ℕ ↦ ℝ) ∞} (_ : a ∈ S),
      (∑' k : ℕ, a k • (avg n m).1 k) =
        SequenceSpace.cesaroShiftAvg (fun j : ℕ ↦ ∑' k : ℕ, a k • (x j).1 k) n m := by
    intro n m a ha
    have hsm : (fun k : ℕ ↦ a k • (avg n m).1 k) =
        fun k : ℕ ↦ ((m + 1 : ℝ)⁻¹) • (a k • (∑ i ∈ Finset.range (m + 1), x (n + i)).1 k) := by
      ext k
      change a k • (SequenceSpace.cesaroShiftAvg x n m).1 k = _
      rw [SequenceSpace.cesaroShiftAvg_def, WucSeries.val_smul, Pi.smul_apply,
        smul_comm (a k) ((m + 1 : ℝ)⁻¹)]
    rw [hsm, tsum_const_smul'' ((m + 1 : ℝ)⁻¹),
      multiplier_tsum_finset_sum (Finset.range (m + 1)) (fun i _ ↦ hx (n + i)) ha,
      SequenceSpace.cesaroShiftAvg_def]
  have hces_lim : ∀ a ∈ S, ∃ y : X,
      Tendsto (fun m : ℕ ↦ ∑' k : ℕ, a k • (avg 0 m).1 k) atTop (𝓝 y) := by
    intro a ha
    obtain ⟨y, hy⟩ := hlim a ha
    rw [rConvergesTo_almostMethod_iff] at hy
    refine ⟨y, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨M, hM⟩ := hy ε hε
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [dist_eq_norm, havg_tsum 0 m ha]
    exact hM m hm 0
  obtain ⟨x₀, hx₀_mem, hx₀_ces⟩ := schur_multiplierSeries_ordinary_of_isLInftyGrothendieck
    hc0 hGroth (fun m ↦ avg 0 m) (fun m ↦ havg_mem 0 m) hces_lim
  refine ⟨x₀, hx₀_mem, ?_⟩
  rw [rConvergesTo_almostMethod_iff, SequenceSpace.isAlmostConvergentTo_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hstep : ∀ M : ℕ, ∃ m n : ℕ, M < m ∧ ε ≤ ‖avg n m - x₀‖ := fun M ↦ by
    obtain ⟨m, hm, n, hn⟩ := hbad (M + 1)
    exact ⟨m, n, Nat.lt_of_succ_le hm, hn⟩
  choose mf nf hmn using hstep
  let mseq : ℕ → ℕ := Nat.rec (mf 0) fun _ mprev ↦ mf mprev
  let nseq : ℕ → ℕ := fun j ↦ nf (match j with | 0 => 0 | j + 1 => mseq j)
  have hm_strict : StrictMono mseq := strictMono_nat_of_lt_succ fun j ↦ (hmn (mseq j)).1
  have hm_unif : ∀ j : ℕ, ε ≤ ‖avg (nseq j) (mseq j) - x₀‖ := fun j ↦ by
    cases j with
    | zero => exact (hmn 0).2
    | succ j => exact (hmn (mseq j)).2
  let z : ℕ → WucSeries X := fun j ↦ avg (nseq j) (mseq j)
  have hz_lim : ∀ a ∈ S, ∃ y : X,
      Tendsto (fun j : ℕ ↦ ∑' k : ℕ, a k • (z j).1 k) atTop (𝓝 y) := by
    intro a ha
    obtain ⟨y, hy⟩ := hlim a ha
    rw [rConvergesTo_almostMethod_iff] at hy
    refine ⟨y, Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
    obtain ⟨M, hM⟩ := hy δ hδ
    refine ⟨M, fun j hj ↦ ?_⟩
    rw [dist_eq_norm, show z j = avg (nseq j) (mseq j) from rfl,
      havg_tsum (nseq j) (mseq j) ha]
    exact hM (mseq j) (hj.trans (hm_strict.id_le j)) (nseq j)
  obtain ⟨z₀, hz₀_mem, hz₀_lim⟩ := schur_multiplierSeries_ordinary_of_isLInftyGrothendieck
    hc0 hGroth z (fun j ↦ havg_mem (nseq j) (mseq j)) hz_lim
  have hz₀_eq : z₀ = x₀ := by
    ext k
    let ek : lp (fun _ : ℕ ↦ ℝ) ∞ := lp.single ∞ k 1
    have hk_mem : ek ∈ S := SequenceSpace.lp_single_mem_of_c0_subset hc0 k
    have heval : ∀ (w : ℕ → WucSeries X) (w₀ : WucSeries X),
        Tendsto w atTop (𝓝 w₀) →
        Tendsto (fun j ↦ ∑' r : ℕ, ek r • (w j).1 r) atTop (𝓝 (w₀.1 k)) := by
      intro w w₀ hw_lim
      have hcoord : Tendsto (fun j ↦ (w j).1 k) atTop (𝓝 (w₀.1 k)) :=
        Metric.tendsto_atTop.mpr fun δ hδ ↦ by
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hw_lim δ hδ
          refine ⟨N, fun j hj ↦ ?_⟩
          rw [dist_eq_norm]
          exact ((w j - w₀).norm_apply_le k).trans_lt (by simpa [dist_eq_norm] using hN j hj)
      refine hcoord.congr fun j ↦ ?_
      symm
      rw [tsum_eq_single k]
      · simp [ek, lp.single_apply]
      · intro r hrk; simp [ek, lp.single_apply, Ne.symm hrk]
    obtain ⟨y, hy⟩ := hlim ek hk_mem
    rw [rConvergesTo_almostMethod_iff] at hy
    have hy0 : Tendsto (fun m ↦ ∑' r : ℕ, ek r • (avg 0 m).1 r) atTop (𝓝 y) := by
      refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
      obtain ⟨M, hM⟩ := hy δ hδ
      exact ⟨M, fun m hm ↦ by rw [dist_eq_norm, havg_tsum 0 m hk_mem]; exact hM m hm 0⟩
    have hyz : Tendsto (fun j ↦ ∑' r : ℕ, ek r • (z j).1 r) atTop (𝓝 y) := by
      refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
      obtain ⟨M, hM⟩ := hy δ hδ
      exact ⟨M, fun j hj ↦ by
        rw [dist_eq_norm, show z j = avg (nseq j) (mseq j) from rfl,
          havg_tsum (nseq j) (mseq j) hk_mem]
        exact hM (mseq j) (hj.trans (hm_strict.id_le j)) (nseq j)⟩
    have hx₀k : x₀.1 k = y := tendsto_nhds_unique (heval (fun m ↦ avg 0 m) x₀ hx₀_ces) hy0
    have hz₀k : z₀.1 k = y := tendsto_nhds_unique (heval z z₀ hz₀_lim) hyz
    exact hz₀k.trans hx₀k.symm
  rw [hz₀_eq] at hz₀_lim
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hz₀_lim ε hε
  have hlt : ‖z J - x₀‖ < ε := by simpa [dist_eq_norm] using hJ J le_rfl
  exact not_lt_of_ge (hm_unif J) hlt

end SchurMatrixAndAlmost

/-! ### Errata Counterexamples for Literal Theorem 4.4 -/

section Theorem44ErrataCounterexamples

/-- Membership `x ∈ WucSeries X` (`X(c_0)`) alone does not guarantee convergence of
`∑_{k=0}^∞ a_k x_k` for `a ∈ ℓ^∞(ℕ, ℝ)`: in `X = C₀(ℕ, ℝ)`, the standard unit coordinate series
`k ↦ single k 1` belongs to `WucSeries C₀(ℕ, ℝ)` while for `a = 1 ∈ ℓ^∞(ℕ, ℝ)` the series
`∑ k, a k • x k` fails to converge in `C₀(ℕ, ℝ)`. -/
theorem exists_wucSeries_not_summable_linfty :
    ∃ (x : WucSeries C₀(ℕ, ℝ)) (a : lp (fun _ : ℕ ↦ ℝ) ∞),
      ¬ ∃ y : C₀(ℕ, ℝ), Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a k • x.1 k) atTop (𝓝 y) := by
  let e : ℕ → C₀(ℕ, ℝ) := fun k ↦ ZeroAtInftyContinuousMap.single k (1 : ℝ)
  have he_wuc : NormedSpace.IsWeaklyUnconditionallyCauchy ℝ e :=
    NormedSpace.isWeaklyUnconditionallyCauchy_iff.mpr fun Λ ↦
      ZeroAtInftyContinuousMap.summable_norm_apply_single_one Λ
  let ones : lp (fun _ : ℕ ↦ ℝ) ∞ := ⟨fun _ ↦ 1, memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩
  refine ⟨⟨e, he_wuc⟩, ones, ?_⟩
  rintro ⟨y, hy⟩
  have hone : ∀ m : ℕ, y m = 1 := fun m ↦ by
    have hev0 := ((ZeroAtInftyContinuousMap.evalCLM ℝ m).continuous.tendsto y).comp hy
    rw [ZeroAtInftyContinuousMap.evalCLM_apply] at hev0
    have hev : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, ones k • e k) m) atTop (𝓝 (y m)) :=
      hev0.congr fun N ↦ ZeroAtInftyContinuousMap.evalCLM_apply ℝ m _
    have hconst : ∀ᶠ N in atTop, (∑ k ∈ Finset.range N, ones k • e k) m = 1 :=
      (eventually_gt_atTop m).mono fun N hN ↦ by
        rw [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_eq_single m]
        · simp [ones, e, ZeroAtInftyContinuousMap.single_apply]
        · intro k _ hkm; simp [ones, e, ZeroAtInftyContinuousMap.single_apply, Ne.symm hkm]
        · intro hnot; exact absurd (Finset.mem_range.mpr hN) hnot
    exact tendsto_nhds_unique hev (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))
  have hlim := y.tendsto_cofinite
  rw [(funext hone : ⇑y = fun _ ↦ (1 : ℝ))] at hlim
  exact one_ne_zero (tendsto_const_nhds_iff.mp hlim)

/-- First unit vector `e_0` in `WucSeries ℝ`: `(1, 0, 0, ...)`. -/
def wucSingleZero : WucSeries ℝ where
  val k := if k = 0 then 1 else 0
  property := UcSeries.isWeaklyUnconditionallyCauchy <|
    (hasSum_single (f := fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0) 0
      fun k hk ↦ by simp [hk]).summable

@[simp]
theorem norm_wucSingleZero : ‖wucSingleZero‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine WucSeries.norm_le_iff.mpr fun n a ha ↦ ?_
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_eq_single 0]
      · simpa [wucSingleZero] using ha 0 (Nat.succ_pos m)
      · intro i _ hi0; simp [wucSingleZero, hi0]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) hnot
  · simpa [wucSingleZero] using wucSingleZero.norm_apply_le 0

/-- The sequence `x n = (-1)^n • wucSingleZero` in `WucSeries ℝ` satisfies:
1. `(x n).1 ∈ MultiplierSeries ℝ ⊤` for all `n`;
2. `‖x n‖ ≤ 1` for all `n`;
3. For every `a ∈ ℓ^∞(ℕ, ℝ)`, `n ↦ ∑' k, a k • (x n).1 k` uniformly almost converges to `0`;
4. `x` uniformly almost converges (`almostMethod (WucSeries ℝ)`) to `0`;
5. Yet `x` does **not** converge in the ordinary norm topology of `WucSeries ℝ`. -/
theorem exists_almostConvergent_multiplier_not_tendsto :
    ∃ x : ℕ → WucSeries ℝ,
      (∀ n : ℕ, (x n).1 ∈ MultiplierSeries ℝ ⊤) ∧
      (∀ n : ℕ, ‖x n‖ ≤ 1) ∧
      (∀ a : lp (fun _ : ℕ ↦ ℝ) ∞,
        RConvergesTo (almostMethod ℝ) (fun n : ℕ ↦ ∑' k : ℕ, a k • (x n).1 k) 0) ∧
      RConvergesTo (almostMethod (WucSeries ℝ)) x 0 ∧
      ¬ ∃ x₀ : WucSeries ℝ, Tendsto x atTop (𝓝 x₀) := by
  let s : ℕ → ℝ := (2 : ℝ) • (⇑SequenceSpace.evenIndicatorLp) - fun _ : ℕ ↦ (1 : ℝ)
  have hs_alt : ∀ n : ℕ, s n = (-1 : ℝ) ^ n := fun n ↦ by
    change 2 * SequenceSpace.evenIndicatorLp n - 1 = (-1 : ℝ) ^ n
    rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have h1 : Even (r + r) := ⟨r, rfl⟩
      have h2 : (-1 : ℝ) ^ (r + r) = 1 := by rw [← two_mul, pow_mul]; norm_num
      rw [SequenceSpace.evenIndicatorLp_apply, ite_eq_left h1, h2]; norm_num
    · have h1 : ¬ Even (2 * r + 1) := by rintro ⟨t, ht⟩; omega
      have h2 : (-1 : ℝ) ^ (2 * r + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
      rw [SequenceSpace.evenIndicatorLp_apply, ite_eq_right h1, h2]; norm_num
  have hs_almost : SequenceSpace.IsAlmostConvergentTo s 0 := by
    have h1 := (SequenceSpace.isAlmostConvergentTo_evenIndicatorLp.smul 2).sub
      (SequenceSpace.isAlmostConvergentTo_const (1 : ℝ))
    have h0 : (2 : ℝ) • (1 / 2 : ℝ) - 1 = 0 := by norm_num
    simpa only [h0] using h1
  let x : ℕ → WucSeries ℝ := fun n ↦ s n • wucSingleZero
  refine ⟨x, ?_, ?_, ?_, ?_, ?_⟩
  · intro n a _
    refine (hasSum_single (f := fun k : ℕ ↦ a k • (x n).1 k) 0 fun k hk ↦ ?_).summable
    simp [x, wucSingleZero, hk]
  · intro n
    rw [norm_smul, norm_wucSingleZero, mul_one, hs_alt n, Real.norm_eq_abs, abs_pow, abs_neg,
      abs_one, one_pow]
  · intro a
    rw [rConvergesTo_almostMethod_iff]
    have htsum : (fun n : ℕ ↦ ∑' k : ℕ, a k • (x n).1 k) = a 0 • s := by
      ext n
      rw [tsum_eq_single 0]
      · simp [x, wucSingleZero, Pi.smul_apply, mul_comm]
      · intro k hk; simp [x, wucSingleZero, hk]
    rw [htsum, show (0 : ℝ) = a 0 • (0 : ℝ) by simp]
    exact hs_almost.smul (a 0)
  · rw [rConvergesTo_almostMethod_iff]
    let T : ℝ →L[ℝ] WucSeries ℝ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      wucSingleZero
    simpa [T, x] using hs_almost.map T
  · rintro ⟨x₀, hx₀⟩
    have hcoord : Tendsto (fun n ↦ (x n).1 0) atTop (𝓝 (x₀.1 0)) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx₀ ε hε
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [dist_eq_norm]
        exact ((x n - x₀).norm_apply_le 0).trans_lt (by simpa [dist_eq_norm] using hN n hn)
    have hcoord_eq : (fun n : ℕ ↦ (x n).1 0) = fun n : ℕ ↦ (-1 : ℝ) ^ n :=
      funext fun n ↦ by simp [x, wucSingleZero, hs_alt n]
    rw [hcoord_eq] at hcoord
    exact NormedSpace.not_isWeaklyCauchySeq_neg_one_pow
      (NormedSpace.isWeaklyCauchySeq_iff.mpr fun f ↦
        ⟨f (x₀.1 0), (f.continuous.tendsto _).comp hcoord⟩)

/-- Let `b n = 1` when `n` is a positive square and `0` otherwise, and set
`x n = b n • wucSingleZero` in `WucSeries ℝ`. Then:
1. `(x n).1 ∈ MultiplierSeries ℝ ⊤` for all `n`;
2. `‖x n‖ ≤ 1` for all `n`;
3. For every `a ∈ ℓ^∞(ℕ, ℝ)`, `n ↦ ∑' k, a k • (x n).1 k` statistically converges to `0`;
4. `x` statistically converges (`statisticalMethod (WucSeries ℝ)`) to `0`;
5. Yet `x` does **not** converge in the ordinary norm topology of `WucSeries ℝ`. -/
theorem exists_statisticallyConvergent_multiplier_not_tendsto :
    ∃ x : ℕ → WucSeries ℝ,
      (∀ n : ℕ, (x n).1 ∈ MultiplierSeries ℝ ⊤) ∧
      (∀ n : ℕ, ‖x n‖ ≤ 1) ∧
      (∀ a : lp (fun _ : ℕ ↦ ℝ) ∞,
        RConvergesTo (statisticalMethod ℝ) (fun n : ℕ ↦ ∑' k : ℕ, a k • (x n).1 k) 0) ∧
      RConvergesTo (statisticalMethod (WucSeries ℝ)) x 0 ∧
      ¬ ∃ x₀ : WucSeries ℝ, Tendsto x atTop (𝓝 x₀) := by
  classical
  let sqSet : Set ℕ := {k : ℕ | ∃ m : ℕ, 1 ≤ m ∧ k = m ^ 2}
  have hsq_mem : sqSet ∈ Order.Ideal.statisticalIdeal := by
    have hstat := (Filter.isStatisticallyConvergentTo_iff_mem_statisticalIdeal.mp
      Filter.isStatisticallyConvergentTo_squareIndicatorSeq_zero) (1 / 2) (by norm_num)
    refine Order.Ideal.statisticalIdeal.lower (fun k ⟨m, hm1, hkm⟩ ↦ ?_) hstat
    rw [Set.mem_ofPred_eq, hkm, Filter.squareIndicatorSeq_sq, Real.dist_eq, sub_zero]
    have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hsq_ge : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    rw [abs_of_nonneg (by positivity)]
    linarith
  let b : ℕ → ℝ := fun n ↦ if n ∈ sqSet then 1 else 0
  have hb_stat : Filter.IsStatisticallyConvergentTo b 0 := by
    rw [Filter.isStatisticallyConvergentTo_iff_mem_statisticalIdeal]
    intro ε hε
    refine Order.Ideal.statisticalIdeal.lower (fun n hn ↦ ?_) hsq_mem
    rw [Set.mem_ofPred_eq] at hn
    by_contra hnsq
    have hb0 : b n = 0 := ite_eq_right hnsq
    rw [hb0, dist_self] at hn
    exact not_lt_of_ge hn hε
  let x : ℕ → WucSeries ℝ := fun n ↦ b n • wucSingleZero
  have hx_stat : Filter.IsStatisticallyConvergentTo x 0 := by
    rw [Filter.isStatisticallyConvergentTo_iff_mem_statisticalIdeal]
    intro ε hε
    refine Order.Ideal.statisticalIdeal.lower (fun n hn ↦ ?_) hsq_mem
    rw [Set.mem_ofPred_eq] at hn
    by_contra hnsq
    have hx0 : x n = 0 := by simp [x, b, hnsq]
    rw [hx0, dist_self] at hn
    exact not_lt_of_ge hn hε
  refine ⟨x, ?_, ?_, ?_, ?_, ?_⟩
  · intro n a _
    refine (hasSum_single (f := fun k : ℕ ↦ a k • (x n).1 k) 0 fun k hk ↦ ?_).summable
    simp [x, wucSingleZero, hk]
  · intro n
    rw [norm_smul, norm_wucSingleZero, mul_one, Real.norm_eq_abs]
    dsimp [b]
    split_ifs <;> norm_num
  · intro a
    rw [rConvergesTo_statisticalMethod_iff]
    have htsum : (fun n : ℕ ↦ ∑' k : ℕ, a k • (x n).1 k) = a 0 • b := by
      ext n
      rw [tsum_eq_single 0]
      · simp [x, wucSingleZero, Pi.smul_apply, mul_comm]
      · intro k hk; simp [x, wucSingleZero, hk]
    rw [htsum, ← rConvergesTo_statisticalMethod_iff]
    simpa using ((rConvergesTo_statisticalMethod_iff b 0).mpr hb_stat).smul (a 0)
  · exact (rConvergesTo_statisticalMethod_iff x 0).mpr hx_stat
  · rintro ⟨x₀, hx₀⟩
    have hx₀_eq : x₀ = 0 := hx₀.isStatisticallyConvergentTo.unique hx_stat
    rw [hx₀_eq] at hx₀
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx₀ (1 / 2) (by norm_num)
    let m : ℕ := N + 1
    have hm_ge : N ≤ m ^ 2 := by
      calc N ≤ m := Nat.le_succ N
        _ = m * 1 := (Nat.mul_one m).symm
        _ ≤ m * m := Nat.mul_le_mul_left m (Nat.succ_pos N)
        _ = m ^ 2 := (sq m).symm
    have hlt := hN (m ^ 2) hm_ge
    have hm_sq : m ^ 2 ∈ sqSet := ⟨m, Nat.succ_pos N, rfl⟩
    have hbm : b (m ^ 2) = 1 := ite_eq_left hm_sq
    have hnorm1 : ‖x (m ^ 2)‖ = 1 := by simp [x, hbm, norm_wucSingleZero]
    rw [dist_zero_right, hnorm1] at hlt
    linarith

end Theorem44ErrataCounterexamples

end Papers.arxiv_2307_02237
