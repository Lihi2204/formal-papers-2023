module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Fiedler, Michael Gnewuch, Christian
   Weiß, "New Bounds for the Extreme and the Star Discrepancy of Double-Infinite Matrices",
   arXiv:2305.04686v1, https://arxiv.org/abs/2305.04686v1, DOI:
   https://doi.org/10.1007/978-3-031-59762-6_11. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04686.Defs
public import PaperLib.NumberTheory.BracketingCover.Basic
public import PaperLib.NumberTheory.BracketingCover.Discrepancy

import PaperLib.NumberTheory.BracketingCover.DeltaCover
import PaperLib.NumberTheory.BracketingCover.Geometry
import PaperLib.Probability.Concentration.MaximalBernstein

/-!
# Dyadic Chaining Engine for Double-Infinite Random Matrices

This module formalizes the four-step dyadic chaining argument (Section 2 of Fiedler, Gnewuch,
and Weiß, arXiv:2305.04686v1) in parametric form for general measurable set families inside the
unit cube `[0, 1]^s`:

1. **Chaining quantities and events**: `yVal`, `tVal`, and `chainingEvent`.
2. **Step 1 (deterministic dyadic chaining)**: telescoping dyadic bracketing families and
   deterministic discrepancy reduction on the complement of the chaining bad event.
3. **Step 2 (maximal Bernstein concentration)**: exponential tail bounds on `chainingEvent`.
4. **Steps 3–4 (union bounds and master theorem)**: `exists_measurable_bad_set_family_bound` and
   `prob_discrepancy_family_bound`.

Instantiations for extreme, star, and Aistleitner–Weimar star discrepancy live in
`Papers.arxiv_2305_04686.DiscrepancyBounds`. All results in this module are proved under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_04686

open MeasureTheory ProbabilityTheory NumberTheory.BracketingCover

/-! ### 1. Dyadic Chaining Quantities & Events -/

/-- Level-`k` exponential rate parameter
`y_{k,s} = α * a_k + β * b_k * (log M / s)` for dyadic block `M` and dimension `s`. -/
@[nolint defsWithUnderscore]
noncomputable def yVal (a : ℤ → ℝ) (α β : ℝ) (M s : ℕ) (k : ℤ) : ℝ :=
  α * a k + β * bSeq k * (Real.log (M : ℝ) / (s : ℝ))

/-- Definitional equation for `yVal`. -/
theorem yVal_def (a : ℤ → ℝ) (α β : ℝ) (M s : ℕ) (k : ℤ) :
    yVal a α β M s k = α * a k + β * bSeq k * (Real.log (M : ℝ) / (s : ℝ)) := by rfl

/-- Level-`k` deviation threshold `t_{k,s} = √(y_{k,s}) * √(s * 2^M)`. -/
@[nolint defsWithUnderscore]
noncomputable def tVal (a : ℤ → ℝ) (α β : ℝ) (M s : ℕ) (k : ℤ) : ℝ :=
  Real.sqrt (yVal a α β M s k) * Real.sqrt ((s : ℝ) * (2 : ℝ) ^ M)

/-- Definitional equation for `tVal`. -/
theorem tVal_def (a : ℤ → ℝ) (α β : ℝ) (M s : ℕ) (k : ℤ) :
    tVal a α β M s k = Real.sqrt (yVal a α β M s k) * Real.sqrt ((s : ℝ) * (2 : ℝ) ^ M) := by rfl

/-- Bad maximal-deviation event for a single set `I ⊆ [0, 1]^s` over sample sizes
`N ∈ [2^M, 2^(M+1))` and threshold `t`. -/
@[nolint defsWithUnderscore]
def chainingEvent {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (M s : ℕ) (I : Set (Fin s → ℝ)) (t : ℝ) :
    Set Ω :=
  {ω | ∃ N ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)),
    t < |(∑ n ∈ Finset.range N, I.indicator (1 : (Fin s → ℝ) → ℝ) (rowVec X n s ω)) -
      (N : ℝ) * volume.real I|}

/-- Definitional equation for `chainingEvent`. -/
theorem chainingEvent_def {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (M s : ℕ) (I : Set (Fin s → ℝ))
    (t : ℝ) :
    chainingEvent X M s I t =
      {ω | ∃ N ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)),
        t < |(∑ n ∈ Finset.range N, I.indicator (1 : (Fin s → ℝ) → ℝ) (rowVec X n s ω)) -
          (N : ℝ) * volume.real I|} := by rfl

/-- Membership characterization for `chainingEvent`. -/
@[simp]
theorem mem_chainingEvent_iff {Ω : Type*} {X : ℕ → ℕ → Ω → ℝ} {M s : ℕ}
    {I : Set (Fin s → ℝ)} {t : ℝ} {ω : Ω} :
    ω ∈ chainingEvent X M s I t ↔
      ∃ N ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)),
        t < |(∑ n ∈ Finset.range N, I.indicator (1 : (Fin s → ℝ) → ℝ) (rowVec X n s ω)) -
          (N : ℝ) * volume.real I| := by rfl

/-- `chainingEvent X M s I t` is measurable whenever `I` is measurable and `X` is i.i.d. uniform. -/
theorem measurableSet_chainingEvent {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → ℕ → Ω → ℝ}
    {P : Measure Ω} (hX : IsDoubleInfiniteUniform X P) (M s : ℕ) {I : Set (Fin s → ℝ)}
    (hI : MeasurableSet I) (t : ℝ) :
    MeasurableSet (chainingEvent X M s I t) := by
  have heq :
      chainingEvent X M s I t =
        ⋃ N ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)),
          {ω | t < |(∑ n ∈ Finset.range N,
            I.indicator (1 : (Fin s → ℝ) → ℝ) (rowVec X n s ω)) -
            (N : ℝ) * volume.real I|} := by ext ω; simp [chainingEvent_def]
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun N _ ↦ measurableSet_lt measurable_const ?_
  exact continuous_abs.measurable.comp ((Finset.measurable_sum _ fun n _ ↦
    (measurable_const.indicator hI).comp (hX.measurable_rowVec n s)).sub measurable_const)

private lemma yVal_pos {a : ℤ → ℝ} {α β : ℝ} {M s : ℕ} {k : ℤ}
    (ha : 0 < a k) (hα : 0 < α) (hβ : 0 < β) (hM : 2 ≤ M) :
    0 < yVal a α β M s k := by
  rw [yVal_def]
  have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  linarith [mul_pos hα ha,
    mul_nonneg (mul_nonneg hβ.le (bSeq_nonneg k)) (div_nonneg hlog (Nat.cast_nonneg s))]

private lemma yVal_antitone_nat {a : ℤ → ℝ} {α β : ℝ} {M s : ℕ}
    (ha : Antitone (fun k : ℕ ↦ a (k : ℤ))) (hα : 0 < α) (hβ : 0 < β) (hM : 2 ≤ M) :
    Antitone (fun k : ℕ ↦ yVal a α β M s (k : ℤ)) := fun j k hjk ↦ by
  dsimp only
  rw [yVal_def, yVal_def]
  have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hcoeff : 0 ≤ β * (Real.log (M : ℝ) / (s : ℝ)) :=
    mul_nonneg hβ.le (div_nonneg hlog (Nat.cast_nonneg s))
  nlinarith [ha hjk, bSeq_antitone_nat hjk]

private lemma tVal_pos {a : ℤ → ℝ} {α β : ℝ} {M s : ℕ} {k : ℤ}
    (ha : 0 < a k) (hα : 0 < α) (hβ : 0 < β) (hM : 2 ≤ M) (hs : 1 ≤ s) :
    0 < tVal a α β M s k := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  rw [tVal_def]
  exact mul_pos (Real.sqrt_pos.2 (yVal_pos ha hα hβ hM)) (Real.sqrt_pos.2 (by positivity))

private lemma tVal_sq_div_pow {a : ℤ → ℝ} {α β : ℝ} {M s : ℕ} {k : ℤ}
    (ha : 0 < a k) (hα : 0 < α) (hβ : 0 < β) (hM : 2 ≤ M) :
    tVal a α β M s k ^ 2 / (2 : ℝ) ^ M = yVal a α β M s k * (s : ℝ) := by
  rw [tVal_def, mul_pow, Real.sq_sqrt (yVal_pos ha hα hβ hM).le, Real.sq_sqrt (by positivity)]
  have h2 : (2 : ℝ) ^ M ≠ 0 := by positivity
  field_simp [h2]

/-! ### 2. Step 1: Deterministic Dyadic Chaining -/

private lemma pointCount_prefixMatrix_eq_sum_indicator {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ)
    (N s : ℕ) (ω : Ω) (I : Set (Fin s → ℝ)) :
    (NumberTheory.Discrepancy.pointCount (prefixMatrix X N s ω) I : ℝ) =
      ∑ n ∈ Finset.range N, I.indicator (1 : (Fin s → ℝ) → ℝ) (rowVec X n s ω) := by
  classical
  rw [NumberTheory.Discrepancy.pointCount_eq_card_filter, Finset.card_filter, Nat.cast_sum]
  simp_rw [prefixMatrix_row_eq]
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ ((if rowVec X n s ω ∈ I then 1 else 0 : ℕ) : ℝ))]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases h : rowVec X n s ω ∈ I <;> simp [h]

private lemma indicator_telescope {α : Type*} (Q : ℕ → Set α) (h0 : Q 0 = ∅)
    (m : ℕ) (hmono : ∀ k < m, Q k ⊆ Q (k + 1)) (x : α) :
    (Q m).indicator (1 : α → ℝ) x =
      ∑ k ∈ Finset.range m, (Q (k + 1) \ Q k).indicator (1 : α → ℝ) x := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih (fun k hk ↦ hmono k (Nat.lt_succ_of_lt hk))]
    by_cases h1 : x ∈ Q m
    · simp [h1, hmono m (Nat.lt_succ_self m) h1]
    · by_cases h2 : x ∈ Q (m + 1) <;> simp [h1, h2]

private lemma volume_real_telescope {s : ℕ} (Q : ℕ → Set (Fin s → ℝ)) (h0 : Q 0 = ∅)
    (m : ℕ) (hmono : ∀ k < m, Q k ⊆ Q (k + 1))
    (hmeas : ∀ k ≤ m, MeasurableSet (Q k)) (hfin : ∀ k ≤ m, volume (Q k) ≠ ⊤) :
    volume.real (Q m) = ∑ k ∈ Finset.range m, volume.real (Q (k + 1) \ Q k) := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [Finset.sum_range_succ,
      ← ih (fun k hk ↦ hmono k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hmeas k (Nat.le_succ_of_le hk))
        (fun k hk ↦ hfin k (Nat.le_succ_of_le hk)),
      measureReal_sdiff (hmono m (Nat.lt_succ_self m)) (hmeas m (Nat.le_succ m))
        (hfin (m + 1) le_rfl)]
    ring

private lemma sqrt_add_le_add_sqrt {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
  have hsq : u + v ≤ (Real.sqrt u + Real.sqrt v) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
    linarith [mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

private lemma sum_tVal_le_bound {a : ℤ → ℝ} {A α β : ℝ} {M s L : ℕ}
    (ha_pos : ∀ k : ℤ, 0 < a k)
    (ha_summ : Summable (fun k : ℕ ↦ Real.sqrt (a (k : ℤ))))
    (hA : A = 2 * (sumFromNegOne (fun k ↦ Real.sqrt (a k))) ^ 2)
    (hα : 0 < α) (hβ : 0 < β) (hM : 2 ≤ M) :
    tVal a α β M s (-1) + ∑ k ∈ Finset.range (L + 1), tVal a α β M s (k : ℤ) ≤
      Real.sqrt (α * A + β * constB * (Real.log (M : ℝ) / (s : ℝ))) *
        Real.sqrt ((s : ℝ) * (2 : ℝ) ^ M) := by
  simp_rw [tVal_def]
  rw [← Finset.sum_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have hlog : 0 ≤ Real.log (M : ℝ) / (s : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))) (Nat.cast_nonneg s)
  have hterm : ∀ k : ℤ, Real.sqrt (yVal a α β M s k) ≤
      Real.sqrt α * Real.sqrt (a k) +
        Real.sqrt (β * (Real.log (M : ℝ) / (s : ℝ))) * Real.sqrt (bSeq k) := fun k ↦ by
    rw [yVal_def]
    calc Real.sqrt (α * a k + β * bSeq k * (Real.log (M : ℝ) / (s : ℝ)))
        ≤ Real.sqrt (α * a k) + Real.sqrt (β * bSeq k * (Real.log (M : ℝ) / (s : ℝ))) :=
          sqrt_add_le_add_sqrt (mul_nonneg hα.le (ha_pos k).le)
            (mul_nonneg (mul_nonneg hβ.le (bSeq_nonneg k)) hlog)
      _ = _ := by
          rw [Real.sqrt_mul hα.le,
            show β * bSeq k * (Real.log (M : ℝ) / (s : ℝ)) =
              (β * (Real.log (M : ℝ) / (s : ℝ))) * bSeq k by ring,
            Real.sqrt_mul (mul_nonneg hβ.le hlog)]
  have h2 : ∑ k ∈ Finset.range (L + 1), Real.sqrt (yVal a α β M s (k : ℤ)) ≤
      Real.sqrt α * ∑ k ∈ Finset.range (L + 1), Real.sqrt (a (k : ℤ)) +
        Real.sqrt (β * (Real.log (M : ℝ) / (s : ℝ))) *
          ∑ k ∈ Finset.range (L + 1), Real.sqrt (bSeq (k : ℤ)) := by
    calc ∑ k ∈ Finset.range (L + 1), Real.sqrt (yVal a α β M s (k : ℤ))
        ≤ ∑ k ∈ Finset.range (L + 1), (Real.sqrt α * Real.sqrt (a (k : ℤ)) +
            Real.sqrt (β * (Real.log (M : ℝ) / (s : ℝ))) * Real.sqrt (bSeq (k : ℤ))) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  set U : ℝ := Real.sqrt α * sumFromNegOne (fun k ↦ Real.sqrt (a k))
  set V : ℝ := Real.sqrt (β * (Real.log (M : ℝ) / (s : ℝ))) *
    sumFromNegOne (fun k ↦ Real.sqrt (bSeq k))
  have hpa := partial_sum_le_sumFromNegOne (fun _ ↦ Real.sqrt_nonneg _) ha_summ (L + 1)
  have hpb := partial_sum_le_sumFromNegOne (fun _ ↦ Real.sqrt_nonneg _) summable_sqrt_bSeq (L + 1)
  have hUV : Real.sqrt (yVal a α β M s (-1)) +
      ∑ k ∈ Finset.range (L + 1), Real.sqrt (yVal a α β M s (k : ℤ)) ≤ U + V := by
    have h1 := mul_le_mul_of_nonneg_left hpa (Real.sqrt_nonneg α)
    have h3 := mul_le_mul_of_nonneg_left hpb (Real.sqrt_nonneg (β * (Real.log (M : ℝ) / (s : ℝ))))
    linarith [hterm (-1)]
  have hU_nonneg : 0 ≤ U :=
    mul_nonneg (Real.sqrt_nonneg _) (sumFromNegOne_nonneg fun _ ↦ Real.sqrt_nonneg _)
  have hV_nonneg : 0 ≤ V :=
    mul_nonneg (Real.sqrt_nonneg _) (sumFromNegOne_nonneg fun _ ↦ Real.sqrt_nonneg _)
  have hsq : (U + V) ^ 2 ≤ α * A + β * constB * (Real.log (M : ℝ) / (s : ℝ)) := by
    have hU2 : 2 * U ^ 2 = α * A := by simp only [U, hA, mul_pow, Real.sq_sqrt hα.le]; ring
    have hV2 : 2 * V ^ 2 = β * constB * (Real.log (M : ℝ) / (s : ℝ)) := by
      simp only [V, constB_def, mul_pow, Real.sq_sqrt (mul_nonneg hβ.le hlog)]; ring
    nlinarith [sq_nonneg (U - V)]
  exact hUV.trans ((Real.sqrt_sq (by linarith)).symm.trans_le (Real.sqrt_le_sqrt hsq))

private lemma exists_dyadic_level {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < 1 / 4) :
    ∃ L : ℕ, 3 ≤ L ∧ (1 / 2 : ℝ) * r < (2 : ℝ) ^ (-(L : ℤ)) ∧ (2 : ℝ) ^ (-(L : ℤ)) ≤ r := by
  classical
  have hex : ∃ m : ℕ, (2 : ℝ) ^ (-(m : ℤ)) ≤ r := by
    rcases exists_nat_gt r⁻¹ with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hlt : r⁻¹ < (2 : ℝ) ^ m := hm.trans (by exact_mod_cast Nat.lt_two_pow_self)
    rw [zpow_neg, zpow_natCast]
    exact (inv_le_comm₀ (by positivity) hr_pos).2 hlt.le
  let L : ℕ := Nat.find hex
  have hL : (2 : ℝ) ^ (-(L : ℤ)) ≤ r := Nat.find_spec hex
  have hL3 : 3 ≤ L := by
    by_contra hlt
    have hge : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(L : ℤ)) :=
      (show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num).trans_le
        (zpow_le_zpow_right₀ (by norm_num) (by omega))
    linarith
  have hmin : ¬ (2 : ℝ) ^ (-((L - 1 : ℕ) : ℤ)) ≤ r := Nat.find_min hex (by omega)
  have hdouble : (2 : ℝ) ^ (-((L - 1 : ℕ) : ℤ)) = 2 * (2 : ℝ) ^ (-(L : ℤ)) := by
    rw [show -((L - 1 : ℕ) : ℤ) = (1 : ℤ) + -(L : ℤ) by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  exact ⟨L, hL3, by linarith [not_le.mp hmin], hL⟩

private lemma step1_case_large_r {Ω : Type*} {s : ℕ} {X : ℕ → ℕ → Ω → ℝ}
    {𝓕 : Set (Set (Fin s → ℝ))} {a : ℤ → ℝ} {A α β : ℝ} {M : ℕ}
    (hsub_cube : ∀ B ∈ 𝓕, B ⊆ closedUnitCube s) (ha_pos : 0 < a (-1)) (h8a : 8 * a (-1) ≤ A)
    (hα : 0 < α) (hβ : 0 < β) (hM : 2 ≤ M)
    (hr : (1 / 4 : ℝ) ≤ (1 / (2 * Real.sqrt 2)) * Real.sqrt (yVal a α β M s (-1)) *
      Real.sqrt ((s : ℝ) / (2 : ℝ) ^ M))
    (ω : Ω) {N : ℕ} (hN : N ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1))) :
    (N : ℝ) * discrepancy (prefixMatrix X N s ω) 𝓕 ≤
      Real.sqrt (α * A + β * constB * (Real.log (M : ℝ) / (s : ℝ))) *
        Real.sqrt ((s : ℝ) * (2 : ℝ) ^ M) := by
  have hlog : 0 ≤ Real.log (M : ℝ) / (s : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))) (Nat.cast_nonneg s)
  have hy_nonneg : 0 ≤ yVal a α β M s (-1) := (yVal_pos ha_pos hα hβ hM).le
  have hr2 : (1 / 16 : ℝ) ≤ (1 / 8 : ℝ) * yVal a α β M s (-1) * ((s : ℝ) / (2 : ℝ) ^ M) := by
    have h1 : (1 / 16 : ℝ) ≤ ((1 / (2 * Real.sqrt 2)) * Real.sqrt (yVal a α β M s (-1)) *
        Real.sqrt ((s : ℝ) / (2 : ℝ) ^ M)) ^ 2 := by nlinarith
    rw [mul_pow, mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt hy_nonneg, Real.sq_sqrt (by positivity)] at h1
    linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hmul : (2 : ℝ) ^ M ≤ 2 * yVal a α β M s (-1) * (s : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hr2 (show (0 : ℝ) ≤ 16 * (2 : ℝ) ^ M by positivity)
    have h2 : (1 / 8 : ℝ) * yVal a α β M s (-1) * ((s : ℝ) / (2 : ℝ) ^ M) *
        (16 * (2 : ℝ) ^ M) = 2 * yVal a α β M s (-1) * (s : ℝ) := by
      field_simp [hpow_pos.ne']; ring
    linarith
  have h8y : 8 * yVal a α β M s (-1) ≤ α * A + β * constB * (Real.log (M : ℝ) / (s : ℝ)) := by
    rw [yVal_def]
    have hcoeff : 0 ≤ β * (Real.log (M : ℝ) / (s : ℝ)) := mul_nonneg hβ.le hlog
    nlinarith [eight_mul_bSeq_neg_one_le_constB]
  have hsq : ((2 : ℝ) ^ (M + 1)) ^ 2 ≤
      (α * A + β * constB * (Real.log (M : ℝ) / (s : ℝ))) * ((s : ℝ) * (2 : ℝ) ^ M) := by
    have hpow1 : ((2 : ℝ) ^ (M + 1)) ^ 2 = 4 * (2 : ℝ) ^ M * (2 : ℝ) ^ M := by
      rw [pow_succ]; ring
    rw [hpow1]
    exact (by nlinarith : 4 * (2 : ℝ) ^ M * (2 : ℝ) ^ M ≤
      (8 * yVal a α β M s (-1)) * ((s : ℝ) * (2 : ℝ) ^ M)).trans
      (mul_le_mul_of_nonneg_right h8y (by positivity))
  have hdisc1 : discrepancy (prefixMatrix X N s ω) 𝓕 ≤ 1 :=
    discrepancy_le_one _ fun B hB ↦ volume_real_le_one_of_subset_closedUnitCube (hsub_cube B hB)
  have hN_lt : (N : ℝ) ≤ (2 : ℝ) ^ (M + 1) := by exact_mod_cast (Finset.mem_Ico.1 hN).2.le
  calc (N : ℝ) * discrepancy (prefixMatrix X N s ω) 𝓕
      ≤ (2 : ℝ) ^ (M + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
    _ = Real.sqrt (((2 : ℝ) ^ (M + 1)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt ((α * A + β * constB * (Real.log (M : ℝ) / (s : ℝ))) *
          ((s : ℝ) * (2 : ℝ) ^ M)) := Real.sqrt_le_sqrt hsq
    _ = _ := Real.sqrt_mul (by linarith [h8y, hy_nonneg]) _

private lemma exists_chaining_families {s L : ℕ} (hL : 3 ≤ L) {𝓕 : Set (Set (Fin s → ℝ))}
    (hmeas : ∀ A ∈ 𝓕, MeasurableSet A) (hsub : ∀ A ∈ 𝓕, A ⊆ closedUnitCube s)
    (hbrack : ∀ k : ℕ, setBracketingNumber 𝓕 ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ≠ ⊤) :
    ∃ (𝒜 : ℕ → Finset (Set (Fin s → ℝ))),
      (∀ k ≤ L, ∀ I ∈ 𝒜 k, MeasurableSet I ∧ I ⊆ closedUnitCube s) ∧
      (∀ k, 1 ≤ k → k ≤ L → ∀ I ∈ 𝒜 k, volume.real I ≤ (2 : ℝ) ^ (-(k : ℤ))) ∧
      (∀ k ≤ L, (𝒜 k).card ≤
        2 * (setBracketingNumber 𝓕 ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))).toNat) ∧
      ∀ A ∈ 𝓕, ∃ Q : ℕ → Set (Fin s → ℝ),
        Q 0 = ∅ ∧ Q L ⊆ A ∧ A ⊆ Q (L + 1) ∧
        (∀ k ≤ L + 1, MeasurableSet (Q k) ∧ Q k ⊆ closedUnitCube s) ∧
        (∀ k ≤ L, Q k ⊆ Q (k + 1)) ∧
        volume.real (Q (L + 1) \ Q L) ≤ (2 : ℝ) ^ (-(L : ℤ)) ∧
        (∀ k ≤ L, Q (k + 1) \ Q k ∈ 𝒜 k ∨ Q (k + 1) \ Q k = ∅) := by
  classical
  have hfin_𝓕 : ∀ A ∈ 𝓕, volume A ≠ ⊤ := fun A hA ↦
    volume_ne_top_of_subset_closedUnitCube (hsub A hA)
  have hcov_le_nat : ∀ j : ℕ, setCoveringNumber 𝓕 ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) ≤
      ((2 * (setBracketingNumber 𝓕 ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)))).toNat : ℕ) : ℕ∞) := by
    intro j
    rcases WithTop.ne_top_iff_exists.1 (hbrack j) with ⟨m, hm⟩
    have hle := setCoveringNumber_le_two_mul_setBracketingNumber 𝓕
      ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)))
    have hto : (setBracketingNumber 𝓕 ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)))).toNat = m := by
      rw [← hm]; rfl
    rw [hto, Nat.cast_mul, Nat.cast_ofNat]
    exact hle.trans_eq (by rw [← hm]; rfl)
  have hcov_ne_top : ∀ j : ℕ, setCoveringNumber 𝓕 ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) ≠ ⊤ := fun j ↦
    ne_top_of_le_ne_top WithTop.coe_ne_top (hcov_le_nat j)
  let Γ : ℕ → Finset (Set (Fin s → ℝ)) := fun k ↦
    if hk : 1 ≤ k then
      Classical.choose (exists_isSetDeltaCover_card_eq (hcov_ne_top (k - 1)))
    else ∅
  have hΓ_spec : ∀ k : ℕ, 1 ≤ k →
      IsSetDeltaCover 𝓕 ((2 : ℝ) ^ (-(k : ℤ))) (Γ k) ∧
        ((Γ k).card : ℕ∞) = setCoveringNumber 𝓕 ((2 : ℝ) ^ (-(k : ℤ))) := fun k hk ↦ by
    have hspec := Classical.choose_spec (exists_isSetDeltaCover_card_eq (hcov_ne_top (k - 1)))
    have hpow : (2 : ℝ) ^ (-((k - 1 + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(k : ℤ)) := by
      congr 1; omega
    simp only [Γ, hk, ↓reduceDIte]
    generalize Classical.choose (exists_isSetDeltaCover_card_eq (hcov_ne_top (k - 1))) = G
      at hspec ⊢
    rwa [hpow] at hspec
  have hbrackL : setBracketingNumber 𝓕 ((2 : ℝ) ^ (-(L : ℤ))) ≠ ⊤ := by
    simpa [show L - 1 + 1 = L by omega] using hbrack (L - 1)
  let Δ : Finset (Set (Fin s → ℝ) × Set (Fin s → ℝ)) :=
    Classical.choose (exists_isSetBracketingCover_card_eq hbrackL)
  have hΔ_spec : IsSetBracketingCover 𝓕 ((2 : ℝ) ^ (-(L : ℤ))) Δ ∧
      (Δ.card : ℕ∞) = setBracketingNumber 𝓕 ((2 : ℝ) ^ (-(L : ℤ))) :=
    Classical.choose_spec (exists_isSetBracketingCover_card_eq hbrackL)
  have hex_pred : ∀ (k : ℕ) (hk : 1 ≤ k) (B : Set (Fin s → ℝ)), B ∈ 𝓕 →
      ∃ U : Set (Fin s → ℝ), U ∈ (Γ k : Set (Set (Fin s → ℝ))) ∪ {∅} ∧
        U ⊆ B ∧ volume.real (B \ U) ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
    intro k hk B hB
    rcases (isSetDeltaCover_iff.1 (hΓ_spec k hk).1).2 B hB with ⟨U, hU, V, hV, hUB, hBV, hW⟩
    refine ⟨U, hU, hUB, ?_⟩
    have hU_meas : MeasurableSet U := by
      rcases hU with hU | rfl
      · exact hmeas U ((isSetDeltaCover_iff.1 (hΓ_spec k hk).1).1 U hU)
      · exact MeasurableSet.empty
    have hV_fin : volume V ≠ ⊤ := by
      rcases hV with hV | rfl
      · exact hfin_𝓕 V ((isSetDeltaCover_iff.1 (hΓ_spec k hk).1).1 V hV)
      · simp
    rw [measureReal_sdiff hUB hU_meas (hfin_𝓕 B hB)]
    rw [setBracketWeight_def] at hW
    linarith [measureReal_mono hBV hV_fin]
  let stepDown : ℕ → Set (Fin s → ℝ) → Set (Fin s → ℝ) := fun k B ↦
    if hk : 1 ≤ k then if hB : B ∈ 𝓕 then Classical.choose (hex_pred k hk B hB) else ∅ else ∅
  have hstep_mem : ∀ k B, 1 ≤ k →
      stepDown k B ∈ (Γ k : Set (Set (Fin s → ℝ))) ∪ {∅} := fun k B hk ↦ by
    by_cases hB : B ∈ 𝓕
    · simp only [stepDown, hk, ↓reduceDIte, hB]
      exact (Classical.choose_spec (hex_pred k hk B hB)).1
    · simp [stepDown, hk, hB]
  have hstep_sub : ∀ k B, stepDown k B ⊆ B := fun k B ↦ by
    by_cases hk : 1 ≤ k
    · by_cases hB : B ∈ 𝓕
      · simp only [stepDown, hk, ↓reduceDIte, hB]
        exact (Classical.choose_spec (hex_pred k hk B hB)).2.1
      · simp [stepDown, hk, hB]
    · simp [stepDown, hk]
  have hstep_vol : ∀ k B, 1 ≤ k → B ∈ 𝓕 →
      volume.real (B \ stepDown k B) ≤ (2 : ℝ) ^ (-(k : ℤ)) := fun k B hk hB ↦ by
    simp only [stepDown, hk, ↓reduceDIte, hB]
    exact (Classical.choose_spec (hex_pred k hk B hB)).2.2
  have hstep_meas_sub : ∀ k B, MeasurableSet (stepDown k B) ∧ stepDown k B ⊆ closedUnitCube s :=
    fun k B ↦ by
      by_cases hk : 1 ≤ k
      · rcases hstep_mem k B hk with hU | hU
        · have hUF : stepDown k B ∈ 𝓕 := (isSetDeltaCover_iff.1 (hΓ_spec k hk).1).1 _ hU
          exact ⟨hmeas _ hUF, hsub _ hUF⟩
        · rw [Set.mem_singleton_iff.1 hU]; exact ⟨MeasurableSet.empty, Set.empty_subset _⟩
      · simp [stepDown, hk]
  let 𝒜 : ℕ → Finset (Set (Fin s → ℝ)) := fun k ↦
    if k = L then Δ.image (fun p ↦ p.2 \ p.1)
    else if k = L - 1 then Δ.image (fun p ↦ p.1 \ stepDown (L - 1) p.1)
    else (Γ (k + 1)).image (fun B ↦ B \ stepDown k B)
  let down : ℕ → Set (Fin s → ℝ) → Set (Fin s → ℝ) := fun m B ↦
    Nat.rec B (fun j acc ↦ stepDown (L - (j + 1)) acc) m
  have hdown_zero : ∀ B, down 0 B = B := fun _ ↦ rfl
  have hdown_succ : ∀ m B, down (m + 1) B = stepDown (L - (m + 1)) (down m B) := fun _ _ ↦ rfl
  have hdown_mem : ∀ m B, 1 ≤ m → m < L →
      down m B ∈ (Γ (L - m) : Set (Set (Fin s → ℝ))) ∪ {∅} := by
    intro m B hm1 hmL
    rcases m with _ | m
    · omega
    · rw [hdown_succ]; exact hstep_mem (L - (m + 1)) (down m B) (by omega)
  have hΔ_card : Δ.card = (setBracketingNumber 𝓕 ((2 : ℝ) ^ (-(L : ℤ)))).toNat := by
    simpa using congrArg ENat.toNat hΔ_spec.2
  refine ⟨𝒜, ?_, ?_, ?_, ?_⟩
  · intro k hk I hI
    by_cases hkL : k = L
    · simp only [𝒜, hkL, ↓reduceIte, Finset.mem_image] at hI
      rcases hI with ⟨p, hp, rfl⟩
      have hbr := (isSetBracketingCover_iff.1 hΔ_spec.1).1 p hp
      exact ⟨(hmeas _ hbr.right_mem).diff (hmeas _ hbr.left_mem),
        Set.sdiff_subset.trans (hsub _ hbr.right_mem)⟩
    · by_cases hkL1 : k = L - 1
      · subst hkL1
        simp only [𝒜, hkL, ↓reduceIte, Finset.mem_image] at hI
        rcases hI with ⟨p, hp, rfl⟩
        have hbr := (isSetBracketingCover_iff.1 hΔ_spec.1).1 p hp
        exact ⟨(hmeas _ hbr.left_mem).diff (hstep_meas_sub (L - 1) p.1).1,
          Set.sdiff_subset.trans (hsub _ hbr.left_mem)⟩
      · simp only [𝒜, hkL, hkL1, ↓reduceIte, Finset.mem_image] at hI
        rcases hI with ⟨B, hB, rfl⟩
        have hBF : B ∈ 𝓕 := (isSetDeltaCover_iff.1 (hΓ_spec (k + 1) (by omega)).1).1 B hB
        exact ⟨(hmeas _ hBF).diff (hstep_meas_sub k B).1, Set.sdiff_subset.trans (hsub _ hBF)⟩
  · intro k hk1 hkL I hI
    by_cases heqL : k = L
    · subst heqL
      simp only [𝒜, ↓reduceIte, Finset.mem_image] at hI
      rcases hI with ⟨p, hp, rfl⟩
      have hbr := (isSetBracketingCover_iff.1 hΔ_spec.1).1 p hp
      rw [← setBracketWeight_eq_volume_real_sdiff hbr.subset (hmeas _ hbr.left_mem)
        (hfin_𝓕 _ hbr.right_mem)]
      exact hbr.weight_le
    · by_cases heqL1 : k = L - 1
      · subst heqL1
        simp only [𝒜, heqL, ↓reduceIte, Finset.mem_image] at hI
        rcases hI with ⟨p, hp, rfl⟩
        exact hstep_vol (L - 1) p.1 hk1 ((isSetBracketingCover_iff.1 hΔ_spec.1).1 p hp).left_mem
      · simp only [𝒜, heqL, heqL1, ↓reduceIte, Finset.mem_image] at hI
        rcases hI with ⟨B, hB, rfl⟩
        exact hstep_vol k B hk1 ((isSetDeltaCover_iff.1 (hΓ_spec (k + 1) (by omega)).1).1 B hB)
  · intro k hkL
    by_cases heqL : k = L
    · simp only [𝒜, heqL, ↓reduceIte]
      rcases WithTop.ne_top_iff_exists.1 (hbrack L) with ⟨m, hm⟩
      have hanti : (Δ.card : ℕ∞) ≤ setBracketingNumber 𝓕 ((2 : ℝ) ^ (-((L + 1 : ℕ) : ℤ))) := by
        rw [hΔ_spec.2]
        exact setBracketingNumber_anti_delta 𝓕 (zpow_le_zpow_right₀ (by norm_num) (by omega))
      rw [← hm] at hanti
      have hle : Δ.card ≤ m := WithTop.coe_le_coe.1 hanti
      have hm_eq : (setBracketingNumber 𝓕 ((2 : ℝ) ^ (-((L + 1 : ℕ) : ℤ)))).toNat = m := by
        rw [← hm]; rfl
      rw [hm_eq]
      exact Finset.card_image_le.trans (by omega)
    · by_cases heqL1 : k = L - 1
      · subst heqL1
        simp only [𝒜, heqL, ↓reduceIte]
        have hk_eq : L - 1 + 1 = L := by omega
        rw [hk_eq]
        exact Finset.card_image_le.trans (by omega)
      · simp only [𝒜, heqL, heqL1, ↓reduceIte]
        have hle : ((Γ (k + 1)).card : ℕ∞) ≤
            ((2 * (setBracketingNumber 𝓕 ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))).toNat : ℕ) : ℕ∞) :=
          (hΓ_spec (k + 1) (by omega)).2.trans_le (hcov_le_nat k)
        exact Finset.card_image_le.trans (Nat.cast_le.1 hle)
  · intro A hA
    rcases (isSetBracketingCover_iff.1 hΔ_spec.1).2 A hA with ⟨p, hpΔ, hpA⟩
    have hbr := (isSetBracketingCover_iff.1 hΔ_spec.1).1 p hpΔ
    let Q : ℕ → Set (Fin s → ℝ) := fun k ↦ if k = L + 1 then p.2 else down (L - k) p.1
    have hQL : Q L = p.1 := by simp [Q, hdown_zero]
    have hQL1 : Q (L + 1) = p.2 := by simp [Q]
    have hQ_step : ∀ k < L, Q k = stepDown k (Q (k + 1)) := fun k hk ↦ by
      simp only [Q, show k ≠ L + 1 by omega, show k + 1 ≠ L + 1 by omega, ↓reduceIte]
      rw [show L - k = (L - (k + 1)) + 1 by omega, hdown_succ,
        show L - (L - (k + 1) + 1) = k by omega]
    have hQ0 : Q 0 = ∅ := by rw [hQ_step 0 (by omega)]; simp [stepDown]
    refine ⟨Q, hQ0, hQL ▸ hpA.2.1, hQL1 ▸ hpA.2.2, ?_, ?_, ?_, ?_⟩
    · intro k hk
      by_cases hk1 : k = L + 1
      · subst hk1; rw [hQL1]; exact ⟨hmeas _ hbr.right_mem, hsub _ hbr.right_mem⟩
      · by_cases hkL : k = L
        · subst hkL; rw [hQL]; exact ⟨hmeas _ hbr.left_mem, hsub _ hbr.left_mem⟩
        · rw [hQ_step k (by omega)]; exact hstep_meas_sub k (Q (k + 1))
    · intro k hk
      by_cases hkL : k = L
      · subst hkL; rw [hQL, hQL1]; exact hbr.subset
      · rw [hQ_step k (by omega)]; exact hstep_sub k (Q (k + 1))
    · rw [hQL, hQL1, ← setBracketWeight_eq_volume_real_sdiff hbr.subset (hmeas _ hbr.left_mem)
        (hfin_𝓕 _ hbr.right_mem)]
      exact hbr.weight_le
    · intro k hk
      by_cases hkL : k = L
      · subst hkL; left; rw [hQL, hQL1]
        simp only [𝒜, ↓reduceIte, Finset.mem_image]; exact ⟨p, hpΔ, rfl⟩
      · by_cases hkL1 : k = L - 1
        · subst hkL1; left
          rw [hQ_step (L - 1) (by omega), show L - 1 + 1 = L by omega, hQL]
          simp only [𝒜, hkL, ↓reduceIte, Finset.mem_image]; exact ⟨p, hpΔ, rfl⟩
        · have hmem : Q (k + 1) ∈ (Γ (k + 1) : Set (Set (Fin s → ℝ))) ∪ {∅} := by
            simp only [Q, show k + 1 ≠ L + 1 by omega, ↓reduceIte]
            have h := hdown_mem (L - (k + 1)) p.1 (by omega) (by omega)
            rwa [show L - (L - (k + 1)) = k + 1 by omega] at h
          rcases hmem with hmemΓ | hmemE
          · left; rw [hQ_step k (by omega)]
            simp only [𝒜, hkL, hkL1, ↓reduceIte, Finset.mem_image]; exact ⟨Q (k + 1), hmemΓ, rfl⟩
          · right; rw [Set.mem_singleton_iff.1 hmemE, Set.empty_sdiff]

/-! ### 3. Step 2: Maximal Bernstein Bound on `chainingEvent` -/

private lemma bernstein_denom_le_bSeq {a : ℤ → ℝ} {α β p : ℝ} {M s L k : ℕ}
    (hL : 3 ≤ L) (hkL : k ≤ L) (hs : 1 ≤ s) (hM : 2 ≤ M) (hα : 0 < α) (hβ : 0 < β)
    (ha_pos : ∀ j : ℤ, 0 < a j) (ha0 : a (-1) = a 0)
    (ha_anti : Antitone (fun j : ℕ ↦ a (j : ℤ)))
    (hr_lb : (1 / 2 : ℝ) * ((1 / (2 * Real.sqrt 2)) * Real.sqrt (yVal a α β M s (-1)) *
      Real.sqrt ((s : ℝ) / (2 : ℝ) ^ M)) < (2 : ℝ) ^ (-(L : ℤ)))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpk : 1 ≤ k → p ≤ (2 : ℝ) ^ (-(k : ℤ))) :
    4 * p * (1 - p) + (2 / 3 : ℝ) * max p (1 - p) * (tVal a α β M s (k : ℤ) / (2 : ℝ) ^ M) ≤
      bSeq (k : ℤ) := by
  have hyk_le : yVal a α β M s (k : ℤ) ≤ yVal a α β M s (-1) := by
    rw [show yVal a α β M s (-1) = yVal a α β M s 0 by simp [yVal_def, ha0]]
    exact yVal_antitone_nat ha_anti hα hβ hM (Nat.zero_le k)
  have ht_div : tVal a α β M s (k : ℤ) / (2 : ℝ) ^ M =
      Real.sqrt (yVal a α β M s (k : ℤ)) * Real.sqrt ((s : ℝ) / (2 : ℝ) ^ M) := by
    rw [tVal_def, Real.sqrt_mul (Nat.cast_nonneg s), Real.sqrt_div (Nat.cast_nonneg s),
      mul_div_assoc, mul_div_assoc]
    congr 1
    rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity), mul_assoc,
      Real.mul_self_sqrt (by positivity)]
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have ht_bound : tVal a α β M s (k : ℤ) / (2 : ℝ) ^ M ≤
      4 * Real.sqrt 2 * (2 : ℝ) ^ (-(L : ℤ)) := by
    rw [ht_div]
    have h1 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hyk_le)
      (Real.sqrt_nonneg ((s : ℝ) / (2 : ℝ) ^ M))
    have h2 : Real.sqrt (yVal a α β M s (-1)) * Real.sqrt ((s : ℝ) / (2 : ℝ) ^ M) =
        4 * Real.sqrt 2 * ((1 / 2 : ℝ) * ((1 / (2 * Real.sqrt 2)) *
          Real.sqrt (yVal a α β M s (-1)) * Real.sqrt ((s : ℝ) / (2 : ℝ) ^ M))) := by
      field_simp [hsqrt2.ne']; ring
    linarith [mul_lt_mul_of_pos_left hr_lb (by positivity : (0 : ℝ) < 4 * Real.sqrt 2)]
  set u : ℝ := (2 / 3 : ℝ) * (tVal a α β M s (k : ℤ) / (2 : ℝ) ^ M)
  have hu_le4 : u ≤ 4 * (2 : ℝ) ^ (-(L : ℤ)) := by
    have h8 : (8 / 3 : ℝ) * Real.sqrt 2 ≤ 4 := by
      have hsq : ((8 / 3 : ℝ) * Real.sqrt 2) ^ 2 ≤ 4 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith
    have hu1 : u ≤ ((8 / 3 : ℝ) * Real.sqrt 2) * (2 : ℝ) ^ (-(L : ℤ)) := by
      simp only [u]; linarith
    exact hu1.trans (mul_le_mul_of_nonneg_right h8 (by positivity))
  have hM0_le : max p (1 - p) ≤ 1 := max_le hp1 (by linarith)
  have hM0_nonneg : 0 ≤ max p (1 - p) := le_trans hp0 (le_max_left _ _)
  have h4p : 4 * p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * p)]
  have hu_pos : 0 ≤ u :=
    mul_nonneg (by norm_num) (div_nonneg (tVal_pos (ha_pos k) hα hβ hM hs).le (by positivity))
  rw [show 4 * p * (1 - p) + (2 / 3 : ℝ) * max p (1 - p) * (tVal a α β M s (k : ℤ) / (2 : ℝ) ^ M) =
      4 * p * (1 - p) + max p (1 - p) * u by simp only [u]; ring]
  have hL8 : (2 : ℝ) ^ (-(L : ℤ)) ≤ 1 / 8 :=
    (zpow_le_zpow_right₀ (by norm_num) (by omega : -(L : ℤ) ≤ -3)).trans (by norm_num)
  rcases k with _ | k
  · rw [Nat.cast_zero, bSeq_zero]; nlinarith
  · rcases k with _ | k
    · rw [Nat.cast_one, bSeq_one]; nlinarith
    · set m : ℕ := k + 2
      set q : ℝ := (2 : ℝ) ^ (-(m : ℤ))
      have hq_pos : 0 < q := by positivity
      have hq_le : q ≤ 1 / 4 :=
        (zpow_le_zpow_right₀ (by norm_num) (by omega : -(m : ℤ) ≤ -2)).trans (by norm_num)
      have hp_le_q : p ≤ q := hpk (by omega)
      rw [max_eq_right (by linarith : p ≤ 1 - p), bSeq_of_pos (by omega),
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
      by_cases hmL : m = L
      · have hq8 : q ≤ 1 / 8 := by simpa only [q, hmL] using hL8
        have hu4q : u ≤ 4 * q := by simpa [q, hmL] using hu_le4
        have hdiff : 8 * q * (1 - q) - (4 * p + 4 * q) * (1 - p) =
            (q - p) * (4 - 4 * p - 8 * q) := by ring
        change 4 * p * (1 - p) + (1 - p) * u ≤ q * 8 * (1 - q)
        nlinarith
      · have h2L : (2 : ℝ) ^ (-(L : ℤ)) ≤ q / 2 := by
          have hle := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
            (by omega : -(L : ℤ) ≤ -(m : ℤ) + (-1))
          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show (2 : ℝ) ^ (-1 : ℤ) = (1 / 2 : ℝ) by
            norm_num] at hle
          simp only [q]; linarith
        have hdiff : 6 * q * (1 - q) - (4 * p + 2 * q) * (1 - p) =
            (q - p) * (4 - 4 * p - 6 * q) := by ring
        change 4 * p * (1 - p) + (1 - p) * u ≤ q * 8 * (1 - q)
        nlinarith

private lemma measureReal_chainingEvent_le {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → ℕ → Ω → ℝ}
    {P : Measure Ω} (hX : IsDoubleInfiniteUniform X P)
    {a : ℤ → ℝ} {α β : ℝ} {M s L k : ℕ} {I : Set (Fin s → ℝ)}
    (hI_meas : MeasurableSet I) (hI_sub : I ⊆ closedUnitCube s)
    (hL : 3 ≤ L) (hkL : k ≤ L) (hs : 1 ≤ s) (hM : 2 ≤ M) (hα : 0 < α) (hβ : 0 < β)
    (ha_pos : ∀ j : ℤ, 0 < a j) (ha0 : a (-1) = a 0)
    (ha_anti : Antitone (fun j : ℕ ↦ a (j : ℤ)))
    (hr_lb : (1 / 2 : ℝ) * ((1 / (2 * Real.sqrt 2)) * Real.sqrt (yVal a α β M s (-1)) *
      Real.sqrt ((s : ℝ) / (2 : ℝ) ^ M)) < (2 : ℝ) ^ (-(L : ℤ)))
    (hvol : 1 ≤ k → volume.real I ≤ (2 : ℝ) ^ (-(k : ℤ))) :
    P.real (chainingEvent X M s I (tVal a α β M s (k : ℤ))) ≤
      2 * Real.exp (-(yVal a α β M s (k : ℤ) * (s : ℝ) / bSeq (k : ℤ))) := by
  have := hX.isProbabilityMeasure
  set p : ℝ := volume.real I
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := volume_real_le_one_of_subset_closedUnitCube hI_sub
  set M₀ : ℝ := max p (1 - p)
  have hM0_pos : 0 < M₀ := by
    have hhalf : (1 / 2 : ℝ) ≤ M₀ := by
      rcases le_total p (1 / 2) with h | h
      · exact (by linarith : (1 / 2 : ℝ) ≤ 1 - p).trans (le_max_right _ _)
      · exact h.trans (le_max_left _ _)
    linarith
  set Z : ℕ → Ω → ℝ := fun n ω ↦ I.indicator (1 : (Fin s → ℝ) → ℝ) (rowVec X n s ω) - p
  have hZ_indep : iIndepFun Z P :=
    (hX.iIndepFun_rowVec s).comp (fun _ ↦ fun x ↦ I.indicator 1 x - p)
      (fun _ ↦ (measurable_const.indicator hI_meas).sub measurable_const)
  have hZ_meas : ∀ i < 2 ^ (M + 1), AEMeasurable (Z i) P := fun i _ ↦
    (((measurable_const.indicator hI_meas).comp (hX.measurable_rowVec i s)).sub
      measurable_const).aemeasurable
  have hZ_mean : ∀ i < 2 ^ (M + 1), P[Z i] = 0 := fun i _ ↦
    hX.integral_centered_indicator_rowVec i s hI_meas hI_sub
  have hZ_bound : ∀ i < 2 ^ (M + 1), ∀ᵐ ω ∂P, |Z i ω| ≤ M₀ := fun i _ ↦
    Filter.Eventually.of_forall fun ω ↦ by
      simp only [Z, M₀]
      by_cases hω : rowVec X i s ω ∈ I
      · simp only [Set.indicator_of_mem hω, Pi.one_apply, abs_of_nonneg (sub_nonneg.2 hp1)]
        exact le_max_right _ _
      · simp only [Set.indicator_of_notMem hω, zero_sub, abs_neg, abs_of_nonneg hp0]
        exact le_max_left _ _
  set V : ℝ := (2 : ℝ) ^ (M + 1) * (p * (1 - p))
  have hZ_var : ∑ i ∈ Finset.range (2 ^ (M + 1)), ∫ ω, Z i ω ^ 2 ∂P ≤ V := by
    have hterm : ∀ i ∈ Finset.range (2 ^ (M + 1)), ∫ ω, Z i ω ^ 2 ∂P = p * (1 - p) := fun i _ ↦
      hX.integral_sq_centered_indicator_rowVec i s hI_meas hI_sub
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp [V]
  set t : ℝ := tVal a α β M s (k : ℤ)
  have ht_pos : 0 < t := tVal_pos (ha_pos k) hα hβ hM hs
  have hsub_ev : chainingEvent X M s I t ⊆
      {ω | ∃ N ∈ Finset.Icc 1 (2 ^ (M + 1)), t < |∑ i ∈ Finset.range N, Z i ω|} := by
    intro ω hω
    rcases mem_chainingEvent_iff.1 hω with ⟨N, hN, hgt⟩
    refine ⟨N, Finset.mem_Icc.2 ⟨Nat.one_le_two_pow.trans (Finset.mem_Ico.1 hN).1,
      (Finset.mem_Ico.1 hN).2.le⟩, ?_⟩
    simpa [Z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] using hgt
  have hmono := (measureReal_mono hsub_ev (measure_ne_top P _)).trans
    (hZ_indep.measureReal_max_abs_partialSum_gt_le_two_mul_exp_bernstein_of_le
      hZ_meas hZ_mean hZ_bound hM0_pos hZ_var ht_pos)
  refine hmono.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
  set D : ℝ := 4 * p * (1 - p) + (2 / 3 : ℝ) * M₀ * (t / (2 : ℝ) ^ M)
  have hD_pos : 0 < D := add_pos_of_nonneg_of_pos (by nlinarith) (by positivity)
  have hD_le : D ≤ bSeq (k : ℤ) :=
    bernstein_denom_le_bSeq hL hkL hs hM hα hβ ha_pos ha0 ha_anti hr_lb hp0 hp1 hvol
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hdenom_eq : 2 * V + (2 / 3 : ℝ) * M₀ * t = (2 : ℝ) ^ M * D := by
    simp only [V, D]; rw [pow_succ]; field_simp [h2M_pos.ne']; ring
  rw [hdenom_eq, neg_div, ← div_div, tVal_sq_div_pow (ha_pos k) hα hβ hM, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left
    (mul_pos (yVal_pos (ha_pos k) hα hβ hM) (by exact_mod_cast hs)).le hD_pos hD_le

/-! ### 4. Step 3 & Step 4: Parametric Dyadic Chaining Master Theorem -/

private lemma exists_measurable_bad_set_block {Ω : Type*} [MeasurableSpace Ω] {s : ℕ}
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (hX : IsDoubleInfiniteUniform X P)
    {𝓕 : Set (Set (Fin s → ℝ))} {a : ℤ → ℝ} {A α β : ℝ} {M : ℕ}
    (hs : 1 ≤ s) (hM : 2 ≤ M) (hα : 1 < α) (hβ : 1 < β)
    (hmeas : ∀ B ∈ 𝓕, MeasurableSet B) (hsub : ∀ B ∈ 𝓕, B ⊆ closedUnitCube s)
    (ha_pos : ∀ k : ℤ, 0 < a k) (ha0 : a (-1) = a 0)
    (ha_anti : Antitone (fun k : ℕ ↦ a (k : ℤ)))
    (ha_summ : Summable (fun k : ℕ ↦ Real.sqrt (a (k : ℤ))))
    (hA : A = 2 * (sumFromNegOne (fun k ↦ Real.sqrt (a k))) ^ 2)
    (h8a : 8 * a (-1) ≤ A)
    (hcard : ∀ k : ℕ,
      setBracketingNumber 𝓕 ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ≠ ⊤ ∧
      (2 : ℝ) ^ (k + 1) * ((1 + (s : ℝ)) ^ α) *
        (4 * ((setBracketingNumber 𝓕 ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))).toNat : ℝ)) ≤
          Real.exp (α * (s : ℝ) * (a (k : ℤ) / bSeq (k : ℤ)))) :
    ∃ E : Set Ω, MeasurableSet E ∧
      P E < ENNReal.ofReal (1 / ((1 + (s : ℝ)) ^ α * (M : ℝ) ^ β)) ∧
      ∀ ω ∉ E, ∀ N ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)),
        discrepancy (prefixMatrix X N s ω) 𝓕 ≤
          Real.sqrt (α * A + β * constB * (Real.log (log2 (N : ℝ)) / (s : ℝ))) *
            Real.sqrt ((s : ℝ) / (N : ℝ)) := by
  have := hX.isProbabilityMeasure
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hconvert : ∀ (ω : Ω) (N : ℕ), N ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)) →
      (N : ℝ) * discrepancy (prefixMatrix X N s ω) 𝓕 ≤
        Real.sqrt (α * A + β * constB * (Real.log (M : ℝ) / (s : ℝ))) *
          Real.sqrt ((s : ℝ) * (2 : ℝ) ^ M) →
      discrepancy (prefixMatrix X N s ω) 𝓕 ≤
        Real.sqrt (α * A + β * constB * (Real.log (log2 (N : ℝ)) / (s : ℝ))) *
          Real.sqrt ((s : ℝ) / (N : ℝ)) := by
    intro ω N hN hbound
    have hpow_le : 2 ^ M ≤ N := (Finset.mem_Ico.1 hN).1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast (Nat.one_le_two_pow (n := M)).trans hpow_le
    have h1 : discrepancy (prefixMatrix X N s ω) 𝓕 ≤
        Real.sqrt (α * A + β * constB * (Real.log (M : ℝ) / (s : ℝ))) *
          (Real.sqrt ((s : ℝ) * (2 : ℝ) ^ M) / (N : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hN_pos, mul_comm]; exact hbound
    have hrad1 : Real.sqrt (α * A + β * constB * (Real.log (M : ℝ) / (s : ℝ))) ≤
        Real.sqrt (α * A + β * constB * (Real.log (log2 (N : ℝ)) / (s : ℝ))) := by
      refine Real.sqrt_le_sqrt ?_
      have hc : 0 ≤ β * constB := mul_nonneg hβ0.le constB_pos.le
      have hd := div_le_div_of_nonneg_right (log_le_log_log2_of_pow_le hpow_le (by omega))
        (Nat.cast_nonneg s)
      nlinarith
    have hrad2 : Real.sqrt ((s : ℝ) * (2 : ℝ) ^ M) / (N : ℝ) ≤ Real.sqrt ((s : ℝ) / (N : ℝ)) := by
      rw [div_le_iff₀ hN_pos]
      have hpow_r : (2 : ℝ) ^ M ≤ (N : ℝ) := by exact_mod_cast hpow_le
      have hsq : (s : ℝ) * (2 : ℝ) ^ M ≤ (Real.sqrt ((s : ℝ) / (N : ℝ)) * (N : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity),
          show (s : ℝ) / (N : ℝ) * (N : ℝ) ^ 2 = (s : ℝ) * (N : ℝ) by field_simp [hN_pos.ne']]
        exact mul_le_mul_of_nonneg_left hpow_r (Nat.cast_nonneg s)
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    exact h1.trans (mul_le_mul hrad1 hrad2 (by positivity) (Real.sqrt_nonneg _))
  set r : ℝ := (1 / (2 * Real.sqrt 2)) * Real.sqrt (yVal a α β M s (-1)) *
    Real.sqrt ((s : ℝ) / (2 : ℝ) ^ M)
  have hr_pos : 0 < r := by
    have := yVal_pos (s := s) (ha_pos (-1)) hα0 hβ0 hM
    positivity
  by_cases hr_ge : (1 / 4 : ℝ) ≤ r
  · refine ⟨∅, MeasurableSet.empty, ?_, fun ω _ N hN ↦
      hconvert ω N hN (step1_case_large_r hsub (ha_pos (-1)) h8a hα0 hβ0 hM hr_ge ω hN)⟩
    rw [measure_empty]; exact ENNReal.ofReal_pos.2 (by positivity)
  · rcases exists_dyadic_level hr_pos (not_le.mp hr_ge) with ⟨L, hL, hr_lb, hr_ub⟩
    rcases exists_chaining_families hL hmeas hsub (fun k ↦ (hcard k).1) with
      ⟨𝒜, h𝒜_meas, h𝒜_vol, h𝒜_card, hchain⟩
    let E : Set Ω := ⋃ k ∈ Finset.range (L + 1), ⋃ I ∈ 𝒜 k,
      chainingEvent X M s I (tVal a α β M s (k : ℤ))
    have hE_meas : MeasurableSet E :=
      Finset.measurableSet_biUnion _ fun k hk ↦ Finset.measurableSet_biUnion _ fun I hI ↦
        measurableSet_chainingEvent hX M s
          (h𝒜_meas k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) I hI).1 _
    refine ⟨E, hE_meas, ?_, ?_⟩
    · -- Step 3: level-wise union bound
      have hlevel : ∀ k ∈ Finset.range (L + 1),
          P.real (⋃ I ∈ 𝒜 k, chainingEvent X M s I (tVal a α β M s (k : ℤ))) ≤
            (1 / 2 : ℝ) ^ (k + 1) / ((1 + (s : ℝ)) ^ α * (M : ℝ) ^ β) := by
        intro k hk
        have hkL : k ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have hsum_le : P.real (⋃ I ∈ 𝒜 k, chainingEvent X M s I (tVal a α β M s (k : ℤ))) ≤
            ((𝒜 k).card : ℝ) *
              (2 * Real.exp (-(yVal a α β M s (k : ℤ) * (s : ℝ) / bSeq (k : ℤ)))) := by
          refine (measureReal_biUnion_finset_le _ _).trans ?_
          calc ∑ I ∈ 𝒜 k, P.real (chainingEvent X M s I (tVal a α β M s (k : ℤ)))
              ≤ ∑ _I ∈ 𝒜 k,
                  (2 * Real.exp (-(yVal a α β M s (k : ℤ) * (s : ℝ) / bSeq (k : ℤ)))) :=
                Finset.sum_le_sum fun I hI ↦
                  measureReal_chainingEvent_le hX (h𝒜_meas k hkL I hI).1 (h𝒜_meas k hkL I hI).2
                    hL hkL hs hM hα0 hβ0 ha_pos ha0 ha_anti hr_lb (fun hk1 ↦ h𝒜_vol k hk1 hkL I hI)
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        refine hsum_le.trans ?_
        have hcard_r : (2 : ℝ) * ((𝒜 k).card : ℝ) ≤
            4 * ((setBracketingNumber 𝓕 ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))).toNat : ℝ) := by
          have hcast : ((𝒜 k).card : ℝ) ≤
              2 * ((setBracketingNumber 𝓕 ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))).toNat : ℝ) := by
            exact_mod_cast h𝒜_card k hkL
          linarith
        have hexp_split :
            Real.exp (-(yVal a α β M s (k : ℤ) * (s : ℝ) / bSeq (k : ℤ))) =
              Real.exp (-(α * (s : ℝ) * (a (k : ℤ) / bSeq (k : ℤ)))) * ((M : ℝ) ^ β)⁻¹ := by
          have hb_ne : bSeq (k : ℤ) ≠ 0 := (bSeq_pos k).ne'
          rw [show -(yVal a α β M s (k : ℤ) * (s : ℝ) / bSeq (k : ℤ)) =
              -(α * (s : ℝ) * (a (k : ℤ) / bSeq (k : ℤ))) + -(β * Real.log (M : ℝ)) by
            rw [yVal_def]; field_simp [hb_ne, hs_pos.ne']; ring,
            Real.exp_add, Real.rpow_def_of_pos hM_pos, mul_comm (Real.log (M : ℝ)),
            ← Real.exp_neg]
        have hprod_le :
            (2 : ℝ) ^ (k + 1) * ((1 + (s : ℝ)) ^ α * (M : ℝ) ^ β) *
              (((𝒜 k).card : ℝ) *
                (2 * Real.exp (-(yVal a α β M s (k : ℤ) * (s : ℝ) / bSeq (k : ℤ))))) ≤ 1 := by
          rw [hexp_split]
          have hrearr :
              (2 : ℝ) ^ (k + 1) * ((1 + (s : ℝ)) ^ α * (M : ℝ) ^ β) *
                (((𝒜 k).card : ℝ) *
                  (2 * (Real.exp (-(α * (s : ℝ) * (a (k : ℤ) / bSeq (k : ℤ)))) *
                    ((M : ℝ) ^ β)⁻¹))) =
                (2 : ℝ) ^ (k + 1) * (1 + (s : ℝ)) ^ α * (2 * ((𝒜 k).card : ℝ)) *
                  Real.exp (-(α * (s : ℝ) * (a (k : ℤ) / bSeq (k : ℤ)))) *
                  ((M : ℝ) ^ β * ((M : ℝ) ^ β)⁻¹) := by ring
          rw [hrearr, mul_inv_cancel₀ (Real.rpow_pos_of_pos hM_pos β).ne', mul_one]
          have hstep1 := (mul_le_mul_of_nonneg_left hcard_r (by positivity)).trans (hcard k).2
          calc (2 : ℝ) ^ (k + 1) * (1 + (s : ℝ)) ^ α * (2 * ((𝒜 k).card : ℝ)) *
                  Real.exp (-(α * (s : ℝ) * (a (k : ℤ) / bSeq (k : ℤ))))
              ≤ Real.exp (α * (s : ℝ) * (a (k : ℤ) / bSeq (k : ℤ))) *
                  Real.exp (-(α * (s : ℝ) * (a (k : ℤ) / bSeq (k : ℤ)))) :=
                mul_le_mul_of_nonneg_right hstep1 (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        rw [one_div_pow, div_div, le_div_iff₀ (by positivity), mul_comm]
        exact hprod_le
      have hgeom :
          ∑ k ∈ Finset.range (L + 1), (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ (L + 1) := by
        have h1 : ∑ k ∈ Finset.range (L + 1), (1 / 2 : ℝ) ^ (k + 1) =
            (1 / 2 : ℝ) * ∑ k ∈ Finset.range (L + 1), (1 / 2 : ℝ) ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
        rw [h1, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]; ring
      have hE_real : P.real E < 1 / ((1 + (s : ℝ)) ^ α * (M : ℝ) ^ β) := by
        calc P.real E
            ≤ ∑ k ∈ Finset.range (L + 1),
                P.real (⋃ I ∈ 𝒜 k, chainingEvent X M s I (tVal a α β M s (k : ℤ))) :=
              measureReal_biUnion_finset_le _ _
          _ ≤ ∑ k ∈ Finset.range (L + 1),
                (1 / 2 : ℝ) ^ (k + 1) / ((1 + (s : ℝ)) ^ α * (M : ℝ) ^ β) :=
              Finset.sum_le_sum hlevel
          _ = (1 - (1 / 2 : ℝ) ^ (L + 1)) / ((1 + (s : ℝ)) ^ α * (M : ℝ) ^ β) := by
              rw [← Finset.sum_div, hgeom]
          _ < 1 / ((1 + (s : ℝ)) ^ α * (M : ℝ) ^ β) :=
              div_lt_div_of_pos_right
                (by linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (L + 1)]) (by positivity)
      rw [← ENNReal.ofReal_toReal (measure_ne_top P E)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hE_real
    · -- Step 1 deterministic inclusion
      intro ω hω N hN
      refine hconvert ω N hN ?_
      have hN_lt : (N : ℝ) ≤ (2 : ℝ) ^ (M + 1) := by exact_mod_cast (Finset.mem_Ico.1 hN).2.le
      have hN_pos : (0 : ℝ) < (N : ℝ) := by
        exact_mod_cast (Nat.one_le_two_pow (n := M)).trans (Finset.mem_Ico.1 hN).1
      set R : ℝ := Real.sqrt (α * A + β * constB * (Real.log (M : ℝ) / (s : ℝ))) *
        Real.sqrt ((s : ℝ) * (2 : ℝ) ^ M)
      rw [mul_comm, ← le_div_iff₀ hN_pos]
      refine discrepancy_le_of_forall _ (div_nonneg (by positivity) hN_pos.le) fun B hB ↦ ?_
      rw [abs_normLocalDiscrepancy_eq, NumberTheory.Discrepancy.localDiscrepancy_def,
        pointCount_prefixMatrix_eq_sum_indicator]
      refine div_le_div_of_nonneg_right ?_ hN_pos.le
      rcases hchain B hB with ⟨Q, hQ0, hQLB, hBQL1, hQ_meas, hQ_mono, hQ_vol, hQ_mem⟩
      have hdev : ∀ k ≤ L,
          |(∑ n ∈ Finset.range N, (Q (k + 1) \ Q k).indicator (1 : (Fin s → ℝ) → ℝ)
            (rowVec X n s ω)) - (N : ℝ) * volume.real (Q (k + 1) \ Q k)| ≤
            tVal a α β M s (k : ℤ) := fun k hk ↦ by
        rcases hQ_mem k hk with hmem | hEmpty
        · by_contra hgt
          exact hω (Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
            (Set.mem_biUnion hmem (mem_chainingEvent_iff.2 ⟨N, hN, not_le.mp hgt⟩)))
        · rw [hEmpty]
          simp only [Set.indicator_empty, Finset.sum_const_zero, measureReal_empty, mul_zero,
            sub_zero, abs_zero]
          exact (tVal_pos (ha_pos k) hα0 hβ0 hM hs).le
      have hN_vol : (N : ℝ) * (2 : ℝ) ^ (-(L : ℤ)) ≤ tVal a α β M s (-1) := by
        have hprod : (2 : ℝ) ^ (M + 1) * r = (1 / Real.sqrt 2) * tVal a α β M s (-1) := by
          simp only [r, tVal_def]
          rw [Real.sqrt_div (Nat.cast_nonneg s), Real.sqrt_mul (Nat.cast_nonneg s), pow_succ]
          have hpos : Real.sqrt ((2 : ℝ) ^ M) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
          have hpos2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
          field_simp [hpos, hpos2]
          rw [Real.sq_sqrt (by positivity), mul_comm]
        have hinv : 1 / Real.sqrt 2 ≤ 1 :=
          (div_le_one (by positivity)).2
            (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
        have hle1 := mul_le_mul hN_lt hr_ub (by positivity) (by positivity)
        nlinarith [tVal_pos (ha_pos (-1)) hα0 hβ0 hM hs]
      have hQ_fin : ∀ k ≤ L + 1, volume (Q k) ≠ ⊤ := fun k hk ↦
        volume_ne_top_of_subset_closedUnitCube (hQ_meas k hk).2
      have hvol_QL1 := volume_real_telescope Q hQ0 (L + 1)
        (fun k hk ↦ hQ_mono k (Nat.lt_succ_iff.1 hk)) (fun k hk ↦ (hQ_meas k hk).1) hQ_fin
      have hvol_QL := volume_real_telescope Q hQ0 L (fun k hk ↦ hQ_mono k hk.le)
        (fun k hk ↦ (hQ_meas k (Nat.le_succ_of_le hk)).1)
        (fun k hk ↦ hQ_fin k (Nat.le_succ_of_le hk))
      have hvol_gap : volume.real (Q (L + 1)) - volume.real (Q L) ≤ (2 : ℝ) ^ (-(L : ℤ)) := by
        rwa [← measureReal_sdiff (hQ_mono L le_rfl) (hQ_meas L (Nat.le_succ L)).1
          (hQ_fin (L + 1) le_rfl)]
      have hvol_B_le := measureReal_mono hBQL1 (hQ_fin (L + 1) le_rfl)
      have hvol_QL_le := measureReal_mono hQLB (volume_ne_top_of_subset_closedUnitCube (hsub B hB))
      have hsum_t : tVal a α β M s (-1) + ∑ k ∈ Finset.range (L + 1), tVal a α β M s (k : ℤ) ≤ R :=
        sum_tVal_le_bound ha_pos ha_summ hA hα0 hβ0 hM
      rw [abs_le]
      constructor
      · have hind_ge : ∑ k ∈ Finset.range L, ∑ n ∈ Finset.range N,
            (Q (k + 1) \ Q k).indicator (1 : (Fin s → ℝ) → ℝ) (rowVec X n s ω) ≤
            ∑ n ∈ Finset.range N, B.indicator (1 : (Fin s → ℝ) → ℝ) (rowVec X n s ω) := by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [← indicator_telescope Q hQ0 L (fun k hk ↦ hQ_mono k hk.le)]
          exact Set.indicator_le_indicator_of_subset hQLB (fun _ ↦ zero_le_one) _
        have hstep : (N : ℝ) * volume.real (Q L) - ∑ k ∈ Finset.range L, tVal a α β M s (k : ℤ) ≤
            ∑ k ∈ Finset.range L, ∑ n ∈ Finset.range N,
              (Q (k + 1) \ Q k).indicator (1 : (Fin s → ℝ) → ℝ) (rowVec X n s ω) := by
          rw [hvol_QL, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_le_sum fun k hk ↦ by
            linarith [(abs_le.1 (hdev k (Finset.mem_range.1 hk).le)).1]
        have hsum_L : ∑ k ∈ Finset.range L, tVal a α β M s (k : ℤ) ≤
            ∑ k ∈ Finset.range (L + 1), tVal a α β M s (k : ℤ) := by
          rw [Finset.sum_range_succ]; linarith [(tVal_pos (ha_pos L) hα0 hβ0 hM hs).le]
        have hgap := mul_le_mul_of_nonneg_left (by linarith :
          volume.real B - volume.real (Q L) ≤ (2 : ℝ) ^ (-(L : ℤ))) hN_pos.le
        linarith
      · have hind_le :
            ∑ n ∈ Finset.range N, B.indicator (1 : (Fin s → ℝ) → ℝ) (rowVec X n s ω) ≤
              ∑ k ∈ Finset.range (L + 1), ∑ n ∈ Finset.range N,
                (Q (k + 1) \ Q k).indicator (1 : (Fin s → ℝ) → ℝ) (rowVec X n s ω) := by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [← indicator_telescope Q hQ0 (L + 1) (fun k hk ↦ hQ_mono k (Nat.lt_succ_iff.1 hk))]
          exact Set.indicator_le_indicator_of_subset hBQL1 (fun _ ↦ zero_le_one) _
        have hstep :
            ∑ k ∈ Finset.range (L + 1), ∑ n ∈ Finset.range N,
              (Q (k + 1) \ Q k).indicator (1 : (Fin s → ℝ) → ℝ) (rowVec X n s ω) ≤
              (N : ℝ) * volume.real (Q (L + 1)) +
                ∑ k ∈ Finset.range (L + 1), tVal a α β M s (k : ℤ) := by
          rw [hvol_QL1, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun k hk ↦ by
            linarith [(abs_le.1 (hdev k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))).2]
        have hgap := mul_le_mul_of_nonneg_left (by linarith :
          volume.real (Q (L + 1)) - volume.real B ≤ (2 : ℝ) ^ (-(L : ℤ))) hN_pos.le
        linarith

private lemma tsum_lt_tsum_ennreal {f g : ℕ → ENNReal} (hle : ∀ n, f n ≤ g n)
    (hlt : f 0 < g 0) (hg : ∑' n, g n ≠ ⊤) :
    ∑' n, f n < ∑' n, g n := by
  rw [tsum_eq_add_tsum_ite (f := f) 0, tsum_eq_add_tsum_ite (f := g) 0]
  refine ENNReal.add_lt_add_of_lt_of_le ?_ hlt ?_
  · refine ne_top_of_le_ne_top hg (tsum_le_tsum fun n ↦ ?_)
    split_ifs <;> [exact bot_le; exact hle n]
  · exact tsum_le_tsum fun n ↦ by split_ifs <;> [exact le_rfl; exact hle n]

/-- **Parametric measurable bad-set theorem** (Section 2, Remark 3): for any dimension-indexed
measurable family `𝓕 s` of subsets of `[0, 1]^s` satisfying the dyadic bracketing cardinality
bound, there exists a measurable exceptional set `E` with
`P E < ENNReal.ofReal ((realZeta α - 1) * (realZeta β - 1))` outside which the simultaneous
discrepancy bound holds for all `s ≥ 1` and `N ≥ 2`. -/
theorem exists_measurable_bad_set_family_bound {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (hX : IsDoubleInfiniteUniform X P)
    (𝓕 : (s : ℕ) → Set (Set (Fin s → ℝ))) (a : ℕ → ℤ → ℝ) (A : ℕ → ℝ) {α β : ℝ}
    (hα : 1 < α) (hβ : 1 < β)
    (hmeas : ∀ s, 1 ≤ s → ∀ B ∈ 𝓕 s, MeasurableSet B)
    (hsub : ∀ s, 1 ≤ s → ∀ B ∈ 𝓕 s, B ⊆ closedUnitCube s)
    (ha_pos : ∀ s, 1 ≤ s → ∀ k : ℤ, 0 < a s k)
    (ha0 : ∀ s, 1 ≤ s → a s (-1) = a s 0)
    (ha_anti : ∀ s, 1 ≤ s → Antitone (fun k : ℕ ↦ a s (k : ℤ)))
    (ha_summ : ∀ s, 1 ≤ s → Summable (fun k : ℕ ↦ Real.sqrt (a s (k : ℤ))))
    (hA : ∀ s, 1 ≤ s → A s = 2 * (sumFromNegOne (fun k ↦ Real.sqrt (a s k))) ^ 2)
    (h8a : ∀ s, 1 ≤ s → 8 * a s (-1) ≤ A s)
    (hA3 : ∀ s, 1 ≤ s → 3 ≤ A s)
    (hcard : ∀ s, 1 ≤ s → ∀ k : ℕ,
      setBracketingNumber (𝓕 s) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ≠ ⊤ ∧
      (2 : ℝ) ^ (k + 1) * ((1 + (s : ℝ)) ^ α) *
        (4 * ((setBracketingNumber (𝓕 s) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))).toNat : ℝ)) ≤
          Real.exp (α * (s : ℝ) * (a s (k : ℤ) / bSeq (k : ℤ)))) :
    ∃ E : Set Ω, MeasurableSet E ∧
      P E < ENNReal.ofReal ((realZeta α - 1) * (realZeta β - 1)) ∧
      ∀ ω ∉ E, ∀ s, 1 ≤ s → ∀ N, 2 ≤ N →
        discrepancy (prefixMatrix X N s ω) (𝓕 s) ≤
          Real.sqrt (α * A s + β * constB * (Real.log (log2 (N : ℝ)) / (s : ℝ))) *
            Real.sqrt ((s : ℝ) / (N : ℝ)) := by
  classical
  have hblock : ∀ s m : ℕ, ∃ E : Set Ω, MeasurableSet E ∧
      P E < ENNReal.ofReal (1 / ((1 + ((s + 1 : ℕ) : ℝ)) ^ α * ((m + 2 : ℕ) : ℝ) ^ β)) ∧
      ∀ ω ∉ E, ∀ N ∈ Finset.Ico (2 ^ (m + 2)) (2 ^ (m + 2 + 1)),
        discrepancy (prefixMatrix X N (s + 1) ω) (𝓕 (s + 1)) ≤
          Real.sqrt (α * A (s + 1) +
            β * constB * (Real.log (log2 (N : ℝ)) / ((s + 1 : ℕ) : ℝ))) *
            Real.sqrt (((s + 1 : ℕ) : ℝ) / (N : ℝ)) := fun s m ↦
    exists_measurable_bad_set_block (s := s + 1) (M := m + 2) hX (by omega) (by omega) hα hβ
      (hmeas (s + 1) (by omega)) (hsub (s + 1) (by omega))
      (ha_pos (s + 1) (by omega)) (ha0 (s + 1) (by omega))
      (ha_anti (s + 1) (by omega)) (ha_summ (s + 1) (by omega))
      (hA (s + 1) (by omega)) (h8a (s + 1) (by omega)) (hcard (s + 1) (by omega))
  let Bad : ℕ → ℕ → Set Ω := fun s m ↦ Classical.choose (hblock s m)
  have hBad_spec := fun s m ↦ Classical.choose_spec (hblock s m)
  let BadS : ℕ → Set Ω := fun s ↦ ⋃ m : ℕ, Bad s m
  let E : Set Ω := ⋃ s : ℕ, BadS s
  have hE_meas : MeasurableSet E :=
    MeasurableSet.iUnion fun s ↦ MeasurableSet.iUnion fun m ↦ (hBad_spec s m).1
  have hterm_eq : ∀ s m : ℕ,
      1 / ((1 + ((s + 1 : ℕ) : ℝ)) ^ α * ((m + 2 : ℕ) : ℝ) ^ β) =
        ((s + 2 : ℕ) : ℝ) ^ (-α) * ((m + 2 : ℕ) : ℝ) ^ (-β) := fun s m ↦ by
    rw [show (1 : ℝ) + ((s + 1 : ℕ) : ℝ) = ((s + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _), one_div, mul_inv]
  have hsum_m : ∀ s : ℕ,
      ∑' m : ℕ, ENNReal.ofReal (((s + 2 : ℕ) : ℝ) ^ (-α) * ((m + 2 : ℕ) : ℝ) ^ (-β)) =
        ENNReal.ofReal (((s + 2 : ℕ) : ℝ) ^ (-α) * (realZeta β - 1)) := fun s ↦ by
    have hhs := (hasSum_realZeta_sub_one hβ).mul_left (((s + 2 : ℕ) : ℝ) ^ (-α))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hhs.summable, hhs.tsum_eq]
  have hsum_s :
      ∑' s : ℕ, ENNReal.ofReal (((s + 2 : ℕ) : ℝ) ^ (-α) * (realZeta β - 1)) =
        ENNReal.ofReal ((realZeta α - 1) * (realZeta β - 1)) := by
    have hhs := (hasSum_realZeta_sub_one hα).mul_right (realZeta β - 1)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ mul_nonneg (by positivity) (realZeta_sub_one_pos hβ).le) hhs.summable, hhs.tsum_eq]
  have hBadS_lt : ∀ s : ℕ,
      P (BadS s) < ENNReal.ofReal (((s + 2 : ℕ) : ℝ) ^ (-α) * (realZeta β - 1)) := fun s ↦ by
    have hlt_m : ∀ m, P (Bad s m) <
        ENNReal.ofReal (((s + 2 : ℕ) : ℝ) ^ (-α) * ((m + 2 : ℕ) : ℝ) ^ (-β)) := fun m ↦ by
      rw [← hterm_eq s m]; exact (hBad_spec s m).2.1
    exact (measure_iUnion_le _).trans_lt ((tsum_lt_tsum_ennreal (fun m ↦ (hlt_m m).le) (hlt_m 0)
      (by rw [hsum_m s]; exact ENNReal.ofReal_ne_top)).trans_eq (hsum_m s))
  have hE_lt : P E < ENNReal.ofReal ((realZeta α - 1) * (realZeta β - 1)) :=
    (measure_iUnion_le _).trans_lt ((tsum_lt_tsum_ennreal (fun s ↦ (hBadS_lt s).le) (hBadS_lt 0)
      (by rw [hsum_s]; exact ENNReal.ofReal_ne_top)).trans_eq hsum_s)
  refine ⟨E, hE_meas, hE_lt, fun ω hω s hs N hN ↦ ?_⟩
  by_cases hN4 : N < 4
  · have hdisc1 : discrepancy (prefixMatrix X N s ω) (𝓕 s) ≤ 1 :=
      discrepancy_le_one _ fun B hB ↦
        volume_real_le_one_of_subset_closedUnitCube (hsub s hs B hB)
    have hterm2 : 0 ≤ β * constB * (Real.log (log2 (N : ℝ)) / (s : ℝ)) :=
      mul_nonneg (mul_nonneg (by linarith) constB_pos.le)
        (div_nonneg (log_log2_nonneg_of_two_le hN) (Nat.cast_nonneg s))
    have hN3 : (N : ℝ) ≤ 3 := by exact_mod_cast (by omega : N ≤ 3)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hs_ge : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hA_ge : 3 ≤ α * A s := by nlinarith [hA3 s hs]
    have hprod_ge : 1 ≤ (α * A s + β * constB * (Real.log (log2 (N : ℝ)) / (s : ℝ))) *
        ((s : ℝ) / (N : ℝ)) := by rw [← mul_div_assoc, one_le_div hN_pos]; nlinarith
    refine hdisc1.trans ?_
    rw [← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hprod_ge)
  · obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    let M : ℕ := Nat.log 2 N
    have hM2 : 2 ≤ M := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hN_mem : N ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1)) :=
      Finset.mem_Ico.2 ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) N⟩
    have hnot : ω ∉ Bad s' (M - 2) := fun hmem ↦
      hω (Set.mem_iUnion.2 ⟨s', Set.mem_iUnion.2 ⟨M - 2, hmem⟩⟩)
    exact (hBad_spec s' (M - 2)).2.2 ω hnot N
      (by simpa [show M - 2 + 2 = M by omega] using hN_mem)

/-- **Parametric simultaneous discrepancy probability bound** (Section 2, Remark 3):
for any dimension-indexed measurable family `𝓕 s` of subsets of `[0, 1]^s` satisfying the dyadic
bracketing cardinality bound, the event that the discrepancy bound holds simultaneously for all
`s ≥ 1` and `N ≥ 2` has probability strictly greater than
`1 - (realZeta α - 1) * (realZeta β - 1)`. -/
theorem prob_discrepancy_family_bound {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (hX : IsDoubleInfiniteUniform X P)
    (𝓕 : (s : ℕ) → Set (Set (Fin s → ℝ))) (a : ℕ → ℤ → ℝ) (A : ℕ → ℝ) {α β : ℝ}
    (hα : 1 < α) (hβ : 1 < β)
    (hmeas : ∀ s, 1 ≤ s → ∀ B ∈ 𝓕 s, MeasurableSet B)
    (hsub : ∀ s, 1 ≤ s → ∀ B ∈ 𝓕 s, B ⊆ closedUnitCube s)
    (ha_pos : ∀ s, 1 ≤ s → ∀ k : ℤ, 0 < a s k)
    (ha0 : ∀ s, 1 ≤ s → a s (-1) = a s 0)
    (ha_anti : ∀ s, 1 ≤ s → Antitone (fun k : ℕ ↦ a s (k : ℤ)))
    (ha_summ : ∀ s, 1 ≤ s → Summable (fun k : ℕ ↦ Real.sqrt (a s (k : ℤ))))
    (hA : ∀ s, 1 ≤ s → A s = 2 * (sumFromNegOne (fun k ↦ Real.sqrt (a s k))) ^ 2)
    (h8a : ∀ s, 1 ≤ s → 8 * a s (-1) ≤ A s)
    (hA3 : ∀ s, 1 ≤ s → 3 ≤ A s)
    (hcard : ∀ s, 1 ≤ s → ∀ k : ℕ,
      setBracketingNumber (𝓕 s) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ≠ ⊤ ∧
      (2 : ℝ) ^ (k + 1) * ((1 + (s : ℝ)) ^ α) *
        (4 * ((setBracketingNumber (𝓕 s) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))).toNat : ℝ)) ≤
          Real.exp (α * (s : ℝ) * (a s (k : ℤ) / bSeq (k : ℤ)))) :
    1 - (realZeta α - 1) * (realZeta β - 1) <
      P.real {ω | ∀ s, 1 ≤ s → ∀ N, 2 ≤ N →
        discrepancy (prefixMatrix X N s ω) (𝓕 s) ≤
          Real.sqrt (α * A s + β * constB * (Real.log (log2 (N : ℝ)) / (s : ℝ))) *
            Real.sqrt ((s : ℝ) / (N : ℝ))} := by
  have := hX.isProbabilityMeasure
  rcases exists_measurable_bad_set_family_bound hX 𝓕 a A hα hβ hmeas hsub ha_pos ha0 ha_anti
    ha_summ hA h8a hA3 hcard with ⟨E, hE_meas, hE_lt, hE_good⟩
  have hζ_nonneg : 0 ≤ (realZeta α - 1) * (realZeta β - 1) :=
    mul_nonneg (realZeta_sub_one_pos hα).le (realZeta_sub_one_pos hβ).le
  have hE_real_lt : P.real E < (realZeta α - 1) * (realZeta β - 1) := by
    have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hE_lt
    rwa [ENNReal.toReal_ofReal hζ_nonneg] at h
  have hmono : P.real Eᶜ ≤ P.real {ω | ∀ s, 1 ≤ s → ∀ N, 2 ≤ N →
      discrepancy (prefixMatrix X N s ω) (𝓕 s) ≤
        Real.sqrt (α * A s + β * constB * (Real.log (log2 (N : ℝ)) / (s : ℝ))) *
          Real.sqrt ((s : ℝ) / (N : ℝ))} :=
    measureReal_mono (fun ω hω ↦ hE_good ω hω) (measure_ne_top P _)
  linarith [probReal_compl_eq_one_sub (μ := P) hE_meas]

end Papers.arxiv_2305_04686
