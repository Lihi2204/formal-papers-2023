module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Royi Jacobovic, Nikki Levering, "Minimizing
   the externalities variance in a LCFS-PR $M/G/1$ queue under various constraints",
   arXiv:2308.08189v1, https://arxiv.org/abs/2308.08189. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08189.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Filter.Extr

import Papers.arxiv_2308_08189.CombinatorialPrelim
import Papers.arxiv_2308_08189.ContinuousMin
import Papers.arxiv_2308_08189.Formulation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Continuous-to-Combinatorial Reduction Conjecture and Remarks

Formalization of the continuous-to-combinatorial reduction conjecture, its totalization-free
boundary extension, the subscript-pairing and first-row discrepancy counterexamples and sharp
repairs,
unconditional boundary and half-workload reductions, equivalence to the reduced open regime,
convex-hull optimality of candidate sums, and combinatorial optimality of the rescaled summands
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_08189.zeroRemGammaSet`,
  `Papers.arxiv_2308_08189.extendedConjectureAt`,
  `Papers.arxiv_2308_08189.ExtendedConjectureOne`: pure-gap zero-remainder candidate family and
  boundary-nonvacuous extension of the conjecture across `r = 0` and `m = n - 1`.
* `Papers.arxiv_2308_08189.zeroRemGammaSet_eq_gammaSet`,
  `Papers.arxiv_2308_08189.zeroRemGammaSet_nonempty`,
  `Papers.arxiv_2308_08189.extendedConjectureAt_iff_conjectureAt`: agreement with `Γ_{τ_u}` on
  the interior regime and nonemptiness up to `m = n` and `z = 0`.
* `Papers.arxiv_2308_08189.printedConjecture_empty_of_tauU_ne`,
  `Papers.arxiv_2308_08189.printedConjecture_counterexample_eight_one_three`: emptiness of the
  printed `τ₂`-indexed `v_y` domain whenever `τ_u(n, m) ≠ τ_u(n, m + 1)` and concrete `n = 8`
  counterexample.
* `Papers.arxiv_2308_08189.extendedConjectureAt_mul_iff_zero_remainder`,
  `Papers.arxiv_2308_08189.extendedConjectureAt_of_remainderR_eq_zero`,
  `Papers.arxiv_2308_08189.conjectureAt_of_lt`,
  `Papers.arxiv_2308_08189.rowObjF_one_eq_on_boxLambdaSet`,
  `Papers.arxiv_2308_08189.remark5_row_one_counterexample`,
  `Papers.arxiv_2308_08189.extendedConjectureAt_of_div_two_le`: unconditional proofs at `r = 0`,
  `m = 0`, and `m ≥ ⌊n / 2⌋`, together with the row-`1` evaluation `n x - w > 0`.
* `Papers.arxiv_2308_08189.OpenRegimeConjecture`,
  `Papers.arxiv_2308_08189.openRegime_domains_nonempty`,
  `Papers.arxiv_2308_08189.openRegime_nonvacuity_witness`,
  `Papers.arxiv_2308_08189.extendedConjectureOne_iff_openRegimeConjecture`,
  `Papers.arxiv_2308_08189.conjectureOne_iff_openRegimeConjecture`: exact reduction of the full
  conjecture to `0 < r < x`, `1 ≤ m < ⌊n / 2⌋`, and `τ_u(n, m) ≠ τ_u(n, m + 1)`.
* `Papers.arxiv_2308_08189.conjectureCandidateSet`,
  `Papers.arxiv_2308_08189.extendedConjectureCandidateSet`,
  `Papers.arxiv_2308_08189.convexHull_conjectureCandidateSet_subset_minimizers`,
  `Papers.arxiv_2308_08189.convexHull_extendedConjectureCandidateSet_subset_minimizers`,
  `Papers.arxiv_2308_08189.summands_combinatorial_and_convex_comb`: convex-hull optimality and
  combinatorial optimality of the summands.

## Source correspondence

* `main.tex` (`arXiv:2308.08189v1`, Section 4, L965–L998):
  `\label{conjecture}` (L968–L978) and Remarks 5–7 on L980–L987, L989–L991, and L993–L995.
-/

public section

namespace Papers.arxiv_2308_08189

/-! ### Pure-Gap Zero-Remainder Carrier and Boundary-Nonvacuous Conjecture Extension -/

/-- Pure-gap zero-remainder candidate family placing mass `z` at the `m` interior prefix-sum
positions of an admissible gap tuple `Δ : Fin (m + 1) → ℕ` with maximum gap `δ`, avoiding
division-by-zero at `z = 0` and empty middle-point intervals at `δ = 1`. -/
def zeroRemGammaSet (n m : ℕ) (z : ℝ) (δ : ℕ) : Set (Fin n → ℝ) :=
  {v | 1 ≤ δ ∧ δ ≤ n + 1 ∧
    ∃ (Δ : Fin (m + 1) → ℕ) (t : Fin (m + 1)),
      IsGammaGapConfig n m δ Δ t ∧ v = gammaVec z 0 Δ 0}

@[simp]
theorem mem_zeroRemGammaSet_iff {n m : ℕ} {z : ℝ} {δ : ℕ} {v : Fin n → ℝ} :
    v ∈ zeroRemGammaSet n m z δ ↔
      1 ≤ δ ∧ δ ≤ n + 1 ∧
        ∃ (Δ : Fin (m + 1) → ℕ) (t : Fin (m + 1)),
          IsGammaGapConfig n m δ Δ t ∧ v = gammaVec z 0 Δ 0 := by rfl

/-- Definitional formula for `zeroRemGammaSet`. -/
theorem zeroRemGammaSet_def (n m : ℕ) (z : ℝ) (δ : ℕ) :
    zeroRemGammaSet n m z δ =
      {v | 1 ≤ δ ∧ δ ≤ n + 1 ∧
        ∃ (Δ : Fin (m + 1) → ℕ) (t : Fin (m + 1)),
          IsGammaGapConfig n m δ Δ t ∧ v = gammaVec z 0 Δ 0} := by rfl

/-- Pointwise continuous-to-combinatorial reduction conjecture formulated over `zeroRemGammaSet`
so both summand domains remain nonempty at `remainderR x w = 0` and `quotientM x w = n - 1`. -/
def extendedConjectureAt (n : ℕ) (x w : ℝ) : Prop :=
  ∀ vy ∈ zeroRemGammaSet n (quotientM x w) (complementY x w) (tauU n (quotientM x w)),
    ∀ vr ∈ zeroRemGammaSet n (quotientM x w + 1) (remainderR x w) (tauU n (quotientM x w + 1)),
      vy + vr ∈ lambdaSet n w ∧ IsMinOn (objF x) (lambdaSet n w) (vy + vr)

@[simp]
theorem extendedConjectureAt_iff {n : ℕ} {x w : ℝ} :
    extendedConjectureAt n x w ↔
      ∀ vy ∈ zeroRemGammaSet n (quotientM x w) (complementY x w) (tauU n (quotientM x w)),
        ∀ vr ∈ zeroRemGammaSet n (quotientM x w + 1) (remainderR x w)
            (tauU n (quotientM x w + 1)),
          vy + vr ∈ lambdaSet n w ∧ IsMinOn (objF x) (lambdaSet n w) (vy + vr) := by rfl

/-- Definitional formula for `extendedConjectureAt`. -/
theorem extendedConjectureAt_def (n : ℕ) (x w : ℝ) :
    extendedConjectureAt n x w =
      (∀ vy ∈ zeroRemGammaSet n (quotientM x w) (complementY x w) (tauU n (quotientM x w)),
        ∀ vr ∈ zeroRemGammaSet n (quotientM x w + 1) (remainderR x w)
            (tauU n (quotientM x w + 1)),
          vy + vr ∈ lambdaSet n w ∧ IsMinOn (objF x) (lambdaSet n w) (vy + vr)) := by rfl

/-- Universal boundary-nonvacuous continuous-to-combinatorial reduction conjecture across all
`1 ≤ n`, `0 < x`, and `0 < w < n x`. -/
def ExtendedConjectureOne : Prop :=
  ∀ (n : ℕ) (x w : ℝ), 1 ≤ n → 0 < x → 0 < w → w < (n : ℝ) * x → extendedConjectureAt n x w

@[simp]
theorem extendedConjectureOne_iff :
    ExtendedConjectureOne ↔
      ∀ (n : ℕ) (x w : ℝ), 1 ≤ n → 0 < x → 0 < w → w < (n : ℝ) * x →
        extendedConjectureAt n x w := by rfl

/-- Definitional formula for `ExtendedConjectureOne`. -/
theorem extendedConjectureOne_def :
    ExtendedConjectureOne =
      (∀ (n : ℕ) (x w : ℝ), 1 ≤ n → 0 < x → 0 < w → w < (n : ℝ) * x →
        extendedConjectureAt n x w) := by rfl

private lemma tauU_self (n : ℕ) : tauU n n = 1 := by
  rw [tauU_eq_div]
  exact le_antisymm
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr (by omega)))
    ((Nat.le_div_iff_mul_le (Nat.succ_pos n)).mpr (by omega))

private lemma tauU_zero (n : ℕ) : tauU n 0 = n + 1 := by
  rw [tauU_eq_div]; omega

private lemma gammaVec_zero_rem_congr {n m : ℕ} (z : ℝ) (Δ : Fin (m + 1) → ℕ) (j₁ j₂ : ℕ) :
    gammaVec (n := n) z 0 Δ j₁ = gammaVec (n := n) z 0 Δ j₂ := by
  ext i; rw [gammaVec_apply, gammaVec_apply]; split_ifs <;> rfl

private lemma gammaSet_subset_zeroRemGammaSet {n m δ : ℕ} {z : ℝ} (hz : 0 < z) :
    gammaSet n z ((m : ℝ) * z) δ ⊆ zeroRemGammaSet n m z δ := by
  intro v hv
  obtain ⟨hq, hr⟩ := quotientM_and_remainderR_mul z hz m
  rw [mem_gammaSet_iff] at hv; revert hv; rw [hq, hr]
  rintro ⟨hδ1, hδn, Δ, t, j, hcfg, _, rfl⟩
  exact mem_zeroRemGammaSet_iff.mpr ⟨hδ1, hδn, Δ, t, hcfg, gammaVec_zero_rem_congr z Δ j 0⟩

/-- Whenever `0 < z` and `m < n`, `zeroRemGammaSet n m z (tauU n m)` coincides with
`gammaSet n z (m * z) (tauU n m)`. -/
theorem zeroRemGammaSet_eq_gammaSet {n m : ℕ} {z : ℝ} (hz : 0 < z) (hmn : m < n) :
    zeroRemGammaSet n m z (tauU n m) = gammaSet n z ((m : ℝ) * z) (tauU n m) := by
  refine Set.Subset.antisymm (fun v hv ↦ ?_) (gammaSet_subset_zeroRemGammaSet hz)
  obtain ⟨_, hδn, Δ, t, hcfg, rfl⟩ := mem_zeroRemGammaSet_iff.mp hv
  exact mem_gammaSet_mul_zero_rem hz (two_le_tauU_and_le n m hmn).1 hδn hcfg

/-- For every `m ≤ n` and real scale `z`, `zeroRemGammaSet n m z (tauU n m)` is nonempty. -/
theorem zeroRemGammaSet_nonempty {n m : ℕ} (hmn : m ≤ n) (z : ℝ) :
    (zeroRemGammaSet n m z (tauU n m)).Nonempty := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · refine ⟨gammaVec z 0 (fun _ : Fin (m + 1) ↦ 1) 0, mem_zeroRemGammaSet_iff.mpr ?_⟩
    rw [tauU_self]
    exact ⟨le_rfl, by omega, fun _ : Fin (m + 1) ↦ 1, 0, isGammaGapConfig_iff.mpr
      ⟨fun _ ↦ le_rfl, by simp, fun _ ↦ le_rfl, rfl,
        Optimization.isBalancedOn_iff.mpr fun _ _ _ _ ↦ by simp⟩, rfl⟩
  · obtain ⟨u, hu⟩ := gammaSet_tauU_nonempty hlt zero_lt_one
    rw [← zeroRemGammaSet_eq_gammaSet zero_lt_one hlt] at hu
    obtain ⟨hδ1, hδn, Δ, t, hcfg, _⟩ := mem_zeroRemGammaSet_iff.mp hu
    exact ⟨gammaVec z 0 Δ 0, mem_zeroRemGammaSet_iff.mpr ⟨hδ1, hδn, Δ, t, hcfg, rfl⟩⟩

/-- At zero scale `z = 0`, `zeroRemGammaSet n m 0 (tauU n m)` is `{0}` for all `m ≤ n`. -/
theorem zeroRemGammaSet_zero_scale {n m : ℕ} (hmn : m ≤ n) :
    zeroRemGammaSet n m 0 (tauU n m) = {0} := by
  refine Set.Subset.antisymm (fun v hv ↦ ?_) ?_
  · obtain ⟨_, _, Δ, _, _, rfl⟩ := mem_zeroRemGammaSet_iff.mp hv
    rw [Set.mem_singleton_iff]; ext i; rw [gammaVec_apply]; split_ifs <;> rfl
  · obtain ⟨v₀, hv₀⟩ := zeroRemGammaSet_nonempty hmn 0
    have hv₀0 : v₀ = 0 := by
      obtain ⟨_, _, Δ, _, _, rfl⟩ := mem_zeroRemGammaSet_iff.mp hv₀
      ext i; rw [gammaVec_apply]; split_ifs <;> rfl
    rwa [Set.singleton_subset_iff, ← hv₀0]

private lemma zeroRemGammaSet_zero_count (n : ℕ) (z : ℝ) :
    zeroRemGammaSet n 0 z (tauU n 0) = {0} := by
  have hz : ∀ Δ : Fin 1 → ℕ, gammaVec (n := n) z 0 Δ 0 = 0 := fun Δ ↦ by
    ext i; rw [gammaVec_apply]; simp
  refine Set.Subset.antisymm (fun v hv ↦ ?_) ?_
  · obtain ⟨_, _, Δ, _, _, rfl⟩ := mem_zeroRemGammaSet_iff.mp hv
    exact Set.mem_singleton_iff.mpr (hz Δ)
  · obtain ⟨v₀, hv₀⟩ := zeroRemGammaSet_nonempty (Nat.zero_le n) z
    obtain ⟨hδ1, hδn, Δ, t, hcfg, rfl⟩ := mem_zeroRemGammaSet_iff.mp hv₀
    rw [Set.singleton_subset_iff, ← hz Δ]
    exact mem_zeroRemGammaSet_iff.mpr ⟨hδ1, hδn, Δ, t, hcfg, rfl⟩

/-- At full count `m = n`, `zeroRemGammaSet n n z (tauU n n)` consists solely of the constant
vector `fun _ ↦ z`. -/
theorem zeroRemGammaSet_full_count (n : ℕ) (z : ℝ) :
    zeroRemGammaSet n n z (tauU n n) = {fun _ ↦ z} := by
  have hall : ∀ v ∈ zeroRemGammaSet n n z (tauU n n), v = fun _ ↦ z := fun v hv ↦ by
    rw [tauU_self] at hv
    obtain ⟨_, _, Δ, _, hcfg, rfl⟩ := mem_zeroRemGammaSet_iff.mp hv
    obtain ⟨hone, _, hmax, _, _⟩ := isGammaGapConfig_iff.mp hcfg
    have hΔ1 : ∀ s : Fin (n + 1), Δ s = 1 := fun s ↦ le_antisymm (hmax s) (hone s)
    have hps : ∀ k ≤ n + 1, gammaPartialSum Δ k = k := fun k ↦ by
      induction k with
      | zero => intro _; exact gammaPartialSum_zero Δ
      | succ k ih => intro hk; rw [gammaPartialSum_succ Δ hk, ih (by omega), hΔ1]
    ext i
    have hi : i.1 + 1 ∈ (Finset.Icc 1 n).image (gammaPartialSum Δ) :=
      Finset.mem_image.mpr ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        hps (i.1 + 1) (by omega)⟩
    rw [gammaVec_apply, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
  refine Set.Subset.antisymm (fun v hv ↦ Set.mem_singleton_iff.mpr (hall v hv)) ?_
  obtain ⟨v₀, hv₀⟩ := zeroRemGammaSet_nonempty (le_refl n) z
  rwa [Set.singleton_subset_iff, ← hall v₀ hv₀]

private lemma nonneg_of_remainderR_pos {x w : ℝ} (hx : 0 < x) (hr0 : 0 < remainderR x w) :
    0 ≤ w := by
  by_contra hw; push Not at hw
  have hfl : ⌊w / x⌋₊ = 0 := Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg hw.le hx.le)
  rw [remainderR_apply, hfl, Nat.cast_zero, zero_mul, sub_zero] at hr0; linarith

/-- Whenever `0 < x`, `0 ≤ w`, and `w < n x`, `extendedConjectureAt n x w` implies
`conjectureAt n x w`. -/
theorem conjectureAt_of_extendedConjectureAt {n : ℕ} {x w : ℝ} (hx : 0 < x) (hw0 : 0 ≤ w)
    (hwn : w < (n : ℝ) * x) (hext : extendedConjectureAt n x w) :
    conjectureAt n x w := by
  have hmn : quotientM x w < n := quotientM_lt_n hx hw0 hwn
  obtain ⟨hr_nonneg, _, hy0, _, _⟩ := remainderR_and_complementY_props hx hw0
  rw [conjectureAt_iff]; intro vy hvy vr hvr
  have hvy' : vy ∈ zeroRemGammaSet n (quotientM x w) (complementY x w)
      (tauU n (quotientM x w)) :=
    (zeroRemGammaSet_eq_gammaSet hy0 hmn).symm ▸ hvy
  have hvr' : vr ∈ zeroRemGammaSet n (quotientM x w + 1) (remainderR x w)
      (tauU n (quotientM x w + 1)) := by
    rcases eq_or_lt_of_le hr_nonneg with hr_eq | hr_pos
    · rw [← hr_eq] at hvr ⊢
      obtain ⟨_, _, Δ, _, j, _, _, rfl⟩ := mem_gammaSet_iff.mp hvr
      have h0 : gammaVec (n := n) 0 (remainderR 0 (((quotientM x w : ℝ) + 1) * 0)) Δ j = 0 := by
        rw [show remainderR 0 (((quotientM x w : ℝ) + 1) * 0) = 0 by simp [remainderR_apply]]
        ext i; rw [gammaVec_apply]; split_ifs <;> rfl
      rw [h0, zeroRemGammaSet_zero_scale (by omega)]; exact Set.mem_singleton 0
    · have hcast : ((quotientM x w : ℝ) + 1) * remainderR x w =
          ((quotientM x w + 1 : ℕ) : ℝ) * remainderR x w := by push_cast; ring
      exact gammaSet_subset_zeroRemGammaSet hr_pos (hcast ▸ hvr)
  exact extendedConjectureAt_iff.mp hext vy hvy' vr hvr'

/-- On the interior regime `0 < remainderR x w` and `quotientM x w + 1 < n`,
`extendedConjectureAt n x w` is equivalent to `conjectureAt n x w`. -/
theorem extendedConjectureAt_iff_conjectureAt {n : ℕ} {x w : ℝ} (hx : 0 < x)
    (hr0 : 0 < remainderR x w) (hm : quotientM x w + 1 < n) :
    extendedConjectureAt n x w ↔ conjectureAt n x w := by
  obtain ⟨_, _, hy0, _, _⟩ :=
    remainderR_and_complementY_props hx (nonneg_of_remainderR_pos hx hr0)
  have hcast : (((quotientM x w + 1 : ℕ) : ℝ) * remainderR x w) =
      ((quotientM x w : ℝ) + 1) * remainderR x w := by push_cast; ring
  rw [extendedConjectureAt_iff, conjectureAt_iff, zeroRemGammaSet_eq_gammaSet hy0 (by omega),
    zeroRemGammaSet_eq_gammaSet hr0 hm, hcast]

/-! ### Subscript-Swap Discrepancy in the Printed Statement -/

/-- Whenever `0 < x`, `0 ≤ w < n x`, and `τ_u(n, m) ≠ τ_u(n, m + 1)`, the printed `τ₂`-indexed
domain for `v_y` is empty (rendering `printedConjectureAt n x w` vacuous), whereas the unswapped
`τ₁`-indexed domain is nonempty. -/
theorem printedConjecture_empty_of_tauU_ne {n : ℕ} {x w : ℝ} (hx : 0 < x) (hw0 : 0 ≤ w)
    (hwn : w < (n : ℝ) * x) (htau : tauU n (quotientM x w) ≠ tauU n (quotientM x w + 1)) :
    gammaSet n (complementY x w) ((quotientM x w : ℝ) * complementY x w)
        (tauU n (quotientM x w + 1)) = ∅ ∧
      (gammaSet n (complementY x w) ((quotientM x w : ℝ) * complementY x w)
        (tauU n (quotientM x w))).Nonempty ∧
      printedConjectureAt n x w := by
  obtain ⟨_, _, hy0, _, _⟩ := remainderR_and_complementY_props hx hw0
  have hmn : quotientM x w < n := quotientM_lt_n hx hw0 hwn
  have hlt : tauU n (quotientM x w + 1) < tauU n (quotientM x w) :=
    lt_of_le_of_ne (tauU_succ_le n (quotientM x w)) htau.symm
  have hemp : gammaSet n (complementY x w) ((quotientM x w : ℝ) * complementY x w)
      (tauU n (quotientM x w + 1)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; intro v hv
    obtain ⟨hq, _⟩ := quotientM_and_remainderR_mul (complementY x w) hy0 (quotientM x w)
    rw [mem_gammaSet_iff] at hv; revert hv; rw [hq]
    rintro ⟨_, _, Δ, _, _, hcfg, _, _⟩
    obtain ⟨_, hsum, hmax, _, _⟩ := isGammaGapConfig_iff.mp hcfg
    have hsum_le : n + 1 ≤ (quotientM x w + 1) * tauU n (quotientM x w + 1) := by
      have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hmax k
      rw [hsum, Finset.sum_const, Finset.card_fin, smul_eq_mul] at h1; exact h1
    have hceil_le : tauU n (quotientM x w) ≤ tauU n (quotientM x w + 1) := by
      rw [tauU_apply, Nat.ceil_le, div_le_iff₀ (by positivity)]
      have hc : ((n + 1 : ℕ) : ℝ) ≤
          (((quotientM x w + 1) * tauU n (quotientM x w + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hsum_le
      push_cast at hc; linarith
    omega
  refine ⟨hemp, gammaSet_tauU_nonempty hmn hy0, ?_⟩
  rw [printedConjectureAt_iff, hemp]; simp

/-! ### Unconditional Regimes (`r = 0`, `m = 0`, `m ≥ ⌊n / 2⌋`) and Row-`1` Discrepancy -/

/-- At an exact multiple `w = m x` (`0 < x`, `m < n`), `extendedConjectureAt n x (m x)` is
equivalent to every vector in `Γ_{τ_u(n, m)}(x, m x)` minimizing `objF x` on
`lambdaSet n (m x)`. -/
theorem extendedConjectureAt_mul_iff_zero_remainder {n m : ℕ} {x : ℝ} (hx : 0 < x)
    (hmn : m < n) :
    extendedConjectureAt n x ((m : ℝ) * x) ↔
      ∀ v ∈ gammaSet n x ((m : ℝ) * x) (tauU n m),
        v ∈ lambdaSet n ((m : ℝ) * x) ∧ IsMinOn (objF x) (lambdaSet n ((m : ℝ) * x)) v := by
  obtain ⟨hq, hr⟩ := quotientM_and_remainderR_mul x hx m
  have hy : complementY x ((m : ℝ) * x) = x := by
    rw [complementY_apply, ← remainderR_apply, hr, sub_zero]
  rw [extendedConjectureAt_iff, hq, hr, hy, zeroRemGammaSet_eq_gammaSet hx hmn,
    zeroRemGammaSet_zero_scale (by omega : m + 1 ≤ n)]
  simp

/-- Unconditional validity of `extendedConjectureAt` and `conjectureAt` whenever
`remainderR x w = 0` (`0 < x`, `0 < w < n x`). -/
theorem extendedConjectureAt_of_remainderR_eq_zero {n : ℕ} {x w : ℝ} (hx : 0 < x) (hw0 : 0 < w)
    (hwn : w < (n : ℝ) * x) (hr : remainderR x w = 0) :
    extendedConjectureAt n x w ∧ conjectureAt n x w := by
  have hmn : quotientM x w < n := quotientM_lt_n hx hw0.le hwn
  have hw_eq : w = (quotientM x w : ℝ) * x := by
    linarith [quotientM_mul_add_remainderR x w]
  have hext : extendedConjectureAt n x w := by
    rw [hw_eq, extendedConjectureAt_mul_iff_zero_remainder hx hmn]
    intro v hv
    exact ⟨((continuous_min_zero_remainder_mul hx hmn).2.1 v hv).1,
      ((continuous_min_zero_remainder_mul hx hmn).2.1 v hv).2.1⟩
  exact ⟨hext, conjectureAt_of_extendedConjectureAt hx hw0.le hwn hext⟩

/-- Concrete counterexample at `n = 8, x = 1, w = 3`: the printed `τ₂`-indexed set `Γ_2(1, 3)` is
empty because `τ_u(8, 3) = 3 ≠ 2 = τ_u(8, 4)`, whereas `Γ_3(1, 3)` is nonempty and
`extendedConjectureAt 8 1 3` holds. -/
theorem printedConjecture_counterexample_eight_one_three :
    quotientM 1 3 = 3 ∧ remainderR 1 3 = 0 ∧ complementY 1 3 = 1 ∧
      tauU 8 3 = 3 ∧ tauU 8 4 = 2 ∧
      gammaSet 8 1 3 2 = ∅ ∧ (gammaSet 8 1 3 3).Nonempty ∧
      extendedConjectureAt 8 1 3 := by
  have hqm : quotientM 1 3 = 3 := by rw [quotientM_apply]; norm_num
  have hrm : remainderR 1 3 = 0 := by rw [remainderR_apply]; norm_num
  have hym : complementY 1 3 = 1 := by rw [complementY_apply]; norm_num
  have htu3 : tauU 8 3 = 3 := by rw [tauU_eq_div]
  have htu4 : tauU 8 4 = 2 := by rw [tauU_eq_div]
  obtain ⟨hemp, hne, _⟩ := printedConjecture_empty_of_tauU_ne (n := 8) (x := 1) (w := 3)
    zero_lt_one (by norm_num) (by norm_num) (by rw [hqm, htu3, htu4]; decide)
  rw [hqm, hym, htu4, show ((3 : ℕ) : ℝ) * 1 = 3 by norm_num] at hemp
  rw [hqm, hym, htu3, show ((3 : ℕ) : ℝ) * 1 = 3 by norm_num] at hne
  exact ⟨hqm, hrm, hym, htu3, htu4, hemp, hne,
    (extendedConjectureAt_of_remainderR_eq_zero zero_lt_one (by norm_num) (by norm_num) hrm).1⟩

private lemma objF_eq_linear_of_sum_le {n : ℕ} {x : ℝ} {u : Fin n → ℝ} (hu0 : ∀ i, 0 ≤ u i)
    (hus : ∑ i, u i ≤ x) :
    objF x u = ∑ k : Fin n, ∑ l ∈ Finset.Ici k, (x - ∑ i ∈ Finset.Icc k l, u i) := by
  rw [objF_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ max_eq_left ?_
  linarith [Finset.sum_le_univ_sum_of_nonneg hu0 (s := Finset.Icc k l)]

/-- Unconditional validity of `extendedConjectureAt` and `conjectureAt` in the small-workload
regime `0 < w < x` (`1 ≤ n`), together with `Γ_{n + 1}(y, 0) = {0}` and nonemptiness of
`Γ_{τ_u(n, 1)}(w, w)` for `2 ≤ n`. -/
theorem conjectureAt_of_lt {n : ℕ} {x w : ℝ} (hn : 1 ≤ n) (hx : 0 < x) (hw0 : 0 < w)
    (hwx : w < x) :
    extendedConjectureAt n x w ∧ conjectureAt n x w ∧
      gammaSet n (complementY x w) 0 (n + 1) = {0} ∧
      (2 ≤ n → (gammaSet n w w (tauU n 1)).Nonempty) := by
  have hqm : quotientM x w = 0 := quotientM_eq_zero_of_lt hx hwx
  have hrm : remainderR x w = w := remainderR_eq_self_of_lt hx hwx
  have hy0 : 0 < complementY x w := by
    rw [complementY_apply, ← remainderR_apply, hrm]; linarith
  have hwn : w < (n : ℝ) * x :=
    hwx.trans_le (le_mul_of_one_le_left hx.le (Nat.one_le_cast.mpr hn))
  have hext : extendedConjectureAt n x w := by
    rw [extendedConjectureAt_iff, hqm, hrm, zeroRemGammaSet_zero_count]
    intro vy hvy vr hvr
    rw [Set.mem_singleton_iff.mp hvy, zero_add]
    obtain ⟨_, _, Δ, _, hcfg, rfl⟩ := mem_zeroRemGammaSet_iff.mp hvr
    obtain ⟨hone, hsum, hmax, _, _⟩ := isGammaGapConfig_iff.mp hcfg
    rw [Fin.sum_univ_two] at hsum
    have htu1 : tauU n 1 = (n + 2) / 2 := by rw [tauU_eq_div]
    have h0_le : Δ 0 ≤ (n + 2) / 2 := htu1 ▸ hmax 0
    have h1_le : Δ 1 ≤ (n + 2) / 2 := htu1 ▸ hmax 1
    have h0_pos : 1 ≤ Δ 0 := hone 0
    have h1_pos : 1 ≤ Δ 1 := hone 1
    let j₀ : Fin n := ⟨Δ 0 - 1, by omega⟩
    have hmid : IsMiddlePoint 1 n (j₀.1 + 1) :=
      (isMiddlePoint_iff_div hn (j₀.1 + 1)).mpr ⟨by dsimp [j₀]; omega, by dsimp [j₀]; omega⟩
    have hps1 : gammaPartialSum Δ 1 = Δ 0 := by
      rw [gammaPartialSum_succ Δ (by omega), gammaPartialSum_zero, zero_add]; rfl
    have hvr_eq : gammaVec (n := n) w 0 Δ 0 = Pi.single j₀ w := by
      ext i
      simp only [gammaVec_apply, show (Finset.Icc 1 1 : Finset ℕ) = {1} by decide,
        Finset.image_singleton, hps1, Finset.mem_singleton, Pi.single_apply]
      by_cases hij : i = j₀
      · subst hij; simp [j₀]; omega
      · have hne : i.1 + 1 ≠ Δ 0 := fun h ↦ hij (Fin.ext (by dsimp [j₀]; omega))
        simp [hij, hne]
    rw [hvr_eq]
    have hmem : Pi.single j₀ w ∈ lambdaSet n w := mem_lambdaSet_iff.mpr
      ⟨fun i ↦ by rw [Pi.single_apply]; split_ifs <;> linarith, by simp⟩
    refine ⟨hmem, isMinOn_iff.mpr fun v hv ↦ ?_⟩
    obtain ⟨hv0, hvs⟩ := mem_lambdaSet_iff.mp hv
    let v' : Fin n → ℝ := v + Pi.single ⟨0, hn⟩ (w - ∑ i, v i)
    have hv'0 : ∀ i, 0 ≤ v' i := fun i ↦ add_nonneg (hv0 i)
      (by rw [Pi.single_apply]; split_ifs <;> linarith)
    have hv'_sum : ∑ i, v' i = w := by simp [v', Finset.sum_add_distrib]
    have hv'_le : objF x v' ≤ objF x v := objF_antitone x fun i ↦
      le_add_of_nonneg_right (by rw [Pi.single_apply]; split_ifs <;> linarith)
    have hdecomp : ∀ i : Fin n,
        v' i = ∑ j : Fin n, (v' j / w) * (Pi.single j w : Fin n → ℝ) i := fun i ↦ by
      simp [Pi.single_apply, div_mul_cancel₀ _ hw0.ne']
    have hw_weights : ∑ j : Fin n, v' j / w = 1 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, hv'_sum, mul_inv_cancel₀ hw0.ne']
    have hlin_v' : objF x v' = ∑ j : Fin n, (v' j / w) * objF x (Pi.single j w) := by
      rw [objF_eq_linear_of_sum_le hv'0 (hv'_sum.trans_le hwx.le)]
      have hterm : ∀ k l : Fin n,
          x - ∑ i ∈ Finset.Icc k l, v' i =
            ∑ j : Fin n, (v' j / w) *
              (x - ∑ i ∈ Finset.Icc k l, (Pi.single j w : Fin n → ℝ) i) := fun k l ↦ by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_weights, one_mul,
          Finset.mul_sum]
        rw [← Finset.sum_comm, ← Finset.sum_congr rfl fun i _ ↦ hdecomp i]
      have hrhs : ∑ j : Fin n, (v' j / w) * objF x (Pi.single j w) =
          ∑ j : Fin n, ∑ k : Fin n, ∑ l ∈ Finset.Ici k,
            (v' j / w) * (x - ∑ i ∈ Finset.Icc k l, (Pi.single j w : Fin n → ℝ) i) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [objF_eq_linear_of_sum_le
          (fun i ↦ by rw [Pi.single_apply]; split_ifs <;> linarith) (by simp [hwx.le]),
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
      rw [hrhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ hterm k l
    have hsing_ge : ∀ j : Fin n, objF x (Pi.single j₀ w) ≤ objF x (Pi.single j w) := fun j ↦ by
      rw [objF_single hx.le, objF_single hx.le, min_eq_right hwx.le]
      have hmul_j := middlePoint_mul_le (i_t := 0) (i_next := n + 1) (j := j.1 + 1)
        (by omega) (by omega)
      have hmul_j₀ := (middlePoint_mul_eq_iff (i_t := 0) (i_next := n + 1) (j := j₀.1 + 1)
        (by omega) (by omega)).mpr hmid
      simp only [Nat.sub_zero, Nat.add_sub_add_right] at hmul_j hmul_j₀
      have hcast : (((j.1 + 1) * (n - j.1) : ℕ) : ℝ) ≤
          (((j₀.1 + 1) * (n - j₀.1) : ℕ) : ℝ) := Nat.cast_le.mpr (hmul_j₀ ▸ hmul_j)
      nlinarith
    have hcomb : objF x (Pi.single j₀ w) ≤ ∑ j : Fin n, (v' j / w) * objF x (Pi.single j w) := by
      have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
        mul_le_mul_of_nonneg_left (hsing_ge j) (div_nonneg (hv'0 j) hw0.le)
      rwa [← Finset.sum_mul, hw_weights, one_mul] at h1
    linarith
  have hgy : gammaSet n (complementY x w) 0 (n + 1) = {0} := by
    rw [← tauU_zero n, show (0 : ℝ) = ((0 : ℕ) : ℝ) * complementY x w by simp,
      ← zeroRemGammaSet_eq_gammaSet hy0 hn, zeroRemGammaSet_zero_count]
  refine ⟨hext, conjectureAt_of_extendedConjectureAt hx hw0.le hwn hext, hgy, fun hn2 ↦ ?_⟩
  simpa using gammaSet_tauU_nonempty (n := n) (m := 1) hn2 hw0

/-- On `boxLambdaSet n x w = Λ ∩ [0, x]ⁿ`, the first-row objective equals `n x - ∑ i, v i`
(and hence equals `n x - w` on `simplexSet n w ∩ boxLambdaSet n x w`). -/
theorem rowObjF_one_eq_on_boxLambdaSet {n : ℕ} {x w : ℝ} {v : Fin n → ℝ}
    (hv : v ∈ boxLambdaSet n x w) :
    rowObjF x 1 v = (n : ℝ) * x - ∑ i, v i ∧
      (v ∈ simplexSet n w → rowObjF x 1 v = (n : ℝ) * x - w) := by
  obtain ⟨hbd, _⟩ := mem_boxLambdaSet_iff.mp hv
  have hrow1 : rowIndexSet n 1 = Finset.univ.image (fun i : Fin n ↦ (i, i)) := by
    ext ⟨k, l⟩
    simp only [mem_rowIndexSet_iff, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq,
      Fin.le_iff_val_le_val, Fin.ext_iff]
    exact ⟨fun ⟨hle, hlen⟩ ↦ ⟨k, rfl, by omega⟩, fun ⟨i, hk, hl⟩ ↦ by omega⟩
  have hval : rowObjF x 1 v = (n : ℝ) * x - ∑ i, v i := by
    rw [rowObjF_apply, hrow1, Finset.sum_image fun i₁ _ i₂ _ h ↦ (Prod.mk.inj h).1]
    have hterm : ∀ i : Fin n, max (x - ∑ k ∈ Finset.Icc i i, v k) 0 = x - v i := fun i ↦ by
      rw [Finset.Icc_self, Finset.sum_singleton, max_eq_left (sub_nonneg.mpr (hbd i).2)]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  exact ⟨hval, fun hs ↦ by rw [hval, (mem_simplexSet_iff.mp hs).2]⟩

/-- In the high-workload regime `n / 2 ≤ quotientM x w` (`1 ≤ n`, `0 < x`, `0 < w < n x`),
`τ_u(n, m) = 2`, both `extendedConjectureAt n x w` and `conjectureAt n x w` hold unconditionally,
and every candidate sum `v_y + v_r` satisfies `f₁(v_y + v_r) = n x - w > 0` while
`f_j(v_y + v_r) = 0` for all `j ≥ 2`. -/
theorem extendedConjectureAt_of_div_two_le {n : ℕ} {x w : ℝ} (hn : 1 ≤ n) (hx : 0 < x)
    (hw0 : 0 < w) (hwn : w < (n : ℝ) * x) (hm : n / 2 ≤ quotientM x w) :
    tauU n (quotientM x w) = 2 ∧
      extendedConjectureAt n x w ∧
      conjectureAt n x w ∧
      ∀ vy ∈ zeroRemGammaSet n (quotientM x w) (complementY x w) (tauU n (quotientM x w)),
        ∀ vr ∈ zeroRemGammaSet n (quotientM x w + 1) (remainderR x w)
            (tauU n (quotientM x w + 1)),
          rowObjF x 1 (vy + vr) = (n : ℝ) * x - w ∧
            0 < rowObjF x 1 (vy + vr) ∧
            ∀ j, 2 ≤ j → rowObjF x j (vy + vr) = 0 := by
  set m := quotientM x w
  have hmn : m < n := quotientM_lt_n hx hw0.le hwn
  have htu : tauU n m = 2 := by
    refine le_antisymm ?_ (two_le_tauU_and_le n m hmn).1
    rw [tauU_eq_div]
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mpr (by omega))
  obtain ⟨hr_nonneg, _, hy0, hyr, hmw⟩ := remainderR_and_complementY_props hx hw0.le
  have hbody : ∀ vy ∈ zeroRemGammaSet n m (complementY x w) (tauU n m),
      ∀ vr ∈ zeroRemGammaSet n (m + 1) (remainderR x w) (tauU n (m + 1)),
        (vy + vr ∈ lambdaSet n w ∧ IsMinOn (objF x) (lambdaSet n w) (vy + vr)) ∧
          rowObjF x 1 (vy + vr) = (n : ℝ) * x - w ∧
          0 < rowObjF x 1 (vy + vr) ∧
          ∀ j, 2 ≤ j → rowObjF x j (vy + vr) = 0 := by
    intro vy hvy vr hvr
    have hvy_g : vy ∈ gammaSet n (complementY x w) ((m : ℝ) * complementY x w) (tauU n m) :=
      zeroRemGammaSet_eq_gammaSet hy0 hmn ▸ hvy
    obtain ⟨hvyL, hvy_sum, hvy_ub, _, hvy_ge, _⟩ := gammaSet_zero_rem_props hy0 hvy_g
    have hvr_props : (∀ i, 0 ≤ vr i ∧ vr i ≤ remainderR x w) ∧
        ∑ i, vr i = ((m : ℝ) + 1) * remainderR x w ∧
        (∀ j, 2 ≤ j → ∀ p ∈ rowIndexSet n j,
          remainderR x w ≤ ∑ i ∈ Finset.Icc p.1 p.2, vr i) := by
      rcases eq_or_lt_of_le hr_nonneg with hr_eq | hr_pos
      · rw [← hr_eq] at hvr ⊢
        rw [zeroRemGammaSet_zero_scale (by omega : m + 1 ≤ n)] at hvr
        rw [Set.mem_singleton_iff.mp hvr]; simp
      · rcases eq_or_lt_of_le (show m + 1 ≤ n by omega) with hmn_eq | hmn_lt
        · rw [hmn_eq, zeroRemGammaSet_full_count] at hvr
          rw [Set.mem_singleton_iff.mp hvr]
          refine ⟨fun _ ↦ ⟨hr_pos.le, le_rfl⟩, ?_, fun j _ p hp ↦ ?_⟩
          · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← hmn_eq]; push_cast; ring
          · exact Finset.single_le_sum (fun _ _ ↦ hr_pos.le)
              (Finset.mem_Icc.mpr ⟨le_rfl, (mem_rowIndexSet_iff.mp hp).1⟩)
        · have hvr_g : vr ∈ gammaSet n (remainderR x w)
              (((m + 1 : ℕ) : ℝ) * remainderR x w) (tauU n (m + 1)) :=
            zeroRemGammaSet_eq_gammaSet hr_pos hmn_lt ▸ hvr
          obtain ⟨hvrL, hvr_sum, hvr_ub, _, hvr_ge, _⟩ := gammaSet_zero_rem_props hr_pos hvr_g
          have htu_succ : tauU n (m + 1) ≤ 2 := htu ▸ tauU_succ_le n m
          refine ⟨fun i ↦ ⟨(mem_lambdaSet_iff.mp hvrL).1 i, hvr_ub i⟩,
            by rw [hvr_sum]; push_cast; ring, fun j hj p hp ↦ hvr_ge j (htu_succ.trans hj) p hp⟩
    obtain ⟨hvr_bd, hvr_sum, hvr_ge⟩ := hvr_props
    have hsum_w : ∑ i, (vy + vr) i = w := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, hvy_sum, hvr_sum]; exact hmw
    have hbox : vy + vr ∈ boxLambdaSet n x w := mem_boxLambdaSet_iff.mpr
      ⟨fun i ↦ ⟨add_nonneg ((mem_lambdaSet_iff.mp hvyL).1 i) (hvr_bd i).1,
        by simp only [Pi.add_apply]; linarith [hvy_ub i, (hvr_bd i).2]⟩, hsum_w.le⟩
    have hsimp : vy + vr ∈ simplexSet n w := mem_simplexSet_iff.mpr
      ⟨fun i ↦ ((mem_boxLambdaSet_iff.mp hbox).1 i).1, hsum_w⟩
    have hvL : vy + vr ∈ lambdaSet n w := mem_lambdaSet_iff.mpr
      ⟨fun i ↦ ((mem_boxLambdaSet_iff.mp hbox).1 i).1, hsum_w.le⟩
    have hrow1 : rowObjF x 1 (vy + vr) = (n : ℝ) * x - w :=
      (rowObjF_one_eq_on_boxLambdaSet hbox).2 hsimp
    have hrow_ge2 : ∀ j, 2 ≤ j → rowObjF x j (vy + vr) = 0 := fun j hj ↦ by
      rw [rowObjF_apply]
      refine Finset.sum_eq_zero fun p hp ↦ max_eq_right ?_
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      linarith [hvy_ge j (htu.symm ▸ hj) p hp, hvr_ge j hj p hp]
    have hmin := (isMinOn_and_optValue_of_rowObjF (τ := 2) hvL (by omega) (by omega)
      (fun j hj ↦ by
        obtain rfl : j = 1 := by simp only [Finset.mem_Icc] at hj; omega
        rw [hrow1, Nat.add_sub_cancel]; ring)
      (fun j hj ↦ hrow_ge2 j (Finset.mem_Icc.mp hj).1)).1
    exact ⟨⟨hvL, hmin⟩, hrow1, by linarith, hrow_ge2⟩
  have hext : extendedConjectureAt n x w :=
    extendedConjectureAt_iff.mpr fun vy hvy vr hvr ↦ (hbody vy hvy vr hvr).1
  exact ⟨htu, hext, conjectureAt_of_extendedConjectureAt hx hw0.le hwn hext,
    fun vy hvy vr hvr ↦ (hbody vy hvy vr hvr).2⟩

/-- Concrete counterexample at `n = 4, x = 1, w = 11 / 5` (`m = 2 ≥ ⌊4 / 2⌋`): both summand
domains are nonempty, `f_j(v_y + v_r) = 0` for all `j ≥ 2`, and `f₁(v_y + v_r) = 9 / 5 ≠ 0`. -/
theorem remark5_row_one_counterexample :
    quotientM 1 (11 / 5) = 2 ∧ 4 / 2 ≤ quotientM 1 (11 / 5) ∧
      (zeroRemGammaSet 4 2 (4 / 5) (tauU 4 2)).Nonempty ∧
      (zeroRemGammaSet 4 3 (1 / 5) (tauU 4 3)).Nonempty ∧
      ∀ vy ∈ zeroRemGammaSet 4 2 (4 / 5) (tauU 4 2),
        ∀ vr ∈ zeroRemGammaSet 4 3 (1 / 5) (tauU 4 3),
          rowObjF 1 1 (vy + vr) = 9 / 5 ∧ rowObjF 1 1 (vy + vr) ≠ 0 ∧
            ∀ j, 2 ≤ j → rowObjF 1 j (vy + vr) = 0 := by
  have hqm : quotientM 1 (11 / 5) = 2 := by rw [quotientM_apply]; norm_num
  have hrm : remainderR 1 (11 / 5) = 1 / 5 := by rw [remainderR_apply]; norm_num
  have hym : complementY 1 (11 / 5) = 4 / 5 := by rw [complementY_apply]; norm_num
  obtain ⟨_, _, _, hrows⟩ := extendedConjectureAt_of_div_two_le (n := 4) (x := 1) (w := 11 / 5)
    (by omega) zero_lt_one (by norm_num) (by norm_num) (by rw [hqm])
  rw [hqm, hrm, hym] at hrows
  refine ⟨hqm, by rw [hqm], zeroRemGammaSet_nonempty (by omega) (4 / 5),
    zeroRemGammaSet_nonempty (by omega) (1 / 5), fun vy hvy vr hvr ↦ ?_⟩
  obtain ⟨hr1, _, hr2⟩ := hrows vy hvy vr hvr
  have hr1' : rowObjF 1 1 (vy + vr) = 9 / 5 := by rw [hr1]; norm_num
  exact ⟨hr1', by rw [hr1']; norm_num, hr2⟩

/-! ### Exact Reduction to the Open Parameter Regime -/

/-- Reduced open continuous-to-combinatorial reduction conjecture restricted to `2 ≤ n`, `0 < x`,
`0 < w < n x`, `0 < r`, `1 ≤ m < n / 2`, and `τ_u(n, m) ≠ τ_u(n, m + 1)`. -/
def OpenRegimeConjecture : Prop :=
  ∀ (n : ℕ) (x w : ℝ), 2 ≤ n → 0 < x → 0 < w → w < (n : ℝ) * x →
    0 < remainderR x w → 1 ≤ quotientM x w → quotientM x w < n / 2 →
    tauU n (quotientM x w) ≠ tauU n (quotientM x w + 1) →
    conjectureAt n x w

@[simp]
theorem openRegimeConjecture_iff :
    OpenRegimeConjecture ↔
      ∀ (n : ℕ) (x w : ℝ), 2 ≤ n → 0 < x → 0 < w → w < (n : ℝ) * x →
        0 < remainderR x w → 1 ≤ quotientM x w → quotientM x w < n / 2 →
        tauU n (quotientM x w) ≠ tauU n (quotientM x w + 1) →
        conjectureAt n x w := by rfl

/-- Definitional formula for `OpenRegimeConjecture`. -/
theorem openRegimeConjecture_def :
    OpenRegimeConjecture =
      (∀ (n : ℕ) (x w : ℝ), 2 ≤ n → 0 < x → 0 < w → w < (n : ℝ) * x →
        0 < remainderR x w → 1 ≤ quotientM x w → quotientM x w < n / 2 →
        tauU n (quotientM x w) ≠ tauU n (quotientM x w + 1) →
        conjectureAt n x w) := by rfl

/-- Throughout the open parameter regime (`0 < x`, `0 < r`, `1 ≤ m < n / 2`), one has `4 ≤ n`,
`m + 1 < n`, both `gammaSet` summand domains in `conjectureAt n x w` are nonempty, and
`extendedConjectureAt n x w` agrees with `conjectureAt n x w`. -/
theorem openRegime_domains_nonempty {n : ℕ} {x w : ℝ} (hx : 0 < x)
    (hr0 : 0 < remainderR x w) (hm1 : 1 ≤ quotientM x w) (hm2 : quotientM x w < n / 2) :
    4 ≤ n ∧ quotientM x w + 1 < n ∧
      (gammaSet n (complementY x w)
        ((quotientM x w : ℝ) * complementY x w) (tauU n (quotientM x w))).Nonempty ∧
      (gammaSet n (remainderR x w)
        (((quotientM x w : ℝ) + 1) * remainderR x w) (tauU n (quotientM x w + 1))).Nonempty ∧
      (extendedConjectureAt n x w ↔ conjectureAt n x w) := by
  have hn4 : 4 ≤ n := by omega
  have hmn1 : quotientM x w + 1 < n := by omega
  obtain ⟨hne1, hne2⟩ := continuous_min_pos_remainder_nonempty hx hr0 hmn1
  exact ⟨hn4, hmn1, hne1, hne2, extendedConjectureAt_iff_conjectureAt hx hr0 hmn1⟩

/-- Concrete parameter witness `n = 8, x = 1, w = 7 / 2` jointly satisfying all hypotheses of
`OpenRegimeConjecture` (and additionally `τ_l(8, 3) ≠ τ_l(8, 4)`), with nonempty `Γ_{τ_u}`
summand domains. -/
theorem openRegime_nonvacuity_witness :
    2 ≤ 8 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 7 / 2 ∧ (7 / 2 : ℝ) < (8 : ℕ) * (1 : ℝ) ∧
      quotientM 1 (7 / 2) = 3 ∧ remainderR 1 (7 / 2) = 1 / 2 ∧ 0 < remainderR 1 (7 / 2) ∧
      1 ≤ quotientM 1 (7 / 2) ∧ quotientM 1 (7 / 2) < 8 / 2 ∧
      tauU 8 (quotientM 1 (7 / 2)) ≠ tauU 8 (quotientM 1 (7 / 2) + 1) ∧
      tauL 8 (quotientM 1 (7 / 2)) ≠ tauL 8 (quotientM 1 (7 / 2) + 1) ∧
      (gammaSet 8 (complementY 1 (7 / 2))
        ((quotientM 1 (7 / 2) : ℝ) * complementY 1 (7 / 2))
        (tauU 8 (quotientM 1 (7 / 2)))).Nonempty ∧
      (gammaSet 8 (remainderR 1 (7 / 2))
        (((quotientM 1 (7 / 2) : ℝ) + 1) * remainderR 1 (7 / 2))
        (tauU 8 (quotientM 1 (7 / 2) + 1))).Nonempty := by
  have hqm : quotientM 1 (7 / 2) = 3 := by rw [quotientM_apply]; norm_num
  have hrm : remainderR 1 (7 / 2) = 1 / 2 := by rw [remainderR_apply]; norm_num
  have hr0 : 0 < remainderR 1 (7 / 2) := by rw [hrm]; norm_num
  have hm1 : 1 ≤ quotientM 1 (7 / 2) := by rw [hqm]; omega
  have hm2 : quotientM 1 (7 / 2) < 8 / 2 := by rw [hqm]; omega
  obtain ⟨_, _, hne1, hne2, _⟩ := openRegime_domains_nonempty zero_lt_one hr0 hm1 hm2
  refine ⟨by omega, zero_lt_one, by norm_num, by norm_num, hqm, hrm, hr0, hm1, hm2, ?_, ?_,
    hne1, hne2⟩
  · rw [hqm, tauU_eq_div, tauU_eq_div]; decide
  · rw [hqm, tauL_eq_div, tauL_eq_div]; decide

private lemma extendedConjectureOne_of_openRegimeConjecture (hOpen : OpenRegimeConjecture) :
    ExtendedConjectureOne := by
  rw [extendedConjectureOne_iff]
  intro n x w hn hx hw0 hwn
  by_cases hm_high : n / 2 ≤ quotientM x w
  · exact (extendedConjectureAt_of_div_two_le hn hx hw0 hwn hm_high).2.1
  · push Not at hm_high
    by_cases hm0 : quotientM x w = 0
    · have hwx : w < x := by
        have hfl : ⌊w / x⌋₊ = 0 := quotientM_apply x w ▸ hm0
        exact (div_lt_one hx).mp (Nat.floor_eq_zero.mp hfl)
      exact (conjectureAt_of_lt hn hx hw0 hwx).1
    · rcases eq_or_lt_of_le (zero_le_remainderR hx hw0.le) with hr_eq | hr_pos
      · exact (extendedConjectureAt_of_remainderR_eq_zero hx hw0 hwn hr_eq.symm).1
      · rw [extendedConjectureAt_iff_conjectureAt hx hr_pos (by omega)]
        by_cases htau : tauU n (quotientM x w) = tauU n (quotientM x w + 1)
        · exact conjectureAt_iff.mpr fun vy hvy vr hvr ↦
            ⟨(continuous_min_pos_remainder hx hwn hr_pos (Or.inl htau) hvy hvr).1,
              (continuous_min_pos_remainder hx hwn hr_pos (Or.inl htau) hvy hvr).2.1⟩
        · exact openRegimeConjecture_iff.mp hOpen n x w (by omega) hx hw0 hwn hr_pos
            (by omega) hm_high htau

/-- Logical equivalence between `ExtendedConjectureOne` across all admissible parameters and the
strictly reduced `OpenRegimeConjecture`. -/
theorem extendedConjectureOne_iff_openRegimeConjecture :
    ExtendedConjectureOne ↔ OpenRegimeConjecture := by
  refine ⟨fun hExt ↦ openRegimeConjecture_iff.mpr fun n x w hn hx hw0 hwn _ _ _ _ ↦
    conjectureAt_of_extendedConjectureAt hx hw0.le hwn
      (extendedConjectureOne_iff.mp hExt n x w (by omega) hx hw0 hwn),
    extendedConjectureOne_of_openRegimeConjecture⟩

/-- Logical equivalence between `ConjectureOne` and `OpenRegimeConjecture`. -/
theorem conjectureOne_iff_openRegimeConjecture :
    ConjectureOne ↔ OpenRegimeConjecture := by
  refine ⟨fun hConj ↦ openRegimeConjecture_iff.mpr fun n x w hn hx hw0 hwn _ _ _ _ ↦
    conjectureOne_iff.mp hConj n x w (by omega) hx hw0 hwn, fun hOpen ↦ ?_⟩
  have hExt := extendedConjectureOne_of_openRegimeConjecture hOpen
  exact conjectureOne_iff.mpr fun n x w hn hx hw0 hwn ↦
    conjectureAt_of_extendedConjectureAt hx hw0.le hwn
      (extendedConjectureOne_iff.mp hExt n x w hn hx hw0 hwn)

/-- Logical equivalence between `ExtendedConjectureOne` and `ConjectureOne`. -/
theorem extendedConjectureOne_iff_conjectureOne :
    ExtendedConjectureOne ↔ ConjectureOne :=
  extendedConjectureOne_iff_openRegimeConjecture.trans conjectureOne_iff_openRegimeConjecture.symm

/-! ### Convex-Hull Optimality of Candidate Sums -/

/-- Set of candidate sums `v_y + v_r` formed from `Γ_{τ_u(n, m)}(y, m y)` and
`Γ_{τ_u(n, m + 1)}(r, (m + 1) r)`. -/
def conjectureCandidateSet (n : ℕ) (x w : ℝ) : Set (Fin n → ℝ) :=
  {v | ∃ vy ∈ gammaSet n (complementY x w)
        ((quotientM x w : ℝ) * complementY x w) (tauU n (quotientM x w)),
      ∃ vr ∈ gammaSet n (remainderR x w)
        (((quotientM x w : ℝ) + 1) * remainderR x w) (tauU n (quotientM x w + 1)),
        v = vy + vr}

@[simp]
theorem mem_conjectureCandidateSet_iff {n : ℕ} {x w : ℝ} {v : Fin n → ℝ} :
    v ∈ conjectureCandidateSet n x w ↔
      ∃ vy ∈ gammaSet n (complementY x w)
          ((quotientM x w : ℝ) * complementY x w) (tauU n (quotientM x w)),
        ∃ vr ∈ gammaSet n (remainderR x w)
            (((quotientM x w : ℝ) + 1) * remainderR x w) (tauU n (quotientM x w + 1)),
          v = vy + vr := by rfl

/-- Definitional formula for `conjectureCandidateSet`. -/
theorem conjectureCandidateSet_def (n : ℕ) (x w : ℝ) :
    conjectureCandidateSet n x w =
      {v | ∃ vy ∈ gammaSet n (complementY x w)
            ((quotientM x w : ℝ) * complementY x w) (tauU n (quotientM x w)),
          ∃ vr ∈ gammaSet n (remainderR x w)
            (((quotientM x w : ℝ) + 1) * remainderR x w) (tauU n (quotientM x w + 1)),
            v = vy + vr} := by rfl

/-- Boundary-nonvacuous set of candidate sums `v_y + v_r` formed from `zeroRemGammaSet`. -/
def extendedConjectureCandidateSet (n : ℕ) (x w : ℝ) : Set (Fin n → ℝ) :=
  {v | ∃ vy ∈ zeroRemGammaSet n (quotientM x w) (complementY x w) (tauU n (quotientM x w)),
      ∃ vr ∈ zeroRemGammaSet n (quotientM x w + 1) (remainderR x w)
        (tauU n (quotientM x w + 1)),
        v = vy + vr}

@[simp]
theorem mem_extendedConjectureCandidateSet_iff {n : ℕ} {x w : ℝ} {v : Fin n → ℝ} :
    v ∈ extendedConjectureCandidateSet n x w ↔
      ∃ vy ∈ zeroRemGammaSet n (quotientM x w) (complementY x w) (tauU n (quotientM x w)),
        ∃ vr ∈ zeroRemGammaSet n (quotientM x w + 1) (remainderR x w)
            (tauU n (quotientM x w + 1)),
          v = vy + vr := by rfl

/-- Definitional formula for `extendedConjectureCandidateSet`. -/
theorem extendedConjectureCandidateSet_def (n : ℕ) (x w : ℝ) :
    extendedConjectureCandidateSet n x w =
      {v | ∃ vy ∈ zeroRemGammaSet n (quotientM x w) (complementY x w) (tauU n (quotientM x w)),
          ∃ vr ∈ zeroRemGammaSet n (quotientM x w + 1) (remainderR x w)
            (tauU n (quotientM x w + 1)),
            v = vy + vr} := by rfl

/-- On the interior regime `0 < remainderR x w` and `quotientM x w + 1 < n`,
`conjectureCandidateSet n x w` is nonempty. -/
theorem conjectureCandidateSet_nonempty {n : ℕ} {x w : ℝ} (hx : 0 < x)
    (hr0 : 0 < remainderR x w) (hm : quotientM x w + 1 < n) :
    (conjectureCandidateSet n x w).Nonempty := by
  obtain ⟨⟨vy, hvy⟩, ⟨vr, hvr⟩⟩ := continuous_min_pos_remainder_nonempty hx hr0 hm
  exact ⟨vy + vr, mem_conjectureCandidateSet_iff.mpr ⟨vy, hvy, vr, hvr, rfl⟩⟩

/-- Whenever `0 < x` and `0 ≤ w < n x`, `extendedConjectureCandidateSet n x w` is nonempty. -/
theorem extendedConjectureCandidateSet_nonempty {n : ℕ} {x w : ℝ} (hx : 0 < x) (hw0 : 0 ≤ w)
    (hwn : w < (n : ℝ) * x) :
    (extendedConjectureCandidateSet n x w).Nonempty := by
  have hmn : quotientM x w < n := quotientM_lt_n hx hw0 hwn
  obtain ⟨vy, hvy⟩ := zeroRemGammaSet_nonempty (by omega : quotientM x w ≤ n) (complementY x w)
  obtain ⟨vr, hvr⟩ :=
    zeroRemGammaSet_nonempty (by omega : quotientM x w + 1 ≤ n) (remainderR x w)
  exact ⟨vy + vr, mem_extendedConjectureCandidateSet_iff.mpr ⟨vy, hvy, vr, hvr, rfl⟩⟩

/-- Under `conjectureAt n x w`, convexity of `objF x` and `lambdaSet n w` implies that the convex
hull of `conjectureCandidateSet n x w` consists entirely of global minimizers of `objF x` on
`lambdaSet n w`. -/
theorem convexHull_conjectureCandidateSet_subset_minimizers {n : ℕ} {x w : ℝ}
    (h : conjectureAt n x w) :
    convexHull ℝ (conjectureCandidateSet n x w) ⊆
      {v ∈ lambdaSet n w | IsMinOn (objF x) (lambdaSet n w) v} := by
  refine convexHull_subset_minimizers fun v hv ↦ ?_
  obtain ⟨vy, hvy, vr, hvr, rfl⟩ := mem_conjectureCandidateSet_iff.mp hv
  exact conjectureAt_iff.mp h vy hvy vr hvr

/-- Under `extendedConjectureAt n x w`, the convex hull of `extendedConjectureCandidateSet n x w`
consists entirely of global minimizers of `objF x` on `lambdaSet n w`. -/
theorem convexHull_extendedConjectureCandidateSet_subset_minimizers {n : ℕ} {x w : ℝ}
    (h : extendedConjectureAt n x w) :
    convexHull ℝ (extendedConjectureCandidateSet n x w) ⊆
      {v ∈ lambdaSet n w | IsMinOn (objF x) (lambdaSet n w) v} := by
  refine convexHull_subset_minimizers fun v hv ↦ ?_
  obtain ⟨vy, hvy, vr, hvr, rfl⟩ := mem_extendedConjectureCandidateSet_iff.mp hv
  exact extendedConjectureAt_iff.mp h vy hvy vr hvr

/-! ### Combinatorial Optimality and Convex-Combination Decomposition of the Summands -/

private lemma zero_rem_upsilon_min_and_rescale {n m : ℕ} {z x : ℝ} (hz : 0 < z) (hx : 0 < x)
    (hmn : m < n) {v : Fin n → ℝ} (hv : v ∈ gammaSet n z ((m : ℝ) * z) (tauU n m)) :
    v ∈ upsilonSet n z ((m : ℝ) * z) ∧
      IsMinOn (objF z) (upsilonSet n z ((m : ℝ) * z)) v ∧
      IsMinOn (objF z) (lambdaSet n ((m : ℝ) * z)) v ∧
      (x / z) • v ∈ gammaSet n x ((m : ℝ) * x) (tauU n m) := by
  have hups : v ∈ upsilonSet n z ((m : ℝ) * z) := (gammaSet_zero_rem_props hz hv).2.2.2.1 hmn
  have hminL : IsMinOn (objF z) (lambdaSet n ((m : ℝ) * z)) v :=
    ((continuous_min_zero_remainder_mul hz hmn).2.1 v hv).2.1
  have hsub : upsilonSet n z ((m : ℝ) * z) ⊆ lambdaSet n ((m : ℝ) * z) :=
    (upsilonSet_subset_domains hz (mul_nonneg (Nat.cast_nonneg m) hz.le)
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmn) hz)).2.2
  have hminU : IsMinOn (objF z) (upsilonSet n z ((m : ℝ) * z)) v :=
    isMinOn_iff.mpr fun u hu ↦ isMinOn_iff.mp hminL u (hsub hu)
  have hzr : v ∈ zeroRemGammaSet n m z (tauU n m) :=
    (zeroRemGammaSet_eq_gammaSet hz hmn).symm ▸ hv
  obtain ⟨hδ1, hδn, Δ, t, hcfg, rfl⟩ := mem_zeroRemGammaSet_iff.mp hzr
  have hscale_vec : (x / z) • gammaVec (n := n) z 0 Δ 0 = gammaVec (n := n) x 0 Δ 0 := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, gammaVec_apply]
    by_cases hi : i.1 + 1 ∈ (Finset.Icc 1 m).image (gammaPartialSum Δ) <;>
      simp [hi, div_mul_cancel₀ x hz.ne']
  have hres : (x / z) • gammaVec (n := n) z 0 Δ 0 ∈ gammaSet n x ((m : ℝ) * x) (tauU n m) := by
    rw [hscale_vec, ← zeroRemGammaSet_eq_gammaSet hx hmn]
    exact mem_zeroRemGammaSet_iff.mpr ⟨hδ1, hδn, Δ, t, hcfg, rfl⟩
  exact ⟨hups, hminU, hminL, hres⟩

/-- Combinatorial optimality of the summands `v_y` and `v_r`: on the interior regime
`0 < remainderR x w` and `quotientM x w + 1 < n`, `v_y` and `v_r` minimize `objF y` and `objF r`
on their respective combinatorial domains `Υ(y, m y)` and `Υ(r, (m + 1) r)` (as well as `Λ`), and
their `x`-rescaled counterparts `u_y = (x / y) • v_y` and `u_r = (x / r) • v_r` minimize `objF x`
on `Υ(x, m x)` and `Υ(x, (m + 1) x)` with convex combination
`v_y + v_r = (y / x) • u_y + (r / x) • u_r`. -/
theorem summands_combinatorial_and_convex_comb {n : ℕ} {x w : ℝ} (hx : 0 < x)
    (hr0 : 0 < remainderR x w) (hm : quotientM x w + 1 < n) {vy vr : Fin n → ℝ}
    (hvy : vy ∈ gammaSet n (complementY x w)
      ((quotientM x w : ℝ) * complementY x w) (tauU n (quotientM x w)))
    (hvr : vr ∈ gammaSet n (remainderR x w)
      (((quotientM x w : ℝ) + 1) * remainderR x w) (tauU n (quotientM x w + 1))) :
    vy ∈ upsilonSet n (complementY x w) ((quotientM x w : ℝ) * complementY x w) ∧
      IsMinOn (objF (complementY x w))
        (upsilonSet n (complementY x w) ((quotientM x w : ℝ) * complementY x w)) vy ∧
      vr ∈ upsilonSet n (remainderR x w) (((quotientM x w : ℝ) + 1) * remainderR x w) ∧
      IsMinOn (objF (remainderR x w))
        (upsilonSet n (remainderR x w) (((quotientM x w : ℝ) + 1) * remainderR x w)) vr ∧
      (let uy := (x / complementY x w) • vy
       let ur := (x / remainderR x w) • vr
       uy ∈ gammaSet n x ((quotientM x w : ℝ) * x) (tauU n (quotientM x w)) ∧
         ur ∈ gammaSet n x (((quotientM x w + 1 : ℕ) : ℝ) * x) (tauU n (quotientM x w + 1)) ∧
         IsMinOn (objF x) (upsilonSet n x ((quotientM x w : ℝ) * x)) uy ∧
         IsMinOn (objF x) (upsilonSet n x (((quotientM x w + 1 : ℕ) : ℝ) * x)) ur ∧
         vy + vr = (complementY x w / x) • uy + (remainderR x w / x) • ur ∧
         0 < complementY x w / x ∧ 0 < remainderR x w / x ∧
         complementY x w / x + remainderR x w / x = 1) := by
  obtain ⟨_, _, hy0, hyr, _⟩ :=
    remainderR_and_complementY_props hx (nonneg_of_remainderR_pos hx hr0)
  have hcast : ((quotientM x w : ℝ) + 1) * remainderR x w =
      ((quotientM x w + 1 : ℕ) : ℝ) * remainderR x w := by push_cast; ring
  have hvr' : vr ∈ gammaSet n (remainderR x w)
      (((quotientM x w + 1 : ℕ) : ℝ) * remainderR x w) (tauU n (quotientM x w + 1)) :=
    hcast ▸ hvr
  obtain ⟨hvyU, hvyMin, _, huyG⟩ :=
    zero_rem_upsilon_min_and_rescale hy0 hx (by omega) hvy
  obtain ⟨hvrU, hvrMin, _, hurG⟩ :=
    zero_rem_upsilon_min_and_rescale hr0 hx hm hvr'
  obtain ⟨_, huyMin, _, _⟩ := zero_rem_upsilon_min_and_rescale hx hx (by omega) huyG
  obtain ⟨_, hurMin, _, _⟩ := zero_rem_upsilon_min_and_rescale hx hx hm hurG
  refine ⟨hvyU, hvyMin, hcast.symm ▸ hvrU, hcast.symm ▸ hvrMin, huyG, hurG, huyMin, hurMin,
    ?_, div_pos hy0 hx, div_pos hr0 hx, by rw [← add_div, hyr, div_self hx.ne']⟩
  rw [smul_smul, smul_smul, div_mul_div_cancel₀ hx.ne', div_self hy0.ne', one_smul,
    div_mul_div_cancel₀ hx.ne', div_self hr0.ne', one_smul]

end Papers.arxiv_2308_08189
