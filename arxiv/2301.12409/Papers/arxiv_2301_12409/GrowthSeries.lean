module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wen Huang, Song Shao, and Xiangdong Ye,
"A counterexample on polynomial multiple convergence without commutativity",
arXiv:2301.12409 (staged post-referee revision; initial arXiv date 2023-01-29),
https://arxiv.org/abs/2301.12409. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Difference-Root Summability for Polynomials, Fractional Powers, and Critical Logarithmic Scales

Formalization of the forward-difference reciprocal-square-root summability criteria and sharp scale
benchmarks in Huang, Shao, and Ye (`arXiv:2301.12409`): the guarded predicate
`HasSqrtDiffSummability` and its `ℝ≥0∞` and `ℕ`-valued characterizations, summability for integer
polynomials of degree `≥ 5` and fractional power floors `⌊n^a⌋` (`a > 4`), divergence of the
super-quartic oscillating quintic sequence `oscQuinticSeq`, and convergence at the critical
quartic-logarithmic scale `quarticLogSeq s` (`⌊n^4 (log n)^s⌋`) for `s > 2`.

## Main declarations

- `Papers.arxiv_2301_12409.HasSqrtDiffSummability`,
  `Papers.arxiv_2301_12409.hasSqrtDiffSummability_iff_ennreal_tsum_lt_top`,
  `Papers.arxiv_2301_12409.hasSqrtDiffSummability_of_strictMonoOn`,
  `Papers.arxiv_2301_12409.hasSqrtDiffSummability_natCast_iff`.
- `Papers.arxiv_2301_12409.exists_strictMonoOn_and_summable_inv_sqrt_poly_diff`,
  `Papers.arxiv_2301_12409.hasSqrtDiffSummability_poly`.
- `Papers.arxiv_2301_12409.strictMonoOn_floor_rpow`,
  `Papers.arxiv_2301_12409.summable_inv_sqrt_floor_rpow_diff`,
  `Papers.arxiv_2301_12409.hasSqrtDiffSummability_floor_rpow`.
- `Papers.arxiv_2301_12409.oscQuinticSeq`, `Papers.arxiv_2301_12409.one_le_oscQuinticSeq`,
  `Papers.arxiv_2301_12409.strictMonoOn_oscQuinticSeq`,
  `Papers.arxiv_2301_12409.tendsto_oscQuinticSeq_div_rpow_atTop`,
  `Papers.arxiv_2301_12409.oscQuinticSeq_two_mul_add_one_sub`,
  `Papers.arxiv_2301_12409.tsum_inv_sqrt_oscQuinticSeq_diff_eq_top`,
  `Papers.arxiv_2301_12409.not_hasSqrtDiffSummability_oscQuinticSeq`.
- `Papers.arxiv_2301_12409.quarticLogSeq`,
  `Papers.arxiv_2301_12409.exists_strictMonoOn_and_summable_inv_sqrt_quarticLogSeq_diff`,
  `Papers.arxiv_2301_12409.hasSqrtDiffSummability_quarticLogSeq`.

## Source correspondence

`main.tex`:
- `\label{remark11}` (item 1, lines 220–226): `HasSqrtDiffSummability`,
  `hasSqrtDiffSummability_iff_ennreal_tsum_lt_top`, `hasSqrtDiffSummability_natCast_iff`.
- `\label{easylemma}` (Lemma 2.3, lines 485–524):
  `exists_strictMonoOn_and_summable_inv_sqrt_poly_diff`, `hasSqrtDiffSummability_poly`,
  `strictMonoOn_floor_rpow`, `summable_inv_sqrt_floor_rpow_diff`,
  `hasSqrtDiffSummability_floor_rpow`.
- Remark 2.4(1) (lines 529–540): `oscQuinticSeq`, `one_le_oscQuinticSeq`,
  `strictMonoOn_oscQuinticSeq`, `tendsto_oscQuinticSeq_div_rpow_atTop`,
  `oscQuinticSeq_two_mul_add_one_sub`, `tsum_inv_sqrt_oscQuinticSeq_diff_eq_top`,
  `not_hasSqrtDiffSummability_oscQuinticSeq`.
- Remark 2.4(2) (lines 541–567): `quarticLogSeq`,
  `exists_strictMonoOn_and_summable_inv_sqrt_quarticLogSeq_diff`,
  `hasSqrtDiffSummability_quarticLogSeq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal BigOperators

namespace Papers.arxiv_2301_12409

section SummabilityPredicate

/-- Guarded forward-difference and single-term reciprocal-square-root summability for an integer
sequence `h : ℕ → ℤ`: there exists `N ≥ 1` such that for all `n ≥ N`, `h n ≥ 1`, all forward
differences `h (n + k) - h n` (`k ≥ 1`) are nonzero, `∑_{n ≥ N, k ≥ 1} 1 / √|h(n + k) - h(n)|` is
summable, and `∑_{n ≥ N} 1 / √(h n)` is summable. -/
def HasSqrtDiffSummability (h : ℕ → ℤ) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧
    (∀ n ≥ N, 1 ≤ h n) ∧
    (∀ n ≥ N, ∀ k ≥ 1, h (n + k) ≠ h n) ∧
    Summable (fun p : {n : ℕ // N ≤ n} × {k : ℕ // 1 ≤ k} ↦
      (1 : ℝ) / Real.sqrt |(h (p.1.1 + p.2.1) : ℝ) - (h p.1.1 : ℝ)|) ∧
    Summable (fun n : {n : ℕ // N ≤ n} ↦ (1 : ℝ) / Real.sqrt (h n.1 : ℝ))

lemma hasSqrtDiffSummability_def (h : ℕ → ℤ) :
    HasSqrtDiffSummability h ↔
      ∃ N : ℕ, 1 ≤ N ∧ (∀ n ≥ N, 1 ≤ h n) ∧ (∀ n ≥ N, ∀ k ≥ 1, h (n + k) ≠ h n) ∧
        Summable (fun p : {n : ℕ // N ≤ n} × {k : ℕ // 1 ≤ k} ↦
          (1 : ℝ) / Real.sqrt |(h (p.1.1 + p.2.1) : ℝ) - (h p.1.1 : ℝ)|) ∧
        Summable (fun n : {n : ℕ // N ≤ n} ↦ (1 : ℝ) / Real.sqrt (h n.1 : ℝ)) := Iff.rfl

@[simp, grind =] lemma hasSqrtDiffSummability_iff {h : ℕ → ℤ} :
    HasSqrtDiffSummability h ↔
      ∃ N : ℕ, 1 ≤ N ∧ (∀ n ≥ N, 1 ≤ h n) ∧ (∀ n ≥ N, ∀ k ≥ 1, h (n + k) ≠ h n) ∧
        Summable (fun p : {n : ℕ // N ≤ n} × {k : ℕ // 1 ≤ k} ↦
          (1 : ℝ) / Real.sqrt |(h (p.1.1 + p.2.1) : ℝ) - (h p.1.1 : ℝ)|) ∧
        Summable (fun n : {n : ℕ // N ≤ n} ↦ (1 : ℝ) / Real.sqrt (h n.1 : ℝ)) := Iff.rfl

private lemma summable_subtype_ge_iff (u : ℕ → ℝ) (M : ℕ) :
    Summable (fun n : {n : ℕ // M ≤ n} ↦ u n.1) ↔ Summable u := by
  let e : ℕ ≃ {n : ℕ // M ≤ n} :=
    { toFun := fun m ↦ ⟨m + M, Nat.le_add_left M m⟩
      invFun := fun n ↦ n.1 - M
      left_inv := fun m ↦ Nat.add_sub_cancel m M
      right_inv := fun n ↦ Subtype.ext (Nat.sub_add_cancel n.2) }
  exact (Equiv.summable_iff e).symm.trans (summable_nat_add_iff M)

private lemma summable_inv_iff_tsum_ennreal_inv_lt_top {ι : Type*} {s : ι → ℝ}
    (hs : ∀ i, 0 < s i) :
    Summable (fun i ↦ (1 : ℝ) / s i) ↔ (∑' i : ι, (ENNReal.ofReal (s i))⁻¹) < ⊤ := by
  have heq : ∀ i, (ENNReal.ofReal (s i))⁻¹ = ENNReal.ofReal ((1 : ℝ) / s i) := fun i ↦ by
    rw [one_div, ENNReal.ofReal_inv_of_pos (hs i)]
  simp_rw [heq]; refine ⟨fun h ↦ h.tsum_ofReal_lt_top, fun h ↦ ?_⟩
  have hnn : ∀ i, 0 ≤ (1 : ℝ) / s i := fun i ↦ div_nonneg zero_le_one (hs i).le
  refine summable_of_sum_le (c := (∑' i : ι, ENNReal.ofReal ((1 : ℝ) / s i)).toReal) hnn fun u ↦ ?_
  have hle : ENNReal.ofReal (∑ i ∈ u, (1 : ℝ) / s i) ≤ ∑' i : ι, ENNReal.ofReal ((1 : ℝ) / s i) :=
    (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnn i).trans_le (sum_le_tsum u)
  exact (ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ hnn i)).symm.trans_le
    (ENNReal.toReal_mono h.ne hle)

/-- Equivalence of `HasSqrtDiffSummability` with finiteness of the `ℝ≥0∞` iterated reciprocal
square-root series (where `0⁻¹ = ⊤` in `ℝ≥0∞` automatically enforces `h (n + k) ≠ h n`). -/
theorem hasSqrtDiffSummability_iff_ennreal_tsum_lt_top {h : ℕ → ℤ} :
    HasSqrtDiffSummability h ↔
      ∃ N : ℕ, 1 ≤ N ∧ (∀ n ≥ N, 1 ≤ h n) ∧
        (∑' n : {n : ℕ // N ≤ n}, ∑' k : {k : ℕ // 1 ≤ k},
          (ENNReal.ofReal (Real.sqrt |(h (n.1 + k.1) : ℝ) - (h n.1 : ℝ)|))⁻¹) < ⊤ ∧
        (∑' n : {n : ℕ // N ≤ n}, (ENNReal.ofReal (Real.sqrt (h n.1 : ℝ)))⁻¹) < ⊤ := by
  have hprod : ∀ N : ℕ, (∑' n : {n : ℕ // N ≤ n}, ∑' k : {k : ℕ // 1 ≤ k},
      (ENNReal.ofReal (Real.sqrt |(h (n.1 + k.1) : ℝ) - (h n.1 : ℝ)|))⁻¹) =
      ∑' p : {n : ℕ // N ≤ n} × {k : ℕ // 1 ≤ k},
        (ENNReal.ofReal (Real.sqrt |(h (p.1.1 + p.2.1) : ℝ) - (h p.1.1 : ℝ)|))⁻¹ :=
    fun N ↦ (tsum_prod' (f := fun p : {n : ℕ // N ≤ n} × {k : ℕ // 1 ≤ k} ↦
      (ENNReal.ofReal (Real.sqrt |(h (p.1.1 + p.2.1) : ℝ) - (h p.1.1 : ℝ)|))⁻¹)).symm
  refine ⟨?_, ?_⟩
  · rintro ⟨N, hN1, hpos, hne, hsum_d, hsum_v⟩
    have hsd : ∀ p : {n : ℕ // N ≤ n} × {k : ℕ // 1 ≤ k},
        0 < Real.sqrt |(h (p.1.1 + p.2.1) : ℝ) - (h p.1.1 : ℝ)| := fun p ↦
      Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne _ p.1.2 _ p.2.2)))
    have hsv : ∀ n : {n : ℕ // N ≤ n}, 0 < Real.sqrt (h n.1 : ℝ) := fun n ↦
      Real.sqrt_pos.mpr (by exact_mod_cast lt_of_lt_of_le zero_lt_one (hpos n.1 n.2))
    exact ⟨N, hN1, hpos, (hprod N).symm ▸ (summable_inv_iff_tsum_ennreal_inv_lt_top hsd).mp hsum_d,
      (summable_inv_iff_tsum_ennreal_inv_lt_top hsv).mp hsum_v⟩
  · rintro ⟨N, hN1, hpos, hlt_d, hlt_v⟩
    rw [hprod N] at hlt_d
    have hne : ∀ n ≥ N, ∀ k ≥ 1, h (n + k) ≠ h n := fun n hn k hk heq ↦ by
      let q : {n : ℕ // N ≤ n} × {k : ℕ // 1 ≤ k} := (⟨n, hn⟩, ⟨k, hk⟩)
      have htop : (⊤ : ℝ≥0∞) ≤ ∑' p : {n : ℕ // N ≤ n} × {k : ℕ // 1 ≤ k},
          (ENNReal.ofReal (Real.sqrt |(h (p.1.1 + p.2.1) : ℝ) - (h p.1.1 : ℝ)|))⁻¹ := by
        simpa [q, heq] using le_tsum
          (fun p : {n : ℕ // N ≤ n} × {k : ℕ // 1 ≤ k} ↦
            (ENNReal.ofReal (Real.sqrt |(h (p.1.1 + p.2.1) : ℝ) - (h p.1.1 : ℝ)|))⁻¹) q
      exact not_lt_of_ge htop hlt_d
    have hsd : ∀ p : {n : ℕ // N ≤ n} × {k : ℕ // 1 ≤ k},
        0 < Real.sqrt |(h (p.1.1 + p.2.1) : ℝ) - (h p.1.1 : ℝ)| := fun p ↦
      Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne _ p.1.2 _ p.2.2)))
    have hsv : ∀ n : {n : ℕ // N ≤ n}, 0 < Real.sqrt (h n.1 : ℝ) := fun n ↦
      Real.sqrt_pos.mpr (by exact_mod_cast lt_of_lt_of_le zero_lt_one (hpos n.1 n.2))
    exact ⟨N, hN1, hpos, hne, (summable_inv_iff_tsum_ennreal_inv_lt_top hsd).mpr hlt_d,
      (summable_inv_iff_tsum_ennreal_inv_lt_top hsv).mpr hlt_v⟩

/-- Sufficient criterion for `HasSqrtDiffSummability` on eventually strictly increasing positive
sequences: if `1 ≤ M`, `1 ≤ h M`, `StrictMonoOn h (Set.Ici M)`, and
`1 / √(h(n + k) - h(n))` is summable over `n ≥ M` and `k ≥ 1`, then `1 / √(h n)` is automatically
summable over `n ≥ M` and `HasSqrtDiffSummability h` holds. -/
theorem hasSqrtDiffSummability_of_strictMonoOn {h : ℕ → ℤ} {M : ℕ} (hM : 1 ≤ M) (hM_pos : 1 ≤ h M)
    (hmono : StrictMonoOn h (Set.Ici M))
    (hsum : Summable (fun nk : {n : ℕ // M ≤ n} × {k : ℕ // 1 ≤ k} ↦
      (1 : ℝ) / Real.sqrt ((h (nk.1.1 + nk.2.1) - h nk.1.1 : ℤ) : ℝ))) :
    Summable (fun n : {n : ℕ // M ≤ n} ↦ (1 : ℝ) / Real.sqrt (h n.1 : ℝ)) ∧
      (∑' n : {n : ℕ // M ≤ n}, ∑' k : {k : ℕ // 1 ≤ k},
        (ENNReal.ofReal (Real.sqrt ((h (n.1 + k.1) - h n.1 : ℤ) : ℝ)))⁻¹) < ⊤ ∧
      HasSqrtDiffSummability h := by
  have hpos : ∀ n ≥ M, 1 ≤ h n := fun n hn ↦
    (eq_or_lt_of_le hn).elim (fun hEq ↦ hEq ▸ hM_pos)
      fun hlt ↦ hM_pos.trans (hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hn) hlt).le
  have hdiff_pos : ∀ n ≥ M, ∀ k ≥ 1, 1 ≤ h (n + k) - h n := fun n hn k hk ↦ by
    have hlt := hmono (Set.mem_Ici.mpr hn) (Set.mem_Ici.mpr (by omega)) (by omega : n < n + k)
    omega
  have habs_eq : (fun p : {n : ℕ // M ≤ n} × {k : ℕ // 1 ≤ k} ↦
      (1 : ℝ) / Real.sqrt |(h (p.1.1 + p.2.1) : ℝ) - (h p.1.1 : ℝ)|) =
      fun p ↦ (1 : ℝ) / Real.sqrt ((h (p.1.1 + p.2.1) - h p.1.1 : ℤ) : ℝ) := by
    funext p; congr 2
    have hd : (0 : ℝ) ≤ ((h (p.1.1 + p.2.1) - h p.1.1 : ℤ) : ℝ) := by
      exact_mod_cast Int.le_trans zero_le_one (hdiff_pos p.1.1 p.1.2 p.2.1 p.2.2)
    rw [← Int.cast_sub, abs_of_nonneg hd]
  have hslice : Summable (fun k : {k : ℕ // 1 ≤ k} ↦
      (1 : ℝ) / Real.sqrt ((h (M + k.1) - h M : ℤ) : ℝ)) :=
    hsum.comp_injective (i := fun k ↦ ((⟨M, le_rfl⟩ : {n : ℕ // M ≤ n}), k))
      fun _ _ hEq ↦ (Prod.mk.inj hEq).2
  have hshift : Summable (fun k : {k : ℕ // 1 ≤ k} ↦ (1 : ℝ) / Real.sqrt (h (M + k.1) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hslice
    have hd1 : (1 : ℝ) ≤ ((h (M + k.1) - h M : ℤ) : ℝ) := by
      exact_mod_cast hdiff_pos M le_rfl k.1 k.2
    have hle : ((h (M + k.1) - h M : ℤ) : ℝ) ≤ (h (M + k.1) : ℝ) := by
      rw [Int.cast_sub]; have : (0 : ℝ) < (h M : ℝ) := by exact_mod_cast hM_pos
      linarith
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hd1))
      (Real.sqrt_le_sqrt hle)
  have hsum_u : Summable (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt (h n : ℝ)) := by
    have h1 := (summable_subtype_ge_iff (fun k ↦ (1 : ℝ) / Real.sqrt (h (M + k) : ℝ)) 1).mp hshift
    exact (summable_nat_add_iff M).mp (h1.congr fun k ↦ by rw [add_comm])
  have hsum_v := (summable_subtype_ge_iff (fun n ↦ (1 : ℝ) / Real.sqrt (h n : ℝ)) M).mpr hsum_u
  have hlt_d : (∑' n : {n : ℕ // M ≤ n}, ∑' k : {k : ℕ // 1 ≤ k},
      (ENNReal.ofReal (Real.sqrt ((h (n.1 + k.1) - h n.1 : ℤ) : ℝ)))⁻¹) < ⊤ := by
    rw [← tsum_prod' (f := fun p : {n : ℕ // M ≤ n} × {k : ℕ // 1 ≤ k} ↦
      (ENNReal.ofReal (Real.sqrt ((h (p.1.1 + p.2.1) - h p.1.1 : ℤ) : ℝ)))⁻¹)]
    exact (summable_inv_iff_tsum_ennreal_inv_lt_top fun p ↦ Real.sqrt_pos.mpr
      (by exact_mod_cast lt_of_lt_of_le zero_lt_one (hdiff_pos p.1.1 p.1.2 p.2.1 p.2.2))).mp hsum
  exact ⟨hsum_v, hlt_d, M, hM, hpos, fun n hn k hk ↦ by have := hdiff_pos n hn k hk; omega,
    habs_eq.symm ▸ hsum, hsum_v⟩

/-- Exact equivalence for positive-valued sequences `h : ℕ → ℕ` on `{n : ℕ // 1 ≤ n}`:
`HasSqrtDiffSummability (fun n ↦ (h n : ℤ))` holds if and only if `1 / √(h n)` is summable over all
`n ≥ 1` and there exists `N ≥ 1` above which all forward differences are nonzero and
`1 / √|h(n + k) - h(n)|` is summable. -/
theorem hasSqrtDiffSummability_natCast_iff {h : ℕ → ℕ} (hpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ h n) :
    HasSqrtDiffSummability (fun n ↦ (h n : ℤ)) ↔
      (∃ N : ℕ, 1 ≤ N ∧ (∀ n ≥ N, ∀ k ≥ 1, h (n + k) ≠ h n) ∧
        Summable (fun p : {n : ℕ // N ≤ n} × {k : ℕ // 1 ≤ k} ↦
          (1 : ℝ) / Real.sqrt |(h (p.1.1 + p.2.1) : ℝ) - (h p.1.1 : ℝ)|)) ∧
      Summable (fun n : {n : ℕ // 1 ≤ n} ↦ (1 : ℝ) / Real.sqrt (h n.1 : ℝ)) := by
  let u : ℕ → ℝ := fun m ↦ (1 : ℝ) / Real.sqrt (h m : ℝ)
  refine ⟨?_, ?_⟩
  · rintro ⟨N, hN1, _, hne, hsum_d, hsum_v⟩
    have hv' : Summable (fun n : {n : ℕ // N ≤ n} ↦ u n.1) := by
      simpa only [u, Int.cast_natCast] using hsum_v
    exact ⟨⟨N, hN1, fun n hn k hk heq ↦ hne n hn k hk (congrArg Nat.cast heq),
      by simpa only [Int.cast_natCast] using hsum_d⟩,
      (summable_subtype_ge_iff u 1).mpr ((summable_subtype_ge_iff u N).mp hv')⟩
  · rintro ⟨⟨N, hN1, hne, hsum_d⟩, hsum_1⟩
    have hv' := (summable_subtype_ge_iff u N).mpr ((summable_subtype_ge_iff u 1).mp hsum_1)
    exact ⟨N, hN1, fun n hn ↦ Int.ofNat_le.mpr (hpos n (hN1.trans hn)),
      fun n hn k hk heq ↦ hne n hn k hk (Int.ofNat.inj heq),
      by simpa only [Int.cast_natCast] using hsum_d,
      by simpa only [u, Int.cast_natCast] using hv'⟩

end SummabilityPredicate

section PolynomialAndRpow

private lemma pow_diff_ge_quintic {t : ℕ} (ht : 5 ≤ t) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    y ^ 5 - x ^ 5 ≤ y ^ t - x ^ t := by
  have hyt : 1 ≤ y ^ (t - 5) := one_le_pow₀ (hx.trans hxy)
  have hxt : x ^ (t - 5) ≤ y ^ (t - 5) := pow_le_pow_left₀ (by linarith) hxy (t - 5)
  have hx5 : 0 ≤ x ^ 5 := by positivity
  have hy5 : 0 ≤ y ^ 5 - x ^ 5 := sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) hxy 5)
  have h1 : y ^ (t - 5) * y ^ 5 = y ^ t := by rw [← pow_add, Nat.sub_add_cancel ht]
  have h2 : x ^ 5 * x ^ (t - 5) = x ^ t := by rw [← pow_add, add_comm, Nat.sub_add_cancel ht]
  nlinarith [mul_sub (y ^ (t - 5)) (y ^ 5) (x ^ 5), mul_sub (x ^ 5) (y ^ (t - 5)) (x ^ (t - 5))]

private lemma lower_pow_diff_mul_le {t j : ℕ} (hjt : j < t) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    x * (y ^ j - x ^ j) ≤ y ^ t - x ^ t := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) hxy t)]
  · have h1 : x ≤ y ^ (t - j) := hxy.trans (le_self_pow₀ (hx.trans hxy) (by omega))
    have h2 : 0 ≤ y ^ j - x ^ j := sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) hxy j)
    have h3 : x ^ t ≤ y ^ (t - j) * x ^ j := by
      rw [show x ^ t = x ^ (t - j) * x ^ j by rw [← pow_add, Nat.sub_add_cancel hjt.le]]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hxy (t - j)) (by positivity)
    have h5 : y ^ (t - j) * y ^ j = y ^ t := by rw [← pow_add, Nat.sub_add_cancel hjt.le]
    nlinarith

private lemma summable_prod_inv_rpow {p : ℝ} (hp : 1 < p) {M : ℕ} :
    Summable (fun nk : {n : ℕ // M ≤ n} × {k : ℕ // 1 ≤ k} ↦
      ((nk.1.1 : ℝ) ^ p)⁻¹ * ((nk.2.1 : ℝ) ^ p)⁻¹) := by
  have hb : Summable (fun m : ℕ ↦ ((m : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
  exact (hb.comp_injective Subtype.val_injective).mul_of_nonneg
    (hb.comp_injective Subtype.val_injective)
    (fun x ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg x.1) p))
    (fun x ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg x.1) p))

private lemma poly_eval_diff_quintic_lb {p : Polynomial ℤ} (hlead : 0 < p.leadingCoeff)
    (hdeg : 5 ≤ p.natDegree) :
    let C : ℕ := ∑ j ∈ Finset.range p.natDegree, (p.coeff j).natAbs
    let M₁ : ℕ := 2 * C + 2
    1 ≤ p.eval (M₁ : ℤ) ∧ ∀ n ≥ M₁, ∀ k ≥ 1,
      ((1 : ℝ) / 2) * (((n + k : ℕ) : ℝ) ^ 5 - (n : ℝ) ^ 5) ≤
        ((p.eval (((n + k : ℕ) : ℤ)) - p.eval (n : ℤ) : ℤ) : ℝ) := by
  intro C M₁
  let t : ℕ := p.natDegree
  have hM₁ : 1 ≤ M₁ := by omega
  have hct : (1 : ℝ) ≤ (p.leadingCoeff : ℝ) := by exact_mod_cast hlead
  have heval : ∀ z : ℤ, ((p.eval z : ℤ) : ℝ) = (p.leadingCoeff : ℝ) * (z : ℝ) ^ t +
      ∑ j ∈ Finset.range t, (p.coeff j : ℝ) * (z : ℝ) ^ j := fun z ↦ by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree, add_comm]
    simp only [t, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_sum]
  have habs_coeff : ∀ j : ℕ, -((p.coeff j).natAbs : ℝ) ≤ (p.coeff j : ℝ) := fun j ↦ by
    have : |(p.coeff j : ℝ)| = ((p.coeff j).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    linarith [neg_abs_le (p.coeff j : ℝ)]
  refine ⟨?_, fun n hn k _ ↦ ?_⟩
  · have hlow : -(C : ℝ) * (M₁ : ℝ) ^ (t - 1) ≤
        ∑ j ∈ Finset.range t, (p.coeff j : ℝ) * (M₁ : ℝ) ^ j := by
      have hterm : ∀ j ∈ Finset.range t,
          -((p.coeff j).natAbs : ℝ) * (M₁ : ℝ) ^ (t - 1) ≤ (p.coeff j : ℝ) * (M₁ : ℝ) ^ j :=
        fun j hj ↦ by
          have hpow : (M₁ : ℝ) ^ j ≤ (M₁ : ℝ) ^ (t - 1) :=
            pow_le_pow_right₀ (by exact_mod_cast hM₁) (by have := Finset.mem_range.mp hj; omega)
          have h2 := mul_le_mul_of_nonneg_right (habs_coeff j) (by positivity : 0 ≤ (M₁ : ℝ) ^ j)
          nlinarith
      simpa only [C, t, Nat.cast_sum, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul] using
        Finset.sum_le_sum hterm
    have hreal : (1 : ℝ) ≤ ((p.eval (M₁ : ℤ) : ℤ) : ℝ) := by
      rw [heval (M₁ : ℤ), Int.cast_natCast]
      have hpow_t : (M₁ : ℝ) ^ t = (M₁ : ℝ) * (M₁ : ℝ) ^ (t - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ t)]
      have hMC : (C : ℝ) + 1 ≤ (M₁ : ℝ) := by dsimp [M₁]; push_cast; linarith
      have hpow1 : (1 : ℝ) ≤ (M₁ : ℝ) ^ (t - 1) := one_le_pow₀ (by exact_mod_cast hM₁)
      have hlead_mul : (M₁ : ℝ) * (M₁ : ℝ) ^ (t - 1) ≤
          (p.leadingCoeff : ℝ) * ((M₁ : ℝ) * (M₁ : ℝ) ^ (t - 1)) :=
        le_mul_of_one_le_left (by positivity) hct
      rw [hpow_t]; nlinarith
    exact_mod_cast hreal
  · have hx1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hM₁.trans hn)
    have hxy : (n : ℝ) ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n k
    have hx_gt : 2 * (C : ℝ) ≤ (n : ℝ) := by
      have : 2 * C ≤ n := by dsimp [M₁] at hn; omega
      exact_mod_cast this
    have hrem : -(C : ℝ) * (((n + k : ℕ) : ℝ) ^ t - (n : ℝ) ^ t) ≤
        (n : ℝ) * ∑ j ∈ Finset.range t,
          (p.coeff j : ℝ) * (((n + k : ℕ) : ℝ) ^ j - (n : ℝ) ^ j) := by
      rw [Finset.mul_sum]
      have hterm : ∀ j ∈ Finset.range t,
          -((p.coeff j).natAbs : ℝ) * (((n + k : ℕ) : ℝ) ^ t - (n : ℝ) ^ t) ≤
            (n : ℝ) * ((p.coeff j : ℝ) * (((n + k : ℕ) : ℝ) ^ j - (n : ℝ) ^ j)) := fun j hj ↦ by
        have hbd := lower_pow_diff_mul_le (Finset.mem_range.mp hj) hx1 hxy
        have hnn : 0 ≤ ((n + k : ℕ) : ℝ) ^ j - (n : ℝ) ^ j :=
          sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) hxy j)
        have h2 := mul_le_mul_of_nonneg_right (habs_coeff j)
          (mul_nonneg (Nat.cast_nonneg n) hnn)
        nlinarith
      simpa only [C, t, Nat.cast_sum, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul] using
        Finset.sum_le_sum hterm
    have hdiff_eq : ((p.eval (((n + k : ℕ) : ℤ)) - p.eval (n : ℤ) : ℤ) : ℝ) =
        (p.leadingCoeff : ℝ) * (((n + k : ℕ) : ℝ) ^ t - (n : ℝ) ^ t) +
          ∑ j ∈ Finset.range t, (p.coeff j : ℝ) * (((n + k : ℕ) : ℝ) ^ j - (n : ℝ) ^ j) := by
      rw [Int.cast_sub, heval, heval]; simp only [Int.cast_natCast]
      have hsum_eq : (∑ j ∈ Finset.range t, (p.coeff j : ℝ) * ((n + k : ℕ) : ℝ) ^ j) -
          (∑ j ∈ Finset.range t, (p.coeff j : ℝ) * (n : ℝ) ^ j) =
          ∑ j ∈ Finset.range t, (p.coeff j : ℝ) * (((n + k : ℕ) : ℝ) ^ j - (n : ℝ) ^ j) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have hyt_nn : 0 ≤ ((n + k : ℕ) : ℝ) ^ t - (n : ℝ) ^ t :=
      sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) hxy t)
    have hlead_mul := le_mul_of_one_le_left hyt_nn hct
    have hstep1 : ((1 : ℝ) / 2) * (((n + k : ℕ) : ℝ) ^ t - (n : ℝ) ^ t) ≤
        ((p.eval (((n + k : ℕ) : ℤ)) - p.eval (n : ℤ) : ℤ) : ℝ) := by rw [hdiff_eq]; nlinarith
    exact (mul_le_mul_of_nonneg_left (pow_diff_ge_quintic hdeg hx1 hxy)
      (by positivity)).trans hstep1

/-- For every integer polynomial `p : Polynomial ℤ` with positive leading coefficient and degree at
least `5`, there exists `M₁ ≥ 1` above which `n ↦ p.eval (n : ℤ)` is positive and strictly
increasing, and both `∑_{n ≥ M₁, k ≥ 1} 1 / √(p(n + k) - p(n))` (along with its `ℝ≥0∞` iterated
series) and `∑_{n ≥ M₁} 1 / √(p(n))` converge. -/
theorem exists_strictMonoOn_and_summable_inv_sqrt_poly_diff {p : Polynomial ℤ}
    (hlead : 0 < p.leadingCoeff) (hdeg : 5 ≤ p.natDegree) :
    ∃ M₁ : ℕ, 1 ≤ M₁ ∧
      StrictMonoOn (fun n : ℕ ↦ p.eval (n : ℤ)) (Set.Ici M₁) ∧
      (∀ n : ℕ, M₁ ≤ n → 1 ≤ p.eval (n : ℤ)) ∧
      (∀ n : ℕ, M₁ ≤ n → ∀ k : ℕ, 1 ≤ k → 1 ≤ p.eval (((n + k : ℕ) : ℤ)) - p.eval (n : ℤ)) ∧
      Summable (fun nk : {n : ℕ // M₁ ≤ n} × {k : ℕ // 1 ≤ k} ↦
        (1 : ℝ) / Real.sqrt ((p.eval (((nk.1.1 + nk.2.1 : ℕ) : ℤ)) -
          p.eval (nk.1.1 : ℤ) : ℤ) : ℝ)) ∧
      (∑' n : {n : ℕ // M₁ ≤ n}, ∑' k : {k : ℕ // 1 ≤ k},
        (ENNReal.ofReal (Real.sqrt ((p.eval (((n.1 + k.1 : ℕ) : ℤ)) -
          p.eval (n.1 : ℤ) : ℤ) : ℝ)))⁻¹) < ⊤ ∧
      Summable (fun n : {n : ℕ // M₁ ≤ n} ↦ (1 : ℝ) / Real.sqrt ((p.eval (n.1 : ℤ) : ℤ) : ℝ)) := by
  let M₁ : ℕ := 2 * (∑ j ∈ Finset.range p.natDegree, (p.coeff j).natAbs) + 2
  have hM₁ : 1 ≤ M₁ := by omega
  obtain ⟨hM₁_pos, hdiff_lb⟩ := poly_eval_diff_quintic_lb hlead hdeg
  have h5_ge : ∀ {n k : ℕ}, 1 ≤ n → 1 ≤ k → (5 : ℝ) ≤ ((n + k : ℕ) : ℝ) ^ 5 - (n : ℝ) ^ 5 :=
    fun {n k} hn hk ↦ by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hr : ((n + k : ℕ) : ℝ) ^ 5 - (n : ℝ) ^ 5 - 5 * (n : ℝ) ^ 4 * (k : ℝ) =
          10 * (n : ℝ) ^ 3 * (k : ℝ) ^ 2 + 10 * (n : ℝ) ^ 2 * (k : ℝ) ^ 3 +
            5 * (n : ℝ) * (k : ℝ) ^ 4 + (k : ℝ) ^ 5 := by push_cast; ring
      have hnn : 0 ≤ 10 * (n : ℝ) ^ 3 * (k : ℝ) ^ 2 + 10 * (n : ℝ) ^ 2 * (k : ℝ) ^ 3 +
          5 * (n : ℝ) * (k : ℝ) ^ 4 + (k : ℝ) ^ 5 := by positivity
      have hn4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn1
      nlinarith
  have hdiff_pos : ∀ n : ℕ, M₁ ≤ n → ∀ k : ℕ, 1 ≤ k →
      1 ≤ p.eval (((n + k : ℕ) : ℤ)) - p.eval (n : ℤ) := fun n hn k hk ↦ by
    have hlb := le_trans (mul_le_mul_of_nonneg_left (h5_ge (hM₁.trans hn) hk) (by positivity))
      (hdiff_lb n hn k hk)
    have h1 : (1 : ℝ) ≤ ((p.eval (((n + k : ℕ) : ℤ)) - p.eval (n : ℤ) : ℤ) : ℝ) := by linarith
    exact_mod_cast h1
  have hmono : StrictMonoOn (fun n : ℕ ↦ p.eval (n : ℤ)) (Set.Ici M₁) := fun a ha b _ hab ↦ by
    have hd := hdiff_pos a (Set.mem_Ici.mp ha) (b - a) (by omega)
    rw [Nat.add_sub_of_le hab.le] at hd; dsimp only; omega
  have hsum_d : Summable (fun nk : {n : ℕ // M₁ ≤ n} × {k : ℕ // 1 ≤ k} ↦
      (1 : ℝ) / Real.sqrt ((p.eval (((nk.1.1 + nk.2.1 : ℕ) : ℤ)) -
        p.eval (nk.1.1 : ℤ) : ℤ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun nk ↦ ?_)
      ((summable_prod_inv_rpow (M := M₁) (by norm_num : (1 : ℝ) < 5 / 4)).mul_left (Real.sqrt 2))
    have hn_pos : (0 : ℝ) < (nk.1.1 : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (hM₁.trans nk.1.2)
    have hk_pos : (0 : ℝ) < (nk.2.1 : ℝ) := by exact_mod_cast nk.2.2
    let n : ℝ := (nk.1.1 : ℝ); let k : ℝ := (nk.2.1 : ℝ)
    let D : ℝ := ((nk.1.1 + nk.2.1 : ℕ) : ℝ) ^ 5 - n ^ 5
    have hD_ge : 5 * n ^ 4 * k + 5 * n * k ^ 4 ≤ D := by
      have hr : D - (5 * n ^ 4 * k + 5 * n * k ^ 4) =
          10 * n ^ 3 * k ^ 2 + 10 * n ^ 2 * k ^ 3 + k ^ 5 := by dsimp [D, n, k]; push_cast; ring
      have hnn : 0 ≤ 10 * n ^ 3 * k ^ 2 + 10 * n ^ 2 * k ^ 3 + k ^ 5 := by positivity
      linarith
    have h5_sq : (n * k) ^ (5 / 2 : ℝ) ≤ D := by
      have hid : (5 * n ^ 4 * k + 5 * n * k ^ 4) ^ 2 =
          25 * (n ^ 4 * k - n * k ^ 4) ^ 2 + 100 * (n * k) ^ 5 := by ring
      have hrp : ((n * k) ^ (5 / 2 : ℝ)) ^ 2 = (n * k) ^ 5 := by
        rw [← Real.rpow_natCast ((n * k) ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity),
          show (5 / 2 : ℝ) * (2 : ℕ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
      have hpos5 : 0 ≤ 5 * n ^ 4 * k + 5 * n * k ^ 4 := by positivity
      have hsq : ((n * k) ^ (5 / 2 : ℝ)) ^ 2 ≤ D ^ 2 := by
        nlinarith [sq_nonneg (n ^ 4 * k - n * k ^ 4), (by positivity : 0 ≤ (n * k) ^ 5)]
      nlinarith [Real.rpow_nonneg (mul_nonneg hn_pos.le hk_pos.le) (5 / 2 : ℝ)]
    have hsqrt_lb : (n ^ (5 / 4 : ℝ) * k ^ (5 / 4 : ℝ)) / Real.sqrt 2 ≤
        Real.sqrt ((p.eval (((nk.1.1 + nk.2.1 : ℕ) : ℤ)) - p.eval (nk.1.1 : ℤ) : ℤ) : ℝ) := by
      have hlb := le_trans (mul_le_mul_of_nonneg_left h5_sq (by positivity))
        (hdiff_lb nk.1.1 nk.1.2 nk.2.1 nk.2.2)
      have hprod : Real.sqrt (((1 : ℝ) / 2) * (n * k) ^ (5 / 2 : ℝ)) =
          (n ^ (5 / 4 : ℝ) * k ^ (5 / 4 : ℝ)) / Real.sqrt 2 := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
          Real.sqrt_eq_rpow ((n * k) ^ (5 / 2 : ℝ)), ← Real.rpow_mul (by positivity),
          show (5 / 2 : ℝ) * (1 / 2) = 5 / 4 by norm_num, Real.mul_rpow hn_pos.le hk_pos.le]; ring
      exact hprod ▸ Real.sqrt_le_sqrt hlb
    have hpos_lhs : 0 < (n ^ (5 / 4 : ℝ) * k ^ (5 / 4 : ℝ)) / Real.sqrt 2 := by positivity
    exact (one_div_le_one_div_of_le hpos_lhs hsqrt_lb).trans_eq
      (by dsimp [n, k]; field_simp [hpos_lhs.ne'])
  obtain ⟨hsum_v, hlt_d, _⟩ := hasSqrtDiffSummability_of_strictMonoOn
    (h := fun n : ℕ ↦ p.eval (n : ℤ)) hM₁ hM₁_pos hmono hsum_d
  exact ⟨M₁, hM₁, hmono, fun n hn ↦ (eq_or_lt_of_le hn).elim (fun hEq ↦ hEq ▸ hM₁_pos)
    fun hlt ↦ hM₁_pos.trans (hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hn) hlt).le,
    hdiff_pos, hsum_d, hlt_d, hsum_v⟩

/-- Every integer polynomial `p : Polynomial ℤ` with positive leading coefficient and degree at
least `5` satisfies `HasSqrtDiffSummability (fun n ↦ p.eval (n : ℤ))`. -/
theorem hasSqrtDiffSummability_poly {p : Polynomial ℤ} (hlead : 0 < p.leadingCoeff)
    (hdeg : 5 ≤ p.natDegree) : HasSqrtDiffSummability (fun n : ℕ ↦ p.eval (n : ℤ)) := by
  obtain ⟨M₁, hM₁, hmono, hpos, _, hsum_d, _, _⟩ :=
    exists_strictMonoOn_and_summable_inv_sqrt_poly_diff hlead hdeg
  exact (hasSqrtDiffSummability_of_strictMonoOn hM₁ (hpos M₁ le_rfl) hmono hsum_d).2.2

private lemma floor_rpow_diff_lb {a : ℝ} (ha : 4 < a) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ((1 : ℝ) / 2) * (((n + k : ℕ) : ℝ) ^ (a - 4) * (((n + k : ℕ) : ℝ) ^ 4 - (n : ℝ) ^ 4)) ≤
      ((⌊((n + k : ℕ) : ℝ) ^ a⌋ - ⌊(n : ℝ) ^ a⌋ : ℤ) : ℝ) ∧
    1 ≤ ⌊((n + k : ℕ) : ℝ) ^ a⌋ - ⌊(n : ℝ) ^ a⌋ := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let x : ℝ := (n : ℝ); let y : ℝ := ((n + k : ℕ) : ℝ)
  have hy_eq : y = x + (k : ℝ) := by dsimp [x, y]; push_cast; rfl
  have heps1 : 1 ≤ y ^ (a - 4) := Real.one_le_rpow (by linarith) (by linarith)
  have hna_le : x ^ a ≤ y ^ (a - 4) * x ^ 4 := by
    rw [show x ^ a = x ^ (a - 4) * x ^ 4 by
      rw [← Real.rpow_natCast x 4, ← Real.rpow_add (by linarith)]; congr 1; ring]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)) (by positivity)
  have hma_eq : y ^ a = y ^ (a - 4) * y ^ 4 := by
    rw [← Real.rpow_natCast y 4, ← Real.rpow_add (by linarith)]; congr 1; ring
  have h4_ge6 : 6 ≤ y ^ 4 - x ^ 4 := by
    rw [hy_eq]
    have hr : (x + (k : ℝ)) ^ 4 - x ^ 4 - 6 * x ^ 2 * (k : ℝ) ^ 2 =
        4 * x ^ 3 * (k : ℝ) + 4 * x * (k : ℝ) ^ 3 + (k : ℝ) ^ 4 := by ring
    have hnn : 0 ≤ 4 * x ^ 3 * (k : ℝ) + 4 * x * (k : ℝ) ^ 3 + (k : ℝ) ^ 4 := by positivity
    have hx2 : 1 ≤ x ^ 2 := by nlinarith
    have hk2 : 1 ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hfl1 := Int.sub_one_lt_floor (y ^ a)
  have hfl2 := Int.floor_le (x ^ a)
  have hlb : ((1 : ℝ) / 2) * (y ^ (a - 4) * (y ^ 4 - x ^ 4)) ≤
      ((⌊y ^ a⌋ - ⌊x ^ a⌋ : ℤ) : ℝ) := by
    rw [Int.cast_sub]; nlinarith [hma_eq]
  exact ⟨hlb, by exact_mod_cast (show (1 : ℝ) ≤ ((⌊y ^ a⌋ - ⌊x ^ a⌋ : ℤ) : ℝ) by nlinarith)⟩

/-- For every real exponent `a > 4`, the floor sequence `n ↦ ⌊(n : ℝ) ^ a⌋` is strictly increasing
on `[1, ∞)`. -/
theorem strictMonoOn_floor_rpow {a : ℝ} (ha : 4 < a) :
    StrictMonoOn (fun n : ℕ ↦ ⌊(n : ℝ) ^ a⌋) (Set.Ici 1) := by
  intro n hn m _ hnm
  have hd := (floor_rpow_diff_lb ha (Set.mem_Ici.mp hn) (by omega : 1 ≤ m - n)).2
  rw [Nat.add_sub_of_le hnm.le] at hd; dsimp only; omega

/-- For every real exponent `a > 4`, the floor sequence `n ↦ ⌊(n : ℝ) ^ a⌋` satisfies `1 ≤ ⌊n^a⌋`
and `1 ≤ ⌊(n + k)^a⌋ - ⌊n^a⌋` for all `n ≥ 1` and `k ≥ 1`, and both
`∑_{n ≥ 1, k ≥ 1} 1 / √(⌊(n + k)^a⌋ - ⌊n^a⌋)` (along with its `ℝ≥0∞` iterated series) and
`∑_{n ≥ 1} 1 / √⌊n^a⌋` converge. -/
theorem summable_inv_sqrt_floor_rpow_diff {a : ℝ} (ha : 4 < a) :
    (∀ n : ℕ, 1 ≤ n → 1 ≤ ⌊(n : ℝ) ^ a⌋) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k → 1 ≤ ⌊((n + k : ℕ) : ℝ) ^ a⌋ - ⌊(n : ℝ) ^ a⌋) ∧
      Summable (fun nk : {n : ℕ // 1 ≤ n} × {k : ℕ // 1 ≤ k} ↦
        (1 : ℝ) / Real.sqrt ((⌊((nk.1.1 + nk.2.1 : ℕ) : ℝ) ^ a⌋ -
          ⌊(nk.1.1 : ℝ) ^ a⌋ : ℤ) : ℝ)) ∧
      (∑' n : {n : ℕ // 1 ≤ n}, ∑' k : {k : ℕ // 1 ≤ k},
        (ENNReal.ofReal (Real.sqrt ((⌊((n.1 + k.1 : ℕ) : ℝ) ^ a⌋ -
          ⌊(n.1 : ℝ) ^ a⌋ : ℤ) : ℝ)))⁻¹) < ⊤ ∧
      Summable (fun n : {n : ℕ // 1 ≤ n} ↦ (1 : ℝ) / Real.sqrt (⌊(n.1 : ℝ) ^ a⌋ : ℝ)) := by
  have hmono := strictMonoOn_floor_rpow ha
  have hpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ ⌊(n : ℝ) ^ a⌋ := fun n hn ↦
    Int.le_floor.mpr (by simpa using Real.one_le_rpow (by exact_mod_cast hn) (by linarith))
  let p : ℝ := 1 + (a - 4) / 4
  have hp : 1 < p := by dsimp [p]; linarith
  have hsum_d : Summable (fun nk : {n : ℕ // 1 ≤ n} × {k : ℕ // 1 ≤ k} ↦
      (1 : ℝ) / Real.sqrt ((⌊((nk.1.1 + nk.2.1 : ℕ) : ℝ) ^ a⌋ -
        ⌊(nk.1.1 : ℝ) ^ a⌋ : ℤ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun nk ↦ ?_)
      (summable_prod_inv_rpow (M := 1) hp)
    have hn1 : (1 : ℝ) ≤ (nk.1.1 : ℝ) := by exact_mod_cast nk.1.2
    have hk1 : (1 : ℝ) ≤ (nk.2.1 : ℝ) := by exact_mod_cast nk.2.2
    let n : ℝ := (nk.1.1 : ℝ); let k : ℝ := (nk.2.1 : ℝ)
    let y : ℝ := ((nk.1.1 + nk.2.1 : ℕ) : ℝ)
    have hy_eq : y = n + k := by dsimp [y, n, k]; push_cast; rfl
    have h4_lb2 : 2 * n ^ 2 * k ^ 2 ≤ y ^ 4 - n ^ 4 := by
      rw [hy_eq]
      have hr : (n + k) ^ 4 - n ^ 4 - 2 * n ^ 2 * k ^ 2 =
          4 * n ^ 3 * k + 4 * n ^ 2 * k ^ 2 + 4 * n * k ^ 3 + k ^ 4 := by ring
      have hnn : 0 ≤ 4 * n ^ 3 * k + 4 * n ^ 2 * k ^ 2 + 4 * n * k ^ 3 + k ^ 4 := by positivity
      linarith
    have hnk_ge : (n * k) ^ (1 / 2 : ℝ) ≤ y := by
      rw [hy_eq, ← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt (n * k) ^ 2 ≤ (n + k) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg (n - k)]
      nlinarith [Real.sqrt_nonneg (n * k)]
    have heps_lb : n ^ ((a - 4) / 2) * k ^ ((a - 4) / 2) ≤ y ^ (a - 4) := by
      calc n ^ ((a - 4) / 2) * k ^ ((a - 4) / 2)
          = (n * k) ^ ((a - 4) / 2) := (Real.mul_rpow (by positivity) (by positivity)).symm
        _ = ((n * k) ^ (1 / 2 : ℝ)) ^ (a - 4) := by
            rw [← Real.rpow_mul (by positivity)]; congr 1; ring
        _ ≤ y ^ (a - 4) := Real.rpow_le_rpow (by positivity) hnk_ge (by linarith)
    have hp2 : ∀ {u : ℝ}, 0 < u → (u ^ p) ^ 2 = u ^ ((a - 4) / 2) * u ^ 2 := fun {u} hu ↦ by
      rw [← Real.rpow_natCast (u ^ p) 2, ← Real.rpow_mul hu.le, ← Real.rpow_natCast u 2,
        ← Real.rpow_add hu]; congr 1; dsimp [p]; ring
    have hprod_lb : (n ^ p * k ^ p) ^ 2 ≤
        ((⌊((nk.1.1 + nk.2.1 : ℕ) : ℝ) ^ a⌋ - ⌊n ^ a⌋ : ℤ) : ℝ) := by
      rw [show (n ^ p * k ^ p) ^ 2 = ((1 : ℝ) / 2) *
          ((n ^ ((a - 4) / 2) * k ^ ((a - 4) / 2)) * (2 * n ^ 2 * k ^ 2)) by
        rw [mul_pow, hp2 (by linarith), hp2 (by linarith)]; ring]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul heps_lb h4_lb2 (by positivity) (by positivity)) (by positivity)).trans
        (floor_rpow_diff_lb ha nk.1.2 nk.2.2).1
    have hsqrt_lb : n ^ p * k ^ p ≤
        Real.sqrt ((⌊((nk.1.1 + nk.2.1 : ℕ) : ℝ) ^ a⌋ - ⌊n ^ a⌋ : ℤ) : ℝ) := by
      simpa only [Real.sqrt_sq (by positivity : 0 ≤ n ^ p * k ^ p)] using
        Real.sqrt_le_sqrt hprod_lb
    exact (one_div_le_one_div_of_le (by positivity) hsqrt_lb).trans_eq (by rw [one_div, mul_inv])
  obtain ⟨hsum_v, hlt_d, _⟩ := hasSqrtDiffSummability_of_strictMonoOn
    (h := fun n : ℕ ↦ ⌊(n : ℝ) ^ a⌋) le_rfl (hpos 1 le_rfl) hmono hsum_d
  exact ⟨hpos, fun n hn k hk ↦ (floor_rpow_diff_lb ha hn hk).2, hsum_d, hlt_d, hsum_v⟩

/-- For every real exponent `a > 4`, `HasSqrtDiffSummability (fun n ↦ ⌊(n : ℝ) ^ a⌋)` holds. -/
theorem hasSqrtDiffSummability_floor_rpow {a : ℝ} (ha : 4 < a) :
    HasSqrtDiffSummability (fun n : ℕ ↦ ⌊(n : ℝ) ^ a⌋) := by
  obtain ⟨hpos, _, hsum_d, _, _⟩ := summable_inv_sqrt_floor_rpow_diff ha
  exact (hasSqrtDiffSummability_of_strictMonoOn (h := fun n : ℕ ↦ ⌊(n : ℝ) ^ a⌋) le_rfl
    (hpos 1 le_rfl) (strictMonoOn_floor_rpow ha) hsum_d).2.2

end PolynomialAndRpow

section OscillatingQuintic

/-- Oscillating quintic integer sequence `h(n) = (n / 2)^5 + (-1)^(n + 1)`, which is positive and
strictly increasing for `n ≥ 3` and grows faster than `n^(4 + ε)` for all `ε ∈ (0, 1)`, yet has
infinitely many adjacent steps of size `2`. -/
def oscQuinticSeq (n : ℕ) : ℤ := ((n / 2 : ℕ) : ℤ) ^ 5 + (-1 : ℤ) ^ (n + 1)

lemma oscQuinticSeq_def (n : ℕ) :
    oscQuinticSeq n = ((n / 2 : ℕ) : ℤ) ^ 5 + (-1 : ℤ) ^ (n + 1) := rfl

private lemma oscQuinticSeq_two_mul (m : ℕ) : oscQuinticSeq (2 * m) = (m : ℤ) ^ 5 - 1 := by
  rw [oscQuinticSeq_def, Nat.mul_div_right m two_pos, pow_add, Even.neg_one_pow ⟨m, by ring⟩]
  norm_num; ring

private lemma oscQuinticSeq_two_mul_add_one (m : ℕ) :
    oscQuinticSeq (2 * m + 1) = (m : ℤ) ^ 5 + 1 := by
  rw [oscQuinticSeq_def, show (2 * m + 1) / 2 = m by omega,
    show 2 * m + 1 + 1 = 2 * (m + 1) by ring, Even.neg_one_pow ⟨m + 1, by ring⟩]

/-- At every odd-to-even pair `(2m, 2m + 1)`, `oscQuinticSeq` has constant step `2`. -/
theorem oscQuinticSeq_two_mul_add_one_sub (m : ℕ) :
    oscQuinticSeq (2 * m + 1) - oscQuinticSeq (2 * m) = 2 := by
  rw [oscQuinticSeq_two_mul_add_one, oscQuinticSeq_two_mul]; ring

private lemma oscQuinticSeq_lt_succ {n : ℕ} (hn : 3 ≤ n) :
    oscQuinticSeq n < oscQuinticSeq (n + 1) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have := oscQuinticSeq_two_mul_add_one_sub m; omega
  · have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast (by omega : 1 ≤ m)
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, oscQuinticSeq_two_mul,
      oscQuinticSeq_two_mul_add_one]
    have hr : ((m + 1 : ℕ) : ℤ) ^ 5 - (m : ℤ) ^ 5 - 5 * (m : ℤ) ^ 4 =
        10 * (m : ℤ) ^ 3 + 10 * (m : ℤ) ^ 2 + 5 * (m : ℤ) + 1 := by push_cast; ring
    have hnn : (0 : ℤ) ≤ 10 * (m : ℤ) ^ 3 + 10 * (m : ℤ) ^ 2 + 5 * (m : ℤ) + 1 := by positivity
    have hm4 : (1 : ℤ) ≤ (m : ℤ) ^ 4 := one_le_pow₀ hm1
    omega

/-- `oscQuinticSeq` is strictly increasing on `[3, ∞)`. -/
theorem strictMonoOn_oscQuinticSeq : StrictMonoOn oscQuinticSeq (Set.Ici 3) := by
  intro a ha b _ hab
  have hstep : ∀ k : ℕ, 1 ≤ k → oscQuinticSeq a < oscQuinticSeq (a + k) := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => exact oscQuinticSeq_lt_succ (Set.mem_Ici.mp ha)
    | succ k _ ih => exact ih.trans (oscQuinticSeq_lt_succ (by have := Set.mem_Ici.mp ha; omega))
  simpa only [Nat.add_sub_of_le hab.le] using hstep (b - a) (by omega)

/-- For every `n ≥ 3`, `1 ≤ oscQuinticSeq n`. -/
theorem one_le_oscQuinticSeq {n : ℕ} (hn : 3 ≤ n) : 1 ≤ oscQuinticSeq n := by
  have h3 : oscQuinticSeq 3 = 2 := by decide
  rcases eq_or_lt_of_le hn with rfl | hlt
  · omega
  · have := strictMonoOn_oscQuinticSeq (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hn) hlt; omega

/-- For every `ε ∈ (0, 1)`, `oscQuinticSeq n / n ^ (4 + ε) → +∞` as `n → ∞`. -/
theorem tendsto_oscQuinticSeq_div_rpow_atTop {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (oscQuinticSeq n : ℝ) / (n : ℝ) ^ (4 + ε)) atTop atTop := by
  rcases hε with ⟨hε0, hε1⟩
  have hbase : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / 486) * (n : ℝ) ^ (1 - ε)) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith : 0 < 1 - ε)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hbase
  filter_upwards [eventually_ge_atTop 6] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdiv_ge : ((n : ℝ) / 3) ≤ ((n / 2 : ℕ) : ℝ) := by
    have : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * (n / 2))
    linarith
  have hd2 : (3 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n / 2)
  have hpow5_ge : (2 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) ^ 5 := by
    have : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    nlinarith
  have hneg1 : (-1 : ℝ) ≤ (-1 : ℝ) ^ (n + 1) := neg_le_of_abs_le (by simp [abs_pow])
  have hosc_lb : ((1 : ℝ) / 486) * (n : ℝ) ^ 5 ≤ (oscQuinticSeq n : ℝ) := by
    rw [oscQuinticSeq_def]; push_cast
    calc ((1 : ℝ) / 486) * (n : ℝ) ^ 5
        = ((1 : ℝ) / 2) * ((n : ℝ) / 3) ^ 5 := by ring
      _ ≤ ((1 : ℝ) / 2) * ((n / 2 : ℕ) : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv_ge 5) (by positivity)
      _ ≤ ((n / 2 : ℕ) : ℝ) ^ 5 + (-1 : ℝ) ^ (n + 1) := by linarith
  calc ((1 : ℝ) / 486) * (n : ℝ) ^ (1 - ε)
      = (((1 : ℝ) / 486) * (n : ℝ) ^ 5) / (n : ℝ) ^ (4 + ε) := by
        rw [mul_div_assoc]; congr 1
        rw [eq_div_iff (by positivity : (n : ℝ) ^ (4 + ε) ≠ 0), ← Real.rpow_add hn_pos,
          show 1 - ε + (4 + ε) = (5 : ℕ) by norm_num, Real.rpow_natCast]
    _ ≤ (oscQuinticSeq n : ℝ) / (n : ℝ) ^ (4 + ε) :=
        div_le_div_of_nonneg_right hosc_lb (by positivity)

/-- The `ℝ≥0∞` iterated reciprocal-square-root difference series of `oscQuinticSeq` over `n ≥ 3`
and `k ≥ 1` diverges to `⊤`. -/
theorem tsum_inv_sqrt_oscQuinticSeq_diff_eq_top :
    (∑' n : {n : ℕ // 3 ≤ n}, ∑' k : {k : ℕ // 1 ≤ k},
      (ENNReal.ofReal (Real.sqrt ((oscQuinticSeq (n.1 + k.1) - oscQuinticSeq n.1 : ℤ) : ℝ)))⁻¹) =
        ⊤ := by
  let f : {n : ℕ // 3 ≤ n} → ℝ≥0∞ := fun n ↦ ∑' k : {k : ℕ // 1 ≤ k},
    (ENNReal.ofReal (Real.sqrt ((oscQuinticSeq (n.1 + k.1) - oscQuinticSeq n.1 : ℤ) : ℝ)))⁻¹
  let emb : ℕ → {n : ℕ // 3 ≤ n} := fun j ↦ ⟨2 * (j + 2), by omega⟩
  have hemb_inj : Function.Injective emb := fun a b h ↦ by
    have hv : 2 * (a + 2) = 2 * (b + 2) := Subtype.mk.inj h; omega
  have hconst_le : ∀ j : ℕ, (ENNReal.ofReal (Real.sqrt 2))⁻¹ ≤ f (emb j) := fun j ↦ by
    have hk1 := le_tsum (fun k : {k : ℕ // 1 ≤ k} ↦ (ENNReal.ofReal (Real.sqrt
      ((oscQuinticSeq ((emb j).1 + k.1) - oscQuinticSeq (emb j).1 : ℤ) : ℝ)))⁻¹) ⟨1, le_rfl⟩
    have hd : oscQuinticSeq ((emb j).1 + 1) - oscQuinticSeq (emb j).1 = 2 :=
      oscQuinticSeq_two_mul_add_one_sub (j + 2)
    simpa only [f, hd, Int.cast_ofNat] using hk1
  have hne0 : (ENNReal.ofReal (Real.sqrt 2))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  exact top_unique <| (ENNReal.tsum_const_eq_top_of_ne_zero hne0).symm.trans_le <|
    (tsum_le_tsum hconst_le).trans (tsum_comp_le_tsum_of_injective hemb_inj f)

/-- `oscQuinticSeq` fails `HasSqrtDiffSummability`. -/
theorem not_hasSqrtDiffSummability_oscQuinticSeq : ¬ HasSqrtDiffSummability oscQuinticSeq := by
  rintro ⟨N, _, _, _, hsum_d, _⟩
  let emb : ℕ → {n : ℕ // N ≤ n} × {k : ℕ // 1 ≤ k} :=
    fun j ↦ (⟨2 * (j + N), by omega⟩, ⟨1, le_rfl⟩)
  have hsub := hsum_d.comp_injective (i := emb) fun a b h ↦ by
    have hv : 2 * (a + N) = 2 * (b + N) := Subtype.mk.inj (Prod.mk.inj h).1; omega
  have heq : (fun j : ℕ ↦ (1 : ℝ) / Real.sqrt
      |(oscQuinticSeq ((emb j).1.1 + (emb j).2.1) : ℝ) - (oscQuinticSeq (emb j).1.1 : ℝ)|) =
      fun _ : ℕ ↦ (1 : ℝ) / Real.sqrt 2 := by
    funext j; dsimp only [emb]
    rw [← Int.cast_sub, oscQuinticSeq_two_mul_add_one_sub (j + N)]; norm_num
  rw [Function.comp_def, heq] at hsub
  exact (by positivity : ((1 : ℝ) / Real.sqrt 2) ≠ 0)
    (tendsto_nhds_unique tendsto_const_nhds hsub.tendsto_atTop_zero)

end OscillatingQuintic

section QuarticLogarithmic

/-- Critical quartic-logarithmic integer sequence `h(n) = ⌊n^4 (log n)^s⌋`. -/
noncomputable def quarticLogSeq (s : ℝ) (n : ℕ) : ℤ :=
  ⌊(n : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ s⌋

lemma quarticLogSeq_def (s : ℝ) (n : ℕ) :
    quarticLogSeq s n = ⌊(n : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ s⌋ := rfl

private lemma inv_rpow_three_halves_le_sub {x : ℝ} (hx : 2 ≤ x) :
    (1 : ℝ) / x ^ (3 / 2 : ℝ) ≤ 2 / (x - 1) ^ (1 / 2 : ℝ) - 2 / x ^ (1 / 2 : ℝ) := by
  let H : ℝ → ℝ := fun t ↦ -2 * t ^ (-(1 / 2 : ℝ))
  have hd : ∀ t ∈ Set.Icc (x - 1) x, HasDerivAt H (t ^ (-(3 / 2 : ℝ))) t := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    refine ((Real.hasDerivAt_rpow_const (x := t) (p := -(1 / 2 : ℝ))
      (Or.inl ht_pos.ne')).const_mul (-2 : ℝ)).congr_deriv ?_
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
  obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := exists_hasDerivAt_eq_slope H (fun t ↦ t ^ (-(3 / 2 : ℝ)))
    (by linarith) (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    fun t ht ↦ hd t (Set.Ioo_subset_Icc_self ht)
  rw [show x - (x - 1) = 1 by ring, div_one] at hslope
  have hc_pos : 0 < c := by linarith
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x - 1 := by linarith
  have hmon : x ^ (-(3 / 2 : ℝ)) ≤ c ^ (-(3 / 2 : ℝ)) := by
    rw [Real.rpow_neg hx_pos.le, Real.rpow_neg hc_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos _)
      (Real.rpow_le_rpow hc_pos.le hc2.le (by norm_num))
  have hH_diff : H x - H (x - 1) = 2 / (x - 1) ^ (1 / 2 : ℝ) - 2 / x ^ (1 / 2 : ℝ) := by
    dsimp [H]; rw [Real.rpow_neg hx_pos.le, Real.rpow_neg hx1_pos.le]; ring
  rw [← hH_diff, ← hslope, one_div, ← Real.rpow_neg hx_pos.le]; exact hmon

private lemma inv_mul_log_rpow_le_sub {p x : ℝ} (hp : 1 < p) (hx : 2 ≤ x)
    (hlog : 1 ≤ Real.log (x - 1)) :
    (1 : ℝ) / (x * (Real.log x) ^ p) ≤
      1 / ((p - 1) * (Real.log (x - 1)) ^ (p - 1)) -
        1 / ((p - 1) * (Real.log x) ^ (p - 1)) := by
  let G : ℝ → ℝ := fun t ↦ (1 / (1 - p)) * (Real.log t) ^ (1 - p)
  have hd : ∀ t ∈ Set.Icc (x - 1) x, HasDerivAt G (1 / (t * (Real.log t) ^ p)) t := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_pos : 0 < Real.log t :=
      lt_of_lt_of_le zero_lt_one (hlog.trans (Real.log_le_log (by linarith) ht.1))
    refine (((Real.hasDerivAt_log ht_pos.ne').rpow_const
      (p := 1 - p) (Or.inl hlog_pos.ne')).const_mul (1 / (1 - p))).congr_deriv ?_
    have hp_ne : 1 - p ≠ 0 := by linarith
    rw [show 1 - p - 1 = -p by ring, Real.rpow_neg hlog_pos.le]
    field_simp [hp_ne, ht_pos.ne', (Real.rpow_pos_of_pos hlog_pos p).ne']
  obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := exists_hasDerivAt_eq_slope G
    (fun t ↦ 1 / (t * (Real.log t) ^ p)) (by linarith)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    fun t ht ↦ hd t (Set.Ioo_subset_Icc_self ht)
  rw [show x - (x - 1) = 1 by ring, div_one] at hslope
  have hc_pos : 0 < c := by linarith
  have hlog_c : 0 < Real.log c :=
    lt_of_lt_of_le zero_lt_one (hlog.trans (Real.log_le_log (by linarith) hc1.le))
  have hlog_x : 0 < Real.log x := hlog_c.trans_le (Real.log_le_log hc_pos hc2.le)
  have hlog_x1 : 0 < Real.log (x - 1) := lt_of_lt_of_le zero_lt_one hlog
  have hmon : 1 / (x * (Real.log x) ^ p) ≤ 1 / (c * (Real.log c) ^ p) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul hc2.le (Real.rpow_le_rpow hlog_c.le (Real.log_le_log hc_pos hc2.le) (by linarith))
        (by positivity) (by linarith))
  have hG_diff : G x - G (x - 1) =
      1 / ((p - 1) * (Real.log (x - 1)) ^ (p - 1)) -
        1 / ((p - 1) * (Real.log x) ^ (p - 1)) := by
    dsimp [G]; rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg hlog_x.le, Real.rpow_neg hlog_x1.le]
    have hp1_ne : p - 1 ≠ 0 := by linarith
    field_simp [hp1_ne, (Real.rpow_pos_of_pos hlog_x (p - 1)).ne',
      (Real.rpow_pos_of_pos hlog_x1 (p - 1)).ne']
    ring
  linarith

private lemma tsum_inv_rpow_three_halves_le {M k : ℕ} (hM : 3 ≤ M) (hk : 1 ≤ k) :
    (∑' n : {n : ℕ // M ≤ n}, (1 : ℝ) / ((n.1 + k : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ≤
      2 / Real.sqrt (k : ℝ) := by
  let g : ℕ → ℝ := fun m ↦ 2 / ((M + k - 1 + m : ℕ) : ℝ) ^ (1 / 2 : ℝ)
  have hterm : ∀ m : ℕ,
      (1 : ℝ) / ((M + m + k : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤ g m - g (m + 1) := fun m ↦ by
    have h1 := inv_rpow_three_halves_le_sub (x := ((M + m + k : ℕ) : ℝ))
      (by exact_mod_cast (by omega : 2 ≤ M + m + k))
    have hsub1 : ((M + m + k : ℕ) : ℝ) - 1 = ((M + k - 1 + m : ℕ) : ℝ) := by
      have : M + k - 1 + m + 1 = M + m + k := by omega
      push_cast [← this]; ring
    have hsub2 : ((M + m + k : ℕ) : ℝ) = ((M + k - 1 + (m + 1) : ℕ) : ℝ) := by congr 1; omega
    dsimp only [g]; rw [hsub1] at h1; rw [← hsub2]; exact h1
  have hpart : ∀ N : ℕ, ∑ m ∈ Finset.range N,
      ((1 : ℝ) / ((M + m + k : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ≤ g 0 := fun N ↦ by
    have htel := Finset.sum_range_sub' g N
    have hgN : 0 ≤ g N := by dsimp [g]; positivity
    have hsum := Finset.sum_le_sum (s := Finset.range N) fun m _ ↦ hterm m
    linarith
  have hsum_m := summable_of_sum_range_le (c := g 0) (fun _ ↦ by positivity) hpart
  let e : ℕ ≃ {n : ℕ // M ≤ n} := ⟨fun m ↦ ⟨M + m, Nat.le_add_right M m⟩, fun n ↦ n.1 - M,
    fun m ↦ Nat.add_sub_cancel_left M m, fun n ↦ Subtype.ext (Nat.add_sub_of_le n.2)⟩
  rw [← e.tsum_eq]; refine (hsum_m.tsum_le_of_sum_range_le hpart).trans ?_
  dsimp only [g, e]; rw [Nat.add_zero, Real.sqrt_eq_rpow]
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ (1 / 2 : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    positivity
  exact div_le_div_of_nonneg_left (by norm_num) hk_pos
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : k ≤ M + k - 1)) (by norm_num))

private lemma summable_inv_mul_log_rpow {M : ℕ} {p : ℝ} (hM : 3 ≤ M)
    (hlogM : ∀ n ≥ M, 2 ≤ Real.log (n : ℝ)) (hp : 1 < p) :
    Summable (fun k : {k : ℕ // 1 ≤ k} ↦
      (1 : ℝ) / ((k.1 : ℝ) * (Real.log ((M + k.1 : ℕ) : ℝ)) ^ p)) := by
  let g : ℕ → ℝ := fun m ↦ 1 / ((p - 1) * (Real.log ((2 * M - 1 + m : ℕ) : ℝ)) ^ (p - 1))
  have htail : Summable (fun m : ℕ ↦
      (1 : ℝ) / (((m + M : ℕ) : ℝ) * (Real.log ((M + (m + M) : ℕ) : ℝ)) ^ p)) := by
    refine summable_of_sum_range_le (c := 2 * g 0)
      (fun m ↦ by have := hlogM (M + (m + M)) (by omega); positivity) fun N ↦ ?_
    have hstep : ∀ m : ℕ,
        (1 : ℝ) / (((m + M : ℕ) : ℝ) * (Real.log ((M + (m + M) : ℕ) : ℝ)) ^ p) ≤
          2 * (g m - g (m + 1)) := fun m ↦ by
      let x : ℝ := ((M + (m + M) : ℕ) : ℝ)
      have hx2 : 2 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 2 ≤ M + (m + M))
      have hx_sub : x - 1 = ((2 * M - 1 + m : ℕ) : ℝ) := by
        have : 2 * M - 1 + m + 1 = M + (m + M) := by omega
        dsimp [x]; push_cast [← this]; ring
      have hlog_x1 : 1 ≤ Real.log (x - 1) := by
        rw [hx_sub]; linarith [hlogM (2 * M - 1 + m) (by omega)]
      have hlog_x : 0 < Real.log x :=
        lt_of_lt_of_le zero_lt_two (hlogM (M + (m + M)) (by omega))
      have h1 : (1 : ℝ) / (((m + M : ℕ) : ℝ) * (Real.log x) ^ p) ≤
          2 * (1 / (x * (Real.log x) ^ p)) := by
        have hx_le : x ≤ 2 * ((m + M : ℕ) : ℝ) := by
          dsimp [x]; exact_mod_cast (by omega : M + (m + M) ≤ 2 * (m + M))
        have hd_pos : 0 < ((m + M : ℕ) : ℝ) * (Real.log x) ^ p := by
          have : (0 : ℝ) < ((m + M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + M)
          positivity
        calc (1 : ℝ) / (((m + M : ℕ) : ℝ) * (Real.log x) ^ p)
            = 2 / ((2 * ((m + M : ℕ) : ℝ)) * (Real.log x) ^ p) := by field_simp [hd_pos.ne']
          _ ≤ 2 / (x * (Real.log x) ^ p) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (mul_le_mul_of_nonneg_right hx_le (by positivity))
          _ = 2 * (1 / (x * (Real.log x) ^ p)) := by ring
      have hmvt := inv_mul_log_rpow_le_sub hp hx2 hlog_x1
      have hg_eq : 1 / ((p - 1) * (Real.log (x - 1)) ^ (p - 1)) -
          1 / ((p - 1) * (Real.log x) ^ (p - 1)) = g m - g (m + 1) := by
        dsimp [g, x]; rw [hx_sub, show M + (m + M) = 2 * M - 1 + (m + 1) by omega]
      linarith
    have htel := Finset.sum_range_sub' g N
    have hgN : 0 ≤ g N := by
      dsimp [g]; have := hlogM (2 * M - 1 + N) (by omega); have : 0 < p - 1 := by linarith
      positivity
    calc ∑ m ∈ Finset.range N,
            (1 : ℝ) / (((m + M : ℕ) : ℝ) * (Real.log ((M + (m + M) : ℕ) : ℝ)) ^ p)
        ≤ ∑ m ∈ Finset.range N, 2 * (g m - g (m + 1)) := Finset.sum_le_sum fun m _ ↦ hstep m
      _ = 2 * ∑ m ∈ Finset.range N, (g m - g (m + 1)) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * g 0 := by linarith
  exact (summable_subtype_ge_iff
    (fun k ↦ (1 : ℝ) / ((k : ℝ) * (Real.log ((M + k : ℕ) : ℝ)) ^ p)) 1).mpr
    ((summable_nat_add_iff M).mp htail)

private lemma quarticLogSeq_diff_lb {s : ℝ} (hs : 2 < s) {M n k : ℕ} (hM : 3 ≤ M)
    (hlogM : ∀ m ≥ M, 2 ≤ Real.log (m : ℝ)) (hn : M ≤ n) (hk : 1 ≤ k) :
    ((1 : ℝ) / 2) * (((n + k : ℕ) : ℝ) ^ 3 * (k : ℝ) * (Real.log ((n + k : ℕ) : ℝ)) ^ s) ≤
      ((quarticLogSeq s (n + k) - quarticLogSeq s n : ℤ) : ℝ) ∧
    1 ≤ quarticLogSeq s (n + k) - quarticLogSeq s n := by
  have hx_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hxy : (n : ℝ) ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n k
  let x : ℝ := (n : ℝ); let y : ℝ := ((n + k : ℕ) : ℝ)
  have hlog_x : 0 < Real.log x := lt_of_lt_of_le zero_lt_two (hlogM n hn)
  have hlog_y1 : 1 ≤ Real.log y := by linarith [hlogM (n + k) (by omega)]
  have hlogs_le : (Real.log x) ^ s ≤ (Real.log y) ^ s :=
    Real.rpow_le_rpow hlog_x.le (Real.log_le_log hx_pos hxy) (by linarith)
  have hy4_diff : y ^ 3 * (k : ℝ) ≤ y ^ 4 - x ^ 4 := by
    have hy_eq : y = x + (k : ℝ) := by dsimp [x, y]; push_cast; rfl
    rw [hy_eq]
    have hr : (x + (k : ℝ)) ^ 4 - x ^ 4 - (x + (k : ℝ)) ^ 3 * (k : ℝ) =
        3 * x ^ 3 * (k : ℝ) + 3 * x ^ 2 * (k : ℝ) ^ 2 + x * (k : ℝ) ^ 3 := by ring
    have hnn : 0 ≤ 3 * x ^ 3 * (k : ℝ) + 3 * x ^ 2 * (k : ℝ) ^ 2 + x * (k : ℝ) ^ 3 := by positivity
    linarith
  let X : ℝ := y ^ 3 * (k : ℝ) * (Real.log y) ^ s
  have hX_ge : 8 ≤ X := by
    dsimp [X]
    have hy2 : (2 : ℝ) ≤ y := by dsimp [y]; exact_mod_cast (by omega : 2 ≤ n + k)
    have hy3 : (8 : ℝ) ≤ y ^ 3 := by
      linarith [pow_le_pow_left₀ (by positivity) hy2 3, (by norm_num : ((2 : ℝ) ^ 3) = 8)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlogs1 : (1 : ℝ) ≤ (Real.log y) ^ s := Real.one_le_rpow hlog_y1 (by linarith)
    have h1 : (8 : ℝ) ≤ y ^ 3 * (k : ℝ) := by nlinarith
    nlinarith
  have hraw : X ≤ y ^ 4 * (Real.log y) ^ s - x ^ 4 * (Real.log x) ^ s :=
    (mul_le_mul_of_nonneg_right hy4_diff (by positivity)).trans <|
      (sub_mul _ _ _).trans_le <|
        sub_le_sub_left (mul_le_mul_of_nonneg_left hlogs_le (by positivity)) _
  have hfl1 := Int.sub_one_lt_floor (y ^ 4 * (Real.log y) ^ s)
  have hfl2 := Int.floor_le (x ^ 4 * (Real.log x) ^ s)
  have hlb : ((1 : ℝ) / 2) * X ≤ ((quarticLogSeq s (n + k) - quarticLogSeq s n : ℤ) : ℝ) := by
    rw [quarticLogSeq_def, quarticLogSeq_def, Int.cast_sub]; linarith
  exact ⟨hlb, by exact_mod_cast (show (1 : ℝ) ≤
    ((quarticLogSeq s (n + k) - quarticLogSeq s n : ℤ) : ℝ) by linarith)⟩

/-- For every `s > 2`, there exists `M ≥ 3` such that `quarticLogSeq s` is positive and strictly
increasing on `[M, ∞)` and `1 / √(quarticLogSeq s (n + k) - quarticLogSeq s n)` is summable over
`n ≥ M` and `k ≥ 1` (with finite `ℝ≥0∞` iterated series). -/
theorem exists_strictMonoOn_and_summable_inv_sqrt_quarticLogSeq_diff {s : ℝ} (hs : 2 < s) :
    ∃ M : ℕ, 3 ≤ M ∧
      StrictMonoOn (quarticLogSeq s) (Set.Ici M) ∧
      (∀ n : ℕ, M ≤ n → 1 ≤ quarticLogSeq s n) ∧
      Summable (fun nk : {n : ℕ // M ≤ n} × {k : ℕ // 1 ≤ k} ↦
        (1 : ℝ) / Real.sqrt ((quarticLogSeq s (nk.1.1 + nk.2.1) -
          quarticLogSeq s nk.1.1 : ℤ) : ℝ)) ∧
      (∑' n : {n : ℕ // M ≤ n}, ∑' k : {k : ℕ // 1 ≤ k},
        (ENNReal.ofReal (Real.sqrt ((quarticLogSeq s (n.1 + k.1) -
          quarticLogSeq s n.1 : ℤ) : ℝ)))⁻¹) < ⊤ := by
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 : ℝ))
  let M : ℕ := max M₀ 3
  have hM3 : 3 ≤ M := le_max_right M₀ 3
  have hlogM : ∀ n ≥ M, 2 ≤ Real.log (n : ℝ) := fun n hn ↦ hM₀ n ((le_max_left M₀ 3).trans hn)
  have hpos : ∀ n : ℕ, M ≤ n → 1 ≤ quarticLogSeq s n := fun n hn ↦ by
    rw [quarticLogSeq_def]; refine Int.le_floor.mpr ?_; push_cast
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith [hlogM n hn]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn1) (Real.one_le_rpow hlog1 (by linarith))
  have hmono : StrictMonoOn (quarticLogSeq s) (Set.Ici M) := fun a ha b _ hab ↦ by
    have hd := (quarticLogSeq_diff_lb hs hM3 hlogM (Set.mem_Ici.mp ha) (by omega : 1 ≤ b - a)).2
    rw [Nat.add_sub_of_le hab.le] at hd; omega
  have hlt_d : (∑' n : {n : ℕ // M ≤ n}, ∑' k : {k : ℕ // 1 ≤ k},
      (ENNReal.ofReal (Real.sqrt ((quarticLogSeq s (n.1 + k.1) -
        quarticLogSeq s n.1 : ℤ) : ℝ)))⁻¹) < ⊤ := by
    rw [tsum_comm]
    have hinner : ∀ k : {k : ℕ // 1 ≤ k},
        (∑' n : {n : ℕ // M ≤ n},
          (ENNReal.ofReal (Real.sqrt ((quarticLogSeq s (n.1 + k.1) -
            quarticLogSeq s n.1 : ℤ) : ℝ)))⁻¹) ≤
        ENNReal.ofReal ((2 * Real.sqrt 2) *
          ((1 : ℝ) / ((k.1 : ℝ) * (Real.log ((M + k.1 : ℕ) : ℝ)) ^ (s / 2)))) := fun k ↦ by
      let c_k : ℝ := Real.sqrt 2 / (Real.sqrt (k.1 : ℝ) * (Real.log ((M + k.1 : ℕ) : ℝ)) ^ (s / 2))
      have hterm_le : ∀ n : {n : ℕ // M ≤ n},
          (ENNReal.ofReal (Real.sqrt ((quarticLogSeq s (n.1 + k.1) -
            quarticLogSeq s n.1 : ℤ) : ℝ)))⁻¹ ≤
          ENNReal.ofReal (c_k * ((1 : ℝ) / ((n.1 + k.1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) := fun n ↦ by
        obtain ⟨hlb, hd1⟩ := quarticLogSeq_diff_lb hs hM3 hlogM n.2 k.2
        have hd_pos : 0 < Real.sqrt ((quarticLogSeq s (n.1 + k.1) - quarticLogSeq s n.1 : ℤ) : ℝ) :=
          Real.sqrt_pos.mpr (by exact_mod_cast lt_of_lt_of_le zero_lt_one hd1)
        rw [← ENNReal.ofReal_inv_of_pos hd_pos, ← one_div]; refine ENNReal.ofReal_le_ofReal ?_
        have hlog_mk : 0 < Real.log ((M + k.1 : ℕ) : ℝ) :=
          lt_of_lt_of_le zero_lt_two (hlogM (M + k.1) (by omega))
        have hX_lb : ((1 : ℝ) / 2) * (((n.1 + k.1 : ℕ) : ℝ) ^ 3 * (k.1 : ℝ) *
              (Real.log ((M + k.1 : ℕ) : ℝ)) ^ s) ≤
            ((quarticLogSeq s (n.1 + k.1) - quarticLogSeq s n.1 : ℤ) : ℝ) :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlog_mk.le
            (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right n.2 k.1))
            (by linarith)) (by positivity)) (by positivity)).trans hlb
        have hsq_eq : Real.sqrt (((1 : ℝ) / 2) * (((n.1 + k.1 : ℕ) : ℝ) ^ 3 * (k.1 : ℝ) *
            (Real.log ((M + k.1 : ℕ) : ℝ)) ^ s)) =
            (((n.1 + k.1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (k.1 : ℝ) *
              (Real.log ((M + k.1 : ℕ) : ℝ)) ^ (s / 2)) / Real.sqrt 2 := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
            Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_eq_rpow (((n.1 + k.1 : ℕ) : ℝ) ^ 3),
            ← Real.rpow_natCast ((n.1 + k.1 : ℕ) : ℝ) 3, ← Real.rpow_mul (by positivity),
            show ((3 : ℕ) : ℝ) * (1 / 2) = 3 / 2 by norm_num,
            Real.sqrt_eq_rpow ((Real.log ((M + k.1 : ℕ) : ℝ)) ^ s),
            ← Real.rpow_mul hlog_mk.le, show s * (1 / 2) = s / 2 by ring]; ring
        have hpos_lhs : 0 < (((n.1 + k.1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (k.1 : ℝ) *
            (Real.log ((M + k.1 : ℕ) : ℝ)) ^ (s / 2)) / Real.sqrt 2 := by
          have : (0 : ℝ) < (k.1 : ℝ) := by exact_mod_cast k.2
          have : (0 : ℝ) < ((n.1 + k.1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n.1 + k.1)
          positivity
        exact (one_div_le_one_div_of_le hpos_lhs (hsq_eq ▸ Real.sqrt_le_sqrt hX_lb)).trans_eq
          (by dsimp [c_k]; field_simp [hpos_lhs.ne'])
      have hsum_32 : Summable (fun n : {n : ℕ // M ≤ n} ↦
          c_k * ((1 : ℝ) / ((n.1 + k.1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) :=
        (((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).comp_injective
          (i := fun n : {n : ℕ // M ≤ n} ↦ n.1 + k.1)
          fun a b h ↦ Subtype.ext (Nat.add_right_cancel h)).congr
          fun n ↦ by simp [one_div]).mul_left c_k
      have hck_nn : 0 ≤ c_k := by dsimp [c_k]; have := hlogM (M + k.1) (by omega); positivity
      have hk_pos : (0 : ℝ) < (k.1 : ℝ) := by exact_mod_cast k.2
      have hsqk_ne : Real.sqrt (k.1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
      have hlog_pos : 0 < (Real.log ((M + k.1 : ℕ) : ℝ)) ^ (s / 2) :=
        Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_two (hlogM (M + k.1) (by omega))) _
      refine (tsum_le_tsum hterm_le).trans ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg hck_nn (by positivity)) hsum_32,
        tsum_mul_left]
      refine (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (tsum_inv_rpow_three_halves_le hM3 k.2) hck_nn)).trans_eq ?_
      congr 1; dsimp [c_k]
      field_simp [hsqk_ne, hlog_pos.ne', hk_pos.ne']; rw [Real.sq_sqrt hk_pos.le]
    exact lt_of_le_of_lt (tsum_le_tsum hinner)
      ((summable_inv_mul_log_rpow hM3 hlogM (by linarith : 1 < s / 2)).mul_left
        (2 * Real.sqrt 2)).tsum_ofReal_lt_top
  refine ⟨M, hM3, hmono, hpos, (summable_inv_iff_tsum_ennreal_inv_lt_top fun p ↦ ?_).mpr (by
    rwa [tsum_prod' (f := fun p : {n : ℕ // M ≤ n} × {k : ℕ // 1 ≤ k} ↦
      (ENNReal.ofReal (Real.sqrt ((quarticLogSeq s (p.1.1 + p.2.1) -
        quarticLogSeq s p.1.1 : ℤ) : ℝ)))⁻¹)]), hlt_d⟩
  have hd1 := (quarticLogSeq_diff_lb hs hM3 hlogM p.1.2 p.2.2).2
  exact Real.sqrt_pos.mpr (by exact_mod_cast lt_of_lt_of_le zero_lt_one hd1)

/-- For every `s > 2`, `HasSqrtDiffSummability (quarticLogSeq s)` holds. -/
theorem hasSqrtDiffSummability_quarticLogSeq {s : ℝ} (hs : 2 < s) :
    HasSqrtDiffSummability (quarticLogSeq s) := by
  obtain ⟨M, hM3, hmono, hpos, hsum_d, _⟩ :=
    exists_strictMonoOn_and_summable_inv_sqrt_quarticLogSeq_diff hs
  exact (hasSqrtDiffSummability_of_strictMonoOn (by omega) (hpos M le_rfl) hmono hsum_d).2.2

end QuarticLogarithmic

end Papers.arxiv_2301_12409
