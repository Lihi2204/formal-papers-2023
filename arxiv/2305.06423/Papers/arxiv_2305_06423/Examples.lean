module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emma Andrade, Jessalyn Bolkema, Thomas
   Dexter, Harrison Eggers, Victoria Luongo, Felice Manganiello, Luke Szramowski, "CSS-T Codes
   from Reed Muller Codes", arXiv:2305.06423 (v2), https://arxiv.org/abs/2305.06423, DOI:
   https://doi.org/10.1109/JSAIT.2025.3583217. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06423.ReedMullerCSST

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Examples of Reed–Muller CSS-T Code Families and Dimension Formula Disproof

Formalization of Section 5 (`\label{s:examples}`, lines 352–404 of `main-3.tex`) of Andrade et
al., *CSS-T Codes From Reed Muller Codes* (`arXiv:2305.06423v2`), under standard Lean axioms,
together with an explicit counterexample, standing-hypothesis witness, and disproof for the
logical qubit dimension expression stated in Theorem 14.

## Main declarations

* `Papers.arxiv_2305_06423.example1_isCSST`,
  `Papers.arxiv_2305_06423.example1_isCSST_and_params`, and
  `Papers.arxiv_2305_06423.example1_tendsto_cssRate` (Example 1): $t(m) = 0$, $r_2(m) = 0$,
  achieving the maximum asymptotic rate $\Phi(0) = 1/2$.
* `Papers.arxiv_2305_06423.example2_isCSST_and_params` and
  `Papers.arxiv_2305_06423.example2_tendsto_minDist` (Example 2): $m$ divisible by $3$ with
  maximal $r_2(m)$ and $r_1(m) = r_2(m) + 1$, giving CSS-T codes with exact logical qubit count
  $\binom{3k}{k}$ and exact diverging minimum distance $2^k = 2^{m/3}$ for $m = 3k$.
* `Papers.arxiv_2305_06423.example3_isCSST_and_tendsto_cssRate`,
  `Papers.arxiv_2305_06423.example3_isCSST_and_tendsto_cssRate_of_eventually`, and
  `Papers.arxiv_2305_06423.example3_witness` (Example 3):
  $t(m) = \lfloor c\sqrt{m}\rfloor$ for $c \in \mathbb{N}$, yielding CSS-T code families with
  nonvanishing asymptotic rate $\Phi(-2c) > 0$.
* `Papers.arxiv_2305_06423.example4_isCSST_and_tendsto_cssRate_zero` and
  `Papers.arxiv_2305_06423.example4_tendsto_minDist` (Example 4):
  $t(m) = \lfloor a m \rfloor$ with $0 < a < 1/8$ and maximal $r_2(m)$, yielding CSS-T code
  families with diverging minimum distance and vanishing asymptotic rate.
* `Papers.arxiv_2305_06423.theorem14_dimension_formula_counterexample`: explicit verification at
  $m = 3, t = 0, r_2 = 0$ that `CSS(RM(1, 3), RM(0, 3))` is a CSS-T code with $3$ logical qubits,
  whereas $\lfloor(3-1)/2\rfloor - 0 - 0 = 1$.
* `Papers.arxiv_2305_06423.theorem14_hypotheses_witness`: standing-hypothesis non-vacuity
  witness for the `arXiv:2305.06423v2` hypotheses of Theorem 14 (including
  $\lim_{m \to \infty} t(m) = \infty$) via $t(m) = \lfloor \lfloor \sqrt{m} \rfloor / 2 \rfloor$
  and $r_2(m) = 0$, verifying $t(m)/\sqrt{m} \to 1/2$, `IsCSSTCode` for all $m \ge 1$, and
  discrepancy with $\lfloor(m-1)/2\rfloor - t(m) - r_2(m)$ for all $m \ge 5$.
* `Papers.arxiv_2305_06423.theorem14_dimension_formula_disproof`: refutation under standard
  Lean axioms of the universally quantified logical qubit dimension formula
  $\lfloor(m-1)/2\rfloor - t(m) - r_2(m)$ in Theorem 14 (`\label{t:css-t-family}`, `main-3.tex`
  lines 326 and 335) under all `arXiv:2305.06423v2` hypotheses.

## Source correspondence

* Section 5 (`main-3.tex`, lines 352–404): Examples 1–4.
* Section 4 (`main-3.tex`, lines 324–335): logical qubit dimension expression in Theorem 14.

## Formalization notes

* `Papers.arxiv_2305_06423.theorem14_dimension_formula_counterexample`,
  `Papers.arxiv_2305_06423.theorem14_hypotheses_witness`, and
  `Papers.arxiv_2305_06423.theorem14_dimension_formula_disproof` witness and refute the formula
  $\lfloor(m-1)/2\rfloor - t(m) - r_2(m)$ in Theorem 14 (`\label{t:css-t-family}`, `main-3.tex`
  lines 326 and 335), even under the `arXiv:2305.06423v2` hypothesis
  $\lim_{m \to \infty} t(m) = \infty$; the true logical qubit dimension is
  $\dim C_1(m) - \dim C_2(m) = \sum_{i = r_2(m) + 1}^{\lfloor(m-1)/2\rfloor - t(m)} \binom{m}{i}$.
-/

public section

namespace Papers.arxiv_2305_06423

open Filter Matrix Module ProbabilityTheory Submodule TauCeti
open scoped Topology

section Example1

/-- Example 1 (`t(m) = 0`, `r₂(m) = 0`): for all `1 ≤ m`, `CSS(RM((m-1)/2, m), RM(0, m))` is
a CSS-T code. -/
theorem example1_isCSST {m : ℕ} (hm : 1 ≤ m) :
    IsCSSTCode (cssCodeOfPair (rmCode_mono (Nat.zero_le ((m - 1) / 2)) m)) :=
  tendsto_cssRate_rmCode_half_optimal.1 m hm

/-- Example 1 (`t(m) = 0`, `r₂(m) = 0`): for all `1 ≤ m`, `CSS(RM((m-1)/2, m), RM(0, m))` is a
CSS-T code, and for all `3 ≤ m` it has `∑ i ∈ Finset.Ioc 0 ((m - 1) / 2), m.choose i` logical
qubits and exact minimum distance `2`. -/
theorem example1_isCSST_and_params {m : ℕ} (hm : 3 ≤ m) :
    IsCSSTCode (cssCodeOfPair (rmCode_mono (Nat.zero_le ((m - 1) / 2)) m)) ∧
      (cssCodeOfPair (rmCode_mono (Nat.zero_le ((m - 1) / 2)) m)).logicalQubits =
        ∑ i ∈ Finset.Ioc 0 ((m - 1) / 2), m.choose i ∧
      (cssCodeOfPair (rmCode_mono (Nat.zero_le ((m - 1) / 2)) m)).minDist = 2 := by
  let h : CSSPair (rmCode ((m - 1) / 2) m) (rmCode 0 m) :=
    rmCode_mono (Nat.zero_le ((m - 1) / 2)) m
  have hcast_eq : (((m : ℤ) - 1) / 2 - 0).toNat = (m - 1) / 2 := by omega
  have h' : CSSPair (rmCode (((m : ℤ) - 1) / 2 - 0).toNat m) (rmCode 0 m) := by
    rwa [hcast_eq]
  have hres := csst_rmCode_family_params (by omega : 1 ≤ m) 0 0
    (by omega) (by omega) (by split_ifs <;> omega)
  have hcsst : IsCSSTCode (cssCodeOfPair h) := by
    rw [isCSSTCode_cssCodeOfPair_iff, ← hcast_eq]
    exact (isCSSTCode_cssCodeOfPair_iff h').mp hres.1
  have hq : (cssCodeOfPair h).logicalQubits = (cssCodeOfPair h').logicalQubits := by
    simp only [cssCodeOfPair_logicalQubits]
    rw [hcast_eq]
  have hd : (cssCodeOfPair h).minDist = (cssCodeOfPair h').minDist := by
    simp only [CSSCode.minDist_def, CSSCode.distX_def, CSSCode.distZ_def,
      cssCodeOfPair_codeX, cssCodeOfPair_stabX, cssCodeOfPair_codeZ, cssCodeOfPair_stabZ,
      hcast_eq]
  refine ⟨hcsst, ?_, ?_⟩
  · rw [hq, hres.2.1, hcast_eq]
  · rw [hd]
    have hpos : 0 < (((m : ℤ) - 1) / 2 - 0).toNat := by omega
    simpa using hres.2.2 hpos

/-- Example 1 asymptotic rate: the family `CSS(RM((m-1)/2, m), RM(0, m))` achieves the upper
bound `Φ(0) = 1 / 2` of Lemma 8. -/
theorem example1_tendsto_cssRate :
    Tendsto
      (fun m ↦ cssRate (cssCodeOfPair (rmCode_mono (Nat.zero_le ((m - 1) / 2)) m)))
      atTop (nhds (1 / 2)) :=
  tendsto_cssRate_rmCode_half_optimal.2

end Example1

section Example2

/-- Parameter `t(m)` in Example 2 for `m` divisible by `3`:
`t(m) = ⌊(m-1)/2⌋ / 3 - 2/3` (`m` even) and `⌊(m-1)/2⌋ / 3 - 1/3` (`m` odd). -/
@[expose] def example2T (m : ℕ) : ℤ :=
  if Even m then (((m : ℤ) - 1) / 2 - 2) / 3 else (((m : ℤ) - 1) / 2 - 1) / 3

/-- Parameter `r₂(m)` in Example 2: `2 t(m) + 1` (`m` even) and `2 t(m)` (`m` odd). -/
@[expose] def example2R2 (m : ℕ) : ℕ :=
  (if Even m then 2 * example2T m + 1 else 2 * example2T m).toNat

private theorem example2_arith {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ (((3 * k : ℕ) : ℤ) - 1) / 2 - example2T (3 * k) ∧
      ((((3 * k : ℕ) : ℤ) - 1) / 2 - example2T (3 * k)).toNat ≤ 3 * k ∧
      example2R2 (3 * k) + 1 = ((((3 * k : ℕ) : ℤ) - 1) / 2 - example2T (3 * k)).toNat ∧
      example2R2 (3 * k) + 1 = k ∧
      if Even (3 * k) then (example2R2 (3 * k) : ℤ) ≤ 2 * example2T (3 * k) + 1
      else (example2R2 (3 * k) : ℤ) ≤ 2 * example2T (3 * k) := by
  rcases Nat.even_or_odd k with ⟨i, hi⟩ | ⟨i, hi⟩
  · have hev : Even (3 * k) := ⟨3 * i, by omega⟩
    have hdiv2 : (((3 * k : ℕ) : ℤ) - 1) / 2 = 3 * (i : ℤ) - 1 := by omega
    have hT : example2T (3 * k) = (i : ℤ) - 1 := by
      rw [example2T, ite_eq_left_iff.mpr fun hnot ↦ absurd hev hnot, hdiv2]
      omega
    have hR2 : example2R2 (3 * k) = 2 * i - 1 := by
      rw [example2R2, ite_eq_left_iff.mpr fun hnot ↦ absurd hev hnot, hT]
      omega
    rw [hdiv2, hT, hR2]
    split_ifs
    omega
  · have hodd : Odd (3 * k) := ⟨3 * i + 1, by omega⟩
    have hnot_ev : ¬ Even (3 * k) := Nat.not_even_iff_odd.mpr hodd
    have hdiv2 : (((3 * k : ℕ) : ℤ) - 1) / 2 = 3 * (i : ℤ) + 1 := by omega
    have hT : example2T (3 * k) = (i : ℤ) := by
      rw [example2T, ite_eq_right_iff.mpr fun hev ↦ absurd hev hnot_ev, hdiv2]
      omega
    have hR2 : example2R2 (3 * k) = 2 * i := by
      rw [example2R2, ite_eq_right_iff.mpr fun hev ↦ absurd hev hnot_ev, hT]
      omega
    rw [hdiv2, hT, hR2]
    split_ifs
    omega

/-- For `1 ≤ k`, `(rmCode r₁(3k) (3k), rmCode r₂(3k) (3k))` in Example 2 is a valid CSS pair
with `r₁(3k) = k` and `r₂(3k) = k - 1`. -/
theorem example2_cssPair {k : ℕ} (hk : 1 ≤ k) :
    CSSPair (rmCode ((((3 * k : ℕ) : ℤ) - 1) / 2 - example2T (3 * k)).toNat (3 * k))
      (rmCode (example2R2 (3 * k)) (3 * k)) := by
  obtain ⟨_, _, hr₂_succ, _, _⟩ := example2_arith hk
  exact rmCode_mono (by omega) (3 * k)

/-- Example 2 (`m = 3 * k`, `k ≥ 1`): for every `m` divisible by `3`, the construction yields
a CSS-T code with `r₁(m) = k`, `r₂(m) = k - 1`, exact logical qubit count `(3 * k).choose k`,
and exact minimum distance `2 ^ k` (diverging as `k → ∞`). -/
theorem example2_isCSST_and_params {k : ℕ} (hk : 1 ≤ k) :
    IsCSSTCode (cssCodeOfPair (example2_cssPair hk)) ∧
      (cssCodeOfPair (example2_cssPair hk)).logicalQubits = (3 * k).choose k ∧
      (cssCodeOfPair (example2_cssPair hk)).minDist = 2 ^ k := by
  obtain ⟨hnn, _, hr₂_succ, hk_eq, hb⟩ := example2_arith hk
  have hres := csst_rmCode_family_params (by omega : 1 ≤ 3 * k) (example2T (3 * k))
    (example2R2 (3 * k)) hnn (by omega) hb
  have hd := hres.2.2 (by omega)
  have hIoc :
      Finset.Ioc (example2R2 (3 * k))
        ((((3 * k : ℕ) : ℤ) - 1) / 2 - example2T (3 * k)).toNat = {k} := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_singleton]
    omega
  refine ⟨hres.1, ?_, ?_⟩
  · rw [hres.2.1, hIoc, Finset.sum_singleton]
  · rw [hd, hk_eq]

/-- Diverging minimum distance in Example 2: `(cssCodeOfPair (example2_cssPair hk)).minDist`
equals `2 ^ k` for `1 ≤ k`, hence tends to `∞` as `k → ∞`. -/
theorem example2_tendsto_minDist :
    Tendsto (fun k : ℕ ↦
      if hk : 1 ≤ k then (cssCodeOfPair (example2_cssPair hk)).minDist else 0)
      atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop 1] with k hk
  simp only [hk, ↓reduceDIte, (example2_isCSST_and_params hk).2.2, id_eq]
  exact (Nat.lt_pow_self (by norm_num : 1 < 2)).le

end Example2

section Example3

/-- For any `c : ℝ`, `⌊c * √m⌋ / √m → c` as `m → ∞`. -/
theorem tendsto_floor_mul_sqrt_div_sqrt (c : ℝ) :
    Tendsto (fun m : ℕ ↦ (⌊c * Real.sqrt (m : ℝ)⌋ : ℝ) / Real.sqrt (m : ℝ))
      atTop (nhds c) := by
  have hsqrt_top : Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_zero : Tendsto (fun m : ℕ ↦ (Real.sqrt (m : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_top
  have hlow : Tendsto (fun m : ℕ ↦ c - (Real.sqrt (m : ℝ))⁻¹) atTop (nhds c) := by
    simpa using tendsto_const_nhds.sub hinv_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
    have hfl : c * Real.sqrt (m : ℝ) - 1 ≤ (⌊c * Real.sqrt (m : ℝ)⌋ : ℝ) :=
      (Int.sub_one_lt_floor _).le
    rw [sub_eq_add_neg, div_eq_mul_inv]
    calc
      c + -(Real.sqrt (m : ℝ))⁻¹ = (c * Real.sqrt (m : ℝ) - 1) * (Real.sqrt (m : ℝ))⁻¹ := by
        field_simp [hsq_pos.ne']
        ring
      _ ≤ (⌊c * Real.sqrt (m : ℝ)⌋ : ℝ) * (Real.sqrt (m : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right hfl (inv_nonneg.mpr hsq_pos.le)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
    have hfl : (⌊c * Real.sqrt (m : ℝ)⌋ : ℝ) ≤ c * Real.sqrt (m : ℝ) := Int.floor_le _
    rw [div_le_iff₀ hsq_pos]
    exact hfl

/-- Example 3 (`t(m) = ⌊c √m⌋` for `c : ℕ`): for any sequence `r₂(m)` satisfying the CSS-T
degree bound and `CSSPair (C₁(m), C₂(m))`, the family `CSS(C₁(m), C₂(m))` is eventually a CSS-T
code with nonvanishing asymptotic rate `Φ(-2c) > 0`. -/
theorem example3_isCSST_and_tendsto_cssRate (c : ℕ) {r₂ : ℕ → ℕ}
    (hbound : ∀ᶠ m : ℕ in atTop,
      if Even m then (r₂ m : ℤ) ≤ 2 * ⌊(c : ℝ) * Real.sqrt (m : ℝ)⌋ + 1
      else (r₂ m : ℤ) ≤ 2 * ⌊(c : ℝ) * Real.sqrt (m : ℝ)⌋)
    (h : ∀ m : ℕ,
      CSSPair (rmCode (((m : ℤ) - 1) / 2 - ⌊(c : ℝ) * Real.sqrt (m : ℝ)⌋).toNat m)
        (rmCode (r₂ m) m)) :
    (∀ᶠ m : ℕ in atTop, IsCSSTCode (cssCodeOfPair (h m))) ∧
      Tendsto (fun m : ℕ ↦ cssRate (cssCodeOfPair (h m))) atTop
        (nhds (stdNormalCDF (-2 * (c : ℝ)))) ∧
      0 < stdNormalCDF (-2 * (c : ℝ)) := by
  have hres := tendsto_cssRate_csst_rmCode_of_tendsto_real_of_forall (Nat.cast_nonneg c)
    (tendsto_floor_mul_sqrt_div_sqrt (c : ℝ)) hbound h
  exact ⟨hres.1.mono fun _ hm ↦ hm.1, hres.2.1, hres.2.2.1⟩

/-- Eventual `CSSPair` formulation of Example 3 (`t(m) = ⌊c √m⌋` for `c : ℕ`): without assuming
`CSSPair` for small `m`, `(C₁(m), C₂(m))` is eventually a CSS-T code with exact logical qubit
count, exact distance `2 ^ (r₂ m + 1)`, and nonvanishing asymptotic rate `Φ(-2c) > 0`. -/
theorem example3_isCSST_and_tendsto_cssRate_of_eventually (c : ℕ) {r₂ : ℕ → ℕ}
    (hbound : ∀ᶠ m : ℕ in atTop,
      if Even m then (r₂ m : ℤ) ≤ 2 * ⌊(c : ℝ) * Real.sqrt (m : ℝ)⌋ + 1
      else (r₂ m : ℤ) ≤ 2 * ⌊(c : ℝ) * Real.sqrt (m : ℝ)⌋) :
    (∀ᶠ m : ℕ in atTop,
      ∃ h : CSSPair
          (rmCode (((m : ℤ) - 1) / 2 - ⌊(c : ℝ) * Real.sqrt (m : ℝ)⌋).toNat m)
          (rmCode (r₂ m) m),
        IsCSSTCode (cssCodeOfPair h) ∧
          (cssCodeOfPair h).logicalQubits =
            ∑ i ∈ Finset.Ioc (r₂ m)
              (((m : ℤ) - 1) / 2 - ⌊(c : ℝ) * Real.sqrt (m : ℝ)⌋).toNat, m.choose i ∧
          (r₂ m < (((m : ℤ) - 1) / 2 - ⌊(c : ℝ) * Real.sqrt (m : ℝ)⌋).toNat →
            (cssCodeOfPair h).minDist = 2 ^ (r₂ m + 1))) ∧
      Tendsto
        (fun m : ℕ ↦
          @dite ℝ
            (CSSPair
              (rmCode (((m : ℤ) - 1) / 2 - ⌊(c : ℝ) * Real.sqrt (m : ℝ)⌋).toNat m)
              (rmCode (r₂ m) m))
            (Classical.propDecidable _) (fun h ↦ cssRate (cssCodeOfPair h)) (fun _ ↦ 0))
        atTop (nhds (stdNormalCDF (-2 * (c : ℝ)))) ∧
      0 < stdNormalCDF (-2 * (c : ℝ)) := by
  have hres := tendsto_cssRate_csst_rmCode_of_tendsto_real (Nat.cast_nonneg c)
    (tendsto_floor_mul_sqrt_div_sqrt (c : ℝ)) hbound
  exact ⟨hres.1, hres.2.1, hres.2.2.1⟩

/-- Unconditional non-degenerate witness for Example 3 (`t(m) = ⌊c √m⌋`): for every `c : ℕ`,
there exists a concrete sequence `r₂ : ℕ → ℕ` satisfying the CSS-T degree bound and `CSSPair` for
all `m : ℕ` (with `r₂ m = 2 ⌊c √m⌋` for all sufficiently large `m`), giving a CSS-T family with
asymptotic rate `Φ(-2c) > 0` and diverging minimum distance whenever `1 ≤ c`. -/
theorem example3_witness (c : ℕ) :
    ∃ (r₂ : ℕ → ℕ)
      (h : ∀ m : ℕ,
        CSSPair (rmCode (((m : ℤ) - 1) / 2 - ⌊(c : ℝ) * Real.sqrt (m : ℝ)⌋).toNat m)
          (rmCode (r₂ m) m)),
      (∀ᶠ m : ℕ in atTop, IsCSSTCode (cssCodeOfPair (h m))) ∧
        Tendsto (fun m : ℕ ↦ cssRate (cssCodeOfPair (h m))) atTop
          (nhds (stdNormalCDF (-2 * (c : ℝ)))) ∧
        0 < stdNormalCDF (-2 * (c : ℝ)) ∧
        (1 ≤ c → Tendsto (fun m : ℕ ↦ (cssCodeOfPair (h m)).minDist) atTop atTop) := by
  let t : ℕ → ℤ := fun m ↦ ⌊(c : ℝ) * Real.sqrt (m : ℝ)⌋
  let r₁ : ℕ → ℕ := fun m ↦ (((m : ℤ) - 1) / 2 - t m).toNat
  let r₂ : ℕ → ℕ := fun m ↦ min (2 * (t m).toNat) (r₁ m)
  have ht0 : ∀ m : ℕ, 0 ≤ t m := fun m ↦
    Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg c) (Real.sqrt_nonneg m))
  have hpair : ∀ m : ℕ, CSSPair (rmCode (r₁ m) m) (rmCode (r₂ m) m) := fun m ↦
    rmCode_mono (Nat.min_le_right _ _) m
  have hbound : ∀ᶠ m : ℕ in atTop,
      if Even m then (r₂ m : ℤ) ≤ 2 * t m + 1 else (r₂ m : ℤ) ≤ 2 * t m := by
    refine Eventually.of_forall fun m ↦ ?_
    have h0 := ht0 m
    have hle : r₂ m ≤ 2 * (t m).toNat := Nat.min_le_left _ _
    split_ifs <;> omega
  obtain ⟨hcsst, hrate, hpos⟩ := example3_isCSST_and_tendsto_cssRate c hbound hpair
  refine ⟨r₂, hpair, hcsst, hrate, hpos, fun hc1 ↦ ?_⟩
  let r₂' : ℕ → ℕ := fun m ↦ 2 * (t m).toNat
  have hbound' : ∀ᶠ m : ℕ in atTop,
      if Even m then (r₂' m : ℤ) ≤ 2 * t m + 1 else (r₂' m : ℤ) ≤ 2 * t m := by
    refine Eventually.of_forall fun m ↦ ?_
    have h0 := ht0 m
    dsimp [r₂']
    split_ifs <;> omega
  have hev := eventually_cssPair_rmCode_of_tendsto_real (Nat.cast_nonneg c)
    (tendsto_floor_mul_sqrt_div_sqrt (c : ℝ)) hbound'
  have hdist_ge : ∀ᶠ m : ℕ in atTop, r₂' m ≤ (cssCodeOfPair (hpair m)).minDist := by
    filter_upwards [eventually_ge_atTop 1, hev, hbound'] with m hm ⟨hnn, hlt, _⟩ hb
    have hr₂m : r₂ m = r₂' m := Nat.min_eq_left hlt.le
    have hparams := csst_rmCode_family_params hm (t m) (r₂ m) hnn
      (by rw [hr₂m]; exact hlt.le) (by rw [hr₂m]; exact hb)
    have hd : (cssCodeOfPair (hpair m)).minDist = 2 ^ (r₂ m + 1) := by
      have hd_eq : (cssCodeOfPair (hpair m)).minDist =
          (cssCodeOfPair (rmCode_mono (by rw [hr₂m]; exact hlt.le : r₂ m ≤ r₁ m) m)).minDist :=
        rfl
      rw [hd_eq, hparams.2.2 (by rw [hr₂m]; exact hlt)]
    rw [hd, hr₂m]
    exact (Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans
      (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.le_succ _))
  have hr₂'_top : Tendsto r₂' atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    refine ⟨(K + 1) ^ 2, fun m hm ↦ ?_⟩
    have hc_real : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
    have hsq : ((K + 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      exact_mod_cast hm
    push_cast at hsq
    have hfl : (K : ℝ) ≤ (t m : ℝ) := by
      have : (K : ℝ) + 1 ≤ (c : ℝ) * Real.sqrt (m : ℝ) := by
        nlinarith [Real.sqrt_nonneg (m : ℝ)]
      linarith [(Int.sub_one_lt_floor ((c : ℝ) * Real.sqrt (m : ℝ))).le]
    have hK_le : (K : ℤ) ≤ t m := Int.cast_le.mp (by exact_mod_cast hfl)
    dsimp [r₂']
    omega
  exact tendsto_atTop_mono' atTop hdist_ge hr₂'_top

end Example3

section Example4

/-- Parameter `t(m) = ⌊a * m⌋` in Example 4. -/
@[expose] noncomputable def example4T (a : ℝ) (m : ℕ) : ℤ :=
  ⌊a * (m : ℝ)⌋

/-- Maximal parameter `r₂(m)` in Example 4: `2 t(m) + 1` (`m` even) and `2 t(m)` (`m` odd). -/
@[expose] noncomputable def example4R2 (a : ℝ) (m : ℕ) : ℕ :=
  (if Even m then 2 * example4T a m + 1 else 2 * example4T a m).toNat

private theorem example4_t_bound {a : ℝ} (ha8 : a < 1 / 8) {m : ℕ} (hm : 32 ≤ m) :
    3 * example4T a m + 2 ≤ ((m : ℤ) - 1) / 2 := by
  have hfl : (example4T a m : ℝ) ≤ a * (m : ℝ) := Int.floor_le _
  have hm_real : (32 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  have ham : a * (m : ℝ) ≤ (1 / 8 : ℝ) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right ha8.le (Nat.cast_nonneg m)
  have hlt : 3 * (example4T a m : ℝ) + 3 ≤ ((m : ℝ) - 2) / 2 := by linarith
  have h1 : ((3 * example4T a m + 3 : ℤ) : ℝ) ≤ ((m : ℝ) - 2) / 2 := by exact_mod_cast hlt
  have h2 : ((m : ℝ) - 2) / 2 ≤ ((((m : ℤ) - 1) / 2 : ℤ) : ℝ) := by
    have : (m : ℤ) - 2 ≤ 2 * (((m : ℤ) - 1) / 2) := by omega
    have : ((m : ℝ) - 2) ≤ 2 * ((((m : ℤ) - 1) / 2 : ℤ) : ℝ) := by exact_mod_cast this
    linarith
  have h3 : (3 * example4T a m + 3 : ℤ) ≤ ((m : ℤ) - 1) / 2 := by
    exact_mod_cast h1.trans h2
  omega

/-- For `0 < a < 1/8` and `32 ≤ m`, `(rmCode r₁(m) m, rmCode r₂(m) m)` in Example 4 is a
valid CSS pair (`r₂(m) ≤ r₁(m)`). -/
theorem example4_cssPair {a : ℝ} (ha0 : 0 < a) (ha8 : a < 1 / 8) {m : ℕ} (hm : 32 ≤ m) :
    CSSPair (rmCode (((m : ℤ) - 1) / 2 - example4T a m).toNat m)
      (rmCode (example4R2 a m) m) := by
  have h0 : 0 ≤ example4T a m :=
    Int.floor_nonneg.mpr (mul_nonneg ha0.le (Nat.cast_nonneg m))
  have hb := example4_t_bound ha8 hm
  have hr₂_le : example4R2 a m ≤ (((m : ℤ) - 1) / 2 - example4T a m).toNat := by
    rw [example4R2]
    split_ifs <;> omega
  exact rmCode_mono hr₂_le m

/-- Example 4 (`t(m) = ⌊a * m⌋` with `0 < a < 1/8` and maximal `r₂(m)`): for `32 ≤ m`,
`CSS(C₁(m), C₂(m))` is a CSS-T code with exact minimum distance `2 ^ (r₂(m) + 1)` (diverging as
`m → ∞`) and vanishing asymptotic rate (`0`). -/
theorem example4_isCSST_and_tendsto_cssRate_zero {a : ℝ} (ha0 : 0 < a) (ha8 : a < 1 / 8) :
    (∀ᶠ m : ℕ in atTop, ∃ hm : 32 ≤ m,
      IsCSSTCode (cssCodeOfPair (example4_cssPair ha0 ha8 hm)) ∧
      (cssCodeOfPair (example4_cssPair ha0 ha8 hm)).minDist = 2 ^ (example4R2 a m + 1)) ∧
    Tendsto
      (fun m : ℕ ↦
        if hm : 32 ≤ m then cssRate (cssCodeOfPair (example4_cssPair ha0 ha8 hm)) else 0)
      atTop (nhds 0) := by
  have ht_nonneg : ∀ m : ℕ, 0 ≤ example4T a m := fun m ↦
    Int.floor_nonneg.mpr (mul_nonneg ha0.le (Nat.cast_nonneg m))
  have ht_bound : ∀ᶠ m : ℕ in atTop, 3 * example4T a m + 2 ≤ ((m : ℤ) - 1) / 2 := by
    filter_upwards [eventually_ge_atTop 32] with m hm
    exact example4_t_bound ha8 hm
  have hr₁_nonneg : ∀ᶠ m : ℕ in atTop, 0 ≤ ((m : ℤ) - 1) / 2 - example4T a m := by
    filter_upwards [ht_bound] with m hm
    have h0 := ht_nonneg m
    omega
  let r₂' : ℕ → ℕ := fun m ↦ if 32 ≤ m then example4R2 a m else 0
  have hr₂'_lt : ∀ᶠ m : ℕ in atTop,
      r₂' m < (((m : ℤ) - 1) / 2 - example4T a m).toNat := by
    filter_upwards [eventually_ge_atTop 32, ht_bound] with m hm32 hm
    have h0 := ht_nonneg m
    have hr2 : r₂' m = example4R2 a m := ite_eq_left_iff.mpr fun hnot ↦ absurd hm32 hnot
    rw [hr2, example4R2]
    split_ifs <;> omega
  have hbound : ∀ᶠ m : ℕ in atTop,
      if Even m then (r₂' m : ℤ) ≤ 2 * example4T a m + 1
      else (r₂' m : ℤ) ≤ 2 * example4T a m := by
    filter_upwards [eventually_ge_atTop 32] with m hm32
    have h0 := ht_nonneg m
    have hr2 : r₂' m = example4R2 a m := ite_eq_left_iff.mpr fun hnot ↦ absurd hm32 hnot
    rw [hr2, example4R2]
    split_ifs <;> omega
  have ht_top : Tendsto (fun m : ℕ ↦ (example4T a m : ℝ) / Real.sqrt (m : ℝ)) atTop atTop := by
    have hsqrt_top : Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun m : ℕ ↦ a * Real.sqrt (m : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop ha0 hsqrt_top
    have h2 : Tendsto (fun m : ℕ ↦ -(Real.sqrt (m : ℝ))⁻¹) atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hsqrt_top).neg
    have hlow : Tendsto (fun m : ℕ ↦ a * Real.sqrt (m : ℝ) + -(Real.sqrt (m : ℝ))⁻¹)
        atTop atTop :=
      h1.atTop_add h2
    refine tendsto_atTop_mono' atTop ?_ hlow
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
    have hfl : a * (m : ℝ) - 1 ≤ (example4T a m : ℝ) := (Int.sub_one_lt_floor _).le
    have hm_sq : (m : ℝ) = Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg m)).symm
    rw [div_eq_mul_inv]
    calc
      a * Real.sqrt (m : ℝ) + -(Real.sqrt (m : ℝ))⁻¹ =
          (a * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) - 1) * (Real.sqrt (m : ℝ))⁻¹ := by
        field_simp [hsq_pos.ne']
        ring
      _ = (a * (m : ℝ) - 1) * (Real.sqrt (m : ℝ))⁻¹ := by rw [← hm_sq]
      _ ≤ (example4T a m : ℝ) * (Real.sqrt (m : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right hfl (inv_nonneg.mpr hsq_pos.le)
  have h' : ∀ m : ℕ,
      CSSPair (rmCode (((m : ℤ) - 1) / 2 - example4T a m).toNat m) (rmCode (r₂' m) m) := by
    intro m
    by_cases hm32 : 32 ≤ m
    · have hr2 : r₂' m = example4R2 a m := ite_eq_left_iff.mpr fun hnot ↦ absurd hm32 hnot
      rw [hr2]
      exact example4_cssPair ha0 ha8 hm32
    · have hr2 : r₂' m = 0 := ite_eq_right_iff.mpr fun hle ↦ absurd hle hm32
      rw [hr2]
      exact rmCode_mono (Nat.zero_le _) m
  have hres :=
    tendsto_cssRate_csst_rmCode_of_tendsto_atTop_of_forall ht_top hr₁_nonneg hbound h'
  have hmain_ev : ∀ᶠ m : ℕ in atTop, ∃ hm : 32 ≤ m,
      IsCSSTCode (cssCodeOfPair (example4_cssPair ha0 ha8 hm)) ∧
      (cssCodeOfPair (example4_cssPair ha0 ha8 hm)).minDist = 2 ^ (example4R2 a m + 1) := by
    filter_upwards [eventually_ge_atTop 32, hr₁_nonneg, hr₂'_lt, hbound] with
      m hm32 hnn hlt hb
    have hr2 : r₂' m = example4R2 a m := ite_eq_left_iff.mpr fun hnot ↦ absurd hm32 hnot
    rw [hr2] at hlt hb
    have hparams := csst_rmCode_family_params (by omega : 1 ≤ m) (example4T a m)
      (example4R2 a m) hnn hlt.le hb
    exact ⟨hm32, hparams.1, hparams.2.2 hlt⟩
  have hrate_ev :
      (fun m : ℕ ↦
        if hm : 32 ≤ m then cssRate (cssCodeOfPair (example4_cssPair ha0 ha8 hm)) else 0)
        =ᶠ[atTop]
        fun m : ℕ ↦ cssRate (cssCodeOfPair (h' m)) := by
    filter_upwards [eventually_ge_atTop 32] with m hm32
    have hr2 : r₂' m = example4R2 a m := ite_eq_left_iff.mpr fun hnot ↦ absurd hm32 hnot
    split_ifs with hneg
    · simp only [cssRate_def, cssCodeOfPair_logicalQubits]
      rw [hr2]
    · exact absurd hm32 hneg
  exact ⟨hmain_ev, hres.2.congr' hrate_ev.symm⟩

/-- Diverging minimum distance in Example 4: for `0 < a < 1/8`, the minimum distance of the
CSS-T family grows as `2 ^ (example4R2 a m + 1) → ∞` as `m → ∞`. -/
theorem example4_tendsto_minDist {a : ℝ} (ha0 : 0 < a) (ha8 : a < 1 / 8) :
    Tendsto (fun m : ℕ ↦
      if hm : 32 ≤ m then (cssCodeOfPair (example4_cssPair ha0 ha8 hm)).minDist else 0)
      atTop atTop := by
  have hev := (example4_isCSST_and_tendsto_cssRate_zero ha0 ha8).1
  have hge : ∀ᶠ m : ℕ in atTop,
      example4R2 a m ≤
        if hm : 32 ≤ m then (cssCodeOfPair (example4_cssPair ha0 ha8 hm)).minDist else 0 := by
    filter_upwards [hev] with m ⟨hm, _, hd⟩
    simp only [hm, ↓reduceDIte, hd]
    exact (Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans
      (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.le_succ _))
  have hr2_top : Tendsto (example4R2 a) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    obtain ⟨N, hN⟩ := exists_nat_gt (((K : ℝ) + 1) / a)
    refine ⟨N, fun m hm ↦ ?_⟩
    have hm_real : ((K : ℝ) + 1) / a < (m : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hm)
    have ham : (K : ℝ) + 1 < a * (m : ℝ) := by
      rw [mul_comm]
      exact (div_lt_iff₀ ha0).mp hm_real
    have hfl : (K : ℝ) ≤ (example4T a m : ℝ) :=
      le_trans (by linarith) (Int.sub_one_lt_floor (a * (m : ℝ))).le
    have hK_le : (K : ℤ) ≤ example4T a m := Int.cast_le.mp (by exact_mod_cast hfl)
    rw [example4R2]
    split_ifs <;> omega
  exact tendsto_atTop_mono' atTop hge hr2_top

end Example4

section Theorem14DimensionNote

/-- Explicit unconditional counterexample at $m = 3, t = 0, r_2 = 0$ demonstrating that the logical
qubit dimension expression $\lfloor(m-1)/2\rfloor - t(m) - r_2(m)$ stated in Theorem 14
(`\label{t:css-t-family}`, `main-3.tex` lines 326 and 335) differs from the actual number of
logical qubits $\dim \mathrm{RM}(1, 3) - \dim \mathrm{RM}(0, 3) = 4 - 1 = 3$. -/
theorem theorem14_dimension_formula_counterexample :
    IsCSSTCode (cssCodeOfPair (rmCode_mono (Nat.zero_le 1) 3)) ∧
      (cssCodeOfPair (rmCode_mono (Nat.zero_le 1) 3)).logicalQubits = 3 ∧
      ((3 : ℤ) - 1) / 2 - 0 - 0 = 1 ∧
      ((cssCodeOfPair (rmCode_mono (Nat.zero_le 1) 3)).logicalQubits : ℤ) ≠
        ((3 : ℤ) - 1) / 2 - 0 - 0 := by
  let h : CSSPair (rmCode 1 3) (rmCode 0 3) := rmCode_mono (Nat.zero_le 1) 3
  have hcsst : IsCSSTCode (cssCodeOfPair h) := by
    have h' : CSSPair (rmCode (((3 : ℤ) - 1) / 2 - 0).toNat 3) (rmCode 0 3) := h
    exact (isCSSTCode_rmCode_iff (m := 3) (by omega) 0 0
      (by omega) (by omega)).mpr (by decide)
  have hq : (cssCodeOfPair h).logicalQubits = 3 := by
    rw [cssCodeOfPair_logicalQubits, finrank_rmCode, finrank_rmCode]
    decide
  refine ⟨hcsst, hq, by decide, ?_⟩
  rw [hq]
  decide

private def thm14WitnessT (m : ℕ) : ℤ :=
  ((Nat.sqrt m / 2 : ℕ) : ℤ)

private def thm14WitnessR2 (_ : ℕ) : ℕ :=
  0

private theorem thm14WitnessT_tendsto_atTop :
    Tendsto (fun m : ℕ ↦ (thm14WitnessT m : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨K, hK⟩ := exists_nat_ge B
  refine ⟨(2 * K) ^ 2, fun m hm ↦ ?_⟩
  have hsqrt : 2 * K ≤ Nat.sqrt m := Nat.le_sqrt'.mpr hm
  have hdiv : K ≤ Nat.sqrt m / 2 := by omega
  have hcast : (K : ℝ) ≤ ((Nat.sqrt m / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv
  simp only [thm14WitnessT, Int.cast_natCast]
  exact hK.trans hcast

private theorem thm14WitnessT_tendsto_div_sqrt :
    Tendsto (fun m : ℕ ↦ (thm14WitnessT m : ℝ) / Real.sqrt (m : ℝ)) atTop (nhds (1 / 2)) := by
  have hsqrt_top : Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_zero : Tendsto (fun m : ℕ ↦ (Real.sqrt (m : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_top
  have hlow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) - (Real.sqrt (m : ℝ))⁻¹)
      atTop (nhds (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hinv_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
    have hlt_sq : (m : ℝ) < ((Nat.sqrt m + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast Nat.lt_succ_sqrt' m
    have hsqrt_lt : Real.sqrt (m : ℝ) < (Nat.sqrt m : ℝ) + 1 := by
      have hlt' : Real.sqrt (m : ℝ) < ((Nat.sqrt m + 1 : ℕ) : ℝ) :=
        (Real.sqrt_lt' (by positivity)).mpr hlt_sq
      simpa [Nat.cast_add, Nat.cast_one] using hlt'
    have hdiv_ge : (Nat.sqrt m : ℝ) - 1 ≤ 2 * ((Nat.sqrt m / 2 : ℕ) : ℝ) := by
      have : Nat.sqrt m ≤ 2 * (Nat.sqrt m / 2) + 1 := by omega
      have h' : (Nat.sqrt m : ℝ) ≤ 2 * ((Nat.sqrt m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hnum : Real.sqrt (m : ℝ) - 2 ≤ 2 * (thm14WitnessT m : ℝ) := by
      simp only [thm14WitnessT, Int.cast_natCast]
      linarith
    rw [le_div_iff₀ hsq_pos, sub_mul, inv_mul_cancel₀ hsq_pos.ne']
    linarith
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
    have hle_sq : ((Nat.sqrt m : ℝ) ^ 2) ≤ (m : ℝ) := by exact_mod_cast Nat.sqrt_le' m
    have hsqrt_ge : (Nat.sqrt m : ℝ) ≤ Real.sqrt (m : ℝ) := Real.le_sqrt_of_sq_le hle_sq
    have hdiv_le : 2 * (thm14WitnessT m : ℝ) ≤ (Nat.sqrt m : ℝ) := by
      have : 2 * (Nat.sqrt m / 2) ≤ Nat.sqrt m := by omega
      simp only [thm14WitnessT, Int.cast_natCast]
      exact_mod_cast this
    rw [div_le_div_iff₀ hsq_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

private theorem thm14Witness_r1_nonneg (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ ((m : ℤ) - 1) / 2 - thm14WitnessT m := by
  simp only [thm14WitnessT]
  have hsq : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
  rcases (by omega : Nat.sqrt m ≤ 1 ∨ Nat.sqrt m = 2 ∨ 3 ≤ Nat.sqrt m) with h | h | h
  · have : Nat.sqrt m / 2 = 0 := by omega
    omega
  · have : 4 ≤ m := by nlinarith
    have : Nat.sqrt m / 2 = 1 := by omega
    omega
  · have : Nat.sqrt m + 2 ≤ m := by nlinarith
    omega

private theorem thm14Witness_r1_ge_one (m : ℕ) (hm : 5 ≤ m) :
    1 ≤ (((m : ℤ) - 1) / 2 - thm14WitnessT m).toNat := by
  simp only [thm14WitnessT]
  have hsq : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
  have hge2 : 2 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by omega)
  rcases (by omega : Nat.sqrt m = 2 ∨ Nat.sqrt m = 3 ∨ 4 ≤ Nat.sqrt m) with h | h | h
  · have : Nat.sqrt m / 2 = 1 := by omega
    omega
  · have : 9 ≤ m := by nlinarith
    have : Nat.sqrt m / 2 = 1 := by omega
    omega
  · have : Nat.sqrt m + 3 ≤ m := by nlinarith
    omega

/-- Standing-hypothesis non-vacuity witness for the `arXiv:2305.06423v2` statement of Theorem 14
(`\label{t:css-t-family}`, `main-3.tex` lines 324–335): taking
$t(m) = \lfloor \lfloor \sqrt{m} \rfloor / 2 \rfloor$ and $r_2(m) = 0$ satisfies
$\lim_{m \to \infty} t(m) = \infty$, $t(m)/\sqrt{m} \to 1/2 \ge 0$, all degree and CSS-T
hypotheses for every $m \ge 1$, yields a genuine CSS-T code for every $m \ge 1$, and strictly
disagrees with $\lfloor(m-1)/2\rfloor - t(m) - r_2(m)$ for every $m \ge 5$. -/
theorem theorem14_hypotheses_witness :
    ∃ (t : ℕ → ℤ) (r₂ : ℕ → ℕ),
      Tendsto (fun m : ℕ ↦ (t m : ℝ)) atTop atTop ∧
        (∃ c : ℝ, 0 ≤ c ∧
          Tendsto (fun m : ℕ ↦ (t m : ℝ) / Real.sqrt (m : ℝ)) atTop (nhds c)) ∧
        (∀ m : ℕ, 1 ≤ m → 0 ≤ ((m : ℤ) - 1) / 2 - t m) ∧
        (∀ m : ℕ, 1 ≤ m → r₂ m ≤ (((m : ℤ) - 1) / 2 - t m).toNat) ∧
        (∀ m : ℕ, 1 ≤ m →
          if Even m then (r₂ m : ℤ) ≤ 2 * t m + 1 else (r₂ m : ℤ) ≤ 2 * t m) ∧
        (∀ m : ℕ, 1 ≤ m →
          ∃ h : CSSPair (rmCode (((m : ℤ) - 1) / 2 - t m).toNat m) (rmCode (r₂ m) m),
            IsCSSTCode (cssCodeOfPair h)) ∧
        (∀ m : ℕ, 5 ≤ m →
          ∃ h : CSSPair (rmCode (((m : ℤ) - 1) / 2 - t m).toNat m) (rmCode (r₂ m) m),
            IsCSSTCode (cssCodeOfPair h) ∧
              ((cssCodeOfPair h).logicalQubits : ℤ) ≠
                ((m : ℤ) - 1) / 2 - t m - (r₂ m : ℤ)) := by
  refine ⟨thm14WitnessT, thm14WitnessR2, thm14WitnessT_tendsto_atTop,
    ⟨1 / 2, by norm_num, thm14WitnessT_tendsto_div_sqrt⟩, thm14Witness_r1_nonneg,
    fun _ _ ↦ Nat.zero_le _, ?_, ?_, ?_⟩
  · intro m _
    simp only [thm14WitnessR2, thm14WitnessT, Nat.cast_zero]
    split_ifs <;> omega
  · intro m hm
    have hnn := thm14Witness_r1_nonneg m hm
    have hr2 : thm14WitnessR2 m ≤ (((m : ℤ) - 1) / 2 - thm14WitnessT m).toNat := Nat.zero_le _
    have hb : if Even m then (thm14WitnessR2 m : ℤ) ≤ 2 * thm14WitnessT m + 1
        else (thm14WitnessR2 m : ℤ) ≤ 2 * thm14WitnessT m := by
      simp only [thm14WitnessR2, thm14WitnessT, Nat.cast_zero]
      split_ifs <;> omega
    exact ⟨rmCode_mono hr2 m,
      (csst_rmCode_family_params hm (thm14WitnessT m) (thm14WitnessR2 m) hnn hr2 hb).1⟩
  · intro m hm5
    have hm1 : 1 ≤ m := by omega
    have hnn := thm14Witness_r1_nonneg m hm1
    have hr2 : thm14WitnessR2 m ≤ (((m : ℤ) - 1) / 2 - thm14WitnessT m).toNat := Nat.zero_le _
    have hb : if Even m then (thm14WitnessR2 m : ℤ) ≤ 2 * thm14WitnessT m + 1
        else (thm14WitnessR2 m : ℤ) ≤ 2 * thm14WitnessT m := by
      simp only [thm14WitnessR2, thm14WitnessT, Nat.cast_zero]
      split_ifs <;> omega
    have hparams :=
      csst_rmCode_family_params hm1 (thm14WitnessT m) (thm14WitnessR2 m) hnn hr2 hb
    refine ⟨rmCode_mono hr2 m, hparams.1, ?_⟩
    have hr1_ge : 1 ≤ (((m : ℤ) - 1) / 2 - thm14WitnessT m).toNat :=
      thm14Witness_r1_ge_one m hm5
    have h1_mem : 1 ∈ Finset.Ioc (thm14WitnessR2 m)
        (((m : ℤ) - 1) / 2 - thm14WitnessT m).toNat := by
      simp only [thm14WitnessR2, Finset.mem_Ioc]
      omega
    have hchoose_le : m.choose 1 ≤
        ∑ i ∈ Finset.Ioc (thm14WitnessR2 m)
          (((m : ℤ) - 1) / 2 - thm14WitnessT m).toNat, m.choose i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h1_mem
    rw [hparams.2.1]
    rw [Nat.choose_one_right] at hchoose_le
    have ht0 : 0 ≤ thm14WitnessT m := by
      simp only [thm14WitnessT]
      exact Int.natCast_nonneg _
    omega

/-- Disproof under standard Lean axioms of the universally quantified logical qubit dimension
formula $\lfloor(m-1)/2\rfloor - t(m) - r_2(m)$ stated in Theorem 14 (`\label{t:css-t-family}`,
`main-3.tex` lines 326 and 335), even under all `arXiv:2305.06423v2` hypotheses including
$\lim_{m \to \infty} t(m) = \infty$. Instantiating with
$t(m) = \lfloor \lfloor \sqrt{m} \rfloor / 2 \rfloor$ and $r_2(m) = 0$ at $m = 5$ gives
$t(5) = 1$, $r_1(5) = 1$, $r_2(5) = 0$, and $5$ logical qubits instead of $1$. -/
theorem theorem14_dimension_formula_disproof :
    ¬ (∀ (t : ℕ → ℤ) (r₂ : ℕ → ℕ),
        Tendsto (fun m : ℕ ↦ (t m : ℝ)) atTop atTop →
        (∃ c : ℝ, 0 ≤ c ∧
          Tendsto (fun m : ℕ ↦ (t m : ℝ) / Real.sqrt (m : ℝ)) atTop (nhds c)) →
        (∀ m : ℕ, 1 ≤ m → 0 ≤ ((m : ℤ) - 1) / 2 - t m) →
        ∀ (hr : ∀ m : ℕ, 1 ≤ m → r₂ m ≤ (((m : ℤ) - 1) / 2 - t m).toNat),
        (∀ m : ℕ, 1 ≤ m →
          if Even m then (r₂ m : ℤ) ≤ 2 * t m + 1 else (r₂ m : ℤ) ≤ 2 * t m) →
        ∀ (m : ℕ) (hm : 1 ≤ m),
          ((cssCodeOfPair (rmCode_mono (hr m hm) m)).logicalQubits : ℤ) =
            ((m : ℤ) - 1) / 2 - t m - (r₂ m : ℤ)) := by
  intro hfalse
  have hr : ∀ m : ℕ, 1 ≤ m →
      thm14WitnessR2 m ≤ (((m : ℤ) - 1) / 2 - thm14WitnessT m).toNat := fun _ _ ↦ Nat.zero_le _
  have hb : ∀ m : ℕ, 1 ≤ m →
      if Even m then (thm14WitnessR2 m : ℤ) ≤ 2 * thm14WitnessT m + 1
      else (thm14WitnessR2 m : ℤ) ≤ 2 * thm14WitnessT m := by
    intro m _
    simp only [thm14WitnessR2, thm14WitnessT, Nat.cast_zero]
    split_ifs <;> omega
  have heq5 := hfalse thm14WitnessT thm14WitnessR2 thm14WitnessT_tendsto_atTop
    ⟨1 / 2, by norm_num, thm14WitnessT_tendsto_div_sqrt⟩ thm14Witness_r1_nonneg hr hb 5
    (by omega)
  let h5 : CSSPair (rmCode (((5 : ℤ) - 1) / 2 - thm14WitnessT 5).toNat 5)
      (rmCode (thm14WitnessR2 5) 5) := rmCode_mono (hr 5 (by omega)) 5
  change ((cssCodeOfPair h5).logicalQubits : ℤ) = _ at heq5
  have hsqrt5 : Nat.sqrt 5 = 2 := by
    have h1 : 2 ≤ Nat.sqrt 5 := Nat.le_sqrt.mpr (by decide)
    have h2 : Nat.sqrt 5 * Nat.sqrt 5 ≤ 5 := Nat.sqrt_le 5
    nlinarith
  have hr1_5 : (((5 : ℤ) - 1) / 2 - thm14WitnessT 5).toNat = 1 := by
    simp only [thm14WitnessT, hsqrt5]
    decide
  have hq5 : (cssCodeOfPair h5).logicalQubits = 5 := by
    rw [cssCodeOfPair_logicalQubits, hr1_5, finrank_rmCode, finrank_rmCode]
    simp only [thm14WitnessR2]
    decide
  rw [hq5] at heq5
  simp only [thm14WitnessT, thm14WitnessR2, hsqrt5] at heq5
  omega

end Theorem14DimensionNote

end Papers.arxiv_2305_06423
