module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasushi Ieno, "Research for a set of
   particular primitive Pythagorean triples", arXiv:2310.06060 (v1),
   https://arxiv.org/abs/2310.06060v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06060.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameter Classification of Primitive Pythagorean Triples of Leg Difference 7

Formalizes Section 2 of Yasushi Ieno, *Research for a set of particular primitive Pythagorean
triples* (`arXiv:2310.06060v1`), classifying positive primitive Pythagorean triples `(x, y, z)`
with `y = x + 7` via `seqA` (`5, 13, ...`) and `seqB` (`5, 17, ...`).

## Main declarations

* `Papers.arxiv_2310_06060.IsDiffSevenPrimitiveTriple.exists_euclid_cases`,
  `Papers.arxiv_2310_06060.isDiffSevenPrimitiveTriple_of_genPell_seven`: Pell reduction.
* `Papers.arxiv_2310_06060.mem_fundamental_domain_genPell_seven_iff`,
  `Papers.arxiv_2310_06060.pos_genPell_seven_iff_mem_param_orbits`,
  `Papers.arxiv_2310_06060.zsqrtdA_ne_zsqrtdB`: fundamental-domain and positive-orbit structure.
* `Papers.arxiv_2310_06060.isDiffSevenPrimitiveTriple_iff_mem_orbits`,
  `Papers.arxiv_2310_06060.diffSevenHypotenuseSet_eq_union`,
  `Papers.arxiv_2310_06060.disjoint_seqA_seqB_sets`: hypotenuse recurrences and classification.

## Source correspondence

* `pythagorean_seven.tex`, Section 2, L249–442, Eqs. (10)–(23).

## Formalization Notes

* Counterexamples for `L253`, `L320`, `L351`, `L373`, and `L427`.
-/

public section

namespace Papers.arxiv_2310_06060

/-! ### 2.1 Euclid Parametrization and Reduction to `p^2 - 2 q^2 = ±7` -/

private lemma sq_emod_two_eq_emod_two (a : ℤ) : a ^ 2 % 2 = a % 2 := by
  rw [sq, Int.mul_emod]; rcases Int.emod_two_eq_zero_or_one a with h | h <;> rw [h] <;> decide

private lemma sq_pm_sq_emod_two {r s : ℤ} (hpar : (r + s) % 2 = 1) :
    (r ^ 2 + s ^ 2) % 2 = 1 ∧ (r ^ 2 - s ^ 2) % 2 = 1 := by
  rcases Int.emod_two_eq_zero_or_one r with hr | hr <;>
    rcases Int.emod_two_eq_zero_or_one s with hs | hs <;>
    [omega; simp [Int.add_emod, Int.sub_emod, hr, hs];
     simp [Int.add_emod, Int.sub_emod, hr, hs]; omega]

/-- Under `(r + s) % 2 = 1`, `gcd(r, s) = 1` iff `gcd(r^2 - s^2, 2rs, r^2 + s^2) = 1` (`L251`). -/
theorem gcd_eq_one_iff_gcd_euclid_triple_eq_one {r s : ℤ} (hpar : (r + s) % 2 = 1) :
    Int.gcd r s = 1 ↔
      Int.gcd (Int.gcd (r ^ 2 - s ^ 2) (2 * r * s) : ℤ) (r ^ 2 + s ^ 2) = 1 := by
  refine ⟨fun hcop ↦ ?_, fun h3 ↦ ?_⟩
  · set g : ℕ := Int.gcd (Int.gcd (r ^ 2 - s ^ 2) (2 * r * s) : ℤ) (r ^ 2 + s ^ 2)
    have hg_sub : (g : ℤ) ∣ r ^ 2 - s ^ 2 :=
      dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
    have hg_add : (g : ℤ) ∣ r ^ 2 + s ^ 2 := Int.gcd_dvd_right _ _
    have hg_2r : (g : ℤ) ∣ 2 * r ^ 2 := by
      rw [show 2 * r ^ 2 = (r ^ 2 + s ^ 2) + (r ^ 2 - s ^ 2) by ring]; exact dvd_add hg_add hg_sub
    have hg_2s : (g : ℤ) ∣ 2 * s ^ 2 := by
      rw [show 2 * s ^ 2 = (r ^ 2 + s ^ 2) - (r ^ 2 - s ^ 2) by ring]; exact dvd_sub hg_add hg_sub
    obtain ⟨u, v, huv⟩ := (Int.isCoprime_iff_gcd_eq_one.mpr hcop).pow (m := 2) (n := 2)
    have hg2_int : (g : ℤ) ∣ 2 := by
      rw [show (2 : ℤ) = u * (2 * r ^ 2) + v * (2 * s ^ 2) by linear_combination -2 * huv]
      exact dvd_add (hg_2r.mul_left u) (hg_2s.mul_left v)
    have hg2 : g ∣ 2 := Int.natCast_dvd_natCast.mp hg2_int
    have hle : g ≤ 2 := Nat.le_of_dvd (by decide) hg2
    have hpos : 0 < g := Nat.pos_of_dvd_of_pos hg2 (by decide)
    have hodd := (sq_pm_sq_emod_two hpar).1
    rcases (by omega : g = 1 ∨ g = 2) with hg1 | hg2_eq
    · exact hg1
    · rw [hg2_eq] at hg_add; obtain ⟨k, hk⟩ := hg_add; omega
  · have hdr : (Int.gcd r s : ℤ) ∣ r := Int.gcd_dvd_left r s
    have hds : (Int.gcd r s : ℤ) ∣ s := Int.gcd_dvd_right r s
    have hd_gcd : (Int.gcd r s : ℤ) ∣
        (Int.gcd (Int.gcd (r ^ 2 - s ^ 2) (2 * r * s) : ℤ) (r ^ 2 + s ^ 2) : ℤ) :=
      Int.dvd_coe_gcd (Int.dvd_coe_gcd (dvd_sub (hdr.pow two_ne_zero) (hds.pow two_ne_zero))
        ((hdr.mul_left 2).mul_right s)) (dvd_add (hdr.pow two_ne_zero) (hds.pow two_ne_zero))
    rw [h3, Nat.cast_one] at hd_gcd
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hd_gcd)

/-- Forward Euclid parametrization for `IsDiffSevenPrimitiveTriple m (m + 7) c` (`L251–270`). -/
theorem IsDiffSevenPrimitiveTriple.exists_euclid_cases {m c : ℤ}
    (h : IsDiffSevenPrimitiveTriple m (m + 7) c) :
    ∃ r s : ℤ, 0 < s ∧ s < r ∧ Int.gcd r s = 1 ∧ (r + s) % 2 = 1 ∧ c = r ^ 2 + s ^ 2 ∧
      ((Even m ∧ m = 2 * r * s ∧ m + 7 = r ^ 2 - s ^ 2 ∧ r ^ 2 - s ^ 2 - 2 * r * s = 7) ∨
        (Odd m ∧ m = r ^ 2 - s ^ 2 ∧ m + 7 = 2 * r * s ∧ r ^ 2 - s ^ 2 - 2 * r * s = -7)) ∧
      0 < r - s ∧
      (Pell.IsGenPellSolution 2 7 (r - s) s ∨ Pell.IsGenPellSolution 2 (-7) (r - s) s) := by
  obtain ⟨r, s, hs, hsr, hcop, hpar, hcases, hc⟩ :=
    PythagoreanTriple.isPosPrimitive_iff_euclid.mp (isDiffSevenPrimitiveTriple_iff.mp h).1
  have hid : (r - s) ^ 2 - 2 * s ^ 2 = r ^ 2 - s ^ 2 - 2 * r * s := by ring
  refine ⟨r, s, hs, hsr, hcop, hpar, hc, ?_, by omega, ?_⟩ <;>
    rcases hcases with ⟨hm, hm7⟩ | ⟨hm, hm7⟩
  · exact Or.inr ⟨Int.odd_iff.mpr (hm ▸ (sq_pm_sq_emod_two hpar).2), hm, hm7, by linarith⟩
  · exact Or.inl ⟨⟨r * s, by linarith⟩, hm, hm7, by linarith⟩
  · exact Or.inr (Pell.isGenPellSolution_iff.mpr (by linarith))
  · exact Or.inl (Pell.isGenPellSolution_iff.mpr (by linarith))

/-- Counterexample to the sign typo in the odd-`m` case (`L253`) at `(r, s, m) = (3, 2, 5)`. -/
theorem errata_sec2_L253_counterexample :
    IsDiffSevenPrimitiveTriple 5 12 13 ∧ Odd (5 : ℤ) ∧ (5 : ℤ) = 3 ^ 2 - 2 ^ 2 ∧
      (5 : ℤ) + 7 = 2 * 3 * 2 ∧ (5 : ℤ) ≠ 2 * (3 : ℤ) * 2 + 7 := by
  rw [isDiffSevenPrimitiveTriple_iff_spec]
  exact ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, ⟨2, by decide⟩,
    by decide, by decide, by decide⟩

private lemma gcd_eq_one_and_odd_of_genPell_seven {p q : ℤ}
    (hsol : Pell.IsGenPellSolution 2 7 p q ∨ Pell.IsGenPellSolution 2 (-7) p q) :
    Int.gcd p q = 1 ∧ Odd p := by
  rw [Pell.isGenPellSolution_iff, Pell.isGenPellSolution_iff] at hsol
  refine ⟨?_, by rw [Int.odd_iff, ← sq_emod_two_eq_emod_two]; rcases hsol with h | h <;> omega⟩
  have hdsq : (Int.gcd p q : ℤ) ^ 2 ∣ p ^ 2 - 2 * q ^ 2 :=
    dvd_sub (pow_dvd_pow_of_dvd (Int.gcd_dvd_left p q) 2)
      ((pow_dvd_pow_of_dvd (Int.gcd_dvd_right p q) 2).mul_left 2)
  have hd7 : (Int.gcd p q : ℤ) ^ 2 ∣ 7 := by
    rcases hsol with h7 | hm7 <;> [rwa [h7] at hdsq; (rw [hm7] at hdsq; exact dvd_neg.mp hdsq)]
  have hnat : Int.gcd p q ^ 2 ∣ 7 := Int.natCast_dvd_natCast.mp (by simpa using hd7)
  have hd_le : Int.gcd p q ≤ 2 := by nlinarith [Nat.le_of_dvd (by decide) hnat]
  rcases (by omega : Int.gcd p q = 0 ∨ Int.gcd p q = 1 ∨ Int.gcd p q = 2) with h0 | h1 | h2
  · rw [h0] at hnat; norm_num at hnat
  · exact h1
  · rw [h2] at hnat; norm_num at hnat

/-- Converse reduction from `p^2 - 2 q^2 = ±7` (`p, q > 0`) to `IsDiffSevenPrimitiveTriple`. -/
theorem isDiffSevenPrimitiveTriple_of_genPell_seven {p q : ℤ} (hp : 0 < p) (hq : 0 < q)
    (hsol : Pell.IsGenPellSolution 2 7 p q ∨ Pell.IsGenPellSolution 2 (-7) p q) :
    Int.gcd p q = 1 ∧ Odd p ∧ 0 < q ∧ q < p + q ∧ Int.gcd (p + q) q = 1 ∧
      ((p + q) + q) % 2 = 1 ∧ IsDiffSevenPrimitiveTriple
        (euclidMinLeg (p + q) q) (euclidMaxLeg (p + q) q) (euclidHyp (p + q) q) := by
  obtain ⟨hcop, hodd⟩ := gcd_eq_one_and_odd_of_genPell_seven hsol
  have hcop_rs : Int.gcd (p + q) q = 1 := by simpa [Int.gcd_add_self_right] using hcop
  have hodd_mod : p % 2 = 1 := Int.odd_iff.mp hodd
  have hpar_rs : ((p + q) + q) % 2 = 1 := by omega
  refine ⟨hcop, hodd, hq, by omega, hcop_rs, hpar_rs, ?_⟩; rw [isDiffSevenPrimitiveTriple_iff]
  have hprim_odd := PythagoreanTriple.isPosPrimitive_euclid_odd_left hq (by omega) hcop_rs hpar_rs
  have hdiff := euclidMaxLeg_sub_euclidMinLeg (p + q) q
  rw [show (p + q) - q = p by ring] at hdiff
  have habs : |p ^ 2 - 2 * q ^ 2| = 7 := by
    rcases hsol with h7 | hm7 <;> rw [Pell.isGenPellSolution_iff] at * <;> simp [*]
  rw [habs] at hdiff; refine ⟨?_, by linarith⟩
  rw [euclidMinLeg_apply, euclidMaxLeg_apply, euclidHyp_apply]
  rcases le_total ((p + q) ^ 2 - q ^ 2) (2 * (p + q) * q) with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]; exact hprim_odd
  · rw [min_eq_right hle, max_eq_left hle]; exact hprim_odd.symm

/-! ### 2.2 Parameter Orbits, Concrete Initial Values, and Signed Pell Identities -/

private lemma seedA_eq : seedA = ⟨3, -1⟩ := Zsqrtd.ext seedA_re seedA_im
private lemma seedB_eq : seedB = ⟨-1, 2⟩ := Zsqrtd.ext seedB_re seedB_im
private lemma zsqrtdA_one : zsqrtdA 1 = ⟨1, 2⟩ := by
  rw [zsqrtdA_def, zpow_one, seedA_eq, pellUnit_val]; ext <;> decide
private lemma zsqrtdA_two : zsqrtdA 2 = ⟨5, 3⟩ := by
  rw [show zsqrtdA 2 = zsqrtdA (1 + 1) from rfl, zsqrtdA_add_one, zsqrtdA_one, pellUnit_val]
  ext <;> decide
private lemma zsqrtdB_one : zsqrtdB 1 = ⟨3, 1⟩ := by
  rw [zsqrtdB_def, zpow_one, seedB_eq, pellUnit_val]; ext <;> decide
private lemma zsqrtdB_two : zsqrtdB 2 = ⟨5, 4⟩ := by
  rw [show zsqrtdB 2 = zsqrtdB (1 + 1) from rfl, zsqrtdB_add_one, zsqrtdB_one, pellUnit_val]
  ext <;> decide

/-- Initial parameter values `(p_k, q_k)` and `(r_k, s_k)` at `k = 0, 1, 2` (`a_1 = 13`). -/
theorem paramA_initial_values :
    (paramPA 0, paramQA 0) = (3, -1) ∧ (paramPA 1, paramQA 1) = (1, 2) ∧
      (paramPA 2, paramQA 2) = (5, 3) ∧ (paramRA 1, paramSA 1) = (3, 2) ∧
      (paramRA 2, paramSA 2) = (8, 3) := by simp [zsqrtdA_one, zsqrtdA_two]

/-- Initial parameter values `(p_k, q_k)` and `(r_k, s_k)` at `k = 0, 1, 2` (`b_1 = 17`). -/
theorem paramB_initial_values :
    (paramPB 0, paramQB 0) = (-1, 2) ∧ (paramPB 1, paramQB 1) = (3, 1) ∧
      (paramPB 2, paramQB 2) = (5, 4) ∧ (paramRB 1, paramSB 1) = (4, 1) ∧
      (paramRB 2, paramSB 2) = (9, 4) := by simp [zsqrtdB_one, zsqrtdB_two]

private lemma one_add_sqrt_two_pos : 0 < 1 + Real.sqrt 2 := by positivity
private lemma one_lt_one_add_sqrt_two : 1 < 1 + Real.sqrt 2 := by
  linarith [show (0 : ℝ) < Real.sqrt 2 by positivity]

/-- Real embedding expansions for `zsqrtdA k` (`Eq. (13)`). -/
theorem realEmbed_zsqrtdA_eq (k : ℤ) :
    realEmbed (zsqrtdA k) = (1 + Real.sqrt 2) ^ (k - 1) * (1 + 2 * Real.sqrt 2) ∧
      realEmbed (zsqrtdA k) = (1 + Real.sqrt 2) ^ k * (3 - Real.sqrt 2) := by
  have h0 : realEmbed (zsqrtdA k) = (1 + Real.sqrt 2) ^ k * (3 - Real.sqrt 2) := by
    rw [zsqrtdA_def, map_mul, realEmbed_pellUnit_zpow, realEmbed_apply, seedA_re, seedA_im]
    push_cast; ring
  refine ⟨?_, h0⟩; rw [h0, show (1 + Real.sqrt 2) ^ k =
      (1 + Real.sqrt 2) ^ (k - 1) * (1 + Real.sqrt 2) by
    rw [← zpow_add_one₀ one_add_sqrt_two_pos.ne', sub_add_cancel]]
  linear_combination -(1 + Real.sqrt 2) ^ (k - 1) * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))

/-- Real embedding expansions for `zsqrtdB k` (`Eq. (14)`). -/
theorem realEmbed_zsqrtdB_eq (k : ℤ) :
    realEmbed (zsqrtdB k) = (1 + Real.sqrt 2) ^ (k - 1) * (3 + Real.sqrt 2) ∧
      realEmbed (zsqrtdB k) = (1 + Real.sqrt 2) ^ k * (-1 + 2 * Real.sqrt 2) := by
  have h0 : realEmbed (zsqrtdB k) = (1 + Real.sqrt 2) ^ k * (-1 + 2 * Real.sqrt 2) := by
    rw [zsqrtdB_def, map_mul, realEmbed_pellUnit_zpow, realEmbed_apply, seedB_re, seedB_im]
    push_cast; ring
  refine ⟨?_, h0⟩; rw [h0, show (1 + Real.sqrt 2) ^ k =
      (1 + Real.sqrt 2) ^ (k - 1) * (1 + Real.sqrt 2) by
    rw [← zpow_add_one₀ one_add_sqrt_two_pos.ne', sub_add_cancel]]
  linear_combination 2 * (1 + Real.sqrt 2) ^ (k - 1) * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))

/-- Signed generalized Pell identity `p_k^2 - 2 q_k^2 = 7 (-1)^|k|` (`Eq. (15)`) for `zsqrtdA`. -/
theorem paramPA_sq_sub_two_paramQA_sq (k : ℤ) :
    paramPA k ^ 2 - 2 * paramQA k ^ 2 = 7 * (-1 : ℤ) ^ k.natAbs := by
  have hnorm : Zsqrtd.norm (zsqrtdA k) = 7 * (-1 : ℤ) ^ k.natAbs := by
    rw [zsqrtdA_def, Zsqrtd.norm_mul, norm_seedA, norm_pellUnit_zpow]
  rw [Zsqrtd.norm_def] at hnorm; simp only [paramPA_apply, paramQA_apply]; linear_combination hnorm

/-- Signed generalized Pell identity `p_k^2 - 2 q_k^2 = -7 (-1)^|k|` (`Eq. (16)`) for `zsqrtdB`. -/
theorem paramPB_sq_sub_two_paramQB_sq (k : ℤ) :
    paramPB k ^ 2 - 2 * paramQB k ^ 2 = -7 * (-1 : ℤ) ^ k.natAbs := by
  have hnorm : Zsqrtd.norm (zsqrtdB k) = -7 * (-1 : ℤ) ^ k.natAbs := by
    rw [zsqrtdB_def, Zsqrtd.norm_mul, norm_seedB, norm_pellUnit_zpow]
  rw [Zsqrtd.norm_def] at hnorm; simp only [paramPB_apply, paramQB_apply]; linear_combination hnorm

/-- Counterexample to the swapped sign assignment (`L320`) at `k = 1`. -/
theorem errata_sec2_L320_counterexample :
    paramPA 1 ^ 2 - 2 * paramQA 1 ^ 2 ≠ -7 * (-1 : ℤ) ^ 1 ∧
      paramPB 1 ^ 2 - 2 * paramQB 1 ^ 2 ≠ 7 * (-1 : ℤ) ^ 1 := by simp [zsqrtdA_one, zsqrtdB_one]

/-! ### 2.3 Unit Scaling and Five-Quadrant Fundamental-Domain Classification -/

/-- Multiplying or dividing `x + √2 y` by `1 + √2` negates `x^2 - 2 y^2` (`L331–333`). -/
theorem pellUnit_step_and_norm_flip (x y : ℤ) :
    (⟨x, y⟩ : ℤ√2) * (pellUnit : ℤ√2) = ⟨x + 2 * y, x + y⟩ ∧
      (⟨x, y⟩ : ℤ√2) * ((pellUnit⁻¹ : (ℤ√2)ˣ) : ℤ√2) = ⟨-x + 2 * y, x - y⟩ ∧
      (x + 2 * y) ^ 2 - 2 * (x + y) ^ 2 = -(x ^ 2 - 2 * y ^ 2) ∧
      (-x + 2 * y) ^ 2 - 2 * (x - y) ^ 2 = -(x ^ 2 - 2 * y ^ 2) := by
  refine ⟨?_, ?_, by ring, by ring⟩
  · simp only [pellUnit_val, Zsqrtd.ext_iff, Zsqrtd.re_mul, Zsqrtd.im_mul]; constructor <;> ring
  · simp only [pellUnit_inv_val, Zsqrtd.ext_iff, Zsqrtd.re_mul, Zsqrtd.im_mul]; constructor <;> ring

/-- Unit-power scaling identities `(18)` and `(19)` preserving `|Zsqrtd.norm z|`. -/
theorem realEmbed_and_abs_norm_pellUnit_scaling (z : ℤ√2) (s t : ℕ) (m : ℤ) :
    realEmbed (((pellUnit ^ (s : ℤ) : (ℤ√2)ˣ) : ℤ√2) * z) =
        (1 + Real.sqrt 2) ^ s * realEmbed z ∧
      realEmbed (z * ((pellUnit ^ (-(t : ℤ)) : (ℤ√2)ˣ) : ℤ√2)) =
        realEmbed z / (1 + Real.sqrt 2) ^ t ∧
      |Zsqrtd.norm (z * ((pellUnit ^ m : (ℤ√2)ˣ) : ℤ√2))| = |Zsqrtd.norm z| :=
  ⟨by rw [map_mul, realEmbed_pellUnit_zpow, zpow_natCast],
   by rw [map_mul, realEmbed_pellUnit_zpow, zpow_neg, zpow_natCast, div_eq_mul_inv],
   by rw [Zsqrtd.norm_mul, norm_pellUnit_zpow, abs_mul, abs_pow, abs_neg, abs_one,
     one_pow, mul_one]⟩

/-- Every `z ∈ ℤ√2` with `0 < realEmbed z` scales by `pellUnit ^ (-m)` into `[1 + √2, 3 + 2√2]`. -/
theorem exists_pellUnit_zpow_mem_fundamental_domain {z : ℤ√2} (hz : 0 < realEmbed z) :
    ∃ m : ℤ, 1 + Real.sqrt 2 ≤ realEmbed (z * ((pellUnit ^ (-m) : (ℤ√2)ˣ) : ℤ√2)) ∧
      realEmbed (z * ((pellUnit ^ (-m) : (ℤ√2)ˣ) : ℤ√2)) ≤ 3 + 2 * Real.sqrt 2 := by
  set u : ℝ := 1 + Real.sqrt 2; have hu0 : 0 < u := one_add_sqrt_two_pos
  have hlog : 0 < Real.log u := Real.log_pos one_lt_one_add_sqrt_two
  let m : ℤ := ⌊Real.log (realEmbed z) / Real.log u⌋ - 1
  have hm_lo : ((m + 1 : ℤ) : ℝ) * Real.log u ≤ Real.log (realEmbed z) := by
    rw [← le_div_iff₀ hlog]; simpa [m] using Int.floor_le (Real.log (realEmbed z) / Real.log u)
  have hm_hi : Real.log (realEmbed z) ≤ ((m + 2 : ℤ) : ℝ) * Real.log u := by
    apply le_of_lt; rw [← div_lt_iff₀ hlog]
    convert Int.lt_floor_add_one (Real.log (realEmbed z) / Real.log u) using 1
    dsimp [m]; push_cast; ring
  have hpow_lo : u ^ (m + 1) ≤ realEmbed z := by
    rwa [← Real.log_le_log_iff (zpow_pos hu0 _) hz, Real.log_zpow]
  have hpow_hi : realEmbed z ≤ u ^ (m + 2) := by
    rwa [← Real.log_le_log_iff hz (zpow_pos hu0 _), Real.log_zpow]
  have hum : 0 ≤ u ^ (-m) := zpow_nonneg hu0.le (-m)
  refine ⟨m, ?_, ?_⟩ <;> rw [map_mul, realEmbed_pellUnit_zpow]
  · calc 1 + Real.sqrt 2 = u ^ (m + 1) * u ^ (-m) := by
          rw [← zpow_add₀ hu0.ne', show m + 1 + -m = (1 : ℤ) by ring, zpow_one]
      _ ≤ realEmbed z * u ^ (-m) := mul_le_mul_of_nonneg_right hpow_lo hum
  · calc realEmbed z * u ^ (-m) ≤ u ^ (m + 2) * u ^ (-m) := mul_le_mul_of_nonneg_right hpow_hi hum
      _ = 3 + 2 * Real.sqrt 2 := by
          rw [← zpow_add₀ hu0.ne', show m + 2 + -m = (2 : ℤ) by ring, zpow_two]
          dsimp [u]; linear_combination (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))

private lemma sqrt_two_bounds : (141 / 100 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (142 / 100 : ℝ) :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

/-- First-quadrant odd-`p` candidates in `[1 + √2, 3 + 2√2]` (`L349–351`). -/
theorem mem_fundamental_candidates_of_pos_quadrant {p q : ℤ} (hp : 0 < p) (hq : 0 < q)
    (hodd : Odd p) (hlo : 1 + Real.sqrt 2 ≤ (p : ℝ) + Real.sqrt 2 * q)
    (hhi : (p : ℝ) + Real.sqrt 2 * q ≤ 3 + 2 * Real.sqrt 2) :
    (p, q) ∈ ({(1, 1), (3, 1), (1, 2), (3, 2), (1, 3)} : Set (ℤ × ℤ)) := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_two_bounds; have hq_ge : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hsq_q := mul_le_mul_of_nonneg_right hs_lo.le (by linarith : (0 : ℝ) ≤ q)
  have hp_lt5 : p < 5 := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
  have hp_mod : p % 2 = 1 := Int.odd_iff.mp hodd
  rcases (by omega : p = 1 ∨ p = 3) with rfl | rfl
  · have hq_lt4 : q < 4 := (Int.cast_lt (R := ℝ)).mp (by push_cast at hhi ⊢; linarith)
    rcases (by omega : q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl <;> simp
  · have hq_lt3 : q < 3 := (Int.cast_lt (R := ℝ)).mp (by push_cast at hhi ⊢; linarith)
    rcases (by omega : q = 1 ∨ q = 2) with rfl | rfl <;> simp

/-- Verification of the fifth first-quadrant candidate `(p, q) = (1, 3)` (`L351`). -/
theorem errata_sec2_L351_fifth_candidate :
    1 + Real.sqrt 2 ≤ (1 : ℝ) + Real.sqrt 2 * 3 ∧
      (1 : ℝ) + Real.sqrt 2 * 3 ≤ 3 + 2 * Real.sqrt 2 ∧ (1 : ℤ) ^ 2 - 2 * 3 ^ 2 = -17 ∧
      (1 : ℤ) ^ 2 - 2 * 3 ^ 2 ≠ 7 ∧ (1 : ℤ) ^ 2 - 2 * 3 ^ 2 ≠ -7 := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_two_bounds
  exact ⟨by linarith, by linarith, by decide, by decide, by decide⟩

/-- First-quadrant fundamental-domain solutions (`L353`) are `(1, 2)` and `(3, 1)`. -/
theorem eq_one_two_or_three_one_of_pos_quadrant {p q : ℤ} (hp : 0 < p) (hq : 0 < q)
    (hlo : 1 + Real.sqrt 2 ≤ (p : ℝ) + Real.sqrt 2 * q)
    (hhi : (p : ℝ) + Real.sqrt 2 * q ≤ 3 + 2 * Real.sqrt 2)
    (hsol : p ^ 2 - 2 * q ^ 2 = 7 ∨ p ^ 2 - 2 * q ^ 2 = -7) :
    (p, q) = (1, 2) ∨ (p, q) = (3, 1) := by
  have hodd := (gcd_eq_one_and_odd_of_genPell_seven
    (by simpa [Pell.isGenPellSolution_iff] using hsol)).2
  have hmem := mem_fundamental_candidates_of_pos_quadrant hp hq hodd hlo hhi
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    [omega; exact Or.inr rfl; exact Or.inl rfl; omega; omega]

/-- Axis exclusion (`p = 0 ∨ q = 0`, `L355–357`). -/
theorem not_genPell_seven_of_eq_zero {p q : ℤ} (hz : p = 0 ∨ q = 0) :
    p ^ 2 - 2 * q ^ 2 ≠ 7 ∧ p ^ 2 - 2 * q ^ 2 ≠ -7 := by
  rcases hz with rfl | rfl
  · omega
  · refine ⟨fun h ↦ ?_, fun h ↦ by nlinarith [sq_nonneg p]⟩
    have hmod : p ^ 2 % 4 = (p % 4) ^ 2 % 4 := by simp [sq, Int.mul_emod]
    rcases (by omega : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3) with hc | hc | hc | hc <;>
      rw [hc] at hmod <;> omega

/-- Third-quadrant exclusion (`p < 0 ∧ q < 0`, `L359–361`): `p + √2 q < 0`. -/
theorem add_sqrt_two_mul_lt_zero_of_neg_quadrant {p q : ℤ} (hp : p < 0) (hq : q < 0) :
    (p : ℝ) + Real.sqrt 2 * q < 0 := by
  obtain ⟨hs_lo, _⟩ := sqrt_two_bounds
  nlinarith [Int.cast_lt_zero (R := ℝ).mpr hp, Int.cast_lt_zero (R := ℝ).mpr hq]

/-- Fourth-quadrant exclusion (`p > 0 ∧ q < 0`, `L363–367`): `p + √2 q ≤ 3 - √2 < 1 + √2`. -/
theorem upper_bound_of_pos_neg_quadrant {p q : ℤ} (hp : 0 < p) (hq : q < 0)
    (hsol : p ^ 2 - 2 * q ^ 2 = 7 ∨ p ^ 2 - 2 * q ^ 2 = -7)
    (hpos : 0 < (p : ℝ) + Real.sqrt 2 * q) :
    (p : ℝ) + Real.sqrt 2 * q ≤ 3 - Real.sqrt 2 ∧ 3 - Real.sqrt 2 < 1 + Real.sqrt 2 := by
  obtain ⟨hs_lo, _⟩ := sqrt_two_bounds; have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq_le : (q : ℝ) ≤ -1 := by exact_mod_cast (by omega : q ≤ -1)
  have hsq_le : Real.sqrt 2 * q ≤ -Real.sqrt 2 := by
    simpa using mul_le_mul_of_nonneg_left hq_le (Real.sqrt_nonneg 2)
  have hp_pos : (0 : ℝ) < p := Int.cast_pos.mpr hp
  have hprod : ((p : ℝ) + Real.sqrt 2 * q) * ((p : ℝ) - Real.sqrt 2 * q) =
      ((p ^ 2 - 2 * q ^ 2 : ℤ) : ℝ) := by push_cast; linear_combination -(q : ℝ) ^ 2 * hs2
  have h7 : p ^ 2 - 2 * q ^ 2 = 7 := hsol.resolve_right fun hm7 ↦ by
    rw [hm7] at hprod; norm_num at hprod
    linarith [mul_pos hpos (by linarith : 0 < (p : ℝ) - Real.sqrt 2 * q)]
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by nlinarith)
  have hconj_ge : 3 + Real.sqrt 2 ≤ (p : ℝ) - Real.sqrt 2 * q := by linarith
  rw [h7] at hprod; norm_num at hprod
  have h7_id : (3 - Real.sqrt 2) * (3 + Real.sqrt 2) = 7 := by linear_combination -hs2
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hconj_ge hpos.le], by linarith⟩

/-- Second-quadrant exclusion (`p < 0 ∧ q > 0`, repaired `L369–373`). -/
theorem upper_bound_of_neg_pos_quadrant {p q : ℤ} (hp : p < 0) (hq : 0 < q)
    (hsol : p ^ 2 - 2 * q ^ 2 = 7 ∨ p ^ 2 - 2 * q ^ 2 = -7)
    (hpos : 0 < (p : ℝ) + Real.sqrt 2 * q) :
    (p : ℝ) + Real.sqrt 2 * q ≤ 2 * Real.sqrt 2 - 1 ∧ 2 * Real.sqrt 2 - 1 < 1 + Real.sqrt 2 := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_two_bounds
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp_le : (p : ℝ) ≤ -1 := by exact_mod_cast (by omega : p ≤ -1)
  have hprod : ((p : ℝ) + Real.sqrt 2 * q) * (Real.sqrt 2 * q - p) =
      ((2 * q ^ 2 - p ^ 2 : ℤ) : ℝ) := by push_cast; linear_combination (q : ℝ) ^ 2 * hs2
  have hm7 : p ^ 2 - 2 * q ^ 2 = -7 := hsol.resolve_left fun h7 ↦ by
    rw [show 2 * q ^ 2 - p ^ 2 = -7 by linarith] at hprod; norm_num at hprod
    nlinarith [Int.cast_pos (R := ℝ).mpr hq]
  have hconj_ge : 2 * Real.sqrt 2 + 1 ≤ Real.sqrt 2 * q - p := by
    nlinarith [show (2 : ℝ) ≤ q by exact_mod_cast (show 2 ≤ q by nlinarith)]
  rw [show 2 * q ^ 2 - p ^ 2 = 7 by linarith] at hprod; norm_num at hprod
  have h7_id : (2 * Real.sqrt 2 - 1) * (2 * Real.sqrt 2 + 1) = 7 := by linear_combination 4 * hs2
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hconj_ge hpos.le], by linarith⟩

/-- Counterexample to the copied `|p|` formula (`L373`) at `(p, q) = (-1, 2)`. -/
theorem errata_sec2_L373_counterexample :
    (-1 : ℤ) < 0 ∧ (0 : ℤ) < 2 ∧ Pell.IsGenPellSolution 2 (-7) (-1) 2 ∧
      0 < (-1 : ℝ) + Real.sqrt 2 * 2 ∧ 3 - Real.sqrt 2 < (-1 : ℝ) + Real.sqrt 2 * 2 ∧
      (-1 : ℝ) + Real.sqrt 2 * 2 ≠
        Real.sqrt (2 * |(-1 : ℝ)| ^ 2 + 7) - Real.sqrt 2 * |(-1 : ℝ)| := by
  obtain ⟨hs_lo, _⟩ := sqrt_two_bounds
  have hrhs : Real.sqrt (2 * |(-1 : ℝ)| ^ 2 + 7) - Real.sqrt 2 * |(-1 : ℝ)| = 3 - Real.sqrt 2 := by
    rw [abs_neg, abs_one, show (2 * 1 ^ 2 + 7 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), mul_one]
  exact ⟨by decide, by decide, by rw [Pell.isGenPellSolution_iff]; decide,
    by linarith, by linarith, by rw [hrhs]; linarith⟩

/-- Complete fundamental-domain classification (`L376–378`). -/
theorem mem_fundamental_domain_genPell_seven_iff {p q : ℤ} :
    (1 + Real.sqrt 2 ≤ (p : ℝ) + Real.sqrt 2 * q ∧
      (p : ℝ) + Real.sqrt 2 * q ≤ 3 + 2 * Real.sqrt 2 ∧
      (Pell.IsGenPellSolution 2 7 p q ∨ Pell.IsGenPellSolution 2 (-7) p q)) ↔
      (p, q) = (1, 2) ∨ (p, q) = (3, 1) := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_two_bounds; refine ⟨fun ⟨hlo, hhi, hsol⟩ ↦ ?_, ?_⟩
  · rw [Pell.isGenPellSolution_iff, Pell.isGenPellSolution_iff] at hsol
    by_cases hz : p = 0 ∨ q = 0
    · exfalso; have h0 := not_genPell_seven_of_eq_zero hz; tauto
    push Not at hz; obtain ⟨hp0, hq0⟩ := hz
    have hpos : 0 < (p : ℝ) + Real.sqrt 2 * q := by linarith
    rcases lt_or_gt_of_ne hp0 with hp_neg | hp_pos <;>
      rcases lt_or_gt_of_ne hq0 with hq_neg | hq_pos
    · exfalso; linarith [add_sqrt_two_mul_lt_zero_of_neg_quadrant hp_neg hq_neg]
    · exfalso; linarith [upper_bound_of_neg_pos_quadrant hp_neg hq_pos hsol hpos]
    · exfalso; linarith [upper_bound_of_pos_neg_quadrant hp_pos hq_neg hsol hpos]
    · exact eq_one_two_or_three_one_of_pos_quadrant hp_pos hq_pos hlo hhi hsol
  · rintro (h12 | h31) <;>
      [obtain ⟨rfl, rfl⟩ := Prod.mk.inj h12; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h31]
    · exact ⟨by push_cast; linarith, by push_cast; linarith,
        Or.inr (by rw [Pell.isGenPellSolution_iff]; decide)⟩
    · exact ⟨by push_cast; linarith, by push_cast; linarith,
        Or.inl (by rw [Pell.isGenPellSolution_iff]; decide)⟩

private lemma paramPA_add_one (k : ℤ) : paramPA (k + 1) = paramPA k + 2 * paramQA k := by
  simp only [paramPA_apply, paramQA_apply, zsqrtdA_add_one, pellUnit_val, Zsqrtd.re_mul]; ring
private lemma paramQA_add_one (k : ℤ) : paramQA (k + 1) = paramPA k + paramQA k := by
  simp only [paramPA_apply, paramQA_apply, zsqrtdA_add_one, pellUnit_val, Zsqrtd.im_mul]; ring
private lemma paramPB_add_one (k : ℤ) : paramPB (k + 1) = paramPB k + 2 * paramQB k := by
  simp only [paramPB_apply, paramQB_apply, zsqrtdB_add_one, pellUnit_val, Zsqrtd.re_mul]; ring
private lemma paramQB_add_one (k : ℤ) : paramQB (k + 1) = paramPB k + paramQB k := by
  simp only [paramPB_apply, paramQB_apply, zsqrtdB_add_one, pellUnit_val, Zsqrtd.im_mul]; ring
private lemma paramA_and_paramB_pos_of_one_le :
    ∀ k : ℕ, 1 ≤ k → (0 < paramPA k ∧ 0 < paramQA k) ∧ (0 < paramPB k ∧ 0 < paramQB k)
  | 0, hk => by omega
  | 1, _ => by simp [zsqrtdA_one, zsqrtdB_one]
  | n + 2, _ => by
    obtain ⟨⟨hpA, hqA⟩, ⟨hpB, hqB⟩⟩ := paramA_and_paramB_pos_of_one_le (n + 1) (by omega)
    rw [show ((n + 2 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
      paramPA_add_one, paramQA_add_one, paramPB_add_one, paramQB_add_one]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Complete classification of positive integer solutions to `p^2 - 2 q^2 = ±7` (`L380`). -/
theorem pos_genPell_seven_iff_mem_param_orbits {p q : ℤ} :
    (0 < p ∧ 0 < q ∧ (Pell.IsGenPellSolution 2 7 p q ∨ Pell.IsGenPellSolution 2 (-7) p q)) ↔
      (∃ k : ℕ, 1 ≤ k ∧ p = paramPA k ∧ q = paramQA k) ∨
      (∃ k : ℕ, 1 ≤ k ∧ p = paramPB k ∧ q = paramQB k) := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_two_bounds; refine ⟨fun ⟨hp, hq, hsol⟩ ↦ ?_, ?_⟩
  · let z : ℤ√2 := ⟨p, q⟩
    have hz_ge : 1 + Real.sqrt 2 ≤ realEmbed z := by
      rw [realEmbed_apply]
      nlinarith [show (1 : ℝ) ≤ p by exact_mod_cast hp, show (1 : ℝ) ≤ q by exact_mod_cast hq]
    obtain ⟨m, hlo, hhi⟩ := exists_pellUnit_zpow_mem_fundamental_domain (by linarith)
    set w : ℤ√2 := z * ((pellUnit ^ (-m) : (ℤ√2)ˣ) : ℤ√2)
    have hnorm_w : |Zsqrtd.norm w| = 7 := by
      rw [show w = z * ((pellUnit ^ (-m) : (ℤ√2)ˣ) : ℤ√2) from rfl,
        (realEmbed_and_abs_norm_pellUnit_scaling z 0 0 (-m)).2.2, Zsqrtd.norm_def]
      dsimp [z]; rw [show p * p - 2 * q * q = p ^ 2 - 2 * q ^ 2 by ring]
      rcases hsol with h7 | hm7 <;> rw [Pell.isGenPellSolution_iff] at * <;> simp [*]
    have hsol_w : Pell.IsGenPellSolution 2 7 w.re w.im ∨
        Pell.IsGenPellSolution 2 (-7) w.re w.im := by
      rw [← Zsqrtd.norm_eq_iff_isGenPellSolution, ← Zsqrtd.norm_eq_iff_isGenPellSolution]
      exact (abs_eq (by norm_num)).mp hnorm_w
    rw [realEmbed_apply] at hlo hhi
    have hz_eq : z = w * ((pellUnit ^ m : (ℤ√2)ˣ) : ℤ√2) := by
      dsimp [w]; rw [mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
        Units.val_one, mul_one]
    have hpos_exp : ∀ {c : ℝ}, 0 < c → c < 1 + Real.sqrt 2 →
        realEmbed z = (1 + Real.sqrt 2) ^ (m + 1) * c → 1 ≤ m + 1 := fun hc0 hclt hemb ↦ by
      by_contra hle; nlinarith [show (1 + Real.sqrt 2) ^ (m + 1) ≤ 1 by
        simpa using zpow_le_zpow_right₀ one_lt_one_add_sqrt_two.le (by omega : m + 1 ≤ 0)]
    rcases mem_fundamental_domain_genPell_seven_iff.mp ⟨hlo, hhi, hsol_w⟩ with hwA | hwB
    · have hw : w = zsqrtdA 1 := by
        rw [zsqrtdA_one]; exact Zsqrtd.ext (Prod.mk.inj hwA).1 (Prod.mk.inj hwA).2
      have hzA : z = zsqrtdA (m + 1) := by
        rw [hz_eq, hw, zsqrtdA_def, zsqrtdA_def, zpow_one, mul_assoc, ← Units.val_mul,
          ← zpow_one_add, show 1 + m = m + 1 by ring]
      have hm1 := hpos_exp (by linarith) (by linarith) (hzA ▸ (realEmbed_zsqrtdA_eq (m + 1)).2)
      lift (m + 1) to ℕ using (by omega) with k
      exact Or.inl ⟨k, by omega, by simpa [z, paramPA_apply] using congrArg Zsqrtd.re hzA,
        by simpa [z, paramQA_apply] using congrArg Zsqrtd.im hzA⟩
    · have hw : w = zsqrtdB 1 := by
        rw [zsqrtdB_one]; exact Zsqrtd.ext (Prod.mk.inj hwB).1 (Prod.mk.inj hwB).2
      have hzB : z = zsqrtdB (m + 1) := by
        rw [hz_eq, hw, zsqrtdB_def, zsqrtdB_def, zpow_one, mul_assoc, ← Units.val_mul,
          ← zpow_one_add, show 1 + m = m + 1 by ring]
      have hm1 := hpos_exp (by linarith) (by linarith) (hzB ▸ (realEmbed_zsqrtdB_eq (m + 1)).2)
      lift (m + 1) to ℕ using (by omega) with k
      exact Or.inr ⟨k, by omega, by simpa [z, paramPB_apply] using congrArg Zsqrtd.re hzB,
        by simpa [z, paramQB_apply] using congrArg Zsqrtd.im hzB⟩
  · rintro (⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩)
    · obtain ⟨⟨hp, hq⟩, -⟩ := paramA_and_paramB_pos_of_one_le k hk
      refine ⟨hp, hq, ?_⟩; rw [Pell.isGenPellSolution_iff, Pell.isGenPellSolution_iff,
        paramPA_sq_sub_two_paramQA_sq, Int.natAbs_natCast]
      rcases neg_one_pow_eq_or ℤ k with h1 | hm1 <;> [left; right] <;> simp [*]
    · obtain ⟨-, ⟨hp, hq⟩⟩ := paramA_and_paramB_pos_of_one_le k hk
      refine ⟨hp, hq, ?_⟩; rw [Pell.isGenPellSolution_iff, Pell.isGenPellSolution_iff,
        paramPB_sq_sub_two_paramQB_sq, Int.natAbs_natCast]
      rcases neg_one_pow_eq_or ℤ k with h1 | hm1 <;> [right; left] <;> simp [*]

/-- Complete disjointness of the two `ℤ√2` parameter orbits `zsqrtdA` and `zsqrtdB` on `ℤ`. -/
theorem zsqrtdA_ne_zsqrtdB (j k : ℤ) : zsqrtdA j ≠ zsqrtdB k := by
  intro heq; obtain ⟨hs_lo, hs_hi⟩ := sqrt_two_bounds
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hshift : zsqrtdA 1 = zsqrtdB (k - j + 1) := by
    simpa only [zsqrtdA_def, zsqrtdB_def, mul_assoc, ← Units.val_mul, ← zpow_add,
      show j + (1 - j) = (1 : ℤ) by ring, show k + (1 - j) = k - j + 1 by ring] using
      congrArg (· * ((pellUnit ^ (1 - j) : (ℤ√2)ˣ) : ℤ√2)) heq
  have hreal := congrArg realEmbed hshift
  rw [zsqrtdA_one, realEmbed_apply, (realEmbed_zsqrtdB_eq (k - j + 1)).1] at hreal
  dsimp at hreal; push_cast at hreal; set n : ℤ := k - j
  rw [show k - j + 1 - 1 = n by ring] at hreal
  rcases le_or_gt 0 n with hn0 | hn_neg
  · nlinarith [show 1 ≤ (1 + Real.sqrt 2) ^ n by
      simpa using zpow_le_zpow_right₀ one_lt_one_add_sqrt_two.le hn0]
  · have hpow := zpow_le_zpow_right₀ one_lt_one_add_sqrt_two.le (by omega : n ≤ -1)
    have hinv : (1 + Real.sqrt 2) ^ (-1 : ℤ) * (3 + Real.sqrt 2) = 2 * Real.sqrt 2 - 1 := by
      rw [zpow_neg_one]; apply mul_left_cancel₀ one_add_sqrt_two_pos.ne'
      rw [← mul_assoc, mul_inv_cancel₀ one_add_sqrt_two_pos.ne', one_mul]
      linear_combination -2 * hs2
    nlinarith

/-! ### 2.4 Binet Formulas, Pell Recurrences, and Main Classification Theorem -/

private noncomputable def conjEmbed : ℤ√2 →+* ℝ :=
  Zsqrtd.lift ⟨-Real.sqrt 2, by rw [neg_mul_neg, Real.mul_self_sqrt (by norm_num)]; norm_num⟩
private lemma conjEmbed_apply (z : ℤ√2) : conjEmbed z = (z.re : ℝ) - Real.sqrt 2 * (z.im : ℝ) := by
  simp [conjEmbed, Zsqrtd.lift]; ring
private lemma conjEmbed_pellUnit_zpow (k : ℤ) :
    conjEmbed ((pellUnit ^ k : (ℤ√2)ˣ) : ℤ√2) = (1 - Real.sqrt 2) ^ k := by
  obtain ⟨hs_lo, _⟩ := sqrt_two_bounds; have hne : (1 - Real.sqrt 2 : ℝ) ≠ 0 := by linarith
  have hp1 : conjEmbed (pellUnit : ℤ√2) = 1 - Real.sqrt 2 := by
    rw [pellUnit_val, conjEmbed_apply]; simp
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Units.val_mul, map_mul, ih, hp1, zpow_add_one₀ hne]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, map_mul, ih, zpow_sub_one₀ hne]; congr 1
    apply mul_left_cancel₀ hne; rw [mul_inv_cancel₀ hne, ← hp1, ← map_mul, Units.mul_inv, map_one]

/-- Conjugate expansion (`L386`) and closed-form radical formulas `(20)` (`L388–390`). -/
theorem paramA_closed_form_radicals (k : ℤ) :
    (paramPA k : ℝ) - Real.sqrt 2 * (paramQA k : ℝ) =
        (3 + Real.sqrt 2) * (1 - Real.sqrt 2) ^ k ∧
      (paramQA k : ℝ) = (Real.sqrt 2 * (3 - Real.sqrt 2) * (1 + Real.sqrt 2) ^ k -
        Real.sqrt 2 * (3 + Real.sqrt 2) * (1 - Real.sqrt 2) ^ k) / 4 ∧
      (paramPA k : ℝ) = ((3 - Real.sqrt 2) * (1 + Real.sqrt 2) ^ k +
        (3 + Real.sqrt 2) * (1 - Real.sqrt 2) ^ k) / 2 ∧
      (paramRA k : ℝ) = ((4 + Real.sqrt 2) * (1 + Real.sqrt 2) ^ k +
        (4 - Real.sqrt 2) * (1 - Real.sqrt 2) ^ k) / 4 := by
  have hplus := (realEmbed_zsqrtdA_eq k).2
  rw [realEmbed_apply, ← paramPA_apply, ← paramQA_apply] at hplus
  have hminus : (paramPA k : ℝ) - Real.sqrt 2 * (paramQA k : ℝ) =
      (3 + Real.sqrt 2) * (1 - Real.sqrt 2) ^ k := by
    have h := congrArg conjEmbed (zsqrtdA_def k)
    rw [map_mul, conjEmbed_pellUnit_zpow, conjEmbed_apply, conjEmbed_apply, seedA_re, seedA_im] at h
    simp only [paramPA_apply, paramQA_apply]; push_cast at h ⊢; linarith
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq : (paramQA k : ℝ) = (Real.sqrt 2 * (3 - Real.sqrt 2) * (1 + Real.sqrt 2) ^ k -
      Real.sqrt 2 * (3 + Real.sqrt 2) * (1 - Real.sqrt 2) ^ k) / 4 := by
    linear_combination (Real.sqrt 2 / 4) * hplus - (Real.sqrt 2 / 4) * hminus -
      ((paramQA k : ℝ) / 2) * hs2
  have hp : (paramPA k : ℝ) = ((3 - Real.sqrt 2) * (1 + Real.sqrt 2) ^ k +
      (3 + Real.sqrt 2) * (1 - Real.sqrt 2) ^ k) / 2 := by linarith
  refine ⟨hminus, hq, hp, ?_⟩; rw [paramRA_apply]; push_cast; rw [hp, hq]
  linear_combination -((1 + Real.sqrt 2) ^ k / 4 + (1 - Real.sqrt 2) ^ k / 4) * hs2

/-- Conjugate expansion and closed-form radical formulas `(21)` (`L422–424`). -/
theorem paramB_closed_form_radicals (k : ℤ) :
    (paramPB k : ℝ) - Real.sqrt 2 * (paramQB k : ℝ) =
        (-1 - 2 * Real.sqrt 2) * (1 - Real.sqrt 2) ^ k ∧
      (paramQB k : ℝ) = (Real.sqrt 2 * (-1 + 2 * Real.sqrt 2) * (1 + Real.sqrt 2) ^ k -
        Real.sqrt 2 * (-1 - 2 * Real.sqrt 2) * (1 - Real.sqrt 2) ^ k) / 4 ∧
      (paramPB k : ℝ) = ((-1 + 2 * Real.sqrt 2) * (1 + Real.sqrt 2) ^ k +
        (-1 - 2 * Real.sqrt 2) * (1 - Real.sqrt 2) ^ k) / 2 ∧
      (paramRB k : ℝ) = ((2 + 3 * Real.sqrt 2) * (1 + Real.sqrt 2) ^ k +
        (2 - 3 * Real.sqrt 2) * (1 - Real.sqrt 2) ^ k) / 4 := by
  have hplus := (realEmbed_zsqrtdB_eq k).2
  rw [realEmbed_apply, ← paramPB_apply, ← paramQB_apply] at hplus
  have hminus : (paramPB k : ℝ) - Real.sqrt 2 * (paramQB k : ℝ) =
      (-1 - 2 * Real.sqrt 2) * (1 - Real.sqrt 2) ^ k := by
    have h := congrArg conjEmbed (zsqrtdB_def k)
    rw [map_mul, conjEmbed_pellUnit_zpow, conjEmbed_apply, conjEmbed_apply, seedB_re, seedB_im] at h
    simp only [paramPB_apply, paramQB_apply]; push_cast at h ⊢; linarith
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq : (paramQB k : ℝ) = (Real.sqrt 2 * (-1 + 2 * Real.sqrt 2) * (1 + Real.sqrt 2) ^ k -
      Real.sqrt 2 * (-1 - 2 * Real.sqrt 2) * (1 - Real.sqrt 2) ^ k) / 4 := by
    linear_combination (Real.sqrt 2 / 4) * hplus - (Real.sqrt 2 / 4) * hminus -
      ((paramQB k : ℝ) / 2) * hs2
  have hp : (paramPB k : ℝ) = ((-1 + 2 * Real.sqrt 2) * (1 + Real.sqrt 2) ^ k +
      (-1 - 2 * Real.sqrt 2) * (1 - Real.sqrt 2) ^ k) / 2 := by linarith
  refine ⟨hminus, hq, hp, ?_⟩; rw [paramRB_apply]; push_cast; rw [hp, hq]
  linear_combination ((1 + Real.sqrt 2) ^ k / 2 + (1 - Real.sqrt 2) ^ k / 2) * hs2

/-- Shift identity `s_k = r_{k-1}` (`L399`) for the first family. -/
theorem paramSA_eq_paramRA_sub_one (k : ℤ) : paramSA k = paramRA (k - 1) := by
  have h := paramQA_add_one (k - 1); rw [sub_add_cancel] at h; rw [paramSA_apply, paramRA_apply, h]

/-- Shift identity `s_k = r_{k-1}` (repaired `L427`) for the second family. -/
theorem paramSB_eq_paramRB_sub_one (k : ℤ) : paramSB k = paramRB (k - 1) := by
  have h := paramQB_add_one (k - 1); rw [sub_add_cancel] at h; rw [paramSB_apply, paramRB_apply, h]

/-- Counterexample to the unshifted `r_k = s_k` typo (`L427`): `paramRB 1 = 4 ≠ 1 = paramSB 1`. -/
theorem errata_sec2_L427_counterexample : paramRB 1 ≠ paramSB 1 := by simp [zsqrtdB_one]

private lemma pell_recurrences_of_step {p q r s : ℤ → ℤ}
    (hp : ∀ k, p (k + 1) = p k + 2 * q k) (hq : ∀ k, q (k + 1) = p k + q k)
    (hr : ∀ k, r k = p k + q k) (hs : ∀ k, s k = q k) (k : ℤ) :
    (r k = 2 * r (k - 1) + r (k - 2)) ∧ (s k = 2 * s (k - 1) + s (k - 2)) := by
  have hp1 := hp (k - 1); have hq1 := hq (k - 1); have hp2 := hp (k - 2); have hq2 := hq (k - 2)
  rw [sub_add_cancel] at hp1 hq1; rw [show k - 2 + 1 = k - 1 by ring] at hp2 hq2
  exact ⟨by rw [hr k, hr (k - 1), hr (k - 2)]; linarith,
    by rw [hs k, hs (k - 1), hs (k - 2)]; linarith⟩

/-- Second-order Pell recurrences `r_k = 2 r_{k-1} + r_{k-2}` and `s_k = 2 s_{k-1} + s_{k-2}`
(`L402`) for both parameter families. -/
theorem paramR_paramS_pell_recurrences (k : ℤ) :
    paramRA k = 2 * paramRA (k - 1) + paramRA (k - 2) ∧
      paramSA k = 2 * paramSA (k - 1) + paramSA (k - 2) ∧
      paramRB k = 2 * paramRB (k - 1) + paramRB (k - 2) ∧
      paramSB k = 2 * paramSB (k - 1) + paramSB (k - 2) := by
  obtain ⟨hrA, hsA⟩ := pell_recurrences_of_step paramPA_add_one paramQA_add_one
    paramRA_apply paramSA_apply k
  obtain ⟨hrB, hsB⟩ := pell_recurrences_of_step paramPB_add_one paramQB_add_one
    paramRB_apply paramSB_apply k
  exact ⟨hrA, hsA, hrB, hsB⟩

private lemma hyp_six_sub_of_pell {r s : ℤ → ℤ} (hshift : ∀ k : ℤ, s k = r (k - 1))
    (hs_rec : ∀ k : ℤ, s k = 2 * s (k - 1) + s (k - 2)) (k : ℤ) :
    r k ^ 2 + s k ^ 2 = 6 * (r (k - 1) ^ 2 + s (k - 1) ^ 2) - (r (k - 2) ^ 2 + s (k - 2) ^ 2) := by
  have hr0 : r k = s (k + 1) := by
    have h := hshift (k + 1); rw [add_sub_cancel_right] at h; exact h.symm
  have hr2 : r (k - 2) = s (k - 1) := by
    have h := hshift (k - 1); rw [show k - 1 - 1 = k - 2 by ring] at h; exact h.symm
  have hsk1 : s (k + 1) = 2 * s k + s (k - 1) := by
    simpa only [add_sub_cancel_right, show k + 1 - 2 = k - 1 by ring] using hs_rec (k + 1)
  rw [hr0, (hshift k).symm, hr2, hsk1, hs_rec k]; ring

/-- Second-order hypotenuse recurrence `c_k = 6 c_{k-1} - c_{k-2}` (`L414`, `L427`). -/
theorem hypCA_and_hypCB_recurrence (k : ℤ) :
    hypCA k = 6 * hypCA (k - 1) - hypCA (k - 2) ∧ hypCB k = 6 * hypCB (k - 1) - hypCB (k - 2) := by
  simp only [hypCA_apply, hypCB_apply, euclidHyp_apply]
  exact ⟨hyp_six_sub_of_pell paramSA_eq_paramRA_sub_one
      (fun m ↦ (paramR_paramS_pell_recurrences m).2.1) k,
    hyp_six_sub_of_pell paramSB_eq_paramRB_sub_one
      (fun m ↦ (paramR_paramS_pell_recurrences m).2.2.2) k⟩

/-- Term-by-term identity `hypCA k = biSeqA k` across all `k ∈ ℤ` (`L416–418`). -/
theorem hypCA_eq_biSeqA (k : ℤ) : hypCA k = biSeqA k := by
  have hrec : IsBidirectionalSixSubRecurrence hypCA := isBidirectionalSixSubRecurrence_iff.mpr
    fun n ↦ by simpa [show n + 1 - 1 = n by ring, show n + 1 - 2 = n - 1 by ring] using
      (hypCA_and_hypCB_recurrence (n + 1)).1
  exact congrFun (hrec.eq_of_zero_of_one isBidirectionalSixSubRecurrence_biSeqA
    (by simp [seedA_eq]) (by simp [zsqrtdA_one])) k

/-- Term-by-term identity `hypCA n = seqA n` for all `n ∈ ℕ` (`L418`). -/
theorem hypCA_natCast_eq_seqA (n : ℕ) : hypCA n = seqA n := by rw [hypCA_eq_biSeqA, biSeqA_natCast]

/-- Term-by-term identity `hypCB k = biSeqB k` across all `k ∈ ℤ` (`L429–431`). -/
theorem hypCB_eq_biSeqB (k : ℤ) : hypCB k = biSeqB k := by
  have hrec : IsBidirectionalSixSubRecurrence hypCB := isBidirectionalSixSubRecurrence_iff.mpr
    fun n ↦ by simpa [show n + 1 - 1 = n by ring, show n + 1 - 2 = n - 1 by ring] using
      (hypCA_and_hypCB_recurrence (n + 1)).2
  exact congrFun (hrec.eq_of_zero_of_one isBidirectionalSixSubRecurrence_biSeqB
    (by simp [seedB_eq]) (by simp [zsqrtdB_one])) k

/-- Term-by-term identity `hypCB n = seqB n` for all `n ∈ ℕ` (`L431`). -/
theorem hypCB_natCast_eq_seqB (n : ℕ) : hypCB n = seqB n := by rw [hypCB_eq_biSeqB, biSeqB_natCast]

/-- Every term `(legXA n, legYA n, seqA n)` for `n ≥ 1` satisfies `IsDiffSevenPrimitiveTriple`. -/
theorem isDiffSevenPrimitiveTriple_seqA {n : ℕ} (hn : 1 ≤ n) :
    IsDiffSevenPrimitiveTriple (legXA n) (legYA n) (seqA n) := by
  obtain ⟨hp, hq, hsol⟩ := pos_genPell_seven_iff_mem_param_orbits.mpr (Or.inl ⟨n, hn, rfl, rfl⟩)
  have htr := (isDiffSevenPrimitiveTriple_of_genPell_seven hp hq hsol).2.2.2.2.2.2
  rwa [← paramRA_apply, ← paramSA_apply, ← legXA_apply, ← legYA_apply, ← hypCA_apply,
    hypCA_natCast_eq_seqA] at htr

/-- Every term `(legXB n, legYB n, seqB n)` for `n ≥ 1` satisfies `IsDiffSevenPrimitiveTriple`. -/
theorem isDiffSevenPrimitiveTriple_seqB {n : ℕ} (hn : 1 ≤ n) :
    IsDiffSevenPrimitiveTriple (legXB n) (legYB n) (seqB n) := by
  obtain ⟨hp, hq, hsol⟩ := pos_genPell_seven_iff_mem_param_orbits.mpr (Or.inr ⟨n, hn, rfl, rfl⟩)
  have htr := (isDiffSevenPrimitiveTriple_of_genPell_seven hp hq hsol).2.2.2.2.2.2
  rwa [← paramRB_apply, ← paramSB_apply, ← legXB_apply, ← legYB_apply, ← hypCB_apply,
    hypCB_natCast_eq_seqB] at htr

/-- Complete classification of positive primitive Pythagorean triples of leg difference `7`
(`L433–442`). -/
theorem isDiffSevenPrimitiveTriple_iff_mem_orbits {x y z : ℤ} :
    IsDiffSevenPrimitiveTriple x y z ↔
      (∃ n : ℕ, 1 ≤ n ∧ (x, y, z) = (legXA n, legYA n, seqA n)) ∨
      (∃ n : ℕ, 1 ≤ n ∧ (x, y, z) = (legXB n, legYB n, seqB n)) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hy : y = x + 7 := (isDiffSevenPrimitiveTriple_iff.mp h).2; subst hy
    obtain ⟨r, s, hs, -, -, -, hz, hpar_cases, hrs_pos, hsol⟩ := h.exists_euclid_cases
    have ⟨hx_min, hy_max⟩ : x = euclidMinLeg r s ∧ x + 7 = euclidMaxLeg r s := by
      rw [euclidMinLeg_apply, euclidMaxLeg_apply]
      rcases hpar_cases with ⟨-, hx_eq, hx7_eq, -⟩ | ⟨-, hx_eq, hx7_eq, -⟩
      · exact ⟨hx_eq.trans (min_eq_right (by linarith)).symm,
          hx7_eq.trans (max_eq_left (by linarith)).symm⟩
      · exact ⟨hx_eq.trans (min_eq_left (by linarith)).symm,
          hx7_eq.trans (max_eq_right (by linarith)).symm⟩
    rcases pos_genPell_seven_iff_mem_param_orbits.mp ⟨hrs_pos, hs, hsol⟩ with
      ⟨n, hn, hp_eq, hq_eq⟩ | ⟨n, hn, hp_eq, hq_eq⟩
    · have hr : r = paramRA n := by rw [paramRA_apply, ← hp_eq, ← hq_eq]; ring
      have hs' : s = paramSA n := by rw [paramSA_apply, ← hq_eq]
      exact Or.inl ⟨n, hn, Prod.ext (by rw [hx_min, hr, hs', ← legXA_apply])
        (Prod.ext (by rw [hy_max, hr, hs', ← legYA_apply])
          (by rw [hz, ← euclidHyp_apply, hr, hs', ← hypCA_apply, hypCA_natCast_eq_seqA]))⟩
    · have hr : r = paramRB n := by rw [paramRB_apply, ← hp_eq, ← hq_eq]; ring
      have hs' : s = paramSB n := by rw [paramSB_apply, ← hq_eq]
      exact Or.inr ⟨n, hn, Prod.ext (by rw [hx_min, hr, hs', ← legXB_apply])
        (Prod.ext (by rw [hy_max, hr, hs', ← legYB_apply])
          (by rw [hz, ← euclidHyp_apply, hr, hs', ← hypCB_apply, hypCB_natCast_eq_seqB]))⟩
  · rintro (⟨n, hn, htuple⟩ | ⟨n, hn, htuple⟩) <;>
      obtain ⟨rfl, h23⟩ := Prod.mk.inj htuple <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h23
    · exact isDiffSevenPrimitiveTriple_seqA hn
    · exact isDiffSevenPrimitiveTriple_seqB hn

/-- Main hypotenuse classification (`Eqs. (22)–(23)`, `L433–442`). -/
theorem diffSevenHypotenuseSet_eq_union :
    { z : ℤ | ∃ x y : ℤ, IsDiffSevenPrimitiveTriple x y z } =
      { z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ z = seqA n } ∪ { z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ z = seqB n } := by
  ext z; simp only [Set.mem_ofPred, Set.mem_union]; refine ⟨fun ⟨x, y, h⟩ ↦ ?_, ?_⟩
  · rcases isDiffSevenPrimitiveTriple_iff_mem_orbits.mp h with ⟨n, hn, ht⟩ | ⟨n, hn, ht⟩
    · exact Or.inl ⟨n, hn, congrArg (fun t ↦ t.2.2) ht⟩
    · exact Or.inr ⟨n, hn, congrArg (fun t ↦ t.2.2) ht⟩
  · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
    · exact ⟨legXA n, legYA n, isDiffSevenPrimitiveTriple_seqA hn⟩
    · exact ⟨legXB n, legYB n, isDiffSevenPrimitiveTriple_seqB hn⟩

private lemma eq_of_sq_eq_sq_of_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  have h0 : (a - b) * (a + b) = 0 := by linarith [show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring]
  rcases mul_eq_zero.mp h0 with h1 | h2 <;> omega

/-- Disjointness of the two forward hypotenuse sets `{seqA n | n ≥ 1}` and `{seqB n | n ≥ 1}`. -/
theorem disjoint_seqA_seqB_sets :
    Disjoint { z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ z = seqA n }
      { z : ℤ | ∃ n : ℕ, 1 ≤ n ∧ z = seqB n } := by
  rw [Set.disjoint_left]; rintro z ⟨m, hm, rfl⟩ ⟨n, hn, hmn⟩
  obtain ⟨hsqA, hyA, hxA_pos, -, -, -⟩ :=
    isDiffSevenPrimitiveTriple_iff_spec.mp (isDiffSevenPrimitiveTriple_seqA hm)
  obtain ⟨hsqB, hyB, hxB_pos, -, -, -⟩ :=
    isDiffSevenPrimitiveTriple_iff_spec.mp (isDiffSevenPrimitiveTriple_seqB hn)
  have hdiff : (legXA m - legXB n) * (legXA m + legXB n + 7) = 0 := by
    rw [hyA] at hsqA; rw [hyB, ← hmn] at hsqB
    linarith [show 2 * ((legXA m - legXB n) * (legXA m + legXB n + 7)) =
      (legXA m ^ 2 + (legXA m + 7) ^ 2) - (legXB n ^ 2 + (legXB n + 7) ^ 2) by ring]
  have hx_eq : legXA m = legXB n := by rcases mul_eq_zero.mp hdiff with h0 | h0 <;> linarith
  have hy_eq : legYA m = legYB n := by linarith
  obtain ⟨hpA, hqA, hsolA⟩ := pos_genPell_seven_iff_mem_param_orbits.mpr (Or.inl ⟨m, hm, rfl, rfl⟩)
  obtain ⟨hpB, hqB, hsolB⟩ := pos_genPell_seven_iff_mem_param_orbits.mpr (Or.inr ⟨n, hn, rfl, rfl⟩)
  have hparA : (paramRA m + paramSA m) % 2 = 1 := by
    rw [paramRA_apply, paramSA_apply]
    exact (isDiffSevenPrimitiveTriple_of_genPell_seven hpA hqA hsolA).2.2.2.2.2.1
  have hparB : (paramRB n + paramSB n) % 2 = 1 := by
    rw [paramRB_apply, paramSB_apply]
    exact (isDiffSevenPrimitiveTriple_of_genPell_seven hpB hqB hsolB).2.2.2.2.2.1
  have hoddA : (paramRA m ^ 2 - paramSA m ^ 2) % 2 = 1 := (sq_pm_sq_emod_two hparA).2
  have hoddB : (paramRB n ^ 2 - paramSB n ^ 2) % 2 = 1 := (sq_pm_sq_emod_two hparB).2
  have heven2 : ∀ r s : ℤ, 2 * r * s % 2 = 0 := fun r s ↦ by
    rw [mul_assoc]; exact Int.mul_emod_right 2 (r * s)
  have hsub_eq : paramRA m ^ 2 - paramSA m ^ 2 = paramRB n ^ 2 - paramSB n ^ 2 := by
    rw [legXA_apply, legXB_apply, euclidMinLeg_apply, euclidMinLeg_apply] at hx_eq
    rw [legYA_apply, legYB_apply, euclidMaxLeg_apply, euclidMaxLeg_apply] at hy_eq
    rcases le_total (paramRA m ^ 2 - paramSA m ^ 2) (2 * paramRA m * paramSA m) with hA | hA <;>
      rcases le_total (paramRB n ^ 2 - paramSB n ^ 2) (2 * paramRB n * paramSB n) with hB | hB
    · rwa [min_eq_left hA, min_eq_left hB] at hx_eq
    · rw [min_eq_left hA, min_eq_right hB] at hx_eq
      have hmod := congrArg (· % 2) hx_eq; rw [hoddA, heven2] at hmod; omega
    · rw [min_eq_right hA, min_eq_left hB] at hx_eq
      have hmod := congrArg (· % 2) hx_eq; rw [heven2, hoddB] at hmod; omega
    · rwa [max_eq_left hA, max_eq_left hB] at hy_eq
  have hadd_eq : paramRA m ^ 2 + paramSA m ^ 2 = paramRB n ^ 2 + paramSB n ^ 2 := by
    have h1 := hypCA_natCast_eq_seqA m; have h2 := hypCB_natCast_eq_seqB n
    rw [hypCA_apply, euclidHyp_apply] at h1; rw [hypCB_apply, euclidHyp_apply] at h2; linarith
  have hr_eq : paramRA m = paramRB n := eq_of_sq_eq_sq_of_nonneg
    (by rw [paramRA_apply]; omega) (by rw [paramRB_apply]; omega) (by linarith [hsub_eq, hadd_eq])
  have hs_eq : paramSA m = paramSB n := eq_of_sq_eq_sq_of_nonneg
    (by rw [paramSA_apply]; omega) (by rw [paramSB_apply]; omega) (by linarith [hsub_eq, hadd_eq])
  rw [paramRA_apply, paramRB_apply] at hr_eq; rw [paramSA_apply, paramSB_apply] at hs_eq
  have hp_eq : paramPA m = paramPB n := by linarith
  rw [paramPA_apply, paramPB_apply] at hp_eq; rw [paramQA_apply, paramQB_apply] at hs_eq
  exact zsqrtdA_ne_zsqrtdB m n (Zsqrtd.ext hp_eq hs_eq)

end Papers.arxiv_2310_06060
