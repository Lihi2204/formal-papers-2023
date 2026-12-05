module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiru Chen, Zhixiong Chen, Jakob Obrovsky,
   Arne Winterhof, "Maximum-Order Complexity and 2-Adic Complexity", arXiv:2309.12769,
   https://arxiv.org/abs/2309.12769, DOI: https://doi.org/10.1109/tit.2024.3405946. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.RudinShapiro
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Fib.Zeckendorf
public import Papers.arxiv_2309_12769.Defs
import PaperLib.Data.Nat.Zeckendorf
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Aperiodic Relation Between Maximum-Order Complexity and 2-Adic Complexity

This module formalizes the aperiodic lower bound relating the $N$th maximum-order complexity
$M(\mathcal{S}, N)$ and the $N$th $2$-adic complexity $\Phi_2(\mathcal{S}, N)$ of binary sequences
in Zhiru Chen, Zhixiong Chen, Jakob Obrovsky, and Arne Winterhof, *Maximum-Order Complexity and
2-Adic Complexity* (`arXiv:2309.12769`), together with its applications to automatic and
Zeckendorf sequences:

- The general aperiodic inequality
  `nthMaxOrderComplexity s N ≤ ⌈nthTwoAdicComplexity s N⌉ + 1` for every `N : ℕ`, together with
  the underlying strict real inequality
  `(nthMaxOrderComplexity s N : ℝ) - 2 < nthTwoAdicComplexity s N`.
- An explicit witness showing that `nthTwoAdicComplexity s N` need not be at least
  `nthMaxOrderComplexity s N - 1` without the ceiling operation.
- Pattern sequences `patternSeq k`, their equivalence at `k = 1` and `k = 2` with
  `TauCeti.thueMorse` and `TauCeti.rudinShapiro`, and unconditional proofs of the lower bounds
  `(N : ℝ) / 5 ≤ ⌈nthTwoAdicComplexity (patternSeq 1) N⌉` (`4 ≤ N`),
  `(N : ℝ) / 6 ≤ ⌈nthTwoAdicComplexity (patternSeq k) N⌉` (`2 ≤ k`, `2 ^ (k + 3) - 7 ≤ N`), and
  the corresponding square-subsequence bounds for `thueMorseSqSeq` and `patternSqSeq`.
- The Zeckendorf sum-of-digits function `zeckendorfDigitSum` and binary parity sequence
  `zeckendorfParitySeq`, with an unconditional linear lower bound
  `c * (N : ℝ) ≤ nthTwoAdicComplexity zeckendorfParitySeq N` for `2 ≤ N`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2309_12769

/-! ## General Upper Bound on $N$th Maximum-Order Complexity via $N$th $2$-Adic Complexity -/

private lemma zmod2_val_ne_modEq_add_one :
    ∀ u v : ZMod 2, u ≠ v → (u.val : ℤ) ≡ (v.val : ℤ) + 1 [ZMOD 2] := by
  decide

private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

private lemma le_nthMaxOrderComplexity_of_collision {s : ℕ → ZMod 2} {N i j m : ℕ}
    (hij : i < j) (hjm : j + m < N) (hw : ∀ u < m, s (i + u) = s (j + u))
    (hne : s (i + m) ≠ s (j + m)) :
    m + 1 ≤ nthMaxOrderComplexity s N := by
  by_contra! hlt
  have hle : nthMaxOrderComplexity s N ≤ m := Nat.le_of_lt_succ hlt
  have hgen := (nthMaxOrderComplexity_le_iff s N m).mp hle
  have hwin := (generatesPrefix_iff_windows_agree s N m).mp hgen
  exact hne (hwin i j (by omega) hjm hw)

private lemma prefixDyadicSum_modEq_of_le (t : ℕ → ZMod 2) {a b : ℕ} (hab : a ≤ b) :
    (prefixDyadicSum t b : ℤ) ≡ (prefixDyadicSum t a : ℤ) [ZMOD (2 : ℤ) ^ a] := by
  have hsum : prefixDyadicSum t b =
      prefixDyadicSum t a + 2 ^ a * prefixDyadicSum (fun n ↦ t (n + a)) (b - a) := by
    conv_lhs => rw [show b = a + (b - a) by omega]
    exact prefixDyadicSum_add t a (b - a)
  rw [Int.modEq_iff_dvd]
  exact ⟨-(prefixDyadicSum (fun n ↦ t (n + a)) (b - a) : ℤ), by push_cast [hsum]; ring⟩

private lemma shift_dyadic_modEq (s : ℕ → ZMod 2) {i j m : ℕ} (hij : i < j)
    (hw : ∀ k < m, s (i + k) = s (j + k)) (hne : s (i + m) ≠ s (j + m)) :
    (2 : ℤ) ^ (j - i) * ((prefixDyadicSum s (m + j + 1) : ℤ) - prefixDyadicSum s i) ≡
      (prefixDyadicSum s (m + j + 1) : ℤ) - prefixDyadicSum s j + (2 : ℤ) ^ (m + j)
        [ZMOD (2 : ℤ) ^ (m + j + 1)] := by
  set L := m + j + 1
  set Si := prefixDyadicSum (fun n ↦ s (n + i)) (L - i)
  set Sj := prefixDyadicSum (fun n ↦ s (n + j)) (L - j)
  have hSi_mod :
      (Si : ℤ) ≡ (prefixDyadicSum (fun n ↦ s (n + i)) (m + 1) : ℤ) [ZMOD (2 : ℤ) ^ (m + 1)] :=
    prefixDyadicSum_modEq_of_le (fun n ↦ s (n + i)) (by omega)
  have hSj_eq : Sj = prefixDyadicSum (fun n ↦ s (n + j)) (m + 1) := by
    dsimp [Sj]; congr 1; omega
  have hwin_sum :
      prefixDyadicSum (fun n ↦ s (n + i)) m = prefixDyadicSum (fun n ↦ s (n + j)) m :=
    prefixDyadicSum_congr fun n hn ↦ by
      rw [Nat.add_comm n i, Nat.add_comm n j]; exact hw n hn
  have hbit : ((s (m + i)).val : ℤ) ≡ ((s (m + j)).val : ℤ) + 1 [ZMOD 2] := by
    apply zmod2_val_ne_modEq_add_one
    rw [Nat.add_comm m i, Nat.add_comm m j]; exact hne
  have hm1_mod :
      (prefixDyadicSum (fun n ↦ s (n + i)) (m + 1) : ℤ) ≡
        (Sj : ℤ) + (2 : ℤ) ^ m [ZMOD (2 : ℤ) ^ (m + 1)] := by
    rw [hSj_eq, prefixDyadicSum_succ, prefixDyadicSum_succ, hwin_sum]
    rw [Int.modEq_iff_dvd] at hbit ⊢
    rcases hbit with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    push_cast
    calc
      (prefixDyadicSum (fun n ↦ s (n + j)) m : ℤ) + (s (m + j)).val * 2 ^ m + 2 ^ m -
          ((prefixDyadicSum (fun n ↦ s (n + j)) m : ℤ) + (s (m + i)).val * 2 ^ m)
        = (((s (m + j)).val : ℤ) + 1 - (s (m + i)).val) * 2 ^ m := by ring
      _ = 2 * z * 2 ^ m := by rw [hz]
      _ = 2 ^ (m + 1) * z := by ring
  have hSij : (Si : ℤ) ≡ (Sj : ℤ) + (2 : ℤ) ^ m [ZMOD (2 : ℤ) ^ (m + 1)] :=
    hSi_mod.trans hm1_mod
  have hSi_add : prefixDyadicSum s L = prefixDyadicSum s i + 2 ^ i * Si := by
    conv_lhs => rw [show L = i + (L - i) by omega]
    exact prefixDyadicSum_add s i (L - i)
  have hSj_add : prefixDyadicSum s L = prefixDyadicSum s j + 2 ^ j * Sj := by
    conv_lhs => rw [show L = j + (L - j) by omega]
    exact prefixDyadicSum_add s j (L - j)
  have hpow_ji : (2 : ℤ) ^ (j - i) * (2 : ℤ) ^ i = (2 : ℤ) ^ j := by
    rw [← pow_add, show j - i + i = j by omega]
  have hSi_eq :
      (2 : ℤ) ^ j * (Si : ℤ) =
        (2 : ℤ) ^ (j - i) * ((prefixDyadicSum s L : ℤ) - prefixDyadicSum s i) := by
    have h1 : (2 : ℤ) ^ i * (Si : ℤ) = (prefixDyadicSum s L : ℤ) - prefixDyadicSum s i := by
      push_cast [hSi_add]; ring
    calc
      (2 : ℤ) ^ j * (Si : ℤ) = (2 : ℤ) ^ (j - i) * ((2 : ℤ) ^ i * (Si : ℤ)) := by
        rw [← mul_assoc, hpow_ji]
      _ = (2 : ℤ) ^ (j - i) * ((prefixDyadicSum s L : ℤ) - prefixDyadicSum s i) := by rw [h1]
  have hSj_eq' : (2 : ℤ) ^ j * (Sj : ℤ) = (prefixDyadicSum s L : ℤ) - prefixDyadicSum s j := by
    push_cast [hSj_add]; ring
  rw [Int.modEq_iff_dvd] at hSij ⊢
  rcases hSij with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  rw [← hSi_eq, ← hSj_eq']
  calc
    (2 : ℤ) ^ j * (Sj : ℤ) + (2 : ℤ) ^ (m + j) - (2 : ℤ) ^ j * (Si : ℤ)
      = (2 : ℤ) ^ j * ((Sj : ℤ) + (2 : ℤ) ^ m - (Si : ℤ)) := by rw [pow_add]; ring
    _ = (2 : ℤ) ^ j * ((2 : ℤ) ^ (m + 1) * z) := by rw [hz]
    _ = (2 : ℤ) ^ L * z := by
      rw [← mul_assoc, ← pow_add, show j + (m + 1) = L by omega]

private lemma two_pow_le_abs_of_modEq_half {R : ℤ} {K : ℕ}
    (hR : R ≡ (2 : ℤ) ^ K [ZMOD (2 : ℤ) ^ (K + 1)]) :
    (2 : ℤ) ^ K ≤ |R| := by
  rw [Int.modEq_iff_dvd] at hR
  rcases hR with ⟨z, hz⟩
  have hReq : R = (2 : ℤ) ^ K * (1 - 2 * z) := by
    have hz' : (2 : ℤ) ^ (K + 1) * z = (2 : ℤ) ^ K * (2 * z) := by rw [pow_succ]; ring
    linarith
  have hodd_pos : (1 : ℤ) ≤ |1 - 2 * z| := Int.one_le_abs (by omega)
  rw [hReq, abs_mul, abs_of_nonneg (by positivity)]
  exact le_mul_of_one_le_right (by positivity) hodd_pos

private lemma abs_prefixDyadicSum_shift_sub_le (s : ℕ → ZMod 2) {i j : ℕ} (hij : i < j) :
    |(prefixDyadicSum s j : ℤ) - (2 : ℤ) ^ (j - i) * (prefixDyadicSum s i : ℤ)| ≤
      (2 : ℤ) ^ j - 1 := by
  have hj_lt : (prefixDyadicSum s j : ℤ) < (2 : ℤ) ^ j := by
    exact_mod_cast prefixDyadicSum_lt_two_pow s j
  have hi_lt : (prefixDyadicSum s i : ℤ) ≤ (2 : ℤ) ^ i - 1 := by
    have h' : (prefixDyadicSum s i : ℤ) < (2 : ℤ) ^ i := by
      exact_mod_cast prefixDyadicSum_lt_two_pow s i
    omega
  have hB_le : (2 : ℤ) ^ (j - i) * (prefixDyadicSum s i : ℤ) ≤ (2 : ℤ) ^ j - 1 := by
    have hmul : (2 : ℤ) ^ (j - i) * (prefixDyadicSum s i : ℤ) ≤
        (2 : ℤ) ^ (j - i) * ((2 : ℤ) ^ i - 1) :=
      mul_le_mul_of_nonneg_left hi_lt (by positivity)
    have hpow : (2 : ℤ) ^ (j - i) * (2 : ℤ) ^ i = (2 : ℤ) ^ j := by
      rw [← pow_add, show j - i + i = j by omega]
    have hge1 : (1 : ℤ) ≤ (2 : ℤ) ^ (j - i) := one_le_pow₀ (by norm_num)
    linarith
  exact abs_le.mpr ⟨by linarith [show (0 : ℤ) ≤ prefixDyadicSum s j by positivity],
    by linarith [show (0 : ℤ) ≤ (2 : ℤ) ^ (j - i) * prefixDyadicSum s i by positivity]⟩

private lemma two_pow_pred_lt_nthTwoAdicMin (s : ℕ → ZMod 2) {N : ℕ}
    (hM : 2 ≤ nthMaxOrderComplexity s N) :
    2 ^ (nthMaxOrderComplexity s N - 2) < nthTwoAdicMin s N := by
  set m := nthMaxOrderComplexity s N - 1
  obtain ⟨i, j, hij, hjm, hw, hne⟩ :=
    exists_collision_of_lt_nthMaxOrderComplexity s (show m < nthMaxOrderComplexity s N by omega)
  set L := m + j + 1
  have hshift := shift_dyadic_modEq s hij hw hne
  obtain ⟨h, q, hq_odd, hqS, hmax⟩ := exists_rep_nthTwoAdicMin s L
  have hq_pow : q * (2 : ℤ) ^ (m + j) ≡ (2 : ℤ) ^ (m + j) [ZMOD (2 : ℤ) ^ L] := by
    rcases hq_odd with ⟨t, rfl⟩
    rw [Int.modEq_iff_dvd]
    exact ⟨-t, by dsimp [L]; rw [pow_succ]; ring⟩
  have hlhs_cong :
      q * ((2 : ℤ) ^ (j - i) * ((prefixDyadicSum s L : ℤ) - prefixDyadicSum s i)) ≡
        (2 : ℤ) ^ (j - i) * (h - q * prefixDyadicSum s i) [ZMOD (2 : ℤ) ^ L] := by
    rw [show q * ((2 : ℤ) ^ (j - i) * ((prefixDyadicSum s L : ℤ) - prefixDyadicSum s i)) =
      (2 : ℤ) ^ (j - i) * (q * (prefixDyadicSum s L : ℤ) - q * prefixDyadicSum s i) by ring]
    exact (hqS.sub_right (q * prefixDyadicSum s i)).mul_left ((2 : ℤ) ^ (j - i))
  have hrhs_cong :
      q * ((prefixDyadicSum s L : ℤ) - prefixDyadicSum s j + (2 : ℤ) ^ (m + j)) ≡
        h - q * prefixDyadicSum s j + (2 : ℤ) ^ (m + j) [ZMOD (2 : ℤ) ^ L] := by
    rw [show q * ((prefixDyadicSum s L : ℤ) - prefixDyadicSum s j + (2 : ℤ) ^ (m + j)) =
      (q * (prefixDyadicSum s L : ℤ) - q * prefixDyadicSum s j) + q * (2 : ℤ) ^ (m + j) by ring]
    exact (hqS.sub_right (q * prefixDyadicSum s j)).add hq_pow
  have hcomb :
      (2 : ℤ) ^ (j - i) * (h - q * prefixDyadicSum s i) ≡
        h - q * prefixDyadicSum s j + (2 : ℤ) ^ (m + j) [ZMOD (2 : ℤ) ^ L] :=
    (hlhs_cong.symm.trans (hshift.mul_left q)).trans hrhs_cong
  set P := (prefixDyadicSum s j : ℤ) - (2 : ℤ) ^ (j - i) * (prefixDyadicSum s i : ℤ)
  set R := ((2 : ℤ) ^ (j - i) - 1) * h + q * P
  have hR_cong : R ≡ (2 : ℤ) ^ (m + j) [ZMOD (2 : ℤ) ^ (m + j + 1)] := by
    rw [Int.modEq_iff_dvd] at hcomb ⊢
    rcases hcomb with ⟨z, hz⟩
    exact ⟨z, by dsimp [R, P, L] at hz ⊢; linarith⟩
  have hR_low : (2 : ℤ) ^ (m + j) ≤ |R| := two_pow_le_abs_of_modEq_half hR_cong
  set M_L : ℤ := (nthTwoAdicMin s L : ℤ)
  have hh_le : |h| ≤ M_L := by
    rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.mpr (by omega)
  have hq_le : |q| ≤ M_L := by
    rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.mpr (by omega)
  have hji_nonneg : (0 : ℤ) ≤ (2 : ℤ) ^ (j - i) - 1 := by
    have : (1 : ℤ) ≤ (2 : ℤ) ^ (j - i) := one_le_pow₀ (by norm_num)
    linarith
  have hji_le : (2 : ℤ) ^ (j - i) - 1 ≤ (2 : ℤ) ^ j - 1 := by
    have : (2 : ℤ) ^ (j - i) ≤ (2 : ℤ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hj_nonneg : (0 : ℤ) ≤ (2 : ℤ) ^ j - 1 := by
    have : (1 : ℤ) ≤ (2 : ℤ) ^ j := one_le_pow₀ (by norm_num)
    linarith
  have hterm1 : |((2 : ℤ) ^ (j - i) - 1) * h| ≤ ((2 : ℤ) ^ j - 1) * M_L := by
    rw [abs_mul, abs_of_nonneg hji_nonneg]
    exact mul_le_mul hji_le hh_le (abs_nonneg h) hj_nonneg
  have hterm2 : |q * P| ≤ M_L * ((2 : ℤ) ^ j - 1) := by
    rw [abs_mul]
    exact mul_le_mul hq_le (abs_prefixDyadicSum_shift_sub_le s hij) (abs_nonneg P) (by positivity)
  have hR_up : |R| ≤ 2 * M_L * ((2 : ℤ) ^ j - 1) := by
    have htri := abs_add_le (((2 : ℤ) ^ (j - i) - 1) * h) (q * P)
    dsimp [R]; linarith
  have hlt_ML : 2 ^ (m - 1) < nthTwoAdicMin s L := by
    by_contra! hle
    have hle' : M_L ≤ (2 : ℤ) ^ (m - 1) := by dsimp [M_L]; exact_mod_cast hle
    have hprod : 2 * M_L * ((2 : ℤ) ^ j - 1) ≤ 2 * (2 : ℤ) ^ (m - 1) * ((2 : ℤ) ^ j - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hj_nonneg
    have hpow_m : 2 * (2 : ℤ) ^ (m - 1) = (2 : ℤ) ^ m := by
      conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      ring
    have hexp : 2 * (2 : ℤ) ^ (m - 1) * ((2 : ℤ) ^ j - 1) = (2 : ℤ) ^ (m + j) - (2 : ℤ) ^ m := by
      rw [hpow_m, pow_add]; ring
    have hm_pos : (1 : ℤ) ≤ (2 : ℤ) ^ m := one_le_pow₀ (by norm_num)
    linarith
  rw [show nthMaxOrderComplexity s N - 2 = m - 1 by omega]
  exact lt_of_lt_of_le hlt_ML (nthTwoAdicMin_mono s (by omega))

/-- For every binary sequence `s` and `N : ℕ`, the $N$th $2$-adic complexity strictly exceeds
`nthMaxOrderComplexity s N - 2`. -/
theorem sub_two_lt_nthTwoAdicComplexity (s : ℕ → ZMod 2) (N : ℕ) :
    (nthMaxOrderComplexity s N : ℝ) - 2 < nthTwoAdicComplexity s N := by
  by_cases hM : 2 ≤ nthMaxOrderComplexity s N
  · have hlt := two_pow_pred_lt_nthTwoAdicMin s hM
    rw [nthTwoAdicComplexity_eq_logb]
    have hlt_real : ((2 : ℝ) ^ (nthMaxOrderComplexity s N - 2)) < (nthTwoAdicMin s N : ℝ) := by
      exact_mod_cast hlt
    have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hlt_real
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have hcast : ((nthMaxOrderComplexity s N - 2 : ℕ) : ℝ) =
        (nthMaxOrderComplexity s N : ℝ) - 2 := by
      rw [Nat.cast_sub hM]; norm_num
    linarith
  · have hM_real : (nthMaxOrderComplexity s N : ℝ) ≤ 1 := by exact_mod_cast (show _ ≤ 1 by omega)
    linarith [nthTwoAdicComplexity_nonneg s N]

/-- For every binary sequence `s` and `N : ℕ`, the $N$th maximum-order complexity is bounded
above by `⌈nthTwoAdicComplexity s N⌉ + 1`. -/
theorem nthMaxOrderComplexity_le_ceil_nthTwoAdicComplexity_add_one
    (s : ℕ → ZMod 2) (N : ℕ) :
    (nthMaxOrderComplexity s N : ℤ) ≤ ⌈nthTwoAdicComplexity s N⌉ + 1 := by
  have hlt := sub_two_lt_nthTwoAdicComplexity s N
  have hceil : nthTwoAdicComplexity s N ≤ (⌈nthTwoAdicComplexity s N⌉ : ℝ) :=
    Int.le_ceil (nthTwoAdicComplexity s N)
  have hcast : (((nthMaxOrderComplexity s N : ℤ) - 2 : ℤ) : ℝ) <
      (⌈nthTwoAdicComplexity s N⌉ : ℝ) := by push_cast; linarith
  have hint : (nthMaxOrderComplexity s N : ℤ) - 2 < ⌈nthTwoAdicComplexity s N⌉ := by
    exact_mod_cast hcast
  omega

/-! ## Non-Integer Sharpness of the Ceiling Operation -/

private def nonIntSharpSeq : ℕ → ZMod 2
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | 4 => 1
  | _ => 0

private lemma prefixDyadicSum_nonIntSharpSeq : prefixDyadicSum nonIntSharpSeq 6 = 22 := by
  simp [prefixDyadicSum_succ, nonIntSharpSeq, zmod2_val_one]

private lemma three_le_nthMaxOrderComplexity_nonIntSharpSeq :
    3 ≤ nthMaxOrderComplexity nonIntSharpSeq 6 :=
  le_nthMaxOrderComplexity_of_collision (i := 0) (j := 3) (m := 2) (by omega) (by omega)
    (fun k hk ↦ by match k, hk with | 0, _ => rfl | 1, _ => rfl) (by decide)

/-- Without the ceiling operation, `nthTwoAdicComplexity s N` can be strictly smaller than
`nthMaxOrderComplexity s N - 1`. -/
theorem exists_nthTwoAdicComplexity_lt_nthMaxOrderComplexity_sub_one :
    ∃ (s : ℕ → ZMod 2) (N : ℕ), 1 ≤ N ∧
      nthTwoAdicComplexity s N < (nthMaxOrderComplexity s N : ℝ) - 1 := by
  refine ⟨nonIntSharpSeq, 6, by omega, ?_⟩
  have hmin : nthTwoAdicMin nonIntSharpSeq 6 ≤ 3 := by
    have hw := nthTwoAdicMin_le_of_witness (s := nonIntSharpSeq) (N := 6) (f := 2) (q := 3)
      (by decide) (by rw [prefixDyadicSum_nonIntSharpSeq]; decide)
    exact hw.trans (by decide)
  have hmin_pos : (0 : ℝ) < (nthTwoAdicMin nonIntSharpSeq 6 : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_nthTwoAdicMin nonIntSharpSeq 6)
  have hlog_le : nthTwoAdicComplexity nonIntSharpSeq 6 ≤ Real.logb 2 3 := by
    rw [nthTwoAdicComplexity_eq_logb]
    exact Real.logb_le_logb_of_le (by norm_num) hmin_pos (by exact_mod_cast hmin)
  have hlog_lt : Real.logb 2 3 < 2 := by
    have h4 : Real.logb 2 ((2 : ℝ) ^ 2) = 2 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
    have hlt := Real.logb_lt_logb (b := 2) (x := 3) (y := (2 : ℝ) ^ 2)
      (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hmoc : (3 : ℝ) ≤ (nthMaxOrderComplexity nonIntSharpSeq 6 : ℝ) := by
    exact_mod_cast three_le_nthMaxOrderComplexity_nonIntSharpSeq
  linarith

/-! ## Pattern Sequences, Thue-Morse, and Rudin-Shapiro Bounds -/

/-- The binary pattern sequence $\mathcal{P}_k$ counting modulo `2` the occurrences of the
length-`k` all-one block in the binary expansion of `n`. -/
def patternSeq (k : ℕ) : ℕ → ZMod 2
  | 0 => 0
  | n + 1 =>
    if (n + 2) % 2 ^ k = 0 then patternSeq k ((n + 1) / 2) + 1
    else patternSeq k ((n + 1) / 2)

@[simp]
theorem patternSeq_zero (k : ℕ) : patternSeq k 0 = 0 := by
  rw [patternSeq]

theorem patternSeq_pos (k : ℕ) {n : ℕ} (hn : 0 < n) :
    patternSeq k n =
      if (n + 1) % 2 ^ k = 0 then patternSeq k (n / 2) + 1
      else patternSeq k (n / 2) := by
  cases n with
  | zero => omega
  | succ m => rw [patternSeq]

theorem patternSeq_apply_of_one_le {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    patternSeq k n =
      if (n + 1) % 2 ^ k = 0 then patternSeq k (n / 2) + 1
      else patternSeq k (n / 2) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hlt : 1 < 2 ^ k := Nat.one_lt_pow (by omega) (by norm_num)
    have hmod : 1 % 2 ^ k ≠ 0 := by rw [Nat.mod_eq_of_lt hlt]; omega
    simp [hmod]
  · exact patternSeq_pos k (Nat.pos_of_ne_zero hn0)

theorem patternSeq_two_mul {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    patternSeq k (2 * n) = patternSeq k n := by
  rw [patternSeq_apply_of_one_le hk (2 * n)]
  have hnot : (2 * n + 1) % 2 ^ k ≠ 0 := by
    intro h0
    have hdvd : 2 ∣ 2 * n + 1 := dvd_trans (dvd_pow_self 2 (by omega)) (Nat.dvd_of_mod_eq_zero h0)
    omega
  split_ifs with h
  · exact absurd h hnot
  · rw [show 2 * n / 2 = n by omega]

theorem patternSeq_two_pow_mul {k : ℕ} (hk : 1 ≤ k) (r n : ℕ) :
    patternSeq k (2 ^ r * n) = patternSeq k n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 ^ (r + 1) * n = 2 * (2 ^ r * n) by ring, patternSeq_two_mul hk, ih]

theorem patternSeq_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    patternSeq k (2 * n + 1) =
      if (n + 1) % 2 ^ (k - 1) = 0 then patternSeq k n + 1 else patternSeq k n := by
  rw [patternSeq_apply_of_one_le hk (2 * n + 1), show (2 * n + 1) / 2 = n by omega]
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  have hmod : (2 * n + 1 + 1) % 2 ^ k = 2 * ((n + 1) % 2 ^ (k - 1)) := by
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, hpow, Nat.mul_mod_mul_left]
  rw [hmod]
  split_ifs with h1 h2
  · rfl
  · exfalso; omega
  · exfalso; omega
  · rfl

private lemma bool_zmod2_not (b : Bool) :
    (if !b then (1 : ZMod 2) else 0) = (if b then 1 else 0) + 1 := by
  cases b <;> decide

/-- For `k = 1`, `patternSeq 1` coincides with the Thue-Morse sequence `TauCeti.thueMorse`. -/
theorem patternSeq_one_eq_thueMorse (n : ℕ) :
    patternSeq 1 n = if TauCeti.thueMorse n then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [TauCeti.thueMorse_zero]
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · rw [patternSeq_two_mul (by omega), TauCeti.thueMorse_two_mul, ih m (by omega)]
      · rw [patternSeq_two_mul_add_one (by omega), TauCeti.thueMorse_two_mul_add_one]
        simp only [Nat.sub_self, pow_zero, Nat.mod_one, ↓reduceIte]
        rw [ih m (by omega), bool_zmod2_not]

/-- For `k = 2`, `patternSeq 2` coincides with the Rudin-Shapiro sequence
`TauCeti.rudinShapiro`. -/
theorem patternSeq_two_eq_rudinShapiro (n : ℕ) :
    patternSeq 2 n = if TauCeti.rudinShapiro n then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [TauCeti.rudinShapiro_zero]
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · rw [patternSeq_two_mul (by omega), TauCeti.rudinShapiro_two_mul, ih m (by omega)]
      · rw [patternSeq_two_mul_add_one (by omega), TauCeti.rudinShapiro_two_mul_add_one]
        simp only [show 2 - 1 = 1 by rfl, pow_one]
        by_cases hm : m % 2 = 1
        · have hm1 : (m + 1) % 2 = 0 := by omega
          simp only [hm, hm1, ↓reduceIte]
          rw [ih m (by omega), bool_zmod2_not]
        · have hm1 : (m + 1) % 2 ≠ 0 := by omega
          simp only [hm, hm1, ↓reduceIte]
          exact ih m (by omega)

private lemma exists_thueMorse_scale {N : ℕ} (hN : 6 ≤ N) :
    ∃ r : ℕ, 5 * 2 ^ r + 1 ≤ N ∧ N ≤ 5 * 2 ^ (r + 1) := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : 6 ≤ n
    · obtain ⟨r, hr1, hr2⟩ := ih hn
      by_cases hle : n + 1 ≤ 5 * 2 ^ (r + 1)
      · exact ⟨r, by omega, hle⟩
      · refine ⟨r + 1, by omega, ?_⟩
        rw [pow_succ 2]; omega
    · exact ⟨0, by omega, by omega⟩

private lemma thueMorse_window_agree (r : ℕ) {u : ℕ} (hu : u < 2 ^ (r + 1)) :
    TauCeti.thueMorse u = TauCeti.thueMorse (3 * 2 ^ r + u) := by
  by_cases hlt : u < 2 ^ r
  · have h1 : 3 * 2 ^ r + u = 2 ^ (r + 1) + (2 ^ r + u) := by rw [pow_succ 2]; ring
    have h2 : 2 ^ r + u < 2 ^ (r + 1) := by rw [pow_succ 2]; omega
    rw [h1, TauCeti.thueMorse_two_pow_add h2, TauCeti.thueMorse_two_pow_add hlt, Bool.not_not]
  · set v := u - 2 ^ r
    have hv_eq : u = 2 ^ r + v := by omega
    have hv_lt : v < 2 ^ r := by rw [pow_succ 2] at hu; omega
    have h1 : 3 * 2 ^ r + u = 2 ^ (r + 2) + v := by
      rw [hv_eq, show r + 2 = r + 1 + 1 by omega, pow_succ 2, pow_succ 2]; ring
    have hv_lt2 : v < 2 ^ (r + 2) :=
      lt_of_lt_of_le hv_lt (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [h1, hv_eq, TauCeti.thueMorse_two_pow_add hv_lt, TauCeti.thueMorse_two_pow_add hv_lt2]

private lemma thueMorse_five_eq_false : TauCeti.thueMorse 5 = false := by
  rw [show (5 : ℕ) = 2 ^ 2 + 1 from rfl, TauCeti.thueMorse_two_pow_add (by norm_num),
    TauCeti.thueMorse_one, Bool.not_true]

/-- For every `4 ≤ N`, the ceiling of the $N$th $2$-adic complexity of the Thue-Morse sequence
`patternSeq 1` is at least `N / 5`. -/
theorem ceil_nthTwoAdicComplexity_thueMorse_ge {N : ℕ} (hN : 4 ≤ N) :
    (N : ℝ) / 5 ≤ (⌈nthTwoAdicComplexity (patternSeq 1) N⌉ : ℝ) := by
  by_cases hN6 : N < 6
  · have hp1 : patternSeq 1 1 = 1 := by
      rw [patternSeq_one_eq_thueMorse, TauCeti.thueMorse_one]; rfl
    have hp2 : patternSeq 1 2 = 1 := by
      change patternSeq 1 (2 * 1) = 1
      rw [patternSeq_two_mul (by omega), hp1]
    have hp3 : patternSeq 1 3 = 0 := by
      change patternSeq 1 (2 * 1 + 1) = 0
      rw [patternSeq_two_mul_add_one (by omega), hp1]
      decide
    have hmoc4 : 2 ≤ nthMaxOrderComplexity (patternSeq 1) 4 :=
      le_nthMaxOrderComplexity_of_collision (i := 1) (j := 2) (m := 1) (by omega) (by omega)
        (fun k hk ↦ by rw [show k = 0 by omega, add_zero, add_zero, hp1, hp2])
        (by change patternSeq 1 2 ≠ patternSeq 1 3; rw [hp2, hp3]; exact one_ne_zero)
    have hmoc := hmoc4.trans (nthMaxOrderComplexity_mono (patternSeq 1) hN)
    have hthm1 := nthMaxOrderComplexity_le_ceil_nthTwoAdicComplexity_add_one (patternSeq 1) N
    have hceil_real : (1 : ℝ) ≤ (⌈nthTwoAdicComplexity (patternSeq 1) N⌉ : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ ⌈nthTwoAdicComplexity (patternSeq 1) N⌉ by omega)
    have hN5 : (N : ℝ) ≤ 5 := by exact_mod_cast (show N ≤ 5 by omega)
    linarith
  · obtain ⟨r, hr1, hr2⟩ := exists_thueMorse_scale (N := N) (by omega)
    set m := 2 ^ (r + 1)
    set j := 3 * 2 ^ r
    have hjm : j + m < N := by dsimp [j, m]; rw [pow_succ 2]; omega
    have hmoc : m + 1 ≤ nthMaxOrderComplexity (patternSeq 1) N :=
      le_nthMaxOrderComplexity_of_collision (i := 0) (j := j) (m := m)
        (by dsimp [j]; positivity) hjm
        (fun u hu ↦ by
          rw [zero_add, patternSeq_one_eq_thueMorse, patternSeq_one_eq_thueMorse,
            thueMorse_window_agree r hu])
        (by
          have hlhs : patternSeq 1 (0 + m) = 1 := by
            rw [zero_add, patternSeq_one_eq_thueMorse, TauCeti.thueMorse_two_pow]; rfl
          have hrhs : patternSeq 1 (j + m) = 0 := by
            have hjm_eq : j + m = 2 ^ r * 5 := by dsimp [j, m]; rw [pow_succ 2]; ring
            rw [hjm_eq, patternSeq_one_eq_thueMorse, TauCeti.thueMorse_two_pow_mul,
              thueMorse_five_eq_false]
            rfl
          rw [hlhs, hrhs]; exact one_ne_zero)
    have hthm1 := nthMaxOrderComplexity_le_ceil_nthTwoAdicComplexity_add_one (patternSeq 1) N
    have hceil_real : (m : ℝ) ≤ (⌈nthTwoAdicComplexity (patternSeq 1) N⌉ : ℝ) := by
      exact_mod_cast (show (m : ℤ) ≤ ⌈nthTwoAdicComplexity (patternSeq 1) N⌉ by omega)
    have hN_le : (N : ℝ) ≤ 5 * (m : ℝ) := by exact_mod_cast hr2
    linarith

private lemma patternSeq_eq_zero_of_lt {k x : ℕ} (hx : x < 2 ^ k - 1) :
    patternSeq k x = 0 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · rw [patternSeq_pos k (Nat.pos_of_ne_zero hx0)]
      have hlt : x + 1 < 2 ^ k := by
        have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        omega
      have hmod : (x + 1) % 2 ^ k ≠ 0 := by rw [Nat.mod_eq_of_lt hlt]; omega
      simp only [hmod, ↓reduceIte]
      exact ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx0) (by norm_num)) (by omega)

private lemma patternSeq_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    patternSeq k (2 ^ k - 1) = 1 := by
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  rw [patternSeq_pos k (by omega)]
  have hmod : (2 ^ k - 1 + 1) % 2 ^ k = 0 := by
    rw [show 2 ^ k - 1 + 1 = 2 ^ k by omega, Nat.mod_self]
  simp only [hmod, ↓reduceIte]
  rw [patternSeq_eq_zero_of_lt (by omega), zero_add]

private lemma patternSeq_two_pow_shift_sub {k : ℕ} (hk : 1 ≤ k) (s n : ℕ) :
    patternSeq k (2 ^ (k - 1 + s) + n) - patternSeq k n =
      patternSeq k (2 ^ (k - 1) + n / 2 ^ s) - patternSeq k (n / 2 ^ s) := by
  induction s generalizing n with
  | zero => simp
  | succ s ih =>
    have hexp : k - 1 + (s + 1) = k + s := by omega
    rw [hexp, patternSeq_apply_of_one_le hk (2 ^ (k + s) + n), patternSeq_apply_of_one_le hk n]
    have hmod : (2 ^ (k + s) + n + 1) % 2 ^ k = (n + 1) % 2 ^ k := by
      rw [show 2 ^ (k + s) + n + 1 = n + 1 + 2 ^ s * 2 ^ k by rw [pow_add]; ring,
        Nat.add_mul_mod_self_right]
    have hdiv : (2 ^ (k + s) + n) / 2 = 2 ^ (k - 1 + s) + n / 2 := by
      have h2 : 2 ^ (k + s) = 2 ^ (k - 1 + s) * 2 := by
        rw [show k + s = (k - 1 + s) + 1 by omega, pow_succ]
      rw [h2, Nat.add_comm, Nat.add_mul_div_right _ _ (by norm_num), Nat.add_comm]
    have hdiff :
        (if (2 ^ (k + s) + n + 1) % 2 ^ k = 0 then patternSeq k ((2 ^ (k + s) + n) / 2) + 1
          else patternSeq k ((2 ^ (k + s) + n) / 2)) -
        (if (n + 1) % 2 ^ k = 0 then patternSeq k (n / 2) + 1 else patternSeq k (n / 2)) =
        patternSeq k (2 ^ (k - 1 + s) + n / 2) - patternSeq k (n / 2) := by
      rw [hmod, hdiv]; split_ifs <;> ring
    rw [hdiff, ih (n / 2), Nat.div_div_eq_div_mul,
      show 2 * 2 ^ s = 2 ^ (s + 1) by rw [pow_succ]; ring]

private lemma exists_patternSeq_scale {k N : ℕ} (hk : 2 ≤ k) (hN : 2 ^ (k + 3) - 7 ≤ N) :
    ∃ s : ℕ, 3 ≤ s ∧ 2 ^ (k + s) - 2 ^ s + 1 ≤ N ∧ N ≤ 2 ^ (k + (s + 1)) - 2 ^ (s + 1) := by
  have hbase : 32 ≤ 2 ^ (k + 3) := by
    calc 32 = 2 ^ 5 := rfl
      _ ≤ 2 ^ (k + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : 2 ^ (k + 3) - 7 ≤ n
    · obtain ⟨s, hs3, hs1, hs2⟩ := ih hn
      by_cases hle : n + 1 ≤ 2 ^ (k + (s + 1)) - 2 ^ (s + 1)
      · exact ⟨s, hs3, by omega, hle⟩
      · refine ⟨s + 1, by omega, by omega, ?_⟩
        have h2 : 2 ^ (k + (s + 1 + 1)) = 2 * 2 ^ (k + (s + 1)) := by
          rw [show k + (s + 1 + 1) = (k + (s + 1)) + 1 by omega, pow_succ]; ring
        have h3 : 2 ^ (s + 1 + 1) = 2 * 2 ^ (s + 1) := by rw [pow_succ]; ring
        have h4 : 2 ≤ 2 ^ (k - 1) := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have h5 : 2 * 2 ^ (s + 1) < 2 ^ (k + (s + 1)) := by
          have : 2 ^ (k + (s + 1)) = 2 * 2 ^ (k - 1) * 2 ^ (s + 1) := by
            rw [show k + (s + 1) = 1 + (k - 1) + (s + 1) by omega, pow_add, pow_add, pow_one]
          nlinarith [Nat.one_le_pow (s + 1) 2 (by norm_num)]
        omega
    · refine ⟨3, le_rfl, by omega, ?_⟩
      have h1 : 2 ^ (k + (3 + 1)) = 2 * 2 ^ (k + 3) := by
        rw [show k + (3 + 1) = (k + 3) + 1 by omega, pow_succ]; ring
      omega

/-- For every `2 ≤ k` and `2 ^ (k + 3) - 7 ≤ N`, the ceiling of the $N$th $2$-adic complexity of
`patternSeq k` is at least `N / 6`. -/
theorem ceil_nthTwoAdicComplexity_patternSeq_ge {k N : ℕ} (hk : 2 ≤ k)
    (hN : 2 ^ (k + 3) - 7 ≤ N) :
    (N : ℝ) / 6 ≤ (⌈nthTwoAdicComplexity (patternSeq k) N⌉ : ℝ) := by
  obtain ⟨s, hs3, hs_lo, hs_hi⟩ := exists_patternSeq_scale hk hN
  set d := 2 ^ (k - 1)
  have hd2 : 2 ≤ d := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2k : 2 ^ k = 2 * d := by
    dsimp [d]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  set j := 2 ^ (k - 1 + s)
  set m := (d - 1) * 2 ^ s
  have hj_eq : j = d * 2 ^ s := by dsimp [j, d]; rw [pow_add]
  have hks_eq : 2 ^ (k + s) = 2 * d * 2 ^ s := by rw [pow_add, h2k]
  have hjm : j + m < N := by
    have h1 : j + m = 2 ^ (k + s) - 2 ^ s := by
      rw [hj_eq, hks_eq]
      calc d * 2 ^ s + (d - 1) * 2 ^ s = (d + (d - 1)) * 2 ^ s := (Nat.add_mul _ _ _).symm
        _ = (2 * d - 1) * 2 ^ s := by rw [show d + (d - 1) = 2 * d - 1 by omega]
        _ = 2 * d * 2 ^ s - 2 ^ s := by rw [Nat.sub_mul, one_mul]
    omega
  have hmoc : m + 1 ≤ nthMaxOrderComplexity (patternSeq k) N :=
    le_nthMaxOrderComplexity_of_collision (i := 0) (j := j) (m := m)
      (by dsimp [j]; positivity) hjm
      (fun u hu ↦ by
        rw [zero_add]
        have hdiff := patternSeq_two_pow_shift_sub (k := k) (by omega) s u
        have hdiv_lt : u / 2 ^ s < d - 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hu)
        have h0a : patternSeq k (u / 2 ^ s) = 0 := patternSeq_eq_zero_of_lt (by omega)
        have h0b : patternSeq k (d + u / 2 ^ s) = 0 := patternSeq_eq_zero_of_lt (by omega)
        dsimp [j, d] at h0b ⊢
        rw [h0a, h0b, sub_self] at hdiff
        exact (sub_eq_zero.mp hdiff).symm)
      (by
        intro heq
        rw [zero_add] at heq
        have hdiff_m := patternSeq_two_pow_shift_sub (k := k) (by omega) s m
        have hm_div : m / 2 ^ s = d - 1 := Nat.mul_div_cancel (d - 1) (by positivity)
        have h0a : patternSeq k (d - 1) = 0 := patternSeq_eq_zero_of_lt (by omega)
        have h1b : patternSeq k (d + (d - 1)) = 1 := by
          rw [show d + (d - 1) = 2 ^ k - 1 by omega]
          exact patternSeq_two_pow_sub_one (by omega)
        rw [hm_div] at hdiff_m
        change patternSeq k (j + m) - patternSeq k m =
          patternSeq k (d + (d - 1)) - patternSeq k (d - 1) at hdiff_m
        rw [← heq, sub_self, h1b, h0a, sub_zero] at hdiff_m
        exact zero_ne_one hdiff_m)
  have hthm1 := nthMaxOrderComplexity_le_ceil_nthTwoAdicComplexity_add_one (patternSeq k) N
  have hceil_real : (m : ℝ) ≤ (⌈nthTwoAdicComplexity (patternSeq k) N⌉ : ℝ) := by
    exact_mod_cast (show (m : ℤ) ≤ ⌈nthTwoAdicComplexity (patternSeq k) N⌉ by omega)
  have hN_le_6m : N ≤ 6 * m := by
    have hhi_eq : 2 ^ (k + (s + 1)) - 2 ^ (s + 1) = (4 * d - 2) * 2 ^ s := by
      have h1 : 2 ^ (k + (s + 1)) = 4 * d * 2 ^ s := by rw [pow_add, h2k, pow_succ]; ring
      have h2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
      rw [h1, h2, Nat.sub_mul]
    have h6m_eq : 6 * m = (6 * d - 6) * 2 ^ s := by
      dsimp [m]; rw [← mul_assoc, Nat.mul_sub_left_distrib, mul_one]
    have hcoef : (4 * d - 2) * 2 ^ s ≤ (6 * d - 6) * 2 ^ s :=
      Nat.mul_le_mul_right (2 ^ s) (by omega)
    omega
  have hN_real : (N : ℝ) ≤ 6 * (m : ℝ) := by exact_mod_cast hN_le_6m
  linarith

/-! ## Pattern Sequences Along Squares -/

/-- The binary Thue-Morse sequence sampled along squares, $n \mapsto t_{n^2}$. -/
def thueMorseSqSeq (n : ℕ) : ZMod 2 :=
  patternSeq 1 (n ^ 2)

theorem thueMorseSqSeq_def : thueMorseSqSeq = fun n ↦ patternSeq 1 (n ^ 2) :=
  Eq.refl _

@[simp]
theorem thueMorseSqSeq_apply (n : ℕ) : thueMorseSqSeq n = patternSeq 1 (n ^ 2) :=
  Eq.refl _

/-- The binary pattern sequence $\mathcal{P}_k$ sampled along squares, $n \mapsto p_{k, n^2}$. -/
def patternSqSeq (k n : ℕ) : ZMod 2 :=
  patternSeq k (n ^ 2)

theorem patternSqSeq_def (k : ℕ) : patternSqSeq k = fun n ↦ patternSeq k (n ^ 2) :=
  Eq.refl _

@[simp]
theorem patternSqSeq_apply (k n : ℕ) : patternSqSeq k n = patternSeq k (n ^ 2) :=
  Eq.refl _

private lemma thueMorse_two_pow_mul_add (L A : ℕ) {B : ℕ} (hB : B < 2 ^ L) :
    TauCeti.thueMorse (2 ^ L * A + B) = (TauCeti.thueMorse A != TauCeti.thueMorse B) := by
  induction L generalizing B with
  | zero =>
    rw [show B = 0 by omega, pow_zero, one_mul, add_zero, TauCeti.thueMorse_zero, Bool.bne_false]
  | succ L ih =>
    rcases Nat.even_or_odd' B with ⟨m, rfl | rfl⟩
    · have hm : m < 2 ^ L := by rw [pow_succ] at hB; omega
      rw [show 2 ^ (L + 1) * A + 2 * m = 2 * (2 ^ L * A + m) by rw [pow_succ]; ring,
        TauCeti.thueMorse_two_mul, TauCeti.thueMorse_two_mul, ih hm]
    · have hm : m < 2 ^ L := by rw [pow_succ] at hB; omega
      rw [show 2 ^ (L + 1) * A + (2 * m + 1) = 2 * (2 ^ L * A + m) + 1 by rw [pow_succ]; ring,
        TauCeti.thueMorse_two_mul_add_one, TauCeti.thueMorse_two_mul_add_one, ih hm]
      cases TauCeti.thueMorse A <;> cases TauCeti.thueMorse m <;> rfl

private lemma patternSeq_two_pow_mul_add {k L : ℕ} (hk : 1 ≤ k) (hL : 1 ≤ L) (A : ℕ) {B : ℕ}
    (hB : B < 2 ^ (L - 1)) :
    patternSeq k (2 ^ L * A + B) = patternSeq k A + patternSeq k B := by
  induction L generalizing B with
  | zero => omega
  | succ L ih =>
    rcases eq_or_ne L 0 with rfl | hL0
    · rw [show B = 0 by simpa using hB, pow_one, add_zero, patternSeq_two_mul hk, patternSeq_zero,
        add_zero]
    · have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL0
      have hBL : B < 2 ^ L := by simpa using hB
      rw [patternSeq_apply_of_one_le hk (2 ^ (L + 1) * A + B), patternSeq_apply_of_one_le hk B]
      have hdiv : (2 ^ (L + 1) * A + B) / 2 = 2 ^ L * A + B / 2 := by
        rw [show 2 ^ (L + 1) * A + B = B + (2 ^ L * A) * 2 by rw [pow_succ]; ring,
          Nat.add_mul_div_right _ _ (by norm_num), add_comm]
      have hB2 : B / 2 < 2 ^ (L - 1) := by
        have : 2 ^ L = 2 ^ (L - 1) * 2 := by
          conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ]
        omega
      rw [hdiv, ih hL1 hB2]
      by_cases hkL : k ≤ L + 1
      · have hmod : (2 ^ (L + 1) * A + B + 1) % 2 ^ k = (B + 1) % 2 ^ k := by
          have hdvd : 2 ^ (L + 1) * A = (2 ^ (L + 1 - k) * A) * 2 ^ k := by
            rw [mul_right_comm, ← pow_add, show L + 1 - k + k = L + 1 by omega]
          rw [show 2 ^ (L + 1) * A + B + 1 = B + 1 + 2 ^ (L + 1) * A by ring, hdvd,
            Nat.add_mul_mod_self_right]
        rw [hmod]; split_ifs <;> ring
      · have hnotB : (B + 1) % 2 ^ k ≠ 0 := by
          have hlt : B + 1 < 2 ^ k := by
            have : 2 ^ L < 2 ^ k := pow_lt_pow_right₀ (by norm_num) (by omega)
            omega
          rw [Nat.mod_eq_of_lt hlt]; omega
        have hnotA : (2 ^ (L + 1) * A + B + 1) % 2 ^ k ≠ 0 := by
          intro h0
          have hdvd_k : 2 ^ k ∣ 2 ^ (L + 1) * A + B + 1 := Nat.dvd_of_mod_eq_zero h0
          have hdvd_L : 2 ^ (L + 1) ∣ 2 ^ k := pow_dvd_pow 2 (by omega)
          have hdvd_sum : 2 ^ (L + 1) ∣ 2 ^ (L + 1) * A + (B + 1) := by
            simpa [add_assoc] using dvd_trans hdvd_L hdvd_k
          have hdvd_B1 : 2 ^ (L + 1) ∣ B + 1 := (Nat.dvd_add_right ⟨A, rfl⟩).mp hdvd_sum
          have hle_B1 : 2 ^ (L + 1) ≤ B + 1 := Nat.le_of_dvd (by omega) hdvd_B1
          rw [pow_succ] at hle_B1
          omega
        simp only [hnotA, hnotB, ↓reduceIte]

private lemma two_le_nthTwoAdicMin_of_zero_one {s : ℕ → ZMod 2} (h0 : s 0 = 0) (h1 : s 1 = 1) :
    2 ≤ nthTwoAdicMin s 2 := by
  obtain ⟨f, q, hq_odd, hcong, hmax⟩ := exists_rep_nthTwoAdicMin s 2
  by_contra! hlt
  have h1_min := one_le_nthTwoAdicMin s 2
  have hf_abs : f.natAbs ≤ 1 := by omega
  have hq_abs : q.natAbs ≤ 1 := by omega
  have hsum : prefixDyadicSum s 2 = 2 := by
    simp [prefixDyadicSum_succ, h0, h1, zmod2_val_one]
  rw [hsum] at hcong
  rcases hq_odd with ⟨t, rfl⟩
  have hq_cases : 2 * t + 1 = 1 ∨ 2 * t + 1 = -1 := by omega
  have hf_cases : f = -1 ∨ f = 0 ∨ f = 1 := by omega
  rw [Int.modEq_iff_dvd] at hcong
  rcases hcong with ⟨z, hz⟩
  rcases hq_cases with hq1 | hq1 <;> rcases hf_cases with rfl | rfl | rfl <;> omega

private lemma thueMorse_nine_eq_false : TauCeti.thueMorse 9 = false := by
  rw [show (9 : ℕ) = 2 ^ 3 + 1 from rfl, TauCeti.thueMorse_two_pow_add (by norm_num),
    TauCeti.thueMorse_one, Bool.not_true]

private lemma thueMorse_twentyFive_eq_true : TauCeti.thueMorse 25 = true := by
  rw [show (25 : ℕ) = 2 ^ 4 + 9 from rfl, TauCeti.thueMorse_two_pow_add (by norm_num),
    thueMorse_nine_eq_false, Bool.not_false]

private lemma thueMorseSqSeq_small_vals :
    thueMorseSqSeq 0 = 0 ∧ thueMorseSqSeq 1 = 1 ∧ thueMorseSqSeq 2 = 1 ∧
      thueMorseSqSeq 3 = 0 ∧ thueMorseSqSeq 7 = 1 ∧ thueMorseSqSeq 8 = 1 ∧
      thueMorseSqSeq 9 = 1 := by
  have h49 : TauCeti.thueMorse 49 = true := by
    rw [show (49 : ℕ) = 2 ^ 5 + (2 ^ 4 + 1) from rfl,
      TauCeti.thueMorse_two_pow_add (by norm_num), TauCeti.thueMorse_two_pow_add (by norm_num),
      TauCeti.thueMorse_one, Bool.not_not]
  have h81 : TauCeti.thueMorse 81 = true := by
    rw [show (81 : ℕ) = 2 ^ 6 + (2 ^ 4 + 1) from rfl,
      TauCeti.thueMorse_two_pow_add (by norm_num), TauCeti.thueMorse_two_pow_add (by norm_num),
      TauCeti.thueMorse_one, Bool.not_not]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [thueMorseSqSeq_apply, one_pow, patternSeq_one_eq_thueMorse, TauCeti.thueMorse_one]; rfl
  · rw [thueMorseSqSeq_apply, show 2 ^ 2 = 2 ^ 2 from rfl, patternSeq_one_eq_thueMorse,
      TauCeti.thueMorse_two_pow]; rfl
  · rw [thueMorseSqSeq_apply, show 3 ^ 2 = 9 from rfl, patternSeq_one_eq_thueMorse,
      thueMorse_nine_eq_false]; rfl
  · rw [thueMorseSqSeq_apply, show 7 ^ 2 = 49 from rfl, patternSeq_one_eq_thueMorse, h49]; rfl
  · rw [thueMorseSqSeq_apply, show 8 ^ 2 = 2 ^ 6 from rfl, patternSeq_one_eq_thueMorse,
      TauCeti.thueMorse_two_pow]; rfl
  · rw [thueMorseSqSeq_apply, show 9 ^ 2 = 81 from rfl, patternSeq_one_eq_thueMorse, h81]; rfl

/-- For every `N`, the ceiling of the $N$th $2$-adic complexity of the Thue-Morse sequence along
squares `thueMorseSqSeq` is at least `√(2N / 5) - 1`. -/
theorem ceil_nthTwoAdicComplexity_thueMorse_sq_ge (N : ℕ) :
    Real.sqrt (2 * (N : ℝ) / 5) - 1 ≤ (⌈nthTwoAdicComplexity thueMorseSqSeq N⌉ : ℝ) := by
  obtain ⟨ht0, ht1, ht2, ht3, ht7, ht8, ht9⟩ := thueMorseSqSeq_small_vals
  by_cases hN2 : N ≤ 2
  · have hnonneg : (0 : ℝ) ≤ (⌈nthTwoAdicComplexity thueMorseSqSeq N⌉ : ℝ) := by
      exact_mod_cast Int.ceil_nonneg (nthTwoAdicComplexity_nonneg thueMorseSqSeq N)
    have hsq : Real.sqrt (2 * (N : ℝ) / 5) ≤ 1 := by
      rw [← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      have : (N : ℝ) ≤ 2 := by exact_mod_cast hN2
      linarith
    linarith
  · by_cases hN10 : N ≤ 10
    · have hmin2 : 2 ≤ nthTwoAdicMin thueMorseSqSeq N :=
        (two_le_nthTwoAdicMin_of_zero_one ht0 ht1).trans
          (nthTwoAdicMin_mono thueMorseSqSeq (by omega : 2 ≤ N))
      have hphi1 : 1 ≤ nthTwoAdicComplexity thueMorseSqSeq N := by
        rw [nthTwoAdicComplexity_eq_logb]
        calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
          _ ≤ Real.logb 2 (nthTwoAdicMin thueMorseSqSeq N : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hmin2)
      have hceil : (1 : ℝ) ≤ (⌈nthTwoAdicComplexity thueMorseSqSeq N⌉ : ℝ) :=
        hphi1.trans (Int.le_ceil _)
      have hsq : Real.sqrt (2 * (N : ℝ) / 5) ≤ 2 := by
        calc Real.sqrt (2 * (N : ℝ) / 5) ≤ Real.sqrt ((2 : ℝ) ^ 2) := by
              apply Real.sqrt_le_sqrt
              have : (N : ℝ) ≤ 10 := by exact_mod_cast hN10
              linarith
          _ = 2 := Real.sqrt_sq (by norm_num)
      linarith
    · by_cases hN20 : N ≤ 20
      · have hmoc10 : 3 ≤ nthMaxOrderComplexity thueMorseSqSeq 10 :=
          le_nthMaxOrderComplexity_of_collision (i := 1) (j := 7) (m := 2) (by omega) (by omega)
            (fun u hu ↦ by
              match u, hu with
              | 0, _ => change thueMorseSqSeq 1 = thueMorseSqSeq 7; rw [ht1, ht7]
              | 1, _ => change thueMorseSqSeq 2 = thueMorseSqSeq 8; rw [ht2, ht8])
            (by change thueMorseSqSeq 3 ≠ thueMorseSqSeq 9; rw [ht3, ht9]; exact zero_ne_one)
        have hmoc := hmoc10.trans (nthMaxOrderComplexity_mono thueMorseSqSeq (by omega : 10 ≤ N))
        have hthm1 := nthMaxOrderComplexity_le_ceil_nthTwoAdicComplexity_add_one thueMorseSqSeq N
        have hceil_real : (2 : ℝ) ≤ (⌈nthTwoAdicComplexity thueMorseSqSeq N⌉ : ℝ) := by
          exact_mod_cast (show (2 : ℤ) ≤ ⌈nthTwoAdicComplexity thueMorseSqSeq N⌉ by omega)
        have hsq : Real.sqrt (2 * (N : ℝ) / 5) ≤ 3 := by
          calc Real.sqrt (2 * (N : ℝ) / 5) ≤ Real.sqrt ((3 : ℝ) ^ 2) := by
                apply Real.sqrt_le_sqrt
                have : (N : ℝ) ≤ 20 := by exact_mod_cast hN20
                linarith
            _ = 3 := Real.sqrt_sq (by norm_num)
        linarith
      · obtain ⟨r, hr1, hr2⟩ := exists_thueMorse_scale (N := N) (by omega)
        have hr2_ge : 2 ≤ r := by rcases r with _ | _ | r <;> omega
        set s := r + 1
        set i := 2 ^ s
        set j := 2 ^ (s + 1)
        set w := 2 ^ r
        have hjw : j + w = 5 * 2 ^ r := by dsimp [j, w, s]; rw [pow_succ 2, pow_succ 2]; ring
        have hdiff_w : thueMorseSqSeq (i + w) ≠ thueMorseSqSeq (j + w) := by
          have hiw_sq : (i + w) ^ 2 = 2 ^ (2 * r) * 9 := by
            have : i + w = 3 * 2 ^ r := by dsimp [i, w, s]; rw [pow_succ 2]; ring
            rw [this, mul_pow, ← pow_mul, mul_comm r 2]; ring
          have hjw_sq : (j + w) ^ 2 = 2 ^ (2 * r) * 25 := by
            rw [hjw, mul_pow, ← pow_mul, mul_comm r 2]; ring
          simp only [thueMorseSqSeq_apply, hiw_sq, hjw_sq, patternSeq_one_eq_thueMorse,
            TauCeti.thueMorse_two_pow_mul, thueMorse_nine_eq_false, thueMorse_twentyFive_eq_true]
          exact zero_ne_one
        classical
        have hex : ∃ u, thueMorseSqSeq (i + u) ≠ thueMorseSqSeq (j + u) := ⟨w, hdiff_w⟩
        set m := Nat.find hex
        have hm_spec : thueMorseSqSeq (i + m) ≠ thueMorseSqSeq (j + m) := Nat.find_spec hex
        have hm_le_w : m ≤ w := Nat.find_min' hex hdiff_w
        have hij : i < j := by
          dsimp [i, j]; rw [pow_succ 2]
          have : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by norm_num)
          omega
        have hmoc : m + 1 ≤ nthMaxOrderComplexity thueMorseSqSeq N :=
          le_nthMaxOrderComplexity_of_collision hij (by omega)
            (fun u hu ↦ by by_contra hne; exact Nat.find_min hex hu hne) hm_spec
        have hm_sq : 2 ^ (s + 1) ≤ m ^ 2 := by
          by_contra! hu_sq
          have hu_lt_r : m < 2 ^ r := by
            by_contra! hge
            have h1 : (2 ^ r) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hge 2
            have h2 : 2 ^ (s + 1) ≤ (2 ^ r) ^ 2 := by
              rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
            omega
          have hi_eq : (i + m) ^ 2 = 2 ^ (s + 1) * (2 ^ r + m) + m ^ 2 := by
            dsimp [i, s]; rw [pow_succ 2, pow_succ 2]; ring
          have hj_eq : (j + m) ^ 2 = 2 ^ (s + 2) * (2 ^ s + m) + m ^ 2 := by
            dsimp [j, s]; rw [pow_succ 2, pow_succ 2, pow_succ 2]; ring
          have hm_lt_s2 : m ^ 2 < 2 ^ (s + 2) := by
            rw [show s + 2 = (s + 1) + 1 by omega, pow_succ 2]; omega
          have hm_lt_s : m < 2 ^ s := by dsimp [s]; rw [pow_succ 2]; omega
          have hval : thueMorseSqSeq (i + m) = thueMorseSqSeq (j + m) := by
            simp only [thueMorseSqSeq_apply, patternSeq_one_eq_thueMorse, hi_eq, hj_eq]
            rw [thueMorse_two_pow_mul_add (s + 1) (2 ^ r + m) hu_sq,
              thueMorse_two_pow_mul_add (s + 2) (2 ^ s + m) hm_lt_s2,
              TauCeti.thueMorse_two_pow_add hu_lt_r, TauCeti.thueMorse_two_pow_add hm_lt_s]
          exact hm_spec hval
        have hthm1 := nthMaxOrderComplexity_le_ceil_nthTwoAdicComplexity_add_one thueMorseSqSeq N
        have hceil_m : (m : ℝ) ≤ (⌈nthTwoAdicComplexity thueMorseSqSeq N⌉ : ℝ) := by
          exact_mod_cast (show (m : ℤ) ≤ ⌈nthTwoAdicComplexity thueMorseSqSeq N⌉ by omega)
        have hsq_le : Real.sqrt (2 * (N : ℝ) / 5) ≤ (m : ℝ) := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (m : ℝ))]
          apply Real.sqrt_le_sqrt
          have h5m : 2 * N ≤ 5 * m ^ 2 := by
            calc 2 * N ≤ 2 * (5 * 2 ^ s) := by dsimp [s]; omega
              _ = 5 * 2 ^ (s + 1) := by rw [pow_succ 2]; ring
              _ ≤ 5 * m ^ 2 := Nat.mul_le_mul_left 5 hm_sq
          have h5m_real : 2 * (N : ℝ) ≤ 5 * (m : ℝ) ^ 2 := by exact_mod_cast h5m
          linarith
        linarith

private lemma patternSeq_two_25_ne_81 : patternSeq 2 25 ≠ patternSeq 2 81 := by
  have h25 : patternSeq 2 25 = 1 := by
    rw [show (25 : ℕ) = 2 ^ 3 * 3 + 1 from rfl,
      patternSeq_two_pow_mul_add (by omega) (by omega) 3 (by norm_num),
      show (3 : ℕ) = 2 ^ 2 - 1 from rfl, patternSeq_two_pow_sub_one (by omega),
      patternSeq_eq_zero_of_lt (by norm_num), add_zero]
  have h81 : patternSeq 2 81 = 0 := by
    rw [show (81 : ℕ) = 2 ^ 4 * (2 ^ 2 * 1 + 1) + 1 from rfl,
      patternSeq_two_pow_mul_add (by omega) (by omega) _ (by norm_num),
      patternSeq_two_pow_mul_add (by omega) (by omega) 1 (by norm_num),
      patternSeq_eq_zero_of_lt (by norm_num), add_zero, add_zero]
  rw [h25, h81]; exact one_ne_zero

private lemma patternSeq_sq_mismatch_exists {k s : ℕ} (hk : 2 ≤ k) (hs : 2 * k ≤ s) :
    ∃ w : ℕ, 2 ^ (s + 1) + w < 2 ^ (s + 2) ∧
      patternSqSeq k (2 ^ s + w) ≠ patternSqSeq k (2 ^ (s + 1) + w) := by
  by_cases hk2 : k = 2
  · subst hk2
    refine ⟨2 ^ (s - 2), ?_, ?_⟩
    · have hpos : 1 ≤ 2 ^ (s - 2) := Nat.one_le_pow _ 2 (by norm_num)
      have h1 : 2 ^ (s + 1) = 8 * 2 ^ (s - 2) := by
        conv_lhs => rw [show s + 1 = (s - 2) + 3 by omega, pow_add]
        ring
      have h2 : 2 ^ (s + 2) = 16 * 2 ^ (s - 2) := by
        conv_lhs => rw [show s + 2 = (s - 2) + 4 by omega, pow_add]
        ring
      omega
    · have hi_sq : (2 ^ s + 2 ^ (s - 2)) ^ 2 = 2 ^ (2 * (s - 2)) * 25 := by
        have h4 : 2 ^ s = 4 * 2 ^ (s - 2) := by
          conv_lhs => rw [show s = (s - 2) + 2 by omega, pow_add]
          ring
        have hbase : 2 ^ s + 2 ^ (s - 2) = 5 * 2 ^ (s - 2) := by rw [h4]; ring
        rw [hbase, mul_pow, ← pow_mul, mul_comm (s - 2) 2]; ring
      have hj_sq : (2 ^ (s + 1) + 2 ^ (s - 2)) ^ 2 = 2 ^ (2 * (s - 2)) * 81 := by
        have h8 : 2 ^ (s + 1) = 8 * 2 ^ (s - 2) := by
          conv_lhs => rw [show s + 1 = (s - 2) + 3 by omega, pow_add]
          ring
        have hbase : 2 ^ (s + 1) + 2 ^ (s - 2) = 9 * 2 ^ (s - 2) := by rw [h8]; ring
        rw [hbase, mul_pow, ← pow_mul, mul_comm (s - 2) 2]; ring
      rw [patternSqSeq_apply, patternSqSeq_apply, hi_sq, hj_sq,
        patternSeq_two_pow_mul (by omega), patternSeq_two_pow_mul (by omega)]
      exact patternSeq_two_25_ne_81
  · have hk3 : 3 ≤ k := by omega
    refine ⟨2 ^ s - 2 ^ (s - k), ?_, ?_⟩
    · have hle : 2 ^ (s - k) ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
      have hpos : 1 ≤ 2 ^ (s - k) := Nat.one_le_pow _ 2 (by norm_num)
      have hs1 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ 2]; ring
      have hs2 : 2 ^ (s + 2) = 4 * 2 ^ s := by rw [pow_succ 2, pow_succ 2]; ring
      omega
    · set p := 2 ^ k
      set q := 2 ^ (s - k)
      have hp8 : 8 ≤ p := by
        dsimp [p]
        calc 8 = 2 ^ 3 := rfl
          _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk3
      have hsk : 2 ^ s = p * q := by
        dsimp [p, q]; rw [← pow_add, show k + (s - k) = s by omega]
      have hi_base : 2 ^ s + (2 ^ s - q) = (2 ^ (k + 1) - 1) * q := by
        have h2k1 : 2 ^ (k + 1) = 2 * p := by dsimp [p]; rw [pow_succ 2]; ring
        rw [hsk, h2k1]
        calc p * q + (p * q - q) = p * q + (p - 1) * q := by
              rw [Nat.sub_mul, one_mul]
          _ = (p + (p - 1)) * q := (Nat.add_mul _ _ _).symm
          _ = (2 * p - 1) * q := by rw [show p + (p - 1) = 2 * p - 1 by omega]
      have hj_base : 2 ^ (s + 1) + (2 ^ s - q) = (3 * p - 1) * q := by
        have hs1 : 2 ^ (s + 1) = 2 * p * q := by rw [pow_succ 2, hsk]; ring
        rw [hs1, hsk]
        calc 2 * p * q + (p * q - q) = 2 * p * q + (p - 1) * q := by
              rw [Nat.sub_mul, one_mul]
          _ = (2 * p + (p - 1)) * q := (Nat.add_mul _ _ _).symm
          _ = (3 * p - 1) * q := by rw [show 2 * p + (p - 1) = 3 * p - 1 by omega]
      have hi_sq : (2 ^ s + (2 ^ s - q)) ^ 2 = 2 ^ (2 * (s - k)) * (2 ^ (k + 1) - 1) ^ 2 := by
        rw [hi_base, mul_pow]; dsimp [q]; rw [← pow_mul, mul_comm (s - k) 2, mul_comm]
      have hj_sq : (2 ^ (s + 1) + (2 ^ s - q)) ^ 2 = 2 ^ (2 * (s - k)) * (3 * p - 1) ^ 2 := by
        rw [hj_base, mul_pow]; dsimp [q]; rw [← pow_mul, mul_comm (s - k) 2, mul_comm]
      rw [patternSqSeq_apply, patternSqSeq_apply, hi_sq, hj_sq,
        patternSeq_two_pow_mul (by omega), patternSeq_two_pow_mul (by omega)]
      have hlhs : patternSeq k ((2 ^ (k + 1) - 1) ^ 2) = 1 := by
        set u := p - 1
        have hu1 : p = u + 1 := by omega
        have h2k1 : 2 ^ (k + 1) = 2 * p := by dsimp [p]; rw [pow_succ 2]; ring
        have h2k2 : 2 ^ (k + 2) = 4 * p := by
          dsimp [p]; rw [show k + 2 = k + 1 + 1 by omega, pow_succ 2, pow_succ 2]; ring
        have hu2 : 2 ^ (k + 1) - 1 = 2 * u + 1 := by omega
        have hexp : (2 ^ (k + 1) - 1) ^ 2 = 2 ^ (k + 2) * u + 1 := by
          rw [hu2, h2k2, hu1]; ring
        have hlt_one : 1 < 2 ^ (k + 2 - 1) := Nat.one_lt_pow (by omega) (by norm_num)
        rw [hexp, patternSeq_two_pow_mul_add (by omega) (by omega) u hlt_one,
          show u = 2 ^ k - 1 from rfl, patternSeq_two_pow_sub_one (by omega),
          patternSeq_eq_zero_of_lt (by omega), add_zero]
      have hrhs : patternSeq k ((3 * p - 1) ^ 2) = 0 := by
        set v := p - 6
        have hv1 : p = v + 6 := by omega
        have hv2 : 3 * p - 1 = 3 * v + 17 := by omega
        have hk3_pow : 2 ^ (k + 3) = 8 * p := by dsimp [p]; rw [pow_add]; ring
        have hexp : (3 * p - 1) ^ 2 = p * (2 ^ (k + 3) * 1 + v) + 1 := by
          rw [hv2, hk3_pow, hv1]; ring
        have hlt1 : 1 < 2 ^ (k - 1) := Nat.one_lt_pow (by omega) (by norm_num)
        have hlt2 : v < 2 ^ (k + 3 - 1) := by
          have : p < 2 ^ (k + 2) := pow_lt_pow_right₀ (by norm_num) (by omega)
          rw [show k + 3 - 1 = k + 2 by omega]; omega
        rw [hexp, show p = 2 ^ k from rfl,
          patternSeq_two_pow_mul_add (by omega) (by omega) _ hlt1,
          patternSeq_two_pow_mul_add (by omega) (by omega) 1 hlt2,
          patternSeq_eq_zero_of_lt (by omega), patternSeq_eq_zero_of_lt (by omega)]
        simp
      rw [hlhs, hrhs]
      exact one_ne_zero

/-- For every `2 ≤ k` and `2 ^ (2 * k + 2) ≤ N`, the ceiling of the $N$th $2$-adic complexity of
`patternSqSeq k` is at least `√(N / 8) - 1`. -/
theorem ceil_nthTwoAdicComplexity_patternSeq_sq_ge {k N : ℕ} (hk : 2 ≤ k)
    (hN : 2 ^ (2 * k + 2) ≤ N) :
    Real.sqrt ((N : ℝ) / 8) - 1 ≤ (⌈nthTwoAdicComplexity (patternSqSeq k) N⌉ : ℝ) := by
  have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hlog_ge : 2 * k + 2 ≤ Nat.log 2 N :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hN
  set s := Nat.log 2 N - 2
  have hs_ge : 2 * k ≤ s := by omega
  have hs_lo : 2 ^ (s + 2) ≤ N := by
    rw [show s + 2 = Nat.log 2 N by omega]
    exact Nat.pow_log_le_self 2 (by omega)
  have hs_hi : N < 2 ^ (s + 3) := by
    rw [show s + 3 = Nat.log 2 N + 1 by omega]
    exact Nat.lt_pow_succ_log_self (by norm_num) N
  obtain ⟨w, hw_lt, hw_ne⟩ := patternSeq_sq_mismatch_exists hk hs_ge
  classical
  set i := 2 ^ s
  set j := 2 ^ (s + 1)
  have hex : ∃ u, patternSqSeq k (i + u) ≠ patternSqSeq k (j + u) := ⟨w, hw_ne⟩
  set m := Nat.find hex
  have hm_spec : patternSqSeq k (i + m) ≠ patternSqSeq k (j + m) := Nat.find_spec hex
  have hm_le_w : m ≤ w := Nat.find_min' hex hw_ne
  have hjm : j + m < N := by dsimp [j]; omega
  have hij : i < j := by
    dsimp [i, j]; rw [pow_succ 2]
    have : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by norm_num)
    omega
  have hmoc : m + 1 ≤ nthMaxOrderComplexity (patternSqSeq k) N :=
    le_nthMaxOrderComplexity_of_collision hij hjm
      (fun u hu ↦ by by_contra hne; exact Nat.find_min hex hu hne) hm_spec
  have hm_sq : 2 ^ s ≤ m ^ 2 := by
    by_contra! hu_sq
    have hm_lt_s2 : m < 2 ^ (s - 2) := by
      by_contra! hge
      have h1 : (2 ^ (s - 2)) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hge 2
      have h2 : 2 ^ s ≤ (2 ^ (s - 2)) ^ 2 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      omega
    have hi_eq : (i + m) ^ 2 = 2 ^ (s + 1) * (2 ^ (s - 1) * 1 + m) + m ^ 2 := by
      have h1 : 2 ^ s = 2 * 2 ^ (s - 1) := by
        conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ 2]
        ring
      have h2 : 2 ^ (s + 1) = 4 * 2 ^ (s - 1) := by rw [pow_succ 2, h1]; ring
      dsimp [i]; rw [h2, h1]; ring
    have hj_eq : (j + m) ^ 2 = 2 ^ (s + 2) * (2 ^ s * 1 + m) + m ^ 2 := by
      dsimp [j]; rw [pow_succ 2, pow_succ 2]; ring
    have hm_sq_s1 : m ^ 2 < 2 ^ (s + 2 - 1) := by
      have : 2 ^ s < 2 ^ (s + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
      simpa using hu_sq.trans this
    have hm_lt_s1 : m < 2 ^ (s - 1) :=
      hm_lt_s2.trans (pow_lt_pow_right₀ (by norm_num) (by omega))
    have hval : patternSqSeq k (i + m) = patternSqSeq k (j + m) := by
      simp only [patternSqSeq_apply, hi_eq, hj_eq]
      rw [patternSeq_two_pow_mul_add (by omega) (by omega) _ (by simpa using hu_sq),
        patternSeq_two_pow_mul_add (by omega) (by omega) _ hm_sq_s1,
        patternSeq_two_pow_mul_add (by omega) (by omega) 1 (by
          simpa [show s - 1 - 1 = s - 2 by omega] using hm_lt_s2),
        patternSeq_two_pow_mul_add (by omega) (by omega) 1 hm_lt_s1]
    exact hm_spec hval
  have hthm1 := nthMaxOrderComplexity_le_ceil_nthTwoAdicComplexity_add_one (patternSqSeq k) N
  have hceil_m : (m : ℝ) ≤ (⌈nthTwoAdicComplexity (patternSqSeq k) N⌉ : ℝ) := by
    exact_mod_cast (show (m : ℤ) ≤ ⌈nthTwoAdicComplexity (patternSqSeq k) N⌉ by omega)
  have hsq_le : Real.sqrt ((N : ℝ) / 8) ≤ (m : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (m : ℝ))]
    apply Real.sqrt_le_sqrt
    have h8m : N ≤ 8 * m ^ 2 := by
      have : 2 ^ (s + 3) = 8 * 2 ^ s := by rw [pow_add]; ring
      have : 8 * 2 ^ s ≤ 8 * m ^ 2 := Nat.mul_le_mul_left 8 hm_sq
      omega
    have h8m_real : (N : ℝ) ≤ 8 * (m : ℝ) ^ 2 := by exact_mod_cast h8m
    linarith
  linarith

/-! ## Zeckendorf Sum-of-Digits Parity Sequence -/

/-- The Zeckendorf sum-of-digits function $s_Z(n)$, equal to the number of Fibonacci summands in
the canonical Zeckendorf representation of `n`. -/
def zeckendorfDigitSum (n : ℕ) : ℕ :=
  (Nat.zeckendorf n).length

theorem zeckendorfDigitSum_def : zeckendorfDigitSum = fun n ↦ (Nat.zeckendorf n).length :=
  Eq.refl _

@[simp]
theorem zeckendorfDigitSum_apply (n : ℕ) :
    zeckendorfDigitSum n = (Nat.zeckendorf n).length :=
  Eq.refl _

/-- The binary parity sequence $u_n = s_Z(n) \bmod 2$ of the Zeckendorf sum-of-digits function. -/
def zeckendorfParitySeq (n : ℕ) : ZMod 2 :=
  (zeckendorfDigitSum n : ZMod 2)

theorem zeckendorfParitySeq_def :
    zeckendorfParitySeq = fun n ↦ (zeckendorfDigitSum n : ZMod 2) :=
  Eq.refl _

@[simp]
theorem zeckendorfParitySeq_apply (n : ℕ) :
    zeckendorfParitySeq n = (zeckendorfDigitSum n : ZMod 2) :=
  Eq.refl _

private lemma zeckendorf_fib_add_of_lt {a n : ℕ} (ha : 3 ≤ a) (hn : n < Nat.fib (a - 1)) :
    Nat.zeckendorf (Nat.fib a + n) = a :: Nat.zeckendorf n := by
  have hrep : (a :: Nat.zeckendorf n).IsZeckendorfRep := by
    rw [List.isZeckendorfRep_cons_iff]
    refine ⟨by omega, ?_, Nat.isZeckendorfRep_zeckendorf n⟩
    intro b hb
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [Nat.zeckendorf_zero] at hb
    · rw [Nat.zeckendorf_of_pos (Nat.pos_of_ne_zero hn0)] at hb
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst hb
      have hlt : n.greatestFib < a - 1 := Nat.greatestFib_lt.mpr hn
      omega
  have hsum : ((a :: Nat.zeckendorf n).map Nat.fib).sum = Nat.fib a + n := by
    simp [Nat.sum_zeckendorf_fib]
  rw [← hsum, Nat.zeckendorf_sum_fib hrep]

private lemma zeckendorf_fib_succ_add_fib_pred {k : ℕ} (hk : 4 ≤ k) :
    Nat.zeckendorf (Nat.fib (k + 1) + Nat.fib (k - 1)) = [k + 1, k - 1] := by
  have hrep : ([k + 1, k - 1] : List ℕ).IsZeckendorfRep := by
    rw [List.isZeckendorfRep_cons_iff, List.isZeckendorfRep_singleton_iff]
    refine ⟨by omega, ?_, by omega⟩
    intro b hb
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    omega
  have hsum : (([k + 1, k - 1] : List ℕ).map Nat.fib).sum =
      Nat.fib (k + 1) + Nat.fib (k - 1) := by simp
  rw [← hsum, Nat.zeckendorf_sum_fib hrep]

private lemma zeckendorfParitySeq_zero_eq : zeckendorfParitySeq 0 = 0 := by
  simp [Nat.zeckendorf_zero]

private lemma zeckendorfParitySeq_one_eq : zeckendorfParitySeq 1 = 1 := by
  rw [zeckendorfParitySeq_apply, zeckendorfDigitSum_apply, show (1 : ℕ) = Nat.fib 2 from rfl,
    Nat.zeckendorf_fib (by omega)]
  rfl

private lemma one_div_twenty_mul_le_nthTwoAdicComplexity_zeckendorf {N : ℕ} (hN : 2 ≤ N) :
    (1 / 20 : ℝ) * (N : ℝ) ≤ nthTwoAdicComplexity zeckendorfParitySeq N := by
  by_cases hN20 : N ≤ 20
  · have hmin2 : 2 ≤ nthTwoAdicMin zeckendorfParitySeq N :=
      (two_le_nthTwoAdicMin_of_zero_one zeckendorfParitySeq_zero_eq
        zeckendorfParitySeq_one_eq).trans (nthTwoAdicMin_mono zeckendorfParitySeq hN)
    have hphi1 : 1 ≤ nthTwoAdicComplexity zeckendorfParitySeq N := by
      rw [nthTwoAdicComplexity_eq_logb]
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 (nthTwoAdicMin zeckendorfParitySeq N : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hmin2)
    have hN_real : (N : ℝ) ≤ 20 := by exact_mod_cast hN20
    linarith
  · have hfib8 : Nat.fib 8 ≤ N := by
      have : Nat.fib 8 = 21 := by decide
      omega
    set g := Nat.greatestFib N
    have hg8 : 8 ≤ g := Nat.le_greatestFib.mpr hfib8
    set k := g - 2
    have hk6 : 6 ≤ k := by omega
    set i := Nat.fib k
    set j := Nat.fib (k + 1)
    set m := Nat.fib (k - 1)
    have hij : i < j := Nat.fib_lt_fib_succ (n := k) (by omega)
    have hm_lt_i : m < i := by
      dsimp [m, i]
      have hlt := Nat.fib_lt_fib_succ (n := k - 1) (by omega)
      rwa [show k - 1 + 1 = k by omega] at hlt
    have hjm : j + m < N := by
      have hfg : Nat.fib g ≤ N := Nat.fib_greatestFib_le N
      have hk2 : Nat.fib g = i + j := by
        dsimp [i, j]; rw [show g = k + 2 by omega, Nat.fib_add_two]
      omega
    have hmoc : m + 1 ≤ nthMaxOrderComplexity zeckendorfParitySeq N :=
      le_nthMaxOrderComplexity_of_collision hij hjm
        (fun u hu ↦ by
          simp only [zeckendorfParitySeq_apply, zeckendorfDigitSum_apply]
          have hu' : u < Nat.fib ((k + 1) - 1) := by
            simpa using hu.trans hm_lt_i
          rw [zeckendorf_fib_add_of_lt (by omega) hu, zeckendorf_fib_add_of_lt (by omega) hu']
          simp)
        (by
          have hlhs : zeckendorfParitySeq (i + m) = 1 := by
            have him : i + m = Nat.fib (k + 1) := by
              have hf := Nat.fib_add_two (n := k - 1)
              rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at hf
              dsimp [i, m]; omega
            rw [him, zeckendorfParitySeq_apply, zeckendorfDigitSum_apply,
              Nat.zeckendorf_fib (by omega)]
            rfl
          have hrhs : zeckendorfParitySeq (j + m) = 0 := by
            dsimp [j, m]
            rw [zeckendorfParitySeq_apply, zeckendorfDigitSum_apply,
              zeckendorf_fib_succ_add_fib_pred (by omega)]
            simp only [List.length_cons, List.length_nil]
            decide
          rw [hlhs, hrhs]; exact one_ne_zero)
    have hsub := sub_two_lt_nthTwoAdicComplexity zeckendorfParitySeq N
    have hm_ge5 : 5 ≤ m := by
      have h5 : Nat.fib 5 = 5 := by decide
      rw [← h5]; exact Nat.fib_mono (by omega)
    have hN_lt : N < 8 * m := by
      have hlt_g1 : N < Nat.fib (g + 1) := Nat.lt_fib_greatestFib_add_one N
      have hfk2 : Nat.fib (k - 2) ≤ m := Nat.fib_mono (by omega)
      have hfk : Nat.fib k ≤ 2 * m := by
        have hf := Nat.fib_add_two (n := k - 2)
        rw [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at hf
        dsimp [m] at hf ⊢; omega
      have hfk1 : Nat.fib (k + 1) ≤ 3 * m := by
        have hf := Nat.fib_add_two (n := k - 1)
        rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at hf
        dsimp [m] at hf ⊢; omega
      have hfk2' : Nat.fib (k + 2) ≤ 5 * m := by rw [Nat.fib_add_two]; omega
      have hfk3 : Nat.fib (g + 1) ≤ 8 * m := by
        have hf := Nat.fib_add_two (n := k + 1)
        rw [show k + 1 + 2 = g + 1 by omega, show k + 1 + 1 = k + 2 by omega] at hf
        omega
      omega
    have h20 : N ≤ 20 * (m - 1) := by omega
    have h20_real : (N : ℝ) ≤ 20 * ((m : ℝ) - 1) := by
      have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [← this]; exact_mod_cast h20
    have hmoc_real : (m : ℝ) + 1 ≤ (nthMaxOrderComplexity zeckendorfParitySeq N : ℝ) := by
      exact_mod_cast hmoc
    linarith

/-- There exists an absolute constant `c > 0` such that
`c * N ≤ nthTwoAdicComplexity zeckendorfParitySeq N` for every `2 ≤ N`. -/
theorem exists_linear_lower_bound_nthTwoAdicComplexity_zeckendorf :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N →
      c * (N : ℝ) ≤ nthTwoAdicComplexity zeckendorfParitySeq N :=
  ⟨1 / 20, by norm_num, fun _ hN ↦ one_div_twenty_mul_le_nthTwoAdicComplexity_zeckendorf hN⟩

end Papers.arxiv_2309_12769
