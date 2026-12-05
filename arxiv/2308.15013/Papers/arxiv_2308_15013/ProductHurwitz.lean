module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some identities
   on degenerate harmonic and degenerate higher-order harmonic numbers", arXiv:2308.15013,
   https://arxiv.org/abs/2308.15013. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2308_15013.Defs
public import Papers.arxiv_2308_15013.Section1

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product Sums of Degenerate Harmonic Numbers and Degenerate Hurwitz Zeta Values

Formalizes the product-sum identities, integral representations, Theorem 6, Corollary 7, the
$\lambda \to 0$ Hurwitz zeta limit, and a convergence erratum counterexample from Kim and Kim
(`arXiv:2308.15013`, `main.tex:308-386`) under standard Lean axioms.

## Main declarations

- `degenHarmonicProd_bound`, `summable_degenHarmonicProd_div_choose`: growth bound on
  $H_{k,p,\lambda}$ for $\lambda > 0$ and absolute convergence of the left-hand series for
  $1 \le p \le n$.
- `neg_degenLog_div_one_sub_pow_eq_tsum`: generating function
  $(-\log_\lambda(1 - x) / (1 - x))^p = \sum_{k=p}^\infty H_{k,p,\lambda} x^k$ for $|x| < 1$.
- `series_eq_integral_degenLog`: Beta integral identity connecting the left-hand series to
  $\int_0^1 (-\log_\lambda(1 - x))^p (1 - x)^{n - p} x^{-1}\,dx$.
- `integral_degenLog_subst`: substitution $x = 1 - (1 - \lambda t)^{1/\lambda}$, geometric
  expansion, and term-by-term Beta evaluation on $(0, 1/\lambda)$.
- `theorem_6`, `corollary_7_hurwitz`, `corollary_7_binom`, `corollary_7`: Theorem 6 and
  Corollary 7 expressing the weighted sum in terms of $\zeta_\lambda^*(p + 1, n - p + 1)$ and
  degenerate binomial coefficients.
- `degenHurwitzZeta_tendsto`: classical limit $\lim_{\lambda \to 0} \zeta_\lambda^*(k, x) =
  \sum_{m=0}^\infty (m + x)^{-k}$ (`main.tex:370`).
- `theorem_6_diverges_at_neg_seven_thirds`: convergence erratum counterexample at
  $\lambda = -7/3, p = 2, n = 3$, showing the left-hand series diverges while the right-hand
  series converges with all denominators nonzero.

## Source correspondence

- `main.tex:308-320`: `neg_degenLog_div_one_sub_pow_eq_tsum`.
- `main.tex:321-333`: `series_eq_integral_degenLog`.
- `main.tex:334-354`: `integral_degenLog_subst`.
- `main.tex:356-362` (Theorem 6): `theorem_6`.
- `main.tex:363-385` (Corollary 7, `main.tex:370`): `corollary_7_hurwitz`, `corollary_7_binom`,
  `corollary_7`, `degenHurwitzZeta_tendsto`.
-/

public section

namespace Papers.arxiv_2308_15013

open Finset Filter MeasureTheory
open scoped Topology

/-! ### Composition product recurrence, bounds, and generating function -/

private lemma degenHarmonicProd_succ_right (k p : ℕ) (hp : 1 ≤ p) (lam : ℝ) :
    degenHarmonicProd k (p + 1) lam =
      ∑ j ∈ Finset.Ico 1 k, degenHarmonicProd (k - j) p lam * degenHarmonic j lam := by
  rw [degenHarmonicProd_def]
  let S : Finset (Fin (p + 1) → ℕ) :=
    (Fintype.piFinset fun _ : Fin (p + 1) => Finset.Icc 1 k).filter
      (fun c => ∑ i, c i = k)
  let T : ℕ → Finset (Fin p → ℕ) := fun j =>
    (Fintype.piFinset fun _ : Fin p => Finset.Icc 1 (k - j)).filter
      (fun c' => ∑ i, c' i = k - j)
  have hsum_sigma :
      ∑ j ∈ Finset.Ico 1 k, degenHarmonicProd (k - j) p lam * degenHarmonic j lam =
        ∑ x ∈ (Finset.Ico 1 k).sigma T,
          (∏ i, degenHarmonic (x.2 i) lam) * degenHarmonic x.1 lam := by
    simp_rw [degenHarmonicProd_def, Finset.sum_mul]
    exact Finset.sum_sigma' (Finset.Ico 1 k) T
      (fun j c' => (∏ i, degenHarmonic (c' i) lam) * degenHarmonic j lam)
  rw [hsum_sigma]
  refine Finset.sum_bij (fun c _ => Sigma.mk (c (Fin.last p)) (Fin.init c)) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hc
    rcases hc with ⟨hc_mem, hc_sum⟩
    have hc_split : (∑ i : Fin p, c i.castSucc) + c (Fin.last p) = k := by
      simpa [Fin.sum_univ_castSucc] using hc_sum
    have hp0 : 0 < p := hp
    have hsum_ge : 1 ≤ ∑ i : Fin p, c i.castSucc := by
      have h0 : 1 ≤ c (Fin.castSucc ⟨0, hp0⟩) := (hc_mem _).1
      have hle : c (Fin.castSucc ⟨0, hp0⟩) ≤ ∑ i : Fin p, c i.castSucc :=
        Finset.single_le_sum (fun (m : Fin p) _ => Nat.zero_le (c m.castSucc))
          (Finset.mem_univ (⟨0, hp0⟩ : Fin p))
      omega
    have hj_lt : c (Fin.last p) < k := by omega
    have hj_mem : c (Fin.last p) ∈ Finset.Ico 1 k :=
      Finset.mem_Ico.mpr ⟨(hc_mem _).1, hj_lt⟩
    simp only [Finset.mem_sigma, T, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨hj_mem, fun i => ⟨(hc_mem i.castSucc).1, ?_⟩, ?_⟩
    · have hle : c i.castSucc ≤ ∑ m : Fin p, c m.castSucc :=
        Finset.single_le_sum (fun m _ => Nat.zero_le (c m.castSucc)) (Finset.mem_univ i)
      change c i.castSucc ≤ k - c (Fin.last p)
      omega
    · change ∑ i : Fin p, c i.castSucc = k - c (Fin.last p)
      omega
  · intro c₁ _ c₂ _ h
    have hlast : c₁ (Fin.last p) = c₂ (Fin.last p) := congrArg Sigma.fst h
    have hinit : Fin.init c₁ = Fin.init c₂ := by
      simpa [Sigma.ext_iff, hlast] using h
    rw [← Fin.snoc_init_self c₁, ← Fin.snoc_init_self c₂, hinit, hlast]
  · intro ⟨j, c'⟩ hmem
    simp only [Finset.mem_sigma, Finset.mem_Ico, T, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_Icc] at hmem
    rcases hmem with ⟨⟨hj1, hjk⟩, hc'_mem, hc'_sum⟩
    refine ⟨Fin.snoc (α := fun _ => ℕ) c' j, ?_, ?_⟩
    · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa [Fin.snoc_last] using ⟨hj1, hjk.le⟩
        · simp only [Fin.snoc_castSucc]
          exact ⟨(hc'_mem i).1, (hc'_mem i).2.trans (Nat.sub_le k j)⟩
      · rw [Fin.sum_univ_castSucc, Fin.snoc_last]
        have hinit :
            (∑ i : Fin p, Fin.snoc (α := fun _ => ℕ) c' j i.castSucc) = ∑ i : Fin p, c' i := by
          simp [Fin.snoc_castSucc]
        rw [hinit, hc'_sum]
        omega
    · simp [Fin.snoc_last, Fin.init_snoc]
  · intro c _
    rw [Fin.prod_univ_castSucc]
    rfl

private lemma degenHarmonicProd_succ_range (k p : ℕ) (lam : ℝ) :
    degenHarmonicProd k (p + 1) lam =
      ∑ j ∈ Finset.range (k + 1), degenHarmonicProd (k - j) p lam * degenHarmonic j lam := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hsum :
        ∑ j ∈ Finset.range (k + 1), degenHarmonicProd (k - j) 0 lam * degenHarmonic j lam =
          degenHarmonic k lam := by
      rw [Finset.sum_range_succ, Nat.sub_self, degenHarmonicProd_zero_right,
        ite_eq_left_iff.mpr (fun h => (h rfl).elim), one_mul]
      have hzero :
          ∑ j ∈ Finset.range k, degenHarmonicProd (k - j) 0 lam * degenHarmonic j lam = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjk : j < k := Finset.mem_range.mp hj
        rw [degenHarmonicProd_zero_right, ite_eq_right_iff.mpr (fun h => by omega), zero_mul]
      rw [hzero, zero_add]
    rw [hsum]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [degenHarmonicProd_eq_zero_of_lt (by omega : 0 < 1), degenHarmonic_zero]
    · exact degenHarmonicProd_one_right hk lam
  · rw [degenHarmonicProd_succ_right k p hp lam]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [Finset.sum_range_succ, Nat.sub_self,
        degenHarmonicProd_eq_zero_of_lt (by omega : 0 < p), zero_mul, add_zero]
      have hk1 : 1 ≤ k := hk
      rw [Finset.sum_range_eq_add_Ico _ hk1, degenHarmonic_zero, mul_zero, zero_add]

/-- Polynomial upper bound `|degenHarmonicProd k p lam| ≤ M ^ p * k ^ (p - 1)` for `lam > 0`
and `1 ≤ p`. -/
theorem degenHarmonicProd_bound {lam : ℝ} (hlam : 0 < lam) :
    ∃ M > 0, ∀ p : ℕ, 1 ≤ p → ∀ k : ℕ,
      |degenHarmonicProd k p lam| ≤ M ^ p * (k : ℝ) ^ (p - 1) := by
  obtain ⟨M, hM, hbd⟩ := degenHigherHarmonic_abs_le_const hlam
  refine ⟨M, hM, fun p hp => ?_⟩
  induction p with
  | zero => omega
  | succ p ih =>
    intro k
    rcases Nat.eq_zero_or_pos p with rfl | hp1
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [degenHarmonicProd_eq_zero_of_lt (by omega : 0 < 1), hM.le]
      · rw [degenHarmonicProd_one_right hk lam]
        simpa [degenHigherHarmonic_one] using hbd 1 le_rfl k
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [degenHarmonicProd_eq_zero_of_lt (by omega : 0 < p + 1), abs_zero]
        positivity
      · rw [degenHarmonicProd_succ_right k p hp1 lam]
        have hih := ih hp1
        have hterm :
            ∑ j ∈ Finset.Ico 1 k,
              |degenHarmonicProd (k - j) p lam * degenHarmonic j lam| ≤
              ∑ _j ∈ Finset.Ico 1 k, M ^ (p + 1) * (k : ℝ) ^ (p - 1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          have h1 : |degenHarmonicProd (k - j) p lam| ≤ M ^ p * (k : ℝ) ^ (p - 1) := by
            refine (hih (k - j)).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM.le p)
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le k j)) _
          have h2 : |degenHarmonic j lam| ≤ M := by
            simpa [degenHigherHarmonic_one] using hbd 1 le_rfl j
          calc |degenHarmonicProd (k - j) p lam| * |degenHarmonic j lam|
              ≤ (M ^ p * (k : ℝ) ^ (p - 1)) * M :=
                mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
            _ = M ^ (p + 1) * (k : ℝ) ^ (p - 1) := by rw [pow_succ]; ring
        have hcard : ((Finset.Ico 1 k).card : ℝ) ≤ (k : ℝ) := by
          rw [Nat.card_Ico]
          exact_mod_cast Nat.sub_le k 1
        calc |∑ j ∈ Finset.Ico 1 k, degenHarmonicProd (k - j) p lam * degenHarmonic j lam|
            ≤ ∑ j ∈ Finset.Ico 1 k,
                |degenHarmonicProd (k - j) p lam * degenHarmonic j lam| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.Ico 1 k, M ^ (p + 1) * (k : ℝ) ^ (p - 1) := hterm
          _ = ((Finset.Ico 1 k).card : ℝ) * (M ^ (p + 1) * (k : ℝ) ^ (p - 1)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (k : ℝ) * (M ^ (p + 1) * (k : ℝ) ^ (p - 1)) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = M ^ (p + 1) * (k : ℝ) ^ p := by
              rw [show (k : ℝ) ^ p = (k : ℝ) * (k : ℝ) ^ (p - 1) by
                rw [← pow_succ', Nat.sub_add_cancel hp1]]
              ring

private lemma choose_mul_add_ge (a n : ℕ) :
    (a + 1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) ≤
      (Nat.choose (a + n) n : ℝ) * (a + n + 1 : ℝ) := by
  have hnat : (a + 1) ^ n ≤ Nat.choose (a + n) n * n.factorial := by
    induction n with
    | zero => simp
    | succ n ihn =>
      have hch := Nat.add_one_mul_choose_eq (a + n) n
      have hmul :
          Nat.choose (a + (n + 1)) (n + 1) * (n + 1).factorial =
            (a + n + 1) * (Nat.choose (a + n) n * n.factorial) := by
        rw [Nat.factorial_succ, ← mul_assoc, show a + (n + 1) = a + n + 1 by omega, ← hch]
        ring
      rw [hmul, pow_succ']
      exact Nat.mul_le_mul (by omega) ihn
  have hreal : (a + 1 : ℝ) ^ n / (n.factorial : ℝ) ≤ (Nat.choose (a + n) n : ℝ) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))]
    exact_mod_cast hnat
  have h1 : (a + 1 : ℝ) ≤ (a + n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc (a + 1 : ℝ) ^ (n + 1) / (n.factorial : ℝ)
      = ((a + 1 : ℝ) ^ n / (n.factorial : ℝ)) * (a + 1 : ℝ) := by rw [pow_succ]; ring
    _ ≤ (Nat.choose (a + n) n : ℝ) * (a + n + 1 : ℝ) :=
        mul_le_mul hreal h1 (by positivity) (by positivity)

private lemma summable_norm_degenHarmonicProd_div_choose {p n : ℕ} {lam : ℝ} (hp : 1 ≤ p)
    (hpn : p ≤ n) (hlam : 0 < lam) :
    Summable fun k : ℕ =>
      ‖degenHarmonicProd (k + p) p lam /
          ((Nat.choose (k + p + n - 1) n : ℝ) * (k + p + n : ℝ))‖ := by
  obtain ⟨M, hM, hbd⟩ := degenHarmonicProd_bound hlam
  have hbase : Summable fun k : ℕ => (M ^ p * (n.factorial : ℝ)) / (k + 1 : ℝ) ^ 2 := by
    have h2 : Summable fun k : ℕ => ((k + 1 : ℝ) ^ 2)⁻¹ := by
      have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))
      refine (h.comp_injective Nat.succ_injective).congr fun k => ?_
      simp [Nat.succ_eq_add_one]
    simpa [div_eq_mul_inv] using h2.mul_left (M ^ p * (n.factorial : ℝ))
  refine hbase.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
  have hge := choose_mul_add_ge (k + p - 1) n
  have hkpn1 : k + p - 1 + n = k + p + n - 1 := by omega
  have hkpn2 : ((k + p - 1 : ℕ) : ℝ) + (n : ℝ) + 1 = (k + p + n : ℝ) := by
    have hnat : k + p - 1 + n + 1 = k + p + n := by omega
    exact_mod_cast hnat
  have hkp : ((k + p - 1 : ℕ) : ℝ) + 1 = (k + p : ℝ) := by
    have hnat : k + p - 1 + 1 = k + p := by omega
    exact_mod_cast hnat
  rw [hkpn1, hkpn2, hkp] at hge
  have hden_pos : 0 < (Nat.choose (k + p + n - 1) n : ℝ) * (k + p + n : ℝ) := by
    have hch : 0 < Nat.choose (k + p + n - 1) n := Nat.choose_pos (by omega)
    positivity
  have hkp_pos : (0 : ℝ) < (k + p : ℝ) ^ (n + 1) / (n.factorial : ℝ) := by positivity
  have hbd' : |degenHarmonicProd (k + p) p lam| ≤ M ^ p * (k + p : ℝ) ^ (p - 1) := by
    simpa [Nat.cast_add] using hbd p hp (k + p)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
  calc |degenHarmonicProd (k + p) p lam| /
        ((Nat.choose (k + p + n - 1) n : ℝ) * (k + p + n : ℝ))
      ≤ (M ^ p * (k + p : ℝ) ^ (p - 1)) /
          ((k + p : ℝ) ^ (n + 1) / (n.factorial : ℝ)) :=
        div_le_div₀ (by positivity) hbd' hkp_pos hge
    _ = (M ^ p * (n.factorial : ℝ)) / (k + p : ℝ) ^ (n + 2 - p) := by
        have hkpnz : (k + p : ℝ) ≠ 0 := by positivity
        have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hexp : n + 1 = (p - 1) + (n + 2 - p) := by omega
        rw [hexp, pow_add]
        field_simp [hkpnz, hnf]
    _ ≤ (M ^ p * (n.factorial : ℝ)) / (k + 1 : ℝ) ^ 2 := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have hle1 : (k + 1 : ℝ) ≤ (k + p : ℝ) := by
          have : k + 1 ≤ k + p := by omega
          exact_mod_cast this
        have hle2 : 2 ≤ n + 2 - p := by omega
        have h1kp : (1 : ℝ) ≤ (k + p : ℝ) := by
          have : 1 ≤ k + p := by omega
          exact_mod_cast this
        calc (k + 1 : ℝ) ^ 2 ≤ (k + p : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hle1 2
          _ ≤ (k + p : ℝ) ^ (n + 2 - p) := pow_le_pow_right₀ h1kp hle2

/-- Absolute convergence of the left-hand series of Theorem 6 for `1 ≤ p ≤ n` and `0 < lam`. -/
theorem summable_degenHarmonicProd_div_choose {p n : ℕ} {lam : ℝ} (hp : 1 ≤ p) (hpn : p ≤ n)
    (hlam : 0 < lam) :
    Summable fun k : ℕ =>
      degenHarmonicProd (k + p) p lam /
        ((Nat.choose (k + p + n - 1) n : ℝ) * (k + p + n : ℝ)) :=
  (summable_norm_degenHarmonicProd_div_choose hp hpn hlam).of_norm

private lemma summable_norm_degenHarmonic_mul_pow {lam : ℝ} (hlam : lam ≠ 0) {x : ℝ}
    (hx : |x| < 1) :
    Summable fun n : ℕ => ‖degenHarmonic n lam * x ^ n‖ := by
  let r : ℝ := (|x| + 1) / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hxr : |x| < r := by dsimp [r]; linarith
  have hsum_r : Summable fun n : ℕ => degenHarmonic n lam * r ^ n := by
    simpa [degenHigherHarmonic_one] using
      summable_degenHigherHarmonic_mul_pow hlam 1 (show |r| < 1 by rwa [abs_of_pos hr0])
  obtain ⟨B, hB⟩ := (hsum_r.tendsto_atTop_zero.norm).bddAbove_range
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB ⟨0, rfl⟩)
  have hratio : ‖|x| / r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg x) hr0.le), div_lt_one hr0]
    exact hxr
  have hgeom : Summable fun n : ℕ => B * (|x| / r) ^ n :=
    (summable_geometric_of_norm_lt_one hratio).mul_left B
  refine hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  have hbd_n : |degenHarmonic n lam * r ^ n| ≤ B := by
    simpa [Real.norm_eq_abs] using hB ⟨n, rfl⟩
  calc ‖degenHarmonic n lam * x ^ n‖
      = |degenHarmonic n lam| * |x| ^ n := by rw [Real.norm_eq_abs, abs_mul, abs_pow]
    _ = (|degenHarmonic n lam| * r ^ n) * (|x| / r) ^ n := by
        rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hr0.ne']
    _ = |degenHarmonic n lam * r ^ n| * (|x| / r) ^ n := by
        rw [abs_mul, abs_pow, abs_of_pos hr0]
    _ ≤ B * (|x| / r) ^ n := mul_le_mul_of_nonneg_right hbd_n (by positivity)

private lemma summable_norm_degenHarmonicProd_mul_pow {lam : ℝ} (hlam : lam ≠ 0) (p : ℕ) {x : ℝ}
    (hx : |x| < 1) :
    Summable fun k : ℕ => ‖degenHarmonicProd k p lam * x ^ k‖ := by
  induction p with
  | zero =>
    have hfin : (fun k : ℕ => ‖degenHarmonicProd k 0 lam * x ^ k‖) =
        fun k : ℕ => if k = 0 then (1 : ℝ) else 0 := by
      ext k
      rw [degenHarmonicProd_zero_right]
      split_ifs with hk <;> simp [hk]
    rw [hfin]
    exact summable_of_ne_finset_zero (s := {0}) fun k hk =>
      ite_eq_right_iff.mpr fun h0 => False.elim ((Finset.mem_singleton.not.mp hk) h0)
  | succ p ih =>
    have hcauchy :=
      summable_norm_sum_mul_range_of_summable_norm (summable_norm_degenHarmonic_mul_pow hlam hx) ih
    refine hcauchy.congr fun k => ?_
    congr 1
    rw [degenHarmonicProd_succ_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc (degenHarmonic j lam * x ^ j) * (degenHarmonicProd (k - j) p lam * x ^ (k - j))
        = (degenHarmonicProd (k - j) p lam * degenHarmonic j lam) * (x ^ j * x ^ (k - j)) := by
          ring
      _ = degenHarmonicProd (k - j) p lam * degenHarmonic j lam * x ^ k := by
          rw [← pow_add, Nat.add_sub_cancel' hjk]

private lemma neg_degenLog_div_one_sub_pow_eq_tsum_all {lam : ℝ} (hlam : lam ≠ 0) (p : ℕ)
    {x : ℝ} (hx : |x| < 1) :
    (-degenLog lam (1 - x) / (1 - x)) ^ p = ∑' k : ℕ, degenHarmonicProd k p lam * x ^ k := by
  induction p with
  | zero =>
    have hz : ∑' k : ℕ, degenHarmonicProd k 0 lam * x ^ k = 1 := by
      have hfin : (fun k : ℕ => degenHarmonicProd k 0 lam * x ^ k) =
          fun k : ℕ => if k = 0 then (1 : ℝ) else 0 := by
        ext k
        rw [degenHarmonicProd_zero_right]
        split_ifs with hk <;> simp [hk]
      rw [hfin, tsum_ite_eq]
    rw [hz, pow_zero]
  | succ p ih =>
    rw [pow_succ, ih, neg_degenLog_div_one_sub_eq_tsum hlam hx]
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
      (summable_norm_degenHarmonicProd_mul_pow hlam p hx)
      (summable_norm_degenHarmonic_mul_pow hlam hx)]
    refine tsum_congr fun k => ?_
    rw [degenHarmonicProd_succ_range, Finset.sum_mul, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show k + 1 - 1 - j = k - j by omega, Nat.sub_sub_self hjk]
    calc (degenHarmonicProd (k - j) p lam * x ^ (k - j)) * (degenHarmonic j lam * x ^ j)
        = (degenHarmonicProd (k - j) p lam * degenHarmonic j lam) * (x ^ (k - j) * x ^ j) := by
          ring
      _ = degenHarmonicProd (k - j) p lam * degenHarmonic j lam * x ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hjk]

/-- Generating function for composition product sums $H_{k,p,\lambda}$ on $|x| < 1$. -/
theorem neg_degenLog_div_one_sub_pow_eq_tsum {lam : ℝ} (hlam : lam ≠ 0) (p : ℕ)
    {x : ℝ} (hx : |x| < 1) :
    (-degenLog lam (1 - x) / (1 - x)) ^ p =
      ∑' k : ℕ, degenHarmonicProd (k + p) p lam * x ^ (k + p) := by
  rw [neg_degenLog_div_one_sub_pow_eq_tsum_all hlam p hx]
  have hsum : Summable fun k : ℕ => degenHarmonicProd k p lam * x ^ k :=
    (summable_norm_degenHarmonicProd_mul_pow hlam p hx).of_norm
  rw [← hsum.sum_add_tsum_nat_add p]
  have hzero : ∑ k ∈ Finset.range p, degenHarmonicProd k p lam * x ^ k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [degenHarmonicProd_eq_zero_of_lt (Finset.mem_range.mp hk), zero_mul]
  rw [hzero, zero_add]

/-! ### Beta integral series identity and substitution (`eqs. (41)-(43)`) -/

/-- Beta integral representation of the left-hand series for `1 ≤ p ≤ n` and `0 < lam`. -/
theorem series_eq_integral_degenLog {p n : ℕ} {lam : ℝ} (hp : 1 ≤ p) (hpn : p ≤ n)
    (hlam : 0 < lam) :
    ∑' k : ℕ, degenHarmonicProd (k + p) p lam /
        ((Nat.choose (k + p + n - 1) n : ℝ) * (k + p + n : ℝ)) =
      ∫ x in (0 : ℝ)..1, (-degenLog lam (1 - x)) ^ p * (1 - x) ^ (n - p) / x := by
  let f : ℕ → ℝ → ℝ :=
    fun k x => degenHarmonicProd (k + p) p lam * x ^ (k + p - 1) * (1 - x) ^ n
  have hint_k : ∀ k : ℕ, IntervalIntegrable (f k) volume 0 1 := fun k =>
    ((continuous_const.mul (continuous_pow (k + p - 1))).mul
      ((continuous_const.sub continuous_id).pow n)).intervalIntegrable 0 1
  have hint_eval : ∀ k : ℕ,
      ∫ x in (0 : ℝ)..1, f k x =
        degenHarmonicProd (k + p) p lam /
          ((Nat.choose (k + p + n - 1) n : ℝ) * (k + p + n : ℝ)) := by
    intro k
    have h0 := integral_pow_mul_one_sub_pow_eq_choose (k + p - 1) n
    have hkpn1 : k + p - 1 + n = k + p + n - 1 := by omega
    have hkpn2 : ((k + p - 1 : ℕ) : ℝ) + (n : ℝ) + 1 = (k + p + n : ℝ) := by
      have hnat : k + p - 1 + n + 1 = k + p + n := by omega
      exact_mod_cast hnat
    rw [hkpn1, hkpn2] at h0
    have hfun : (fun x : ℝ => f k x) =
        fun x : ℝ => degenHarmonicProd (k + p) p lam * (x ^ (k + p - 1) * (1 - x) ^ n) := by
      ext x; ring
    rw [hfun, intervalIntegral.integral_const_mul, h0, div_eq_mul_inv]
  have hnorm_eval : ∀ k : ℕ,
      ∫ x in (0 : ℝ)..1, ‖f k x‖ =
        ‖degenHarmonicProd (k + p) p lam /
            ((Nat.choose (k + p + n - 1) n : ℝ) * (k + p + n : ℝ))‖ := by
    intro k
    have hcongr :
        ∫ x in (0 : ℝ)..1, ‖f k x‖ =
          ∫ x in (0 : ℝ)..1,
            |degenHarmonicProd (k + p) p lam| * (x ^ (k + p - 1) * (1 - x) ^ n) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      have hx0 : 0 ≤ x := hx.1
      have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
      rw [Real.norm_eq_abs, show f k x =
          degenHarmonicProd (k + p) p lam * (x ^ (k + p - 1) * (1 - x) ^ n) by ring,
        abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hx0 _) (pow_nonneg hx1 _))]
    have h0 := integral_pow_mul_one_sub_pow_eq_choose (k + p - 1) n
    have hkpn1 : k + p - 1 + n = k + p + n - 1 := by omega
    have hkpn2 : ((k + p - 1 : ℕ) : ℝ) + (n : ℝ) + 1 = (k + p + n : ℝ) := by
      have hnat : k + p - 1 + n + 1 = k + p + n := by omega
      exact_mod_cast hnat
    rw [hkpn1, hkpn2] at h0
    have hden_pos : 0 < (Nat.choose (k + p + n - 1) n : ℝ) * (k + p + n : ℝ) := by
      have hch : 0 < Nat.choose (k + p + n - 1) n := Nat.choose_pos (by omega)
      positivity
    rw [hcongr, intervalIntegral.integral_const_mul, h0, Real.norm_eq_abs, abs_div,
      abs_of_pos hden_pos, div_eq_mul_inv]
  have hsum_norm : Summable fun k : ℕ => ∫ x in (0 : ℝ)..1, ‖f k x‖ := by
    simpa only [hnorm_eval] using summable_norm_degenHarmonicProd_div_choose hp hpn hlam
  have hinter := (intervalIntegral_tsum_of_summable_integral_norm hint_k hsum_norm).symm
  have hlhs :
      ∑' k : ℕ, degenHarmonicProd (k + p) p lam /
          ((Nat.choose (k + p + n - 1) n : ℝ) * (k + p + n : ℝ)) =
        ∫ x in (0 : ℝ)..1, ∑' k : ℕ, f k x := by
    calc ∑' k : ℕ, degenHarmonicProd (k + p) p lam /
            ((Nat.choose (k + p + n - 1) n : ℝ) * (k + p + n : ℝ))
        = ∑' k : ℕ, ∫ x in (0 : ℝ)..1, f k x := tsum_congr fun k => (hint_eval k).symm
      _ = ∫ x in (0 : ℝ)..1, ∑' k : ℕ, f k x := hinter
  rw [hlhs]
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := MeasureTheory.ae_iff.mpr (by simp)
  filter_upwards [hae] with x hx1' hmem
  rw [Set.uIoc_of_le zero_le_one] at hmem
  have hx0 : 0 < x := hmem.1
  have hx_lt1 : x < 1 := lt_of_le_of_ne hmem.2 hx1'
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx_lt1⟩
  have hgf := neg_degenLog_div_one_sub_pow_eq_tsum hlam.ne' p hx_abs
  have hterm : (fun k : ℕ => f k x) =
      fun k : ℕ => (degenHarmonicProd (k + p) p lam * x ^ (k + p)) * ((1 - x) ^ n / x) := by
    ext k
    have hpow : x ^ (k + p) = x ^ (k + p - 1) * x := by
      have h1 : k + p = (k + p - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ]
    have hxne : x ≠ 0 := hx0.ne'
    calc f k x = degenHarmonicProd (k + p) p lam * x ^ (k + p - 1) * (1 - x) ^ n := rfl
      _ = (degenHarmonicProd (k + p) p lam * (x ^ (k + p - 1) * x)) * ((1 - x) ^ n / x) := by
          field_simp [hxne]
      _ = (degenHarmonicProd (k + p) p lam * x ^ (k + p)) * ((1 - x) ^ n / x) := by rw [← hpow]
  rw [hterm, tsum_mul_right, ← hgf]
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx_lt1.ne'
  have hnp : (1 - x) ^ n = (1 - x) ^ p * (1 - x) ^ (n - p) := by
    rw [← pow_add, Nat.add_sub_of_le hpn]
  rw [div_pow, hnp]
  field_simp [h1x]

private lemma integral_rpow_mul_one_sub_pow (r : ℝ) (hr : -1 < r) (b : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ r * (1 - u) ^ b =
      (b.factorial : ℝ) / ∏ j ∈ Finset.range (b + 1), (r + 1 + (j : ℝ)) := by
  induction b generalizing r with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add,
      Finset.prod_range_one, Nat.cast_zero, add_zero]
    rw [integral_rpow (Or.inl hr), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero,
      one_div]
  | succ b ih =>
    have hr1 : 0 < r + 1 := by linarith
    have hu_cont : ContinuousOn (fun u : ℝ => u ^ (r + 1) / (r + 1)) (Set.uIcc (0 : ℝ) 1) := by
      refine ContinuousOn.div_const ?_ (r + 1)
      exact continuousOn_id.rpow_const fun _ _ => Or.inr hr1.le
    have hv_cont : ContinuousOn (fun u : ℝ => (1 - u) ^ (b + 1)) (Set.uIcc (0 : ℝ) 1) :=
      ((continuous_const.sub continuous_id).pow (b + 1)).continuousOn
    have hu : ∀ u ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
        HasDerivAt (fun t : ℝ => t ^ (r + 1) / (r + 1)) (u ^ r) u := by
      intro u hu_mem
      have hu_pos : 0 < u := by simpa using hu_mem.1
      have hd := (Real.hasDerivAt_rpow_const (p := r + 1) (Or.inl hu_pos.ne')).div_const (r + 1)
      refine hd.congr_deriv ?_
      have hr1_ne : r + 1 ≠ 0 := hr1.ne'
      simp only [add_sub_cancel_right]
      field_simp [hr1_ne]
    have hv : ∀ u ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
        HasDerivAt (fun t : ℝ => (1 - t) ^ (b + 1)) (-((b + 1 : ℝ) * (1 - u) ^ b)) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := (hasDerivAt_id u).const_sub 1
      have h2 := (hasDerivAt_pow (b + 1) (1 - u)).comp u h1
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one, mul_comm, mul_left_comm, mul_assoc]
        using h2
    have hu_int : IntervalIntegrable (fun u : ℝ => u ^ r) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' hr
    have hv_int :
        IntervalIntegrable (fun u : ℝ => -((b + 1 : ℝ) * (1 - u) ^ b)) volume 0 1 :=
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow b)).neg).intervalIntegrable
        0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_cont hv_cont hu hv hu_int hv_int
    have hibp' : ∫ u in (0 : ℝ)..1, u ^ r * (1 - u) ^ (b + 1) =
        ((b + 1 : ℝ) / (r + 1)) * ∫ u in (0 : ℝ)..1, u ^ (r + 1) * (1 - u) ^ b := by
      have hboundary :
          (1 : ℝ) ^ (r + 1) / (r + 1) * (1 - 1 : ℝ) ^ (b + 1) -
            (0 : ℝ) ^ (r + 1) / (r + 1) * (1 - 0 : ℝ) ^ (b + 1) = 0 := by
        simp [Real.zero_rpow hr1.ne', zero_pow (Nat.succ_ne_zero b)]
      have hleft :
          ∫ u in (0 : ℝ)..1, u ^ r * (1 - u) ^ (b + 1) =
            -∫ u in (0 : ℝ)..1, u ^ (r + 1) / (r + 1) * -((b + 1 : ℝ) * (1 - u) ^ b) := by
        linarith [hibp, hboundary]
      rw [hleft]
      have hcongr :
          (fun u : ℝ => u ^ (r + 1) / (r + 1) * -((b + 1 : ℝ) * (1 - u) ^ b)) =
            fun u : ℝ => -(((b + 1 : ℝ) / (r + 1)) * (u ^ (r + 1) * (1 - u) ^ b)) := by
        ext u; ring
      rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, neg_neg]
    rw [hibp', ih (r + 1) (by linarith)]
    have hprod : ∏ j ∈ Finset.range (b + 2), (r + 1 + (j : ℝ)) =
        (r + 1) * ∏ j ∈ Finset.range (b + 1), (r + 1 + 1 + (j : ℝ)) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ => by ring
    have hp1 : (∏ j ∈ Finset.range (b + 1), (r + 1 + 1 + (j : ℝ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => by
        have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
    rw [hprod, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp [hr1.ne', hp1]

private lemma integral_beta_degenRising (p : ℕ) {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    ∫ t in (0 : ℝ)..(1 / lam), t ^ p * (1 - lam * t) ^ (a / lam - 1) =
      (p.factorial : ℝ) * (degenRising a (p + 1) lam)⁻¹ := by
  have hsub := intervalIntegral.integral_comp_sub_mul
    (f := fun u : ℝ => ((1 - u) / lam) ^ p * u ^ (a / lam - 1))
    (a := (0 : ℝ)) (b := 1 / lam) hlam.ne' (1 : ℝ)
  have hcomp :
      (fun t : ℝ => t ^ p * (1 - lam * t) ^ (a / lam - 1)) =
        fun t : ℝ => ((1 - (1 - lam * t)) / lam) ^ p * (1 - lam * t) ^ (a / lam - 1) := by
    ext t
    have : (1 - (1 - lam * t)) / lam = t := by
      field_simp [hlam.ne']
      ring
    rw [this]
  have ha1 : 1 - lam * (1 / lam) = 0 := by
    field_simp [hlam.ne']
    ring
  have ha0 : 1 - lam * 0 = 1 := by ring
  rw [hcomp, hsub, ha1, ha0, smul_eq_mul]
  have hpull :
      ∫ u in (0 : ℝ)..1, ((1 - u) / lam) ^ p * u ^ (a / lam - 1) =
        (lam ^ p)⁻¹ * ∫ u in (0 : ℝ)..1, u ^ (a / lam - 1) * (1 - u) ^ p := by
    have hfun :
        (fun u : ℝ => ((1 - u) / lam) ^ p * u ^ (a / lam - 1)) =
          fun u : ℝ => (lam ^ p)⁻¹ * (u ^ (a / lam - 1) * (1 - u) ^ p) := by
      ext u
      rw [div_pow]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
  have hr : -1 < a / lam - 1 := by
    have : 0 < a / lam := div_pos ha hlam
    linarith
  rw [hpull, integral_rpow_mul_one_sub_pow (a / lam - 1) hr p]
  have hprod :
      lam ^ (p + 1) * ∏ j ∈ Finset.range (p + 1), (a / lam - 1 + 1 + (j : ℝ)) =
        degenRising a (p + 1) lam := by
    rw [degenRising_def]
    calc lam ^ (p + 1) * ∏ j ∈ Finset.range (p + 1), (a / lam - 1 + 1 + (j : ℝ))
        = (∏ _j ∈ Finset.range (p + 1), lam) *
            ∏ j ∈ Finset.range (p + 1), (a / lam + (j : ℝ)) := by
          simp [Finset.prod_const]
      _ = ∏ j ∈ Finset.range (p + 1), (lam * (a / lam + (j : ℝ))) := by
          rw [← Finset.prod_mul_distrib]
      _ = ∏ j ∈ Finset.range (p + 1), (a + (j : ℝ) * lam) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          field_simp [hlam.ne']
  have hden_ne : degenRising a (p + 1) lam ≠ 0 := (degenRising_pos ha hlam.le (p + 1)).ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hp_ne : (∏ j ∈ Finset.range (p + 1), (a / lam - 1 + 1 + (j : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hal : 0 < a / lam := div_pos ha hlam
      linarith
  rw [← hprod, pow_succ']
  field_simp [hlam_ne, hp_ne]

private lemma intervalIntegrable_tpow_mul_one_sub_mul_rpow (p : ℕ) {r : ℝ} (hr : -1 < r)
    (lam : ℝ) :
    IntervalIntegrable (fun t : ℝ => t ^ p * (1 - lam * t) ^ r) volume 0 (1 / lam) := by
  have h1 : IntervalIntegrable (fun u : ℝ => u ^ r) volume (1 - 1) (1 - 0) :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have h2 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ r) volume 0 1 := by
    have h2' := h1.comp_sub_left 1
    simpa [sub_sub_cancel] using h2'.symm
  have h3 : IntervalIntegrable (fun t : ℝ => (1 - lam * t) ^ r) volume 0 (1 / lam) := by
    simpa using h2.comp_mul_left (c := lam)
  simpa [mul_comm] using h3.continuousOn_mul (continuous_pow p).continuousOn

private lemma summable_degenHurwitzZeta {k : ℕ} (hk : 2 ≤ k) {x lam : ℝ}
    (hx : 0 < x) (hlam : 0 < lam) :
    Summable fun m : ℕ => (degenRising ((m : ℝ) + x) k lam)⁻¹ := by
  rw [← summable_nat_add_iff 1]
  have h2 : Summable fun m : ℕ => ((m + 1 : ℝ) ^ 2)⁻¹ := by
    have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))
    refine (h.comp_injective Nat.succ_injective).congr fun m => ?_
    simp [Nat.succ_eq_add_one]
  refine h2.of_nonneg_of_le (fun _ => inv_nonneg.mpr
    (degenRising_pos (by positivity) hlam.le k).le) fun m => ?_
  refine inv_anti₀ (by positivity) ?_
  rw [degenRising_def]
  have hge : ∀ i ∈ Finset.range k, (m + 1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + x + (i : ℝ) * lam := by
    intro i _
    have hl : 0 ≤ (i : ℝ) * lam := mul_nonneg (Nat.cast_nonneg i) hlam.le
    push_cast
    linarith
  have hpow_le : (m + 1 : ℝ) ^ k ≤
      ∏ i ∈ Finset.range k, (((m + 1 : ℕ) : ℝ) + x + (i : ℝ) * lam) := by
    calc (m + 1 : ℝ) ^ k
        = ∏ _i ∈ Finset.range k, (m + 1 : ℝ) := by simp [Finset.prod_const]
      _ ≤ ∏ i ∈ Finset.range k, (((m + 1 : ℕ) : ℝ) + x + (i : ℝ) * lam) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) hge
  have hsq : (m + 1 : ℝ) ^ 2 ≤ (m + 1 : ℝ) ^ k :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) hk
  exact hsq.trans hpow_le

/-- Substitution $x = 1 - (1 - \lambda t)^{1/\lambda}$ and Beta evaluation (`eqs. (42)-(43)`). -/
theorem integral_degenLog_subst {p : ℕ} (q : ℕ) {lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam) :
    ∫ x in (0 : ℝ)..1, (-degenLog lam (1 - x)) ^ p * (1 - x) ^ q / x =
      (p.factorial : ℝ) * ∑' m : ℕ, (degenRising ((q + 1 + m : ℕ) : ℝ) (p + 1) lam)⁻¹ := by
  let g : ℝ → ℝ := fun x => (-degenLog lam (1 - x)) ^ p * (1 - x) ^ q / x
  let φ : ℝ → ℝ := fun t => 1 - (1 - lam * t) ^ (1 / lam)
  let φ' : ℝ → ℝ := fun t => (1 - lam * t) ^ (1 / lam - 1)
  let s : Set ℝ := Set.Ioo (0 : ℝ) (1 / lam)
  have hb0 : 0 < 1 / lam := div_pos one_pos hlam
  have hu_mem : ∀ t ∈ s, 0 < 1 - lam * t ∧ 1 - lam * t < 1 := by
    intro t ht
    have hlt : lam * t < 1 := (lt_div_iff₀' hlam).mp ht.2
    exact ⟨by linarith, by nlinarith [ht.1]⟩
  have hφ_maps : ∀ t ∈ s, φ t ∈ Set.Ioo (0 : ℝ) 1 := by
    intro t ht
    obtain ⟨h0, h1⟩ := hu_mem t ht
    have hpow0 : 0 < (1 - lam * t) ^ (1 / lam) := Real.rpow_pos_of_pos h0 _
    have hpow1 : (1 - lam * t) ^ (1 / lam) < 1 := Real.rpow_lt_one h0.le h1 hb0
    exact ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
  have hφ_image : φ '' s = Set.Ioo (0 : ℝ) 1 := by
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr hφ_maps) fun x hx => ?_
    let t : ℝ := (1 - (1 - x) ^ lam) / lam
    have h1x0 : 0 < 1 - x := sub_pos.mpr hx.2
    have h1x1 : 1 - x < 1 := by linarith [hx.1]
    have hpow0 : 0 < (1 - x) ^ lam := Real.rpow_pos_of_pos h1x0 lam
    have hpow1 : (1 - x) ^ lam < 1 := Real.rpow_lt_one h1x0.le h1x1 hlam
    have ht_mem : t ∈ s := ⟨div_pos (sub_pos.mpr hpow1) hlam,
      (div_lt_div_iff_of_pos_right hlam).mpr (by linarith)⟩
    refine ⟨t, ht_mem, ?_⟩
    have hlt : 1 - lam * t = (1 - x) ^ lam := by
      dsimp [t]
      field_simp [hlam.ne']
      ring
    dsimp [φ]
    rw [hlt, ← Real.rpow_mul h1x0.le, mul_one_div_cancel hlam.ne', Real.rpow_one]
    ring
  have hφ_inj : Set.InjOn φ s := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h0₁ := (hu_mem t₁ ht₁).1
    have h0₂ := (hu_mem t₂ ht₂).1
    have hpow : (1 - lam * t₁) ^ (1 / lam) = (1 - lam * t₂) ^ (1 / lam) := by
      dsimp [φ] at heq; linarith
    have harg : 1 - lam * t₁ = 1 - lam * t₂ := by
      calc 1 - lam * t₁ = ((1 - lam * t₁) ^ (1 / lam)) ^ lam := by
              rw [← Real.rpow_mul h0₁.le, one_div_mul_cancel hlam.ne', Real.rpow_one]
        _ = ((1 - lam * t₂) ^ (1 / lam)) ^ lam := by rw [hpow]
        _ = 1 - lam * t₂ := by
              rw [← Real.rpow_mul h0₂.le, one_div_mul_cancel hlam.ne', Real.rpow_one]
    nlinarith
  have hφ_deriv : ∀ t ∈ s, HasDerivWithinAt φ (φ' t) s t := by
    intro t ht
    have h0 : 0 < 1 - lam * t := (hu_mem t ht).1
    have hlin : HasDerivAt (fun y : ℝ => 1 - lam * y) (-lam) t := by
      simpa using ((hasDerivAt_id t).const_mul lam).const_sub 1
    have hrpow : HasDerivAt (fun u : ℝ => u ^ (1 / lam))
        ((1 / lam) * (1 - lam * t) ^ (1 / lam - 1)) (1 - lam * t) :=
      Real.hasDerivAt_rpow_const (Or.inl h0.ne')
    have hcomp := (hrpow.comp t hlin).const_sub 1
    refine (hcomp.congr_deriv ?_).hasDerivWithinAt
    dsimp [φ']
    field_simp [hlam.ne']
  have hsubst :
      ∫ x in (0 : ℝ)..1, g x = ∫ t in s, |φ' t| * g (φ t) := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm, ← hφ_image]
    have himg :=
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj g
    simpa [s, smul_eq_mul] using himg
  let F : ℕ → ℝ → ℝ := fun m t => t ^ p * (1 - lam * t) ^ (((q + 1 + m : ℕ) : ℝ) / lam - 1)
  have hpoint : ∀ t ∈ s, |φ' t| * g (φ t) = ∑' m : ℕ, F m t := by
    intro t ht
    obtain ⟨h0, h1⟩ := hu_mem t ht
    have hq0 : 0 < (1 - lam * t) ^ (1 / lam) := Real.rpow_pos_of_pos h0 _
    have hq1 : (1 - lam * t) ^ (1 / lam) < 1 := Real.rpow_lt_one h0.le h1 hb0
    have hφ'_pos : 0 < φ' t := Real.rpow_pos_of_pos h0 _
    have hlog_eq : -degenLog lam (1 - φ t) = t := by
      dsimp [φ]
      rw [degenLog_def, sub_sub_cancel, ← Real.rpow_mul h0.le, one_div_mul_cancel hlam.ne',
        Real.rpow_one]
      field_simp [hlam.ne']
      ring
    have h1φ_eq : (1 - φ t) ^ q = (1 - lam * t) ^ ((q : ℝ) / lam) := by
      dsimp [φ]
      rw [sub_sub_cancel, ← Real.rpow_natCast ((1 - lam * t) ^ (1 / lam)) q,
        ← Real.rpow_mul h0.le, one_div_mul_eq_div]
    have hgeom : (φ t)⁻¹ = ∑' m : ℕ, (1 - lam * t) ^ ((m : ℝ) / lam) := by
      dsimp [φ]
      rw [← tsum_geometric_of_lt_one hq0.le hq1]
      refine tsum_congr fun m => ?_
      rw [← Real.rpow_natCast ((1 - lam * t) ^ (1 / lam)) m, ← Real.rpow_mul h0.le,
        one_div_mul_eq_div]
    have hprod_eq :
        |φ' t| * g (φ t) =
          (t ^ p * (1 - lam * t) ^ (((q + 1 : ℕ) : ℝ) / lam - 1)) * (φ t)⁻¹ := by
      dsimp [g]
      rw [abs_of_pos hφ'_pos, hlog_eq, h1φ_eq, div_eq_mul_inv (t ^ p * _)]
      have hexp :
          φ' t * (1 - lam * t) ^ ((q : ℝ) / lam) =
            (1 - lam * t) ^ (((q + 1 : ℕ) : ℝ) / lam - 1) := by
        dsimp [φ']
        rw [← Real.rpow_add h0]
        congr 1
        push_cast
        ring
      calc φ' t * (t ^ p * (1 - lam * t) ^ ((q : ℝ) / lam) * (φ t)⁻¹)
          = t ^ p * (φ' t * (1 - lam * t) ^ ((q : ℝ) / lam)) * (φ t)⁻¹ := by ring
        _ = t ^ p * (1 - lam * t) ^ (((q + 1 : ℕ) : ℝ) / lam - 1) * (φ t)⁻¹ := by
            rw [hexp]
    rw [hprod_eq, hgeom, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    dsimp [F]
    rw [mul_assoc, ← Real.rpow_add h0]
    congr 2
    push_cast
    ring
  have hF_int : ∀ m : ℕ, Integrable (F m) (volume.restrict s) := by
    intro m
    have hr : -1 < (((q + 1 + m : ℕ) : ℝ) / lam - 1) := by
      have ha : (0 : ℝ) < (q + 1 + m : ℕ) := by positivity
      have := div_pos ha hlam
      linarith
    have hint := intervalIntegrable_tpow_mul_one_sub_mul_rpow p hr lam
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb0.le).mp hint).mono_set
      Set.Ioo_subset_Ioc_self
  have hF_eval : ∀ m : ℕ,
      ∫ t in s, F m t =
        (p.factorial : ℝ) * (degenRising ((q + 1 + m : ℕ) : ℝ) (p + 1) lam)⁻¹ := by
    intro m
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hb0.le]
    exact integral_beta_degenRising p (by positivity) hlam
  have hF_norm : ∀ m : ℕ,
      ∫ t in s, ‖F m t‖ =
        (p.factorial : ℝ) * (degenRising ((q + 1 + m : ℕ) : ℝ) (p + 1) lam)⁻¹ := by
    intro m
    rw [← hF_eval m]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have h0 : 0 < 1 - lam * t := (hu_mem t ht).1
    have hnn : 0 ≤ F m t := mul_nonneg (pow_nonneg ht.1.le p) (Real.rpow_nonneg h0.le _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hsum_inv :
      Summable fun m : ℕ => (degenRising ((q + 1 + m : ℕ) : ℝ) (p + 1) lam)⁻¹ := by
    refine (summable_degenHurwitzZeta (by omega : 2 ≤ p + 1)
      (by positivity : (0 : ℝ) < (q + 1 : ℕ)) hlam).congr fun m => ?_
    push_cast
    ring_nf
  have hsum_norm : Summable fun m : ℕ => ∫ t in s, ‖F m t‖ := by
    simpa only [hF_norm] using hsum_inv.mul_left (p.factorial : ℝ)
  have htsum : ∫ t in s, (∑' m : ℕ, F m t) = ∑' m : ℕ, ∫ t in s, F m t :=
    (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_norm).symm
  rw [hsubst, MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hpoint]
  change ∫ t in s, (∑' m : ℕ, F m t) = _
  rw [htsum, ← hsum_inv.tsum_mul_left (p.factorial : ℝ)]
  exact tsum_congr hF_eval

/-! ### Theorem 6, Corollary 7, and classical Hurwitz limit -/

/-- Weighted composition product sum identity in terms of degenerate rising factorials. -/
theorem theorem_6 {p n : ℕ} {lam : ℝ} (hp : 1 ≤ p) (hpn : p ≤ n) (hlam : 0 < lam) :
    ∑' k : ℕ, degenHarmonicProd (k + p) p lam /
        ((Nat.choose (k + p + n - 1) n : ℝ) * (k + p + n : ℝ)) =
      (p.factorial : ℝ) *
        ∑' m : ℕ, (degenRising ((n - p + 1 + m : ℕ) : ℝ) (p + 1) lam)⁻¹ :=
  (series_eq_integral_degenLog hp hpn hlam).trans (integral_degenLog_subst (n - p) hp hlam)

/-- First form of the product-sum identity via the degenerate Hurwitz zeta function. -/
theorem corollary_7_hurwitz {p n : ℕ} {lam : ℝ} (hp : 1 ≤ p) (hpn : p ≤ n) (hlam : 0 < lam) :
    ∑' k : ℕ, degenHarmonicProd (k + p) p lam /
        ((Nat.choose (k + p + n - 1) n : ℝ) * ((n + (k + p) : ℕ) : ℝ)) =
      (p.factorial : ℝ) * degenHurwitzZeta (p + 1) ((n - p + 1 : ℕ) : ℝ) lam := by
  have h6 := theorem_6 hp hpn hlam
  have hlhs :
      (∑' k : ℕ, degenHarmonicProd (k + p) p lam /
          ((Nat.choose (k + p + n - 1) n : ℝ) * ((n + (k + p) : ℕ) : ℝ))) =
        ∑' k : ℕ, degenHarmonicProd (k + p) p lam /
          ((Nat.choose (k + p + n - 1) n : ℝ) * (k + p + n : ℝ)) := by
    refine tsum_congr fun k => ?_
    push_cast
    ring
  rw [hlhs, h6, degenHurwitzZeta_def]
  congr 1
  refine tsum_congr fun m => ?_
  push_cast
  ring_nf

/-- Second form of the Hurwitz zeta series via degenerate binomial coefficients (`main.tex:378`),
for `1 ≤ p ≤ n` and `0 < lam`. -/
theorem corollary_7_binom {p n : ℕ} {lam : ℝ} (hp : 1 ≤ p) (hpn : p ≤ n) (hlam : 0 < lam) :
    (p.factorial : ℝ) * degenHurwitzZeta (p + 1) ((n - p + 1 : ℕ) : ℝ) lam =
      ∑' m : ℕ,
        (degenBinom (((n : ℝ) - (p : ℝ) + 1 + (m : ℝ)) + ((p : ℝ) - 1) * lam) p lam *
          (((n : ℝ) - (p : ℝ) + 1 + (m : ℝ)) + (p : ℝ) * lam))⁻¹ := by
  have hsum :
      Summable fun m : ℕ => (degenRising ((m : ℝ) + ((n - p + 1 : ℕ) : ℝ)) (p + 1) lam)⁻¹ :=
    summable_degenHurwitzZeta (by omega : 2 ≤ p + 1) (by positivity) hlam
  have hsub_np : ((n - p + 1 : ℕ) : ℝ) = (n : ℝ) - (p : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hpn, Nat.cast_one]
  have hsub_p : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp, Nat.cast_one]
  rw [degenHurwitzZeta_def, ← hsum.tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hterm :
      degenBinom (((n : ℝ) - (p : ℝ) + 1 + (m : ℝ)) + ((p : ℝ) - 1) * lam) p lam *
          (((n : ℝ) - (p : ℝ) + 1 + (m : ℝ)) + (p : ℝ) * lam) =
        degenRising ((m : ℝ) + ((n - p + 1 : ℕ) : ℝ)) (p + 1) lam / (p.factorial : ℝ) := by
    rw [degenBinom_def, ← hsub_np, ← hsub_p, add_comm ((n - p + 1 : ℕ) : ℝ) (m : ℝ),
      ← degenRising_eq_degenerateDescFactorial, div_mul_eq_mul_div, ← degenRising_succ]
  rw [hterm, inv_div, div_eq_mul_inv, mul_comm]

/-- **Corollary 7** (`main.tex:374-385`): two equivalent Hurwitz-zeta and degenerate-binomial
evaluations of the product-sum series for `1 ≤ p ≤ n` and `0 < lam`. -/
theorem corollary_7 {p n : ℕ} {lam : ℝ} (hp : 1 ≤ p) (hpn : p ≤ n) (hlam : 0 < lam) :
    (∑' k : ℕ, degenHarmonicProd (k + p) p lam /
        ((Nat.choose (k + p + n - 1) n : ℝ) * ((n + (k + p) : ℕ) : ℝ)) =
      (p.factorial : ℝ) * degenHurwitzZeta (p + 1) ((n - p + 1 : ℕ) : ℝ) lam) ∧
    ((p.factorial : ℝ) * degenHurwitzZeta (p + 1) ((n - p + 1 : ℕ) : ℝ) lam =
      ∑' m : ℕ,
        (degenBinom (((n : ℝ) - (p : ℝ) + 1 + (m : ℝ)) + ((p : ℝ) - 1) * lam) p lam *
          (((n : ℝ) - (p : ℝ) + 1 + (m : ℝ)) + (p : ℝ) * lam))⁻¹) :=
  ⟨corollary_7_hurwitz hp hpn hlam, corollary_7_binom hp hpn hlam⟩

/-- Classical limit $\lim_{\lambda \to 0} \zeta_\lambda^*(k, x) =
\sum_{m=0}^\infty \frac{1}{(m + x)^k}$ for $k \ge 2$ and $x > 0$ (`main.tex:370`). -/
theorem degenHurwitzZeta_tendsto {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun lam : ℝ => degenHurwitzZeta k x lam) (𝓝[≠] 0)
      (𝓝 (∑' m : ℕ, (((m : ℝ) + x) ^ k)⁻¹)) := by
  let f : ℝ → ℕ → ℝ := fun lam m => (degenRising ((m : ℝ) + x) k lam)⁻¹
  let g : ℕ → ℝ := fun m => (((m : ℝ) + x) ^ k)⁻¹
  let bound : ℕ → ℝ := fun m => (((m : ℝ) + x / 2) ^ k)⁻¹
  have h_sum : Summable bound := by
    rw [← summable_nat_add_iff 1]
    have h2 : Summable fun m : ℕ => ((m + 1 : ℝ) ^ 2)⁻¹ := by
      have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))
      refine (h.comp_injective Nat.succ_injective).congr fun m => ?_
      simp [Nat.succ_eq_add_one]
    refine h2.of_nonneg_of_le (fun m => by positivity) fun m => ?_
    refine inv_anti₀ (by positivity) ?_
    have hm1 : (m + 1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + x / 2 := by
      push_cast
      linarith
    have hpow1 : (m + 1 : ℝ) ^ 2 ≤ (m + 1 : ℝ) ^ k :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) hk
    have hpow2 : (m + 1 : ℝ) ^ k ≤ (((m + 1 : ℕ) : ℝ) + x / 2) ^ k :=
      pow_le_pow_left₀ (by positivity) hm1 k
    exact hpow1.trans hpow2
  have hab : ∀ m : ℕ, Tendsto (fun lam : ℝ => f lam m) (𝓝[≠] 0) (𝓝 (g m)) := by
    intro m
    have hcont : Continuous fun lam : ℝ => degenRising ((m : ℝ) + x) k lam := by
      simp_rw [degenRising_def]
      exact continuous_finsetProd _ fun i _ =>
        continuous_const.add (continuous_const.mul continuous_id)
    have h0 : degenRising ((m : ℝ) + x) k 0 = ((m : ℝ) + x) ^ k := by
      simp [degenRising_def]
    have hne : degenRising ((m : ℝ) + x) k 0 ≠ 0 := by
      rw [h0]
      positivity
    simpa [f, g, h0] using ((hcont.tendsto 0).inv₀ hne).mono_left nhdsWithin_le_nhds
  have hδ : 0 < x / (2 * (k : ℝ)) := by
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    positivity
  have h_bound : ∀ᶠ lam in 𝓝[≠] (0 : ℝ), ∀ m : ℕ, ‖f lam m‖ ≤ bound m := by
    have hball : ∀ᶠ lam in 𝓝 (0 : ℝ), |lam| ≤ x / (2 * (k : ℝ)) := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδ] with lam hlam
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hlam
    filter_upwards [nhdsWithin_le_nhds hball] with lam hlam m
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hge : ∀ i ∈ Finset.range k,
        (m : ℝ) + x / 2 ≤ (m : ℝ) + x + (i : ℝ) * lam := by
      intro i hi
      have hik : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi).le
      have hmul : |(i : ℝ) * lam| ≤ x / 2 := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg i)]
        calc (i : ℝ) * |lam| ≤ (k : ℝ) * (x / (2 * (k : ℝ))) :=
              mul_le_mul hik hlam (abs_nonneg lam) hkpos.le
          _ = x / 2 := by field_simp [hkpos.ne']
      linarith [(abs_le.mp hmul).1]
    have hpow : ((m : ℝ) + x / 2) ^ k ≤ degenRising ((m : ℝ) + x) k lam := by
      rw [degenRising_def]
      calc ((m : ℝ) + x / 2) ^ k
          = ∏ _i ∈ Finset.range k, ((m : ℝ) + x / 2) := by simp [Finset.prod_const]
        _ ≤ ∏ i ∈ Finset.range k, ((m : ℝ) + x + (i : ℝ) * lam) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) hge
    have hpos_m : 0 < ((m : ℝ) + x / 2) ^ k := by positivity
    have hpos_r : 0 < degenRising ((m : ℝ) + x) k lam := lt_of_lt_of_le hpos_m hpow
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos_r)]
    exact inv_anti₀ hpos_m hpow
  simpa [degenHurwitzZeta_def, f, g] using tendsto_tsum_of_dominated_convergence h_sum hab h_bound

/-! ### Convergence erratum counterexample at `lam = -7/3, p = 2, n = 3` -/

private lemma degenCoeff_neg_seven_thirds_ge (j : ℕ) :
    ((j + 1 : ℝ) * (j + 2 : ℝ)) / 2 ≤ degenCoeff (-7 / 3) j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [degenCoeff_succ (by norm_num : (-7 / 3 : ℝ) ≠ 0)]
    have hge : ((j + 3 : ℝ) / (j + 1 : ℝ)) ≤ ((j + 1 : ℝ) - (-7 / 3 : ℝ)) / (j + 1 : ℝ) := by
      refine div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hcoeff_nn : 0 ≤ degenCoeff (-7 / 3) j := le_trans (by positivity) ih
    have hfrac_nn : 0 ≤ ((j + 3 : ℝ) / (j + 1 : ℝ)) := by positivity
    calc (((j + 1 : ℕ) : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 2) / 2
        = (((j + 1 : ℝ) * (j + 2 : ℝ)) / 2) * ((j + 3 : ℝ) / (j + 1 : ℝ)) := by
          have hj1 : (j + 1 : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp [hj1]
          ring
      _ ≤ degenCoeff (-7 / 3) j * (((j + 1 : ℝ) - (-7 / 3 : ℝ)) / (j + 1 : ℝ)) :=
          mul_le_mul ih hge hfrac_nn hcoeff_nn

private lemma degenHarmonic_neg_seven_thirds_nonneg (k : ℕ) :
    0 ≤ degenHarmonic k (-7 / 3) := by
  rw [degenHarmonic_def]
  refine Finset.sum_nonneg fun j _ => div_nonneg ?_ (by positivity)
  exact le_trans (by positivity) (degenCoeff_neg_seven_thirds_ge j)

private lemma degenHarmonic_neg_seven_thirds_ge (m : ℕ) :
    ((m + 1 : ℝ) * (m + 2 : ℝ)) / 4 ≤ degenHarmonic (m + 1) (-7 / 3) := by
  induction m with
  | zero => norm_num [degenHarmonic_def]
  | succ m ih =>
    rw [degenHarmonic_succ]
    have hstep : (((m + 1 : ℕ) : ℝ) + 2) / 2 ≤
        degenCoeff (-7 / 3) (m + 1) / (((m + 1 : ℕ) : ℝ) + 1) := by
      have hm2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
      rw [le_div_iff₀ hm2]
      have hc := degenCoeff_neg_seven_thirds_ge (m + 1)
      push_cast at hc ⊢
      linarith
    have hgoal :
        (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2) / 4 ≤
          ((m + 1 : ℝ) * (m + 2 : ℝ)) / 4 + (((m + 1 : ℕ) : ℝ) + 2) / 2 := by
      push_cast
      linarith
    exact hgoal.trans (add_le_add ih hstep)

private lemma degenRising_neg_seven_thirds_ne_zero (m : ℕ) :
    degenRising ((3 - 2 + 1 + m : ℕ) : ℝ) (2 + 1) (-7 / 3) ≠ 0 := by
  have h1 : (3 - 2 + 1 + m : ℕ) = 2 + m := by omega
  rw [h1, degenRising_def, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one]
  have hf0 : ((2 + m : ℕ) : ℝ) + (0 : ℕ) * (-7 / 3 : ℝ) ≠ 0 := by
    push_cast; positivity
  have hf1 : ((2 + m : ℕ) : ℝ) + (1 : ℕ) * (-7 / 3 : ℝ) ≠ 0 := by
    intro heq
    have hq : 3 * m = 1 := by
      have : (3 * (m : ℤ) - 1 : ℝ) = 0 := by push_cast at heq ⊢; linarith
      have hzi : (3 * (m : ℤ) - 1 : ℤ) = 0 := by exact_mod_cast this
      omega
    omega
  have hf2 : ((2 + m : ℕ) : ℝ) + (2 : ℕ) * (-7 / 3 : ℝ) ≠ 0 := by
    intro heq
    have hq : 3 * m = 8 := by
      have : (3 * (m : ℤ) - 8 : ℝ) = 0 := by push_cast at heq ⊢; linarith
      have hzi : (3 * (m : ℤ) - 8 : ℤ) = 0 := by exact_mod_cast this
      omega
    omega
  exact mul_ne_zero (mul_ne_zero hf0 hf1) hf2

/-- Convergence erratum counterexample to Theorem 6 / Corollary 7 for negative `lam`: at
`lam = -7 / 3`, `p = 2`, `n = 3`, all denominators are nonzero and the right-hand series
converges, while the left-hand series diverges. -/
theorem theorem_6_diverges_at_neg_seven_thirds :
    (-7 / 3 : ℝ) ≠ 0 ∧ (1 : ℕ) ≤ 2 ∧ (2 : ℕ) ≤ 3 ∧
      (∀ k : ℕ, (Nat.choose (k + 2 + 3 - 1) 3 : ℝ) * (k + 2 + 3 : ℝ) ≠ 0) ∧
      (∀ m : ℕ, degenRising ((3 - 2 + 1 + m : ℕ) : ℝ) (2 + 1) (-7 / 3) ≠ 0) ∧
      Summable
        (fun m : ℕ => (degenRising ((3 - 2 + 1 + m : ℕ) : ℝ) (2 + 1) (-7 / 3))⁻¹) ∧
      ¬ Summable
        (fun k : ℕ =>
          degenHarmonicProd (k + 2) 2 (-7 / 3) /
            ((Nat.choose (k + 2 + 3 - 1) 3 : ℝ) * (k + 2 + 3 : ℝ))) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, degenRising_neg_seven_thirds_ne_zero, ?_, ?_⟩
  · intro k
    have hch : 0 < Nat.choose (k + 2 + 3 - 1) 3 := Nat.choose_pos (by omega)
    positivity
  · rw [← summable_nat_add_iff 9]
    have hbase : Summable fun m : ℕ => 9 / ((m + 9 : ℝ) ^ 2) := by
      have h2 := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))
      have hshift : Summable fun m : ℕ => ((m + 9 : ℝ) ^ 2)⁻¹ := by
        simpa [Nat.cast_add] using (summable_nat_add_iff 9).mpr h2
      simpa [div_eq_mul_inv] using hshift.mul_left 9
    refine Summable.of_norm ?_
    refine hbase.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
    have hm1 : (3 - 2 + 1 + (m + 9) : ℕ) = m + 11 := by omega
    rw [hm1, degenRising_def, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_one]
    have ha : (m + 9 : ℝ) ≤ ((m + 11 : ℕ) : ℝ) + (0 : ℕ) * (-7 / 3 : ℝ) := by
      push_cast; linarith
    have hb : (m + 9 : ℝ) / 3 ≤ ((m + 11 : ℕ) : ℝ) + (1 : ℕ) * (-7 / 3 : ℝ) := by
      push_cast; linarith
    have hc : (m + 9 : ℝ) / 3 ≤ ((m + 11 : ℕ) : ℝ) + (2 : ℕ) * (-7 / 3 : ℝ) := by
      push_cast; linarith
    have hprod_ge :
        (m + 9 : ℝ) ^ 3 / 9 ≤
          (((m + 11 : ℕ) : ℝ) + (0 : ℕ) * (-7 / 3 : ℝ)) *
            (((m + 11 : ℕ) : ℝ) + (1 : ℕ) * (-7 / 3 : ℝ)) *
            (((m + 11 : ℕ) : ℝ) + (2 : ℕ) * (-7 / 3 : ℝ)) := by
      have ha0 : (0 : ℝ) ≤ ((m + 11 : ℕ) : ℝ) + (0 : ℕ) * (-7 / 3 : ℝ) := by linarith
      have hb0 : (0 : ℝ) ≤ ((m + 11 : ℕ) : ℝ) + (1 : ℕ) * (-7 / 3 : ℝ) := by linarith
      have hab : (m + 9 : ℝ) * ((m + 9 : ℝ) / 3) ≤
          (((m + 11 : ℕ) : ℝ) + (0 : ℕ) * (-7 / 3 : ℝ)) *
            (((m + 11 : ℕ) : ℝ) + (1 : ℕ) * (-7 / 3 : ℝ)) :=
        mul_le_mul ha hb (by positivity) ha0
      calc (m + 9 : ℝ) ^ 3 / 9 = ((m + 9 : ℝ) * ((m + 9 : ℝ) / 3)) * ((m + 9 : ℝ) / 3) := by
            ring
        _ ≤ _ := mul_le_mul hab hc (by positivity) (mul_nonneg ha0 hb0)
    have hprod_pos : (0 : ℝ) <
        (((m + 11 : ℕ) : ℝ) + (0 : ℕ) * (-7 / 3 : ℝ)) *
          (((m + 11 : ℕ) : ℝ) + (1 : ℕ) * (-7 / 3 : ℝ)) *
          (((m + 11 : ℕ) : ℝ) + (2 : ℕ) * (-7 / 3 : ℝ)) :=
      lt_of_lt_of_le (by positivity) hprod_ge
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos hprod_pos]
    calc ((((m + 11 : ℕ) : ℝ) + (0 : ℕ) * (-7 / 3 : ℝ)) *
            (((m + 11 : ℕ) : ℝ) + (1 : ℕ) * (-7 / 3 : ℝ)) *
            (((m + 11 : ℕ) : ℝ) + (2 : ℕ) * (-7 / 3 : ℝ)))⁻¹
        ≤ ((m + 9 : ℝ) ^ 3 / 9)⁻¹ := inv_anti₀ (by positivity) hprod_ge
      _ = 9 / (m + 9 : ℝ) ^ 3 := by rw [inv_div]
      _ ≤ 9 / (m + 9 : ℝ) ^ 2 := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          have h1 : (1 : ℝ) ≤ (m + 9 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
          calc (m + 9 : ℝ) ^ 2 = (m + 9 : ℝ) ^ 2 * 1 := by ring
            _ ≤ (m + 9 : ℝ) ^ 2 * (m + 9 : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (m + 9 : ℝ) ^ 3 := by ring
  · intro hsum
    have hinj : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩
    have hlim :
        Tendsto
          (fun m : ℕ =>
            degenHarmonicProd (2 * m + 2) 2 (-7 / 3) /
              ((Nat.choose (2 * m + 2 + 3 - 1) 3 : ℝ) * (2 * m + 2 + 3 : ℝ)))
          atTop (𝓝 (0 : ℝ)) := by
      have hcomp := hsum.tendsto_atTop_zero.comp hinj
      simpa [Function.comp_def, Nat.cast_mul, Nat.cast_ofNat] using hcomp
    have hge : ∀ m : ℕ,
        (1 / 96 : ℝ) ≤
          degenHarmonicProd (2 * m + 2) 2 (-7 / 3) /
            ((Nat.choose (2 * m + 2 + 3 - 1) 3 : ℝ) * (2 * m + 2 + 3 : ℝ)) := by
      intro m
      have hnum :
          ((m + 1 : ℝ) ^ 2 * (m + 2 : ℝ) ^ 2) / 16 ≤
            degenHarmonicProd (2 * m + 2) 2 (-7 / 3) := by
        rw [degenHarmonicProd_succ_right (2 * m + 2) 1 le_rfl (-7 / 3)]
        have hmem : m + 1 ∈ Finset.Ico 1 (2 * m + 2) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hnn : ∀ j ∈ Finset.Ico 1 (2 * m + 2),
            0 ≤ degenHarmonicProd (2 * m + 2 - j) 1 (-7 / 3) * degenHarmonic j (-7 / 3) := by
          intro j hj
          have hjk : 1 ≤ 2 * m + 2 - j := by
            have := (Finset.mem_Ico.mp hj).2
            omega
          rw [degenHarmonicProd_one_right hjk]
          exact mul_nonneg (degenHarmonic_neg_seven_thirds_nonneg _)
            (degenHarmonic_neg_seven_thirds_nonneg _)
        have hsingle := Finset.single_le_sum hnn hmem
        have hsub : 2 * m + 2 - (m + 1) = m + 1 := by omega
        rw [hsub, degenHarmonicProd_one_right (by omega : 1 ≤ m + 1)] at hsingle
        have hh := degenHarmonic_neg_seven_thirds_ge m
        have hsq : (((m + 1 : ℝ) * (m + 2 : ℝ)) / 4) ^ 2 ≤
            degenHarmonic (m + 1) (-7 / 3) * degenHarmonic (m + 1) (-7 / 3) := by
          rw [sq]
          exact mul_le_mul hh hh (by positivity) (degenHarmonic_neg_seven_thirds_nonneg _)
        calc ((m + 1 : ℝ) ^ 2 * (m + 2 : ℝ) ^ 2) / 16
            = (((m + 1 : ℝ) * (m + 2 : ℝ)) / 4) ^ 2 := by ring
          _ ≤ degenHarmonic (m + 1) (-7 / 3) * degenHarmonic (m + 1) (-7 / 3) := hsq
          _ ≤ _ := hsingle
      have hden_le :
          (Nat.choose (2 * m + 2 + 3 - 1) 3 : ℝ) * (2 * m + 2 + 3 : ℝ) ≤
            6 * (m + 1 : ℝ) ^ 2 * (m + 2 : ℝ) ^ 2 := by
        have h1 : 2 * m + 2 + 3 - 1 = 2 * m + 4 := by omega
        have hch_eq : 6 * Nat.choose (2 * m + 4) 3 =
            (2 * m + 4) * (2 * m + 3) * (2 * m + 2) := by
          have hch := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ 2 * m + 4 by omega)
          have hsub : 2 * m + 4 - 3 = 2 * m + 1 := by omega
          rw [hsub, show Nat.factorial 3 = 6 by decide] at hch
          have hfac : (2 * m + 4).factorial =
              (2 * m + 4) * (2 * m + 3) * (2 * m + 2) * (2 * m + 1).factorial := by
            rw [show 2 * m + 4 = (2 * m + 3) + 1 by omega, Nat.factorial_succ,
              show 2 * m + 3 = (2 * m + 2) + 1 by omega, Nat.factorial_succ,
              show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ]
            ring
          have hcancel : Nat.choose (2 * m + 4) 3 * 6 * (2 * m + 1).factorial =
              (2 * m + 4) * (2 * m + 3) * (2 * m + 2) * (2 * m + 1).factorial :=
            hch.trans hfac
          have hmul := Nat.mul_right_cancel (Nat.factorial_pos (2 * m + 1)) hcancel
          linarith
        have hch_real : (Nat.choose (2 * m + 2 + 3 - 1) 3 : ℝ) =
            ((2 * m + 4 : ℝ) * (2 * m + 3) * (2 * m + 2)) / 6 := by
          rw [h1]
          have h6 := congrArg (Nat.cast (R := ℝ)) hch_eq
          push_cast at h6
          linarith
        rw [hch_real]
        nlinarith [sq_nonneg ((m : ℝ) + 1), sq_nonneg ((m : ℝ) + 2)]
      have hden_pos :
          0 < (Nat.choose (2 * m + 2 + 3 - 1) 3 : ℝ) * (2 * m + 2 + 3 : ℝ) := by
        have hch : 0 < Nat.choose (2 * m + 2 + 3 - 1) 3 := Nat.choose_pos (by omega)
        positivity
      calc (1 / 96 : ℝ)
          = (((m + 1 : ℝ) ^ 2 * (m + 2 : ℝ) ^ 2) / 16) /
              (6 * (m + 1 : ℝ) ^ 2 * (m + 2 : ℝ) ^ 2) := by
            have hne : (m + 1 : ℝ) ^ 2 * (m + 2 : ℝ) ^ 2 ≠ 0 := by positivity
            field_simp [hne]
            norm_num
        _ ≤ degenHarmonicProd (2 * m + 2) 2 (-7 / 3) /
              ((Nat.choose (2 * m + 2 + 3 - 1) 3 : ℝ) * (2 * m + 2 + 3 : ℝ)) :=
            div_le_div₀ (le_trans (by positivity) hnum) hnum hden_pos hden_le
    have hcontra := ge_of_tendsto hlim (Eventually.of_forall hge)
    norm_num at hcontra

end Papers.arxiv_2308_15013
