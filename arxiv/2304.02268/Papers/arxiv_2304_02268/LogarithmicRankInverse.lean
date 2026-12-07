module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Götze, Andrei Yu. Zaitsev,
   "Improved applications of Arak's inequalities to the Littlewood-Offord problem",
   arXiv:2304.02268, https://arxiv.org/abs/2304.02268. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ArakInequality.CompoundPoissonBounds
public import PaperLib.Probability.ArakInequality.Progressions
public import PaperLib.Probability.ArakInequality.SymmReduction
public import Papers.arxiv_2304_02268.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 2 (Part II): Logarithmic-Rank Unit-Cube Inverse Theorems

Formalizes Theorems 13–18 and Remark 1 of F. Götze and A. Yu. Zaitsev,
*Improved applications of Arak's inequalities to the Littlewood–Offord problem*
(`arXiv:2304.02268`, `main.tex:967-1112`), establishing inverse Littlewood–Offord principles for
unit-cube generalized arithmetic progressions $P = (g_1, \dots, g_r; 1, \dots, 1)$ of logarithmic
rank $r \ll |\log q| + \log(\varkappa/\delta) + 1$:

* **Theorem 13** (`theorem13_unitCube_inverse_tail`): one-dimensional unit-cube
  inverse bound in terms of $p(\tau/\varkappa)^{-1}$.
* **Theorem 14** (`theorem14_multivariate_unitCube_inverse_tail`): multivariate
  coordinatewise and Cartesian-product unit-cube inverse bound with single-coordinate generator
  blocks (`SymmGAP.pi`).
* **Theorem 15** (`theorem15_sequence_unitCube_inverse_tail`): sequence / polynomial
  regime $q_j \ge b_n^{-A}$, $\delta_n / \varkappa_n \ge b_n^{-B}$, $b_n \to \infty$ in terms of
  $p(\tau_n/\varkappa_n)^{-1}$.
* **Theorem 16** (`theorem16_unitCube_inverse_lambda`): improved 1D unit-cube
  inverse bound replacing $p(\tau/\varkappa)$ by $\lambda_1(\tau/\varkappa) \ge \lambda_0$.
* **Theorem 17** (`theorem17_multivariate_unitCube_inverse_lambda`): multivariate
  version of Theorem 16.
* **Theorem 18** (`theorem18_sequence_unitCube_inverse_lambda`): sequence version
  of Theorem 17.
* **Remark 1** (`remark1_unitCube_inverse_const_one`,
  `remark1_multivariate_unitCube_inverse_const_one`,
  `remark1_sequence_unitCube_inverse_const_one`, `main.tex:1109-1111`): under
  $\lambda_1(\tau/\varkappa) \ge \lambda_0 > 0$, the factor $\lambda_1(\tau/\varkappa)^{-1}$ in
  Theorems 16–18 can be replaced by $1$ up to constants depending on $\lambda_0$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.02268`), Section 2:
* Theorem 13 (`main.tex:973-993`): `theorem13_unitCube_inverse_tail`.
* Theorem 14 (`main.tex:996-1052`): `theorem14_multivariate_unitCube_inverse_tail`.
* Theorem 15 (`main.tex:1056-1085`): `theorem15_sequence_unitCube_inverse_tail`.
* Theorem 16 (`main.tex:1098-1100`): `theorem16_unitCube_inverse_lambda`.
* Theorem 17 (`main.tex:1101-1103`):
  `theorem17_multivariate_unitCube_inverse_lambda`.
* Theorem 18 (`main.tex:1104-1106`):
  `theorem18_sequence_unitCube_inverse_lambda`.
* Remark 1 (`main.tex:1109-1111`): `remark1_unitCube_inverse_const_one`,
  `remark1_multivariate_unitCube_inverse_const_one`,
  `remark1_sequence_unitCube_inverse_const_one`.

## Formalization Notes

None in this file.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2304_02268

/-! ### 1. Shared Companion-Law Unit-Cube Inverse Lemma -/

private lemma ncard_fin_eq_card_filter {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    {k : Fin n | p k}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext k
  simp

private lemma ncard_part_fin {n : ℕ} (p : Fin n → Prop) :
    {k : Fin n | p k}.ncard + {k : Fin n | ¬ p k}.ncard = n := by
  classical
  rw [ncard_fin_eq_card_filter, ncard_fin_eq_card_filter]
  have hdisj : Disjoint (Finset.univ.filter p) (Finset.univ.filter fun k ↦ ¬ p k) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : Finset.univ.filter p ∪ Finset.univ.filter (fun k ↦ ¬ p k) = Finset.univ := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (p k)
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

private lemma ncard_good_add_sum_bad {d n : ℕ} (p : Fin d → Fin n → Prop) :
    n ≤ {k : Fin n | ∀ j : Fin d, p j k}.ncard +
      ∑ j : Fin d, {k : Fin n | ¬ p j k}.ncard := by
  classical
  let fgood : Finset (Fin n) := Finset.univ.filter fun k ↦ ∀ j : Fin d, p j k
  let fbad : Fin d → Finset (Fin n) := fun j ↦ Finset.univ.filter fun k ↦ ¬ p j k
  have hcov : fgood ∪ Finset.univ.biUnion fbad = Finset.univ := by
    ext k
    simp only [fgood, fbad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, iff_true]
    by_cases hk : ∀ j : Fin d, p j k
    · exact Or.inl hk
    · push Not at hk; exact Or.inr hk
  rw [ncard_fin_eq_card_filter]
  have hbad_eq : (∑ j : Fin d, {k : Fin n | ¬ p j k}.ncard) = ∑ j : Fin d, (fbad j).card :=
    Finset.sum_congr rfl fun j _ ↦ ncard_fin_eq_card_filter _
  rw [hbad_eq]
  calc n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
    _ = (fgood ∪ Finset.univ.biUnion fbad).card := by rw [hcov]
    _ ≤ fgood.card + (Finset.univ.biUnion fbad).card := Finset.card_union_le _ _
    _ ≤ fgood.card + ∑ j : Fin d, (fbad j).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _

private lemma pi_unitCube_props {d : ℕ} {r : Fin d → ℕ} (g : ∀ j : Fin d, Fin (r j) → ℝ) :
    (SymmGAP.pi fun j ↦ SymmGAP.unitCube (g j)).image =
      {x : Euc d | ∀ j : Fin d, x j ∈ (SymmGAP.unitCube (g j)).image} ∧
    (SymmGAP.pi fun j ↦ SymmGAP.unitCube (g j)).image =
      {x : Euc d | ∃ m : Fin (∑ j : Fin d, r j) → ℤ,
        (∀ s, m s ∈ ({-1, 0, 1} : Set ℤ)) ∧
          ∑ s, m s • (SymmGAP.pi fun j ↦ SymmGAP.unitCube (g j)).gen s = x} ∧
    (∀ (s : Fin (∑ j : Fin d, r j)) (j : Fin d),
      (SymmGAP.pi fun i ↦ SymmGAP.unitCube (g i)).gen s j =
        if h : (finSigmaFinEquiv.symm s).1 = j then
          g j (h ▸ (finSigmaFinEquiv.symm s).2) else 0) := by
  let P := SymmGAP.pi (fun j : Fin d ↦ SymmGAP.unitCube (g j))
  have hP_unit : P = SymmGAP.unitCube P.gen := by ext <;> rfl
  refine ⟨by ext x; exact SymmGAP.image_pi _ x, ?_, fun s j ↦
    SymmGAP.gen_pi_apply (fun i : Fin d ↦ SymmGAP.unitCube (g i)) s j⟩
  ext x
  conv_lhs => change x ∈ P.image; rw [hP_unit]
  exact SymmGAP.mem_image_unitCube_iff P.gen x

private lemma unitCube_image_real_eq {r : ℕ} (g : Fin r → ℝ) :
    (SymmGAP.unitCube g).image =
      {x : ℝ | ∃ m : Fin r → ℤ,
        (∀ k : Fin r, m k ∈ ({-1, 0, 1} : Set ℤ)) ∧ ∑ k : Fin r, (m k : ℝ) * g k = x} := by
  ext x
  rw [SymmGAP.mem_image_unitCube_iff]
  simp only [Set.mem_ofPred_eq, zsmul_eq_mul]

/-- Common companion-law step underlying Theorems 13 and 16: whenever
$q \le K \cdot Q(H^b, \varkappa)$ with $K \ge 1$, $0 < q \le 1$, $0 < b \le 1$, and
$0 < \delta \le \varkappa$, `exists_unitCube_companionInfDivLaw_bound` yields a unit-cube GAP of
rank $r \le C_1 (|\log q| + \log(\varkappa/\delta) + 1)$ leaving at most
$n' \le C_2 b^{-1} (|\log q| + \log(\varkappa/\delta) + 1)^3$ weights outside $[K]_\delta$. -/
private lemma unitCube_inverse_of_companion {K : ℝ} (hK : 1 ≤ K) :
    ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
      ∀ {n : ℕ}, 0 < n → ∀ (a : Fin n → ℝ) (b : ℝ≥0), 0 < (b : ℝ) → (b : ℝ) ≤ 1 →
        ∀ {ϰ δ q : ℝ}, 0 < ϰ → 0 < δ → δ ≤ ϰ → 0 < q → q ≤ 1 →
        q ≤ K * concFunc (companionInfDivLaw a b) ϰ →
        ∃ (r : ℕ) (g : Fin r → ℝ) (n' : ℕ),
          1 ≤ r ∧ 0 < n' ∧
          (SymmGAP.unitCube g).size ≤ 3 ^ r ∧
          (SymmGAP.unitCube g).image =
            {x : ℝ | ∃ m : Fin r → ℤ,
              (∀ k : Fin r, m k ∈ ({-1, 0, 1} : Set ℤ)) ∧ ∑ k : Fin r, (m k : ℝ) * g k = x} ∧
          (r : ℝ) ≤ C₁ * (|Real.log q| + Real.log (ϰ / δ) + 1) ∧
          (n : ℝ) - (n' : ℝ) ≤
            ({k : Fin n | a k ∈ closedNhbd (SymmGAP.unitCube g).image δ}.ncard : ℝ) ∧
          (n' : ℝ) ≤ C₂ * (b : ℝ)⁻¹ * (|Real.log q| + Real.log (ϰ / δ) + 1) ^ 3 := by
  obtain ⟨Cu, hCu, hunit⟩ := exists_unitCube_companionInfDivLaw_bound
  set M : ℝ := max 1 (Real.log (2 * K) + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_log : Real.log (2 * K) + 1 ≤ M := le_max_right _ _
  have hC₁ : 1 ≤ Cu * M := one_le_mul_of_one_le_of_one_le hCu hM1
  have hC₂ : 1 ≤ 2 * Cu * M ^ 3 := by
    have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM1
    nlinarith
  refine ⟨Cu * M, 2 * Cu * M ^ 3, hC₁, hC₂, ?_⟩
  intro n hn a b hb_pos hb_le1 ϰ δ q hϰ hδ hδϰ hq_pos _hq_le1 hcomp
  obtain ⟨r, g, hr1, hr_le, htail⟩ := hunit hn a b hδ.le
  set Hδ : ℝ := concFunc (companionInfDivLaw a b) δ
  have hHδ_pos : 0 < Hδ := concFunc_companionInfDivLaw_pos a b hδ.le
  have hHδ_le1 : Hδ ≤ 1 := concFunc_le_one (companionInfDivLaw a b) δ
  have hdiv_ge1 : 1 ≤ ϰ / δ := (one_le_div hδ).mpr hδϰ
  have hlog_div_nn : 0 ≤ Real.log (ϰ / δ) := Real.log_nonneg hdiv_ge1
  have hfl : 1 + (⌊ϰ / δ⌋₊ : ℝ) ≤ 2 * (ϰ / δ) := by
    have h1 : (⌊ϰ / δ⌋₊ : ℝ) ≤ ϰ / δ := Nat.floor_le (by positivity)
    linarith
  have hcov := concFunc_le_mul_real (companionInfDivLaw a b) hδ (μ := ϰ)
  have hq_le : q ≤ (2 * K * (ϰ / δ)) * Hδ := by
    calc q ≤ K * concFunc (companionInfDivLaw a b) ϰ := hcomp
      _ ≤ K * ((1 + (⌊ϰ / δ⌋₊ : ℝ)) * Hδ) :=
          mul_le_mul_of_nonneg_left hcov (by linarith)
      _ ≤ K * ((2 * (ϰ / δ)) * Hδ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfl hHδ_pos.le) (by linarith)
      _ = (2 * K * (ϰ / δ)) * Hδ := by ring
  have hden_pos : 0 < 2 * K * (ϰ / δ) := by positivity
  have hlog_le : Real.log (q / (2 * K * (ϰ / δ))) ≤ Real.log Hδ :=
    Real.log_le_log (div_pos hq_pos hden_pos) ((div_le_iff₀ hden_pos).mpr (by linarith))
  rw [Real.log_div hq_pos.ne' hden_pos.ne', Real.log_mul (by positivity) (by positivity)] at hlog_le
  set L : ℝ := |Real.log q| + Real.log (ϰ / δ) + 1
  have hL_ge1 : 1 ≤ L := by
    dsimp only [L]
    linarith [abs_nonneg (Real.log q), hlog_div_nn]
  have habs_Hδ : |Real.log Hδ| + 1 ≤ M * L := by
    rw [abs_of_nonpos (Real.log_nonpos hHδ_pos.le hHδ_le1)]
    have hneg_q : -Real.log q ≤ |Real.log q| := neg_le_abs _
    dsimp only [L]
    nlinarith [abs_nonneg (Real.log q), hlog_div_nn]
  let Sout : Set (Fin n) := {k : Fin n | a k ∉ closedNhbd (SymmGAP.unitCube g).image δ}
  let Sin : Set (Fin n) := {k : Fin n | a k ∈ closedNhbd (SymmGAP.unitCube g).image δ}
  let n' : ℕ := max 1 Sout.ncard
  have hn'_pos : 0 < n' := lt_of_lt_of_le Nat.one_pos (le_max_left 1 Sout.ncard)
  have hpart : Sin.ncard + Sout.ncard = n :=
    ncard_part_fin (fun k : Fin n ↦ a k ∈ closedNhbd (SymmGAP.unitCube g).image δ)
  have hcov_in : (n : ℝ) - (n' : ℝ) ≤ (Sin.ncard : ℝ) := by
    have h1 : (Sout.ncard : ℝ) ≤ (n' : ℝ) := by exact_mod_cast le_max_right 1 Sout.ncard
    have h2 : (Sin.ncard : ℝ) + (Sout.ncard : ℝ) = (n : ℝ) := by exact_mod_cast hpart
    linarith
  have hbn' : (b : ℝ) * (n' : ℝ) ≤ (2 * Cu * M ^ 3) * L ^ 3 := by
    have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL_ge1
    rcases max_choice 1 Sout.ncard with hmax | hmax
    · have hn'1 : (n' : ℝ) = 1 := by exact_mod_cast hmax
      rw [hn'1, mul_one]
      exact hb_le1.trans (by nlinarith)
    · have hn's : (n' : ℝ) = (Sout.ncard : ℝ) := by exact_mod_cast hmax
      rw [hn's]
      calc (b : ℝ) * (Sout.ncard : ℝ)
          ≤ 2 * Cu * (|Real.log Hδ| + 1) ^ 3 := htail
        _ ≤ 2 * Cu * (M * L) ^ 3 := by
            refine mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) habs_Hδ 3) (by positivity)
        _ = (2 * Cu * M ^ 3) * L ^ 3 := by ring
  have hn'_ub : (n' : ℝ) ≤ (2 * Cu * M ^ 3) * (b : ℝ)⁻¹ * L ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_left hbn' (inv_nonneg.mpr hb_pos.le)
    rwa [inv_mul_cancel_left₀ hb_pos.ne',
      show (b : ℝ)⁻¹ * ((2 * Cu * M ^ 3) * L ^ 3) = (2 * Cu * M ^ 3) * (b : ℝ)⁻¹ * L ^ 3 by ring]
      at hmul
  have hr_ub : (r : ℝ) ≤ (Cu * M) * L := by
    calc (r : ℝ) ≤ Cu * (|Real.log Hδ| + 1) := hr_le
      _ ≤ Cu * (M * L) := mul_le_mul_of_nonneg_left habs_Hδ (by linarith)
      _ = (Cu * M) * L := by ring
  exact ⟨r, g, n', hr1, hn'_pos, SymmGAP.size_unitCube_le g, unitCube_image_real_eq g,
    hr_ub, hcov_in, hn'_ub⟩

private lemma log_poly_regime_bound {A B b ϰ δ q : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hb_pos : 0 < b) (hb1 : 1 ≤ b) (hϰ : 0 < ϰ) (hδ : 0 < δ)
    (hρ_lb : b ^ (-B) ≤ δ / ϰ) (hq_lb : b ^ (-A) ≤ q) (hq_le1 : q ≤ 1) :
    0 ≤ (A + B) * Real.log b + 1 ∧
      |Real.log q| + Real.log (ϰ / δ) + 1 ≤ (A + B) * Real.log b + 1 := by
  have hlog_b_nn : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hq_pos : 0 < q := (Real.rpow_pos_of_pos hb_pos (-A)).trans_le hq_lb
  have hlog_q_le : |Real.log q| ≤ A * Real.log b := by
    rw [abs_of_nonpos (Real.log_nonpos hq_pos.le hq_le1)]
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hb_pos (-A)) hq_lb
    rw [Real.log_rpow hb_pos] at h1
    linarith
  have hlog_div_le : Real.log (ϰ / δ) ≤ B * Real.log b := by
    have hbB_pos : 0 < b ^ (-B) := Real.rpow_pos_of_pos hb_pos (-B)
    have hinv : (δ / ϰ)⁻¹ ≤ (b ^ (-B))⁻¹ := inv_anti₀ hbB_pos hρ_lb
    rw [inv_div, ← Real.rpow_neg hb_pos.le, neg_neg] at hinv
    have h2 := Real.log_le_log (div_pos hϰ hδ) hinv
    rwa [Real.log_rpow hb_pos] at h2
  exact ⟨add_nonneg (mul_nonneg (add_nonneg hA.le hB) hlog_b_nn) zero_le_one,
    by linarith only [hlog_q_le, hlog_div_le]⟩

/-! ### 2. Theorems 13–15: Tail-Probability Unit-Cube Inverse Principles -/

/-- **Theorem 13** (`main.tex:973-993`):
there exist absolute constants $C_1, C_2 \ge 1$ such that for any $n \ge 1$, probability measure
$\mu$ on $\mathbb{R}$, weights $a = (a_1, \dots, a_n) \in \mathbb{R}^n$, and scales
$\varkappa, \delta, \tau > 0$ with $\delta \le \min(\varkappa, \tau)$ and
$p(\tau/\varkappa) > 0$, setting $q = Q(F_a, \tau)$, there exist $r \ge 1$, generators
$g_1, \dots, g_r \in \mathbb{R}$, and $n' \ge 1$ such that $P = (g_1, \dots, g_r; 1, \dots, 1)$
has size $\le 3^r$, image $\{\sum_{k=1}^r m_k g_k : m_k \in \{-1, 0, 1\}\}$, rank
$r \le C_1 (|\log q| + \log(\varkappa/\delta) + 1)$, covers at least $n - n'$ elements of $a$
within $\delta$, and satisfies
$n' \le C_2\, p(\tau/\varkappa)^{-1} (|\log q| + \log(\varkappa/\delta) + 1)^3$. -/
theorem theorem13_unitCube_inverse_tail :
    ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
      ∀ {n : ℕ}, 0 < n → ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : Fin n → ℝ)
        {ϰ δ τ : ℝ}, 0 < ϰ → 0 < δ → 0 < τ → δ ≤ min ϰ τ →
        0 < symmTailProb (symmLaw μ) (τ / ϰ) →
        let q := concFunc (weightedSumLawReal μ a) τ
        ∃ (r : ℕ) (g : Fin r → ℝ) (n' : ℕ),
          1 ≤ r ∧ 0 < n' ∧
          (SymmGAP.unitCube g).size ≤ 3 ^ r ∧
          (SymmGAP.unitCube g).image =
            {x : ℝ | ∃ m : Fin r → ℤ,
              (∀ k : Fin r, m k ∈ ({-1, 0, 1} : Set ℤ)) ∧ ∑ k : Fin r, (m k : ℝ) * g k = x} ∧
          (r : ℝ) ≤ C₁ * (|Real.log q| + Real.log (ϰ / δ) + 1) ∧
          (n : ℝ) - (n' : ℝ) ≤
            ({k : Fin n | a k ∈ closedNhbd (SymmGAP.unitCube g).image δ}.ncard : ℝ) ∧
          (n' : ℝ) ≤ C₂ * (symmTailProb (symmLaw μ) (τ / ϰ))⁻¹ *
            (|Real.log q| + Real.log (ϰ / δ) + 1) ^ 3 := by
  have hK : 1 ≤ 96 * Real.pi := by nlinarith [Real.pi_gt_three]
  obtain ⟨C₁, C₂, hC₁, hC₂, hcore⟩ := unitCube_inverse_of_companion hK
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro n hn μ _ a ϰ δ τ hϰ hδ hτ hδ_min hp
  have hδϰ : δ ≤ ϰ := (le_min_iff.mp hδ_min).1
  set p : ℝ := symmTailProb (symmLaw μ) (τ / ϰ)
  have hp_le1 : p ≤ 1 := by
    dsimp only [p]
    rw [symmTailProb_def]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  let bp : ℝ≥0 := ⟨p, hp.le⟩
  have hred := concFunc_weightedSumLawReal_le_companion_tail μ a hϰ hτ
  exact hcore hn a bp hp hp_le1 hϰ hδ hδϰ
    (concFunc_pos (weightedSumLawReal μ a) hτ) (concFunc_le_one (weightedSumLawReal μ a) τ) hred

/-- **Theorem 14** (`main.tex:996-1052`):
multivariate coordinatewise and Cartesian-product unit-cube inverse theorem. For each coordinate
$j \in \mathrm{Fin}\,d$ with $q_j = Q(F_a^{(j)}, \tau_j)$, there exist $r_j \ge 1$, generators
$g^{(j)} \colon \mathrm{Fin}\,r_j \to \mathbb{R}$, and $n'_j \ge 1$ satisfying `(41)` and
`(43)`, and the product unit-cube GAP $P = \prod_{j=1}^d P_j$ of rank $R = \sum_{j=1}^d r_j$
has Cartesian-product image $K = \prod_{j=1}^d K_j$, `{-1, 0, 1}` form `(46)`, single-coordinate
block generators (`main.tex:1044-1051`), and covers at least $n - \sum_{j=1}^d n'_j$ elements of $a$
in $\prod_{j=1}^d [K_j]_{\delta_j}$. -/
theorem theorem14_multivariate_unitCube_inverse_tail :
    ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
      ∀ {d n : ℕ}, 0 < n → ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : Fin n → Euc d)
        {ϰ δ τ : Fin d → ℝ}, (∀ j, 0 < ϰ j) → (∀ j, 0 < δ j) → (∀ j, 0 < τ j) →
        (∀ j, δ j ≤ min (ϰ j) (τ j)) →
        (∀ j, 0 < symmTailProb (symmLaw μ) (τ j / ϰ j)) →
        let q : Fin d → ℝ := fun j ↦
          concFunc ((weightedSumLaw μ a).map (fun x : Euc d ↦ x j)) (τ j)
        ∃ (r : Fin d → ℕ) (g : ∀ j : Fin d, Fin (r j) → ℝ) (n' : Fin d → ℕ),
          (∀ j : Fin d,
            1 ≤ r j ∧ 0 < n' j ∧
            (SymmGAP.unitCube (g j)).size ≤ 3 ^ (r j) ∧
            (SymmGAP.unitCube (g j)).image =
              {x : ℝ | ∃ m : Fin (r j) → ℤ,
                (∀ k, m k ∈ ({-1, 0, 1} : Set ℤ)) ∧ ∑ k, (m k : ℝ) * g j k = x} ∧
            (r j : ℝ) ≤ C₁ * (|Real.log (q j)| + Real.log (ϰ j / δ j) + 1) ∧
            (n : ℝ) - (n' j : ℝ) ≤
              ({k : Fin n | a k j ∈ closedNhbd (SymmGAP.unitCube (g j)).image (δ j)}.ncard : ℝ) ∧
            (n' j : ℝ) ≤ C₂ * (symmTailProb (symmLaw μ) (τ j / ϰ j))⁻¹ *
              (|Real.log (q j)| + Real.log (ϰ j / δ j) + 1) ^ 3) ∧
          (let P := SymmGAP.pi (fun j : Fin d ↦ SymmGAP.unitCube (g j))
           P.image = {x : Euc d | ∀ j : Fin d, x j ∈ (SymmGAP.unitCube (g j)).image} ∧
           P.image = {x : Euc d | ∃ m : Fin (∑ j : Fin d, r j) → ℤ,
             (∀ s, m s ∈ ({-1, 0, 1} : Set ℤ)) ∧ ∑ s, m s • P.gen s = x} ∧
           (∀ (s : Fin (∑ j : Fin d, r j)) (j : Fin d),
             P.gen s j = if h : (finSigmaFinEquiv.symm s).1 = j then
               g j (h ▸ (finSigmaFinEquiv.symm s).2) else 0) ∧
           ((∑ j : Fin d, r j : ℕ) : ℝ) ≤
             C₁ * ∑ j : Fin d, (|Real.log (q j)| + Real.log (ϰ j / δ j) + 1) ∧
           (n : ℝ) - ∑ j : Fin d, (n' j : ℝ) ≤
             ({k : Fin n | ∀ j : Fin d,
               a k j ∈ closedNhbd (SymmGAP.unitCube (g j)).image (δ j)}.ncard : ℝ) ∧
           ∑ j : Fin d, (n' j : ℝ) ≤
             C₂ * ∑ j : Fin d, (symmTailProb (symmLaw μ) (τ j / ϰ j))⁻¹ *
               (|Real.log (q j)| + Real.log (ϰ j / δ j) + 1) ^ 3) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hth13⟩ := theorem13_unitCube_inverse_tail
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro d n hn μ _ a ϰ δ τ hϰ hδ hτ hδ_min hp q
  have hq_eq : ∀ j : Fin d, q j = concFunc (weightedSumLawReal μ (fun k ↦ a k j)) (τ j) :=
    fun j ↦ by simp [q, weightedSumLaw_map_coord_eq_real]
  have hcoord := fun j : Fin d ↦
    hth13 hn μ (fun k ↦ a k j) (hϰ j) (hδ j) (hτ j) (hδ_min j) (hp j)
  choose r g n' hprops using hcoord
  refine ⟨r, g, n', fun j ↦ ?_, ?_⟩
  · simpa only [← hq_eq j] using hprops j
  · dsimp only
    obtain ⟨himg_prod, himg_cube, hgen_block⟩ := pi_unitCube_props g
    have hsum_r : ((∑ j : Fin d, r j : ℕ) : ℝ) ≤
        C₁ * ∑ j : Fin d, (|Real.log (q j)| + Real.log (ϰ j / δ j) + 1) := by
      rw [Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ by
        simpa only [← hq_eq j] using (hprops j).2.2.2.2.1
    have hsum_n' : ∑ j : Fin d, (n' j : ℝ) ≤
        C₂ * ∑ j : Fin d, (symmTailProb (symmLaw μ) (τ j / ϰ j))⁻¹ *
          (|Real.log (q j)| + Real.log (ϰ j / δ j) + 1) ^ 3 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ by
        simpa only [← hq_eq j, mul_assoc] using (hprops j).2.2.2.2.2.2
    have hcov_all : (n : ℝ) - ∑ j : Fin d, (n' j : ℝ) ≤
        ({k : Fin n | ∀ j : Fin d,
          a k j ∈ closedNhbd (SymmGAP.unitCube (g j)).image (δ j)}.ncard : ℝ) := by
      have hunion := ncard_good_add_sum_bad
        (fun (j : Fin d) (k : Fin n) ↦ a k j ∈ closedNhbd (SymmGAP.unitCube (g j)).image (δ j))
      have hbad_le : ∀ j : Fin d,
          ({k : Fin n | a k j ∉ closedNhbd (SymmGAP.unitCube (g j)).image (δ j)}.ncard : ℝ) ≤
            (n' j : ℝ) := fun j ↦ by
        have hpart := ncard_part_fin
          (fun k : Fin n ↦ a k j ∈ closedNhbd (SymmGAP.unitCube (g j)).image (δ j))
        have hpart_r :
            ({k : Fin n | a k j ∈ closedNhbd (SymmGAP.unitCube (g j)).image (δ j)}.ncard : ℝ) +
              ({k : Fin n | a k j ∉ closedNhbd (SymmGAP.unitCube (g j)).image (δ j)}.ncard : ℝ) =
              (n : ℝ) := by exact_mod_cast hpart
        linarith [(hprops j).2.2.2.2.2.1]
      have hunion_r : (n : ℝ) ≤
          ({k : Fin n | ∀ j : Fin d,
            a k j ∈ closedNhbd (SymmGAP.unitCube (g j)).image (δ j)}.ncard : ℝ) +
            ∑ j : Fin d,
              ({k : Fin n |
                a k j ∉ closedNhbd (SymmGAP.unitCube (g j)).image (δ j)}.ncard : ℝ) := by
        exact_mod_cast hunion
      have hsum_bad := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hbad_le j
      linarith
    exact ⟨himg_prod, himg_cube, hgen_block, hsum_r, hcov_all, hsum_n'⟩

/-- **Theorem 15** (`main.tex:1056-1085`):
sequence formulation of Theorem 14 under polynomial lower bounds $q_j \ge b_n^{-A}$,
$b_n^{-B} \le \delta_n / \varkappa_n \le 1$, $\delta_n \le \tau_n$, and $b_n \to \infty$ as
$n \to \infty$, yielding rank $R \le C_1 d ((A + B) \log b_n + 1)$ and exceptional count
$n' \le C_2 d\, p(\tau_n / \varkappa_n)^{-1} ((A + B) \log b_n + 1)^3$. -/
theorem theorem15_sequence_unitCube_inverse_tail :
    ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
      ∀ {d : ℕ}, 0 < d → ∀ {A B : ℝ}, 0 < A → 0 ≤ B →
        ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ]
          {b ϰ δ τ : ℕ → ℝ}, (∀ n, 0 < b n) → (∀ n, 0 < ϰ n) → (∀ n, 0 < δ n) → (∀ n, 0 < τ n) →
          (∀ n, (b n) ^ (-B) ≤ δ n / ϰ n) → (∀ n, δ n / ϰ n ≤ 1) → (∀ n, δ n ≤ τ n) →
          Tendsto b atTop atTop →
          (∀ n, 0 < symmTailProb (symmLaw μ) (τ n / ϰ n)) →
          ∀ (a : ∀ n : ℕ, Fin n → Euc d),
          (∀ n (j : Fin d),
            (b n) ^ (-A) ≤ concFunc ((weightedSumLaw μ (a n)).map (fun x : Euc d ↦ x j)) (τ n)) →
          ∃ N₀ : ℕ, ∀ n ≥ N₀,
            ∃ (r : Fin d → ℕ) (g : ∀ j : Fin d, Fin (r j) → ℝ) (n' : ℕ),
              0 < n' ∧
              (∀ j : Fin d, 1 ≤ r j ∧ (SymmGAP.unitCube (g j)).size ≤ 3 ^ (r j)) ∧
              (let P := SymmGAP.pi (fun j : Fin d ↦ SymmGAP.unitCube (g j))
               P.image = {x : Euc d | ∀ j : Fin d, x j ∈ (SymmGAP.unitCube (g j)).image} ∧
               P.image = {x : Euc d | ∃ m : Fin (∑ j : Fin d, r j) → ℤ,
                 (∀ s, m s ∈ ({-1, 0, 1} : Set ℤ)) ∧ ∑ s, m s • P.gen s = x} ∧
               (∀ (s : Fin (∑ j : Fin d, r j)) (j : Fin d),
                 P.gen s j = if h : (finSigmaFinEquiv.symm s).1 = j then
                   g j (h ▸ (finSigmaFinEquiv.symm s).2) else 0) ∧
               ((∑ j : Fin d, r j : ℕ) : ℝ) ≤
                 C₁ * (d : ℝ) * ((A + B) * Real.log (b n) + 1) ∧
               (n : ℝ) - (n' : ℝ) ≤
                 ({k : Fin n | ∀ j : Fin d,
                   a n k j ∈ closedNhbd (SymmGAP.unitCube (g j)).image (δ n)}.ncard : ℝ) ∧
               (n' : ℝ) ≤ C₂ * (d : ℝ) * (symmTailProb (symmLaw μ) (τ n / ϰ n))⁻¹ *
                 ((A + B) * Real.log (b n) + 1) ^ 3) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hth14⟩ := theorem14_multivariate_unitCube_inverse_tail
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro d hd A B hA hB μ _ b ϰ δ τ hb_pos hϰ hδ hτ hρ_lb hρ_ub hδτ hb_lim hp a hq_lb
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hb_lim.eventually_ge_atTop 1)
  refine ⟨max 1 N₁, fun n hn_ge ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_pos ((le_max_left 1 N₁).trans hn_ge)
  have hb1 : 1 ≤ b n := hN₁ n ((le_max_right 1 N₁).trans hn_ge)
  have hδϰ : δ n ≤ ϰ n := (div_le_one (hϰ n)).mp (hρ_ub n)
  have hδ_min : δ n ≤ min (ϰ n) (τ n) := le_min hδϰ (hδτ n)
  obtain ⟨r, g, n'_vec, hcoord, hprod⟩ := hth14 hn_pos μ (a n)
    (fun _ ↦ hϰ n) (fun _ ↦ hδ n) (fun _ ↦ hτ n) (fun _ ↦ hδ_min) (fun _ ↦ hp n)
  obtain ⟨himg1, himg2, hgen, hR_le, hcov, hsum_n'⟩ := hprod
  let n' : ℕ := ∑ j : Fin d, n'_vec j
  have hn'_pos : 0 < n' := by
    let j₀ : Fin d := ⟨0, hd⟩
    exact lt_of_lt_of_le (hcoord j₀).2.1
      (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (n'_vec j)) (Finset.mem_univ j₀))
  have hlog_ub : ∀ j : Fin d,
      |Real.log (concFunc ((weightedSumLaw μ (a n)).map (fun x : Euc d ↦ x j)) (τ n))| +
        Real.log (ϰ n / δ n) + 1 ≤ (A + B) * Real.log (b n) + 1 := fun j ↦
    (log_poly_regime_bound hA hB (hb_pos n) hb1 (hϰ n) (hδ n) (hρ_lb n) (hq_lb n j)
      (concFunc_le_one _ _)).2
  have hAB_nn : 0 ≤ (A + B) * Real.log (b n) + 1 :=
    add_nonneg (mul_nonneg (add_nonneg hA.le hB) (Real.log_nonneg hb1)) zero_le_one
  refine ⟨r, g, n', hn'_pos, fun j ↦ ⟨(hcoord j).1, (hcoord j).2.2.1⟩, ?_⟩
  dsimp only
  refine ⟨himg1, himg2, hgen, ?_, ?_, ?_⟩
  · refine hR_le.trans ?_
    calc C₁ * ∑ j : Fin d,
            (|Real.log (concFunc ((weightedSumLaw μ (a n)).map (fun x : Euc d ↦ x j)) (τ n))| +
              Real.log (ϰ n / δ n) + 1)
        ≤ C₁ * ∑ _j : Fin d, ((A + B) * Real.log (b n) + 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hlog_ub j) (by linarith)
      _ = C₁ * (d : ℝ) * ((A + B) * Real.log (b n) + 1) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  · simpa [n', Nat.cast_sum] using hcov
  · rw [show (n' : ℝ) = ∑ j : Fin d, (n'_vec j : ℝ) by simp [n']]
    refine hsum_n'.trans ?_
    have hp_inv_nn : 0 ≤ (symmTailProb (symmLaw μ) (τ n / ϰ n))⁻¹ := inv_nonneg.mpr (hp n).le
    calc C₂ * ∑ j : Fin d, (symmTailProb (symmLaw μ) (τ n / ϰ n))⁻¹ *
            (|Real.log (concFunc ((weightedSumLaw μ (a n)).map (fun x : Euc d ↦ x j)) (τ n))| +
              Real.log (ϰ n / δ n) + 1) ^ 3
        ≤ C₂ * ∑ _j : Fin d, (symmTailProb (symmLaw μ) (τ n / ϰ n))⁻¹ *
            ((A + B) * Real.log (b n) + 1) ^ 3 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by linarith)
          refine mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ ?_ (hlog_ub j) 3) hp_inv_nn
          have : 0 ≤ Real.log (ϰ n / δ n) := Real.log_nonneg ((one_le_div (hδ n)).mpr hδϰ)
          linarith [abs_nonneg (Real.log
            (concFunc ((weightedSumLaw μ (a n)).map (fun x : Euc d ↦ x j)) (τ n)))]
      _ = C₂ * (d : ℝ) * (symmTailProb (symmLaw μ) (τ n / ϰ n))⁻¹ *
            ((A + B) * Real.log (b n) + 1) ^ 3 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### 3. Theorems 16–18 and Remark 1: Improved $\lambda_1$ Unit-Cube Inverse Principles -/

/-- **Theorem 16** (`main.tex:1098-1100`):
for any lower bound $\lambda_0 > 0$, the statement of Theorem 13 holds with $p(\tau/\varkappa)$
replaced by $\lambda_1(\tau/\varkappa)$ whenever $\lambda_1(\tau/\varkappa) \ge \lambda_0$. -/
theorem theorem16_unitCube_inverse_lambda {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
      ∀ {n : ℕ}, 0 < n → ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : Fin n → ℝ)
        {ϰ δ τ : ℝ}, 0 < ϰ → 0 < δ → 0 < τ → δ ≤ min ϰ τ →
        lam₀ ≤ symmLambda 1 (symmLaw μ) (τ / ϰ) →
        let q := concFunc (weightedSumLawReal μ a) τ
        ∃ (r : ℕ) (g : Fin r → ℝ) (n' : ℕ),
          1 ≤ r ∧ 0 < n' ∧
          (SymmGAP.unitCube g).size ≤ 3 ^ r ∧
          (SymmGAP.unitCube g).image =
            {x : ℝ | ∃ m : Fin r → ℤ,
              (∀ k : Fin r, m k ∈ ({-1, 0, 1} : Set ℤ)) ∧ ∑ k : Fin r, (m k : ℝ) * g k = x} ∧
          (r : ℝ) ≤ C₁ * (|Real.log q| + Real.log (ϰ / δ) + 1) ∧
          (n : ℝ) - (n' : ℝ) ≤
            ({k : Fin n | a k ∈ closedNhbd (SymmGAP.unitCube g).image δ}.ncard : ℝ) ∧
          (n' : ℝ) ≤ C₂ * (symmLambda 1 (symmLaw μ) (τ / ϰ))⁻¹ *
            (|Real.log q| + Real.log (ϰ / δ) + 1) ^ 3 := by
  set K : ℝ := 96 * Real.pi * max 1 (lam₀⁻¹)
  have hK : 1 ≤ K := by
    have h96 : 1 ≤ 96 * Real.pi := by nlinarith [Real.pi_gt_three]
    exact one_le_mul_of_one_le_of_one_le h96 (le_max_left 1 (lam₀⁻¹))
  obtain ⟨C₁, C₂, hC₁, hC₂, hcore⟩ := unitCube_inverse_of_companion hK
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro n hn μ _ a ϰ δ τ hϰ hδ hτ hδ_min hlam_ge
  have hδϰ : δ ≤ ϰ := (le_min_iff.mp hδ_min).1
  set lam : ℝ := symmLambda 1 (symmLaw μ) (τ / ϰ)
  have hlam_pos : 0 < lam := hlam₀.trans_le hlam_ge
  have hlam_le1 : lam ≤ 1 := symmLambda_le_one 1 (symmLaw μ) (τ / ϰ)
  let bl : ℝ≥0 := ⟨lam, hlam_pos.le⟩
  have hred1 := concFunc_weightedSumLawReal_le_companion_lambda μ a hϰ hτ hlam_pos
  have hinv_le : lam⁻¹ ≤ max 1 (lam₀⁻¹) :=
    (inv_anti₀ hlam₀ hlam_ge).trans (le_max_right 1 (lam₀⁻¹))
  have hred : concFunc (weightedSumLawReal μ a) τ ≤ K * concFunc (companionInfDivLaw a bl) ϰ := by
    refine hred1.trans ?_
    dsimp only [K]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinv_le (by positivity))
      (concFunc_nonneg (companionInfDivLaw a bl) ϰ)
  exact hcore hn a bl hlam_pos hlam_le1 hϰ hδ hδϰ
    (concFunc_pos (weightedSumLawReal μ a) hτ) (concFunc_le_one (weightedSumLawReal μ a) τ) hred

/-- **Theorem 17** (`main.tex:1101-1103`):
multivariate coordinatewise and Cartesian-product unit-cube inverse bound replacing
$p(\tau_j/\varkappa_j)$ by $\lambda_1(\tau_j/\varkappa_j) \ge \lambda_0 > 0$. -/
theorem theorem17_multivariate_unitCube_inverse_lambda {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
      ∀ {d n : ℕ}, 0 < n → ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : Fin n → Euc d)
        {ϰ δ τ : Fin d → ℝ}, (∀ j, 0 < ϰ j) → (∀ j, 0 < δ j) → (∀ j, 0 < τ j) →
        (∀ j, δ j ≤ min (ϰ j) (τ j)) →
        (∀ j, lam₀ ≤ symmLambda 1 (symmLaw μ) (τ j / ϰ j)) →
        let q : Fin d → ℝ := fun j ↦
          concFunc ((weightedSumLaw μ a).map (fun x : Euc d ↦ x j)) (τ j)
        ∃ (r : Fin d → ℕ) (g : ∀ j : Fin d, Fin (r j) → ℝ) (n' : Fin d → ℕ),
          (∀ j : Fin d,
            1 ≤ r j ∧ 0 < n' j ∧
            (SymmGAP.unitCube (g j)).size ≤ 3 ^ (r j) ∧
            (SymmGAP.unitCube (g j)).image =
              {x : ℝ | ∃ m : Fin (r j) → ℤ,
                (∀ k, m k ∈ ({-1, 0, 1} : Set ℤ)) ∧ ∑ k, (m k : ℝ) * g j k = x} ∧
            (r j : ℝ) ≤ C₁ * (|Real.log (q j)| + Real.log (ϰ j / δ j) + 1) ∧
            (n : ℝ) - (n' j : ℝ) ≤
              ({k : Fin n | a k j ∈ closedNhbd (SymmGAP.unitCube (g j)).image (δ j)}.ncard : ℝ) ∧
            (n' j : ℝ) ≤ C₂ * (symmLambda 1 (symmLaw μ) (τ j / ϰ j))⁻¹ *
              (|Real.log (q j)| + Real.log (ϰ j / δ j) + 1) ^ 3) ∧
          (let P := SymmGAP.pi (fun j : Fin d ↦ SymmGAP.unitCube (g j))
           P.image = {x : Euc d | ∀ j : Fin d, x j ∈ (SymmGAP.unitCube (g j)).image} ∧
           P.image = {x : Euc d | ∃ m : Fin (∑ j : Fin d, r j) → ℤ,
             (∀ s, m s ∈ ({-1, 0, 1} : Set ℤ)) ∧ ∑ s, m s • P.gen s = x} ∧
           (∀ (s : Fin (∑ j : Fin d, r j)) (j : Fin d),
             P.gen s j = if h : (finSigmaFinEquiv.symm s).1 = j then
               g j (h ▸ (finSigmaFinEquiv.symm s).2) else 0) ∧
           ((∑ j : Fin d, r j : ℕ) : ℝ) ≤
             C₁ * ∑ j : Fin d, (|Real.log (q j)| + Real.log (ϰ j / δ j) + 1) ∧
           (n : ℝ) - ∑ j : Fin d, (n' j : ℝ) ≤
             ({k : Fin n | ∀ j : Fin d,
               a k j ∈ closedNhbd (SymmGAP.unitCube (g j)).image (δ j)}.ncard : ℝ) ∧
           ∑ j : Fin d, (n' j : ℝ) ≤
             C₂ * ∑ j : Fin d, (symmLambda 1 (symmLaw μ) (τ j / ϰ j))⁻¹ *
               (|Real.log (q j)| + Real.log (ϰ j / δ j) + 1) ^ 3) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hth16⟩ := theorem16_unitCube_inverse_lambda hlam₀
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro d n hn μ _ a ϰ δ τ hϰ hδ hτ hδ_min hlam q
  have hq_eq : ∀ j : Fin d, q j = concFunc (weightedSumLawReal μ (fun k ↦ a k j)) (τ j) :=
    fun j ↦ by simp [q, weightedSumLaw_map_coord_eq_real]
  have hcoord := fun j : Fin d ↦
    hth16 hn μ (fun k ↦ a k j) (hϰ j) (hδ j) (hτ j) (hδ_min j) (hlam j)
  choose r g n' hprops using hcoord
  refine ⟨r, g, n', fun j ↦ ?_, ?_⟩
  · simpa only [← hq_eq j] using hprops j
  · dsimp only
    obtain ⟨himg_prod, himg_cube, hgen_block⟩ := pi_unitCube_props g
    have hsum_r : ((∑ j : Fin d, r j : ℕ) : ℝ) ≤
        C₁ * ∑ j : Fin d, (|Real.log (q j)| + Real.log (ϰ j / δ j) + 1) := by
      rw [Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ by
        simpa only [← hq_eq j] using (hprops j).2.2.2.2.1
    have hsum_n' : ∑ j : Fin d, (n' j : ℝ) ≤
        C₂ * ∑ j : Fin d, (symmLambda 1 (symmLaw μ) (τ j / ϰ j))⁻¹ *
          (|Real.log (q j)| + Real.log (ϰ j / δ j) + 1) ^ 3 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ by
        simpa only [← hq_eq j, mul_assoc] using (hprops j).2.2.2.2.2.2
    have hcov_all : (n : ℝ) - ∑ j : Fin d, (n' j : ℝ) ≤
        ({k : Fin n | ∀ j : Fin d,
          a k j ∈ closedNhbd (SymmGAP.unitCube (g j)).image (δ j)}.ncard : ℝ) := by
      have hunion := ncard_good_add_sum_bad
        (fun (j : Fin d) (k : Fin n) ↦ a k j ∈ closedNhbd (SymmGAP.unitCube (g j)).image (δ j))
      have hbad_le : ∀ j : Fin d,
          ({k : Fin n | a k j ∉ closedNhbd (SymmGAP.unitCube (g j)).image (δ j)}.ncard : ℝ) ≤
            (n' j : ℝ) := fun j ↦ by
        have hpart := ncard_part_fin
          (fun k : Fin n ↦ a k j ∈ closedNhbd (SymmGAP.unitCube (g j)).image (δ j))
        have hpart_r :
            ({k : Fin n | a k j ∈ closedNhbd (SymmGAP.unitCube (g j)).image (δ j)}.ncard : ℝ) +
              ({k : Fin n | a k j ∉ closedNhbd (SymmGAP.unitCube (g j)).image (δ j)}.ncard : ℝ) =
              (n : ℝ) := by exact_mod_cast hpart
        linarith [(hprops j).2.2.2.2.2.1]
      have hunion_r : (n : ℝ) ≤
          ({k : Fin n | ∀ j : Fin d,
            a k j ∈ closedNhbd (SymmGAP.unitCube (g j)).image (δ j)}.ncard : ℝ) +
            ∑ j : Fin d,
              ({k : Fin n |
                a k j ∉ closedNhbd (SymmGAP.unitCube (g j)).image (δ j)}.ncard : ℝ) := by
        exact_mod_cast hunion
      have hsum_bad := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hbad_le j
      linarith
    exact ⟨himg_prod, himg_cube, hgen_block, hsum_r, hcov_all, hsum_n'⟩

/-- **Theorem 18** (`main.tex:1104-1106`):
sequence formulation of Theorem 17 with $p(\tau_n / \varkappa_n)$ replaced by
$\lambda_1(\tau_n / \varkappa_n) \ge \lambda_0 > 0$. -/
theorem theorem18_sequence_unitCube_inverse_lambda {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
      ∀ {d : ℕ}, 0 < d → ∀ {A B : ℝ}, 0 < A → 0 ≤ B →
        ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ]
          {b ϰ δ τ : ℕ → ℝ}, (∀ n, 0 < b n) → (∀ n, 0 < ϰ n) → (∀ n, 0 < δ n) → (∀ n, 0 < τ n) →
          (∀ n, (b n) ^ (-B) ≤ δ n / ϰ n) → (∀ n, δ n / ϰ n ≤ 1) → (∀ n, δ n ≤ τ n) →
          Tendsto b atTop atTop →
          (∀ n, lam₀ ≤ symmLambda 1 (symmLaw μ) (τ n / ϰ n)) →
          ∀ (a : ∀ n : ℕ, Fin n → Euc d),
          (∀ n (j : Fin d),
            (b n) ^ (-A) ≤ concFunc ((weightedSumLaw μ (a n)).map (fun x : Euc d ↦ x j)) (τ n)) →
          ∃ N₀ : ℕ, ∀ n ≥ N₀,
            ∃ (r : Fin d → ℕ) (g : ∀ j : Fin d, Fin (r j) → ℝ) (n' : ℕ),
              0 < n' ∧
              (∀ j : Fin d, 1 ≤ r j ∧ (SymmGAP.unitCube (g j)).size ≤ 3 ^ (r j)) ∧
              (let P := SymmGAP.pi (fun j : Fin d ↦ SymmGAP.unitCube (g j))
               P.image = {x : Euc d | ∀ j : Fin d, x j ∈ (SymmGAP.unitCube (g j)).image} ∧
               P.image = {x : Euc d | ∃ m : Fin (∑ j : Fin d, r j) → ℤ,
                 (∀ s, m s ∈ ({-1, 0, 1} : Set ℤ)) ∧ ∑ s, m s • P.gen s = x} ∧
               (∀ (s : Fin (∑ j : Fin d, r j)) (j : Fin d),
                 P.gen s j = if h : (finSigmaFinEquiv.symm s).1 = j then
                   g j (h ▸ (finSigmaFinEquiv.symm s).2) else 0) ∧
               ((∑ j : Fin d, r j : ℕ) : ℝ) ≤
                 C₁ * (d : ℝ) * ((A + B) * Real.log (b n) + 1) ∧
               (n : ℝ) - (n' : ℝ) ≤
                 ({k : Fin n | ∀ j : Fin d,
                   a n k j ∈ closedNhbd (SymmGAP.unitCube (g j)).image (δ n)}.ncard : ℝ) ∧
               (n' : ℝ) ≤ C₂ * (d : ℝ) * (symmLambda 1 (symmLaw μ) (τ n / ϰ n))⁻¹ *
                 ((A + B) * Real.log (b n) + 1) ^ 3) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hth17⟩ := theorem17_multivariate_unitCube_inverse_lambda hlam₀
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro d hd A B hA hB μ _ b ϰ δ τ hb_pos hϰ hδ hτ hρ_lb hρ_ub hδτ hb_lim hlam a hq_lb
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hb_lim.eventually_ge_atTop 1)
  refine ⟨max 1 N₁, fun n hn_ge ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_pos ((le_max_left 1 N₁).trans hn_ge)
  have hb1 : 1 ≤ b n := hN₁ n ((le_max_right 1 N₁).trans hn_ge)
  have hδϰ : δ n ≤ ϰ n := (div_le_one (hϰ n)).mp (hρ_ub n)
  have hδ_min : δ n ≤ min (ϰ n) (τ n) := le_min hδϰ (hδτ n)
  obtain ⟨r, g, n'_vec, hcoord, hprod⟩ := hth17 hn_pos μ (a n)
    (fun _ ↦ hϰ n) (fun _ ↦ hδ n) (fun _ ↦ hτ n) (fun _ ↦ hδ_min) (fun _ ↦ hlam n)
  obtain ⟨himg1, himg2, hgen, hR_le, hcov, hsum_n'⟩ := hprod
  let n' : ℕ := ∑ j : Fin d, n'_vec j
  have hn'_pos : 0 < n' := by
    let j₀ : Fin d := ⟨0, hd⟩
    exact lt_of_lt_of_le (hcoord j₀).2.1
      (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (n'_vec j)) (Finset.mem_univ j₀))
  have hlog_ub : ∀ j : Fin d,
      |Real.log (concFunc ((weightedSumLaw μ (a n)).map (fun x : Euc d ↦ x j)) (τ n))| +
        Real.log (ϰ n / δ n) + 1 ≤ (A + B) * Real.log (b n) + 1 := fun j ↦
    (log_poly_regime_bound hA hB (hb_pos n) hb1 (hϰ n) (hδ n) (hρ_lb n) (hq_lb n j)
      (concFunc_le_one _ _)).2
  refine ⟨r, g, n', hn'_pos, fun j ↦ ⟨(hcoord j).1, (hcoord j).2.2.1⟩, ?_⟩
  dsimp only
  refine ⟨himg1, himg2, hgen, ?_, ?_, ?_⟩
  · refine hR_le.trans ?_
    calc C₁ * ∑ j : Fin d,
            (|Real.log (concFunc ((weightedSumLaw μ (a n)).map (fun x : Euc d ↦ x j)) (τ n))| +
              Real.log (ϰ n / δ n) + 1)
        ≤ C₁ * ∑ _j : Fin d, ((A + B) * Real.log (b n) + 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hlog_ub j) (by linarith)
      _ = C₁ * (d : ℝ) * ((A + B) * Real.log (b n) + 1) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  · simpa [n', Nat.cast_sum] using hcov
  · rw [show (n' : ℝ) = ∑ j : Fin d, (n'_vec j : ℝ) by simp [n']]
    refine hsum_n'.trans ?_
    have hlam_pos : 0 < symmLambda 1 (symmLaw μ) (τ n / ϰ n) := hlam₀.trans_le (hlam n)
    have hlam_inv_nn : 0 ≤ (symmLambda 1 (symmLaw μ) (τ n / ϰ n))⁻¹ := inv_nonneg.mpr hlam_pos.le
    calc C₂ * ∑ j : Fin d, (symmLambda 1 (symmLaw μ) (τ n / ϰ n))⁻¹ *
            (|Real.log (concFunc ((weightedSumLaw μ (a n)).map (fun x : Euc d ↦ x j)) (τ n))| +
              Real.log (ϰ n / δ n) + 1) ^ 3
        ≤ C₂ * ∑ _j : Fin d, (symmLambda 1 (symmLaw μ) (τ n / ϰ n))⁻¹ *
            ((A + B) * Real.log (b n) + 1) ^ 3 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by linarith)
          refine mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ ?_ (hlog_ub j) 3) hlam_inv_nn
          have : 0 ≤ Real.log (ϰ n / δ n) := Real.log_nonneg ((one_le_div (hδ n)).mpr hδϰ)
          linarith [abs_nonneg (Real.log
            (concFunc ((weightedSumLaw μ (a n)).map (fun x : Euc d ↦ x j)) (τ n)))]
      _ = C₂ * (d : ℝ) * (symmLambda 1 (symmLaw μ) (τ n / ϰ n))⁻¹ *
            ((A + B) * Real.log (b n) + 1) ^ 3 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Remark 1 (1D, Theorem 16 case)** (`main.tex:1109-1111`):
in Theorem 16, under $\lambda_1(\tau/\varkappa) \ge \lambda_0 > 0$, the inverse factor
$\lambda_1(\tau/\varkappa)^{-1}$ is bounded above by $\lambda_0^{-1}$, so one can replace
$\lambda_1(\tau/\varkappa)$ simply by $1$ up to a constant depending on $\lambda_0$. -/
theorem remark1_unitCube_inverse_const_one {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
      ∀ {n : ℕ}, 0 < n → ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : Fin n → ℝ)
        {ϰ δ τ : ℝ}, 0 < ϰ → 0 < δ → 0 < τ → δ ≤ min ϰ τ →
        lam₀ ≤ symmLambda 1 (symmLaw μ) (τ / ϰ) →
        let q := concFunc (weightedSumLawReal μ a) τ
        ∃ (r : ℕ) (g : Fin r → ℝ) (n' : ℕ),
          1 ≤ r ∧ 0 < n' ∧
          (SymmGAP.unitCube g).size ≤ 3 ^ r ∧
          (r : ℝ) ≤ C₁ * (|Real.log q| + Real.log (ϰ / δ) + 1) ∧
          (n : ℝ) - (n' : ℝ) ≤
            ({k : Fin n | a k ∈ closedNhbd (SymmGAP.unitCube g).image δ}.ncard : ℝ) ∧
          (n' : ℝ) ≤ C₂ * (|Real.log q| + Real.log (ϰ / δ) + 1) ^ 3 := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hth16⟩ := theorem16_unitCube_inverse_lambda hlam₀
  refine ⟨C₁, C₂ * max 1 (lam₀⁻¹), hC₁, one_le_mul_of_one_le_of_one_le hC₂ (le_max_left _ _), ?_⟩
  intro n hn μ _ a ϰ δ τ hϰ hδ hτ hδ_min hlam_ge
  obtain ⟨r, g, n', hr1, hn'1, hsize, _himg, hr_ub, hcov, hn'_ub⟩ :=
    hth16 hn μ a hϰ hδ hτ hδ_min hlam_ge
  have hinv : (symmLambda 1 (symmLaw μ) (τ / ϰ))⁻¹ ≤ max 1 (lam₀⁻¹) :=
    (inv_anti₀ hlam₀ hlam_ge).trans (le_max_right 1 (lam₀⁻¹))
  have hdiv_ge1 : 1 ≤ ϰ / δ := (one_le_div hδ).mpr (le_min_iff.mp hδ_min).1
  have hL_nn : 0 ≤ (|Real.log (concFunc (weightedSumLawReal μ a) τ)| + Real.log (ϰ / δ) + 1) ^ 3 :=
    pow_nonneg (by linarith [abs_nonneg (Real.log (concFunc (weightedSumLawReal μ a) τ)),
      Real.log_nonneg hdiv_ge1]) 3
  refine ⟨r, g, n', hr1, hn'1, hsize, hr_ub, hcov, hn'_ub.trans ?_⟩
  calc C₂ * (symmLambda 1 (symmLaw μ) (τ / ϰ))⁻¹ *
          (|Real.log (concFunc (weightedSumLawReal μ a) τ)| + Real.log (ϰ / δ) + 1) ^ 3
      ≤ C₂ * max 1 (lam₀⁻¹) *
          (|Real.log (concFunc (weightedSumLawReal μ a) τ)| + Real.log (ϰ / δ) + 1) ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by linarith)) hL_nn

/-- **Remark 1 (Multivariate, Theorem 17 case)** (`main.tex:1109-1111`):
in Theorem 17, under $\lambda_1(\tau_j/\varkappa_j) \ge \lambda_0 > 0$, the inverse factors
$\lambda_1(\tau_j/\varkappa_j)^{-1}$ can be replaced by $1$ up to a constant depending on
$\lambda_0$. -/
theorem remark1_multivariate_unitCube_inverse_const_one {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
      ∀ {d n : ℕ}, 0 < n → ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : Fin n → Euc d)
        {ϰ δ τ : Fin d → ℝ}, (∀ j, 0 < ϰ j) → (∀ j, 0 < δ j) → (∀ j, 0 < τ j) →
        (∀ j, δ j ≤ min (ϰ j) (τ j)) →
        (∀ j, lam₀ ≤ symmLambda 1 (symmLaw μ) (τ j / ϰ j)) →
        ∃ (r : Fin d → ℕ) (g : ∀ j : Fin d, Fin (r j) → ℝ) (n' : Fin d → ℕ),
          (∀ j : Fin d,
            1 ≤ r j ∧ 0 < n' j ∧
            (SymmGAP.unitCube (g j)).size ≤ 3 ^ (r j) ∧
            (SymmGAP.unitCube (g j)).image =
              {x : ℝ | ∃ m : Fin (r j) → ℤ,
                (∀ k, m k ∈ ({-1, 0, 1} : Set ℤ)) ∧ ∑ k, (m k : ℝ) * g j k = x} ∧
            (r j : ℝ) ≤
              C₁ * (|Real.log (concFunc ((weightedSumLaw μ a).map (fun x : Euc d ↦ x j)) (τ j))| +
                Real.log (ϰ j / δ j) + 1) ∧
            (n : ℝ) - (n' j : ℝ) ≤
              ({k : Fin n | a k j ∈ closedNhbd (SymmGAP.unitCube (g j)).image (δ j)}.ncard : ℝ) ∧
            (n' j : ℝ) ≤
              C₂ * (|Real.log (concFunc ((weightedSumLaw μ a).map (fun x : Euc d ↦ x j)) (τ j))| +
                Real.log (ϰ j / δ j) + 1) ^ 3) ∧
          ((SymmGAP.pi (fun j : Fin d ↦ SymmGAP.unitCube (g j))).image =
              {x : Euc d | ∀ j : Fin d, x j ∈ (SymmGAP.unitCube (g j)).image} ∧
           (SymmGAP.pi (fun j : Fin d ↦ SymmGAP.unitCube (g j))).image =
              {x : Euc d | ∃ m : Fin (∑ j : Fin d, r j) → ℤ,
                (∀ s, m s ∈ ({-1, 0, 1} : Set ℤ)) ∧
                  ∑ s, m s • (SymmGAP.pi (fun j : Fin d ↦ SymmGAP.unitCube (g j))).gen s = x} ∧
           (∀ (s : Fin (∑ j : Fin d, r j)) (j : Fin d),
             (SymmGAP.pi (fun j : Fin d ↦ SymmGAP.unitCube (g j))).gen s j =
               if h : (finSigmaFinEquiv.symm s).1 = j then
                 g j (h ▸ (finSigmaFinEquiv.symm s).2) else 0) ∧
           ((∑ j : Fin d, r j : ℕ) : ℝ) ≤
             C₁ * ∑ j : Fin d,
               (|Real.log (concFunc ((weightedSumLaw μ a).map (fun x : Euc d ↦ x j)) (τ j))| +
                 Real.log (ϰ j / δ j) + 1) ∧
           (n : ℝ) - ∑ j : Fin d, (n' j : ℝ) ≤
             ({k : Fin n | ∀ j : Fin d,
               a k j ∈ closedNhbd (SymmGAP.unitCube (g j)).image (δ j)}.ncard : ℝ) ∧
           ∑ j : Fin d, (n' j : ℝ) ≤
             C₂ * ∑ j : Fin d,
               (|Real.log (concFunc ((weightedSumLaw μ a).map (fun x : Euc d ↦ x j)) (τ j))| +
                 Real.log (ϰ j / δ j) + 1) ^ 3) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hth17⟩ := theorem17_multivariate_unitCube_inverse_lambda hlam₀
  refine ⟨C₁, C₂ * max 1 (lam₀⁻¹), hC₁, one_le_mul_of_one_le_of_one_le hC₂ (le_max_left _ _), ?_⟩
  intro d n hn μ _ a ϰ δ τ hϰ hδ hτ hδ_min hlam_ge
  obtain ⟨r, g, n', hcoord, hprod⟩ := hth17 hn μ a hϰ hδ hτ hδ_min hlam_ge
  have hinv : ∀ j : Fin d, (symmLambda 1 (symmLaw μ) (τ j / ϰ j))⁻¹ ≤ max 1 (lam₀⁻¹) :=
    fun j ↦ (inv_anti₀ hlam₀ (hlam_ge j)).trans (le_max_right 1 (lam₀⁻¹))
  have hL_nn : ∀ j : Fin d,
      0 ≤ (|Real.log (concFunc ((weightedSumLaw μ a).map (fun x : Euc d ↦ x j)) (τ j))| +
        Real.log (ϰ j / δ j) + 1) ^ 3 := fun j ↦ by
    have hdiv_ge1 : 1 ≤ ϰ j / δ j := (one_le_div (hδ j)).mpr (le_min_iff.mp (hδ_min j)).1
    exact pow_nonneg (by
      linarith [abs_nonneg (Real.log (concFunc ((weightedSumLaw μ a).map (fun x : Euc d ↦ x j))
        (τ j))), Real.log_nonneg hdiv_ge1]) 3
  refine ⟨r, g, n', fun j ↦ ?_, ?_⟩
  · obtain ⟨hrj, hn'j, hsize, himg, hr_ub, hcov, hn'_ub⟩ := hcoord j
    refine ⟨hrj, hn'j, hsize, himg, hr_ub, hcov, hn'_ub.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hinv j) (by linarith))
      (hL_nn j)
  · obtain ⟨himg1, himg2, hgen, hR_ub, hcov_all, hsum_ub⟩ := hprod
    refine ⟨himg1, himg2, hgen, hR_ub, hcov_all, hsum_ub.trans ?_⟩
    have hstep1 :
        C₂ * ∑ j : Fin d, (symmLambda 1 (symmLaw μ) (τ j / ϰ j))⁻¹ *
            (|Real.log (concFunc ((weightedSumLaw μ a).map (fun x : Euc d ↦ x j)) (τ j))| +
              Real.log (ϰ j / δ j) + 1) ^ 3 ≤
          C₂ * ∑ j : Fin d, max 1 (lam₀⁻¹) *
            (|Real.log (concFunc ((weightedSumLaw μ a).map (fun x : Euc d ↦ x j)) (τ j))| +
              Real.log (ϰ j / δ j) + 1) ^ 3 :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hinv j) (hL_nn j))
        (by linarith)
    have hstep2 :
        C₂ * ∑ j : Fin d, max 1 (lam₀⁻¹) *
            (|Real.log (concFunc ((weightedSumLaw μ a).map (fun x : Euc d ↦ x j)) (τ j))| +
              Real.log (ϰ j / δ j) + 1) ^ 3 =
          C₂ * max 1 (lam₀⁻¹) * ∑ j : Fin d,
            (|Real.log (concFunc ((weightedSumLaw μ a).map (fun x : Euc d ↦ x j)) (τ j))| +
              Real.log (ϰ j / δ j) + 1) ^ 3 := by
      rw [← Finset.mul_sum]; ring
    exact hstep2 ▸ hstep1

/-- **Remark 1 (Sequence, Theorem 18 case)** (`main.tex:1109-1111`):
in Theorem 18, under $\lambda_1(\tau_n/\varkappa_n) \ge \lambda_0 > 0$, the inverse factor
$\lambda_1(\tau_n/\varkappa_n)^{-1}$ can be replaced by $1$ up to a constant depending on
$\lambda_0$. -/
theorem remark1_sequence_unitCube_inverse_const_one {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
      ∀ {d : ℕ}, 0 < d → ∀ {A B : ℝ}, 0 < A → 0 ≤ B →
        ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ]
          {b ϰ δ τ : ℕ → ℝ}, (∀ n, 0 < b n) → (∀ n, 0 < ϰ n) → (∀ n, 0 < δ n) → (∀ n, 0 < τ n) →
          (∀ n, (b n) ^ (-B) ≤ δ n / ϰ n) → (∀ n, δ n / ϰ n ≤ 1) → (∀ n, δ n ≤ τ n) →
          Tendsto b atTop atTop →
          (∀ n, lam₀ ≤ symmLambda 1 (symmLaw μ) (τ n / ϰ n)) →
          ∀ (a : ∀ n : ℕ, Fin n → Euc d),
          (∀ n (j : Fin d),
            (b n) ^ (-A) ≤ concFunc ((weightedSumLaw μ (a n)).map (fun x : Euc d ↦ x j)) (τ n)) →
          ∃ N₀ : ℕ, ∀ n ≥ N₀,
            ∃ (r : Fin d → ℕ) (g : ∀ j : Fin d, Fin (r j) → ℝ) (n' : ℕ),
              0 < n' ∧
              (∀ j : Fin d, 1 ≤ r j ∧ (SymmGAP.unitCube (g j)).size ≤ 3 ^ (r j)) ∧
              ((SymmGAP.pi (fun j : Fin d ↦ SymmGAP.unitCube (g j))).image =
                  {x : Euc d | ∀ j : Fin d, x j ∈ (SymmGAP.unitCube (g j)).image} ∧
               (SymmGAP.pi (fun j : Fin d ↦ SymmGAP.unitCube (g j))).image =
                  {x : Euc d | ∃ m : Fin (∑ j : Fin d, r j) → ℤ,
                    (∀ s, m s ∈ ({-1, 0, 1} : Set ℤ)) ∧
                      ∑ s, m s • (SymmGAP.pi (fun j : Fin d ↦ SymmGAP.unitCube (g j))).gen s = x} ∧
               (∀ (s : Fin (∑ j : Fin d, r j)) (j : Fin d),
                 (SymmGAP.pi (fun j : Fin d ↦ SymmGAP.unitCube (g j))).gen s j =
                   if h : (finSigmaFinEquiv.symm s).1 = j then
                     g j (h ▸ (finSigmaFinEquiv.symm s).2) else 0) ∧
               ((∑ j : Fin d, r j : ℕ) : ℝ) ≤
                 C₁ * (d : ℝ) * ((A + B) * Real.log (b n) + 1) ∧
               (n : ℝ) - (n' : ℝ) ≤
                 ({k : Fin n | ∀ j : Fin d,
                   a n k j ∈ closedNhbd (SymmGAP.unitCube (g j)).image (δ n)}.ncard : ℝ) ∧
               (n' : ℝ) ≤ C₂ * (d : ℝ) * ((A + B) * Real.log (b n) + 1) ^ 3) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hth18⟩ := theorem18_sequence_unitCube_inverse_lambda hlam₀
  refine ⟨C₁, C₂ * max 1 (lam₀⁻¹), hC₁, one_le_mul_of_one_le_of_one_le hC₂ (le_max_left _ _), ?_⟩
  intro d hd A B hA hB μ _ b ϰ δ τ hb_pos hϰ hδ hτ hρ_lb hρ_ub hδτ hb_lim hlam a hq_lb
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hb_lim.eventually_ge_atTop 1)
  obtain ⟨N₀, hN₀⟩ :=
    hth18 hd hA hB μ hb_pos hϰ hδ hτ hρ_lb hρ_ub hδτ hb_lim hlam a hq_lb
  refine ⟨max N₀ N₁, fun n hn_ge ↦ ?_⟩
  have hb1 : 1 ≤ b n := hN₁ n ((le_max_right N₀ N₁).trans hn_ge)
  obtain ⟨r, g, n', hn'_pos, hcoord, himg1, himg2, hgen, hR_ub, hcov, hn'_ub⟩ :=
    hN₀ n ((le_max_left N₀ N₁).trans hn_ge)
  have hinv : (symmLambda 1 (symmLaw μ) (τ n / ϰ n))⁻¹ ≤ max 1 (lam₀⁻¹) :=
    (inv_anti₀ hlam₀ (hlam n)).trans (le_max_right 1 (lam₀⁻¹))
  have hL_nn : 0 ≤ ((A + B) * Real.log (b n) + 1) ^ 3 :=
    pow_nonneg (by
      have := mul_nonneg (by linarith : 0 ≤ A + B) (Real.log_nonneg hb1)
      linarith) 3
  refine ⟨r, g, n', hn'_pos, hcoord, himg1, himg2, hgen, hR_ub, hcov, hn'_ub.trans ?_⟩
  calc C₂ * (d : ℝ) * (symmLambda 1 (symmLaw μ) (τ n / ϰ n))⁻¹ *
          ((A + B) * Real.log (b n) + 1) ^ 3
      ≤ C₂ * (d : ℝ) * max 1 (lam₀⁻¹) * ((A + B) * Real.log (b n) + 1) ^ 3 := by
        refine mul_le_mul_of_nonneg_right ?_ hL_nn
        exact mul_le_mul_of_nonneg_left hinv (mul_nonneg (by linarith) (Nat.cast_nonneg d))
    _ = C₂ * max 1 (lam₀⁻¹) * (d : ℝ) * ((A + B) * Real.log (b n) + 1) ^ 3 := by ring

end Papers.arxiv_2304_02268
