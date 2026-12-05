module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai-Silviu Lazorec, "Some density results
   involving the average order of a finite group", arXiv:2303.04886,
   https://arxiv.org/abs/2303.04886, DOI: https://doi.org/10.1080/00927872.2023.2189962.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04886.PrelimLemmas

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
# Abelian Average-Order Ratio Density and Counterexamples (`arXiv:2303.04886`)

Formalizes the elementary abelian ratio calculations, the repaired density claims (Claims 2.5
and 2.6 at $m = 2$), the complete counterexample for Claims 2.5 and 2.6 at all $m \ge 3$,
the sequence extraction powering Claim 2.7, Corollary 2.2 (with its intermediate-class remark),
and Corollary 2.4 of Mihai-Silviu Lazorec, *Some density results involving the average order of
a finite group* (`arXiv:2303.04886`).

## Main declarations

* `Papers.arxiv_2303_04886.elemAbelian_single_ratio`,
  `Papers.arxiv_2303_04886.one_lt_elemAbelian_single_ratio`,
  `Papers.arxiv_2303_04886.elemAbelianRatioSet_subset_Ici_one`: exact formula and lower
  bounds for elementary abelian $p$-group ratios $o(C_p^m) / o(C_p^{m-1})$.
* `Papers.arxiv_2303_04886.claim_2_6_two`,
  `Papers.arxiv_2303_04886.claim_2_6_two_dense`,
  `Papers.arxiv_2303_04886.exists_seq_elemAbelianRatio_two_tendsto`,
  `Papers.arxiv_2303_04886.claim_2_5_two`,
  `Papers.arxiv_2303_04886.claim_2_5_two_dense`: repaired Claims 2.5 and 2.6 at $m = 2$,
  together with the approximating prime-product sequence for Claim 2.7.
* `Papers.arxiv_2303_04886.elemAbelianRatioSet_subset_Iic_eight`,
  `Papers.arxiv_2303_04886.claim_2_6_not_dense_of_three_le`,
  `Papers.arxiv_2303_04886.claim_2_5_not_dense_of_three_le`,
  `Papers.arxiv_2303_04886.claim_2_5_three_not_dense`: refutation of Claims 2.5 and 2.6
  for all $m \ge 3$ (all ratios are bounded above by $e^2 < 8$).
* `Papers.arxiv_2303_04886.corollary_2_2`, `Papers.arxiv_2303_04886.corollary_2_2_dense`,
  `Papers.arxiv_2303_04886.corollary_2_2_intermediate_class`: density of $O_{\mathcal{A}}$ in
  $[1, \infty)$ and intermediate-class generalization.
* `Papers.arxiv_2303_04886.corollary_2_4`, `Papers.arxiv_2303_04886.corollary_2_4_dense`:
  density of reciprocal ratios $\{ o(H)/o(G) \mid G \in \mathcal{A},\; H \le G \}$ in $[0, 1]$.

## Source correspondence

* Section 2 (`main.tex:103-112`): `corollary_2_2`,
  `corollary_2_2_dense`, `corollary_2_2_intermediate_class`.
* Section 2 (`main.tex:128-141`): `corollary_2_4`,
  `corollary_2_4_dense`.
* Section 2 (`main.tex:147-181`): `elemAbelian_single_ratio`,
  `claim_2_5_two`, `claim_2_6_two`, `exists_seq_elemAbelianRatio_two_tendsto`, and the $m \ge 3$
  counterexamples (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2303_04886

open Filter Topology
open scoped Finset

universe u

/-! ### Elementary Abelian Single-Prime Ratio Formula -/

section SinglePrimeRatio

/-- Exact average-order ratio for elementary abelian $p$-groups ($m \ge 1$, $p$ prime):
$o(C_p^m) / o(C_p^{m-1}) = (p^{m+1} - p + 1) / (p^{m+1} - p^2 + p)$. -/
theorem elemAbelian_single_ratio {m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime) :
    (Monoid.averageOrder (Fin m → Multiplicative (ZMod p)) : ℝ) /
        (Monoid.averageOrder (Fin (m - 1) → Multiplicative (ZMod p)) : ℝ) =
      ((p : ℝ) ^ (m + 1) - (p : ℝ) + 1) /
        ((p : ℝ) ^ (m + 1) - (p : ℝ) ^ 2 + (p : ℝ)) := by
  rw [Monoid.averageOrder_pi_zmod_prime hp m, Monoid.averageOrder_pi_zmod_prime hp (m - 1)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
  rw [hsub]
  push_cast
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hpow_ge : (p : ℝ) ≤ (p : ℝ) ^ (k + 1) := by
    calc
      (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ (k + 1) := pow_le_pow_right₀ hp1.le (by omega)
  have hden₁ : (p : ℝ) ^ (k + 1) - (p : ℝ) + 1 ≠ 0 := by linarith
  have hden₂ : (p : ℝ) ^ (k + 1 + 1) - (p : ℝ) ^ 2 + (p : ℝ) ≠ 0 := by
    have hfac :
        (p : ℝ) ^ (k + 1 + 1) - (p : ℝ) ^ 2 + (p : ℝ) =
          (p : ℝ) * ((p : ℝ) ^ (k + 1) - (p : ℝ) + 1) := by ring
    rw [hfac]
    exact mul_ne_zero hp0 hden₁
  have hpow_k : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k hp0
  have hpow_k1 : (p : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hp0
  field_simp [hden₁, hden₂, hpow_k, hpow_k1]
  ring

private lemma elemAbelian_single_ratio_sub_one {m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime) :
    (Monoid.averageOrder (Fin m → Multiplicative (ZMod p)) : ℝ) /
        (Monoid.averageOrder (Fin (m - 1) → Multiplicative (ZMod p)) : ℝ) - 1 =
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) ^ m - (p : ℝ) + 1)) := by
  rw [elemAbelian_single_ratio hm hp]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_ge : (p : ℝ) ≤ (p : ℝ) ^ m := by
    calc
      (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ m := pow_le_pow_right₀ hp1.le hm
  have hden₁ : (p : ℝ) ^ m - (p : ℝ) + 1 ≠ 0 := by linarith
  have hden₂ : (p : ℝ) ^ (m + 1) - (p : ℝ) ^ 2 + (p : ℝ) =
      (p : ℝ) * ((p : ℝ) ^ m - (p : ℝ) + 1) := by
    rw [pow_succ']
    ring
  rw [hden₂]
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  field_simp [hp0, hden₁]
  rw [pow_succ']
  ring

/-- For every integer $m \ge 2$ and prime $p$, $o(C_p^m) / o(C_p^{m-1}) > 1$. -/
theorem one_lt_elemAbelian_single_ratio {m p : ℕ} (hm : 2 ≤ m) (hp : p.Prime) :
    (1 : ℝ) <
      (Monoid.averageOrder (Fin m → Multiplicative (ZMod p)) : ℝ) /
        (Monoid.averageOrder (Fin (m - 1) → Multiplicative (ZMod p)) : ℝ) := by
  have hm1 : 1 ≤ m := by omega
  have hdiff := elemAbelian_single_ratio_sub_one hm1 hp
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_ge : (p : ℝ) ≤ (p : ℝ) ^ m := by
    calc
      (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ m := pow_le_pow_right₀ hp1.le hm1
  have hpos :
      0 < ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) ^ m - (p : ℝ) + 1)) := by
    have hnum : 0 < ((p : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hden : 0 < (p : ℝ) * ((p : ℝ) ^ m - (p : ℝ) + 1) := by
      have hp0 : 0 < (p : ℝ) := by linarith
      have hmid : 0 < (p : ℝ) ^ m - (p : ℝ) + 1 := by linarith
      exact mul_pos hp0 hmid
    exact div_pos hnum hden
  linarith

/-- For every $m \ge 1$ and finite $J \subset \mathbb{N}$, `elemAbelianRatioSet m J` is
contained in `avgOrderRatioSet.{u} FiniteAbelianClass`. -/
theorem elemAbelianRatioSet_subset_avgOrderRatioSet {m : ℕ} (hm : 1 ≤ m) (J : Finset ℕ) :
    elemAbelianRatioSet m J ⊆ avgOrderRatioSet.{u} FiniteAbelianClass := by
  rintro r hr
  rw [elemAbelianRatioSet_def] at hr
  rcases hr with ⟨I, _, rfl⟩
  exact elemAbelianPrimeProdRatio_mem_avgOrderRatioSet hm

/-- For every $m \ge 1$ and finite $J \subset \mathbb{N}$,
`elemAbelianRatioSet m J ⊆ Set.Ici (1 : ℝ)`. -/
theorem elemAbelianRatioSet_subset_Ici_one {m : ℕ} (hm : 1 ≤ m) (J : Finset ℕ) :
    elemAbelianRatioSet m J ⊆ Set.Ici (1 : ℝ) :=
  (elemAbelianRatioSet_subset_avgOrderRatioSet.{0} hm J).trans
    avgOrderRatioSet_abelian_subset_Ici_one

end SinglePrimeRatio

/-! ### Repaired Claims 2.5 and 2.6 at `m = 2` -/

section RepairedTwo

private noncomputable def singleRatio (m n : ℕ) : ℝ :=
  (Monoid.averageOrder (Fin m → Multiplicative (ZMod (nthPrime n))) : ℝ) /
    (Monoid.averageOrder (Fin (m - 1) → Multiplicative (ZMod (nthPrime n))) : ℝ)

private noncomputable def logRatio (m n : ℕ) : ℝ :=
  Real.log (singleRatio m n)

private lemma one_lt_singleRatio {m : ℕ} (hm : 2 ≤ m) (n : ℕ) : 1 < singleRatio m n :=
  one_lt_elemAbelian_single_ratio hm (nthPrime_prime n)

private lemma logRatio_pos {m : ℕ} (hm : 2 ≤ m) (n : ℕ) : 0 < logRatio m n :=
  Real.log_pos (one_lt_singleRatio hm n)

private lemma tendsto_nthPrime_atTop :
    Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact_mod_cast Nat.le_trans (Nat.le_succ n) (add_one_le_nthPrime hn)

private lemma tendsto_inv_nthPrime :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / (nthPrime n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_nthPrime_atTop

private lemma two_ratio_sub_one_mul_prime (n : ℕ) :
    (nthPrime n : ℝ) * (singleRatio 2 n - 1) =
      (1 - 1 / (nthPrime n : ℝ)) ^ 2 /
        (1 - 1 / (nthPrime n : ℝ) + (1 / (nthPrime n : ℝ)) ^ 2) := by
  have hp := nthPrime_prime n
  have hsub := elemAbelian_single_ratio_sub_one (m := 2) (by omega) hp
  change singleRatio 2 n - 1 = _ at hsub
  have hp0 : (nthPrime n : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [hsub]
  field_simp [hp0]

private lemma tendsto_prime_mul_two_sub_one :
    Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) * (singleRatio 2 n - 1)) atTop (𝓝 1) := by
  simp_rw [two_ratio_sub_one_mul_prime]
  have hnum : Tendsto (fun n : ℕ ↦ (1 - 1 / (nthPrime n : ℝ)) ^ 2) atTop (𝓝 ((1 - 0) ^ 2)) :=
    (tendsto_const_nhds.sub tendsto_inv_nthPrime).pow 2
  have hden :
      Tendsto (fun n : ℕ ↦ 1 - 1 / (nthPrime n : ℝ) + (1 / (nthPrime n : ℝ)) ^ 2)
        atTop (𝓝 (1 - 0 + 0 ^ 2)) :=
    (tendsto_const_nhds.sub tendsto_inv_nthPrime).add (tendsto_inv_nthPrime.pow 2)
  have hdiv :
      Tendsto
          (fun n : ℕ ↦
            (1 - 1 / (nthPrime n : ℝ)) ^ 2 /
              (1 - 1 / (nthPrime n : ℝ) + (1 / (nthPrime n : ℝ)) ^ 2))
          atTop (𝓝 (((1 - 0 : ℝ) ^ 2) / (1 - 0 + 0 ^ 2))) :=
    hnum.div hden (by norm_num)
  rw [show (((1 - 0 : ℝ) ^ 2) / (1 - 0 + 0 ^ 2)) = 1 by norm_num] at hdiv
  exact hdiv

private lemma tendsto_two_sub_one :
    Tendsto (fun n : ℕ ↦ singleRatio 2 n - 1) atTop (𝓝 0) := by
  have hprod :
      Tendsto (fun n : ℕ ↦ ((nthPrime n : ℝ) * (singleRatio 2 n - 1)) *
          (1 / (nthPrime n : ℝ))) atTop (𝓝 (1 * 0)) :=
    tendsto_prime_mul_two_sub_one.mul tendsto_inv_nthPrime
  have heq :
      (fun n : ℕ ↦ ((nthPrime n : ℝ) * (singleRatio 2 n - 1)) * (1 / (nthPrime n : ℝ))) =
        (fun n : ℕ ↦ singleRatio 2 n - 1) := by
    ext n
    have hp0 : (nthPrime n : ℝ) ≠ 0 := by exact_mod_cast (nthPrime_prime n).ne_zero
    field_simp [hp0]
  rw [heq, mul_zero] at hprod
  exact hprod

private lemma tendsto_logRatio_two :
    Tendsto (logRatio 2) atTop (𝓝 0) := by
  have hratio : Tendsto (singleRatio 2) atTop (𝓝 1) := by
    have h := tendsto_two_sub_one.add (tendsto_const_nhds (x := (1 : ℝ)))
    have h1 : (fun n : ℕ ↦ (singleRatio 2 n - 1) + 1) = singleRatio 2 := by
      ext n; ring
    rw [h1, zero_add] at h
    exact h
  have hlog : Tendsto (fun n ↦ Real.log (singleRatio 2 n)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    rw [Function.comp_def, Real.log_one] at h
    exact h
  exact hlog

private lemma tendsto_log_one_add_div_two :
    Tendsto (fun n : ℕ ↦ Real.log (1 + (singleRatio 2 n - 1)) / (singleRatio 2 n - 1))
      atTop (𝓝 1) := by
  have ht_pos : ∀ n : ℕ, 0 < singleRatio 2 n - 1 := fun n ↦
    sub_pos.mpr (one_lt_singleRatio (by omega) n)
  have hlo : ∀ n : ℕ,
      2 / ((singleRatio 2 n - 1) + 2) ≤
        Real.log (1 + (singleRatio 2 n - 1)) / (singleRatio 2 n - 1) := fun n ↦ by
    have hlt := Real.lt_log_one_add_of_pos (ht_pos n)
    have hdiv := div_le_div_of_nonneg_right hlt.le (ht_pos n).le
    have heq : 2 * (singleRatio 2 n - 1) / (singleRatio 2 n - 1 + 2) / (singleRatio 2 n - 1) =
        2 / (singleRatio 2 n - 1 + 2) := by
      have ht0 : singleRatio 2 n - 1 ≠ 0 := (ht_pos n).ne'
      field_simp [ht0]
    rwa [heq] at hdiv
  have hhi : ∀ n : ℕ,
      Real.log (1 + (singleRatio 2 n - 1)) / (singleRatio 2 n - 1) ≤ 1 := fun n ↦ by
    have hle : Real.log (1 + (singleRatio 2 n - 1)) ≤ (1 + (singleRatio 2 n - 1)) - 1 :=
      Real.log_le_sub_one_of_pos (by linarith [ht_pos n])
    have hle' : Real.log (1 + (singleRatio 2 n - 1)) ≤ singleRatio 2 n - 1 := by linarith
    exact (div_le_one (ht_pos n)).mpr hle'
  have hlo_lim : Tendsto (fun n : ℕ ↦ 2 / ((singleRatio 2 n - 1) + 2)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).div
      (tendsto_two_sub_one.add (tendsto_const_nhds (x := (2 : ℝ)))) (by norm_num)
    rw [show (2 : ℝ) / (0 + 2) = 1 by norm_num] at h
    exact h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim tendsto_const_nhds hlo hhi

private lemma tendsto_prime_mul_logRatio_two :
    Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) * logRatio 2 n) atTop (𝓝 1) := by
  have hprod := tendsto_prime_mul_two_sub_one.mul tendsto_log_one_add_div_two
  have heq :
      (fun n : ℕ ↦
          ((nthPrime n : ℝ) * (singleRatio 2 n - 1)) *
            (Real.log (1 + (singleRatio 2 n - 1)) / (singleRatio 2 n - 1))) =
        (fun n : ℕ ↦ (nthPrime n : ℝ) * logRatio 2 n) := by
    ext n
    have ht0 : singleRatio 2 n - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_singleRatio (by omega) n).ne'
    have hlog : Real.log (1 + (singleRatio 2 n - 1)) = logRatio 2 n := by
      simp [logRatio]
    rw [hlog]
    field_simp [ht0]
  rw [heq, mul_one] at hprod
  exact hprod

private lemma not_summable_logRatio_two :
    ¬ Summable (fun n : ℕ ↦ if 1 ≤ n then logRatio 2 n else 0) := by
  let y : ℕ → ℝ := fun n ↦ (1 : ℝ) / (nthPrime n : ℝ)
  have hx_pos : ∀ n, 1 ≤ n → 0 < logRatio 2 n := fun n _ ↦ logRatio_pos (by omega) n
  have hy_pos : ∀ n, 1 ≤ n → 0 < y n := fun n _ ↦ by
    have hp0 : (0 : ℝ) < (nthPrime n : ℝ) := by exact_mod_cast (nthPrime_prime n).pos
    exact one_div_pos.mpr hp0
  have hdiv : Tendsto (fun n ↦ logRatio 2 n / y n) atTop (𝓝 1) := by
    have heq : (fun n ↦ logRatio 2 n / y n) = (fun n ↦ (nthPrime n : ℝ) * logRatio 2 n) := by
      ext n
      dsimp only [y]
      rw [one_div, div_inv_eq_mul, mul_comm]
    rw [heq]
    exact tendsto_prime_mul_logRatio_two
  exact (lemma_2_3_iii hx_pos hy_pos one_pos hdiv).not.mpr lemma_2_3_ii

private lemma exp_image_Ici_zero :
    Real.exp '' Set.Ici (0 : ℝ) = Set.Ici (1 : ℝ) := by
  ext y
  simp only [Set.mem_image, Set.mem_Ici]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact Real.one_le_exp hx
  · intro hy
    refine ⟨Real.log y, Real.log_nonneg hy, Real.exp_log (lt_of_lt_of_le zero_lt_one hy)⟩

private lemma exp_sum_logRatio {m : ℕ} (hm : 2 ≤ m) {I : Finset ℕ} (hI : ∀ n ∈ I, 1 ≤ n) :
    Real.exp (∑ n ∈ I, logRatio m n) = elemAbelianPrimeProdRatio m I := by
  rw [Real.exp_sum, elemAbelianPrimeProdRatio_eq_prod m hI]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  have hpos : 0 < singleRatio m n := lt_trans zero_lt_one (one_lt_singleRatio hm n)
  exact Real.exp_log hpos

/-- Claim 2.6 repaired at $m = 2$ (`main.tex:176-178`): for every finite subset
$J \subset \mathbb{N}$, the closure of `elemAbelianRatioSet 2 J` in $\mathbb{R}$ is
$[1, \infty)$. -/
theorem claim_2_6_two (J : Finset ℕ) :
    closure (elemAbelianRatioSet 2 J) = Set.Ici (1 : ℝ) := by
  refine Set.Subset.antisymm
    (closure_minimal (elemAbelianRatioSet_subset_Ici_one (by omega) J) isClosed_Ici) ?_
  let N := J.sup id + 1
  have hN : 1 ≤ N := by omega
  have htail := lemma_2_1_tail (fun n _ ↦ logRatio_pos (by omega) n)
    tendsto_logRatio_two not_summable_logRatio_two hN
  let S : Set ℝ :=
    { s : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧ (∀ n ∈ I, N ≤ n) ∧ ∑ n ∈ I, logRatio 2 n = s }
  have hcl : closure S = closure (Set.Ici (0 : ℝ)) := by
    rw [htail, isClosed_Ici.closure_eq]
  have himg := lemma_2_3_iv Real.continuous_exp hcl
  rw [exp_image_Ici_zero, isClosed_Ici.closure_eq] at himg
  rw [← himg]
  refine closure_mono ?_
  rintro _ ⟨s, ⟨I, _, hIN, rfl⟩, rfl⟩
  have hI1 : ∀ n ∈ I, 1 ≤ n := fun n hn ↦ le_trans hN (hIN n hn)
  have hIJ : ∀ n ∈ I, 1 ≤ n ∧ n ∉ J := fun n hn ↦ by
    refine ⟨hI1 n hn, fun hnJ ↦ ?_⟩
    have hle : n ≤ J.sup id := Finset.le_sup (f := id) hnJ
    have hge : N ≤ n := hIN n hn
    omega
  rw [elemAbelianRatioSet_def]
  exact ⟨I, hIJ, exp_sum_logRatio (m := 2) (by omega) hI1⟩

/-- Subspace density formulation of `claim_2_6_two` in $[1, \infty)$. -/
theorem claim_2_6_two_dense (J : Finset ℕ) :
    Dense ((↑) ⁻¹' elemAbelianRatioSet 2 J : Set (Set.Ici (1 : ℝ))) :=
  (closure_eq_iff_dense_subtype (elemAbelianRatioSet_subset_Ici_one (by omega) J)
    isClosed_Ici).mp (claim_2_6_two J)

/-- Sequence formulation of `claim_2_6_two`: for every finite $J \subset \mathbb{N}$ and $a \ge 1$,
there exists a sequence of finite sets $I_k \subset \mathbb{N}^* \setminus J$ such that
`elemAbelianPrimeProdRatio 2 (Iseq k) → a` (used in Claim 2.7). -/
theorem exists_seq_elemAbelianRatio_two_tendsto (J : Finset ℕ) {a : ℝ} (ha : 1 ≤ a) :
    ∃ Iseq : ℕ → Finset ℕ,
      (∀ k n, n ∈ Iseq k → 1 ≤ n ∧ n ∉ J) ∧
        Tendsto (fun k ↦ elemAbelianPrimeProdRatio 2 (Iseq k)) atTop (𝓝 a) := by
  have ha_cl : a ∈ closure (elemAbelianRatioSet 2 J) := (claim_2_6_two J).symm ▸ ha
  have hchoice : ∀ k : ℕ, ∃ I : Finset ℕ,
      (∀ n ∈ I, 1 ≤ n ∧ n ∉ J) ∧
        dist (elemAbelianPrimeProdRatio 2 I) a < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨r, hr, hdist⟩ :=
      Metric.mem_closure_iff.mp ha_cl (1 / ((k : ℝ) + 1)) (by positivity)
    rw [elemAbelianRatioSet_def] at hr
    rcases hr with ⟨I, hI, rfl⟩
    exact ⟨I, hI, dist_comm a (elemAbelianPrimeProdRatio 2 I) ▸ hdist⟩
  choose Iseq hI_mem hI_dist using hchoice
  refine ⟨Iseq, hI_mem, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun k hk ↦ lt_trans (hI_dist k) ?_⟩
  have hk1 : (K : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
  exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hk1) hK

/-- Claim 2.5 repaired at $m = 2$ (`main.tex:147-149`): the closure of `elemAbelianRatioSet 2 ∅`
in $\mathbb{R}$ is $[1, \infty)$. -/
theorem claim_2_5_two :
    closure (elemAbelianRatioSet 2 ∅) = Set.Ici (1 : ℝ) :=
  claim_2_6_two ∅

/-- Subspace density formulation of `claim_2_5_two` in $[1, \infty)$. -/
theorem claim_2_5_two_dense :
    Dense ((↑) ⁻¹' elemAbelianRatioSet 2 ∅ : Set (Set.Ici (1 : ℝ))) :=
  claim_2_6_two_dense ∅

end RepairedTwo

/-! ### Counterexample for Claims 2.5 and 2.6 when `m ≥ 3` -/

section ErrataThreeLe

private lemma log_single_ratio_lt_two_div_sq {m p : ℕ} (hm : 3 ≤ m) (hp : p.Prime) :
    Real.log
        ((Monoid.averageOrder (Fin m → Multiplicative (ZMod p)) : ℝ) /
          (Monoid.averageOrder (Fin (m - 1) → Multiplicative (ZMod p)) : ℝ)) <
      2 / (p : ℝ) ^ 2 := by
  have hm2 : 2 ≤ m := by omega
  have hgt1 := one_lt_elemAbelian_single_ratio hm2 hp
  have hlog_le := Real.log_le_sub_one_of_pos (lt_trans zero_lt_one hgt1)
  rw [elemAbelian_single_ratio_sub_one (by omega) hp] at hlog_le
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hpow_ge_p : (p : ℝ) ≤ (p : ℝ) ^ m := by
    calc
      (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ m := pow_le_pow_right₀ (by linarith) (by omega)
  have hpow_ge_sq : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ m :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hden_pos : 0 < (p : ℝ) * ((p : ℝ) ^ m - (p : ℝ) + 1) := by
    have hmid : 0 < (p : ℝ) ^ m - (p : ℝ) + 1 := by linarith
    exact mul_pos hp0 hmid
  have hpm_lt : (p : ℝ) ^ m < 2 * ((p : ℝ) ^ m - (p : ℝ) + 1) := by
    have hsq_pos : 0 < (p : ℝ) ^ 2 - 2 * (p : ℝ) + 2 := by nlinarith
    linarith
  have hnum_lt : ((p : ℝ) - 1) ^ 2 < (p : ℝ) ^ 2 := by nlinarith
  have hpm1_pos : 0 < (p : ℝ) ^ (m - 1) := pow_pos hp0 (m - 1)
  have hmul_lt :
      ((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ (m - 1) <
        2 * ((p : ℝ) * ((p : ℝ) ^ m - (p : ℝ) + 1)) := by
    have h1 : ((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ (m - 1) < (p : ℝ) ^ 2 * (p : ℝ) ^ (m - 1) :=
      mul_lt_mul_of_pos_right hnum_lt hpm1_pos
    have h2 : (p : ℝ) ^ 2 * (p : ℝ) ^ (m - 1) = (p : ℝ) * (p : ℝ) ^ m := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hm_eq, pow_succ']
      ring
    have h3 : (p : ℝ) * (p : ℝ) ^ m < 2 * ((p : ℝ) * ((p : ℝ) ^ m - (p : ℝ) + 1)) := by
      have := mul_lt_mul_of_pos_left hpm_lt hp0
      linarith
    linarith
  have hlt_pow :
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) ^ m - (p : ℝ) + 1)) < 2 / (p : ℝ) ^ (m - 1) :=
    (div_lt_div_iff₀ hden_pos hpm1_pos).mpr hmul_lt
  have hpow_le : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (m - 1) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hdiv_le : 2 / (p : ℝ) ^ (m - 1) ≤ 2 / (p : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos hp0 2) hpow_le
  exact lt_of_le_of_lt hlog_le (lt_of_lt_of_le hlt_pow hdiv_le)

private lemma sum_one_div_sub_one_div_succ (K : ℕ) :
    ∑ n ∈ Finset.Ico 1 (K + 1), ((1 : ℝ) / (n : ℝ) - 1 / ((n : ℝ) + 1)) =
      1 - 1 / ((K : ℝ) + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ K + 1), ih]
    push_cast
    ring

private lemma elemAbelianPrimeProdRatio_lt_eight {m : ℕ} (hm : 3 ≤ m) {I : Finset ℕ}
    (hI : ∀ n ∈ I, 1 ≤ n) :
    elemAbelianPrimeProdRatio m I < 8 := by
  have hm2 : 2 ≤ m := by omega
  let K : ℕ := I.sup id + 1
  have hI_sub : I ⊆ Finset.Ico 1 (K + 1) := fun n hn ↦ by
    rw [Finset.mem_Ico]
    exact ⟨hI n hn, Nat.lt_succ_of_le (Nat.le_trans (Finset.le_sup (f := id) hn) (Nat.le_succ _))⟩
  have hterm_le : ∀ n ∈ I,
      logRatio m n ≤ 2 * ((1 : ℝ) / (n : ℝ) - 1 / ((n : ℝ) + 1)) := fun n hn ↦ by
    have hn1 : 1 ≤ n := hI n hn
    have hlog := log_single_ratio_lt_two_div_sq hm (nthPrime_prime n)
    change logRatio m n < 2 / (nthPrime n : ℝ) ^ 2 at hlog
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnp_le : (n : ℝ) + 1 ≤ (nthPrime n : ℝ) := by
      exact_mod_cast add_one_le_nthPrime hn1
    have hmul_le : (n : ℝ) * ((n : ℝ) + 1) ≤ (nthPrime n : ℝ) ^ 2 := by
      have h1 : (n : ℝ) * ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      have h2 : ((n : ℝ) + 1) ^ 2 ≤ (nthPrime n : ℝ) ^ 2 := by nlinarith
      linarith
    have hmul_pos : 0 < (n : ℝ) * ((n : ℝ) + 1) := by positivity
    have hdiv_le : 2 / (nthPrime n : ℝ) ^ 2 ≤ 2 / ((n : ℝ) * ((n : ℝ) + 1)) :=
      div_le_div_of_nonneg_left (by positivity) hmul_pos hmul_le
    have hsplit : 2 / ((n : ℝ) * ((n : ℝ) + 1)) = 2 * ((1 : ℝ) / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
      have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hn1_0 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn0, hn1_0]
      ring
    linarith
  have hnonneg : ∀ n ∈ Finset.Ico 1 (K + 1),
      0 ≤ 2 * ((1 : ℝ) / (n : ℝ) - 1 / ((n : ℝ) + 1)) := fun n hn ↦ by
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hle : 1 / ((n : ℝ) + 1) ≤ (1 : ℝ) / (n : ℝ) :=
      one_div_le_one_div_of_le hn_pos (by linarith)
    linarith
  have hsum_lt : ∑ n ∈ I, logRatio m n < 2 := by
    calc
      ∑ n ∈ I, logRatio m n
          ≤ ∑ n ∈ I, 2 * ((1 : ℝ) / (n : ℝ) - 1 / ((n : ℝ) + 1)) := Finset.sum_le_sum hterm_le
      _ ≤ ∑ n ∈ Finset.Ico 1 (K + 1), 2 * ((1 : ℝ) / (n : ℝ) - 1 / ((n : ℝ) + 1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hI_sub fun n hn _ ↦ hnonneg n hn
      _ = 2 * ∑ n ∈ Finset.Ico 1 (K + 1), ((1 : ℝ) / (n : ℝ) - 1 / ((n : ℝ) + 1)) :=
            (Finset.mul_sum _ _ _).symm
      _ = 2 * (1 - 1 / ((K : ℝ) + 1)) := by rw [sum_one_div_sub_one_div_succ K]
      _ < 2 := by
            have hKpos : 0 < 1 / ((K : ℝ) + 1) := by positivity
            linarith
  have hexp_eq : elemAbelianPrimeProdRatio m I = Real.exp (∑ n ∈ I, logRatio m n) :=
    (exp_sum_logRatio hm2 hI).symm
  have hexp_lt : Real.exp (∑ n ∈ I, logRatio m n) < Real.exp 2 :=
    Real.exp_strictMono hsum_lt
  have hexp2_lt : Real.exp 2 < 8 := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h0 : 0 < Real.exp 1 := Real.exp_pos 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  linarith

/-- For every integer $m \ge 3$ and finite $J \subset \mathbb{N}$, all elements of
`elemAbelianRatioSet m J` are bounded above by $8$ (in fact strictly bounded by $e^2 < 8$). -/
theorem elemAbelianRatioSet_subset_Iic_eight {m : ℕ} (hm : 3 ≤ m) (J : Finset ℕ) :
    elemAbelianRatioSet m J ⊆ Set.Iic (8 : ℝ) := by
  rw [elemAbelianRatioSet_def]
  rintro r ⟨I, hI, rfl⟩
  exact (elemAbelianPrimeProdRatio_lt_eight hm fun n hn ↦ (hI n hn).1).le

/-- Refutation of Claim 2.6 for all $m \ge 3$ (`arXiv:2303.04886`, lines 176-178):
for every $m \ge 3$ and every finite $J \subset \mathbb{N}$, `elemAbelianRatioSet m J` is not
dense in $[1, \infty)$ (its closure does not equal $[1, \infty)$). -/
theorem claim_2_6_not_dense_of_three_le {m : ℕ} (hm : 3 ≤ m) (J : Finset ℕ) :
    closure (elemAbelianRatioSet m J) ≠ Set.Ici (1 : ℝ) := by
  intro heq
  have hcl : closure (elemAbelianRatioSet m J) ⊆ Set.Iic (8 : ℝ) :=
    closure_minimal (elemAbelianRatioSet_subset_Iic_eight hm J) isClosed_Iic
  have h9 : (9 : ℝ) ∈ Set.Iic (8 : ℝ) := hcl (by rw [heq]; norm_num)
  norm_num at h9

/-- Subspace-density refutation of Claim 2.6 for all $m \ge 3$. -/
theorem claim_2_6_not_subspace_dense_of_three_le {m : ℕ} (hm : 3 ≤ m) (J : Finset ℕ) :
    ¬ Dense ((↑) ⁻¹' elemAbelianRatioSet m J : Set (Set.Ici (1 : ℝ))) :=
  mt (closure_eq_iff_dense_subtype (elemAbelianRatioSet_subset_Ici_one (by omega) J)
    isClosed_Ici).mpr (claim_2_6_not_dense_of_three_le hm J)

/-- Refutation of Claim 2.5 for all $m \ge 3$ (`arXiv:2303.04886`, lines 147-149). -/
theorem claim_2_5_not_dense_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    closure (elemAbelianRatioSet m ∅) ≠ Set.Ici (1 : ℝ) :=
  claim_2_6_not_dense_of_three_le hm ∅

/-- Subspace-density refutation of Claim 2.5 for all $m \ge 3$. -/
theorem claim_2_5_not_subspace_dense_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    ¬ Dense ((↑) ⁻¹' elemAbelianRatioSet m ∅ : Set (Set.Ici (1 : ℝ))) :=
  claim_2_6_not_subspace_dense_of_three_le hm ∅

/-- Concrete counterexample for Claim 2.5 at $m = 3$: `elemAbelianRatioSet 3 ∅` is not dense in
$[1, \infty)$. -/
theorem claim_2_5_three_not_dense :
    closure (elemAbelianRatioSet 3 ∅) ≠ Set.Ici (1 : ℝ) :=
  claim_2_5_not_dense_of_three_le (by omega)

end ErrataThreeLe

/-! ### Corollary 2.2, Intermediate-Class Remark, and Corollary 2.4 -/

section Corollaries

/-- Corollary 2.2 (`main.tex:109`): the closure of $O_{\mathcal{A}}$ in $\mathbb{R}$ is
$[1, \infty)$. -/
theorem corollary_2_2 :
    closure (avgOrderRatioSet.{u} FiniteAbelianClass) = Set.Ici (1 : ℝ) := by
  refine Set.Subset.antisymm closure_avgOrderRatioSet_abelian_subset_Ici_one ?_
  have hsub : elemAbelianRatioSet 2 ∅ ⊆ avgOrderRatioSet.{u} FiniteAbelianClass :=
    elemAbelianRatioSet_subset_avgOrderRatioSet (by omega) ∅
  exact claim_2_5_two ▸ closure_mono hsub

/-- Subspace density formulation of Corollary 2.2: $O_{\mathcal{A}}$ is dense in $[1, \infty)$. -/
theorem corollary_2_2_dense :
    Dense ((↑) ⁻¹' avgOrderRatioSet.{u} FiniteAbelianClass : Set (Set.Ici (1 : ℝ))) :=
  (closure_eq_iff_dense_subtype avgOrderRatioSet_abelian_subset_Ici_one isClosed_Ici).mp
    corollary_2_2

/-- Remark following Corollary 2.2 (`main.tex:111`): for any class $\widetilde{\mathcal{C}}$ of
finite groups with $O_{\mathcal{A}} \subseteq O_{\widetilde{\mathcal{C}}} \subseteq [1, \infty)$,
$\overline{O_{\widetilde{\mathcal{C}}}} = [1, \infty)$. -/
theorem corollary_2_2_intermediate_class {C : FiniteGroupPred.{u}}
    (hsub₁ : avgOrderRatioSet.{u} FiniteAbelianClass ⊆ avgOrderRatioSet.{u} C)
    (hsub₂ : avgOrderRatioSet.{u} C ⊆ Set.Ici (1 : ℝ)) :
    closure (avgOrderRatioSet.{u} C) = Set.Ici (1 : ℝ) :=
  Set.Subset.antisymm (closure_minimal hsub₂ isClosed_Ici)
    (corollary_2_2.{u} ▸ closure_mono hsub₁)

/-- Subspace density formulation of `corollary_2_2_intermediate_class`. -/
theorem corollary_2_2_intermediate_class_dense {C : FiniteGroupPred.{u}}
    (hsub₁ : avgOrderRatioSet.{u} FiniteAbelianClass ⊆ avgOrderRatioSet.{u} C)
    (hsub₂ : avgOrderRatioSet.{u} C ⊆ Set.Ici (1 : ℝ)) :
    Dense ((↑) ⁻¹' avgOrderRatioSet.{u} C : Set (Set.Ici (1 : ℝ))) :=
  (closure_eq_iff_dense_subtype hsub₂ isClosed_Ici).mp
    (corollary_2_2_intermediate_class hsub₁ hsub₂)

private lemma inv_image_Ici_one :
    (fun x : ℝ ↦ x⁻¹) '' Set.Ici (1 : ℝ) = Set.Ioc (0 : ℝ) 1 := by
  ext y
  simp only [Set.mem_image, Set.mem_Ici, Set.mem_Ioc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    exact ⟨inv_pos.mpr hx0, inv_le_one_of_one_le₀ hx⟩
  · rintro ⟨hy0, hy1⟩
    refine ⟨y⁻¹, (one_le_inv₀ hy0).mpr hy1, inv_inv y⟩

/-- Corollary 2.4 (`main.tex:139-141`): the closure of the reciprocal ratio set
$\{ o(H) / o(G) \mid G \in \mathcal{A},\; H \le G \}$ in $\mathbb{R}$ is $[0, 1]$. -/
theorem corollary_2_4 :
    closure (invAvgOrderRatioSet.{u} FiniteAbelianClass) = Set.Icc (0 : ℝ) 1 := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Set.Ici (1 : ℝ)) :=
    continuousOn_inv₀.mono fun x hx ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one hx)
  have hcl : closure (avgOrderRatioSet.{u} FiniteAbelianClass) = closure (Set.Ici (1 : ℝ)) := by
    rw [corollary_2_2.{u}, isClosed_Ici.closure_eq]
  have himg := lemma_2_3_iv_continuousOn hcont avgOrderRatioSet_abelian_subset_Ici_one
    Set.Subset.rfl isClosed_Ici hcl
  rw [← invAvgOrderRatioSet_eq_image_inv, inv_image_Ici_one, closure_Ioc zero_ne_one] at himg
  exact himg

/-- Subspace density formulation of Corollary 2.4: the reciprocal ratio set of finite abelian
groups is dense in $[0, 1]$. -/
theorem corollary_2_4_dense :
    Dense ((↑) ⁻¹' invAvgOrderRatioSet.{u} FiniteAbelianClass : Set (Set.Icc (0 : ℝ) 1)) :=
  (closure_eq_iff_dense_subtype invAvgOrderRatioSet_abelian_subset_Icc isClosed_Icc).mp
    corollary_2_4

end Corollaries

end Papers.arxiv_2303_04886
