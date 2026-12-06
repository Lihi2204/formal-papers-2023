module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin K Seshadri, "Convergent estimators
   of variance of a spatial mean in the presence of missing observations", arXiv:2304.04249 (v1),
   https://arxiv.org/abs/2304.04249v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04249.Defs
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Multinomial

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Probability.Independence.Integration

/-!
# Uniform Weights and Combinatorial Stirling Moment Formulas

Formalization of Section 3.1 (Tables 3–7) and the general uniform-weight moment infrastructure from
Section 3 of Ashwin K Seshadri, *"Convergent estimators of variance of a spatial mean in the
presence of missing observations"* (`arXiv:2304.04249v1`), establishing exact combinatorial and
Stirling-second-kind formulas for $\mathbf{E}[S^l]$, $\mathbf{E}[R S^l]$, and
$\mathbf{E}[R^2 S^l]$ under uniform weights $\beta_i = |\iota|^{-1}$. Table 2's explicit low-order
row derivations and multi-site witnesses live in `Papers.arxiv_2304_04249.UniformMoments`.

## Main declarations

- **Stirling and balls-in-bins identities**: `stirlingSecond_mul_choose_mul_factorial`,
  `stirlingSecond_mul_choose_mul_factorial_real`, `card_filter_card_image_eq`,
  `card_filter_card_image_eq_choose_mul_factorial`, `sum_card_filter_card_image_eq`,
  `stirlingSecond_eq_alternating_sum`, `sum_choose_mul_stirlingSecond`,
  `stirlingSecond_table_seven`.
- **Multinomial moment expansions**: `integral_uniform_weightedDenominator_pow_eq_multinomial`,
  `integral_uniform_weightedDenominator_pow_eq_inv_pow_mul_multinomial`,
  `integral_uniform_weightedNumerator_mul_pow_eq_multinomial`, and
  `integral_uniform_weightedNumerator_sq_mul_pow_eq_multinomial`.
- **General Stirling moment theorems and Tables 3–6**: `integral_finset_sum_bernoulli_pow`,
  `integral_mul_finset_sum_bernoulli_pow`, `integral_mul_mul_finset_sum_bernoulli_pow`,
  `integral_uniform_weightedDenominator_pow_eq_stirling`,
  `integral_uniform_weightedNumerator_mul_pow_eq_stirling`,
  `integral_uniform_weightedNumerator_mul_pow_eq_mean_mul`, `uniformDenomPowCoeff`,
  `uniformNumDenomCoeff`, `uniformDiagCoeff`, `uniformOffDiagCoeff`,
  `uniformDiagCoeff_add_offDiagCoeff`, `integral_uniform_weightedNumerator_sq_mul_pow_eq_stirling`,
  `uniformDenomPowCoeff_table_three`, `uniformNumDenomCoeff_table_four`,
  `uniformDiagCoeff_table_five`, and `uniformOffDiagCoeff_table_six`.

## Source correspondence

- `manuscript_arXiv.tex` (`arXiv:2304.04249v1`, lines 461–937):
  Section 3.1 (Eqs. (25)–(37), Tables 3–7). Table 2's row derivations
  (Section 3, Eqs. (22)–(24), lines 398–457) are formalized in
  `Papers.arxiv_2304_04249.UniformMoments`.

## Formalization Notes

- Equations (30)–(31) (lines 604–609) and
  Equations (34)–(35) (lines 704–711) in `arXiv:2304.04249v1` pull $\mathbf{E} s_i$
  (resp. $\mathbf{E} s_i^2$ and $\mathbf{E} s_i \mathbf{E} s_j$) outside
  $\mathbf{E}[s_1^{l_1} \cdots s_N^{l_N} s_i]$ (resp.
  $\mathbf{E}[s_1^{l_1} \cdots s_N^{l_N} s_i^2]$ and
  $\mathbf{E}[s_1^{l_1} \cdots s_N^{l_N} s_i s_j]$), undercounting when $l \ge 1$ (e.g. $N = 2$,
  $\alpha = 1/2$, $r_i \equiv 1$, $l = 1$ gives $1/4 \ne 3/8$ and $3/16 \ne 5/16$). The repaired
  multinomial identities are proved here in
  `integral_uniform_weightedNumerator_mul_pow_eq_multinomial` and
  `integral_uniform_weightedNumerator_sq_mul_pow_eq_multinomial`, and the explicit counterexample
  `literal_eq_p25_p26_p29_p30_counterexample` lives in
  `Papers.arxiv_2304_04249.UniformMoments`. The subsequent derivations in Eqs. (32),
  (33), (36), and (37) merge powers correctly.
-/

public section

namespace Papers.arxiv_2304_04249

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset unitInterval

/-! ### Combinatorial and Stirling number identities -/

section Combinatorics

private lemma descFactorial_cast_eq_factorial_div {n k : ℕ} (h : k ≤ n) :
    (n.descFactorial k : ℝ) = (n.factorial : ℝ) / ((n - k).factorial : ℝ) :=
  eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    ((mul_comm _ _).trans (by exact_mod_cast Nat.factorial_mul_descFactorial h))

private lemma descFactorial_cast_eq_prod (n k : ℕ) :
    (n.descFactorial k : ℝ) = ∏ j ∈ Finset.range k, ((n : ℝ) - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
    by_cases hkn : k ≤ n
    · rw [Nat.cast_sub hkn]; ring
    · have hlt : n < k := Nat.lt_of_not_le hkn
      rw [Nat.sub_eq_zero_of_le hlt.le,
        Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self _)]; simp

private lemma descFactorial_one_cast (n : ℕ) : (n.descFactorial 1 : ℝ) = (n : ℝ) := by simp
private lemma descFactorial_two_cast (n : ℕ) :
    (n.descFactorial 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  rw [descFactorial_cast_eq_prod, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero]; norm_num
private lemma descFactorial_three_cast (n : ℕ) :
    (n.descFactorial 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  rw [descFactorial_cast_eq_prod, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_zero]; norm_num
private lemma descFactorial_four_cast (n : ℕ) :
    (n.descFactorial 4 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
  rw [descFactorial_cast_eq_prod, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]; norm_num

private lemma mul_pred_descFactorial_one {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    (N : ℝ) * ((N - 1).descFactorial (m - 1) : ℝ) = (N.descFactorial m : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show n + 1 - 1 = n by omega, show k + 1 - 1 = k by omega]
  exact_mod_cast (Nat.succ_descFactorial_succ n k).symm

private lemma mul_pred_descFactorial_two {N m : ℕ} (hN : 2 ≤ N) (hm : 2 ≤ m) :
    N * (N - 1) * (N - 2).descFactorial (m - 2) = N.descFactorial m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show k + 2 - 2 = k by omega, show n + 2 - 1 = n + 1 by omega,
    show n + 2 - 2 = n by omega, Nat.mul_assoc, ← Nat.succ_descFactorial_succ n k,
    ← Nat.succ_descFactorial_succ (n + 1) (k + 1)]

/-- Falling-factorial identity $\genfrac{\{}{\}}{0pt}{}{l}{m}\binom{N}{m} m! =
\genfrac{\{}{\}}{0pt}{}{l}{m} N^{\underline{m}}$ in $\mathbb{N}$. -/
theorem stirlingSecond_mul_choose_mul_factorial (l N m : ℕ) :
    Nat.stirlingSecond l m * (N.choose m * m.factorial) =
      Nat.stirlingSecond l m * N.descFactorial m := by
  rw [mul_comm (N.choose m) m.factorial, Nat.descFactorial_eq_factorial_mul_choose]

/-- Real factorial-quotient form $\genfrac{\{}{\}}{0pt}{}{l}{m}\binom{N}{m} m! =
\genfrac{\{}{\}}{0pt}{}{l}{m} N! / (N - m)!$ for $m \le N$. -/
theorem stirlingSecond_mul_choose_mul_factorial_real {l N m : ℕ} (hmN : m ≤ N) :
    (Nat.stirlingSecond l m : ℝ) * (N.choose m : ℝ) * (m.factorial : ℝ) =
      (Nat.stirlingSecond l m : ℝ) * (N.factorial : ℝ) / ((N - m).factorial : ℝ) := by
  rw [mul_assoc, mul_div_assoc, ← descFactorial_cast_eq_factorial_div hmN,
    Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring

/-- The number of assignments `f : Fin l → Fin N` whose image occupies exactly `m` bins equals
`Nat.stirlingSecond l m * N.descFactorial m`. -/
theorem card_filter_card_image_eq (l N m : ℕ) :
    #{f : Fin l → Fin N | #(Finset.univ.image f) = m} =
      Nat.stirlingSecond l m * N.descFactorial m := by
  classical
  have hmaps : ∀ f ∈ (Finset.univ.filter fun f : Fin l → Fin N ↦ #(Finset.univ.image f) = m),
      Finset.univ.image f ∈ (Finset.univ : Finset (Fin N)).powersetCard m := fun f hf ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ t ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
      #{a ∈ (Finset.univ.filter fun f : Fin l → Fin N ↦ #(Finset.univ.image f) = m) |
        Finset.univ.image a = t} = m.factorial * Nat.stirlingSecond l m := by
    intro t ht; obtain ⟨_, hcard_t⟩ := Finset.mem_powersetCard.mp ht
    have hfilt : (Finset.univ.filter fun f : Fin l → Fin N ↦ #(Finset.univ.image f) = m).filter
        (fun a ↦ Finset.univ.image a = t) =
        Finset.univ.filter fun f : Fin l → Fin N ↦ Finset.univ.image f = t := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hcard_t, h⟩⟩
    let e : {f : Fin l → Fin N // Finset.univ.image f = t} ≃
        {g : Fin l → ↥t // Function.Surjective g} :=
      { toFun := fun ⟨f, hf⟩ ↦ ⟨fun x ↦ ⟨f x, hf ▸ Finset.mem_image_of_mem f (Finset.mem_univ x)⟩,
          fun ⟨y, hy⟩ ↦ let ⟨x, _, hxy⟩ := Finset.mem_image.mp (hf ▸ hy); ⟨x, Subtype.ext hxy⟩⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨fun x ↦ (g x).1, by
          ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (g x).2, fun hy ↦
            let ⟨x, hx⟩ := hg ⟨y, hy⟩; ⟨x, congrArg Subtype.val hx⟩⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [hfilt, ← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_surjective,
      Fintype.card_coe, hcard_t, Fintype.card_fin]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Nat.descFactorial_eq_factorial_mul_choose]; ring

/-- Binomial-factorial form of the occupied-bin count:
`#{f : Fin l → Fin N | #(Finset.univ.image f) = m} = Nat.stirlingSecond l m * (N.choose m * m!)`.
-/
theorem card_filter_card_image_eq_choose_mul_factorial (l N m : ℕ) :
    #{f : Fin l → Fin N | #(Finset.univ.image f) = m} =
      Nat.stirlingSecond l m * (N.choose m * m.factorial) :=
  (card_filter_card_image_eq l N m).trans (stirlingSecond_mul_choose_mul_factorial l N m).symm

/-- Partitioning all maps `Fin l → Fin N` by the number `m` of occupied bins recovers `N ^ l`. -/
theorem sum_card_filter_card_image_eq (l N : ℕ) :
    ∑ m ∈ Finset.range (l + 1), #{f : Fin l → Fin N | #(Finset.univ.image f) = m} = N ^ l := by
  have hmaps : ∀ f ∈ (Finset.univ : Finset (Fin l → Fin N)),
      #(Finset.univ.image f) ∈ Finset.range (l + 1) := fun f _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_image_le.trans_eq (Fintype.card_fin l)))
  rw [← Finset.card_eq_sum_card_fiberwise hmaps, Finset.card_univ, Fintype.card_fun]
  simp only [Fintype.card_fin]

/-- Alternating binomial sum representation of Stirling numbers of the second kind:
$\genfrac{\{}{\}}{0pt}{}{l}{m} = \frac{1}{m!} \sum_{q=0}^{m} (-1)^{m-q} \binom{m}{q} q^l$. -/
theorem stirlingSecond_eq_alternating_sum (l m : ℕ) :
    (Nat.stirlingSecond l m : ℝ) =
      (1 / (m.factorial : ℝ)) *
        ∑ q ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - q) * (m.choose q : ℝ) * (q : ℝ) ^ l := by
  have hZ : ((m.factorial * Nat.stirlingSecond l m : ℕ) : ℝ) =
      ∑ q ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - q) * (m.choose q : ℝ) * (q : ℝ) ^ l := by
    exact_mod_cast Nat.factorial_mul_stirlingSecond_eq_alternating_sum l m
  rw [Nat.cast_mul] at hZ
  rw [← hZ, one_div, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]

/-- Binomial-Stirling shift identity $\sum_{r=0}^{l} \binom{l}{r}
\genfrac{\{}{\}}{0pt}{}{r}{m} = \genfrac{\{}{\}}{0pt}{}{l+1}{m+1}$. -/
theorem sum_choose_mul_stirlingSecond (l m : ℕ) :
    ∑ r ∈ Finset.range (l + 1), l.choose r * Nat.stirlingSecond r m =
      Nat.stirlingSecond (l + 1) (m + 1) := by
  induction l generalizing m with
  | zero => cases m <;> simp [Nat.stirlingSecond_zero_succ, Nat.stirlingSecond_succ_succ]
  | succ l ih => cases m with
    | zero =>
      rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun r _ ↦ by
        simp [Nat.stirlingSecond_succ_zero]), zero_add, Nat.choose_zero_right,
        Nat.stirlingSecond_zero, one_mul, Nat.stirlingSecond_one_right]
    | succ k =>
      rw [Finset.sum_range_succ', Nat.stirlingSecond_zero_succ, mul_zero, add_zero]
      have hsplit : ∑ r ∈ Finset.range (l + 1),
          (l + 1).choose (r + 1) * Nat.stirlingSecond (r + 1) (k + 1) =
          ∑ r ∈ Finset.range (l + 1),
            (l.choose r * ((k + 1) * Nat.stirlingSecond r (k + 1) + Nat.stirlingSecond r k) +
              l.choose (r + 1) * Nat.stirlingSecond (r + 1) (k + 1)) :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [Nat.choose_succ_succ l r, Nat.stirlingSecond_succ_succ r k]; ring
      have hshift :
          ∑ r ∈ Finset.range (l + 1), l.choose (r + 1) * Nat.stirlingSecond (r + 1) (k + 1) =
            ∑ r ∈ Finset.range (l + 1), l.choose r * Nat.stirlingSecond r (k + 1) := by
        have h1 : ∑ r ∈ Finset.range (l + 2), l.choose r * Nat.stirlingSecond r (k + 1) =
            ∑ r ∈ Finset.range (l + 1), l.choose (r + 1) * Nat.stirlingSecond (r + 1) (k + 1) := by
          rw [Finset.sum_range_succ', Nat.stirlingSecond_zero_succ, mul_zero, add_zero]
        have h2 : ∑ r ∈ Finset.range (l + 2), l.choose r * Nat.stirlingSecond r (k + 1) =
            ∑ r ∈ Finset.range (l + 1), l.choose r * Nat.stirlingSecond r (k + 1) := by
          rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self l),
            zero_mul, add_zero]
        exact h1.symm.trans h2
      have hleft :
          ∑ r ∈ Finset.range (l + 1),
              l.choose r * ((k + 1) * Nat.stirlingSecond r (k + 1) + Nat.stirlingSecond r k) =
            (k + 1) * ∑ r ∈ Finset.range (l + 1), l.choose r * Nat.stirlingSecond r (k + 1) +
              ∑ r ∈ Finset.range (l + 1), l.choose r * Nat.stirlingSecond r k := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        exact congrArg (· + _) (Finset.sum_congr rfl fun r _ ↦ by ring)
      rw [hsplit, Finset.sum_add_distrib, hshift, hleft, ih (k + 1), ih k,
        Nat.stirlingSecond_succ_succ (l + 1) (k + 1)]; ring

/-- Exact evaluations of `Nat.stirlingSecond n k` for $1 \le n \le 4$ and $1 \le k \le 4$. -/
theorem stirlingSecond_table_seven :
    (Nat.stirlingSecond 1 1 = 1 ∧ Nat.stirlingSecond 1 2 = 0 ∧
      Nat.stirlingSecond 1 3 = 0 ∧ Nat.stirlingSecond 1 4 = 0) ∧
    (Nat.stirlingSecond 2 1 = 1 ∧ Nat.stirlingSecond 2 2 = 1 ∧
      Nat.stirlingSecond 2 3 = 0 ∧ Nat.stirlingSecond 2 4 = 0) ∧
    (Nat.stirlingSecond 3 1 = 1 ∧ Nat.stirlingSecond 3 2 = 3 ∧
      Nat.stirlingSecond 3 3 = 1 ∧ Nat.stirlingSecond 3 4 = 0) ∧
    (Nat.stirlingSecond 4 1 = 1 ∧ Nat.stirlingSecond 4 2 = 7 ∧
      Nat.stirlingSecond 4 3 = 6 ∧ Nat.stirlingSecond 4 4 = 1) := by decide

end Combinatorics

/-! ### Multinomial expansions and shared splitting helpers -/

section MultinomialExpansions

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {α : ℝ} {s r : ι → Ω → ℝ}

private lemma ae_ball_finset {P : ι → Ω → Prop} (t : Finset ι)
    (h : ∀ i ∈ t, ∀ᵐ ω ∂μ, P i ω) : ∀ᵐ ω ∂μ, ∀ i ∈ t, P i ω := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ae_of_all _ fun _ _ hm ↦ False.elim (Finset.notMem_empty _ hm)
  | insert a t ha ih =>
    filter_upwards [(h a (Finset.mem_insert_self a t)).and
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))] with ω hω i hi
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact hω.1
    · exact hω.2 i hit

private lemma integrable_finset_sum_pow [IsFiniteMeasure μ]
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (t : Finset ι) (l : ℕ) :
    Integrable (fun ω ↦ (∑ i ∈ t, s i ω) ^ l) μ := by
  refine (MemLp.of_bound ((Finset.aestronglyMeasurable_fun_sum t fun i _ ↦
    (hs i).aemeasurable.aestronglyMeasurable).pow l) ((#t : ℝ) ^ l) ?_).integrable le_rfl
  filter_upwards [ae_ball_finset t fun i _ ↦ (hs i).nonneg_ae.and (hs i).le_one_ae] with ω hω
  have h0 : 0 ≤ ∑ i ∈ t, s i ω := Finset.sum_nonneg fun i hi ↦ (hω i hi).1
  have h1 : ∑ i ∈ t, s i ω ≤ (#t : ℝ) :=
    (Finset.sum_le_sum fun i hi ↦ (hω i hi).2).trans_eq (by simp)
  change |(∑ i ∈ t, s i ω) ^ l| ≤ (#t : ℝ) ^ l
  rw [abs_of_nonneg (pow_nonneg h0 l)]; exact pow_le_pow_left₀ h0 h1 l

private lemma integrable_prod_pow [Fintype ι] [IsFiniteMeasure μ]
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (k : ι → ℕ) :
    Integrable (fun ω ↦ ∏ i : ι, s i ω ^ k i) μ := by
  refine (MemLp.of_bound (Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦
    ((hs i).aemeasurable.pow_const (k i)).aestronglyMeasurable) 1 ?_).integrable le_rfl
  filter_upwards [ae_ball_finset Finset.univ fun i _ ↦ (hs i).abs_le_one_ae] with ω hω
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i hi ↦ by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hω i hi)

private lemma integrable_mul_finset_sum_pow [IsFiniteMeasure μ]
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (i₀ : ι) (t : Finset ι) (l : ℕ) :
    Integrable (fun ω ↦ s i₀ ω * (∑ i ∈ t, s i ω) ^ l) μ := by
  refine (integrable_finset_sum_pow hs t l).mono ((hs i₀).aemeasurable.aestronglyMeasurable.mul
    (integrable_finset_sum_pow hs t l).aestronglyMeasurable) ?_
  filter_upwards [(hs i₀).abs_le_one_ae] with ω hω
  simp only [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_right hω (abs_nonneg _)).trans_eq (one_mul _)

private lemma integrable_mul_mul_finset_sum_pow [IsFiniteMeasure μ]
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (i₀ j₀ : ι) (t : Finset ι) (l : ℕ) :
    Integrable (fun ω ↦ s i₀ ω * s j₀ ω * (∑ k ∈ t, s k ω) ^ l) μ := by
  refine (integrable_finset_sum_pow hs t l).mono
    (((hs i₀).aemeasurable.aestronglyMeasurable.mul
      (hs j₀).aemeasurable.aestronglyMeasurable).mul
      (integrable_finset_sum_pow hs t l).aestronglyMeasurable) ?_
  filter_upwards [(hs i₀).abs_le_one_ae, (hs j₀).abs_le_one_ae] with ω hi hj
  simp only [Real.norm_eq_abs, abs_mul]
  calc |s i₀ ω| * |s j₀ ω| * |(∑ k ∈ t, s k ω) ^ l|
      ≤ 1 * 1 * |(∑ k ∈ t, s k ω) ^ l| :=
        mul_le_mul_of_nonneg_right (mul_le_mul hi hj (abs_nonneg _) zero_le_one) (abs_nonneg _)
    _ = |(∑ k ∈ t, s k ω) ^ l| := by ring

private lemma indepFun_eval_of_indepFun (hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ)
    {φ ψ : (ι → ℝ) → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ) :
    IndepFun (fun ω ↦ φ (fun i ↦ r i ω)) (fun ω ↦ ψ (fun i ↦ s i ω)) μ := hrs.comp hφ hψ

private lemma integrable_r_mul_r (hr : ∀ i, MemLp (r i) 2 μ) (i j : ι) :
    Integrable (fun ω ↦ r i ω * r j ω) μ := by
  refine ((hr i).integrable_sq.add (hr j).integrable_sq).mono'
    ((hr i).aestronglyMeasurable.mul (hr j).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  change |r i ω * r j ω| ≤ r i ω ^ 2 + r j ω ^ 2; rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (r i ω - r j ω), sq_nonneg (r i ω + r j ω)]

private lemma integrable_r_mul_s_mul_sum_pow [IsFiniteMeasure μ]
    (hr : ∀ i, Integrable (r i) μ) (hs : ∀ i, IsBernoulliIndicator μ α (s i))
    (hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ) (i : ι) (t : Finset ι) (l : ℕ) :
    Integrable (fun ω ↦ r i ω * (s i ω * (∑ j ∈ t, s j ω) ^ l)) μ :=
  IndepFun.integrable_mul (indepFun_eval_of_indepFun hrs (measurable_pi_apply i)
    ((measurable_pi_apply i).mul
      ((Finset.measurable_sum t fun j _ ↦ measurable_pi_apply j).pow_const l)))
    (hr i) (integrable_mul_finset_sum_pow hs i t l)

private lemma integrable_rr_mul_ss_mul_sum_pow [IsFiniteMeasure μ]
    (hr : ∀ i, MemLp (r i) 2 μ) (hs : ∀ i, IsBernoulliIndicator μ α (s i))
    (hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ) (i j : ι) (t : Finset ι) (l : ℕ) :
    Integrable (fun ω ↦ (r i ω * r j ω) * (s i ω * s j ω * (∑ k ∈ t, s k ω) ^ l)) μ :=
  IndepFun.integrable_mul
    (indepFun_eval_of_indepFun hrs ((measurable_pi_apply i).mul (measurable_pi_apply j))
      (((measurable_pi_apply i).mul (measurable_pi_apply j)).mul
        ((Finset.measurable_sum t fun k _ ↦ measurable_pi_apply k).pow_const l)))
    (integrable_r_mul_r hr i j) (integrable_mul_mul_finset_sum_pow hs i j t l)

private lemma sum_split_diag_offDiag {α : Type*} (u : Finset α) (f : α → α → ℝ) :
    ∑ i ∈ u, ∑ j ∈ u, f i j = (∑ i ∈ u, f i i) + ∑ p ∈ u.offDiag, f p.1 p.2 := by
  classical
  rw [← Finset.sum_product' u u f, ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag u), Finset.diag, Finset.sum_map]; rfl

private lemma offDiag_eq_empty_of_card_lt_two [Fintype ι] (h : Fintype.card ι < 2) :
    (Finset.univ : Finset ι).offDiag = ∅ := by
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  ext p; simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  exact fun hne ↦ hne (Subsingleton.elim p.1 p.2)

private lemma prod_pow_ite_eq [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (i : ι) (m : ℕ) :
    ∏ j : ι, x j ^ (if j = i then m else 0) = x i ^ m := by
  rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]; simp

private lemma uniform_weightedNumerator_mul_pow_eq [Fintype ι] [IsFiniteMeasure μ]
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, Integrable (r i) μ)
    (hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ) (l : ℕ) :
    ∫ ω, weightedNumerator (uniformWeight ι) s r ω *
        weightedDenominator (uniformWeight ι) s ω ^ l ∂μ =
      (1 / (Fintype.card ι : ℝ) ^ (l + 1)) *
        ∑ i : ι, (∫ ω, r i ω ∂μ) * ∫ ω, s i ω * (∑ j : ι, s j ω) ^ l ∂μ := by
  have hpoint : ∀ ω, weightedNumerator (uniformWeight ι) s r ω *
      weightedDenominator (uniformWeight ι) s ω ^ l = (1 / (Fintype.card ι : ℝ) ^ (l + 1)) *
        ∑ i : ι, r i ω * (s i ω * (∑ j : ι, s j ω) ^ l) := fun ω ↦ by
    simp only [weightedNumerator_apply, weightedDenominator_apply, uniformWeight_apply]
    have h1 : ∑ i : ι, (Fintype.card ι : ℝ)⁻¹ * s i ω * r i ω =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, r i ω * s i ω := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : (∑ j : ι, (Fintype.card ι : ℝ)⁻¹ * s j ω) ^ l =
        (Fintype.card ι : ℝ)⁻¹ ^ l * (∑ j : ι, s j ω) ^ l := by rw [← Finset.mul_sum, mul_pow]
    have h3 : (∑ i : ι, r i ω * s i ω) * (∑ j : ι, s j ω) ^ l =
        ∑ i : ι, r i ω * (s i ω * (∑ j : ι, s j ω) ^ l) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, h2, mul_mul_mul_comm, ← pow_succ', h3, one_div, inv_pow]
  simp_rw [hpoint, integral_const_mul]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_r_mul_s_mul_sum_pow hr hs hrs i Finset.univ l]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ IndepFun.integral_fun_mul_eq_mul_integral
    (indepFun_eval_of_indepFun hrs (measurable_pi_apply i) ((measurable_pi_apply i).mul
      ((Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j).pow_const l)))
    (hr i).aestronglyMeasurable
    (integrable_mul_finset_sum_pow hs i Finset.univ l).aestronglyMeasurable)

private lemma uniform_weightedNumerator_sq_mul_pow_eq [Fintype ι] [IsFiniteMeasure μ]
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, MemLp (r i) 2 μ)
    (hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ) (l : ℕ) :
    ∫ ω, weightedNumerator (uniformWeight ι) s r ω ^ 2 *
        weightedDenominator (uniformWeight ι) s ω ^ l ∂μ =
      (1 / (Fintype.card ι : ℝ) ^ (l + 2)) *
        (∑ i : ι, (∫ ω, r i ω ^ 2 ∂μ) * ∫ ω, s i ω * s i ω * (∑ m : ι, s m ω) ^ l ∂μ) +
      (1 / (Fintype.card ι : ℝ) ^ (l + 2)) *
        (∑ p ∈ (Finset.univ : Finset ι).offDiag, (∫ ω, r p.1 ω * r p.2 ω ∂μ) *
          ∫ ω, s p.1 ω * s p.2 ω * (∑ m : ι, s m ω) ^ l ∂μ) := by
  have hpoint : ∀ ω, weightedNumerator (uniformWeight ι) s r ω ^ 2 *
      weightedDenominator (uniformWeight ι) s ω ^ l = (1 / (Fintype.card ι : ℝ) ^ (l + 2)) *
        ((∑ i : ι, r i ω ^ 2 * (s i ω * s i ω * (∑ m : ι, s m ω) ^ l)) +
          ∑ p ∈ (Finset.univ : Finset ι).offDiag,
            (r p.1 ω * r p.2 ω) * (s p.1 ω * s p.2 ω * (∑ m : ι, s m ω) ^ l)) := fun ω ↦ by
    simp only [weightedNumerator_apply, weightedDenominator_apply, uniformWeight_apply]
    have h1 : (∑ i : ι, (Fintype.card ι : ℝ)⁻¹ * s i ω * r i ω) ^ 2 =
        (Fintype.card ι : ℝ)⁻¹ ^ 2 * (∑ i : ι, r i ω * s i ω) ^ 2 := by
      rw [← mul_pow]; refine congrArg (· ^ 2) ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : (∑ m : ι, (Fintype.card ι : ℝ)⁻¹ * s m ω) ^ l =
        (Fintype.card ι : ℝ)⁻¹ ^ l * (∑ m : ι, s m ω) ^ l := by rw [← Finset.mul_sum, mul_pow]
    have hsq : (∑ i : ι, r i ω * s i ω) ^ 2 * (∑ m : ι, s m ω) ^ l =
        (∑ i : ι, r i ω ^ 2 * (s i ω * s i ω * (∑ m : ι, s m ω) ^ l)) +
          ∑ p ∈ (Finset.univ : Finset ι).offDiag,
            (r p.1 ω * r p.2 ω) * (s p.1 ω * s p.2 ω * (∑ m : ι, s m ω) ^ l) := by
      rw [sq, Finset.sum_mul_sum, Finset.sum_mul]; simp_rw [Finset.sum_mul]
      rw [sum_split_diag_offDiag Finset.univ
        (fun i j ↦ r i ω * s i ω * (r j ω * s j ω) * (∑ m : ι, s m ω) ^ l)]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
        (Finset.sum_congr rfl fun p _ ↦ by ring)
    rw [h1, h2, mul_mul_mul_comm, ← pow_add, add_comm 2 l, hsq, one_div, inv_pow]
  simp_rw [hpoint, integral_const_mul]
  rw [integral_add
      (integrable_finsetSum Finset.univ fun i _ ↦ by
        simpa only [sq] using integrable_rr_mul_ss_mul_sum_pow hr hs hrs i i Finset.univ l)
      (integrable_finsetSum _ fun p _ ↦
        integrable_rr_mul_ss_mul_sum_pow hr hs hrs p.1 p.2 Finset.univ l), mul_add,
    integral_finsetSum Finset.univ (fun i _ ↦ by
      simpa only [sq] using integrable_rr_mul_ss_mul_sum_pow hr hs hrs i i Finset.univ l),
    integral_finsetSum _ (fun p _ ↦
      integrable_rr_mul_ss_mul_sum_pow hr hs hrs p.1 p.2 Finset.univ l)]
  have hterm : ∀ i j : ι,
      ∫ ω, (r i ω * r j ω) * (s i ω * s j ω * (∑ m : ι, s m ω) ^ l) ∂μ =
        (∫ ω, r i ω * r j ω ∂μ) * ∫ ω, s i ω * s j ω * (∑ m : ι, s m ω) ^ l ∂μ := fun i j ↦
    IndepFun.integral_fun_mul_eq_mul_integral
      (indepFun_eval_of_indepFun hrs ((measurable_pi_apply i).mul (measurable_pi_apply j))
        (((measurable_pi_apply i).mul (measurable_pi_apply j)).mul
          ((Finset.measurable_sum Finset.univ fun m _ ↦ measurable_pi_apply m).pow_const l)))
      (integrable_r_mul_r hr i j).aestronglyMeasurable
      (integrable_mul_mul_finset_sum_pow hs i j Finset.univ l).aestronglyMeasurable
  congr 2
  · exact Finset.sum_congr rfl fun i _ ↦ by simpa only [← sq] using hterm i i
  · exact Finset.sum_congr rfl fun p _ ↦ hterm p.1 p.2

/-- Multinomial expansion of $\mathbf{E}[S^l]$ under uniform weights $\beta_i = |\iota|^{-1}$ with
powers of $|\iota|^{-1}$ kept inside the sum. -/
theorem integral_uniform_weightedDenominator_pow_eq_multinomial [Fintype ι]
    [DecidableEq ι] [IsProbabilityMeasure μ] (hs_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (l : ℕ) :
    ∫ ω, weightedDenominator (uniformWeight ι) s ω ^ l ∂μ =
      ∑ k ∈ Finset.univ.piAntidiag l, (Nat.multinomial Finset.univ k : ℝ) *
        (∏ i : ι, (Fintype.card ι : ℝ)⁻¹ ^ k i) * ∏ i : ι, ∫ ω, s i ω ^ k i ∂μ := by
  have hpoint : ∀ ω, weightedDenominator (uniformWeight ι) s ω ^ l =
      ∑ k ∈ Finset.univ.piAntidiag l, ((Nat.multinomial Finset.univ k : ℝ) *
        (∏ i : ι, (Fintype.card ι : ℝ)⁻¹ ^ k i)) * ∏ i : ι, s i ω ^ k i := fun ω ↦ by
    simp only [weightedDenominator_apply, uniformWeight_apply, Finset.sum_pow_eq_sum_piAntidiag]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [mul_pow, Finset.prod_mul_distrib, mul_assoc]
  simp_rw [hpoint]; rw [integral_finsetSum (Finset.univ.piAntidiag l) fun k _ ↦
    (integrable_prod_pow hs k).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, hs_indep.integral_fun_prod_comp (fun i ↦ (hs i).aemeasurable)
    (fun i ↦ (continuous_pow (k i)).measurable.aestronglyMeasurable)]

/-- Multinomial expansion of $\mathbf{E}[S^l]$ under uniform weights with $|\iota|^{-l}$ factored
out of the sum. -/
theorem integral_uniform_weightedDenominator_pow_eq_inv_pow_mul_multinomial [Fintype ι]
    [DecidableEq ι] [IsProbabilityMeasure μ] (hs_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (l : ℕ) :
    ∫ ω, weightedDenominator (uniformWeight ι) s ω ^ l ∂μ =
      (1 / (Fintype.card ι : ℝ) ^ l) *
        ∑ k ∈ Finset.univ.piAntidiag l,
          (Nat.multinomial Finset.univ k : ℝ) * ∏ i : ι, ∫ ω, s i ω ^ k i ∂μ := by
  rw [integral_uniform_weightedDenominator_pow_eq_multinomial hs_indep hs l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.prod_pow_eq_pow_sum, (Finset.mem_piAntidiag.mp hk).1, one_div, inv_pow]; ring

private lemma integral_sum_pow_mul_indicator_multinomial [Fintype ι] [DecidableEq ι]
    [IsProbabilityMeasure μ] (hs_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (l : ℕ) (e : ι → ℕ) (prod_e : Ω → ℝ)
    (heq : ∀ ω, prod_e ω * (∑ j : ι, s j ω) ^ l =
      ∑ k ∈ Finset.univ.piAntidiag l, (Nat.multinomial Finset.univ k : ℝ) *
        ∏ j : ι, s j ω ^ (k j + e j)) :
    ∫ ω, prod_e ω * (∑ j : ι, s j ω) ^ l ∂μ =
      ∑ k ∈ Finset.univ.piAntidiag l, (Nat.multinomial Finset.univ k : ℝ) *
        ∏ j : ι, ∫ ω, s j ω ^ (k j + e j) ∂μ := by
  simp_rw [heq]; rw [integral_finsetSum (Finset.univ.piAntidiag l) fun k _ ↦
    (integrable_prod_pow hs fun j ↦ k j + e j).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, hs_indep.integral_fun_prod_comp (fun j ↦ (hs j).aemeasurable)
    (fun j ↦ (continuous_pow (k j + e j)).measurable.aestronglyMeasurable)]

/-- Repaired multinomial expansion of $\mathbf{E}[R S^l]$ under uniform weights, keeping $s_i$
inside the joint indicator expectation before factoring by independence. -/
theorem integral_uniform_weightedNumerator_mul_pow_eq_multinomial [Fintype ι]
    [DecidableEq ι] [IsProbabilityMeasure μ] (hs_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, Integrable (r i) μ)
    (hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ) (l : ℕ) :
    ∫ ω, weightedNumerator (uniformWeight ι) s r ω *
        weightedDenominator (uniformWeight ι) s ω ^ l ∂μ =
      (1 / (Fintype.card ι : ℝ) ^ (l + 1)) *
        ∑ i : ι, (∫ ω, r i ω ∂μ) * ∑ k ∈ Finset.univ.piAntidiag l,
          (Nat.multinomial Finset.univ k : ℝ) *
            ∏ j : ι, ∫ ω, s j ω ^ (k j + if j = i then 1 else 0) ∂μ := by
  rw [uniform_weightedNumerator_mul_pow_eq hs hr hrs l]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  refine integral_sum_pow_mul_indicator_multinomial hs_indep hs l
    (fun j ↦ if j = i then 1 else 0) (fun ω ↦ s i ω) fun ω ↦ ?_
  rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hp : ∏ j : ι, s j ω ^ (k j + if j = i then 1 else 0) =
      (∏ j : ι, s j ω ^ k j) * ∏ j : ι, s j ω ^ (if j = i then 1 else 0) := by
    simp_rw [pow_add, Finset.prod_mul_distrib]
  rw [hp, prod_pow_ite_eq (fun j ↦ s j ω) i 1, pow_one]; ring

/-- Repaired multinomial expansion of $\mathbf{E}[R^2 S^l]$ under uniform weights, keeping $s_i^2$
and $s_i s_j$ inside the joint indicator expectation before factoring by independence. -/
theorem integral_uniform_weightedNumerator_sq_mul_pow_eq_multinomial [Fintype ι]
    [DecidableEq ι] [IsProbabilityMeasure μ] (hs_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, MemLp (r i) 2 μ)
    (hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ) (l : ℕ) :
    ∫ ω, weightedNumerator (uniformWeight ι) s r ω ^ 2 *
        weightedDenominator (uniformWeight ι) s ω ^ l ∂μ =
      (1 / (Fintype.card ι : ℝ) ^ (l + 2)) *
        (∑ i : ι, (∫ ω, r i ω ^ 2 ∂μ) * ∑ k ∈ Finset.univ.piAntidiag l,
          (Nat.multinomial Finset.univ k : ℝ) *
            ∏ j : ι, ∫ ω, s j ω ^ (k j + if j = i then 2 else 0) ∂μ) +
      (1 / (Fintype.card ι : ℝ) ^ (l + 2)) *
        (∑ p ∈ (Finset.univ : Finset ι).offDiag, (∫ ω, r p.1 ω * r p.2 ω ∂μ) *
          ∑ k ∈ Finset.univ.piAntidiag l, (Nat.multinomial Finset.univ k : ℝ) *
            ∏ j : ι, ∫ ω, s j ω ^
              (k j + (if j = p.1 then 1 else 0) + (if j = p.2 then 1 else 0)) ∂μ) := by
  rw [uniform_weightedNumerator_sq_mul_pow_eq hs hr hrs l]; congr 1
  · congr 1; refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
    refine integral_sum_pow_mul_indicator_multinomial hs_indep hs l
      (fun j ↦ if j = i then 2 else 0) (fun ω ↦ s i ω * s i ω) fun ω ↦ ?_
    rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hp : ∏ j : ι, s j ω ^ (k j + if j = i then 2 else 0) =
        (∏ j : ι, s j ω ^ k j) * ∏ j : ι, s j ω ^ (if j = i then 2 else 0) := by
      simp_rw [pow_add, Finset.prod_mul_distrib]
    rw [hp, prod_pow_ite_eq (fun j ↦ s j ω) i 2, sq]; ring
  · congr 1; refine Finset.sum_congr rfl fun p _ ↦ congrArg _ ?_
    simp_rw [add_assoc]
    refine integral_sum_pow_mul_indicator_multinomial hs_indep hs l
      (fun j ↦ (if j = p.1 then 1 else 0) + (if j = p.2 then 1 else 0))
      (fun ω ↦ s p.1 ω * s p.2 ω) fun ω ↦ ?_
    rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hp : ∏ j : ι, s j ω ^ (k j + ((if j = p.1 then 1 else 0) +
        (if j = p.2 then 1 else 0))) =
        (∏ j : ι, s j ω ^ k j) * (∏ j : ι, s j ω ^ (if j = p.1 then 1 else 0)) *
          (∏ j : ι, s j ω ^ (if j = p.2 then 1 else 0)) := by
      simp_rw [pow_add, Finset.prod_mul_distrib, mul_assoc]
    rw [hp, prod_pow_ite_eq (fun j ↦ s j ω) p.1 1, prod_pow_ite_eq (fun j ↦ s j ω) p.2 1,
      pow_one]; ring

end MultinomialExpansions

/-! ### General Stirling moment theorems under uniform weights -/

section GeneralStirlingMoments

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {α : ℝ} {s r : ι → Ω → ℝ}

private lemma integral_mul_sum_bernoulli_step [DecidableEq ι] [IsProbabilityMeasure μ]
    (hs_indep : iIndepFun s μ) (hs : ∀ i, IsBernoulliIndicator μ α (s i))
    {t : Finset ι} {i : ι} (hi : i ∈ t) {l : ℕ}
    (ih : ∀ r ≤ l, ∫ ω, (∑ j ∈ t.erase i, s j ω) ^ r ∂μ =
      ∑ m ∈ Finset.range (r + 1),
        (Nat.stirlingSecond r m : ℝ) * ((#(t.erase i)).descFactorial m : ℝ) * α ^ m) :
    ∫ ω, s i ω * (∑ j ∈ t, s j ω) ^ l ∂μ =
      ∑ m ∈ Finset.range (l + 1),
        (Nat.stirlingSecond (l + 1) (m + 1) : ℝ) * ((#t - 1).descFactorial m : ℝ) *
          α ^ (m + 1) := by
  have hae : (fun ω ↦ s i ω * (∑ j ∈ t, s j ω) ^ l) =ᵐ[μ]
      (fun ω ↦ s i ω * (1 + ∑ j ∈ t.erase i, s j ω) ^ l) := by
    filter_upwards [(hs i).ae_eq_zero_or_one] with ω hω
    rw [← Finset.add_sum_erase t (fun j ↦ s j ω) hi]; rcases hω with h0 | h0 <;> simp [h0]
  have hind : IndepFun (s i) (fun ω ↦ (1 + ∑ j ∈ t.erase i, s j ω) ^ l) μ := by
    let ψ : ℝ → ℝ := fun y ↦ (1 + y) ^ l
    have hbase := (hs_indep.indepFun_finsetSum_of_notMem₀ (fun k ↦ (hs k).aemeasurable)
      (Finset.notMem_erase i t)).symm.comp measurable_id
      ((measurable_const.add measurable_id).pow_const l : Measurable ψ)
    simpa only [ψ, Function.comp_def, id_eq, Pi.add_apply, Finset.sum_apply] using hbase
  have h1m : AEStronglyMeasurable (fun ω ↦ (1 + ∑ j ∈ t.erase i, s j ω) ^ l) μ :=
    ((Finset.aestronglyMeasurable_fun_sum (t.erase i) fun j _ ↦
      (hs j).aemeasurable.aestronglyMeasurable).const_add 1).pow l
  rw [integral_congr_ae hae, IndepFun.integral_fun_mul_eq_mul_integral hind
    (hs i).aemeasurable.aestronglyMeasurable h1m, (hs i).integral_eq]
  have hexp : ∀ ω, (1 + ∑ j ∈ t.erase i, s j ω) ^ l =
      ∑ r ∈ Finset.range (l + 1), (l.choose r : ℝ) * (∑ j ∈ t.erase i, s j ω) ^ r := fun ω ↦ by
    rw [add_comm, add_pow]; exact Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]
  simp_rw [hexp]; rw [integral_finsetSum (Finset.range (l + 1)) fun r _ ↦
    (integrable_finset_sum_pow hs (t.erase i) r).const_mul _, Finset.mul_sum]
  have hstep1 :
      ∑ r ∈ Finset.range (l + 1), α * ∫ ω, (l.choose r : ℝ) * (∑ j ∈ t.erase i, s j ω) ^ r ∂μ =
        ∑ r ∈ Finset.range (l + 1), ∑ m ∈ Finset.range (l + 1), (l.choose r : ℝ) *
          (Nat.stirlingSecond r m : ℝ) * ((#t - 1).descFactorial m : ℝ) * α ^ (m + 1) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrle : r ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [integral_const_mul, ih r hrle, Finset.card_erase_of_mem hi, Finset.mul_sum, Finset.mul_sum]
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hrle)) fun m _ hm ↦ ?_).trans
      (Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ']; ring)
    have hrm : r < m := by simp only [Finset.mem_range, not_lt] at hm; exact Nat.lt_of_succ_le hm
    simp [Nat.stirlingSecond_eq_zero_of_lt hrm]
  rw [hstep1, Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcoeff : ∑ r ∈ Finset.range (l + 1), (l.choose r : ℝ) * (Nat.stirlingSecond r m : ℝ) *
      ((#t - 1).descFactorial m : ℝ) * α ^ (m + 1) =
      (∑ r ∈ Finset.range (l + 1), (l.choose r : ℝ) * (Nat.stirlingSecond r m : ℝ)) *
        ((#t - 1).descFactorial m : ℝ) * α ^ (m + 1) := by rw [Finset.sum_mul, Finset.sum_mul]
  rw [hcoeff]; congr 2; exact_mod_cast sum_choose_mul_stirlingSecond l m

/-- Exact Stirling falling-factorial formula for $\mathbf{E}[(\sum_{j \in t} s_j)^l]$ on any finite
subset $t \subseteq \iota$. -/
theorem integral_finset_sum_bernoulli_pow [IsProbabilityMeasure μ] (hs_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (t : Finset ι) (l : ℕ) :
    ∫ ω, (∑ j ∈ t, s j ω) ^ l ∂μ =
      ∑ m ∈ Finset.range (l + 1),
        (Nat.stirlingSecond l m : ℝ) * ((#t).descFactorial m : ℝ) * α ^ m := by
  classical
  induction l using Nat.strong_induction_on generalizing t with
  | ind l ih =>
    cases l with
    | zero => simp
    | succ l =>
      have hpow : ∀ ω, (∑ j ∈ t, s j ω) ^ (l + 1) =
          ∑ i ∈ t, s i ω * (∑ j ∈ t, s j ω) ^ l := fun ω ↦ by rw [pow_succ', Finset.sum_mul]
      simp_rw [hpow]; rw [integral_finsetSum t fun i _ ↦ integrable_mul_finset_sum_pow hs i t l]
      have hterm : ∀ i ∈ t, ∫ ω, s i ω * (∑ j ∈ t, s j ω) ^ l ∂μ =
          ∑ m ∈ Finset.range (l + 1), (Nat.stirlingSecond (l + 1) (m + 1) : ℝ) *
            ((#t - 1).descFactorial m : ℝ) * α ^ (m + 1) := fun i hi ↦
        integral_mul_sum_bernoulli_step hs_indep hs hi fun r hr ↦ ih r (Nat.lt_succ_of_le hr) _
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_range_succ', Nat.stirlingSecond_succ_zero, Nat.cast_zero,
        zero_mul, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rcases eq_or_ne (#t) 0 with ht0 | htne
      · simp [ht0]
      · have hdesc := mul_pred_descFactorial_one (Nat.pos_of_ne_zero htne) (Nat.succ_pos m)
        rw [Nat.succ_sub_one] at hdesc
        rw [← mul_assoc, ← mul_assoc, mul_comm (#t : ℝ), mul_assoc _ (#t : ℝ), hdesc]

/-- Exact Stirling falling-factorial formula for $\mathbf{E}[s_{i_0} (\sum_{j \in t} s_j)^l]$ when
$i_0 \in t$. -/
theorem integral_mul_finset_sum_bernoulli_pow [IsProbabilityMeasure μ] (hs_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) {t : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ t) (l : ℕ) :
    ∫ ω, s i₀ ω * (∑ j ∈ t, s j ω) ^ l ∂μ =
      ∑ m ∈ Finset.Icc 1 (min (l + 1) (#t)),
        (Nat.stirlingSecond (l + 1) m : ℝ) * ((#t - 1).descFactorial (m - 1) : ℝ) * α ^ m := by
  classical
  rw [integral_mul_sum_bernoulli_step hs_indep hs hi₀ fun r _ ↦
    integral_finset_sum_bernoulli_pow hs_indep hs (t.erase i₀) r]
  have heq : Finset.Icc 1 (l + 1) = (Finset.range (l + 1)).map ⟨(· + 1), Nat.succ_injective⟩ := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨k, hk, hkm⟩ ↦ by omega⟩
  rw [show ∑ m ∈ Finset.range (l + 1), (Nat.stirlingSecond (l + 1) (m + 1) : ℝ) *
      ((#t - 1).descFactorial m : ℝ) * α ^ (m + 1) =
      ∑ m ∈ Finset.Icc 1 (l + 1), (Nat.stirlingSecond (l + 1) m : ℝ) *
        ((#t - 1).descFactorial (m - 1) : ℝ) * α ^ m by
    rw [heq, Finset.sum_map]; exact Finset.sum_congr rfl fun k _ ↦ by simp]
  symm; refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left _ _)) fun m hm hnot ↦ ?_
  rw [Finset.mem_Icc] at hm hnot; push Not at hnot
  have : min (l + 1) (#t) < m := hnot hm.1; have := Finset.card_pos.mpr ⟨i₀, hi₀⟩
  simp [Nat.descFactorial_of_lt (by omega : #t - 1 < m - 1)]

/-- Exact Stirling falling-factorial formula for
$\mathbf{E}[s_{i_0} s_{j_0} (\sum_{k \in t} s_k)^l]$ when $i_0, j_0 \in t$ are distinct. -/
theorem integral_mul_mul_finset_sum_bernoulli_pow [IsProbabilityMeasure μ]
    (hs_indep : iIndepFun s μ) (hs : ∀ i, IsBernoulliIndicator μ α (s i)) {t : Finset ι}
    {i₀ j₀ : ι} (hi₀ : i₀ ∈ t) (hj₀ : j₀ ∈ t) (hij : i₀ ≠ j₀) (l : ℕ) :
    ∫ ω, s i₀ ω * s j₀ ω * (∑ k ∈ t, s k ω) ^ l ∂μ =
      ∑ m ∈ Finset.Icc 2 (min (l + 2) (#t)),
        ((Nat.stirlingSecond (l + 2) m : ℝ) - (Nat.stirlingSecond (l + 1) m : ℝ)) *
          ((#t - 2).descFactorial (m - 2) : ℝ) * α ^ m := by
  classical
  set C : ℝ := α ^ 2 * ∑ r ∈ Finset.range (l + 1), (l.choose r : ℝ) * (2 : ℝ) ^ (l - r) *
      ∑ m ∈ Finset.range (r + 1),
        (Nat.stirlingSecond r m : ℝ) * ((#t - 2).descFactorial m : ℝ) * α ^ m
  have hconst : ∀ p ∈ t.offDiag, ∫ ω, s p.1 ω * s p.2 ω * (∑ k ∈ t, s k ω) ^ l ∂μ = C := by
    intro p hp; obtain ⟨hp1, hp2, hpne⟩ := Finset.mem_offDiag.mp hp
    let t' := (t.erase p.1).erase p.2
    have hae : (fun ω ↦ s p.1 ω * s p.2 ω * (∑ k ∈ t, s k ω) ^ l) =ᵐ[μ]
        (fun ω ↦ (s p.1 ω * s p.2 ω) * (2 + ∑ k ∈ t', s k ω) ^ l) := by
      filter_upwards [(hs p.1).ae_eq_zero_or_one, (hs p.2).ae_eq_zero_or_one] with ω h1 h2
      rw [← Finset.add_sum_erase t (fun k ↦ s k ω) hp1,
        ← Finset.add_sum_erase (t.erase p.1) (fun k ↦ s k ω)
          (Finset.mem_erase.mpr ⟨hpne.symm, hp2⟩)]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [t', h1, h2]; ring_nf
    have hind : IndepFun (fun ω ↦ s p.1 ω * s p.2 ω) (fun ω ↦ (2 + ∑ k ∈ t', s k ω) ^ l) μ := by
      have hdisj : Disjoint ({p.1, p.2} : Finset ι) t' := Finset.disjoint_left.mpr fun x hx hx' ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.notMem_erase _ _ (Finset.mem_erase.mp hx').2
        · exact Finset.notMem_erase _ _ hx'
      let i1 : ↥({p.1, p.2} : Finset ι) := ⟨p.1, by simp⟩
      let i2 : ↥({p.1, p.2} : Finset ι) := ⟨p.2, by simp⟩
      let φ : (↥({p.1, p.2} : Finset ι) → ℝ) → ℝ := fun f ↦ f i1 * f i2
      let ψ : (↥t' → ℝ) → ℝ := fun g ↦ (2 + ∑ k : ↥t', g k) ^ l
      have hcomp := (hs_indep.indepFun_finset₀ ({p.1, p.2} : Finset ι) t' hdisj
        fun k ↦ (hs k).aemeasurable).comp ((measurable_pi_apply i1).mul (measurable_pi_apply i2))
        (((Finset.measurable_sum Finset.univ fun k _ ↦
          measurable_pi_apply k).const_add 2).pow_const l)
      have hR : (fun ω ↦ ψ fun k ↦ s k.1 ω) = fun ω ↦ (2 + ∑ k ∈ t', s k ω) ^ l := by
        ext ω; dsimp only [ψ]; rw [Finset.univ_eq_attach, Finset.sum_attach t' (fun k ↦ s k ω)]
      change IndepFun (fun ω ↦ φ fun k ↦ s k.1 ω) (fun ω ↦ (2 + ∑ k ∈ t', s k ω) ^ l) μ
      rw [← hR]; exact hcomp
    have hpair_int : ∫ ω, s p.1 ω * s p.2 ω ∂μ = α ^ 2 := by
      rw [IndepFun.integral_fun_mul_eq_mul_integral (iIndepFun.indepFun hs_indep hpne)
        (hs p.1).aemeasurable.aestronglyMeasurable (hs p.2).aemeasurable.aestronglyMeasurable,
        (hs p.1).integral_eq, (hs p.2).integral_eq, sq]
    rw [integral_congr_ae hae, IndepFun.integral_fun_mul_eq_mul_integral hind
      ((hs p.1).aemeasurable.aestronglyMeasurable.mul (hs p.2).aemeasurable.aestronglyMeasurable)
      (((Finset.aestronglyMeasurable_fun_sum t' fun k _ ↦
        (hs k).aemeasurable.aestronglyMeasurable).const_add 2).pow l), hpair_int]
    congr 1
    have hexp : ∀ ω, (2 + ∑ k ∈ t', s k ω) ^ l = ∑ r ∈ Finset.range (l + 1),
        ((l.choose r : ℝ) * (2 : ℝ) ^ (l - r)) * (∑ k ∈ t', s k ω) ^ r := fun ω ↦ by
      rw [add_comm, add_pow]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    simp_rw [hexp]; rw [integral_finsetSum (Finset.range (l + 1)) fun r _ ↦
      (integrable_finset_sum_pow hs t' r).const_mul _]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcard' : #t' = #t - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpne.symm, hp2⟩),
        Finset.card_erase_of_mem hp1]; omega
    rw [integral_const_mul, integral_finset_sum_bernoulli_pow hs_indep hs t' r, hcard']
  have htotal : ∫ ω, (∑ k ∈ t, s k ω) ^ (l + 2) ∂μ =
      (∑ i ∈ t, ∫ ω, s i ω * (∑ k ∈ t, s k ω) ^ l ∂μ) +
        ∑ p ∈ t.offDiag, ∫ ω, s p.1 ω * s p.2 ω * (∑ k ∈ t, s k ω) ^ l ∂μ := by
    have hsplit_pow : ∀ ω, (∑ k ∈ t, s k ω) ^ (l + 2) =
        (∑ i ∈ t, s i ω * s i ω * (∑ k ∈ t, s k ω) ^ l) +
          ∑ p ∈ t.offDiag, s p.1 ω * s p.2 ω * (∑ k ∈ t, s k ω) ^ l := fun ω ↦ by
      rw [pow_add, pow_two, mul_comm ((∑ k ∈ t, s k ω) ^ l), Finset.sum_mul_sum, Finset.sum_mul]
      simp_rw [Finset.sum_mul]
      exact sum_split_diag_offDiag t fun i j ↦ s i ω * s j ω * (∑ k ∈ t, s k ω) ^ l
    simp_rw [hsplit_pow]
    rw [integral_add (integrable_finsetSum t fun i _ ↦ integrable_mul_mul_finset_sum_pow hs i i t l)
      (integrable_finsetSum t.offDiag fun p _ ↦ integrable_mul_mul_finset_sum_pow hs p.1 p.2 t l),
      integral_finsetSum t (fun i _ ↦ integrable_mul_mul_finset_sum_pow hs i i t l),
      integral_finsetSum t.offDiag (fun p _ ↦ integrable_mul_mul_finset_sum_pow hs p.1 p.2 t l)]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_)
    filter_upwards [(hs i).ae_eq_zero_or_one] with ω hω; rcases hω with h0 | h0 <;> simp [h0]
  have h2t : 2 ≤ #t := (Finset.card_pair hij) ▸
    Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hi₀, Finset.singleton_subset_iff.mpr hj₀⟩)
  have hdiag_sum : ∑ i ∈ t, ∫ ω, s i ω * (∑ k ∈ t, s k ω) ^ l ∂μ =
      ∑ m ∈ Finset.range (l + 3),
        (Nat.stirlingSecond (l + 1) m : ℝ) * ((#t).descFactorial m : ℝ) * α ^ m := by
    have hterm : ∀ i ∈ t, ∫ ω, s i ω * (∑ k ∈ t, s k ω) ^ l ∂μ =
        ∑ m ∈ Finset.Icc 1 (min (l + 1) (#t)), (Nat.stirlingSecond (l + 1) m : ℝ) *
          ((#t - 1).descFactorial (m - 1) : ℝ) * α ^ m := fun i hi ↦
      integral_mul_finset_sum_bernoulli_pow hs_indep hs hi l
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have h1 : ∑ m ∈ Finset.Icc 1 (min (l + 1) (#t)), (#t : ℝ) *
          ((Nat.stirlingSecond (l + 1) m : ℝ) * ((#t - 1).descFactorial (m - 1) : ℝ) * α ^ m) =
        ∑ m ∈ Finset.Icc 1 (min (l + 1) (#t)),
          (Nat.stirlingSecond (l + 1) m : ℝ) * ((#t).descFactorial m : ℝ) * α ^ m :=
      Finset.sum_congr rfl fun m hm ↦ by
        have hdesc := mul_pred_descFactorial_one (by omega : 1 ≤ #t) (Finset.mem_Icc.mp hm).1
        rw [← mul_assoc, ← mul_assoc, mul_comm (#t : ℝ), mul_assoc _ (#t : ℝ), hdesc]
    rw [h1]; refine Finset.sum_subset (fun m hm ↦ Finset.mem_range.mpr (by
      have := (Finset.mem_Icc.mp hm).2; omega)) fun m hm hnot ↦ ?_
    rw [Finset.mem_range] at hm; rw [Finset.mem_Icc] at hnot; push Not at hnot
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [Nat.stirlingSecond_succ_zero]
    · have hmin : min (l + 1) (#t) < m := hnot (Nat.pos_of_ne_zero hm0)
      rcases lt_or_ge l (m - 1) with _ | _
      · simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : l + 1 < m)]
      · simp [Nat.descFactorial_of_lt (by omega : #t < m)]
  have hoff_val : (#t : ℝ) * ((#t : ℝ) - 1) * C =
      (#t : ℝ) * ((#t : ℝ) - 1) * ∑ m ∈ Finset.Icc 2 (min (l + 2) (#t)),
        ((Nat.stirlingSecond (l + 2) m : ℝ) - (Nat.stirlingSecond (l + 1) m : ℝ)) *
          ((#t - 2).descFactorial (m - 2) : ℝ) * α ^ m := by
    have hcard_off : (t.offDiag.card : ℝ) = (#t : ℝ) * ((#t : ℝ) - 1) := by
      rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]; ring
    have hdiff : (#t : ℝ) * ((#t : ℝ) - 1) * C =
        ∫ ω, (∑ k ∈ t, s k ω) ^ (l + 2) ∂μ - ∑ i ∈ t, ∫ ω, s i ω * (∑ k ∈ t, s k ω) ^ l ∂μ := by
      rw [htotal, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_off]; ring
    rw [hdiff, integral_finset_sum_bernoulli_pow hs_indep hs t (l + 2), hdiag_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    have hsub_term :
        ∑ m ∈ Finset.Icc 2 (min (l + 2) (#t)), (#t : ℝ) * ((#t : ℝ) - 1) *
            (((Nat.stirlingSecond (l + 2) m : ℝ) - (Nat.stirlingSecond (l + 1) m : ℝ)) *
              ((#t - 2).descFactorial (m - 2) : ℝ) * α ^ m) =
          ∑ m ∈ Finset.Icc 2 (min (l + 2) (#t)),
            ((Nat.stirlingSecond (l + 2) m : ℝ) * ((#t).descFactorial m : ℝ) * α ^ m -
              (Nat.stirlingSecond (l + 1) m : ℝ) * ((#t).descFactorial m : ℝ) * α ^ m) :=
      Finset.sum_congr rfl fun m hm ↦ by
        have hdesc : (#t : ℝ) * ((#t : ℝ) - 1) * ((#t - 2).descFactorial (m - 2) : ℝ) =
            ((#t).descFactorial m : ℝ) := by
          rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ #t)]
          exact_mod_cast mul_pred_descFactorial_two h2t (Finset.mem_Icc.mp hm).1
        calc (#t : ℝ) * ((#t : ℝ) - 1) *
              (((Nat.stirlingSecond (l + 2) m : ℝ) - (Nat.stirlingSecond (l + 1) m : ℝ)) *
                ((#t - 2).descFactorial (m - 2) : ℝ) * α ^ m)
            = (#t : ℝ) * ((#t : ℝ) - 1) * ((#t - 2).descFactorial (m - 2) : ℝ) *
                ((Nat.stirlingSecond (l + 2) m : ℝ) - (Nat.stirlingSecond (l + 1) m : ℝ)) *
                α ^ m := by ring
          _ = _ := by rw [hdesc]; ring
    rw [hsub_term]; symm; refine Finset.sum_subset (fun m hm ↦ Finset.mem_range.mpr (by
      have := (Finset.mem_Icc.mp hm).2; omega)) fun m hm hnot ↦ ?_
    rw [Finset.mem_range] at hm; rw [Finset.mem_Icc] at hnot; push Not at hnot
    rcases lt_trichotomy m 1 with hm0 | rfl | hm2
    · have : m = 0 := by omega
      subst this; simp [Nat.stirlingSecond_succ_zero]
    · simp [Nat.stirlingSecond_one_right]
    · have hmin : min (l + 2) (#t) < m := hnot hm2
      simp [Nat.descFactorial_of_lt (by omega : #t < m)]
  have hne0 : (#t : ℝ) * ((#t : ℝ) - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (sub_ne_zero.mpr (by exact_mod_cast (by omega : #t ≠ 1)))
  rw [hconst ⟨i₀, j₀⟩ (Finset.mem_offDiag.mpr ⟨hi₀, hj₀, hij⟩)]
  exact mul_left_cancel₀ hne0 hoff_val

/-- General Stirling formula for $\mathbf{E}[S^l]$ over `Finset.range (l + 1)`, valid for every
$l \in \mathbb{N}$ under uniform weights. -/
theorem integral_uniform_weightedDenominator_pow_eq_stirling_range [Fintype ι]
    [IsProbabilityMeasure μ] (hs_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (l : ℕ) :
    ∫ ω, weightedDenominator (uniformWeight ι) s ω ^ l ∂μ =
      (1 / (Fintype.card ι : ℝ) ^ l) *
        ∑ m ∈ Finset.range (l + 1),
          (Nat.stirlingSecond l m : ℝ) * ((Fintype.card ι).descFactorial m : ℝ) * α ^ m := by
  have hpoint : ∀ ω, weightedDenominator (uniformWeight ι) s ω ^ l =
      (1 / (Fintype.card ι : ℝ) ^ l) * (∑ i : ι, s i ω) ^ l := fun ω ↦ by
    simp only [weightedDenominator_apply, uniformWeight_apply, ← Finset.mul_sum, mul_pow,
      one_div, inv_pow]
  simp_rw [hpoint, integral_const_mul]
  rw [integral_finset_sum_bernoulli_pow hs_indep hs Finset.univ l, Finset.card_univ]

/-- General Stirling falling-factorial formula for $\mathbf{E}[S^l]$ under uniform weights for
$l \ge 1$. -/
theorem integral_uniform_weightedDenominator_pow_eq_stirling_descFactorial [Fintype ι]
    [IsProbabilityMeasure μ] (hs_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) {l : ℕ} (hl : 1 ≤ l) :
    ∫ ω, weightedDenominator (uniformWeight ι) s ω ^ l ∂μ =
      (1 / (Fintype.card ι : ℝ) ^ l) *
        ∑ m ∈ Finset.Icc 1 (min l (Fintype.card ι)),
          (Nat.stirlingSecond l m : ℝ) * ((Fintype.card ι).descFactorial m : ℝ) * α ^ m := by
  rw [integral_uniform_weightedDenominator_pow_eq_stirling_range hs_indep hs l]; congr 1; symm
  refine Finset.sum_subset (fun m hm ↦ Finset.mem_range.mpr (by
    have := (Finset.mem_Icc.mp hm).2; omega)) fun m hm hnot ↦ ?_
  rw [Finset.mem_range] at hm; rw [Finset.mem_Icc] at hnot; push Not at hnot
  rcases eq_or_ne m 0 with rfl | hm0
  · obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    simp [Nat.stirlingSecond_succ_zero]
  · have hmin : min l (Fintype.card ι) < m := hnot (Nat.pos_of_ne_zero hm0)
    simp [Nat.descFactorial_of_lt (by omega : Fintype.card ι < m)]

/-- Exact Stirling factorial-quotient formula for $\mathbf{E}[S^l]$ under uniform weights for
$l \ge 1$. -/
theorem integral_uniform_weightedDenominator_pow_eq_stirling [Fintype ι]
    [IsProbabilityMeasure μ] (hs_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) {l : ℕ} (hl : 1 ≤ l) :
    ∫ ω, weightedDenominator (uniformWeight ι) s ω ^ l ∂μ =
      (1 / (Fintype.card ι : ℝ) ^ l) *
        ∑ m ∈ Finset.Icc 1 (min l (Fintype.card ι)),
          (Nat.stirlingSecond l m : ℝ) *
            ((Fintype.card ι).factorial : ℝ) / ((Fintype.card ι - m).factorial : ℝ) * α ^ m := by
  rw [integral_uniform_weightedDenominator_pow_eq_stirling_descFactorial hs_indep hs hl]
  refine congrArg _ (Finset.sum_congr rfl fun m hm ↦ ?_)
  rw [descFactorial_cast_eq_factorial_div (le_trans (Finset.mem_Icc.mp hm).2 (min_le_right _ _)),
    mul_div_assoc']

/-- Stirling falling-factorial formula for $\mathbf{E}[R S^l]$ under uniform weights. -/
theorem integral_uniform_weightedNumerator_mul_pow_eq_stirling_descFactorial [Fintype ι]
    [IsProbabilityMeasure μ] (hs_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, Integrable (r i) μ)
    (hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ) (l : ℕ) :
    ∫ ω, weightedNumerator (uniformWeight ι) s r ω *
        weightedDenominator (uniformWeight ι) s ω ^ l ∂μ =
      (1 / (Fintype.card ι : ℝ) ^ (l + 1)) * (∑ i : ι, ∫ ω, r i ω ∂μ) *
        ∑ m ∈ Finset.Icc 1 (min (l + 1) (Fintype.card ι)),
          (Nat.stirlingSecond (l + 1) m : ℝ) *
            ((Fintype.card ι - 1).descFactorial (m - 1) : ℝ) * α ^ m := by
  rw [uniform_weightedNumerator_mul_pow_eq hs hr hrs l]
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      (∫ ω, r i ω ∂μ) * ∫ ω, s i ω * (∑ j : ι, s j ω) ^ l ∂μ =
        (∫ ω, r i ω ∂μ) * ∑ m ∈ Finset.Icc 1 (min (l + 1) (Fintype.card ι)),
          (Nat.stirlingSecond (l + 1) m : ℝ) *
            ((Fintype.card ι - 1).descFactorial (m - 1) : ℝ) * α ^ m := fun i _ ↦ by
    rw [integral_mul_finset_sum_bernoulli_pow hs_indep hs (Finset.mem_univ i) l, Finset.card_univ]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, mul_assoc]

/-- Intermediate Stirling formula for $\mathbf{E}[R S^l]$ retaining the $1 / |\iota|$ factor
before canceling into $(|\iota| - 1)!$. -/
theorem integral_uniform_weightedNumerator_mul_pow_eq_stirling_div_card [Fintype ι] [Nonempty ι]
    [IsProbabilityMeasure μ] (hs_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, Integrable (r i) μ)
    (hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ) (l : ℕ) :
    ∫ ω, weightedNumerator (uniformWeight ι) s r ω *
        weightedDenominator (uniformWeight ι) s ω ^ l ∂μ =
      (1 / (Fintype.card ι : ℝ) ^ (l + 1)) * (∑ i : ι, ∫ ω, r i ω ∂μ) *
        ∑ m ∈ Finset.Icc 1 (min (l + 1) (Fintype.card ι)),
          (1 / (Fintype.card ι : ℝ)) * (Nat.stirlingSecond (l + 1) m : ℝ) *
            ((Fintype.card ι).factorial : ℝ) / ((Fintype.card ι - m).factorial : ℝ) * α ^ m := by
  rw [integral_uniform_weightedNumerator_mul_pow_eq_stirling_descFactorial hs_indep hs hr hrs l]
  refine congrArg _ (Finset.sum_congr rfl fun m hm ↦ ?_)
  have hmN : m ≤ Fintype.card ι := le_trans (Finset.mem_Icc.mp hm).2 (min_le_right _ _)
  have hdesc := mul_pred_descFactorial_one (Fintype.card_pos (α := ι)) (Finset.mem_Icc.mp hm).1
  have hN0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := ι))
  rw [← mul_left_cancel_iff_of_pos (by positivity : (0 : ℝ) < Fintype.card ι)]
  calc (Fintype.card ι : ℝ) * ((Nat.stirlingSecond (l + 1) m : ℝ) *
        ((Fintype.card ι - 1).descFactorial (m - 1) : ℝ) * α ^ m)
      = (Nat.stirlingSecond (l + 1) m : ℝ) * ((Fintype.card ι).descFactorial m : ℝ) * α ^ m := by
        rw [← hdesc]; ring
    _ = _ := by rw [descFactorial_cast_eq_factorial_div hmN]; field_simp [hN0]

/-- Simplified Stirling factorial-quotient formula for $\mathbf{E}[R S^l]$ under uniform weights.
-/
theorem integral_uniform_weightedNumerator_mul_pow_eq_stirling [Fintype ι]
    [IsProbabilityMeasure μ] (hs_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, Integrable (r i) μ)
    (hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ) (l : ℕ) :
    ∫ ω, weightedNumerator (uniformWeight ι) s r ω *
        weightedDenominator (uniformWeight ι) s ω ^ l ∂μ =
      (1 / (Fintype.card ι : ℝ) ^ (l + 1)) * (∑ i : ι, ∫ ω, r i ω ∂μ) *
        ∑ m ∈ Finset.Icc 1 (min (l + 1) (Fintype.card ι)),
          (Nat.stirlingSecond (l + 1) m : ℝ) *
            (((Fintype.card ι - 1).factorial : ℝ) / ((Fintype.card ι - m).factorial : ℝ)) *
              α ^ m := by
  rw [integral_uniform_weightedNumerator_mul_pow_eq_stirling_descFactorial hs_indep hs hr hrs l]
  refine congrArg _ (Finset.sum_congr rfl fun m hm ↦ ?_)
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmN : m ≤ Fintype.card ι := le_trans (Finset.mem_Icc.mp hm).2 (min_le_right _ _)
  rw [descFactorial_cast_eq_factorial_div (Nat.sub_le_sub_right hmN 1),
    show Fintype.card ι - 1 - (m - 1) = Fintype.card ι - m by omega]

/-- Factorization $\mathbf{E}[R S^l] = \bigl(|\iota|^{-1} \sum_i \mathbf{E}[r_i]\bigr)
\mathbf{E}[S^{l+1}]$ under uniform weights. -/
theorem integral_uniform_weightedNumerator_mul_pow_eq_mean_mul [Fintype ι] [Nonempty ι]
    [IsProbabilityMeasure μ] (hs_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, Integrable (r i) μ)
    (hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ) (l : ℕ) :
    ∫ ω, weightedNumerator (uniformWeight ι) s r ω *
        weightedDenominator (uniformWeight ι) s ω ^ l ∂μ =
      ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∫ ω, r i ω ∂μ) *
        ∫ ω, weightedDenominator (uniformWeight ι) s ω ^ (l + 1) ∂μ := by
  rw [integral_uniform_weightedNumerator_mul_pow_eq_stirling_descFactorial hs_indep hs hr hrs l,
    integral_uniform_weightedDenominator_pow_eq_stirling_descFactorial hs_indep hs (Nat.succ_pos l)]
  have hsum : (Fintype.card ι : ℝ) * ∑ m ∈ Finset.Icc 1 (min (l + 1) (Fintype.card ι)),
      (Nat.stirlingSecond (l + 1) m : ℝ) *
        ((Fintype.card ι - 1).descFactorial (m - 1) : ℝ) * α ^ m =
      ∑ m ∈ Finset.Icc 1 (min (l + 1) (Fintype.card ι)),
        (Nat.stirlingSecond (l + 1) m : ℝ) * ((Fintype.card ι).descFactorial m : ℝ) * α ^ m := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hdesc := mul_pred_descFactorial_one (Fintype.card_pos (α := ι)) (Finset.mem_Icc.mp hm).1
    rw [← mul_assoc, ← mul_assoc, mul_comm (Fintype.card ι : ℝ),
      mul_assoc _ (Fintype.card ι : ℝ), hdesc]
  rw [← hsum]; field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := ι))]

/-- Coefficient of $\alpha^m$ in $\mathbf{E}[S^l]$ under uniform weights on $N$ sites. -/
noncomputable def uniformDenomPowCoeff (N l m : ℕ) : ℝ :=
  (1 / (N : ℝ) ^ l) * (Nat.stirlingSecond l m : ℝ) * (N.descFactorial m : ℝ)

/-- Definitional equation for `uniformDenomPowCoeff`. -/
theorem uniformDenomPowCoeff_def (N l m : ℕ) :
    uniformDenomPowCoeff N l m =
      (1 / (N : ℝ) ^ l) * (Nat.stirlingSecond l m : ℝ) * (N.descFactorial m : ℝ) := by rfl

/-- Factorial-quotient representation of `uniformDenomPowCoeff` for $m \le N$. -/
theorem uniformDenomPowCoeff_eq_factorial_div {N l m : ℕ} (hmN : m ≤ N) :
    uniformDenomPowCoeff N l m = (1 / (N : ℝ) ^ l) * (Nat.stirlingSecond l m : ℝ) *
      ((N.factorial : ℝ) / ((N - m).factorial : ℝ)) := by
  rw [uniformDenomPowCoeff_def, descFactorial_cast_eq_factorial_div hmN]

/-- Coefficient of $(\mathbf{E} r_i) \alpha^m$ in $\mathbf{E}[R S^l]$ under uniform weights on
$N$ sites. -/
noncomputable def uniformNumDenomCoeff (N l m : ℕ) : ℝ :=
  (1 / (N : ℝ) ^ (l + 1)) * (Nat.stirlingSecond (l + 1) m : ℝ) *
    ((N - 1).descFactorial (m - 1) : ℝ)

/-- Definitional equation for `uniformNumDenomCoeff`. -/
theorem uniformNumDenomCoeff_def (N l m : ℕ) :
    uniformNumDenomCoeff N l m = (1 / (N : ℝ) ^ (l + 1)) * (Nat.stirlingSecond (l + 1) m : ℝ) *
      ((N - 1).descFactorial (m - 1) : ℝ) := by rfl

/-- Factorial-quotient representation of `uniformNumDenomCoeff` for $1 \le m \le N$. -/
theorem uniformNumDenomCoeff_eq_factorial_div {N l m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    uniformNumDenomCoeff N l m = (1 / (N : ℝ) ^ (l + 1)) * (Nat.stirlingSecond (l + 1) m : ℝ) *
      (((N - 1).factorial : ℝ) / ((N - m).factorial : ℝ)) := by
  rw [uniformNumDenomCoeff_def, descFactorial_cast_eq_factorial_div (Nat.sub_le_sub_right hmN 1),
    show N - 1 - (m - 1) = N - m by omega]

/-- Diagonal coefficient $a_m^{(l)}$ of $(\mathbf{E} r_i^2) \alpha^m$ in $\mathbf{E}[R^2 S^l]$
under uniform weights on $N$ sites. -/
noncomputable def uniformDiagCoeff (N l m : ℕ) : ℝ :=
  (1 / (N : ℝ) ^ (l + 2)) * (Nat.stirlingSecond (l + 1) m : ℝ) *
    ((N - 1).descFactorial (m - 1) : ℝ)

/-- Definitional equation for `uniformDiagCoeff`. -/
theorem uniformDiagCoeff_def (N l m : ℕ) :
    uniformDiagCoeff N l m = (1 / (N : ℝ) ^ (l + 2)) * (Nat.stirlingSecond (l + 1) m : ℝ) *
      ((N - 1).descFactorial (m - 1) : ℝ) := by rfl

/-- Factorial-quotient representation of `uniformDiagCoeff` for $1 \le m \le N$. -/
theorem uniformDiagCoeff_eq_factorial_div {N l m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    uniformDiagCoeff N l m = (1 / (N : ℝ) ^ (l + 2)) * (Nat.stirlingSecond (l + 1) m : ℝ) *
      (((N - 1).factorial : ℝ) / ((N - m).factorial : ℝ)) := by
  rw [uniformDiagCoeff_def, descFactorial_cast_eq_factorial_div (Nat.sub_le_sub_right hmN 1),
    show N - 1 - (m - 1) = N - m by omega]

/-- Off-diagonal coefficient $b_m^{(l)}$ of $(\mathbf{E} r_i r_j) \alpha^m$ ($i \neq j$) in
$\mathbf{E}[R^2 S^l]$ under uniform weights on $N$ sites. -/
noncomputable def uniformOffDiagCoeff (N l m : ℕ) : ℝ :=
  (1 / (N : ℝ) ^ (l + 2)) *
    ((Nat.stirlingSecond (l + 2) m : ℝ) - (Nat.stirlingSecond (l + 1) m : ℝ)) *
    ((N - 2).descFactorial (m - 2) : ℝ)

/-- Definitional equation for `uniformOffDiagCoeff`. -/
theorem uniformOffDiagCoeff_def (N l m : ℕ) :
    uniformOffDiagCoeff N l m = (1 / (N : ℝ) ^ (l + 2)) *
      ((Nat.stirlingSecond (l + 2) m : ℝ) - (Nat.stirlingSecond (l + 1) m : ℝ)) *
      ((N - 2).descFactorial (m - 2) : ℝ) := by rfl

/-- `uniformOffDiagCoeff N l 0 = 0`. -/
@[simp, grind =] theorem uniformOffDiagCoeff_zero (N l : ℕ) : uniformOffDiagCoeff N l 0 = 0 := by
  simp [uniformOffDiagCoeff_def, Nat.stirlingSecond_succ_zero]

/-- `uniformOffDiagCoeff N l 1 = 0`. -/
@[simp, grind =] theorem uniformOffDiagCoeff_one (N l : ℕ) : uniformOffDiagCoeff N l 1 = 0 := by
  simp [uniformOffDiagCoeff_def, Nat.stirlingSecond_one_right]

/-- Factorial-quotient representation of `uniformOffDiagCoeff` for $2 \le N$ and $1 \le m \le N$.
-/
theorem uniformOffDiagCoeff_eq_factorial_div {N l m : ℕ} (hN : 2 ≤ N) (hm1 : 1 ≤ m)
    (hmN : m ≤ N) :
    uniformOffDiagCoeff N l m =
      (1 / (N : ℝ) ^ (l + 2)) * (((N - 2).factorial : ℝ) / ((N - m).factorial : ℝ)) *
        ((Nat.stirlingSecond (l + 2) m : ℝ) - (Nat.stirlingSecond (l + 1) m : ℝ)) := by
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · simp [uniformOffDiagCoeff_one, Nat.stirlingSecond_one_right]
  · rw [uniformOffDiagCoeff_def, descFactorial_cast_eq_factorial_div (by omega : m - 2 ≤ N - 2),
      show N - 2 - (m - 2) = N - m by omega]; ring

/-- Combinatorial partition identity relating diagonal and off-diagonal coefficients in
$\mathbf{E}[R^2 S^l]$:
$N a_m^{(l)} + 2 \binom{N}{2} b_m^{(l)} =
\frac{1}{N^{l+2}} \genfrac{\{}{\}}{0pt}{}{l+2}{m} \binom{N}{m} m!$ for $1 \le m$. -/
theorem uniformDiagCoeff_add_offDiagCoeff {N l m : ℕ} (hm1 : 1 ≤ m) :
    (N : ℝ) * uniformDiagCoeff N l m + 2 * (N.choose 2 : ℝ) * uniformOffDiagCoeff N l m =
      (1 / (N : ℝ) ^ (l + 2)) * (Nat.stirlingSecond (l + 2) m : ℝ) *
        (N.choose m : ℝ) * (m.factorial : ℝ) := by
  have h2choose : 2 * (N.choose 2 : ℝ) = (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * N.choose 2 = N * (N - 1) by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd)
  have hdiag : (N : ℝ) * uniformDiagCoeff N l m =
      (1 / (N : ℝ) ^ (l + 2)) * (Nat.stirlingSecond (l + 1) m : ℝ) * (N.descFactorial m : ℝ) := by
    rw [uniformDiagCoeff_def]; rcases eq_or_ne N 0 with rfl | hN0
    · simp
    · rw [mul_assoc, mul_comm (N : ℝ), ← mul_assoc,
        mul_assoc _ ((N - 1).descFactorial (m - 1) : ℝ),
        mul_comm ((N - 1).descFactorial (m - 1) : ℝ),
        mul_pred_descFactorial_one (Nat.pos_of_ne_zero hN0) hm1]
  have hoff : 2 * (N.choose 2 : ℝ) * uniformOffDiagCoeff N l m =
      (1 / (N : ℝ) ^ (l + 2)) *
        ((Nat.stirlingSecond (l + 2) m : ℝ) - (Nat.stirlingSecond (l + 1) m : ℝ)) *
        (N.descFactorial m : ℝ) := by
    rcases lt_trichotomy N 1 with hN0 | rfl | hN2
    · have : N = 0 := by omega
      subst this; simp [Nat.descFactorial_of_lt (by omega : 0 < m)]
    · simp only [Nat.choose_eq_zero_of_lt (by norm_num : 1 < 2), Nat.cast_zero, mul_zero, zero_mul]
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · simp [Nat.stirlingSecond_one_right]
      · simp [Nat.descFactorial_of_lt (by omega : 1 < m)]
    · rcases eq_or_lt_of_le hm1 with rfl | hm2
      · simp [uniformOffDiagCoeff_one, Nat.stirlingSecond_one_right]
      · have hdesc_r : (N : ℝ) * ((N - 1 : ℕ) : ℝ) * ((N - 2).descFactorial (m - 2) : ℝ) =
            (N.descFactorial m : ℝ) := by exact_mod_cast mul_pred_descFactorial_two hN2 hm2
        rw [h2choose, uniformOffDiagCoeff_def]
        calc (N : ℝ) * ((N - 1 : ℕ) : ℝ) * (1 / (N : ℝ) ^ (l + 2) *
              ((Nat.stirlingSecond (l + 2) m : ℝ) - (Nat.stirlingSecond (l + 1) m : ℝ)) *
              ((N - 2).descFactorial (m - 2) : ℝ))
            = 1 / (N : ℝ) ^ (l + 2) *
                ((Nat.stirlingSecond (l + 2) m : ℝ) - (Nat.stirlingSecond (l + 1) m : ℝ)) *
                ((N : ℝ) * ((N - 1 : ℕ) : ℝ) * ((N - 2).descFactorial (m - 2) : ℝ)) := by ring
          _ = _ := by rw [hdesc_r]
  have hd : (N.choose m : ℝ) * (m.factorial : ℝ) = (N.descFactorial m : ℝ) := by
    exact_mod_cast (mul_comm m.factorial (N.choose m) ▸
      Nat.descFactorial_eq_factorial_mul_choose N m).symm
  rw [hdiag, hoff, mul_assoc _ (N.choose m : ℝ), hd]; ring

/-- General Stirling falling-factorial formula for $\mathbf{E}[R^2 S^l]$ under uniform weights. -/
theorem integral_uniform_weightedNumerator_sq_mul_pow_eq_stirling_descFactorial [Fintype ι]
    [IsProbabilityMeasure μ] (hs_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, MemLp (r i) 2 μ)
    (hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ) (l : ℕ) :
    ∫ ω, weightedNumerator (uniformWeight ι) s r ω ^ 2 *
        weightedDenominator (uniformWeight ι) s ω ^ l ∂μ =
      (1 / (Fintype.card ι : ℝ) ^ (l + 2)) * (∑ i : ι, ∫ ω, r i ω ^ 2 ∂μ) *
        (∑ m ∈ Finset.Icc 1 (min (l + 1) (Fintype.card ι)),
          (Nat.stirlingSecond (l + 1) m : ℝ) *
            ((Fintype.card ι - 1).descFactorial (m - 1) : ℝ) * α ^ m) +
      (1 / (Fintype.card ι : ℝ) ^ (l + 2)) *
        (∑ p ∈ (Finset.univ : Finset ι).offDiag, ∫ ω, r p.1 ω * r p.2 ω ∂μ) *
        (∑ m ∈ Finset.Icc 2 (min (l + 2) (Fintype.card ι)),
          ((Fintype.card ι - 2).descFactorial (m - 2) : ℝ) *
            ((Nat.stirlingSecond (l + 2) m : ℝ) - (Nat.stirlingSecond (l + 1) m : ℝ)) *
              α ^ m) := by
  rw [uniform_weightedNumerator_sq_mul_pow_eq hs hr hrs l]
  have hdiag : ∀ i ∈ (Finset.univ : Finset ι),
      (∫ ω, r i ω ^ 2 ∂μ) * ∫ ω, s i ω * s i ω * (∑ m : ι, s m ω) ^ l ∂μ =
        (∫ ω, r i ω ^ 2 ∂μ) * ∑ m ∈ Finset.Icc 1 (min (l + 1) (Fintype.card ι)),
          (Nat.stirlingSecond (l + 1) m : ℝ) *
            ((Fintype.card ι - 1).descFactorial (m - 1) : ℝ) * α ^ m := fun i _ ↦ by
    have hae : (fun ω ↦ s i ω * s i ω * (∑ m : ι, s m ω) ^ l) =ᵐ[μ]
        (fun ω ↦ s i ω * (∑ m : ι, s m ω) ^ l) := by
      filter_upwards [(hs i).ae_eq_zero_or_one] with ω hω; rcases hω with h0 | h0 <;> simp [h0]
    rw [integral_congr_ae hae,
      integral_mul_finset_sum_bernoulli_pow hs_indep hs (Finset.mem_univ i) l, Finset.card_univ]
  have hoff : ∀ p ∈ (Finset.univ : Finset ι).offDiag,
      (∫ ω, r p.1 ω * r p.2 ω ∂μ) * ∫ ω, s p.1 ω * s p.2 ω * (∑ m : ι, s m ω) ^ l ∂μ =
        (∫ ω, r p.1 ω * r p.2 ω ∂μ) * ∑ m ∈ Finset.Icc 2 (min (l + 2) (Fintype.card ι)),
          ((Fintype.card ι - 2).descFactorial (m - 2) : ℝ) *
            ((Nat.stirlingSecond (l + 2) m : ℝ) - (Nat.stirlingSecond (l + 1) m : ℝ)) *
              α ^ m := fun p hp ↦ by
    rw [integral_mul_mul_finset_sum_bernoulli_pow hs_indep hs (Finset.mem_univ p.1)
      (Finset.mem_univ p.2) (Finset.mem_offDiag.mp hp).2.2 l, Finset.card_univ]
    exact congrArg _ (Finset.sum_congr rfl fun m _ ↦ by ring)
  rw [Finset.sum_congr rfl hdiag, ← Finset.sum_mul, Finset.sum_congr rfl hoff, ← Finset.sum_mul]
  ring

/-- Exact Stirling factorial-quotient formula for $\mathbf{E}[R^2 S^l]$ under uniform weights. -/
theorem integral_uniform_weightedNumerator_sq_mul_pow_eq_stirling [Fintype ι]
    [IsProbabilityMeasure μ] (hs_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, MemLp (r i) 2 μ)
    (hrs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ) (l : ℕ) :
    ∫ ω, weightedNumerator (uniformWeight ι) s r ω ^ 2 *
        weightedDenominator (uniformWeight ι) s ω ^ l ∂μ =
      (1 / (Fintype.card ι : ℝ) ^ (l + 2)) * (∑ i : ι, ∫ ω, r i ω ^ 2 ∂μ) *
        (∑ m ∈ Finset.Icc 1 (min (l + 1) (Fintype.card ι)),
          (Nat.stirlingSecond (l + 1) m : ℝ) *
            (((Fintype.card ι - 1).factorial : ℝ) / ((Fintype.card ι - m).factorial : ℝ)) *
              α ^ m) +
      (1 / (Fintype.card ι : ℝ) ^ (l + 2)) *
        (∑ p ∈ (Finset.univ : Finset ι).offDiag, ∫ ω, r p.1 ω * r p.2 ω ∂μ) *
        (∑ m ∈ Finset.Icc 1 (min (l + 2) (Fintype.card ι)),
          (((Fintype.card ι - 2).factorial : ℝ) / ((Fintype.card ι - m).factorial : ℝ)) *
            ((Nat.stirlingSecond (l + 2) m : ℝ) - (Nat.stirlingSecond (l + 1) m : ℝ)) *
              α ^ m) := by
  rw [integral_uniform_weightedNumerator_sq_mul_pow_eq_stirling_descFactorial hs_indep hs hr hrs l]
  have h1 : ∑ m ∈ Finset.Icc 1 (min (l + 1) (Fintype.card ι)), (Nat.stirlingSecond (l + 1) m : ℝ) *
        ((Fintype.card ι - 1).descFactorial (m - 1) : ℝ) * α ^ m =
      ∑ m ∈ Finset.Icc 1 (min (l + 1) (Fintype.card ι)), (Nat.stirlingSecond (l + 1) m : ℝ) *
        (((Fintype.card ι - 1).factorial : ℝ) / ((Fintype.card ι - m).factorial : ℝ)) * α ^ m :=
    Finset.sum_congr rfl fun m hm ↦ by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmN : m ≤ Fintype.card ι := le_trans (Finset.mem_Icc.mp hm).2 (min_le_right _ _)
      rw [descFactorial_cast_eq_factorial_div (Nat.sub_le_sub_right hmN 1),
        show Fintype.card ι - 1 - (m - 1) = Fintype.card ι - m by omega]
  rw [h1]; congr 1
  rcases lt_or_ge (Fintype.card ι) 2 with hcard1 | _
  · simp [offDiag_eq_empty_of_card_lt_two hcard1]
  · congr 1
    have hIcc : Finset.Icc 1 (min (l + 2) (Fintype.card ι)) =
        insert 1 (Finset.Icc 2 (min (l + 2) (Fintype.card ι))) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.stirlingSecond_one_right,
      Nat.stirlingSecond_one_right]
    simp only [Nat.cast_one, sub_self, mul_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ Fintype.card ι := le_trans (Finset.mem_Icc.mp hm).2 (min_le_right _ _)
    rw [descFactorial_cast_eq_factorial_div (by omega : m - 2 ≤ Fintype.card ι - 2),
      show Fintype.card ι - 2 - (m - 2) = Fintype.card ι - m by omega]

/-- Explicit evaluations of `uniformDenomPowCoeff N l m` for $1 \le l \le 4$, $1 \le m \le l$,
and $1 \le N$. -/
theorem uniformDenomPowCoeff_table_three {N : ℕ} (hN : 1 ≤ N) :
    uniformDenomPowCoeff N 1 1 = 1 ∧ uniformDenomPowCoeff N 2 1 = 1 / (N : ℝ) ∧
    uniformDenomPowCoeff N 2 2 = ((N : ℝ) - 1) / (N : ℝ) ∧
    uniformDenomPowCoeff N 3 1 = 1 / (N : ℝ) ^ 2 ∧
    uniformDenomPowCoeff N 3 2 = 3 * ((N : ℝ) - 1) / (N : ℝ) ^ 2 ∧
    uniformDenomPowCoeff N 3 3 = ((N : ℝ) - 1) * ((N : ℝ) - 2) / (N : ℝ) ^ 2 ∧
    uniformDenomPowCoeff N 4 1 = 1 / (N : ℝ) ^ 3 ∧
    uniformDenomPowCoeff N 4 2 = 7 * ((N : ℝ) - 1) / (N : ℝ) ^ 3 ∧
    uniformDenomPowCoeff N 4 3 = 6 * ((N : ℝ) - 1) * ((N : ℝ) - 2) / (N : ℝ) ^ 3 ∧
    uniformDenomPowCoeff N 4 4 =
      ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) / (N : ℝ) ^ 3 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [uniformDenomPowCoeff_def, descFactorial_one_cast, descFactorial_two_cast,
    descFactorial_three_cast, descFactorial_four_cast]
  have hS := stirlingSecond_table_seven
  simp only [hS.1.1, hS.2.1.1, hS.2.1.2.1, hS.2.2.1.1, hS.2.2.1.2.1, hS.2.2.1.2.2.1,
    hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2]
  refine ⟨by simp; field_simp [hNr], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    field_simp [hNr] <;> ring

/-- Explicit evaluations of `uniformNumDenomCoeff N l m` for $0 \le l \le 3$, $1 \le m \le l + 1$,
and $1 \le N$. -/
theorem uniformNumDenomCoeff_table_four {N : ℕ} (hN : 1 ≤ N) :
    uniformNumDenomCoeff N 0 1 = 1 / (N : ℝ) ∧ uniformNumDenomCoeff N 1 1 = 1 / (N : ℝ) ^ 2 ∧
    uniformNumDenomCoeff N 1 2 = ((N : ℝ) - 1) / (N : ℝ) ^ 2 ∧
    uniformNumDenomCoeff N 2 1 = 1 / (N : ℝ) ^ 3 ∧
    uniformNumDenomCoeff N 2 2 = 3 * ((N : ℝ) - 1) / (N : ℝ) ^ 3 ∧
    uniformNumDenomCoeff N 2 3 = ((N : ℝ) - 1) * ((N : ℝ) - 2) / (N : ℝ) ^ 3 ∧
    uniformNumDenomCoeff N 3 1 = 1 / (N : ℝ) ^ 4 ∧
    uniformNumDenomCoeff N 3 2 = 7 * ((N : ℝ) - 1) / (N : ℝ) ^ 4 ∧
    uniformNumDenomCoeff N 3 3 = 6 * ((N : ℝ) - 1) * ((N : ℝ) - 2) / (N : ℝ) ^ 4 ∧
    uniformNumDenomCoeff N 3 4 =
      ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) / (N : ℝ) ^ 4 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simp [Nat.cast_sub hN]
  simp only [uniformNumDenomCoeff_def, Nat.sub_self, Nat.descFactorial_zero,
    show 2 - 1 = 1 by rfl, show 3 - 1 = 2 by rfl, show 4 - 1 = 3 by rfl,
    descFactorial_one_cast, descFactorial_two_cast, descFactorial_three_cast, hcast]
  have hS := stirlingSecond_table_seven
  simp only [hS.1.1, hS.2.1.1, hS.2.1.2.1, hS.2.2.1.1, hS.2.2.1.2.1, hS.2.2.1.2.2.1,
    hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hNr] <;> ring

/-- Explicit evaluations of `uniformDiagCoeff N l m` for $0 \le l \le 3$, $1 \le m \le l + 1$, and
$1 \le N$. -/
theorem uniformDiagCoeff_table_five {N : ℕ} (hN : 1 ≤ N) :
    uniformDiagCoeff N 0 1 = 1 / (N : ℝ) ^ 2 ∧ uniformDiagCoeff N 1 1 = 1 / (N : ℝ) ^ 3 ∧
    uniformDiagCoeff N 1 2 = ((N : ℝ) - 1) / (N : ℝ) ^ 3 ∧
    uniformDiagCoeff N 2 1 = 1 / (N : ℝ) ^ 4 ∧
    uniformDiagCoeff N 2 2 = 3 * ((N : ℝ) - 1) / (N : ℝ) ^ 4 ∧
    uniformDiagCoeff N 2 3 = ((N : ℝ) - 1) * ((N : ℝ) - 2) / (N : ℝ) ^ 4 ∧
    uniformDiagCoeff N 3 1 = 1 / (N : ℝ) ^ 5 ∧
    uniformDiagCoeff N 3 2 = 7 * ((N : ℝ) - 1) / (N : ℝ) ^ 5 ∧
    uniformDiagCoeff N 3 3 = 6 * ((N : ℝ) - 1) * ((N : ℝ) - 2) / (N : ℝ) ^ 5 ∧
    uniformDiagCoeff N 3 4 =
      ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) / (N : ℝ) ^ 5 := by
  have hinv : ∀ l m, uniformDiagCoeff N l m = (N : ℝ)⁻¹ * uniformNumDenomCoeff N l m :=
    fun l m ↦ by simp [uniformDiagCoeff_def, uniformNumDenomCoeff_def, pow_succ]; ring
  have h4 := uniformNumDenomCoeff_table_four hN
  simp only [hinv, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2.1, h4.2.2.2.2.2.1,
    h4.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Explicit evaluations of `uniformOffDiagCoeff N l m` for $0 \le l \le 2$, $1 \le m \le l + 2$,
and $2 \le N$. -/
theorem uniformOffDiagCoeff_table_six {N : ℕ} (hN : 2 ≤ N) :
    uniformOffDiagCoeff N 0 1 = 0 ∧ uniformOffDiagCoeff N 0 2 = 1 / (N : ℝ) ^ 2 ∧
    uniformOffDiagCoeff N 1 1 = 0 ∧ uniformOffDiagCoeff N 1 2 = 2 / (N : ℝ) ^ 3 ∧
    uniformOffDiagCoeff N 1 3 = ((N : ℝ) - 2) / (N : ℝ) ^ 3 ∧
    uniformOffDiagCoeff N 2 1 = 0 ∧ uniformOffDiagCoeff N 2 2 = 4 / (N : ℝ) ^ 4 ∧
    uniformOffDiagCoeff N 2 3 = 5 * ((N : ℝ) - 2) / (N : ℝ) ^ 4 ∧
    uniformOffDiagCoeff N 2 4 = ((N : ℝ) - 2) * ((N : ℝ) - 3) / (N : ℝ) ^ 4 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by simp [Nat.cast_sub hN]
  simp only [uniformOffDiagCoeff_def, Nat.sub_self, Nat.descFactorial_zero,
    show 3 - 2 = 1 by rfl, show 4 - 2 = 2 by rfl,
    descFactorial_one_cast, descFactorial_two_cast, hcast]
  have hS := stirlingSecond_table_seven
  simp only [hS.1.1, hS.1.2.1, hS.2.1.1, hS.2.1.2.1, hS.2.1.2.2.1, hS.2.2.1.1, hS.2.2.1.2.1,
    hS.2.2.1.2.2.1, hS.2.2.1.2.2.2, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hNr] <;> ring

end GeneralStirlingMoments

end Papers.arxiv_2304_04249
