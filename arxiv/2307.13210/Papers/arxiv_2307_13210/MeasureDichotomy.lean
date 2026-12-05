module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain and Benjamin Ward,
   "Weighted Twisted Inhomogeneous Diophantine Approximation", arXiv:2307.13210,
   https://arxiv.org/abs/2307.13210 (published in Nonlinearity, 2024-10-28,
   DOI: https://doi.org/10.1088/1361-6544/ad871b). Original paper copyright (c) 2023-2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (and formalization
   discrepancies documented in README.md#formalization-notes); no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13210.WeightedUbiquity

import Mathlib.Analysis.PSeries
import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable

/-!
# Lebesgue Measure Dichotomy for Weighted Twisted Inhomogeneous Approximation

Formalization of Theorem 1 (`\ref{twisted statement}`), Corollary 1 (`\ref{bad_corollary}`), and
the Borel--Cantelli convergence proof in Sections 1.1 and 3.2 of Mumtaz Hussain and Benjamin Ward,
*Weighted Twisted Inhomogeneous Diophantine Approximation* (`arXiv:2307.13210`):

1. Torus-strip Lebesgue measure bounds on `[0, 1]^n` (`volume_Icc_inter_abs_int_sub_lt_le`,
   `volume_Icc_inter_mulVec_sub_lt_le`) and dyadic-shell sum comparisons.
2. **Theorem 1 (`\ref{twisted statement}`)**: for `(v, α)`-non-singular `A` and monotonic
   nonnegative `Ψ` with `Ψ i r ≪ r^(-v_i m / n)`, divergence of
   `∑_{ℓ ∈ L_α(v, A, ε)} 2^{mℓ} ∏_i ψ_i(2^ℓ)` (`ε > 0`) implies
   `volume (twistedApproxSet A α Ψ) = 1`
   (`volume_twistedApproxSet_eq_one_of_not_isWeightedSingular`).
3. **Convergence theorem and Corollary 1 (`\ref{bad_corollary}`)**: Borel--Cantelli null measure
   when `∑_{r ≥ 1} r^{m-1} ∏_i ψ_i(r) < ∞` (`volume_twistedApproxSet_eq_zero_of_summable`),
   and the complete `0`--`1` measure dichotomy for `(v, α)`-badly approximable matrices
   (`volume_twistedApproxSet_eq_one_of_isWeightedBadlyApproximable`,
   `volume_twistedApproxSet_zero_one_of_isWeightedBadlyApproximable`).
4. Concrete weighted and unweighted witnesses on `A = Matrix.diagonal (fun _ : Fin 2 ↦ √2)`
   (`isWeightedBadlyApproximable_sqrt_two_diag_of_eq`,
   `volume_twistedApproxSet_sqrt_two_diag_inv_eq_one`,
   `volume_twistedApproxSet_sqrt_two_diag_inv_sq_eq_zero`,
   `volume_twistedApproxSet_sqrt_two_diag_weighted_eq_one`,
   `volume_twistedApproxSet_sqrt_two_diag_weighted_eq_zero`).

## Main declarations

All declarations live in `Papers.arxiv_2307_13210`:

- `volume_twistedApproxSet_eq_one_of_not_isWeightedSingular`: Theorem 1 (`\ref{twisted statement}`).
- `volume_twistedApproxSet_eq_zero_of_summable`: general Borel--Cantelli convergence result.
- `volume_twistedApproxSet_eq_one_of_isWeightedBadlyApproximable`,
  `volume_twistedApproxSet_zero_one_of_isWeightedBadlyApproximable`: Corollary 1
  (`\ref{bad_corollary}`).
- `isWeightedBadlyApproximable_sqrt_two_diag_of_eq`,
  `volume_twistedApproxSet_sqrt_two_diag_inv_eq_one`,
  `volume_twistedApproxSet_sqrt_two_diag_inv_sq_eq_zero`,
  `volume_twistedApproxSet_sqrt_two_diag_weighted_eq_one`,
  `volume_twistedApproxSet_sqrt_two_diag_weighted_eq_zero`: non-vacuity witnesses for both equal
  weights `![1, 1]` and unequal weights `![3/4, 5/4]`.

## Source correspondence

From `main.tex`:
- Theorem `\ref{twisted statement}` (`main.tex:375-384`, Section 3.2 `main.tex:737-757`):
  `volume_twistedApproxSet_eq_one_of_not_isWeightedSingular`.
- Corollary `\ref{bad_corollary}` (`main.tex:387-403`, Section 3.2 `main.tex:758-768`):
  `volume_twistedApproxSet_eq_zero_of_summable`,
  `volume_twistedApproxSet_eq_one_of_isWeightedBadlyApproximable`,
  `volume_twistedApproxSet_zero_one_of_isWeightedBadlyApproximable`.

## Formalization notes

- In `main.tex:748-752`, the displayed comparison between
  `∑ 2^{m ℓ_k} ∏_i ψ_i(2^{ℓ_k})` and `∑ ∏_i ψ_i(c₂ 2^{ℓ_k}) / ρ_i(u_k)` reverses the inequality
  from monotonicity (`c₂ ≥ 1`); `volume_twistedApproxSet_eq_one_of_not_isWeightedSingular` avoids
  the `c₂` shift completely by applying `MeasureTheory.volume_inter_rectLimsup_eq_one` to the
  dyadic-separation ubiquitous system `localUbiquitous_twisted_dyadic_separation` at scale
  `c_α * 2^{ℓ_k} ≤ 2^{ℓ_k}` (`c_α ≤ 1/4`).
- In `main.tex:760`, the convergence shell condition `2^r < |q|_α ≤ 2^{r+1}` omits vectors with
  `|q|_α = 1 = 2^0`; the formalization uses the complete dyadic partition `2^r ≤ |q|_α < 2^{r+1}`.
- Both Theorem 1 and Corollary 1 are formalized for `AntitoneOn (Ψ i) (Set.Ioi 0)` with
  `0 ≤ Ψ i r` (`0 < r`) and asymptotic upper bound `∀ r, 1 ≤ r → Ψ i r ≤ C * r ^ (-(v i * m / n))`,
  covering both standard `ψ_i : ℝ_+ → ℝ_+` and power laws `r^(-τ_i)` (`τ_i ≥ v_i m / n`).

## Formalization Notes

None (all Theorem 1 and Corollary 1 statements hold verbatim).
-/

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2307_13210

/-! ### Torus Strip Measures, Sumset Equivalences, and Dyadic Series Comparisons -/

section Helpers

private lemma volume_Icc_inter_abs_int_sub_lt_le (a δ : ℝ) :
    volume {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ p : ℤ, |a - t - (p : ℝ)| < δ} ≤
      ENNReal.ofReal (2 * δ) := by
  by_cases hhalf : 1 / 2 ≤ δ
  · have hsub0 : {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ p : ℤ, |a - t - (p : ℝ)| < δ} ⊆
        Set.Icc (0 : ℝ) 1 := fun _ ht ↦ ht.1
    refine (measure_mono hsub0).trans ?_
    rw [Real.volume_Icc, sub_zero]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  push Not at hhalf
  let x : ℝ := Int.fract a
  have hx0 : 0 ≤ x := Int.fract_nonneg a
  have hx1 : x < 1 := Int.fract_lt_one a
  have hfract (t : ℝ) (p : ℤ) : a - t - (p : ℝ) = x - t - ((p - ⌊a⌋ : ℤ) : ℝ) := by
    simp only [x, Int.fract, Int.cast_sub]
    ring
  have hm_cases : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ m : ℤ, |x - t - (m : ℝ)| < δ →
      m = -1 ∨ m = 0 ∨ m = 1 := by
    intro t ht m hm
    have h1 := (abs_lt.mp hm).1
    have h2 := (abs_lt.mp hm).2
    have hmlo : (-2 : ℤ) < m := Int.cast_lt (R := ℝ).mp (by push_cast; linarith [ht.1, ht.2])
    have hmhi : m < (2 : ℤ) := Int.cast_lt (R := ℝ).mp (by push_cast; linarith [ht.1, ht.2])
    omega
  by_cases hx_lo : x < δ
  · have hsub : {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ p : ℤ, |a - t - (p : ℝ)| < δ} ⊆
        Set.Ico (0 : ℝ) (x + δ) ∪ Set.Ioc (x + 1 - δ) 1 := by
      rintro t ⟨ht, p, hp⟩
      rw [hfract t p] at hp
      rcases hm_cases t ht (p - ⌊a⌋) hp with hm | hm | hm
      · rw [hm, Int.cast_neg, Int.cast_one, sub_neg_eq_add] at hp
        exact Or.inr ⟨by linarith [(abs_lt.mp hp).2], ht.2⟩
      · rw [hm, Int.cast_zero, sub_zero] at hp
        exact Or.inl ⟨ht.1, by linarith [(abs_lt.mp hp).1]⟩
      · rw [hm, Int.cast_one] at hp
        exfalso
        linarith [(abs_lt.mp hp).1, ht.1]
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [Real.volume_Ico, Real.volume_Ioc, sub_zero,
      show (1 : ℝ) - (x + 1 - δ) = δ - x by ring,
      ← ENNReal.ofReal_add (by linarith) (by linarith),
      show x + δ + (δ - x) = 2 * δ by ring]
  · push Not at hx_lo
    by_cases hx_hi : 1 - δ < x
    · have hsub : {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ p : ℤ, |a - t - (p : ℝ)| < δ} ⊆
          Set.Ico (0 : ℝ) (x - 1 + δ) ∪ Set.Ioc (x - δ) 1 := by
        rintro t ⟨ht, p, hp⟩
        rw [hfract t p] at hp
        rcases hm_cases t ht (p - ⌊a⌋) hp with hm | hm | hm
        · rw [hm, Int.cast_neg, Int.cast_one, sub_neg_eq_add] at hp
          exfalso
          linarith [(abs_lt.mp hp).2, ht.2]
        · rw [hm, Int.cast_zero, sub_zero] at hp
          exact Or.inr ⟨by linarith [(abs_lt.mp hp).2], ht.2⟩
        · rw [hm, Int.cast_one] at hp
          exact Or.inl ⟨ht.1, by linarith [(abs_lt.mp hp).1]⟩
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      rw [Real.volume_Ico, Real.volume_Ioc, sub_zero,
        ← ENNReal.ofReal_add (by linarith) (by linarith),
        show x - 1 + δ + (1 - (x - δ)) = 2 * δ by ring]
    · push Not at hx_hi
      have hsub : {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ p : ℤ, |a - t - (p : ℝ)| < δ} ⊆
          Set.Ioo (x - δ) (x + δ) := by
        rintro t ⟨ht, p, hp⟩
        rw [hfract t p] at hp
        rcases hm_cases t ht (p - ⌊a⌋) hp with hm | hm | hm
        · rw [hm, Int.cast_neg, Int.cast_one, sub_neg_eq_add] at hp
          exfalso
          linarith [(abs_lt.mp hp).2, ht.2]
        · rw [hm, Int.cast_zero, sub_zero] at hp
          exact ⟨by linarith [(abs_lt.mp hp).2], by linarith [(abs_lt.mp hp).1]⟩
        · rw [hm, Int.cast_one] at hp
          exfalso
          linarith [(abs_lt.mp hp).1, ht.1]
      refine (measure_mono hsub).trans ?_
      rw [Real.volume_Ioo, show x + δ - (x - δ) = 2 * δ by ring]

private lemma volume_Icc_inter_mulVec_sub_lt_le {n : ℕ} (y δ : Fin n → ℝ) (hδ : ∀ i, 0 ≤ δ i) :
    volume {b ∈ Set.Icc (0 : Fin n → ℝ) 1 | ∃ p : Fin n → ℤ, ∀ i, |y i - b i - (p i : ℝ)| < δ i} ≤
      ENNReal.ofReal ((2 : ℝ) ^ n * ∏ i : Fin n, δ i) := by
  let S : Fin n → Set ℝ := fun i ↦
    {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ p : ℤ, |y i - t - (p : ℝ)| < δ i}
  have heq :
      {b ∈ Set.Icc (0 : Fin n → ℝ) 1 | ∃ p : Fin n → ℤ, ∀ i, |y i - b i - (p i : ℝ)| < δ i} =
        Set.univ.pi S := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_pi, Set.mem_univ, true_implies, S]
    constructor
    · rintro ⟨⟨hb0, hb1⟩, p, hp⟩ i
      exact ⟨⟨hb0 i, hb1 i⟩, p i, hp i⟩
    · intro hb
      refine ⟨⟨fun i ↦ (hb i).1.1, fun i ↦ (hb i).1.2⟩, ?_⟩
      choose p hp using fun i ↦ (hb i).2
      exact ⟨p, hp⟩
  rw [heq, volume_pi, Measure.pi_pi]
  calc ∏ i : Fin n, volume (S i)
      ≤ ∏ i : Fin n, ENNReal.ofReal (2 * δ i) :=
        Finset.prod_le_prod fun i _ ↦ volume_Icc_inter_abs_int_sub_lt_le (y i) (δ i)
    _ = ENNReal.ofReal (∏ i : Fin n, (2 * δ i)) :=
        (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ mul_nonneg zero_le_two (hδ i)).symm
    _ = ENNReal.ofReal ((2 : ℝ) ^ n * ∏ i : Fin n, δ i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma summable_equiv_nat_of_infinite {S : Set ℕ} (hS : S.Infinite) {f : ℕ → ℝ} :
    Summable (fun x : S ↦ f x.1) ↔ Summable (fun k : ℕ ↦ f (Nat.nth (· ∈ S) k)) := by
  classical
  let e : ℕ ≃ S :=
    Equiv.ofBijective (fun k : ℕ ↦ (⟨Nat.nth (· ∈ S) k, Nat.nth_mem_of_infinite hS k⟩ : S))
      ⟨fun k₁ k₂ h ↦ (Nat.nth_strictMono hS).injective (congrArg Subtype.val h),
       fun x ↦ ⟨Nat.count (· ∈ S) x.1, Subtype.ext (Nat.nth_count x.2)⟩⟩
  exact (e.summable_iff (f := fun x : S ↦ f x.1)).symm

private lemma summable_of_ge_zero {f : ℕ → ℝ} (K : ℕ) (hf : ∀ n, K ≤ n → f n = 0) :
    Summable f := by
  refine summable_of_ne_finset_zero (s := Finset.range K) fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  exact hf n hn

private lemma sum_Ico_shift_eq {f : ℕ → ℝ} (a : ℕ) (k : ℕ) :
    ∑ r ∈ Finset.range (a * 2 ^ k - a), f (r + (a - 1)) =
      ∑ j ∈ Finset.range k, ∑ r ∈ Finset.Ico (a * 2 ^ j - 1) (a * 2 ^ (j + 1) - 1), f r := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases ha : a = 0
    · subst ha; simp
    have h1 : 1 ≤ a * 2 ^ k :=
      Nat.succ_le_of_lt (Nat.mul_pos (Nat.pos_of_ne_zero ha) (pow_pos zero_lt_two k))
    have hle1 : a ≤ a * 2 ^ k := Nat.le_mul_of_pos_right a (pow_pos zero_lt_two k)
    have hle2 : a * 2 ^ k ≤ a * 2 ^ (k + 1) :=
      Nat.mul_le_mul_left a (Nat.pow_le_pow_right zero_lt_two (Nat.le_succ k))
    have hsplit : a * 2 ^ (k + 1) - a = (a * 2 ^ k - a) + (a * 2 ^ (k + 1) - a * 2 ^ k) := by
      omega
    rw [hsplit, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_Ico_eq_sum_range]
    have hlen : (a * 2 ^ (k + 1) - 1) - (a * 2 ^ k - 1) = a * 2 ^ (k + 1) - a * 2 ^ k := by omega
    rw [hlen]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    omega

private lemma summable_dyadic_of_summable_rpow_mul {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℝ}
    (hg_nn : ∀ r : ℝ, 0 < r → 0 ≤ g r) (hg_anti : AntitoneOn g (Set.Ioi 0))
    (hsum : Summable (fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) ^ (m - 1) * g ((r + 1 : ℕ) : ℝ))) :
    Summable (fun k : ℕ ↦ (2 : ℝ) ^ (m * k) * g ((2 : ℝ) ^ k)) := by
  let f : ℕ → ℝ := fun r ↦ ((r + 1 : ℕ) : ℝ) ^ (m - 1) * g ((r + 1 : ℕ) : ℝ)
  have hf_nn : ∀ r, 0 ≤ f r := fun r ↦
    mul_nonneg (pow_nonneg (by positivity) _) (hg_nn _ (by positivity))
  have hsum_dy : Summable (fun k : ℕ ↦ (2 : ℝ) ^ (m * k) * g ((2 : ℝ) ^ (k + 1))) := by
    refine summable_of_sum_range_le (c := ∑' r : ℕ, f r)
      (fun k ↦ mul_nonneg (pow_nonneg zero_le_two _) (hg_nn _ (pow_pos zero_lt_two _)))
      fun N ↦ ?_
    have hterm : ∀ k : ℕ, (2 : ℝ) ^ (m * k) * g ((2 : ℝ) ^ (k + 1)) ≤
        ∑ r ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), f r := fun k ↦ by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 zero_lt_two
      have h2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right zero_lt_two (Nat.le_succ k)
      have hcard : (Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1)).card = 2 ^ k := by
        rw [Nat.card_Ico]; omega
      have hle_each : ∀ r ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1),
          (2 : ℝ) ^ (k * (m - 1)) * g ((2 : ℝ) ^ (k + 1)) ≤ f r := fun r hr ↦ by
        rw [Finset.mem_Ico] at hr
        have hr_lo : (2 : ℝ) ^ k ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ^ k ≤ r + 1)
        have hr_hi : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          exact_mod_cast (by omega : r + 1 ≤ 2 ^ (k + 1))
        have hpow : (2 : ℝ) ^ (k * (m - 1)) ≤ ((r + 1 : ℕ) : ℝ) ^ (m - 1) := by
          rw [pow_mul]
          exact pow_le_pow_left₀ (pow_nonneg zero_le_two _) hr_lo (m - 1)
        have hg_le : g ((2 : ℝ) ^ (k + 1)) ≤ g ((r + 1 : ℕ) : ℝ) :=
          hg_anti (Nat.cast_pos.mpr (Nat.succ_pos r)) (pow_pos zero_lt_two _) hr_hi
        exact mul_le_mul hpow hg_le (hg_nn _ (pow_pos zero_lt_two _)) (by positivity)
      calc (2 : ℝ) ^ (m * k) * g ((2 : ℝ) ^ (k + 1))
          = (2 : ℝ) ^ k * ((2 : ℝ) ^ (k * (m - 1)) * g ((2 : ℝ) ^ (k + 1))) := by
            rw [← mul_assoc, ← pow_add, show k + k * (m - 1) = m * k by
              calc k + k * (m - 1) = k * 1 + k * (m - 1) := by ring
                _ = k * (1 + (m - 1)) := by rw [← mul_add]
                _ = m * k := by rw [show 1 + (m - 1) = m by omega, mul_comm]]
        _ = ∑ _r ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1),
              (2 : ℝ) ^ (k * (m - 1)) * g ((2 : ℝ) ^ (k + 1)) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ ∑ r ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), f r := Finset.sum_le_sum hle_each
    calc ∑ k ∈ Finset.range N, (2 : ℝ) ^ (m * k) * g ((2 : ℝ) ^ (k + 1))
        ≤ ∑ k ∈ Finset.range N, ∑ r ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), f r :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = ∑ r ∈ Finset.range (1 * 2 ^ N - 1), f (r + (1 - 1)) := by
          simpa using (sum_Ico_shift_eq (f := f) 1 N).symm
      _ ≤ ∑' r : ℕ, f r := by
          simpa using hsum.sum_le_tsum (Finset.range (2 ^ N - 1)) fun r _ ↦ hf_nn r
  rw [← summable_nat_add_iff 1]
  have heq : (fun k : ℕ ↦ (2 : ℝ) ^ (m * (k + 1)) * g ((2 : ℝ) ^ (k + 1))) =
      fun k : ℕ ↦ (2 : ℝ) ^ m * ((2 : ℝ) ^ (m * k) * g ((2 : ℝ) ^ (k + 1))) := by
    ext k
    rw [mul_add, mul_one, pow_add]
    ring
  rw [heq]
  exact hsum_dy.mul_left ((2 : ℝ) ^ m)

private lemma not_summable_dyadic_of_not_summable_rpow_mul {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℝ}
    (hg_nn : ∀ r : ℝ, 0 < r → 0 ≤ g r) (hg_anti : AntitoneOn g (Set.Ioi 0)) (k₀ : ℕ)
    (hdiv : ¬Summable (fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) ^ (m - 1) * g ((r + 1 : ℕ) : ℝ))) :
    ¬Summable (fun k : ℕ ↦ (2 : ℝ) ^ (m * (k + k₀)) * g ((2 : ℝ) ^ (k + k₀))) := by
  intro hsum_dy
  apply hdiv
  let f : ℕ → ℝ := fun r ↦ ((r + 1 : ℕ) : ℝ) ^ (m - 1) * g ((r + 1 : ℕ) : ℝ)
  have hf_nn : ∀ r, 0 ≤ f r := fun r ↦
    mul_nonneg (pow_nonneg (by positivity) _) (hg_nn _ (by positivity))
  have hsum_shift : Summable (fun r : ℕ ↦ f (r + (2 ^ k₀ - 1))) := by
    refine summable_of_sum_range_le
      (c := (2 : ℝ) ^ (m - 1) * ∑' k : ℕ, (2 : ℝ) ^ (m * (k + k₀)) * g ((2 : ℝ) ^ (k + k₀)))
      (fun r ↦ hf_nn _) fun N ↦ ?_
    have hN_le : N ≤ 2 ^ k₀ * 2 ^ N - 2 ^ k₀ := by
      have hpow : N + 1 ≤ 2 ^ N := Nat.lt_two_pow_self
      have h2k : 1 ≤ 2 ^ k₀ := Nat.one_le_pow k₀ 2 zero_lt_two
      calc N ≤ 2 ^ N - 1 := by omega
        _ = 1 * (2 ^ N - 1) := (one_mul _).symm
        _ ≤ 2 ^ k₀ * (2 ^ N - 1) := Nat.mul_le_mul_right _ h2k
        _ = 2 ^ k₀ * 2 ^ N - 2 ^ k₀ := by rw [Nat.mul_sub_left_distrib, mul_one]
    have hblock : ∀ k : ℕ,
        ∑ r ∈ Finset.Ico (2 ^ k₀ * 2 ^ k - 1) (2 ^ k₀ * 2 ^ (k + 1) - 1), f r ≤
          (2 : ℝ) ^ (m - 1) * ((2 : ℝ) ^ (m * (k + k₀)) * g ((2 : ℝ) ^ (k + k₀))) := fun k ↦ by
      have h1 : 1 ≤ 2 ^ k₀ * 2 ^ k :=
        one_le_mul_of_one_le_of_one_le (Nat.one_le_pow k₀ 2 zero_lt_two)
          (Nat.one_le_pow k 2 zero_lt_two)
      have h2 : 2 ^ k₀ * 2 ^ k ≤ 2 ^ k₀ * 2 ^ (k + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right zero_lt_two (Nat.le_succ k))
      have hcard : (Finset.Ico (2 ^ k₀ * 2 ^ k - 1) (2 ^ k₀ * 2 ^ (k + 1) - 1)).card =
          2 ^ (k + k₀) := by
        have hm1 : 2 ^ (k + k₀) = 2 ^ k₀ * 2 ^ k := by rw [add_comm, pow_add]
        have hm2 : 2 ^ k₀ * 2 ^ (k + 1) = 2 * (2 ^ k₀ * 2 ^ k) := by rw [pow_succ]; ring
        rw [Nat.card_Ico, hm1, hm2]
        omega
      have hle_each : ∀ r ∈ Finset.Ico (2 ^ k₀ * 2 ^ k - 1) (2 ^ k₀ * 2 ^ (k + 1) - 1),
          f r ≤ (2 : ℝ) ^ ((k + k₀ + 1) * (m - 1)) * g ((2 : ℝ) ^ (k + k₀)) := fun r hr ↦ by
        rw [Finset.mem_Ico] at hr
        have hr_lo : (2 : ℝ) ^ (k + k₀) ≤ ((r + 1 : ℕ) : ℝ) := by
          have : 2 ^ (k + k₀) ≤ r + 1 := by
            rw [add_comm k k₀, pow_add]; omega
          exact_mod_cast this
        have hr_hi : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + k₀ + 1) := by
          have : r + 1 ≤ 2 ^ (k + k₀ + 1) := by
            rw [show k + k₀ + 1 = k₀ + (k + 1) by omega, pow_add]; omega
          exact_mod_cast this
        have hpow : ((r + 1 : ℕ) : ℝ) ^ (m - 1) ≤ (2 : ℝ) ^ ((k + k₀ + 1) * (m - 1)) := by
          rw [pow_mul]
          exact pow_le_pow_left₀ (by positivity) hr_hi (m - 1)
        have hg_le : g ((r + 1 : ℕ) : ℝ) ≤ g ((2 : ℝ) ^ (k + k₀)) :=
          hg_anti (pow_pos zero_lt_two _) (Nat.cast_pos.mpr (Nat.succ_pos r)) hr_lo
        exact mul_le_mul hpow hg_le (hg_nn _ (by positivity)) (by positivity)
      calc ∑ r ∈ Finset.Ico (2 ^ k₀ * 2 ^ k - 1) (2 ^ k₀ * 2 ^ (k + 1) - 1), f r
          ≤ ∑ _r ∈ Finset.Ico (2 ^ k₀ * 2 ^ k - 1) (2 ^ k₀ * 2 ^ (k + 1) - 1),
              (2 : ℝ) ^ ((k + k₀ + 1) * (m - 1)) * g ((2 : ℝ) ^ (k + k₀)) :=
            Finset.sum_le_sum hle_each
        _ = (2 : ℝ) ^ (k + k₀) *
              ((2 : ℝ) ^ ((k + k₀ + 1) * (m - 1)) * g ((2 : ℝ) ^ (k + k₀))) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ = (2 : ℝ) ^ (m - 1) * ((2 : ℝ) ^ (m * (k + k₀)) * g ((2 : ℝ) ^ (k + k₀))) := by
            have hexp : (2 : ℝ) ^ (k + k₀) * (2 : ℝ) ^ ((k + k₀ + 1) * (m - 1)) =
                (2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (m * (k + k₀)) := by
              rw [← pow_add, ← pow_add]
              congr 1
              calc (k + k₀) + (k + k₀ + 1) * (m - 1)
                  = (m - 1) + (k + k₀) * (1 + (m - 1)) := by ring
                _ = (m - 1) + m * (k + k₀) := by
                    rw [show 1 + (m - 1) = m by omega, mul_comm (k + k₀) m]
            calc (2 : ℝ) ^ (k + k₀) *
                    ((2 : ℝ) ^ ((k + k₀ + 1) * (m - 1)) * g ((2 : ℝ) ^ (k + k₀)))
                = ((2 : ℝ) ^ (k + k₀) * (2 : ℝ) ^ ((k + k₀ + 1) * (m - 1))) *
                    g ((2 : ℝ) ^ (k + k₀)) := by ring
              _ = _ := by rw [hexp]; ring
    calc ∑ r ∈ Finset.range N, f (r + (2 ^ k₀ - 1))
        ≤ ∑ r ∈ Finset.range (2 ^ k₀ * 2 ^ N - 2 ^ k₀), f (r + (2 ^ k₀ - 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_le) fun _ _ _ ↦ hf_nn _
      _ = ∑ k ∈ Finset.range N,
            ∑ r ∈ Finset.Ico (2 ^ k₀ * 2 ^ k - 1) (2 ^ k₀ * 2 ^ (k + 1) - 1), f r :=
          sum_Ico_shift_eq (f := f) (2 ^ k₀) N
      _ ≤ ∑ k ∈ Finset.range N,
            (2 : ℝ) ^ (m - 1) * ((2 : ℝ) ^ (m * (k + k₀)) * g ((2 : ℝ) ^ (k + k₀))) :=
          Finset.sum_le_sum fun k _ ↦ hblock k
      _ = (2 : ℝ) ^ (m - 1) *
            ∑ k ∈ Finset.range N, (2 : ℝ) ^ (m * (k + k₀)) * g ((2 : ℝ) ^ (k + k₀)) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ (m - 1) * ∑' k : ℕ, (2 : ℝ) ^ (m * (k + k₀)) * g ((2 : ℝ) ^ (k + k₀)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hsum_dy.sum_le_tsum (Finset.range N) fun k _ ↦
            mul_nonneg (pow_nonneg zero_le_two _) (hg_nn _ (pow_pos zero_lt_two _))
  exact (summable_nat_add_iff (2 ^ k₀ - 1)).mp hsum_shift

end Helpers

/-! ### Theorem 1 (`\ref{twisted statement}`): Full Measure for Non-Singular Matrices -/

section TheoremOne

private lemma isSeqCRegular_twisted_rho {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} (hv : IsWeightVec v) {ε : ℝ} (hε : 0 ≤ ε) {ℓ : ℕ → ℕ}
    (hℓ_mono : StrictMono ℓ) :
    ∃ c : ℝ, IsSeqCRegular c (fun k i ↦
      (ε / 2) * (2 : ℝ) ^ (-((ℓ k : ℝ) * v i * ((m : ℝ) / n)))) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let vmin : ℝ := Finset.univ.inf' Finset.univ_nonempty v
  have hvmin : 0 < vmin := hv.inf_pos
  let c_reg : ℝ := (2 : ℝ) ^ (-(vmin * ((m : ℝ) / n)))
  refine ⟨c_reg, Real.rpow_pos_of_pos zero_lt_two _,
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
      (neg_lt_zero.mpr (mul_pos hvmin (div_pos hm0 hn0))), 0, fun k _ i ↦ ?_⟩
  have hℓ_succ : ℓ k + 1 ≤ ℓ (k + 1) := hℓ_mono (Nat.lt_succ_self k)
  have hvi : vmin ≤ v i := Finset.inf'_le v (Finset.mem_univ i)
  have hexp : -((ℓ (k + 1) : ℝ) * v i * ((m : ℝ) / n)) ≤
      -(vmin * ((m : ℝ) / n)) + -((ℓ k : ℝ) * v i * ((m : ℝ) / n)) := by
    have hℓ_cast : (ℓ k : ℝ) + 1 ≤ (ℓ (k + 1) : ℝ) := by exact_mod_cast hℓ_succ
    have hstep : vmin + (ℓ k : ℝ) * v i ≤ (ℓ (k + 1) : ℝ) * v i := by nlinarith [hv.pos i]
    have hmul : (vmin + (ℓ k : ℝ) * v i) * ((m : ℝ) / n) ≤
        (ℓ (k + 1) : ℝ) * v i * ((m : ℝ) / n) :=
      mul_le_mul_of_nonneg_right hstep (div_pos hm0 hn0).le
    linarith
  calc (ε / 2) * (2 : ℝ) ^ (-((ℓ (k + 1) : ℝ) * v i * ((m : ℝ) / n)))
      ≤ (ε / 2) * (2 : ℝ) ^ (-(vmin * ((m : ℝ) / n)) +
          -((ℓ k : ℝ) * v i * ((m : ℝ) / n))) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le one_le_two hexp) (div_nonneg hε zero_le_two)
    _ = c_reg * ((ε / 2) * (2 : ℝ) ^ (-((ℓ k : ℝ) * v i * ((m : ℝ) / n)))) := by
        dsimp only [c_reg]; rw [Real.rpow_add zero_lt_two]; ring

private lemma rectLimsup_dyadic_subset_twistedApproxSet {n m : ℕ} (hm : 1 ≤ m)
    {α : Fin m → ℝ} (hα : IsWeightVec α) (A : Matrix (Fin n) (Fin m) ℝ)
    {Ψ : Fin n → ℝ → ℝ} (hΨ_nonneg : ∀ i : Fin n, ∀ r : ℝ, 0 < r → 0 ≤ Ψ i r)
    (hΨ_anti : ∀ i : Fin n, AntitoneOn (Ψ i) (Set.Ioi 0))
    {ℓ : ℕ → ℕ} (hℓ_atTop : Filter.Tendsto ℓ Filter.atTop Filter.atTop)
    {M : ℝ} (hM_pos : 0 < M) (hM_ge_one : 1 ≤ M) :
    Set.Icc (0 : Fin n → ℝ) 1 ∩ rectLimsup
        (fun k ↦ {y : Fin n → ℝ | ∃ q : Fin m → ℤ,
          (dyadicSeparationConst α / 4) * (2 : ℝ) ^ ℓ k ≤ weightedIntSupNorm α q ∧
            weightedIntSupNorm α q ≤ dyadicSeparationConst α * (2 : ℝ) ^ ℓ k ∧
            y = fractVec (A *ᵥ fun j ↦ (q j : ℝ))})
        (fun k i ↦ M⁻¹ * Ψ i ((2 : ℝ) ^ ℓ k)) ⊆
      twistedApproxSet A α Ψ := by
  classical
  rintro b ⟨hbIcc, hbLim⟩
  let c_α : ℝ := dyadicSeparationConst α
  obtain ⟨hc_pos, hc_le⟩ := dyadicSeparationConst_pos_le_quarter hm hα
  rw [mem_rectLimsup_iff] at hbLim
  rw [mem_twistedApproxSet_iff_infinite_q]
  refine ⟨hbIcc, fun hfin ↦ ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ q ∈ {q : Fin m → ℤ | q ≠ 0 ∧ ∃ p : Fin n → ℤ,
      ∀ i : Fin n, |(A *ᵥ (fun j ↦ (q j : ℝ))) i - b i - (p i : ℝ)| <
        Ψ i (weightedIntSupNorm α q)}, weightedIntSupNorm α q ≤ B := by
    by_cases hne : hfin.toFinset.Nonempty
    · exact ⟨hfin.toFinset.sup' hne (weightedIntSupNorm α), fun q hq ↦
        Finset.le_sup' (weightedIntSupNorm α) (hfin.mem_toFinset.mpr hq)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, fun q hq ↦ by
        have : q ∈ hfin.toFinset := hfin.mem_toFinset.mpr hq
        rw [hne] at this
        exact absurd this (Finset.notMem_empty q)⟩
  have hev_k : ∀ᶠ k in Filter.atTop, B < (c_α / 4) * (2 : ℝ) ^ ℓ k :=
    (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hℓ_atTop).const_mul_atTop
      (by positivity : 0 < c_α / 4)).eventually_gt_atTop B
  obtain ⟨k, ⟨y, ⟨q, hq_lo, hq_hi, rfl⟩, hy_rect⟩, hk_gt⟩ := (hbLim.and_eventually hev_k).exists
  have hq_pos : 0 < weightedIntSupNorm α q := lt_of_lt_of_le (by positivity) hq_lo
  have hq_ne : q ≠ 0 := (weightedIntSupNorm_pos_iff hα.pos).mp hq_pos
  let p : Fin n → ℤ := fun i ↦ ⌊(A *ᵥ (fun j ↦ (q j : ℝ))) i⌋
  have hq_mem : q ∈ {q : Fin m → ℤ | q ≠ 0 ∧ ∃ p : Fin n → ℤ,
      ∀ i : Fin n, |(A *ᵥ (fun j ↦ (q j : ℝ))) i - b i - (p i : ℝ)| <
        Ψ i (weightedIntSupNorm α q)} := by
    refine ⟨hq_ne, p, fun i ↦ ?_⟩
    have hbi : |b i - fractVec (A *ᵥ (fun j ↦ (q j : ℝ))) i| < M⁻¹ * Ψ i ((2 : ℝ) ^ ℓ k) :=
      hy_rect i
    have heq_diff : (A *ᵥ (fun j ↦ (q j : ℝ))) i - b i - (p i : ℝ) =
        -(b i - fractVec (A *ᵥ (fun j ↦ (q j : ℝ))) i) := by
      simp only [p, fractVec_apply, Int.fract]
      ring
    have hc_le_one : c_α ≤ 1 := hc_le.trans (by norm_num)
    have hq_le_2l : weightedIntSupNorm α q ≤ (2 : ℝ) ^ ℓ k :=
      hq_hi.trans ((mul_le_mul_of_nonneg_right hc_le_one (by positivity)).trans_eq (one_mul _))
    have hψ_le_Ψ : M⁻¹ * Ψ i ((2 : ℝ) ^ ℓ k) ≤ Ψ i (weightedIntSupNorm α q) :=
      calc M⁻¹ * Ψ i ((2 : ℝ) ^ ℓ k)
          ≤ 1 * Ψ i ((2 : ℝ) ^ ℓ k) :=
            mul_le_mul_of_nonneg_right ((inv_le_one₀ hM_pos).mpr hM_ge_one)
              (hΨ_nonneg i _ (pow_pos zero_lt_two _))
        _ = Ψ i ((2 : ℝ) ^ ℓ k) := one_mul _
        _ ≤ Ψ i (weightedIntSupNorm α q) := hΨ_anti i hq_pos (pow_pos zero_lt_two _) hq_le_2l
    rw [heq_diff, abs_neg]
    exact hbi.trans_le hψ_le_Ψ
  exact (lt_of_le_of_lt (hB q hq_mem) hk_gt).not_ge hq_lo

private lemma not_summable_ratio_twisted {n m : ℕ} (hn : 1 ≤ n)
    {v : Fin n → ℝ} (hv : IsWeightVec v) {Ψ : Fin n → ℝ → ℝ}
    {ε M : ℝ} (hε : 0 < ε) (hM_pos : 0 < M) {ℓ : ℕ → ℕ}
    (hdiv_seq : ¬Summable (fun k : ℕ ↦ (2 : ℝ) ^ (m * ℓ k) * ∏ i : Fin n, Ψ i ((2 : ℝ) ^ ℓ k))) :
    ¬Summable (fun k : ℕ ↦ ∏ i : Fin n,
      ((M⁻¹ * Ψ i ((2 : ℝ) ^ ℓ k)) /
        ((ε / 2) * (2 : ℝ) ^ (-((ℓ k : ℝ) * v i * ((m : ℝ) / n)))))) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let κ : ℝ := (M⁻¹ / (ε / 2)) ^ n
  have hκ_pos : 0 < κ := by positivity
  have hprod_eq (k : ℕ) : (∏ i : Fin n, ((M⁻¹ * Ψ i ((2 : ℝ) ^ ℓ k)) /
        ((ε / 2) * (2 : ℝ) ^ (-((ℓ k : ℝ) * v i * ((m : ℝ) / n)))))) =
      κ * ((2 : ℝ) ^ (m * ℓ k) * ∏ i : Fin n, Ψ i ((2 : ℝ) ^ ℓ k)) := by
    have hfac (i : Fin n) :
        (M⁻¹ * Ψ i ((2 : ℝ) ^ ℓ k)) /
            ((ε / 2) * (2 : ℝ) ^ (-((ℓ k : ℝ) * v i * ((m : ℝ) / n)))) =
          (M⁻¹ / (ε / 2)) * (Ψ i ((2 : ℝ) ^ ℓ k) *
            (2 : ℝ) ^ ((ℓ k : ℝ) * v i * ((m : ℝ) / n))) := by
      have hinv : ((2 : ℝ) ^ (-((ℓ k : ℝ) * v i * ((m : ℝ) / n))))⁻¹ =
          (2 : ℝ) ^ ((ℓ k : ℝ) * v i * ((m : ℝ) / n)) := by
        rw [← Real.rpow_neg zero_le_two, neg_neg]
      rw [div_eq_mul_inv, mul_inv, hinv]
      ring
    have hsum_v : ∏ i : Fin n, (2 : ℝ) ^ ((ℓ k : ℝ) * v i * ((m : ℝ) / n)) =
        (2 : ℝ) ^ (m * ℓ k) := by
      rw [← Real.rpow_sum_of_pos zero_lt_two]
      have hexp : ∑ i : Fin n, (ℓ k : ℝ) * v i * ((m : ℝ) / n) = ((m * ℓ k : ℕ) : ℝ) := by
        calc ∑ i : Fin n, (ℓ k : ℝ) * v i * ((m : ℝ) / n)
            = (ℓ k : ℝ) * ((m : ℝ) / n) * ∑ i : Fin n, v i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (ℓ k : ℝ) * ((m : ℝ) / n) * n := by rw [hv.sum_eq]
          _ = ((m * ℓ k : ℕ) : ℝ) := by push_cast; field_simp [hn0.ne']
      rw [hexp, Real.rpow_natCast]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hsum_v]
    dsimp only [κ]; ring
  simp_rw [hprod_eq]
  intro hsum
  apply hdiv_seq
  refine (hsum.mul_left κ⁻¹).congr fun k ↦ ?_
  rw [← mul_assoc, inv_mul_cancel₀ hκ_pos.ne', one_mul]

/-- **Theorem 1 (`\ref{twisted statement}`)**: for a `(v, α)`-non-singular matrix `A` and an
`n`-tuple of monotonically decreasing nonnegative functions `Ψ` satisfying
`Ψ i r ≤ C_i * r ^ (-(v_i * m / n))` for `r ≥ 1`, if there exists `ε > 0` such that
`∑_{ℓ ∈ L_α(v, A, ε)} 2^{m ℓ} ∏_i Ψ_i(2^ℓ)` diverges, then `volume (twistedApproxSet A α Ψ) = 1`. -/
theorem volume_twistedApproxSet_eq_one_of_not_isWeightedSingular {n m : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    {A : Matrix (Fin n) (Fin m) ℝ} (hnsing : ¬IsWeightedSingular v α A)
    {Ψ : Fin n → ℝ → ℝ}
    (hΨ_nonneg : ∀ i : Fin n, ∀ r : ℝ, 0 < r → 0 ≤ Ψ i r)
    (hΨ_anti : ∀ i : Fin n, AntitoneOn (Ψ i) (Set.Ioi 0))
    (hΨ_asymp : ∀ i : Fin n, ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      Ψ i r ≤ C * r ^ (-(v i * ((m : ℝ) / n))))
    {ε : ℝ} (hε : 0 < ε)
    (hdiv : ¬Summable (fun ℓ : returnLevelSet v α A ε ↦
      (2 : ℝ) ^ (m * (ℓ : ℕ)) * ∏ i : Fin n, Ψ i ((2 : ℝ) ^ (ℓ : ℕ)))) :
    volume (twistedApproxSet A α Ψ) = 1 := by
  classical
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hε_inf : (returnLevelSet v α A ε).Infinite := fun hfin ↦ by
    have : Finite (returnLevelSet v α A ε) := hfin.to_subtype
    exact hdiv (Summable.of_finite)
  let ℓ : ℕ → ℕ := Nat.nth (· ∈ returnLevelSet v α A ε)
  have hdiv_seq : ¬Summable (fun k : ℕ ↦ (2 : ℝ) ^ (m * ℓ k) * ∏ i : Fin n, Ψ i ((2 : ℝ) ^ ℓ k)) :=
    (summable_equiv_nat_of_infinite
      (f := fun k : ℕ ↦ (2 : ℝ) ^ (m * k) * ∏ i : Fin n, Ψ i ((2 : ℝ) ^ k)) hε_inf).not.mp
      hdiv
  have hΨ_pos : ∀ k : ℕ, ∀ i : Fin n, 0 < Ψ i ((2 : ℝ) ^ ℓ k) := by
    intro k₀ i₀
    by_contra! hle
    have hzero : Ψ i₀ ((2 : ℝ) ^ ℓ k₀) = 0 :=
      le_antisymm hle (hΨ_nonneg i₀ _ (pow_pos zero_lt_two _))
    apply hdiv_seq
    refine summable_of_ge_zero k₀ fun k hk ↦ ?_
    have hℓ_le : (2 : ℝ) ^ ℓ k₀ ≤ (2 : ℝ) ^ ℓ k := by
      gcongr
      · norm_num
      · exact (Nat.nth_strictMono hε_inf).monotone hk
    have hki : Ψ i₀ ((2 : ℝ) ^ ℓ k) = 0 :=
      le_antisymm ((hΨ_anti i₀ (pow_pos zero_lt_two _) (pow_pos zero_lt_two _) hℓ_le).trans_eq
        hzero) (hΨ_nonneg i₀ _ (pow_pos zero_lt_two _))
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hki, mul_zero]
  choose C hC using hΨ_asymp
  obtain ⟨M, hM_ge_one, hM_bound⟩ :
      ∃ M : ℝ, 1 ≤ M ∧ ∀ i : Fin n, 2 * C i / ε ≤ M :=
    ⟨max 1 (Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ 2 * C i / ε),
      le_max_left _ _,
      fun i ↦ (Finset.le_sup' (fun j : Fin n ↦ 2 * C j / ε) (Finset.mem_univ i)).trans
        (le_max_right _ _)⟩
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge_one
  let J' : ℕ → Set (Fin n → ℝ) := fun k ↦
    {y : Fin n → ℝ | ∃ q : Fin m → ℤ,
      (dyadicSeparationConst α / 4) * (2 : ℝ) ^ ℓ k ≤ weightedIntSupNorm α q ∧
        weightedIntSupNorm α q ≤ dyadicSeparationConst α * (2 : ℝ) ^ ℓ k ∧
        y = fractVec (A *ᵥ fun j ↦ (q j : ℝ))}
  let ρ' : ℕ → Fin n → ℝ := fun k i ↦
    (ε / 2) * (2 : ℝ) ^ (-((ℓ k : ℝ) * v i * ((m : ℝ) / n)))
  let ψ' : ℕ → Fin n → ℝ := fun k i ↦ M⁻¹ * Ψ i ((2 : ℝ) ^ ℓ k)
  have hubiq : IsLocallyUbiquitousRect J' ρ' :=
    (localUbiquitous_twisted_dyadic_separation hn hm hv hα hnsing hε hε_inf).2
  have hψ_pos : ∀ k i, 0 < ψ' k i := fun k i ↦
    mul_pos (inv_pos.mpr hM_pos) (hΨ_pos k i)
  have hψ_le : ∀ k i, ψ' k i ≤ ρ' k i := fun k i ↦ by
    have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ k := one_le_pow₀ one_le_two
    have hCi := hC i ((2 : ℝ) ^ ℓ k) h2ge
    have hpow_eq : ((2 : ℝ) ^ ℓ k) ^ (-(v i * ((m : ℝ) / n))) =
        (2 : ℝ) ^ (-((ℓ k : ℝ) * v i * ((m : ℝ) / n))) := by
      rw [← Real.rpow_natCast (2 : ℝ) (ℓ k), ← Real.rpow_mul zero_le_two]
      congr 1; ring
    have hC_le : C i ≤ M * (ε / 2) := by
      have h1 := (div_le_iff₀ hε).mp (hM_bound i)
      linarith
    calc M⁻¹ * Ψ i ((2 : ℝ) ^ ℓ k)
        ≤ M⁻¹ * (C i * ((2 : ℝ) ^ ℓ k) ^ (-(v i * ((m : ℝ) / n)))) :=
          mul_le_mul_of_nonneg_left hCi (inv_nonneg.mpr hM_pos.le)
      _ ≤ M⁻¹ * ((M * (ε / 2)) * (2 : ℝ) ^ (-((ℓ k : ℝ) * v i * ((m : ℝ) / n)))) := by
          rw [hpow_eq]; gcongr
      _ = ρ' k i := by
          dsimp only [ρ']
          rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]
  have hψ_anti : ∀ i : Fin n, Antitone (fun k ↦ ψ' k i) := fun i k₁ k₂ hk ↦ by
    have h2le : (2 : ℝ) ^ ℓ k₁ ≤ (2 : ℝ) ^ ℓ k₂ := by
      gcongr
      · norm_num
      · exact (Nat.nth_strictMono hε_inf).monotone hk
    exact mul_le_mul_of_nonneg_left
      (hΨ_anti i (pow_pos zero_lt_two _) (pow_pos zero_lt_two _) h2le)
      (inv_nonneg.mpr hM_pos.le)
  have hℓ_atTop : Filter.Tendsto ℓ Filter.atTop Filter.atTop :=
    (Nat.nth_strictMono hε_inf).tendsto_atTop
  have hρ_zero : ∀ i : Fin n, Filter.Tendsto (fun k ↦ ρ' k i) Filter.atTop (nhds 0) :=
      fun i ↦ by
    have hexp : 0 < v i * ((m : ℝ) / n) := mul_pos (hv.pos i) (div_pos hm0 hn0)
    have hpow : Filter.Tendsto (fun k ↦ ((2 : ℝ) ^ (-(v i * ((m : ℝ) / n)))) ^ ℓ k)
        Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg zero_le_two _)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hexp))).comp hℓ_atTop
    have hcongr :
        (fun k ↦ ρ' k i) =
          fun k ↦ (ε / 2) * ((2 : ℝ) ^ (-(v i * ((m : ℝ) / n)))) ^ ℓ k := by
      ext k
      dsimp only [ρ']
      congr 1
      rw [← Real.rpow_natCast _ (ℓ k), ← Real.rpow_mul zero_le_two]
      congr 1; ring
    rw [hcongr]
    simpa using hpow.const_mul (ε / 2)
  have hreg : ∃ c : ℝ, IsSeqCRegular c ρ' :=
    isSeqCRegular_twisted_rho hn hm hv hε.le (Nat.nth_strictMono hε_inf)
  have hdiv_ratio : ¬Summable (fun k : ℕ ↦ ∏ i : Fin n, (ψ' k i / ρ' k i)) :=
    not_summable_ratio_twisted hn hv hε hM_pos hdiv_seq
  have hfull : volume (Set.Icc (0 : Fin n → ℝ) 1 ∩ rectLimsup J' ψ') = 1 :=
    volume_inter_rectLimsup_eq_one (J := J') (ρ := ρ') (ψ := ψ')
      hubiq hψ_pos hψ_le hψ_anti hρ_zero (Or.inl hreg) hdiv_ratio
  have hsub : Set.Icc (0 : Fin n → ℝ) 1 ∩ rectLimsup J' ψ' ⊆ twistedApproxSet A α Ψ :=
    rectLimsup_dyadic_subset_twistedApproxSet hm hα A hΨ_nonneg hΨ_anti hℓ_atTop
      hM_pos hM_ge_one
  have hIcc_vol : volume (Set.Icc (0 : Fin n → ℝ) 1) = 1 := by
    rw [Real.volume_Icc_pi]; simp
  exact le_antisymm ((measure_mono (twistedApproxSet_subset_Icc A α Ψ)).trans_eq hIcc_vol)
    (hfull.symm.trans_le (measure_mono hsub))

end TheoremOne

/-! ### Convergence Theorem and Corollary 1 (`\ref{bad_corollary}`) -/

section ConvergenceAndCorollaryOne

/-- **Convergence Borel--Cantelli theorem**: for any weight vector `α` and monotonically decreasing
nonnegative functions `Ψ`, if `∑_{r ≥ 1} r^{m - 1} ∏_i Ψ_i(r)` converges, then
`volume (twistedApproxSet A α Ψ) = 0`. -/
theorem volume_twistedApproxSet_eq_zero_of_summable {n m : ℕ} (hm : 1 ≤ m)
    {α : Fin m → ℝ} (hα : IsWeightVec α) (A : Matrix (Fin n) (Fin m) ℝ)
    {Ψ : Fin n → ℝ → ℝ}
    (hΨ_nonneg : ∀ i : Fin n, ∀ r : ℝ, 0 < r → 0 ≤ Ψ i r)
    (hΨ_anti : ∀ i : Fin n, AntitoneOn (Ψ i) (Set.Ioi 0))
    (hsum : Summable (fun r : ℕ ↦
      ((r + 1 : ℕ) : ℝ) ^ (m - 1) * ∏ i : Fin n, Ψ i ((r + 1 : ℕ) : ℝ))) :
    volume (twistedApproxSet A α Ψ) = 0 := by
  classical
  let shell : ℕ → Finset (Fin m → ℤ) := fun k ↦
    @Finset.filter _ (fun q : Fin m → ℤ ↦ (2 : ℝ) ^ k ≤ weightedIntSupNorm α q)
      (Classical.decPred _) (weightedIntBall α ((2 : ℝ) ^ (k + 1)))
  let U : ℕ → Set (Fin n → ℝ) := fun k ↦
    ⋃ q ∈ shell k, {b ∈ Set.Icc (0 : Fin n → ℝ) 1 | ∃ p : Fin n → ℤ, ∀ i : Fin n,
      |(A *ᵥ (fun j ↦ (q j : ℝ))) i - b i - (p i : ℝ)| < Ψ i ((2 : ℝ) ^ k)}
  have hsub_limsup : twistedApproxSet A α Ψ ⊆ Filter.limsup U Filter.atTop := by
    intro b hb
    rw [mem_twistedApproxSet_iff_infinite_q] at hb
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
    intro N
    let used : Finset (Fin m → ℤ) := (Finset.range N).biUnion shell
    obtain ⟨q, ⟨hq0, p, hqp⟩, hq_not⟩ :=
      (hb.2.sdiff used.finite_toSet).nonempty
    have hq_ge1 : (1 : ℝ) ≤ weightedIntSupNorm α q :=
      one_le_weightedIntSupNorm_of_ne_zero hα.pos hq0
    let k : ℕ := Nat.log 2 ⌊weightedIntSupNorm α q⌋₊
    have hq_nn : 0 ≤ weightedIntSupNorm α q := weightedIntSupNorm_nonneg α q
    have hfl_pos : 0 < ⌊weightedIntSupNorm α q⌋₊ := Nat.floor_pos.mpr hq_ge1
    have h2k_le : (2 : ℝ) ^ k ≤ weightedIntSupNorm α q := by
      have := Nat.pow_log_le_self 2 hfl_pos.ne'
      exact_mod_cast (le_trans (Nat.cast_le.mpr this) (Nat.floor_le hq_nn))
    have hq_lt_2k1 : weightedIntSupNorm α q < (2 : ℝ) ^ (k + 1) := by
      have hlt : ⌊weightedIntSupNorm α q⌋₊ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two _
      have hlt' : (⌊weightedIntSupNorm α q⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hlt
      exact (Nat.lt_floor_add_one _).trans_le hlt'
    have hq_shell : q ∈ shell k := Finset.mem_filter.mpr
      ⟨(mem_weightedIntBall_iff hα.pos (pow_nonneg zero_le_two _) q).mpr hq_lt_2k1.le, h2k_le⟩
    have hk_ge : N ≤ k := by
      by_contra! hlt
      exact hq_not (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hlt, hq_shell⟩)
    refine ⟨k, hk_ge, mem_iUnion₂.mpr ⟨q, hq_shell, hb.1, p, fun i ↦ (hqp i).trans_le ?_⟩⟩
    exact hΨ_anti i (pow_pos zero_lt_two _) (zero_lt_one.trans_le hq_ge1) h2k_le
  have hprod_anti : AntitoneOn (fun r : ℝ ↦ ∏ i : Fin n, Ψ i r) (Set.Ioi 0) :=
    fun x hx y hy hxy ↦ Finset.prod_le_prod₀ (fun i _ ↦ hΨ_nonneg i y hy)
      fun i _ ↦ hΨ_anti i hx hy hxy
  have hprod_nn : ∀ r : ℝ, 0 < r → 0 ≤ ∏ i : Fin n, Ψ i r := fun r hr ↦
    Finset.prod_nonneg fun i _ ↦ hΨ_nonneg i r hr
  have hdyadic : Summable (fun k : ℕ ↦ (2 : ℝ) ^ (m * k) * ∏ i : Fin n, Ψ i ((2 : ℝ) ^ k)) :=
    summable_dyadic_of_summable_rpow_mul hm hprod_nn hprod_anti hsum
  let C : ℝ := (6 : ℝ) ^ m * (2 : ℝ) ^ n
  have hC_nn : 0 ≤ C := by positivity
  have hU_le (k : ℕ) :
      volume (U k) ≤
        ENNReal.ofReal (C * ((2 : ℝ) ^ (m * k) * ∏ i : Fin n, Ψ i ((2 : ℝ) ^ k))) := by
    have hshell_card : ((shell k).card : ℝ) ≤ (6 : ℝ) ^ m * (2 : ℝ) ^ (m * k) := by
      have hsub_ball : (shell k : Set (Fin m → ℤ)) ⊆
          {q : Fin m → ℤ | weightedIntSupNorm α q ≤ (2 : ℝ) ^ (k + 1)} := fun q hq ↦
        (mem_weightedIntBall_iff hα.pos (pow_nonneg zero_le_two _) q).mp
          (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1
      have hnc : ((shell k).card : ℝ) ≤
          ({q : Fin m → ℤ | weightedIntSupNorm α q ≤ (2 : ℝ) ^ (k + 1)}.ncard : ℝ) := by
        rw [← Set.ncard_coe_finset (shell k)]
        exact_mod_cast Set.ncard_le_ncard hsub_ball
          (finite_setOf_weightedIntSupNorm_le hα.pos _)
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ one_le_two
      refine hnc.trans ((ncard_weightedIntSupNorm_le_mul_pow hα h2ge1).trans_eq ?_)
      rw [pow_succ, ← mul_pow, ← mul_assoc, mul_right_comm (3 : ℝ) ((2 : ℝ) ^ k) 2,
        show (3 : ℝ) * 2 = 6 by norm_num, mul_pow, ← pow_mul, mul_comm k m]
    calc volume (U k)
        ≤ ∑ q ∈ shell k, volume {b ∈ Set.Icc (0 : Fin n → ℝ) 1 | ∃ p : Fin n → ℤ,
            ∀ i : Fin n, |(A *ᵥ (fun j ↦ (q j : ℝ))) i - b i - (p i : ℝ)| < Ψ i ((2 : ℝ) ^ k)} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _q ∈ shell k,
            ENNReal.ofReal ((2 : ℝ) ^ n * ∏ i : Fin n, Ψ i ((2 : ℝ) ^ k)) :=
          Finset.sum_le_sum fun q _ ↦
            volume_Icc_inter_mulVec_sub_lt_le _ _ fun i ↦ hΨ_nonneg i _ (pow_pos zero_lt_two _)
      _ = ENNReal.ofReal (((shell k).card : ℝ) *
            ((2 : ℝ) ^ n * ∏ i : Fin n, Ψ i ((2 : ℝ) ^ k))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (C * ((2 : ℝ) ^ (m * k) * ∏ i : Fin n, Ψ i ((2 : ℝ) ^ k))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc ((shell k).card : ℝ) * ((2 : ℝ) ^ n * ∏ i : Fin n, Ψ i ((2 : ℝ) ^ k))
              ≤ ((6 : ℝ) ^ m * (2 : ℝ) ^ (m * k)) *
                  ((2 : ℝ) ^ n * ∏ i : Fin n, Ψ i ((2 : ℝ) ^ k)) :=
                mul_le_mul_of_nonneg_right hshell_card
                  (mul_nonneg (pow_nonneg zero_le_two _) (hprod_nn _ (pow_pos zero_lt_two _)))
            _ = C * ((2 : ℝ) ^ (m * k) * ∏ i : Fin n, Ψ i ((2 : ℝ) ^ k)) := by
                dsimp only [C]; ring
  have hsum_top : (∑' k : ℕ, volume (U k)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hU_le)
    have hnonneg : ∀ k : ℕ, 0 ≤ C * ((2 : ℝ) ^ (m * k) * ∏ i : Fin n, Ψ i ((2 : ℝ) ^ k)) :=
      fun k ↦ mul_nonneg hC_nn (mul_nonneg (pow_nonneg zero_le_two _)
        (hprod_nn _ (pow_pos zero_lt_two _)))
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg (hdyadic.mul_left C)]
    exact ENNReal.ofReal_ne_top
  exact measure_mono_null hsub_limsup (measure_limsup_atTop_eq_zero hsum_top)

/-- **Corollary 1 (`\ref{bad_corollary}`, divergence case)**: for `(v, α)`-badly approximable `A`
and monotonically decreasing nonnegative `Ψ` with `Ψ i r ≪ r^(-v_i m / n)`, if
`∑_{r ≥ 1} r^{m - 1} ∏_i Ψ_i(r)` diverges, then `volume (twistedApproxSet A α Ψ) = 1`. -/
theorem volume_twistedApproxSet_eq_one_of_isWeightedBadlyApproximable {n m : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    {A : Matrix (Fin n) (Fin m) ℝ} (hbad : IsWeightedBadlyApproximable v α A)
    {Ψ : Fin n → ℝ → ℝ}
    (hΨ_nonneg : ∀ i : Fin n, ∀ r : ℝ, 0 < r → 0 ≤ Ψ i r)
    (hΨ_anti : ∀ i : Fin n, AntitoneOn (Ψ i) (Set.Ioi 0))
    (hΨ_asymp : ∀ i : Fin n, ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      Ψ i r ≤ C * r ^ (-(v i * ((m : ℝ) / n))))
    (hdiv : ¬Summable (fun r : ℕ ↦
      ((r + 1 : ℕ) : ℝ) ^ (m - 1) * ∏ i : Fin n, Ψ i ((r + 1 : ℕ) : ℝ))) :
    volume (twistedApproxSet A α Ψ) = 1 := by
  have hnsing : ¬IsWeightedSingular v α A := hbad.not_isWeightedSingular hn hm hv hα
  obtain ⟨ε, hε, k₀, hk₀⟩ :=
    (isWeightedBadlyApproximable_iff_exists_ici_subset_returnLevelSet hn hm hv hα A).mp hbad
  have hprod_anti : AntitoneOn (fun r : ℝ ↦ ∏ i : Fin n, Ψ i r) (Set.Ioi 0) :=
    fun x hx y hy hxy ↦ Finset.prod_le_prod₀ (fun i _ ↦ hΨ_nonneg i y hy)
      fun i _ ↦ hΨ_anti i hx hy hxy
  have hprod_nn : ∀ r : ℝ, 0 < r → 0 ≤ ∏ i : Fin n, Ψ i r := fun r hr ↦
    Finset.prod_nonneg fun i _ ↦ hΨ_nonneg i r hr
  have hdy_div : ¬Summable (fun k : ℕ ↦
      (2 : ℝ) ^ (m * (k + k₀)) * ∏ i : Fin n, Ψ i ((2 : ℝ) ^ (k + k₀))) :=
    not_summable_dyadic_of_not_summable_rpow_mul hm hprod_nn hprod_anti k₀ hdiv
  have hret_div : ¬Summable (fun ℓ : returnLevelSet v α A ε ↦
      (2 : ℝ) ^ (m * (ℓ : ℕ)) * ∏ i : Fin n, Ψ i ((2 : ℝ) ^ (ℓ : ℕ))) := by
    intro hsum
    apply hdy_div
    let f : ℕ → returnLevelSet v α A ε := fun k ↦ ⟨k + k₀, hk₀ (Nat.le_add_left k₀ k)⟩
    have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ by
      have : k₁ + k₀ = k₂ + k₀ := congrArg Subtype.val h
      omega
    have hcomp := hsum.comp_injective hf_inj
    exact hcomp.congr fun k ↦ rfl
  exact volume_twistedApproxSet_eq_one_of_not_isWeightedSingular hn hm hv hα hnsing
    hΨ_nonneg hΨ_anti hΨ_asymp hε hret_div

/-- **Corollary 1 (`\ref{bad_corollary}`, complete `0`--`1` dichotomy)**: for `(v, α)`-badly
approximable `A` and decreasing `Ψ` with `Ψ i r ≪ r^(-v_i m / n)`, `volume (twistedApproxSet A α Ψ)`
equals `0` when `∑ r^{m-1} ∏ Ψ_i(r)` converges and `1` when it diverges. -/
theorem volume_twistedApproxSet_zero_one_of_isWeightedBadlyApproximable {n m : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    {A : Matrix (Fin n) (Fin m) ℝ} (hbad : IsWeightedBadlyApproximable v α A)
    {Ψ : Fin n → ℝ → ℝ}
    (hΨ_nonneg : ∀ i : Fin n, ∀ r : ℝ, 0 < r → 0 ≤ Ψ i r)
    (hΨ_anti : ∀ i : Fin n, AntitoneOn (Ψ i) (Set.Ioi 0))
    (hΨ_asymp : ∀ i : Fin n, ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      Ψ i r ≤ C * r ^ (-(v i * ((m : ℝ) / n)))) :
    (Summable (fun r : ℕ ↦
        ((r + 1 : ℕ) : ℝ) ^ (m - 1) * ∏ i : Fin n, Ψ i ((r + 1 : ℕ) : ℝ)) →
      volume (twistedApproxSet A α Ψ) = 0) ∧
    (¬Summable (fun r : ℕ ↦
        ((r + 1 : ℕ) : ℝ) ^ (m - 1) * ∏ i : Fin n, Ψ i ((r + 1 : ℕ) : ℝ)) →
      volume (twistedApproxSet A α Ψ) = 1) :=
  ⟨fun hsum ↦ volume_twistedApproxSet_eq_zero_of_summable hm hα A hΨ_nonneg hΨ_anti hsum,
   volume_twistedApproxSet_eq_one_of_isWeightedBadlyApproximable hn hm hv hα hbad
      hΨ_nonneg hΨ_anti hΨ_asymp⟩

end ConvergenceAndCorollaryOne

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- For `n = m = 2` and any shared weight vector `w : Fin 2 → ℝ`, the diagonal matrix
`Matrix.diagonal (fun _ : Fin 2 ↦ √2)` is `(w, w)`-badly approximable. -/
theorem isWeightedBadlyApproximable_sqrt_two_diag_of_eq {w : Fin 2 → ℝ} (hw : IsWeightVec w) :
    IsWeightedBadlyApproximable w w (Matrix.diagonal (fun _ : Fin 2 ↦ √2)) := by
  obtain ⟨c, hc, hsqrt⟩ := TauCeti.badlyApproximable_iff.mp TauCeti.badlyApproximable_sqrt_two
  have hcoord : ∀ (z p : ℤ), z ≠ 0 → c ≤ |(z : ℝ)| * |√2 * (z : ℝ) - (p : ℝ)| := by
    intro z p hz
    have hnat : 0 < z.natAbs := Int.natAbs_pos.mpr hz
    rcases le_or_gt 0 z with hz0 | hz0
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
      have hk : 0 < k := by exact_mod_cast hnat
      have h1 := hsqrt k hk
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k))
      rw [mul_comm √2 (k : ℝ)]
      exact round_le ((k : ℝ) * √2) p
    · obtain ⟨k, hk_eq⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hz0.le)
      have hkpos : 0 < k := by omega
      have hzeq : (z : ℝ) = -(k : ℝ) := by
        have : z = -(k : ℤ) := by omega
        simp [this]
      have h1 := hsqrt k hkpos
      rw [hzeq, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k))
      have habs : |√2 * -(k : ℝ) - (p : ℝ)| = |(k : ℝ) * √2 - ((-p : ℤ) : ℝ)| := by
        rw [← abs_neg]; congr 1; push_cast; ring
      rw [habs]
      exact round_le ((k : ℝ) * √2) (-p)
  rw [isWeightedBadlyApproximable_iff_of_pos (by decide) (by decide) hw.pos]
  let c₀ : ℝ := min (c ^ (w 0)⁻¹) (c ^ (w 1)⁻¹)
  have hc₀ : 0 < c₀ := lt_min (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hc _)
  refine ⟨c₀, hc₀, 1, fun q p hq1 ↦ ?_⟩
  have hpow1 : ((Nat.succ 1 : ℝ) / (Nat.succ 1 : ℝ)) = 1 := by norm_num
  rw [hpow1, Real.rpow_one]
  rw [weightedIntSupNorm_def, weightedSupNorm_eq_sup'] at hq1
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin 2 ↦ |(q j : ℝ)| ^ (w j)⁻¹)
  have hq_norm : weightedIntSupNorm w q = |(q i : ℝ)| ^ (w i)⁻¹ := by
    rw [weightedIntSupNorm_def, weightedSupNorm_eq_sup', hi]
  have hi_ge1 : (1 : ℝ) ≤ |(q i : ℝ)| ^ (w i)⁻¹ := hi ▸ hq1
  have hqi_ne : q i ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, abs_zero, Real.zero_rpow (inv_pos.mpr (hw.pos i)).ne'] at hi_ge1
    linarith
  have hpow_c : c ^ (w i)⁻¹ ≤
      (|(q i : ℝ)| * |√2 * (q i : ℝ) - (p i : ℝ)|) ^ (w i)⁻¹ :=
    Real.rpow_le_rpow hc.le (hcoord (q i) (p i) hqi_ne) (inv_pos.mpr (hw.pos i)).le
  rw [Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] at hpow_c
  have hc₀_le : c₀ ≤ c ^ (w i)⁻¹ := by
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  have herr : |√2 * (q i : ℝ) - (p i : ℝ)| ^ (w i)⁻¹ ≤
      weightedSupNorm w (fun j ↦
        (Matrix.diagonal (fun _ : Fin 2 ↦ √2) *ᵥ (fun k ↦ (q k : ℝ))) j - (p j : ℝ)) := by
    have hle := le_weightedSupNorm w
      (fun j ↦ (Matrix.diagonal (fun _ : Fin 2 ↦ √2) *ᵥ (fun k ↦ (q k : ℝ))) j - (p j : ℝ)) i
    simpa [Matrix.mulVec_diagonal] using hle
  calc c₀ ≤ c ^ (w i)⁻¹ := hc₀_le
    _ ≤ |(q i : ℝ)| ^ (w i)⁻¹ * |√2 * (q i : ℝ) - (p i : ℝ)| ^ (w i)⁻¹ := hpow_c
    _ ≤ weightedIntSupNorm w q *
          weightedSupNorm w (fun j ↦
            (Matrix.diagonal (fun _ : Fin 2 ↦ √2) *ᵥ (fun k ↦ (q k : ℝ))) j - (p j : ℝ)) := by
        rw [hq_norm]
        exact mul_le_mul_of_nonneg_left herr (Real.rpow_nonneg (abs_nonneg _) _)

/-- Full-measure witness for Theorem 1 and Corollary 1 (`n = m = 2`, equal weights `![1, 1]`,
`A = diag(√2, √2)`, `Ψ i r = r⁻¹`): `volume (twistedApproxSet A ![1, 1] (fun _ r ↦ r⁻¹)) = 1`. -/
theorem volume_twistedApproxSet_sqrt_two_diag_inv_eq_one :
    volume (twistedApproxSet (Matrix.diagonal (fun _ : Fin 2 ↦ √2)) (![1, 1] : Fin 2 → ℝ)
      (fun _ r ↦ r⁻¹)) = 1 := by
  have h11 : IsWeightVec (![1, 1] : Fin 2 → ℝ) :=
    ⟨fun i ↦ by fin_cases i <;> norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
  refine volume_twistedApproxSet_eq_one_of_isWeightedBadlyApproximable (n := 2) (m := 2)
    (by decide) (by decide) h11 h11 isWeightedBadlyApproximable_sqrt_two_diag_finTwo
    (fun _ r hr ↦ (inv_pos.mpr hr).le)
    (fun _ a ha b _ hab ↦ inv_anti₀ ha hab)
    (fun i ↦ ⟨1, fun r _ ↦ by
      have h1i : (![1, 1] : Fin 2 → ℝ) i = 1 := by fin_cases i <;> rfl
      simp [h1i, Real.rpow_neg_one]⟩) ?_
  intro hsum
  apply Real.not_summable_natCast_inv
  rw [← summable_nat_add_iff 1]
  refine hsum.congr fun r ↦ ?_
  have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  simp only [Nat.reduceSub, pow_one, Fin.prod_univ_two]
  field_simp [hr_pos.ne']

/-- Null-measure witness for Corollary 1 (`n = m = 2`, equal weights `![1, 1]`,
`A = diag(√2, √2)`, `Ψ i r = r ^ (-2)`):
`volume (twistedApproxSet A ![1, 1] (fun _ r ↦ r ^ (-(2 : ℝ)))) = 0`. -/
theorem volume_twistedApproxSet_sqrt_two_diag_inv_sq_eq_zero :
    volume (twistedApproxSet (Matrix.diagonal (fun _ : Fin 2 ↦ √2)) (![1, 1] : Fin 2 → ℝ)
      (fun _ r ↦ r ^ (-(2 : ℝ)))) = 0 := by
  have h11 : IsWeightVec (![1, 1] : Fin 2 → ℝ) :=
    ⟨fun i ↦ by fin_cases i <;> norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
  refine (volume_twistedApproxSet_zero_one_of_isWeightedBadlyApproximable (n := 2) (m := 2)
    (by decide) (by decide) h11 h11 isWeightedBadlyApproximable_sqrt_two_diag_finTwo
    (fun _ r _ ↦ Real.rpow_nonneg (by linarith) _)
    (fun _ a ha _ _ hab ↦ Real.rpow_le_rpow_of_nonpos ha hab (by norm_num))
    (fun i ↦ ⟨1, fun r hr ↦ by
      have h1i : (![1, 1] : Fin 2 → ℝ) i = 1 := by fin_cases i <;> rfl
      rw [h1i, one_mul, show ((2 : ℕ) : ℝ) / (2 : ℕ) = 1 by norm_num, mul_one]
      exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num : -(2 : ℝ) ≤ -1)⟩)).1 ?_
  have h3 : Summable (fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) ^ (-(3 : ℝ))) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
  refine h3.congr fun r ↦ ?_
  have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  simp only [Nat.reduceSub, pow_one, Fin.prod_univ_two]
  calc ((r + 1 : ℕ) : ℝ) ^ (-(3 : ℝ))
      = ((r + 1 : ℕ) : ℝ) ^ ((1 : ℝ) + (-(2 : ℝ) + -(2 : ℝ))) := by congr 1; norm_num
    _ = ((r + 1 : ℕ) : ℝ) ^ (1 : ℝ) *
          (((r + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) * ((r + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) := by
        rw [Real.rpow_add hr_pos, Real.rpow_add hr_pos]
    _ = ((r + 1 : ℕ) : ℝ) *
          (((r + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) * ((r + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) := by
        rw [Real.rpow_one]

/-- Full-measure witness with non-equal weights (`n = m = 2`, `v = α = ![3 / 4, 5 / 4]`,
`A = diag(√2, √2)`, `Ψ i r = r ^ (-(v i))`): `volume (twistedApproxSet A α Ψ) = 1`. -/
theorem volume_twistedApproxSet_sqrt_two_diag_weighted_eq_one :
    let w : Fin 2 → ℝ := ![3 / 4, 5 / 4]
    volume (twistedApproxSet (Matrix.diagonal (fun _ : Fin 2 ↦ √2)) w
      (fun i r ↦ r ^ (-w i))) = 1 := by
  intro w
  have hw : IsWeightVec w := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [w], ?_⟩
    rw [Fin.sum_univ_two]
    norm_num [w]
  refine volume_twistedApproxSet_eq_one_of_isWeightedBadlyApproximable (n := 2) (m := 2)
    (by decide) (by decide) hw hw (isWeightedBadlyApproximable_sqrt_two_diag_of_eq hw)
    (fun i r hr ↦ Real.rpow_nonneg hr.le _)
    (fun i a ha _ _ hab ↦ Real.rpow_le_rpow_of_nonpos ha hab (neg_nonpos.mpr (hw.nonneg i)))
    (fun i ↦ ⟨1, fun r _ ↦ by
      rw [one_mul, show ((2 : ℕ) : ℝ) / (2 : ℕ) = 1 by norm_num, mul_one]⟩) ?_
  intro hsum
  apply Real.not_summable_natCast_inv
  rw [← summable_nat_add_iff 1]
  refine hsum.congr fun r ↦ ?_
  have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  simp only [Nat.reduceSub, pow_one, Fin.prod_univ_two]
  have hsum_w : w 0 + w 1 = 2 := by simpa [Fin.sum_univ_two] using hw.sum_eq
  calc ((r + 1 : ℕ) : ℝ) *
        (((r + 1 : ℕ) : ℝ) ^ (-w 0) * ((r + 1 : ℕ) : ℝ) ^ (-w 1))
      = ((r + 1 : ℕ) : ℝ) ^ (1 : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (-w 0 + -w 1) := by
        rw [Real.rpow_one, Real.rpow_add hr_pos]
    _ = ((r + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_add hr_pos]
        congr 1
        linarith
    _ = (((r + 1 : ℕ) : ℝ))⁻¹ := Real.rpow_neg_one _

/-- Null-measure witness with non-equal weights (`n = m = 2`, `v = α = ![3 / 4, 5 / 4]`,
`A = diag(√2, √2)`, `Ψ i r = r ^ (-(2 * v i))`): `volume (twistedApproxSet A α Ψ) = 0`. -/
theorem volume_twistedApproxSet_sqrt_two_diag_weighted_eq_zero :
    let w : Fin 2 → ℝ := ![3 / 4, 5 / 4]
    volume (twistedApproxSet (Matrix.diagonal (fun _ : Fin 2 ↦ √2)) w
      (fun i r ↦ r ^ (-(2 * w i)))) = 0 := by
  intro w
  have hw : IsWeightVec w := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [w], ?_⟩
    rw [Fin.sum_univ_two]
    norm_num [w]
  refine (volume_twistedApproxSet_zero_one_of_isWeightedBadlyApproximable (n := 2) (m := 2)
    (by decide) (by decide) hw hw (isWeightedBadlyApproximable_sqrt_two_diag_of_eq hw)
    (Ψ := fun i r ↦ r ^ (-(2 * w i)))
    (fun i r hr ↦ Real.rpow_nonneg hr.le _)
    (fun i a ha _ _ hab ↦ Real.rpow_le_rpow_of_nonpos ha hab (by linarith [hw.nonneg i]))
    (fun i ↦ ⟨1, fun r hr ↦ by
      rw [one_mul, show ((2 : ℕ) : ℝ) / (2 : ℕ) = 1 by norm_num, mul_one]
      exact Real.rpow_le_rpow_of_exponent_le hr (by linarith [hw.nonneg i])⟩)).1 ?_
  have h3 : Summable (fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) ^ (-(3 : ℝ))) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
  refine h3.congr fun r ↦ ?_
  have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  simp only [Nat.reduceSub, pow_one, Fin.prod_univ_two]
  have hsum_w : w 0 + w 1 = 2 := by simpa [Fin.sum_univ_two] using hw.sum_eq
  calc ((r + 1 : ℕ) : ℝ) ^ (-(3 : ℝ))
      = ((r + 1 : ℕ) : ℝ) ^ ((1 : ℝ) + (-(2 * w 0) + -(2 * w 1))) := by
        congr 1; linarith
    _ = ((r + 1 : ℕ) : ℝ) ^ (1 : ℝ) *
          (((r + 1 : ℕ) : ℝ) ^ (-(2 * w 0)) * ((r + 1 : ℕ) : ℝ) ^ (-(2 * w 1))) := by
        rw [Real.rpow_add hr_pos, Real.rpow_add hr_pos]
    _ = ((r + 1 : ℕ) : ℝ) *
          (((r + 1 : ℕ) : ℝ) ^ (-(2 * w 0)) * ((r + 1 : ℕ) : ℝ) ^ (-(2 * w 1))) := by
        rw [Real.rpow_one]

end Witnesses

end Papers.arxiv_2307_13210
