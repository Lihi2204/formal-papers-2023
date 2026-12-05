module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton D. Baranov, Ilgiz R. Kayumov, Diana
   M. Khammatova, Ramis Sh. Khasyanov, "Weissler and Bernoulli type inequalities in Bergman
   spaces", arXiv:2302.05522 (v1), https://arxiv.org/abs/2302.05522v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Sequence, Convolution, and Modified Bessel Inequalities

Combinatorial, sequence-convolution, modified-Bessel, and logarithmic inequalities underlying
Weissler- and Bernoulli-type moment estimates on weighted Bergman spaces (`arXiv:2302.05522v1`,
`weissler2.tex`). All proofs rely strictly on standard Lean axioms.

## Main declarations

* **Multinomial reciprocal inequalities**:
  - `Papers.arxiv_2302_05522.prod_ge_prod_factorial_div_mul`: lower bound on `∏ i, g (j i)` over
    `j ∈ Finset.Nat.antidiagonalTuple n k` under the two-step ratio condition on `g`.
  - `Papers.arxiv_2302_05522.sum_inv_prod_factorial_antidiagonalTuple`: exact identity
    `∑ j ∈ Finset.Nat.antidiagonalTuple n k, (∏ i, ((j i).factorial : ℝ))⁻¹ = n ^ k / k!`.
  - `Papers.arxiv_2302_05522.sum_inv_prod_antidiagonalTuple_le`: sharp upper bound
    `∑ j ∈ Finset.Nat.antidiagonalTuple n k, (∏ i, g (j i))⁻¹ ≤ n ^ k / g k`.
* **Cross-ratio monotonicity and quadratic factorial convolution inequality**:
  - `Papers.arxiv_2302_05522.antitoneOn_div_natCast_mul_sub_one`: `m ↦ g m / (m * g (m - 1))`
    is antitone for `m ≥ 1`.
  - `Papers.arxiv_2302_05522.div_add_one_mul_mul_le_mul`,
    `Papers.arxiv_2302_05522.mul_le_div_add_one_mul_mul`: cross-ratio product inequalities
    `(p / (q + 1)) g_{p - 1} g_{q + 1} ≤ g_p g_q ≤ (q / (p + 1)) g_{p + 1} g_{q - 1}`.
  - `Papers.arxiv_2302_05522.sum_div_factorial_sq_mul_succ_le`: quadratic factorial convolution
    inequality proved by symmetric pairing and even/odd auxiliary recurrences.
  - `Papers.arxiv_2302_05522.lemma3_1_nonvacuous`: non-vacuity witness showing
    `g n = 1 / (n + 1)` satisfies all hypotheses and the conclusion of Lemma 3.1.
* **Modified Bessel series and logarithmic lower bounds**:
  - `Papers.arxiv_2302_05522.hasSum_pow_div_factorial_sq_besselI_zero`,
    `Papers.arxiv_2302_05522.tsum_pow_div_factorial_sq_eq_besselI_zero`: series evaluation
    `∑' k : ℕ, x ^ k / (k!)^2 = I_0(2 √x)` for `0 ≤ x`.
  - `Papers.arxiv_2302_05522.sq_mul_besselI_zero_sub_eight_mul_besselI_two_nonneg`:
    `0 ≤ t ^ 2 I_0(t) - 8 I_2(t)` for `0 ≤ t`.
  - `Papers.arxiv_2302_05522.sixteen_mul_log_besselI_zero_sub_nonneg`:
    `0 ≤ 16 log I_0(t) - 4 t ^ 2 + t ^ 4 / 4` for `0 ≤ t`.
  - `Papers.arxiv_2302_05522.div_add_one_le_log_besselI_zero_two_mul_sqrt`:
    `x / (x + 1) ≤ log I_0(2 √x)` for all `0 ≤ x`.
* **Logarithmic polynomial and bivariate rational inequalities**:
  - `Papers.arxiv_2302_05522.log_one_add_le_cubic`: `log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3`
    for `0 ≤ x`.
  - `Papers.arxiv_2302_05522.add_half_sub_one_add_mul_log_neg`:
    `x + y / 2 - (1 + x) log (1 + x + y / 4) < 0` for `0 < x` and `0 ≤ y ≤ 2 x ^ 2 / (1 + x)`.

## Source correspondence

* `weissler2.tex` (`arXiv:2302.05522v1`):
  - Section 2, lines 335–378:
    `Papers.arxiv_2302_05522.prod_ge_prod_factorial_div_mul`,
    `Papers.arxiv_2302_05522.sum_inv_prod_factorial_antidiagonalTuple`,
    `Papers.arxiv_2302_05522.sum_inv_prod_antidiagonalTuple_le`.
  - Section 3, lines 457–557:
    `Papers.arxiv_2302_05522.antitoneOn_div_natCast_mul_sub_one`,
    `Papers.arxiv_2302_05522.div_add_one_mul_mul_le_mul`,
    `Papers.arxiv_2302_05522.mul_le_div_add_one_mul_mul`,
    `Papers.arxiv_2302_05522.sum_div_factorial_sq_mul_succ_le`,
    `Papers.arxiv_2302_05522.lemma3_1_nonvacuous`.
  - Section 3, lines 580–637: `Papers.arxiv_2302_05522.hasSum_pow_div_factorial_sq_besselI_zero`,
    `Papers.arxiv_2302_05522.tsum_pow_div_factorial_sq_eq_besselI_zero`,
    `Papers.arxiv_2302_05522.sq_mul_besselI_zero_sub_eight_mul_besselI_two_nonneg`,
    `Papers.arxiv_2302_05522.sixteen_mul_log_besselI_zero_sub_nonneg`,
    `Papers.arxiv_2302_05522.div_add_one_le_log_besselI_zero_two_mul_sqrt`.
  - Section 4, lines 693–715:
    `Papers.arxiv_2302_05522.log_one_add_le_cubic`,
    `Papers.arxiv_2302_05522.add_half_sub_one_add_mul_log_neg`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_05522

open Real Set
open scoped Nat

/-! ### Multinomial reciprocal inequalities -/

private lemma cast_factorial_succ (n : ℕ) :
    ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
  rw [Nat.factorial_succ]; push_cast; ring

private lemma antitone_div_factorial_ratio {g : ℕ → ℝ}
    (hcond : ∀ m ≥ 1, g m / g (m - 1) ≥ (m : ℝ) / ((m : ℝ) + 1) * (g (m + 1) / g m)) :
    Antitone (fun l : ℕ ↦ (g (l + 1) / ((l + 1).factorial : ℝ)) / (g l / (l.factorial : ℝ))) := by
  refine antitone_nat_of_succ_le fun l ↦ ?_
  have hl := hcond (l + 1) (Nat.le_add_left 1 l)
  simp only [Nat.add_sub_cancel] at hl
  have h1 : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (l : ℝ) + 2 := by positivity
  have hdiv : (g (l + 2) / g (l + 1)) / ((l : ℝ) + 2) ≤ (g (l + 1) / g l) / ((l : ℝ) + 1) := by
    rw [div_le_div_iff₀ h2 h1]
    have hl' : ((l : ℝ) + 1) / ((l : ℝ) + 2) * (g (l + 2) / g (l + 1)) ≤ g (l + 1) / g l := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hl
    calc
      g (l + 2) / g (l + 1) * ((l : ℝ) + 1)
        = ((l : ℝ) + 1) / ((l : ℝ) + 2) * (g (l + 2) / g (l + 1)) * ((l : ℝ) + 2) := by
          field_simp
      _ ≤ g (l + 1) / g l * ((l : ℝ) + 2) := mul_le_mul_of_nonneg_right hl' h2.le
  have eqL : (g (l + 1) / ((l + 1).factorial : ℝ)) / (g l / (l.factorial : ℝ)) =
      (g (l + 1) / g l) / ((l : ℝ) + 1) := by
    rw [cast_factorial_succ]; field_simp
  have eqR : (g (l + 2) / ((l + 2).factorial : ℝ)) / (g (l + 1) / ((l + 1).factorial : ℝ)) =
      (g (l + 2) / g (l + 1)) / ((l : ℝ) + 2) := by
    rw [show l + 2 = (l + 1) + 1 by omega, cast_factorial_succ]; push_cast; field_simp; ring
  rwa [eqL, eqR]

private lemma div_factorial_add_le_mul {g : ℕ → ℝ} (hg0 : g 0 = 1) (hg_pos : ∀ m, 0 < g m)
    (hcond : ∀ m ≥ 1, g m / g (m - 1) ≥ (m : ℝ) / ((m : ℝ) + 1) * (g (m + 1) / g m))
    (a b : ℕ) :
    g (a + b) / ((a + b).factorial : ℝ) ≤
      (g a / (a.factorial : ℝ)) * (g b / (b.factorial : ℝ)) := by
  let u : ℕ → ℝ := fun m ↦ g m / (m.factorial : ℝ)
  have hu_pos : ∀ m, 0 < u m := fun m ↦ div_pos (hg_pos m) (by positivity)
  have hr : Antitone (fun l : ℕ ↦ u (l + 1) / u l) := antitone_div_factorial_ratio hcond
  change u (a + b) ≤ u a * u b
  induction a with
  | zero => simp [u, hg0]
  | succ a ih =>
    have hab : u (a + b + 1) / u (a + b) ≤ u (a + 1) / u a := hr (Nat.le_add_right a b)
    rw [Nat.succ_add, ← mul_div_cancel₀ (u (a + b + 1)) (hu_pos (a + b)).ne',
      ← mul_div_cancel₀ (u (a + 1)) (hu_pos a).ne']
    calc
      u (a + b) * (u (a + b + 1) / u (a + b))
        ≤ (u a * u b) * (u (a + 1) / u a) :=
        mul_le_mul ih hab (div_pos (hu_pos _) (hu_pos _)).le (mul_pos (hu_pos a) (hu_pos b)).le
      _ = u a * (u (a + 1) / u a) * u b := by ring

private lemma div_factorial_sum_le_prod {g : ℕ → ℝ} (hg0 : g 0 = 1) (hg_pos : ∀ m, 0 < g m)
    (hcond : ∀ m ≥ 1, g m / g (m - 1) ≥ (m : ℝ) / ((m : ℝ) + 1) * (g (m + 1) / g m)) :
    ∀ {n : ℕ} (j : Fin n → ℕ),
      g (∑ i, j i) / ((∑ i, j i).factorial : ℝ) ≤ ∏ i, (g (j i) / ((j i).factorial : ℝ))
  | 0, _ => by simp [hg0]
  | n + 1, j => by
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    refine (div_factorial_add_le_mul hg0 hg_pos hcond (j 0) (∑ i : Fin n, j i.succ)).trans ?_
    exact mul_le_mul_of_nonneg_left (div_factorial_sum_le_prod hg0 hg_pos hcond _)
      (div_pos (hg_pos (j 0)) (by positivity)).le

/-- For a positive sequence `g` with `g 0 = 1` satisfying
`g m / g (m - 1) ≥ (m / (m + 1)) * (g (m + 1) / g m)` for `m ≥ 1`, every tuple `j` of `n` natural
numbers summing to `k` satisfies `∏ i, g (j i) ≥ (∏ i, (j i)!) / k! * g k`. -/
theorem prod_ge_prod_factorial_div_mul {g : ℕ → ℝ} (hg0 : g 0 = 1)
    (hg_pos : ∀ m, 0 < g m)
    (hcond : ∀ m ≥ 1, g m / g (m - 1) ≥ (m : ℝ) / ((m : ℝ) + 1) * (g (m + 1) / g m))
    {n k : ℕ} {j : Fin n → ℕ} (hj : j ∈ Finset.Nat.antidiagonalTuple n k) :
    ∏ i, g (j i) ≥ (∏ i, ((j i).factorial : ℝ)) / (k.factorial : ℝ) * g k := by
  have hsum : ∑ i, j i = k := Finset.Nat.mem_antidiagonalTuple.mp hj
  have h := div_factorial_sum_le_prod hg0 hg_pos hcond j
  rw [hsum, Finset.prod_div_distrib] at h
  have hprod_pos : (0 : ℝ) < ∏ i, ((j i).factorial : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (j i))
  calc
    (∏ i, ((j i).factorial : ℝ)) / (k.factorial : ℝ) * g k
      = (∏ i, ((j i).factorial : ℝ)) * (g k / (k.factorial : ℝ)) := by ring
    _ ≤ ∏ i, g (j i) := (le_div_iff₀' hprod_pos).mp h

/-- The sum of reciprocal factorial products `∏ i, (j i)!⁻¹` over all `n`-tuples `j` of natural
numbers summing to `k` equals `n ^ k / k!`. -/
theorem sum_inv_prod_factorial_antidiagonalTuple (n k : ℕ) :
    ∑ j ∈ Finset.Nat.antidiagonalTuple n k, (∏ i, ((j i).factorial : ℝ))⁻¹ =
      (n : ℝ) ^ k / (k.factorial : ℝ) := by
  have hset : Finset.Nat.antidiagonalTuple n k =
      Finset.piAntidiag (Finset.univ : Finset (Fin n)) k := by
    ext j
    simp [Finset.Nat.mem_antidiagonalTuple, Finset.mem_piAntidiag]
  have hpow := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin n)) (fun _ ↦ (1 : ℝ)) k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_pow, Finset.prod_const_one, ← hset] at hpow
  have hk_ne : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [hpow, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hsum : ∑ i, j i = k := Finset.Nat.mem_antidiagonalTuple.mp hj
  have hspec : (∏ i, ((j i).factorial : ℝ)) * (Nat.multinomial Finset.univ j : ℝ) =
      (k.factorial : ℝ) := by
    exact_mod_cast (Nat.multinomial_spec Finset.univ j).trans (congrArg Nat.factorial hsum)
  have hprod_ne : (∏ i, ((j i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
  rw [eq_div_iff hk_ne, inv_mul_eq_div, div_eq_iff hprod_ne, mul_comm]
  exact hspec.symm

/-- For a positive sequence `g` with `g 0 = 1` satisfying
`g m / g (m - 1) ≥ (m / (m + 1)) * (g (m + 1) / g m)` for `m ≥ 1`, the sum of `(∏ i, g (j i))⁻¹`
over all `n`-tuples `j` of natural numbers summing to `k` is at most `n ^ k / g k`. -/
theorem sum_inv_prod_antidiagonalTuple_le {g : ℕ → ℝ} (hg0 : g 0 = 1)
    (hg_pos : ∀ m, 0 < g m)
    (hcond : ∀ m ≥ 1, g m / g (m - 1) ≥ (m : ℝ) / ((m : ℝ) + 1) * (g (m + 1) / g m))
    (n k : ℕ) :
    ∑ j ∈ Finset.Nat.antidiagonalTuple n k, (∏ i, g (j i))⁻¹ ≤ (n : ℝ) ^ k / g k := by
  calc
    ∑ j ∈ Finset.Nat.antidiagonalTuple n k, (∏ i, g (j i))⁻¹
      ≤ ∑ j ∈ Finset.Nat.antidiagonalTuple n k,
          ((k.factorial : ℝ) / g k) * (∏ i, ((j i).factorial : ℝ))⁻¹ := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hge := prod_ge_prod_factorial_div_mul hg0 hg_pos hcond hj
        have hprod_pos : (0 : ℝ) < ∏ i, ((j i).factorial : ℝ) :=
          Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (j i))
        have hrhs_pos : 0 < (∏ i, ((j i).factorial : ℝ)) / (k.factorial : ℝ) * g k :=
          mul_pos (div_pos hprod_pos (by positivity)) (hg_pos k)
        refine (inv_anti₀ hrhs_pos hge).trans_eq ?_
        field_simp [(hg_pos k).ne']
    _ = ((k.factorial : ℝ) / g k) *
          ∑ j ∈ Finset.Nat.antidiagonalTuple n k, (∏ i, ((j i).factorial : ℝ))⁻¹ := by
        rw [← Finset.mul_sum]
    _ = (n : ℝ) ^ k / g k := by
        rw [sum_inv_prod_factorial_antidiagonalTuple]
        field_simp [(hg_pos k).ne']

/-! ### Cross-ratio bounds and quadratic factorial convolution inequality -/

/-- Under the two-step ratio inequality `g n / g (n - 1) ≥ (n / (n + 1)) * (g (n + 1) / g n)` for
`n ≥ 1`, the normalized ratio `m ↦ g m / (m * g (m - 1))` is antitone on `{m : ℕ | 1 ≤ m}`. -/
theorem antitoneOn_div_natCast_mul_sub_one {g : ℕ → ℝ}
    (hcond : ∀ n ≥ 1, g n / g (n - 1) ≥ (n : ℝ) / ((n : ℝ) + 1) * (g (n + 1) / g n)) :
    AntitoneOn (fun m : ℕ ↦ g m / ((m : ℝ) * g (m - 1))) (Ici 1) := by
  intro a ha b hb hab
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' (mem_Ici.mp ha)
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' (mem_Ici.mp hb)
  have hstep : Antitone (fun k : ℕ ↦ g (k + 1) / (((k + 1 : ℕ) : ℝ) * g k)) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hk := hcond (k + 1) (Nat.le_add_left 1 k)
    simp only [Nat.add_sub_cancel] at hk
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2 : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by positivity
    rw [mul_comm ((k + 1 + 1 : ℕ) : ℝ) (g (k + 1)), ← div_div,
      mul_comm ((k + 1 : ℕ) : ℝ) (g k), ← div_div, div_le_div_iff₀ hk2 hk1]
    calc
      g (k + 1 + 1) / g (k + 1) * ((k + 1 : ℕ) : ℝ)
        = ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) *
            (g (k + 1 + 1) / g (k + 1)) * ((k + 1 + 1 : ℕ) : ℝ) := by
          push_cast; field_simp
      _ ≤ g (k + 1) / g k * ((k + 1 + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hk hk2.le
  simpa using hstep (by omega : a' ≤ b')

/-- Cross-ratio upper bound: for a positive sequence `g` satisfying
`g n / g (n - 1) ≥ (n / (n + 1)) * (g (n + 1) / g n)` for `n ≥ 1`, every `p < q` satisfies
`g p * g q ≤ (q / (p + 1)) * g (p + 1) * g (q - 1)`. -/
theorem mul_le_div_add_one_mul_mul {g : ℕ → ℝ}
    (hg_pos : ∀ n, 0 < g n)
    (hcond : ∀ n ≥ 1, g n / g (n - 1) ≥ (n : ℝ) / ((n : ℝ) + 1) * (g (n + 1) / g n))
    {p q : ℕ} (hpq : p < q) :
    g p * g q ≤ (q : ℝ) / ((p : ℝ) + 1) * g (p + 1) * g (q - 1) := by
  have hp1 : p + 1 ∈ Ici 1 := mem_Ici.mpr (Nat.le_add_left 1 p)
  have hq1 : q ∈ Ici 1 := mem_Ici.mpr (Nat.one_le_of_lt hpq)
  have hanti := antitoneOn_div_natCast_mul_sub_one hcond hp1 hq1 hpq
  simp only [Nat.add_sub_cancel] at hanti
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hpq)
  rw [div_le_div_iff₀ (mul_pos hq_pos (hg_pos (q - 1))) (mul_pos (by positivity) (hg_pos p))]
    at hanti
  have hrw : (q : ℝ) / ((p : ℝ) + 1) * g (p + 1) * g (q - 1) =
      (q : ℝ) * g (p + 1) * g (q - 1) / ((p : ℝ) + 1) := by ring
  rw [hrw, le_div_iff₀ (by positivity)]
  calc
    g p * g q * ((p : ℝ) + 1) = g q * (((p + 1 : ℕ) : ℝ) * g p) := by push_cast; ring
    _ ≤ g (p + 1) * ((q : ℝ) * g (q - 1)) := hanti
    _ = (q : ℝ) * g (p + 1) * g (q - 1) := by ring

/-- Cross-ratio lower bound: for a positive sequence `g` satisfying
`g n / g (n - 1) ≥ (n / (n + 1)) * (g (n + 1) / g n)` for `n ≥ 1`, every `p ≤ q` satisfies
`(p / (q + 1)) * g (p - 1) * g (q + 1) ≤ g p * g q`. -/
theorem div_add_one_mul_mul_le_mul {g : ℕ → ℝ}
    (hg_pos : ∀ n, 0 < g n)
    (hcond : ∀ n ≥ 1, g n / g (n - 1) ≥ (n : ℝ) / ((n : ℝ) + 1) * (g (n + 1) / g n))
    {p q : ℕ} (hpq : p ≤ q) :
    (p : ℝ) / ((q : ℝ) + 1) * g (p - 1) * g (q + 1) ≤ g p * g q := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [Nat.cast_zero, zero_div, zero_mul]
    exact (mul_pos (hg_pos 0) (hg_pos q)).le
  · have h := mul_le_div_add_one_mul_mul hg_pos hcond (by omega : p - 1 < q + 1)
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp
    rw [hp1, Nat.add_sub_cancel, (by exact_mod_cast hp1 : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ))] at h
    have hrw1 : (p : ℝ) / ((q : ℝ) + 1) * g (p - 1) * g (q + 1) =
        (p : ℝ) * g (p - 1) * g (q + 1) / ((q : ℝ) + 1) := by ring
    have hrw2 : ((q + 1 : ℕ) : ℝ) / (p : ℝ) * g p * g q =
        ((q + 1 : ℕ) : ℝ) * g p * g q / (p : ℝ) := by ring
    rw [hrw1, div_le_iff₀ (by positivity)]
    rw [hrw2, le_div_iff₀ (Nat.cast_pos.mpr hp)] at h
    calc
      (p : ℝ) * g (p - 1) * g (q + 1) = g (p - 1) * g (q + 1) * (p : ℝ) := by ring
      _ ≤ ((q + 1 : ℕ) : ℝ) * g p * g q := h
      _ = g p * g q * ((q : ℝ) + 1) := by push_cast; ring

private lemma ratio_mul_le_one {g : ℕ → ℝ} (hg_pos : ∀ n, 0 < g n)
    (hcond : ∀ n ≥ 1, g n / g (n - 1) ≥ (n : ℝ) / ((n : ℝ) + 1) * (g (n + 1) / g n))
    {p q : ℕ} (hpq : p ≤ q) :
    (p : ℝ) / ((q + 1 : ℕ) : ℝ) * (g (p - 1) * g (q + 1) / (g p * g q)) ≤ 1 := by
  have hpq' := div_add_one_mul_mul_le_mul hg_pos hcond hpq
  have hpos1 : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hpos2 : 0 < g p * g q := mul_pos (hg_pos p) (hg_pos q)
  rw [div_mul_div_comm, div_le_one (mul_pos hpos1 hpos2)]
  have hrw : (p : ℝ) / ((q : ℝ) + 1) * g (p - 1) * g (q + 1) =
      (p : ℝ) * g (p - 1) * g (q + 1) / ((q : ℝ) + 1) := by ring
  rw [hrw, div_le_iff₀ (by positivity)] at hpq'
  calc
    (p : ℝ) * (g (p - 1) * g (q + 1)) = (p : ℝ) * g (p - 1) * g (q + 1) := by ring
    _ ≤ g p * g q * ((q : ℝ) + 1) := hpq'
    _ = ((q + 1 : ℕ) : ℝ) * (g p * g q) := by push_cast; ring

private lemma boundary_term_le {g : ℕ → ℝ} (hg_pos : ∀ n, 0 < g n)
    (hcond : ∀ n ≥ 1, g n / g (n - 1) ≥ (n : ℝ) / ((n : ℝ) + 1) * (g (n + 1) / g n)) (n : ℕ) :
    g 0 * g (n + 2) / (((n.factorial : ℝ) ^ 2) * ((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤
      g 1 * g (n + 1) / (((n.factorial : ℝ) ^ 2) * ((n : ℝ) + 1)) := by
  have hpq := div_add_one_mul_mul_le_mul hg_pos hcond (by omega : 1 ≤ n + 1)
  simp only [Nat.sub_self, Nat.cast_one] at hpq
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hle : g 0 * g (n + 2) / ((n : ℝ) + 2) ≤ g 1 * g (n + 1) := by
    have hrw : 1 / (((n + 1 : ℕ) : ℝ) + 1) * g 0 * g (n + 1 + 1) =
        g 0 * g (n + 2) / ((n : ℝ) + 2) := by push_cast; ring
    rwa [hrw] at hpq
  have hdiv := div_le_div_of_nonneg_right hle
    (show (0 : ℝ) ≤ ((n.factorial : ℝ) ^ 2) * ((n : ℝ) + 1) by positivity)
  rwa [div_div, mul_comm ((n : ℝ) + 2)] at hdiv

private lemma cast_factorial_sub {a b : ℕ} (h : b < a) :
    ((a - b).factorial : ℝ) = ((a : ℝ) - (b : ℝ)) * ((a - b - 1).factorial : ℝ) := by
  have hs : a - b - 1 + 1 = a - b := by omega
  conv_lhs => rw [← hs, cast_factorial_succ]
  rw [← Nat.cast_add_one, hs, Nat.cast_sub h.le]

private lemma conv_diff_eq {g : ℕ → ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        g (n - k) * g (k + 2) /
          (((n - k).factorial : ℝ) ^ 2 * (k.factorial : ℝ) ^ 2 *
            ((k : ℝ) + 1) * ((k : ℝ) + 2))) -
      (∑ k ∈ Finset.range (n + 1),
        g (n - k + 1) * g (k + 1) /
          (((n - k).factorial : ℝ) ^ 2 * (k.factorial : ℝ) ^ 2 *
            ((n - k : ℝ) + 1) * ((k : ℝ) + 1))) =
      g 0 * g (n + 2) / (((n.factorial : ℝ) ^ 2) * ((n : ℝ) + 1) * ((n : ℝ) + 2)) -
      g 1 * g (n + 1) / (((n.factorial : ℝ) ^ 2) * ((n : ℝ) + 1)) +
      ∑ k ∈ Finset.range n,
        g (n - k) * g (k + 2) * (2 * (k : ℝ) - (n : ℝ) + 1) /
          (((n - k).factorial : ℝ) ^ 2 * ((k + 1).factorial : ℝ) ^ 2 * ((k : ℝ) + 2)) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_pow, one_mul, Nat.sub_zero,
    Nat.cast_zero, sub_zero, zero_add, mul_one]
  have hsub :
      (∑ k ∈ Finset.range n,
          g (n - k) * g (k + 2) /
            (((n - k).factorial : ℝ) ^ 2 * (k.factorial : ℝ) ^ 2 *
              ((k : ℝ) + 1) * ((k : ℝ) + 2))) -
        (∑ k ∈ Finset.range n,
          g (n - (k + 1) + 1) * g (k + 1 + 1) /
            (((n - (k + 1)).factorial : ℝ) ^ 2 * ((k + 1).factorial : ℝ) ^ 2 *
              ((n : ℝ) - ((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) + 1))) =
        ∑ k ∈ Finset.range n,
          g (n - k) * g (k + 2) * (2 * (k : ℝ) - (n : ℝ) + 1) /
            (((n - k).factorial : ℝ) ^ 2 * ((k + 1).factorial : ℝ) ^ 2 * ((k : ℝ) + 2)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hlt : k < n := Finset.mem_range.mp hk
    have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
    rw [show n - (k + 1) + 1 = n - k by omega, show k + 1 + 1 = k + 2 by ring,
      Nat.cast_add, Nat.cast_one,
      show (n : ℝ) - ((k : ℝ) + 1) + 1 = (n : ℝ) - (k : ℝ) by ring,
      show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring,
      cast_factorial_sub hlt, show n - k - 1 = n - (k + 1) by omega, cast_factorial_succ k]
    field_simp [hnk_pos.ne']
    ring
  rw [mul_comm (g (n + 1)) (g 1)]
  linarith [hsub]

private def evenTerm (g : ℕ → ℝ) (m k : ℕ) : ℝ :=
  g (m + k + 2) * g (m - k) * (-2 * (m : ℝ) + 4 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 2) /
    (((m + k + 2).factorial : ℝ) ^ 2 * ((m - k).factorial : ℝ) ^ 2)

private def evenSeq (g : ℕ → ℝ) (m k : ℕ) : ℝ :=
  -((2 * (k : ℝ) + 1) * g (m + k + 1) * g (m - k + 1) /
    (((m - k).factorial : ℝ) ^ 2 * ((m + k + 1).factorial : ℝ) ^ 2 * (((m - k : ℕ) : ℝ) + 1)))

private lemma even_sum_split {g : ℕ → ℝ} {m : ℕ} (hm : 0 < m) :
    -(g 1 * g (2 * m + 1) / ((((2 * m).factorial : ℝ) ^ 2) * (((2 * m : ℕ) : ℝ) + 1))) +
      ∑ j ∈ Finset.range (2 * m),
        g (2 * m - j) * g (j + 2) * (2 * (j : ℝ) - ((2 * m : ℕ) : ℝ) + 1) /
          (((2 * m - j).factorial : ℝ) ^ 2 * ((j + 1).factorial : ℝ) ^ 2 * ((j : ℝ) + 2)) =
      evenSeq g m 0 + ∑ k ∈ Finset.range m, evenTerm g m k := by
  let C : ℕ → ℝ := fun j ↦
    g (2 * m - j) * g (j + 2) * (2 * (j : ℝ) - ((2 * m : ℕ) : ℝ) + 1) /
      (((2 * m - j).factorial : ℝ) ^ 2 * ((j + 1).factorial : ℝ) ^ 2 * ((j : ℝ) + 2))
  change -(g 1 * g (2 * m + 1) / ((((2 * m).factorial : ℝ) ^ 2) * (((2 * m : ℕ) : ℝ) + 1))) +
      ∑ j ∈ Finset.range (2 * m), C j = evenSeq g m 0 + ∑ k ∈ Finset.range m, evenTerm g m k
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hsum1 : ∑ j ∈ Finset.range (2 * m), C j =
      ∑ j ∈ Finset.range m, C j + ∑ k ∈ Finset.range m, C (m + k) := by
    rw [show 2 * m = m + m by omega, Finset.sum_range_add C m m]
  have hsumL : ∑ j ∈ Finset.range m, C j =
      (∑ k ∈ Finset.range (m - 1), C (m - 1 - 1 - k)) + C (m - 1) := by
    conv_lhs => rw [← hm1, Finset.sum_range_succ C (m - 1), ← Finset.sum_range_reflect C (m - 1)]
  have hsumR : ∑ k ∈ Finset.range m, C (m + k) =
      (∑ k ∈ Finset.range (m - 1), C (m + k)) + C (m + (m - 1)) := by
    rw [show Finset.range m = Finset.range (m - 1 + 1) by rw [hm1],
      Finset.sum_range_succ (fun k ↦ C (m + k)) (m - 1)]
  have hs0 : C (m - 1) = evenSeq g m 0 := by
    dsimp only [C, evenSeq]
    rw [show 2 * m - (m - 1) = m + 1 by omega, show m - 1 + 2 = m + 1 by omega, hm1,
      Nat.sub_zero, Nat.cast_sub hm, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hpair : ∑ k ∈ Finset.range (m - 1), C (m - 1 - 1 - k) +
      ∑ k ∈ Finset.range (m - 1), C (m + k) = ∑ k ∈ Finset.range (m - 1), evenTerm g m k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hlt : k < m - 1 := Finset.mem_range.mp hk
    dsimp only [C, evenTerm]
    have hj1_cast : ((m - 1 - 1 - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) - 2 := by
      have h : m - 1 - 1 - k + (k + 2) = m := by omega
      calc
        ((m - 1 - 1 - k : ℕ) : ℝ) = ((m - 1 - 1 - k + (k + 2) : ℕ) : ℝ) - ((k : ℝ) + 2) := by
          push_cast; ring
        _ = (m : ℝ) - (k : ℝ) - 2 := by rw [h]; ring
    have hmk_ne : ((m : ℝ) - (k : ℝ)) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ k))
    rw [show 2 * m - (m - 1 - 1 - k) = m + k + 2 by omega,
      show m - 1 - 1 - k + 2 = m - k by omega,
      show m - 1 - 1 - k + 1 = m - k - 1 by omega,
      show 2 * m - (m + k) = m - k by omega, hj1_cast,
      show m + k + 2 = (m + k + 1) + 1 by ring, cast_factorial_sub (by omega : k < m),
      cast_factorial_succ (m + k + 1)]
    push_cast
    rw [show (m : ℝ) - (k : ℝ) - 2 + 2 = (m : ℝ) - (k : ℝ) by ring]
    field_simp [hmk_ne]
    ring
  have hlast :
      -(g 1 * g (2 * m + 1) / ((((2 * m).factorial : ℝ) ^ 2) * (((2 * m : ℕ) : ℝ) + 1))) +
        C (m + (m - 1)) = evenTerm g m (m - 1) := by
    dsimp only [C, evenTerm]
    have hcast1 : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * m), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [show m + (m - 1) = 2 * m - 1 by omega, show 2 * m - (2 * m - 1) = 1 by omega,
      show 2 * m - 1 + 2 = 2 * m + 1 by omega, show 2 * m - 1 + 1 = 2 * m by omega,
      show m - (m - 1) = 1 by omega, hcast1, Nat.cast_sub hm, Nat.factorial_one,
      cast_factorial_succ (2 * m)]
    push_cast
    rw [show 2 * (m : ℝ) - 1 + 2 = 2 * (m : ℝ) + 1 by ring]
    field_simp
    ring
  have hsumT : ∑ k ∈ Finset.range m, evenTerm g m k =
      (∑ k ∈ Finset.range (m - 1), evenTerm g m k) + evenTerm g m (m - 1) := by
    rw [show Finset.range m = Finset.range (m - 1 + 1) by rw [hm1],
      Finset.sum_range_succ (evenTerm g m) (m - 1)]
  linarith [hsum1, hsumL, hsumR, hs0, hpair, hlast, hsumT]

private lemma even_seq_bound {g : ℕ → ℝ}
    (hg_pos : ∀ n, 0 < g n)
    (hcond : ∀ n ≥ 1, g n / g (n - 1) ≥ (n : ℝ) / ((n : ℝ) + 1) * (g (n + 1) / g n))
    (m : ℕ) :
    ∀ k ≤ m, evenSeq g m 0 + ∑ q ∈ Finset.range k, evenTerm g m q ≤ evenSeq g m k := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have ih' := ih (Nat.le_of_succ_le hk)
    have hlt : k < m := hk
    have hsk_neg : evenSeq g m k ≤ 0 := by
      dsimp only [evenSeq]; rw [neg_nonpos]
      have := hg_pos (m + k + 1); have := hg_pos (m - k + 1); positivity
    have hcoeff_le :
        (((m - k : ℕ) : ℝ) + 1) / ((m + k + 2 : ℕ) : ℝ) *
          (g (m - k) * g (m + k + 2) / (g (m - k + 1) * g (m + k + 1))) ≤ 1 := by
      have h := ratio_mul_le_one hg_pos hcond (by omega : m - k + 1 ≤ m + k + 1)
      rw [Nat.add_sub_cancel, show m + k + 1 + 1 = m + k + 2 by ring,
        show ((m - k + 1 : ℕ) : ℝ) = ((m - k : ℕ) : ℝ) + 1 by push_cast; rfl] at h
      exact h
    have hstep_alg :
        evenSeq g m (k + 1) =
          evenSeq g m k * ((((m - k : ℕ) : ℝ) + 1) / ((m + k + 2 : ℕ) : ℝ) *
            (g (m - k) * g (m + k + 2) / (g (m - k + 1) * g (m + k + 1)))) + evenTerm g m k := by
      dsimp only [evenSeq, evenTerm]
      have hmk_ne : ((m : ℝ) - (k : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
      have hmk1_ne : ((m : ℝ) - (k : ℝ) + 1) ≠ 0 := by linarith [Nat.cast_lt (α := ℝ).mpr hlt]
      rw [show m - (k + 1) + 1 = m - k by omega, show m + (k + 1) + 1 = m + k + 2 by ring,
        Nat.cast_sub hlt.le, Nat.cast_sub (Nat.succ_le_of_lt hlt),
        cast_factorial_sub hlt, show m - k - 1 = m - (k + 1) by omega,
        show m + k + 2 = (m + k + 1) + 1 by ring, cast_factorial_succ (m + k + 1)]
      push_cast
      rw [show (m : ℝ) - ((k : ℝ) + 1) + 1 = (m : ℝ) - (k : ℝ) by ring]
      field_simp [(hg_pos _).ne', hmk_ne, hmk1_ne]
      ring
    rw [hstep_alg]
    nlinarith

private lemma conv_diff_even_nonpos {g : ℕ → ℝ}
    (hg_pos : ∀ n, 0 < g n)
    (hcond : ∀ n ≥ 1, g n / g (n - 1) ≥ (n : ℝ) / ((n : ℝ) + 1) * (g (n + 1) / g n))
    (m : ℕ) :
    g 0 * g (2 * m + 2) / ((((2 * m).factorial : ℝ) ^ 2) * ((2 * m : ℕ) + 1) * ((2 * m : ℕ) + 2)) -
      g 1 * g (2 * m + 1) / ((((2 * m).factorial : ℝ) ^ 2) * ((2 * m : ℕ) + 1)) +
      ∑ j ∈ Finset.range (2 * m),
        g (2 * m - j) * g (j + 2) * (2 * (j : ℝ) - ((2 * m : ℕ) : ℝ) + 1) /
          (((2 * m - j).factorial : ℝ) ^ 2 * ((j + 1).factorial : ℝ) ^ 2 * ((j : ℝ) + 2)) ≤ 0 := by
  have hbnd := boundary_term_le hg_pos hcond (2 * m)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [mul_zero, Finset.range_zero, Finset.sum_empty, add_zero] at hbnd ⊢
    linarith
  · have hsplit := even_sum_split (g := g) hm
    have hind := even_seq_bound hg_pos hcond m m le_rfl
    have hsm : evenSeq g m m =
        -(g 1 * g (2 * m + 1) / ((((2 * m).factorial : ℝ) ^ 2) * (((2 * m : ℕ) : ℝ) + 1))) := by
      dsimp only [evenSeq]
      rw [Nat.sub_self, zero_add, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero,
        show m + m + 1 = 2 * m + 1 by omega, cast_factorial_succ (2 * m)]
      push_cast; field_simp; ring
    have hrew := sub_eq_add_neg
      (g 0 * g (2 * m + 2) /
        ((((2 * m).factorial : ℝ) ^ 2) * (((2 * m : ℕ) : ℝ) + 1) * (((2 * m : ℕ) : ℝ) + 2)))
      (g 1 * g (2 * m + 1) / ((((2 * m).factorial : ℝ) ^ 2) * (((2 * m : ℕ) : ℝ) + 1)))
    linarith

private def oddTerm (g : ℕ → ℝ) (m k : ℕ) : ℝ :=
  g (m + k + 2) * g (m + 1 - k) * (-2 * (m : ℝ) + 4 * (k : ℝ) ^ 2 + 4 * (k : ℝ) - 2) /
    (((m + k + 2).factorial : ℝ) ^ 2 * ((m + 1 - k).factorial : ℝ) ^ 2)

private def oddSeq (g : ℕ → ℝ) (m k : ℕ) : ℝ :=
  -(2 * ((k : ℝ) + 1) * g (m + k + 2) * g (m + 1 - k) /
    (((m + k + 2).factorial : ℝ) ^ 2 * ((m - k).factorial : ℝ) ^ 2 * (((m + 1 - k : ℕ) : ℝ))))

private lemma odd_sum_split {g : ℕ → ℝ} (m : ℕ) :
    -(g 1 * g (2 * m + 2) / ((((2 * m + 1).factorial : ℝ) ^ 2) * (((2 * m + 1 : ℕ) : ℝ) + 1))) +
      ∑ j ∈ Finset.range (2 * m + 1),
        g (2 * m + 1 - j) * g (j + 2) * (2 * (j : ℝ) - ((2 * m + 1 : ℕ) : ℝ) + 1) /
          (((2 * m + 1 - j).factorial : ℝ) ^ 2 * ((j + 1).factorial : ℝ) ^ 2 * ((j : ℝ) + 2)) =
      ∑ k ∈ Finset.range (m + 1), oddTerm g m k := by
  let C : ℕ → ℝ := fun j ↦
    g (2 * m + 1 - j) * g (j + 2) * (2 * (j : ℝ) - ((2 * m + 1 : ℕ) : ℝ) + 1) /
      (((2 * m + 1 - j).factorial : ℝ) ^ 2 * ((j + 1).factorial : ℝ) ^ 2 * ((j : ℝ) + 2))
  change -(g 1 * g (2 * m + 2) /
        ((((2 * m + 1).factorial : ℝ) ^ 2) * (((2 * m + 1 : ℕ) : ℝ) + 1))) +
      ∑ j ∈ Finset.range (2 * m + 1), C j = ∑ k ∈ Finset.range (m + 1), oddTerm g m k
  have hsum1 : ∑ j ∈ Finset.range (2 * m + 1), C j =
      ∑ j ∈ Finset.range m, C j + ∑ k ∈ Finset.range (m + 1), C (m + k) := by
    rw [show 2 * m + 1 = m + (m + 1) by omega, Finset.sum_range_add C m (m + 1)]
  have hsumL : ∑ j ∈ Finset.range m, C j = ∑ k ∈ Finset.range m, C (m - 1 - k) :=
    (Finset.sum_range_reflect C m).symm
  have hsumR : ∑ k ∈ Finset.range (m + 1), C (m + k) =
      (∑ k ∈ Finset.range m, C (m + k)) + C (m + m) :=
    Finset.sum_range_succ (fun k ↦ C (m + k)) m
  have hpair : ∑ k ∈ Finset.range m, C (m - 1 - k) + ∑ k ∈ Finset.range m, C (m + k) =
      ∑ k ∈ Finset.range m, oddTerm g m k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hlt : k < m := Finset.mem_range.mp hk
    dsimp only [C, oddTerm]
    have hj1_cast : ((m - 1 - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) - 1 := by
      have h : m - 1 - k + (k + 1) = m := by omega
      calc
        ((m - 1 - k : ℕ) : ℝ) = ((m - 1 - k + (k + 1) : ℕ) : ℝ) - ((k : ℝ) + 1) := by
          push_cast; ring
        _ = (m : ℝ) - (k : ℝ) - 1 := by rw [h]; ring
    have hmk1_ne : ((m : ℝ) - (k : ℝ) + 1) ≠ 0 := by linarith [Nat.cast_lt (α := ℝ).mpr hlt]
    rw [show 2 * m + 1 - (m - 1 - k) = m + k + 2 by omega,
      show m - 1 - k + 2 = m + 1 - k by omega, show m - 1 - k + 1 = m - k by omega,
      show 2 * m + 1 - (m + k) = m + 1 - k by omega, hj1_cast,
      show m + 1 - k = (m - k) + 1 by omega, cast_factorial_succ (m - k), Nat.cast_sub hlt.le,
      show m + k + 2 = (m + k + 1) + 1 by ring, cast_factorial_succ (m + k + 1)]
    push_cast
    rw [show (m : ℝ) - (k : ℝ) - 1 + 2 = (m : ℝ) - (k : ℝ) + 1 by ring]
    field_simp [hmk1_ne]
    ring
  have hlast :
      -(g 1 * g (2 * m + 2) /
          ((((2 * m + 1).factorial : ℝ) ^ 2) * (((2 * m + 1 : ℕ) : ℝ) + 1))) +
        C (m + m) = oddTerm g m m := by
    dsimp only [C, oddTerm]
    rw [show 2 * m + 1 - (m + m) = 1 by omega, show m + m + 2 = (2 * m + 1) + 1 by omega,
      show m + m + 1 = 2 * m + 1 by omega, show m + 1 - m = 1 by omega, Nat.factorial_one,
      cast_factorial_succ (2 * m + 1)]
    push_cast
    field_simp
    ring
  rw [Finset.sum_range_succ (oddTerm g m) m]
  linarith [hsum1, hsumL, hsumR, hpair, hlast]

private lemma odd_seq_bound {g : ℕ → ℝ}
    (hg_pos : ∀ n, 0 < g n)
    (hcond : ∀ n ≥ 1, g n / g (n - 1) ≥ (n : ℝ) / ((n : ℝ) + 1) * (g (n + 1) / g n))
    (m : ℕ) :
    ∀ k ≤ m, ∑ q ∈ Finset.range (k + 1), oddTerm g m q ≤ oddSeq g m k := by
  intro k hk
  induction k with
  | zero =>
    rw [Finset.sum_range_one]
    dsimp only [oddTerm, oddSeq]
    simp only [Nat.add_zero, Nat.sub_zero, Nat.cast_zero]
    rw [cast_factorial_succ m]; push_cast; refine le_of_eq ?_; field_simp; ring
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have ih' := ih (Nat.le_of_succ_le hk)
    have hlt : k < m := hk
    have hsk_neg : oddSeq g m k ≤ 0 := by
      dsimp only [oddSeq]; rw [neg_nonpos]
      have hmk_pos : (0 : ℝ) < ((m + 1 - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have := hg_pos (m + k + 2); have := hg_pos (m + 1 - k); positivity
    have hcoeff_le :
        ((m + 1 - k : ℕ) : ℝ) / ((m + k + 3 : ℕ) : ℝ) *
          (g (m - k) * g (m + k + 3) / (g (m + 1 - k) * g (m + k + 2))) ≤ 1 := by
      have h := ratio_mul_le_one hg_pos hcond (by omega : m + 1 - k ≤ m + k + 2)
      rw [show m + 1 - k - 1 = m - k by omega, show m + k + 2 + 1 = m + k + 3 by ring] at h
      exact h
    have hstep_alg :
        oddSeq g m (k + 1) =
          oddSeq g m k * (((m + 1 - k : ℕ) : ℝ) / ((m + k + 3 : ℕ) : ℝ) *
            (g (m - k) * g (m + k + 3) / (g (m + 1 - k) * g (m + k + 2)))) +
          oddTerm g m (k + 1) := by
      dsimp only [oddSeq, oddTerm]
      have hmk_ne : ((m : ℝ) - (k : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
      have hmk1_ne : ((m : ℝ) - (k : ℝ) + 1) ≠ 0 := by linarith [Nat.cast_lt (α := ℝ).mpr hlt]
      have hcast_sub : ((m + 1 - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) + 1 := by
        rw [show m + 1 - k = m - k + 1 by omega, Nat.cast_add, Nat.cast_sub hlt.le, Nat.cast_one]
      rw [show m + 1 - (k + 1) = m - k by omega, show m + (k + 1) + 2 = (m + k + 2) + 1 by ring,
        hcast_sub, Nat.cast_sub hlt.le, cast_factorial_sub hlt,
        show m - k - 1 = m - (k + 1) by omega, cast_factorial_succ (m + k + 2)]
      push_cast
      field_simp [(hg_pos _).ne', hmk_ne, hmk1_ne]
      ring
    rw [hstep_alg]
    nlinarith

private lemma conv_diff_odd_nonpos {g : ℕ → ℝ}
    (hg_pos : ∀ n, 0 < g n)
    (hcond : ∀ n ≥ 1, g n / g (n - 1) ≥ (n : ℝ) / ((n : ℝ) + 1) * (g (n + 1) / g n))
    (m : ℕ) :
    g 0 * g (2 * m + 3) /
        ((((2 * m + 1).factorial : ℝ) ^ 2) * ((2 * m + 1 : ℕ) + 1) * ((2 * m + 1 : ℕ) + 2)) -
      g 1 * g (2 * m + 2) / ((((2 * m + 1).factorial : ℝ) ^ 2) * ((2 * m + 1 : ℕ) + 1)) +
      ∑ j ∈ Finset.range (2 * m + 1),
        g (2 * m + 1 - j) * g (j + 2) * (2 * (j : ℝ) - ((2 * m + 1 : ℕ) : ℝ) + 1) /
          (((2 * m + 1 - j).factorial : ℝ) ^ 2 * ((j + 1).factorial : ℝ) ^ 2 * ((j : ℝ) + 2)) ≤
      0 := by
  have hbnd := boundary_term_le hg_pos hcond (2 * m + 1)
  simp only [show 2 * m + 1 + 2 = 2 * m + 3 by ring,
    show 2 * m + 1 + 1 = 2 * m + 2 by ring] at hbnd
  have hsplit := odd_sum_split (g := g) m
  have hind := odd_seq_bound hg_pos hcond m m le_rfl
  have hsm : oddSeq g m m =
      -(g 1 * g (2 * m + 2) /
        ((((2 * m + 1).factorial : ℝ) ^ 2) * (((2 * m + 1 : ℕ) : ℝ) + 1))) := by
    dsimp only [oddSeq]
    rw [show m + m + 2 = (2 * m + 1) + 1 by omega, show m + 1 - m = 1 by omega, Nat.sub_self,
      Nat.factorial_zero, Nat.cast_one, cast_factorial_succ (2 * m + 1)]
    push_cast; field_simp; ring
  have hrew := sub_eq_add_neg
    (g 0 * g (2 * m + 3) /
      ((((2 * m + 1).factorial : ℝ) ^ 2) * (((2 * m + 1 : ℕ) : ℝ) + 1) *
        (((2 * m + 1 : ℕ) : ℝ) + 2)))
    (g 1 * g (2 * m + 2) / ((((2 * m + 1).factorial : ℝ) ^ 2) * (((2 * m + 1 : ℕ) : ℝ) + 1)))
  linarith

/-- For a positive sequence `g` satisfying
`g n / g (n - 1) ≥ (n / (n + 1)) * (g (n + 1) / g n)` for all `n ≥ 1`, the quadratic factorial
convolution of `g_{n - k} g_{k + 2}` is bounded above by that of `g_{n - k + 1} g_{k + 1}` for
every `n : ℕ`. -/
theorem sum_div_factorial_sq_mul_succ_le {g : ℕ → ℝ}
    (hg_pos : ∀ n, 0 < g n)
    (hcond : ∀ n ≥ 1, g n / g (n - 1) ≥ (n : ℝ) / ((n : ℝ) + 1) * (g (n + 1) / g n))
    (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      g (n - k) * g (k + 2) /
        (((n - k).factorial : ℝ) ^ 2 * (k.factorial : ℝ) ^ 2 *
          ((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤
    ∑ k ∈ Finset.range (n + 1),
      g (n - k + 1) * g (k + 1) /
        (((n - k).factorial : ℝ) ^ 2 * (k.factorial : ℝ) ^ 2 *
          ((n - k : ℝ) + 1) * ((k : ℝ) + 1)) := by
  rw [← sub_nonpos, conv_diff_eq]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact conv_diff_even_nonpos hg_pos hcond m
  · simpa [show 2 * m + 1 + 2 = 2 * m + 3 by ring,
      show 2 * m + 1 + 1 = 2 * m + 2 by ring] using conv_diff_odd_nonpos hg_pos hcond m

/-- Non-vacuity witness for `sum_div_factorial_sq_mul_succ_le`: the standard Bergman weight
sequence `g n = 1 / (n + 1)` satisfies `g 0 = 1`, `0 < g n ≤ g (n - 1)` for `n ≥ 1`, the two-step
ratio condition `g n / g (n - 1) ≥ (n / (n + 1)) * (g (n + 1) / g n)`, and hence the quadratic
factorial convolution inequality for every `n : ℕ`. -/
theorem lemma3_1_nonvacuous :
    let g : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    g 0 = 1 ∧
      (∀ n ≥ 1, 0 < g n ∧ g n ≤ g (n - 1)) ∧
      (∀ n ≥ 1, g n / g (n - 1) ≥ (n : ℝ) / ((n : ℝ) + 1) * (g (n + 1) / g n)) ∧
      (∀ n : ℕ,
        ∑ k ∈ Finset.range (n + 1),
          g (n - k) * g (k + 2) /
            (((n - k).factorial : ℝ) ^ 2 * (k.factorial : ℝ) ^ 2 *
              ((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤
        ∑ k ∈ Finset.range (n + 1),
          g (n - k + 1) * g (k + 1) /
            (((n - k).factorial : ℝ) ^ 2 * (k.factorial : ℝ) ^ 2 *
              ((n - k : ℝ) + 1) * ((k : ℝ) + 1))) := by
  intro g
  have hg_pos : ∀ n : ℕ, 0 < g n := fun n ↦ by dsimp only [g]; positivity
  have hg0 : g 0 = 1 := by simp [g]
  have hdec : ∀ n ≥ 1, 0 < g n ∧ g n ≤ g (n - 1) := by
    intro n hn
    refine ⟨hg_pos n, ?_⟩
    dsimp only [g]
    have hsub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]; ring
    rw [hsub]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact one_div_le_one_div_of_le hn_pos (by linarith)
  have hcond : ∀ n ≥ 1, g n / g (n - 1) ≥ (n : ℝ) / ((n : ℝ) + 1) * (g (n + 1) / g n) := by
    intro n hn
    dsimp only [g]
    have hsub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]; ring
    rw [hsub]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    have hL : (1 / ((n : ℝ) + 1)) / (1 / (n : ℝ)) = (n : ℝ) / ((n : ℝ) + 1) := by
      field_simp [hn_pos.ne', h1.ne']
    have hR : (n : ℝ) / ((n : ℝ) + 1) * ((1 / ((n : ℝ) + 2)) / (1 / ((n : ℝ) + 1))) =
        (n : ℝ) / ((n : ℝ) + 2) := by
      field_simp [h1.ne', h2.ne']
    rw [ge_iff_le, hL, hR]
    exact div_le_div_of_nonneg_left hn_pos.le h1 (by linarith)
  exact ⟨hg0, hdec, hcond, sum_div_factorial_sq_mul_succ_le hg_pos hcond⟩

/-! ### Modified Bessel series and logarithmic inequalities -/

/-- For `0 ≤ x`, the power series `∑ k, x ^ k / (k!)^2` sums to `I_0(2 √x)`. -/
theorem hasSum_pow_div_factorial_sq_besselI_zero {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ ↦ x ^ k / ((k.factorial : ℝ) ^ 2)) (besselI 0 (2 * sqrt x)) := by
  have h := hasSum_besselI_natCast 0 (2 * sqrt x)
  simp only [Nat.cast_zero, add_zero] at h
  refine h.congr_fun fun k ↦ ?_
  rw [mul_div_cancel_left₀ _ two_ne_zero, pow_mul, sq_sqrt hx, sq]

/-- For `0 ≤ x`, the `tsum` `∑' k : ℕ, x ^ k / (k!)^2` equals `I_0(2 √x)`. -/
theorem tsum_pow_div_factorial_sq_eq_besselI_zero {x : ℝ} (hx : 0 ≤ x) :
    ∑' k : ℕ, x ^ k / ((k.factorial : ℝ) ^ 2) = besselI 0 (2 * sqrt x) :=
  (hasSum_pow_div_factorial_sq_besselI_zero hx).tsum_eq

private lemma hasDerivAt_besselI_zero_eq_one (s : ℝ) :
    HasDerivAt (besselI 0) (besselI 1 s) s := by
  have hd := hasDerivAt_besselI_int 0 s
  rw [Int.cast_zero, zero_sub, zero_add] at hd
  refine hd.congr_deriv ?_
  have hneg := besselI_neg_int 1 s
  rw [Int.cast_one] at hneg
  rw [hneg]
  ring

/-- For `0 ≤ t`, the modified Bessel combination `t ^ 2 * I_0(t) - 8 * I_2(t)` is nonnegative. -/
theorem sq_mul_besselI_zero_sub_eight_mul_besselI_two_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t ^ 2 * besselI 0 t - 8 * besselI 2 t := by
  let u₂ : ℝ → ℝ := fun s ↦ s ^ 2 * besselI 0 s - 8 * besselI 2 s
  have hderiv : ∀ s : ℝ, HasDerivAt u₂
      (s ^ 2 * besselI 1 s + 4 / 3 * s * besselI 2 s + 2 / 3 * s * besselI 4 s) s := by
    intro s
    have hd0 := hasDerivAt_besselI_zero_eq_one s
    have hd2 : HasDerivAt (besselI 2) ((besselI 1 s + besselI 3 s) / 2) s := by
      have h := hasDerivAt_besselI_int 2 s
      rw [Int.cast_ofNat] at h
      exact h.congr_deriv (by norm_num)
    have hrec1 := two_mul_self_mul_besselI 1 s
    have hrec3 := two_mul_self_mul_besselI 3 s
    simp only [sub_self, show (1 : ℝ) + 1 = 2 by norm_num,
      show (3 : ℝ) - 1 = 2 by norm_num, show (3 : ℝ) + 1 = 4 by norm_num] at hrec1 hrec3
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    refine ((hsq.mul hd0).sub (hd2.const_mul 8)).congr_deriv ?_
    linarith [hrec1, hrec3]
  have hmono : MonotoneOn u₂ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Ici, mem_Ioi] at hs
    rw [(hderiv s).deriv]
    have h1 : 0 < besselI 1 s := besselI_pos (by norm_num) hs
    have h2 : 0 < besselI 2 s := besselI_pos (by norm_num) hs
    have h4 : 0 < besselI 4 s := besselI_pos (by norm_num) hs
    positivity
  have h0 : u₂ 0 = 0 := by simp [u₂]
  simpa [u₂, h0] using hmono (mem_Ici.mpr le_rfl) ht ht

/-- For `0 ≤ t`, `16 * log (I_0(t)) - 4 * t ^ 2 + t ^ 4 / 4` is nonnegative. -/
theorem sixteen_mul_log_besselI_zero_sub_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 16 * log (besselI 0 t) - 4 * t ^ 2 + t ^ 4 / 4 := by
  let u₁ : ℝ → ℝ := fun s ↦ 16 * log (besselI 0 s) - 4 * s ^ 2 + s ^ 4 / 4
  have hderiv : ∀ s : ℝ, HasDerivAt u₁
      (s * (s ^ 2 * besselI 0 s - 8 * besselI 2 s) / besselI 0 s) s := by
    intro s
    have hd0 := hasDerivAt_besselI_zero_eq_one s
    have hpos0 : besselI 0 s ≠ 0 := (besselI_zero_left_pos s).ne'
    have hlog := (hd0.log hpos0).const_mul 16
    have hp2 := (hasDerivAt_pow 2 s).const_mul 4
    have hp4 := (hasDerivAt_pow 4 s).div_const 4
    have hrec1 := two_mul_self_mul_besselI 1 s
    simp only [sub_self, show (1 : ℝ) + 1 = 2 by norm_num] at hrec1
    refine ((hlog.sub hp2).add hp4).congr_deriv ?_
    norm_num
    field_simp [hpos0]
    linarith [hrec1]
  have hmono : MonotoneOn u₁ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Ici, mem_Ioi] at hs
    rw [(hderiv s).deriv]
    have hu2 := sq_mul_besselI_zero_sub_eight_mul_besselI_two_nonneg hs.le
    have h0 := besselI_zero_left_pos s
    positivity
  have h0 : u₁ 0 = 0 := by simp [u₁]
  simpa [u₁, h0] using hmono (mem_Ici.mpr le_rfl) ht ht

/-- For every `0 ≤ x`, `x / (x + 1) ≤ log (I_0(2 √x))`. -/
theorem div_add_one_le_log_besselI_zero_two_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x / (x + 1) ≤ log (besselI 0 (2 * sqrt x)) := by
  by_cases hx3 : x ≤ 3
  · have hrat : x / (x + 1) ≤ x * (1 - x / 4) := by
      have hx1 : 0 < x + 1 := by linarith
      rw [div_le_iff₀ hx1]
      have : 0 ≤ x ^ 2 * (3 - x) := mul_nonneg (sq_nonneg x) (by linarith)
      linarith
    have hu1 := sixteen_mul_log_besselI_zero_sub_nonneg (t := 2 * sqrt x) (by positivity)
    have hsq2 : (2 * sqrt x) ^ 2 = 4 * x := by rw [mul_pow, sq_sqrt hx]; ring
    have hsq4 : (2 * sqrt x) ^ 4 = 16 * x ^ 2 := by
      calc
        (2 * sqrt x) ^ 4 = ((2 * sqrt x) ^ 2) ^ 2 := by ring
        _ = 16 * x ^ 2 := by rw [hsq2]; ring
    rw [hsq2, hsq4] at hu1
    linarith
  · push Not at hx3
    have hsum := sum_le_hasSum (Finset.range 3) (fun k _ ↦ by positivity)
      (hasSum_pow_div_factorial_sq_besselI_zero hx)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, one_pow, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    have hexp_half : exp (1 / 2) ≤ 2 := by
      have h := add_one_le_exp (-1 / 2 : ℝ)
      have hmul := mul_le_mul_of_nonneg_right h (exp_pos (1 / 2)).le
      rw [← exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, exp_zero] at hmul
      linarith
    have hexp1 : exp 1 ≤ 4 := by
      calc
        exp 1 = exp (1 / 2) * exp (1 / 2) := by rw [← exp_add]; norm_num
        _ ≤ 2 * 2 := mul_le_mul hexp_half hexp_half (exp_pos _).le (by norm_num)
        _ = 4 := by norm_num
    have hgt : exp 1 < besselI 0 (2 * sqrt x) := by nlinarith
    have hlog : 1 ≤ log (besselI 0 (2 * sqrt x)) := by
      have := log_le_log (exp_pos 1) hgt.le
      rwa [log_exp] at this
    have hdiv_le : x / (x + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    exact hdiv_le.trans hlog

/-! ### Logarithmic cubic and bivariate log-rational inequalities -/

/-- For every `0 ≤ x`, `log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3`. -/
theorem log_one_add_le_cubic {x : ℝ} (hx : 0 ≤ x) :
    log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t ↦ t - t ^ 2 / 2 + t ^ 3 / 3 - log (1 + t)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (t ^ 3 / (1 + t)) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [mem_Ici.mp ht]
    have hd1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have hd2 := (hasDerivAt_pow 2 t).div_const 2
    have hd3 := (hasDerivAt_pow 3 t).div_const 3
    have hdlog := ((hasDerivAt_id t).const_add 1).log ht1.ne'
    refine (((hd1.sub hd2).add hd3).sub hdlog).congr_deriv ?_
    simp only [id_eq]
    norm_num
    field_simp [ht1.ne']
    ring
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht
    rw [(hderiv t ht.le).deriv]
    positivity
  have h0 : f 0 = 0 := by simp [f]
  have hle := hmono (mem_Ici.mpr le_rfl) hx hx
  rw [h0] at hle
  dsimp only [f] at hle
  linarith

/-- For `0 < x` and `0 ≤ y ≤ 2 * x ^ 2 / (1 + x)`, the bivariate function
`x + y / 2 - (1 + x) * log (1 + x + y / 4)` is strictly negative. This bounds the combined
`n = 0` and `n = 1` summands in the monotonicity proof for Bernoulli-type moment inequalities
(`x = h₂`, `y = h₄`). -/
theorem add_half_sub_one_add_mul_log_neg {x y : ℝ} (hx : 0 < x) (hy0 : 0 ≤ y)
    (hy : y ≤ 2 * x ^ 2 / (1 + x)) :
    x + y / 2 - (1 + x) * log (1 + x + y / 4) < 0 := by
  let F : ℝ → ℝ := fun u ↦ x + u / 2 - (1 + x) * log (1 + x + u / 4)
  have hF_deriv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F
      ((2 + 2 * x + u) / (2 * (4 + 4 * x + u))) u := by
    intro u hu
    have hu0 : 0 ≤ u := mem_Ici.mp hu
    have harg : 0 < 1 + x + u / 4 := by linarith
    have hden : 0 < 4 + 4 * x + u := by linarith
    have hd1 := (hasDerivAt_const u x).add ((hasDerivAt_id u).div_const 2)
    have hd2 :=
      (((hasDerivAt_const u (1 + x)).add ((hasDerivAt_id u).div_const 4)).log harg.ne').const_mul
        (1 + x)
    refine (hd1.sub hd2).congr_deriv ?_
    simp only [Pi.add_apply, id_eq]
    field_simp [harg.ne', hden.ne']
    ring
  have hF_mono : MonotoneOn F (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u hu ↦ (hF_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hF_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    rw [interior_Ici, mem_Ioi] at hu
    rw [(hF_deriv u hu.le).deriv]
    positivity
  have hy_mem : 2 * x ^ 2 / (1 + x) ∈ Ici (0 : ℝ) := mem_Ici.mpr (by positivity)
  have hFy_le : F y ≤ F (2 * x ^ 2 / (1 + x)) := hF_mono hy0 hy_mem hy
  let v : ℝ → ℝ := fun s ↦
    (s + 2 * s ^ 2) / (1 + s) ^ 2 - log ((2 + 4 * s + 3 * s ^ 2) / (2 * (1 + s)))
  have hv_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt v
      (-(s ^ 2 * (2 + 3 * s + 3 * s ^ 2)) / ((1 + s) ^ 3 * (2 + 4 * s + 3 * s ^ 2))) s := by
    intro s hs
    have hs0 : 0 ≤ s := mem_Ici.mp hs
    have hs1 : 0 < 1 + s := by linarith
    have hq : 0 < 2 + 4 * s + 3 * s ^ 2 := by positivity
    have harg : (2 + 4 * s + 3 * s ^ 2) / (2 * (1 + s)) ≠ 0 := by positivity
    have hnum1 := (hasDerivAt_id s).add ((hasDerivAt_pow 2 s).const_mul 2)
    have hden1 := ((hasDerivAt_const s 1).add (hasDerivAt_id s)).pow 2
    have hrat1 : HasDerivAt (fun t : ℝ ↦ (t + 2 * t ^ 2) / (1 + t) ^ 2) _ s :=
      hnum1.div hden1 (pow_ne_zero 2 hs1.ne')
    have hnum2 :=
      ((hasDerivAt_const s 2).add ((hasDerivAt_id s).const_mul 4)).add
        ((hasDerivAt_pow 2 s).const_mul 3)
    have hden2 := ((hasDerivAt_const s 1).add (hasDerivAt_id s)).const_mul 2
    have hrat2 : HasDerivAt (fun t : ℝ ↦ (2 + 4 * t + 3 * t ^ 2) / (2 * (1 + t))) _ s :=
      hnum2.div hden2 (by positivity)
    have hlog2 := hrat2.log harg
    refine (hrat1.sub hlog2).congr_deriv ?_
    simp only [Pi.add_apply, id_eq]
    norm_num
    field_simp [hs1.ne', hq.ne']
    ring
  have hv_anti : StrictAntiOn v (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun s hs ↦ (hv_deriv s hs).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [interior_Ici, mem_Ioi] at hs
    rw [(hv_deriv s hs.le).deriv]
    have hs1 : 0 < 1 + s := by linarith
    have hq : 0 < 2 + 4 * s + 3 * s ^ 2 := by positivity
    have hp : 0 < 2 + 3 * s + 3 * s ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  have hv0 : v 0 = 0 := by norm_num [v]
  have hv_neg : v x < 0 := by
    have hlt := hv_anti (mem_Ici.mpr le_rfl) hx.le hx
    rwa [hv0] at hlt
  have hx1 : 0 < 1 + x := by linarith
  have hF_eq : F (2 * x ^ 2 / (1 + x)) = (1 + x) * v x := by
    dsimp only [F, v]
    have h1 : 1 + x + 2 * x ^ 2 / (1 + x) / 4 = (2 + 4 * x + 3 * x ^ 2) / (2 * (1 + x)) := by
      field_simp [hx1.ne']
      ring
    rw [h1]
    field_simp [hx1.ne']
    ring
  have hFx_neg : F (2 * x ^ 2 / (1 + x)) < 0 := by
    rw [hF_eq]
    exact mul_neg_of_pos_of_neg hx1 hv_neg
  exact hFy_le.trans_lt hFx_neg

end Papers.arxiv_2302_05522

end
