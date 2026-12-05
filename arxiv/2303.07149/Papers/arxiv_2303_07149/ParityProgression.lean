module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Guoce Xin, "A Combinatorial
   Approach to Frobenius Numbers of Some Special Sequences (Complete Version)",
   arXiv:2303.07149v1, https://arxiv.org/abs/2303.07149v1, DOI:
   https://doi.org/10.1016/j.aam.2024.102719. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07149.Reduction

/-!
# Frobenius Formulas and Apéry Polynomials for Odd and Even-Plus-One Progressions

This module formalizes the odd and even-plus-one shifted arithmetic progression theorems of
Feihu Liu and Guoce Xin, *A Combinatorial Approach to Frobenius Numbers of Some Special Sequences*
(`arXiv:2303.07149v1`, Section 4 and Appendix), building on the optimization reduction
`Papers.arxiv_2303_07149.optRepCount` and Apéry-minimum API from
`Papers.arxiv_2303_07149.Reduction`.

Specifically, it establishes:
- exact optimization counts `Papers.arxiv_2303_07149.optRepCount` and Apéry minima
  `AddSubmonoid.aperyMin`, explicit Frobenius numbers `AddSubmonoid.numericalFrobenius`,
  Sylvester genera `AddSubmonoid.numericalGenus`, and rational-function Apéry polynomial formulas
  `AddSubmonoid.aperyPolynomial` in `RatFunc K` for the odd progression
  `A = (a, h * a + d, h * a + 3 * d, ..., h * a + (2 * k + 1) * d)`;
- exact optimization counts, Apéry minima, explicit Frobenius numbers (covering both even and odd
  `a` and both `t = 1` and `t ≠ 1`), Sylvester genera, and rational-function Apéry polynomial
  formulas for the even-plus-one progression
  `A = (a, h * a + d, h * a + 2 * d, h * a + 4 * d, ..., h * a + 2 * k * d)`;
- concrete non-degenerate witnesses on `A = (7, 8, 10, 12)`, `A = (6, 7, 8, 10)`,
  `A = (6, 7, 9)`, and `A = (5, 6, 7, 9)`.

## Main declarations

- `Papers.arxiv_2303_07149.optRepCount_oddProgression`,
  `Papers.arxiv_2303_07149.aperyMin_oddProgression`,
  `Papers.arxiv_2303_07149.numericalFrobenius_oddProgression_even`,
  `Papers.arxiv_2303_07149.numericalFrobenius_oddProgression_odd`,
  `Papers.arxiv_2303_07149.numericalGenus_oddProgression`,
  `Papers.arxiv_2303_07149.aperyPolynomial_oddProgression`: optimization, Apéry minima,
  Frobenius number, genus, and Apéry polynomial for
  `(a, h * a + d, h * a + 3 * d, ..., h * a + (2 * k + 1) * d)`.
- `Papers.arxiv_2303_07149.optRepCount_evenPlusOneProgression`,
  `Papers.arxiv_2303_07149.aperyMin_evenPlusOneProgression`,
  `Papers.arxiv_2303_07149.numericalFrobenius_evenPlusOneProgression_even`,
  `Papers.arxiv_2303_07149.numericalFrobenius_evenPlusOneProgression_odd`,
  `Papers.arxiv_2303_07149.numericalGenus_evenPlusOneProgression`,
  `Papers.arxiv_2303_07149.aperyPolynomial_evenPlusOneProgression`: optimization, Apéry minima,
  Frobenius number, genus, and Apéry polynomial for
  `(a, h * a + d, h * a + 2 * d, h * a + 4 * d, ..., h * a + 2 * k * d)`.
- `Papers.arxiv_2303_07149.oddProgression_odd_witness`,
  `Papers.arxiv_2303_07149.evenPlusOneProgression_even_witness`,
  `Papers.arxiv_2303_07149.oddProgression_even_witness`,
  `Papers.arxiv_2303_07149.evenPlusOneProgression_odd_witness`: concrete positive witnesses.

## Source correspondence

Source file: `main.tex` (Section 4, lines 921–1102; Appendix
Propositions 6–7, lines 1553–1592).

- `\label{13579ss1}` (lines 923–990): `Papers.arxiv_2303_07149.optRepCount_oddProgression`,
  `Papers.arxiv_2303_07149.aperyMin_oddProgression`,
  `Papers.arxiv_2303_07149.numericalFrobenius_oddProgression_even`,
  `Papers.arxiv_2303_07149.numericalFrobenius_oddProgression_odd`,
  `Papers.arxiv_2303_07149.numericalGenus_oddProgression`.
- Appendix Proposition 7 (lines 1574–1592):
  `Papers.arxiv_2303_07149.aperyPolynomial_oddProgression`.
- `\label{12468ss2}` (lines 993–1102):
  `Papers.arxiv_2303_07149.optRepCount_evenPlusOneProgression`,
  `Papers.arxiv_2303_07149.aperyMin_evenPlusOneProgression`,
  `Papers.arxiv_2303_07149.numericalFrobenius_evenPlusOneProgression_even`,
  `Papers.arxiv_2303_07149.numericalFrobenius_evenPlusOneProgression_odd`,
  `Papers.arxiv_2303_07149.numericalGenus_evenPlusOneProgression`.
- Appendix Proposition 6 (lines 1553–1572):
  `Papers.arxiv_2303_07149.aperyPolynomial_evenPlusOneProgression`.

Note on generality: in `Papers.arxiv_2303_07149.optRepCount_oddProgression` and
`Papers.arxiv_2303_07149.aperyMin_oddProgression`, the `+2` versus `+1` increment is governed by
the parity of `t = (M - 1) % (2 * k + 1) + 1` (i.e., `Odd ((M - 1) % (2 * k + 1))`), matching the
source proof's `t` / `\widehat{t} - 1` parity split. Redundant hypotheses (`1 ≤ h`, `1 ≤ d`,
`1 ≤ k`, `2 < a`, `1 ≤ t`, `d > h`) are omitted wherever the remaining hypotheses already entail
them or the formulas hold unconditionally.

## Formalization notes

None. Note that Appendix Propositions 6 and 7 hold for all `1 ≤ h, d` (and in fact all `0 ≤ h`
and coprime `a, d`) without requiring `d > h`.
-/

public section

namespace Papers.arxiv_2303_07149

open AddSubmonoid
open scoped Polynomial

section Helpers

private lemma setGcd_insert_shift_one_eq_one {k a h d : ℕ} {b : Fin (k + 1) → ℕ}
    (had : a.Coprime d) (hb0 : b 0 = 1) :
    Nat.setGcd (insert a (Set.range (fun i ↦ h * a + d * b i))) = 1 := by
  refine Nat.dvd_one.mp ?_
  set g := Nat.setGcd (insert a (Set.range (fun i ↦ h * a + d * b i)))
  have ha_dvd : g ∣ a := Nat.setGcd_dvd_of_mem (Set.mem_insert a _)
  have hg0_dvd : g ∣ h * a + d * b 0 :=
    Nat.setGcd_dvd_of_mem (Set.mem_insert_of_mem a ⟨0, rfl⟩)
  rw [hb0, mul_one] at hg0_dvd
  have hd_dvd : g ∣ d := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right ha_dvd h)).mpr hg0_dvd
  exact (Nat.dvd_gcd ha_dvd hd_dvd).trans (by simp [had.gcd_eq_one])

private lemma mem_closure_range_of_zero_eq_one {k : ℕ} {b : Fin (k + 1) → ℕ}
    (hb0 : b 0 = 1) (n : ℕ) :
    n ∈ AddSubmonoid.closure (Set.range b) := by
  have h1 : b 0 ∈ AddSubmonoid.closure (Set.range b) :=
    AddSubmonoid.subset_closure (Set.mem_range_self (0 : Fin (k + 1)))
  rw [hb0] at h1
  simpa [smul_eq_mul] using nsmul_mem h1 n

private lemma sum_mul_piSingle {n : ℕ} (b : Fin n → ℕ) (idx : Fin n) (val : ℕ) :
    ∑ i : Fin n, b i * (Pi.single idx val : Fin n → ℕ) i = b idx * val := by
  rw [Finset.sum_eq_single idx]
  · simp
  · intro i _ hi; simp [hi]
  · intro hi; exact absurd (Finset.mem_univ idx) hi

private lemma mul_add_mul_le {c d x y u v : ℕ} (hxy : x ≤ y) (huv : u ≤ v) :
    c * x + d * u ≤ c * y + d * v :=
  Nat.add_le_add (Nat.mul_le_mul_left c hxy) (Nat.mul_le_mul_left d huv)

private lemma coprime_pos_of_two_le {a d : ℕ} (ha : 2 ≤ a) (had : a.Coprime d) : 0 < d := by
  by_contra! hd0
  have hd_eq : d = 0 := by omega
  rw [hd_eq, Nat.coprime_zero_right] at had
  omega

private lemma aperyMin_shift_eq_base_of_step {k a h d r : ℕ} {b : Fin (k + 1) → ℕ}
    (ha : 0 < a) (had : a.Coprime d) (hb0 : b 0 = 1) (hr1 : 1 ≤ r) (hra : r < a)
    (hstep : ∀ M : ℕ, 1 ≤ M → optRepCount b M ≤ optRepCount b (M + a)) :
    (AddSubmonoid.closure (insert a (Set.range (fun i ↦ h * a + d * b i)))).aperyMin a (d * r) =
      optRepCount b r * (h * a) + r * d := by
  refine aperyMin_shift_eq_base_of_monotone ha had hra (setGcd_insert_shift_one_eq_one had hb0)
    (mem_closure_range_of_zero_eq_one hb0 r) (monotone_nat_of_le_succ fun m ↦ ?_)
  have hopt : optRepCount b (m * a + r) ≤ optRepCount b ((m + 1) * a + r) := by
    rw [add_mul, one_mul, add_right_comm]
    exact hstep (m * a + r) (by omega)
  exact Nat.add_le_add (Nat.mul_le_mul_right (h * a) hopt) (Nat.mul_le_mul_right d (by nlinarith))

private lemma numericalFrobenius_shift_eq_sup_Ico {k a h d : ℕ} {b : Fin (k + 1) → ℕ}
    (ha : 0 < a) (had : a.Coprime d) (hb0 : b 0 = 1) :
    (AddSubmonoid.closure (insert a (Set.range (fun i ↦ h * a + d * b i)))).numericalFrobenius =
      (((Finset.Ico 1 a).sup (fun r ↦
        (AddSubmonoid.closure (insert a (Set.range (fun i ↦ h * a +
          d * b i)))).aperyMin a (d * r)) : ℕ) : ℤ) -
          (a : ℤ) := by
  let S := AddSubmonoid.closure (insert a (Set.range (fun i ↦ h * a + d * b i)))
  have hS : S.IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_iff _).mpr (setGcd_insert_shift_one_eq_one had hb0)
  rw [numericalFrobenius_eq_sup_aperyMin hS (AddSubmonoid.subset_closure (Set.mem_insert a _)) ha,
    ← sup_aperyMin_mul S ha had]
  have hrange : Finset.range a = insert 0 (Finset.Ico 1 a) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sup_insert, mul_zero, aperyMin_zero_right, Nat.zero_max]

private lemma numericalGenus_shift_eq_sum_Ico {k a h d : ℕ} {b : Fin (k + 1) → ℕ}
    (ha : 0 < a) (had : a.Coprime d) (hb0 : b 0 = 1) :
    ((AddSubmonoid.closure (insert a (Set.range (fun i ↦ h * a + d * b i)))).numericalGenus : ℚ) =
      (∑ r ∈ Finset.Ico 1 a,
        ((AddSubmonoid.closure (insert a (Set.range (fun i ↦ h * a +
          d * b i)))).aperyMin a (d * r) : ℚ)) /
          (a : ℚ) - ((a : ℚ) - 1) / 2 := by
  let S := AddSubmonoid.closure (insert a (Set.range (fun i ↦ h * a + d * b i)))
  have hS : S.IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_iff _).mpr (setGcd_insert_shift_one_eq_one had hb0)
  rw [numericalGenus_eq_sum_aperyMin hS (AddSubmonoid.subset_closure (Set.mem_insert a _)) ha,
    ← sum_aperyMin_mul S ha had (fun x ↦ (x : ℚ))]
  have hrange : Finset.range a = insert 0 (Finset.Ico 1 a) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 a), mul_zero,
    aperyMin_zero_right, Nat.cast_zero, zero_add]

private lemma sum_Ico_one_eq_sum_range {α : Type*} [AddCommMonoid α] (a : ℕ) (f : ℕ → α) :
    ∑ r ∈ Finset.Ico 1 a, f r = ∑ u ∈ Finset.range (a - 1), f (u + 1) := by
  rw [Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [add_comm]

private lemma sum_range_mul_add {α : Type*} [AddCommMonoid α] (F : ℕ → α) (M s t : ℕ) :
    ∑ u ∈ Finset.range (M * s + t), F u =
      (∑ q ∈ Finset.range s, ∑ j ∈ Finset.range M, F (M * q + j)) +
        ∑ j ∈ Finset.range t, F (M * s + j) := by
  rw [Finset.sum_range_add]
  congr 1
  induction s with
  | zero => simp
  | succ s ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (F : ℕ → α) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), F j =
      (∑ m ∈ Finset.range n, F (2 * m)) + ∑ m ∈ Finset.range n, F (2 * m + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    abel

private lemma sum_range_two_mul_add_one {α : Type*} [AddCommMonoid α] (F : ℕ → α) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n + 1), F j =
      (∑ m ∈ Finset.range (n + 1), F (2 * m)) + ∑ m ∈ Finset.range n, F (2 * m + 1) := by
  rw [Finset.sum_range_succ, sum_range_two_mul, Finset.sum_range_succ]
  abel

private lemma sum_Ico_id_rat (a : ℕ) (ha : 1 ≤ a) :
    ∑ r ∈ Finset.Ico 1 a, (r : ℚ) = (a : ℚ) * ((a : ℚ) - 1) / 2 := by
  have h1 : ∑ r ∈ Finset.range a, (r : ℚ) = (a : ℚ) * ((a : ℚ) - 1) / 2 := by
    have hid := congrArg (Nat.cast : ℕ → ℚ) (Finset.sum_range_id_mul_two a)
    push_cast [ha] at hid; linarith
  have hrange : Finset.range a = insert 0 (Finset.Ico 1 a) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 a), Nat.cast_zero,
    zero_add] at h1
  exact h1

private lemma sum_range_div_rat (M s t : ℕ) (hM : 0 < M) (ht : t ≤ M) :
    ∑ u ∈ Finset.range (M * s + t), ((u / M : ℕ) : ℚ) =
      (M : ℚ) * s * (s - 1) / 2 + s * t := by
  rw [sum_range_mul_add]
  have hblock : ∀ q ∈ Finset.range s,
      ∑ j ∈ Finset.range M, (((M * q + j) / M : ℕ) : ℚ) = (M : ℚ) * q := fun q _ ↦ by
    rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [Nat.mul_add_div hM q j, Nat.div_eq_of_lt (Finset.mem_range.mp hj), add_zero]]
    simp
  have htail : ∑ j ∈ Finset.range t, (((M * s + j) / M : ℕ) : ℚ) = s * t := by
    rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [Nat.mul_add_div hM s j, Nat.div_eq_of_lt ((Finset.mem_range.mp hj).trans_le ht),
        add_zero]]
    simp [mul_comm]
  have hsum_q : ∑ q ∈ Finset.range s, (q : ℚ) = (s : ℚ) * ((s : ℚ) - 1) / 2 := by
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · simp
    · have hid := congrArg (Nat.cast : ℕ → ℚ) (Finset.sum_range_id_mul_two s)
      push_cast [hs_pos] at hid; linarith
  rw [Finset.sum_congr rfl hblock, htail, ← Finset.mul_sum, hsum_q]
  ring

private lemma one_sub_ratFunc_X_pow_ne_zero {K : Type*} [Field K] {m : ℕ} (hm : 0 < m) :
    (1 - (RatFunc.X : RatFunc K) ^ m) ≠ 0 := by
  have hpoly : (1 - Polynomial.X ^ m : K[X]) ≠ 0 := fun h0 ↦ by
    have hev := congrArg (fun P : K[X] ↦ P.coeff 0) h0
    simp [hm.ne] at hev
  rw [← map_one (algebraMap K[X] (RatFunc K)), ← RatFunc.algebraMap_X, ← map_pow, ← map_sub]
  exact RatFunc.algebraMap_ne_zero hpoly

private lemma sum_range_ratFunc_geom {K : Type*} [Field K] (c e n : ℕ)
    (he : (1 - (RatFunc.X : RatFunc K) ^ e) ≠ 0) :
    ∑ j ∈ Finset.range n, (RatFunc.X : RatFunc K) ^ (c + e * j) =
      (RatFunc.X : RatFunc K) ^ c * (1 - (RatFunc.X : RatFunc K) ^ (e * n)) /
        (1 - (RatFunc.X : RatFunc K) ^ e) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ]
    simp_rw [pow_add]
    field_simp [he]; ring

private lemma sum_range_ratFunc_even_branch {K : Type*} [Field K] (c₀ c₁ e n : ℕ) :
    ∑ m ∈ Finset.range n,
        (RatFunc.X : RatFunc K) ^ ((if Even (2 * m) then c₀ else c₁) + e * (2 * m)) =
      ∑ m ∈ Finset.range n, (RatFunc.X : RatFunc K) ^ (c₀ + 2 * e * m) :=
  Finset.sum_congr rfl fun m _ ↦ by simp [even_two_mul m, mul_assoc, mul_left_comm]

private lemma sum_range_ratFunc_odd_branch {K : Type*} [Field K] (c₀ c₁ e n : ℕ) :
    ∑ m ∈ Finset.range n,
        (RatFunc.X : RatFunc K) ^ ((if Even (2 * m + 1) then c₀ else c₁) + e * (2 * m + 1)) =
      ∑ m ∈ Finset.range n, (RatFunc.X : RatFunc K) ^ (c₁ + e + 2 * e * m) :=
  Finset.sum_congr rfl fun m _ ↦ by
    simp only [Nat.not_even_iff_odd.mpr ⟨m, rfl⟩, ↓reduceIte]
    congr 1; ring

private lemma sum_range_ratFunc_two_mul_ite {K : Type*} [Field K] (c₀ c₁ e n : ℕ)
    (he : (1 - (RatFunc.X : RatFunc K) ^ (2 * e)) ≠ 0) :
    ∑ j ∈ Finset.range (2 * n),
        (RatFunc.X : RatFunc K) ^ ((if Even j then c₀ else c₁) + e * j) =
      (RatFunc.X : RatFunc K) ^ c₀ * (1 - (RatFunc.X : RatFunc K) ^ (2 * e * n)) /
          (1 - (RatFunc.X : RatFunc K) ^ (2 * e)) +
        (RatFunc.X : RatFunc K) ^ (c₁ + e) * (1 - (RatFunc.X : RatFunc K) ^ (2 * e * n)) /
          (1 - (RatFunc.X : RatFunc K) ^ (2 * e)) := by
  rw [sum_range_two_mul, sum_range_ratFunc_even_branch, sum_range_ratFunc_odd_branch,
    sum_range_ratFunc_geom c₀ (2 * e) n he, sum_range_ratFunc_geom (c₁ + e) (2 * e) n he]

private lemma sum_range_ratFunc_two_mul_add_one_ite {K : Type*} [Field K] (c₀ c₁ e n : ℕ)
    (he : (1 - (RatFunc.X : RatFunc K) ^ (2 * e)) ≠ 0) :
    ∑ j ∈ Finset.range (2 * n + 1),
        (RatFunc.X : RatFunc K) ^ ((if Even j then c₀ else c₁) + e * j) =
      (RatFunc.X : RatFunc K) ^ c₀ * (1 - (RatFunc.X : RatFunc K) ^ (2 * e * (n + 1))) /
          (1 - (RatFunc.X : RatFunc K) ^ (2 * e)) +
        (RatFunc.X : RatFunc K) ^ (c₁ + e) * (1 - (RatFunc.X : RatFunc K) ^ (2 * e * n)) /
          (1 - (RatFunc.X : RatFunc K) ^ (2 * e)) := by
  rw [sum_range_two_mul_add_one, sum_range_ratFunc_even_branch, sum_range_ratFunc_odd_branch,
    sum_range_ratFunc_geom c₀ (2 * e) (n + 1) he,
    sum_range_ratFunc_geom (c₁ + e) (2 * e) n he]

private lemma sum_range_ratFunc_block_geom {K : Type*} [Field K] (c p s e n : ℕ)
    (hp : (1 - (RatFunc.X : RatFunc K) ^ p) ≠ 0) :
    ∑ q ∈ Finset.range s,
        (RatFunc.X : RatFunc K) ^ (c + p * q) * (1 - (RatFunc.X : RatFunc K) ^ e) /
          (1 - (RatFunc.X : RatFunc K) ^ n) =
      (RatFunc.X : RatFunc K) ^ c * (1 - (RatFunc.X : RatFunc K) ^ (p * s)) *
          (1 - (RatFunc.X : RatFunc K) ^ e) /
        ((1 - (RatFunc.X : RatFunc K) ^ p) * (1 - (RatFunc.X : RatFunc K) ^ n)) := by
  simp_rw [div_eq_mul_inv, mul_assoc, ← Finset.sum_mul]
  rw [sum_range_ratFunc_geom c p s hp, mul_inv]
  ring

private lemma aperyPolynomial_ratFunc_eq_one_add_sum_Ico {K : Type*} [Field K]
    {k a h d : ℕ} {b : Fin (k + 1) → ℕ} (had : a.Coprime d) (ha : 0 < a) (hb0 : b 0 = 1) :
    algebraMap K[X] (RatFunc K)
        ((AddSubmonoid.closure (insert a (Set.range (fun i ↦ h * a +
          d * b i)))).aperyPolynomial K a) =
      1 + ∑ r ∈ Finset.Ico 1 a, (RatFunc.X : RatFunc K) ^
        ((AddSubmonoid.closure (insert a (Set.range (fun i ↦ h * a +
          d * b i)))).aperyMin a (d * r)) := by
  let S := AddSubmonoid.closure (insert a (Set.range (fun i ↦ h * a + d * b i)))
  have hS : S.IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_iff _).mpr (setGcd_insert_shift_one_eq_one had hb0)
  rw [aperyPolynomial_eq_sum_range K hS (AddSubmonoid.subset_closure (Set.mem_insert a _)) ha,
    map_sum]
  simp_rw [map_pow, RatFunc.algebraMap_X]
  rw [← sum_aperyMin_mul S ha had (fun y ↦ (RatFunc.X : RatFunc K) ^ y)]
  have hrange : Finset.range a = insert 0 (Finset.Ico 1 a) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 a), mul_zero,
    aperyMin_zero_right, pow_zero]

end Helpers

section OddProgression

/-- Minimum total coordinate sum `O_B(M)` for `B = (1, 3, ..., 2 * k + 1)` and `1 ≤ M`:
`O_B(M) = (M - 1) / (2 * k + 1) + if Odd ((M - 1) % (2 * k + 1)) then 2 else 1`.
Note that `Odd ((M - 1) % (2 * k + 1))` holds if and only if `Even t` in the decomposition
`M = (2 * k + 1) * s + t` with `1 ≤ t ≤ 2 * k + 1`. -/
theorem optRepCount_oddProgression {k M : ℕ} (hM : 1 ≤ M) :
    optRepCount (fun i : Fin (k + 1) ↦ 2 * i.1 + 1) M =
      (M - 1) / (2 * k + 1) + if Odd ((M - 1) % (2 * k + 1)) then 2 else 1 := by
  let b : Fin (k + 1) → ℕ := fun i ↦ 2 * i.1 + 1
  have hM_mem : M ∈ AddSubmonoid.closure (Set.range b) := mem_closure_range_of_zero_eq_one rfl M
  set q : ℕ := (M - 1) / (2 * k + 1)
  set u : ℕ := (M - 1) % (2 * k + 1)
  have hM_decomp : M = (2 * k + 1) * q + u + 1 := by
    have hdiv : (2 * k + 1) * q + u = M - 1 := Nat.div_add_mod (M - 1) (2 * k + 1)
    omega
  have hu_lt : u < 2 * k + 1 := Nat.mod_lt (M - 1) (by omega)
  refine (optRepCount_eq_iff hM_mem
    ((M - 1) / (2 * k + 1) + if Odd ((M - 1) % (2 * k + 1)) then 2 else 1)).mpr ⟨?_, ?_⟩
  · by_cases hu_odd : Odd ((M - 1) % (2 * k + 1))
    · simp only [hu_odd, ↓reduceIte]
      obtain ⟨j, hj⟩ := hu_odd
      have hj' : u = 2 * j + 1 := hj
      have hk_ge : 1 ≤ k := by omega
      let x : Fin (k + 1) → ℕ :=
        Pi.single ⟨k, Nat.lt_succ_self k⟩ q + Pi.single ⟨j, by omega⟩ 1 +
          Pi.single ⟨0, Nat.succ_pos k⟩ 1
      refine ⟨x, ?_, ?_⟩
      · simp only [x, Pi.add_apply, mul_add, Finset.sum_add_distrib, sum_mul_piSingle]
        simp [b, (by omega : M = (2 * k + 1) * q + (2 * j + 1) + 1)]
      · simp [x, Finset.sum_add_distrib, q]
    · simp only [hu_odd, ↓reduceIte]
      obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp (hu_odd : ¬ Odd u)
      let x : Fin (k + 1) → ℕ :=
        Pi.single ⟨k, Nat.lt_succ_self k⟩ q + Pi.single ⟨j, by omega⟩ 1
      refine ⟨x, ?_, ?_⟩
      · simp only [x, Pi.add_apply, mul_add, Finset.sum_add_distrib, sum_mul_piSingle]
        simp [b, (by omega : M = (2 * k + 1) * q + (2 * j + 1))]
      · simp [x, Finset.sum_add_distrib, q]
  · rintro c ⟨x, hx_sum, rfl⟩
    have hle_sum : M ≤ (2 * k + 1) * ∑ i, x i := by
      rw [← hx_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        Nat.mul_le_mul_right (x i) (by have := Nat.lt_succ_iff.mp i.2; dsimp only [b]; omega)
    have hq1 : q + 1 ≤ ∑ i, x i := by
      by_contra! hlt
      have := Nat.mul_le_mul_left (2 * k + 1) (Nat.lt_succ_iff.mp hlt)
      omega
    have hpar : (∑ i, x i) % 2 = M % 2 := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))), b i * x i % 2 = x i % 2 :=
        fun i _ ↦ by simp [b, Nat.mul_mod]
      have hsum_mod : (∑ i, b i * x i) % 2 = (∑ i, x i) % 2 := by
        rw [Finset.sum_nat_mod, Finset.sum_congr rfl hterm, ← Finset.sum_nat_mod]
      rw [← hx_sum, hsum_mod]
    by_cases hu_odd : Odd ((M - 1) % (2 * k + 1))
    · simp only [hu_odd, ↓reduceIte]
      obtain ⟨j, hj⟩ := hu_odd
      have hj' : u = 2 * j + 1 := hj
      have hne : ∑ i, x i ≠ q + 1 := by
        intro heq
        rw [heq, hM_decomp, hj'] at hpar
        have hdiv2 : (2 * k + 1) * q + (2 * j + 1) + 1 = 2 * (k * q + j + 1) + q := by ring
        rw [hdiv2] at hpar
        omega
      omega
    · simp only [hu_odd, ↓reduceIte]; exact hq1

/-- Exact Apéry minima for the odd progression `A = (a, ha + d, ha + 3d, ..., ha + (2k + 1)d)`:
for `a.Coprime d`, `2 * k + 1 ≤ a - 1`, and `1 ≤ r < a`, `S.aperyMin a (d * r)` equals
`h * a * ((r - 1) / (2 * k + 1) + if Odd ((r - 1) % (2 * k + 1)) then 2 else 1) + d * r`. -/
theorem aperyMin_oddProgression {k a h d r : ℕ} (had : a.Coprime d)
    (hka : 2 * k + 1 ≤ a - 1) (hr1 : 1 ≤ r) (hra : r < a) :
    (AddSubmonoid.closure (insert a (Set.range (fun i : Fin (k + 1) ↦ h * a + d * (2 * i.1 +
      1))))).aperyMin
        a (d * r) =
      h * a * ((r - 1) / (2 * k + 1) + if Odd ((r - 1) % (2 * k + 1)) then 2 else 1) + d * r := by
  have hstep : ∀ M : ℕ, 1 ≤ M →
      optRepCount (fun i : Fin (k + 1) ↦ 2 * i.1 + 1) M ≤
        optRepCount (fun i : Fin (k + 1) ↦ 2 * i.1 + 1) (M + a) := by
    intro M hM
    rw [optRepCount_oddProgression hM, optRepCount_oddProgression (by omega : 1 ≤ M + a)]
    have hdiv_le : (M - 1) / (2 * k + 1) + 1 ≤ (M + a - 1) / (2 * k + 1) := by
      have h2 := Nat.div_le_div_right (c := 2 * k + 1) (by omega : M - 1 + (2 * k + 1) ≤ M + a - 1)
      rwa [Nat.add_div_right _ (by omega)] at h2
    split_ifs <;> omega
  rw [aperyMin_shift_eq_base_of_step (h := h) (d := d) (by omega) had rfl hr1 hra hstep,
    optRepCount_oddProgression hr1]
  ring

/-- Frobenius number of the odd progression `A = (a, ha + d, ha + 3d, ..., ha + (2k + 1)d)` when
`a - 1 = (2 * k + 1) * s + t` (`1 ≤ t ≤ 2 * k + 1`) with `Even t`:
`g(A) = h * a * ((a - 2) / (2 * k + 1) + 2) + (a - 1) * d - a`. -/
theorem numericalFrobenius_oddProgression_even {k a h d s t : ℕ} (had : a.Coprime d)
    (hka : 2 * k + 1 ≤ a - 1) (hst : a - 1 = (2 * k + 1) * s + t)
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * k + 1) (ht_even : Even t) :
    (AddSubmonoid.closure (insert a (Set.range
        (fun i : Fin (k + 1) ↦ h * a + d * (2 * i.1 + 1))))).numericalFrobenius =
      (h : ℤ) * a * (((a - 2) / (2 * k + 1) : ℕ) + 2) + ((a : ℤ) - 1) * d - a := by
  have ha1 : 1 ≤ a := by omega
  let S := AddSubmonoid.closure (insert a (Set.range (fun i : Fin (k + 1) ↦ h * a + d * (2 * i.1 +
    1))))
  have hsup : (Finset.Ico 1 a).sup (fun r ↦ S.aperyMin a (d * r)) =
      h * a * ((a - 2) / (2 * k + 1) + 2) + d * (a - 1) := by
    have ha2_eq : a - 2 = (2 * k + 1) * s + (t - 1) := by
      have := Nat.add_sub_assoc ht1 ((2 * k + 1) * s); omega
    have htop_odd : Odd ((a - 2) % (2 * k + 1)) := by
      rw [ha2_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨p, hp⟩ := ht_even; exact ⟨p - 1, by omega⟩
    have hap_top : S.aperyMin a (d * (a - 1)) =
        h * a * ((a - 2) / (2 * k + 1) + 2) + d * (a - 1) := by
      rw [aperyMin_oddProgression had hka (by omega) (by omega), show a - 1 - 1 = a - 2 by omega]
      simp [htop_odd]
    refine le_antisymm (Finset.sup_le fun r hr ↦ ?_) ?_
    · rw [Finset.mem_Ico] at hr
      rw [aperyMin_oddProgression had hka hr.1 hr.2]
      have hq : (r - 1) / (2 * k + 1) ≤ (a - 2) / (2 * k + 1) :=
        Nat.div_le_div_right (by omega)
      have hif : (if Odd ((r - 1) % (2 * k + 1)) then 2 else 1) ≤ 2 := by split_ifs <;> omega
      refine mul_add_mul_le (Nat.add_le_add hq hif) ?_
      omega
    · rw [← hap_top]
      exact Finset.le_sup (f := fun r ↦ S.aperyMin a (d * r))
        (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  rw [numericalFrobenius_shift_eq_sup_Ico (by omega) had rfl, hsup]
  push_cast [ha1]; ring

/-- Frobenius number of the odd progression `A = (a, ha + d, ha + 3d, ..., ha + (2k + 1)d)` when
`a - 1 = (2 * k + 1) * s + t` (`1 ≤ t ≤ 2 * k + 1`) with `Odd t`:
`g(A) = max (h * a * ((a - 2) / (2 * k + 1) + 1) + (a - 1) * d - a)
  (h * a * ((a - 3) / (2 * k + 1) + 2) + (a - 2) * d - a)`. -/
theorem numericalFrobenius_oddProgression_odd {k a h d s t : ℕ} (had : a.Coprime d)
    (ha : 2 < a) (hka : 2 * k + 1 ≤ a - 1) (hst : a - 1 = (2 * k + 1) * s + t)
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * k + 1) (ht_odd : Odd t) :
    (AddSubmonoid.closure (insert a (Set.range
        (fun i : Fin (k + 1) ↦ h * a + d * (2 * i.1 + 1))))).numericalFrobenius =
      max
        ((h : ℤ) * a * (((a - 2) / (2 * k + 1) : ℕ) + 1) + ((a : ℤ) - 1) * d - a)
        ((h : ℤ) * a * (((a - 3) / (2 * k + 1) : ℕ) + 2) + ((a : ℤ) - 2) * d - a) := by
  have ha3 : 3 ≤ a := ha
  let S := AddSubmonoid.closure (insert a (Set.range (fun i : Fin (k + 1) ↦ h * a + d * (2 * i.1 +
    1))))
  let M₁ := h * a * ((a - 2) / (2 * k + 1) + 1) + d * (a - 1)
  let M₂ := h * a * ((a - 3) / (2 * k + 1) + 2) + d * (a - 2)
  have ha2_eq : a - 2 = (2 * k + 1) * s + (t - 1) := by
    have := Nat.add_sub_assoc ht1 ((2 * k + 1) * s); omega
  have hdiv_a2 : (a - 2) / (2 * k + 1) = s := by
    rw [ha2_eq, Nat.mul_add_div (by omega) s (t - 1), Nat.div_eq_of_lt (by omega), add_zero]
  have htop_not_odd : ¬ Odd ((a - 2) % (2 * k + 1)) := by
    rw [ha2_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), Nat.not_odd_iff_even]
    obtain ⟨p, hp⟩ := ht_odd; exact ⟨p, by omega⟩
  have hap_top : S.aperyMin a (d * (a - 1)) = M₁ := by
    rw [aperyMin_oddProgression had hka (by omega) (by omega), show a - 1 - 1 = a - 2 by omega]
    simp [M₁, htop_not_odd]
  have hsup : (Finset.Ico 1 a).sup (fun r ↦ S.aperyMin a (d * r)) = max M₁ M₂ := by
    rcases eq_or_lt_of_le ht1 with rfl | ht_gt
    · have hs_pos : 1 ≤ s := by
        by_contra! hs0
        have : s = 0 := Nat.lt_one_iff.mp hs0
        rw [this, mul_zero, zero_add] at hst; omega
      have ha3_eq : a - 3 = (2 * k + 1) * (s - 1) + 2 * k := by
        zify [hs_pos, ha3, (by omega : 1 ≤ a)] at hst ⊢; linear_combination hst
      have hdiv_a3 : (a - 3) / (2 * k + 1) = s - 1 := by
        rw [ha3_eq, Nat.mul_add_div (by omega) (s - 1) (2 * k), Nat.div_eq_of_lt (by omega),
          add_zero]
      have hM₂_le : M₂ ≤ M₁ := by
        dsimp only [M₁, M₂]
        refine mul_add_mul_le ?_ ?_
        · rw [hdiv_a2, hdiv_a3]; omega
        · omega
      rw [max_eq_left hM₂_le]
      refine le_antisymm (Finset.sup_le fun r hr ↦ ?_) ?_
      · rw [Finset.mem_Ico] at hr
        rw [aperyMin_oddProgression had hka hr.1 hr.2]
        rcases eq_or_lt_of_le (show r ≤ a - 1 by omega) with rfl | hr_lt
        · rw [show a - 1 - 1 = a - 2 by omega]; simp [M₁, htop_not_odd]
        · rcases eq_or_lt_of_le (show r ≤ a - 2 by omega) with rfl | hr_lt2
          · have ha3_not_odd : ¬ Odd ((a - 2 - 1) % (2 * k + 1)) := by
              rw [show a - 2 - 1 = a - 3 by omega, ha3_eq, Nat.mul_add_mod,
                Nat.mod_eq_of_lt (by omega), Nat.not_odd_iff_even]
              exact ⟨k, by omega⟩
            simp only [ha3_not_odd, ↓reduceIte]
            dsimp only [M₁]
            have hq : (a - 2 - 1) / (2 * k + 1) ≤ (a - 2) / (2 * k + 1) :=
              Nat.div_le_div_right (by omega)
            refine mul_add_mul_le (Nat.add_le_add_right hq 1) ?_
            omega
          · have hq_lt : (r - 1) / (2 * k + 1) < s :=
              (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; omega)
            have hif : (if Odd ((r - 1) % (2 * k + 1)) then 2 else 1) ≤ 2 := by
              split_ifs <;> omega
            dsimp only [M₁]
            refine mul_add_mul_le ?_ ?_
            · rw [hdiv_a2]; omega
            · omega
      · rw [← hap_top]
        exact Finset.le_sup (f := fun r ↦ S.aperyMin a (d * r))
          (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    · have ha3_eq : a - 3 = (2 * k + 1) * s + (t - 2) := by
        have := Nat.add_sub_assoc (by omega : 2 ≤ t) ((2 * k + 1) * s); omega
      have ha3_odd : Odd ((a - 3) % (2 * k + 1)) := by
        rw [ha3_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        obtain ⟨p, hp⟩ := ht_odd; exact ⟨p - 1, by omega⟩
      have hap_sec : S.aperyMin a (d * (a - 2)) = M₂ := by
        rw [aperyMin_oddProgression had hka (by omega) (by omega), show a - 2 - 1 = a - 3 by omega]
        simp [M₂, ha3_odd]
      refine le_antisymm (Finset.sup_le fun r hr ↦ ?_) (max_le ?_ ?_)
      · rw [Finset.mem_Ico] at hr
        rcases eq_or_lt_of_le (show r ≤ a - 1 by omega) with rfl | hr_lt
        · exact hap_top ▸ le_max_left M₁ M₂
        · refine le_trans ?_ (le_max_right M₁ M₂)
          rw [aperyMin_oddProgression had hka hr.1 hr.2]
          have hq : (r - 1) / (2 * k + 1) ≤ (a - 3) / (2 * k + 1) :=
            Nat.div_le_div_right (by omega)
          have hif : (if Odd ((r - 1) % (2 * k + 1)) then 2 else 1) ≤ 2 := by
            split_ifs <;> omega
          dsimp only [M₂]
          refine mul_add_mul_le (Nat.add_le_add hq hif) ?_
          omega
      · rw [← hap_top]
        exact Finset.le_sup (f := fun r ↦ S.aperyMin a (d * r))
          (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      · rw [← hap_sec]
        exact Finset.le_sup (f := fun r ↦ S.aperyMin a (d * r))
          (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  rw [numericalFrobenius_shift_eq_sup_Ico (by omega) had rfl, hsup, Nat.cast_max,
    max_sub_sub_right]
  dsimp only [M₁, M₂]
  push_cast [show 1 ≤ a by omega, show 2 ≤ a by omega]
  congr 1
  refine congrArg₂ max ?_ ?_ <;> ring

private lemma sum_range_oddMod_weight_rat (k s t : ℕ) (ht2 : t ≤ 2 * k + 1) :
    ∑ u ∈ Finset.range ((2 * k + 1) * s + t),
        ((if Odd (u % (2 * k + 1)) then 2 else 1 : ℕ) : ℚ) =
      ((2 * k + 1 : ℚ) + k) * s + (t + ((t / 2 : ℕ) : ℚ)) := by
  rw [sum_range_mul_add]
  have hmod_term : ∀ q j : ℕ, j < 2 * k + 1 →
      ((if Odd (((2 * k + 1) * q + j) % (2 * k + 1)) then 2 else 1 : ℕ) : ℚ) =
        if Odd j then 2 else 1 := fun q j hj ↦ by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]; split_ifs <;> norm_num
  have hsum_even : ∀ n : ℕ, ∑ m ∈ Finset.range n, (if Odd (2 * m) then (2 : ℚ) else 1) = n :=
    fun n ↦ by
      have h1 : ∀ m ∈ Finset.range n, (if Odd (2 * m) then (2 : ℚ) else 1) = 1 := fun m _ ↦ by
        simp [Nat.not_odd_iff_even.mpr (even_two_mul m)]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hsum_odd : ∀ n : ℕ, ∑ m ∈ Finset.range n, (if Odd (2 * m + 1) then (2 : ℚ) else 1) =
      2 * n := fun n ↦ by
    have h2 : ∀ m ∈ Finset.range n, (if Odd (2 * m + 1) then (2 : ℚ) else 1) = 2 := fun m _ ↦ by
      simp [show Odd (2 * m + 1) from ⟨m, rfl⟩]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hblock : ∀ q ∈ Finset.range s,
      ∑ j ∈ Finset.range (2 * k + 1),
        ((if Odd (((2 * k + 1) * q + j) % (2 * k + 1)) then 2 else 1 : ℕ) : ℚ) =
      2 * k + 1 + k := fun q _ ↦ by
    rw [Finset.sum_congr rfl fun j hj ↦ hmod_term q j (Finset.mem_range.mp hj),
      sum_range_two_mul_add_one, hsum_even, hsum_odd]
    push_cast; ring
  have htail :
      ∑ j ∈ Finset.range t,
        ((if Odd (((2 * k + 1) * s + j) % (2 * k + 1)) then 2 else 1 : ℕ) : ℚ) =
      t + ((t / 2 : ℕ) : ℚ) := by
    rw [Finset.sum_congr rfl fun j hj ↦
      hmod_term s j ((Finset.mem_range.mp hj).trans_le ht2)]
    rcases Nat.even_or_odd t with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [← two_mul, sum_range_two_mul, hsum_even, hsum_odd, show (2 * p) / 2 = p by omega]
      push_cast; ring
    · rw [sum_range_two_mul_add_one, hsum_even, hsum_odd, show (2 * p + 1) / 2 = p by omega]
      push_cast; ring
  rw [Finset.sum_congr rfl hblock, htail, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Sylvester number (genus) of the odd progression
`A = (a, ha + d, ha + 3d, ..., ha + (2k + 1)d)` when `a - 1 = (2 * k + 1) * s + t` with
`t ≤ 2 * k + 1`:
`n(A) = h * s * (k * s + t + s / 2 - 1 / 2) + (a - 1) * (d / 2 + h - 1 / 2) + h * (t / 2)`. -/
theorem numericalGenus_oddProgression {k a h d s t : ℕ} (had : a.Coprime d)
    (hka : 2 * k + 1 ≤ a - 1) (hst : a - 1 = (2 * k + 1) * s + t) (ht2 : t ≤ 2 * k + 1) :
    ((AddSubmonoid.closure (insert a (Set.range (fun i : Fin (k + 1) ↦
        h * a + d * (2 * i.1 + 1))))).numericalGenus : ℚ) =
      (h : ℚ) * s * ((k : ℚ) * s + t + (s : ℚ) / 2 - 1 / 2) +
        ((a : ℚ) - 1) * ((d : ℚ) / 2 + h - 1 / 2) + (h : ℚ) * ((t / 2 : ℕ) : ℚ) := by
  have ha1 : 1 ≤ a := by omega
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [numericalGenus_shift_eq_sum_Ico (by omega) had rfl]
  have hcongr : ∑ r ∈ Finset.Ico 1 a,
      ((AddSubmonoid.closure (insert a (Set.range (fun i : Fin (k + 1) ↦ h * a + d * (2 * i.1 +
        1))))).aperyMin
        a (d * r) : ℚ) =
      (h : ℚ) * a *
          ((∑ u ∈ Finset.range ((2 * k + 1) * s + t), ((u / (2 * k + 1) : ℕ) : ℚ)) +
            ∑ u ∈ Finset.range ((2 * k + 1) * s + t),
              ((if Odd (u % (2 * k + 1)) then 2 else 1 : ℕ) : ℚ)) +
        (d : ℚ) * ∑ r ∈ Finset.Ico 1 a, (r : ℚ) := by
    have h1 : ∑ r ∈ Finset.Ico 1 a,
        ((AddSubmonoid.closure (insert a (Set.range
          (fun i : Fin (k + 1) ↦ h * a + d * (2 * i.1 + 1))))).aperyMin a (d * r) : ℚ) =
        (h : ℚ) * a * ∑ r ∈ Finset.Ico 1 a,
          (((r - 1) / (2 * k + 1) : ℕ) +
            ((if Odd ((r - 1) % (2 * k + 1)) then 2 else 1 : ℕ) : ℚ)) +
          (d : ℚ) * ∑ r ∈ Finset.Ico 1 a, (r : ℚ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      rw [aperyMin_oddProgression had hka hr.1 hr.2]; push_cast; ring
    rw [h1, sum_Ico_one_eq_sum_range a, hst, Finset.sum_add_distrib]; simp
  rw [hcongr, sum_range_div_rat (2 * k + 1) s t (by omega) ht2,
    sum_range_oddMod_weight_rat k s t ht2, sum_Ico_id_rat a ha1]
  have ha_q : (a : ℚ) = (2 * k + 1 : ℚ) * s + t + 1 := by
    have := congrArg (Nat.cast : ℕ → ℚ) hst; push_cast [ha1] at this; linarith
  field_simp [ha0]; push_cast; rw [ha_q]; ring

/-- Rational-function Apéry polynomial formula in `RatFunc K` for the odd progression
`A = (a, ha + d, ha + 3d, ..., ha + (2k + 1)d)` when `a - 1 = (2 * k + 1) * s + t` with
`t ≤ 2 * k + 1`, valid over any field `K` and for all `h` and coprime `a, d` without requiring
`d > h`. -/
theorem aperyPolynomial_oddProgression {K : Type*} [Field K] {k a h d s t : ℕ}
    (had : a.Coprime d) (hka : 2 * k + 1 ≤ a - 1)
    (hst : a - 1 = (2 * k + 1) * s + t) (ht2 : t ≤ 2 * k + 1) :
    algebraMap K[X] (RatFunc K) ((AddSubmonoid.closure (insert a (Set.range
        (fun i : Fin (k + 1) ↦ h * a + d * (2 * i.1 + 1))))).aperyPolynomial K a) =
      1 +
        (RatFunc.X : RatFunc K) ^ (h * a + d) *
            (1 - (RatFunc.X : RatFunc K) ^ ((h * a + (2 * k + 1) * d) * s)) *
            (1 - (RatFunc.X : RatFunc K) ^ (2 * d * (k + 1))) /
          ((1 - (RatFunc.X : RatFunc K) ^ (h * a + (2 * k + 1) * d)) *
            (1 - (RatFunc.X : RatFunc K) ^ (2 * d))) +
        (RatFunc.X : RatFunc K) ^ (2 * h * a + 2 * d) *
            (1 - (RatFunc.X : RatFunc K) ^ ((h * a + (2 * k + 1) * d) * s)) *
            (1 - (RatFunc.X : RatFunc K) ^ (2 * d * k)) /
          ((1 - (RatFunc.X : RatFunc K) ^ (h * a + (2 * k + 1) * d)) *
            (1 - (RatFunc.X : RatFunc K) ^ (2 * d))) +
        if Odd t then
          (RatFunc.X : RatFunc K) ^ (h * a * (s + 1) + d * ((2 * k + 1) * s + 1)) *
              (1 - (RatFunc.X : RatFunc K) ^ (d * (t + 1))) /
            (1 - (RatFunc.X : RatFunc K) ^ (2 * d)) +
          (RatFunc.X : RatFunc K) ^ (h * a * (s + 2) + d * ((2 * k + 1) * s + 2)) *
              (1 - (RatFunc.X : RatFunc K) ^ (d * (t - 1))) /
            (1 - (RatFunc.X : RatFunc K) ^ (2 * d))
        else
          (RatFunc.X : RatFunc K) ^ (h * a * (s + 1) + d * ((2 * k + 1) * s + 1)) *
              (1 - (RatFunc.X : RatFunc K) ^ (d * t)) /
            (1 - (RatFunc.X : RatFunc K) ^ (2 * d)) +
          (RatFunc.X : RatFunc K) ^ (h * a * (s + 2) + d * ((2 * k + 1) * s + 2)) *
              (1 - (RatFunc.X : RatFunc K) ^ (d * t)) /
            (1 - (RatFunc.X : RatFunc K) ^ (2 * d)) := by
  have hd_pos : 0 < d := coprime_pos_of_two_le (by omega) had
  have hp_ne : (1 - (RatFunc.X : RatFunc K) ^ (h * a + (2 * k + 1) * d)) ≠ 0 :=
    one_sub_ratFunc_X_pow_ne_zero (by positivity)
  have he_ne : (1 - (RatFunc.X : RatFunc K) ^ (2 * d)) ≠ 0 :=
    one_sub_ratFunc_X_pow_ne_zero (by positivity)
  rw [aperyPolynomial_ratFunc_eq_one_add_sum_Ico had (by omega) rfl, sum_Ico_one_eq_sum_range a]
  have hcongr : ∑ u ∈ Finset.range (a - 1), (RatFunc.X : RatFunc K) ^
      ((AddSubmonoid.closure (insert a (Set.range (fun i : Fin (k + 1) ↦ h * a + d * (2 * i.1 +
        1))))).aperyMin
        a (d * (u + 1))) =
      ∑ u ∈ Finset.range ((2 * k + 1) * s + t), (RatFunc.X : RatFunc K) ^
        (h * a * (u / (2 * k + 1) + if Odd (u % (2 * k + 1)) then 2 else 1) + d * (u + 1)) := by
    rw [← hst]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [aperyMin_oddProgression had hka (by omega) (by rw [Finset.mem_range] at hu; omega)]; simp
  rw [hcongr, sum_range_mul_add]
  have hterm : ∀ q j : ℕ, j < 2 * k + 1 → (RatFunc.X : RatFunc K) ^
      (h * a * (((2 * k + 1) * q + j) / (2 * k + 1) +
        if Odd (((2 * k + 1) * q + j) % (2 * k + 1)) then 2 else 1) +
        d * ((2 * k + 1) * q + j + 1)) =
      (RatFunc.X : RatFunc K) ^
        ((if Even j then h * a * (q + 1) + d * ((2 * k + 1) * q + 1)
          else h * a * (q + 2) + d * ((2 * k + 1) * q + 1)) + d * j) := fun q j hj ↦ by
    rw [Nat.mul_add_div (by omega) q j, Nat.div_eq_of_lt hj, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    by_cases hj_even : Even j
    · simp only [hj_even, ↓reduceIte, Nat.not_odd_iff_even.mpr hj_even]; ring_nf
    · simp only [hj_even, ↓reduceIte, Nat.not_even_iff_odd.mp hj_even]; ring_nf
  have hq_congr : ∀ q ∈ Finset.range s,
      ∑ j ∈ Finset.range (2 * k + 1), (RatFunc.X : RatFunc K) ^
        (h * a * (((2 * k + 1) * q + j) / (2 * k + 1) +
          if Odd (((2 * k + 1) * q + j) % (2 * k + 1)) then 2 else 1) +
          d * ((2 * k + 1) * q + j + 1)) =
        (RatFunc.X : RatFunc K) ^ (h * a + d + (h * a + (2 * k + 1) * d) * q) *
            (1 - (RatFunc.X : RatFunc K) ^ (2 * d * (k + 1))) /
          (1 - (RatFunc.X : RatFunc K) ^ (2 * d)) +
        (RatFunc.X : RatFunc K) ^ (2 * h * a + 2 * d + (h * a + (2 * k + 1) * d) * q) *
            (1 - (RatFunc.X : RatFunc K) ^ (2 * d * k)) /
          (1 - (RatFunc.X : RatFunc K) ^ (2 * d)) := fun q _ ↦ by
    rw [Finset.sum_congr rfl fun j hj ↦ hterm q j (Finset.mem_range.mp hj),
      sum_range_ratFunc_two_mul_add_one_ite _ _ d k he_ne]
    ring_nf
  rw [Finset.sum_congr rfl hq_congr, Finset.sum_add_distrib,
    sum_range_ratFunc_block_geom _ _ _ _ _ hp_ne,
    sum_range_ratFunc_block_geom _ _ _ _ _ hp_ne,
    Finset.sum_congr rfl fun j hj ↦ hterm s j ((Finset.mem_range.mp hj).trans_le ht2)]
  rcases Nat.even_or_odd t with ht_even | ht_odd
  · simp only [Nat.not_odd_iff_even.mpr ht_even, ↓reduceIte]
    obtain ⟨p, rfl⟩ := ht_even
    rw [← two_mul, sum_range_ratFunc_two_mul_ite _ _ d p he_ne,
      show 2 * d * p = d * (2 * p) by ring]
    ring
  · simp only [ht_odd, ↓reduceIte]
    obtain ⟨p, rfl⟩ := ht_odd
    rw [sum_range_ratFunc_two_mul_add_one_ite _ _ d p he_ne,
      show 2 * d * (p + 1) = d * (2 * p + 1 + 1) by ring,
      show 2 * d * p = d * (2 * p + 1 - 1) by rw [Nat.add_sub_cancel]; ring]
    ring

end OddProgression

section EvenPlusOneProgression

private lemma evenPlusOne_mod_cond_iff {k q j : ℕ} (hk : 1 ≤ k) (hj : j < 2 * k) :
    (Even (2 * k * q + j + 1) ∨ (2 * k * q + j + 1) % (2 * k) = 1) ↔ (Odd j ∨ j = 0) := by
  have hev : Even (2 * k * q + j + 1) ↔ Odd j := by
    rw [Nat.even_add_one, Nat.even_add,
      iff_true_intro (even_iff_two_dvd.mpr ⟨k * q, by ring⟩), true_iff, Nat.not_even_iff_odd]
  have hmd : (2 * k * q + j + 1) % (2 * k) = 1 ↔ j = 0 := by
    rw [show 2 * k * q + j + 1 = 2 * k * q + (j + 1) by omega, Nat.mul_add_mod]
    rcases eq_or_lt_of_le (show 1 ≤ j + 1 by omega) with hj1 | hj1
    · have hj0 : j = 0 := by omega
      rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · rcases lt_or_eq_of_le (show j + 1 ≤ 2 * k by omega) with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [heq, Nat.mod_self]; omega
  rw [hev, hmd, or_comm]

private lemma evenPlusOne_cond_iff {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) :
    (Even M ∨ M % (2 * k) = 1) ↔
      ((M - 1) % (2 * k) = 0 ∨ Odd ((M - 1) % (2 * k))) := by
  have hdiv : 2 * k * ((M - 1) / (2 * k)) + (M - 1) % (2 * k) = M - 1 :=
    Nat.div_add_mod (M - 1) (2 * k)
  have hM_eq : M = 2 * k * ((M - 1) / (2 * k)) + (M - 1) % (2 * k) + 1 := by omega
  have hiff := evenPlusOne_mod_cond_iff (q := (M - 1) / (2 * k)) hk
    (Nat.mod_lt (M - 1) (by omega))
  rw [← hM_eq] at hiff
  rw [hiff, or_comm]

/-- Minimum total coordinate sum `O_B(M)` for `B = (1, 2, 4, ..., 2 * k)` with `1 ≤ k` and
`1 ≤ M`: `O_B(M) = (M - 1) / (2 * k) + if Even M ∨ M % (2 * k) = 1 then 1 else 2`. -/
theorem optRepCount_evenPlusOneProgression {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) :
    optRepCount (fun i : Fin (k + 1) ↦ if i.1 = 0 then 1 else 2 * i.1) M =
      (M - 1) / (2 * k) + if Even M ∨ M % (2 * k) = 1 then 1 else 2 := by
  let b : Fin (k + 1) → ℕ := fun i ↦ if i.1 = 0 then 1 else 2 * i.1
  have hM_mem : M ∈ AddSubmonoid.closure (Set.range b) := mem_closure_range_of_zero_eq_one rfl M
  set q : ℕ := (M - 1) / (2 * k)
  set u : ℕ := (M - 1) % (2 * k)
  have hM_decomp : M = 2 * k * q + u + 1 := by
    have hdiv : 2 * k * q + u = M - 1 := Nat.div_add_mod (M - 1) (2 * k)
    omega
  have hu_lt : u < 2 * k := Nat.mod_lt (M - 1) (by omega)
  have hcond_iff := evenPlusOne_cond_iff hk hM
  refine (optRepCount_eq_iff hM_mem _).mpr ⟨?_, ?_⟩
  · by_cases hcond : Even M ∨ M % (2 * k) = 1
    · simp only [hcond, ↓reduceIte]
      have hk0 : k ≠ 0 := by omega
      rcases hcond_iff.mp hcond with hu0 | ⟨j, hj⟩
      · have hu0' : u = 0 := hu0
        let x : Fin (k + 1) → ℕ :=
          Pi.single ⟨k, Nat.lt_succ_self k⟩ q + Pi.single ⟨0, Nat.succ_pos k⟩ 1
        refine ⟨x, ?_, by simp [x, Finset.sum_add_distrib]⟩
        simp only [x, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        rw [sum_mul_piSingle, sum_mul_piSingle]
        simp [b, hk0]; omega
      · have hj' : u = 2 * j + 1 := hj
        let x : Fin (k + 1) → ℕ :=
          Pi.single ⟨k, Nat.lt_succ_self k⟩ q + Pi.single ⟨j + 1, by omega⟩ 1
        refine ⟨x, ?_, by simp [x, Finset.sum_add_distrib]⟩
        simp only [x, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        rw [sum_mul_piSingle, sum_mul_piSingle]
        simp [b, hk0]; omega
    · simp only [hcond, ↓reduceIte]
      have hk0 : k ≠ 0 := by omega
      have hu_ne : u ≠ 0 ∧ ¬ Odd u := not_or.mp (hcond_iff.not.mp hcond)
      obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp hu_ne.2
      have hj0 : j ≠ 0 := by omega
      let x : Fin (k + 1) → ℕ :=
        Pi.single ⟨k, Nat.lt_succ_self k⟩ q + Pi.single ⟨j, by omega⟩ 1 +
          Pi.single ⟨0, Nat.succ_pos k⟩ 1
      refine ⟨x, ?_, by simp [x, Finset.sum_add_distrib]⟩
      simp only [x, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [sum_mul_piSingle, sum_mul_piSingle, sum_mul_piSingle]
      simp [b, hk0, hj0]; omega
  · rintro c ⟨x, hx_sum, rfl⟩
    have hle_sum : M ≤ (2 * k) * ∑ i, x i := by
      rw [← hx_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right (x i)
        (by have := Nat.lt_succ_iff.mp i.2; dsimp only [b]; split_ifs <;> omega)
    have hq1 : q + 1 ≤ ∑ i, x i := by
      by_contra! hlt
      have := Nat.mul_le_mul_left (2 * k) (Nat.lt_succ_iff.mp hlt)
      omega
    by_cases hcond : Even M ∨ M % (2 * k) = 1
    · simp only [hcond, ↓reduceIte]; exact hq1
    · simp only [hcond, ↓reduceIte]
      have hu_ne : u ≠ 0 ∧ ¬ Odd u := not_or.mp (hcond_iff.not.mp hcond)
      have hM_odd : Odd M := Nat.not_even_iff_odd.mp (not_or.mp hcond).1
      have hu_ge : 2 ≤ u := by rcases Nat.not_odd_iff_even.mp hu_ne.2 with ⟨j, hj⟩; omega
      have hx0_odd : Odd (x ⟨0, Nat.succ_pos k⟩) := by
        have hpar : M % 2 = x ⟨0, Nat.succ_pos k⟩ % 2 := by
          rw [← hx_sum, Finset.sum_nat_mod,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)))]
          have htail : ∑ i ∈ Finset.univ.erase ⟨0, Nat.succ_pos k⟩, b i * x i % 2 = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hi_val : i.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
              simp only [b, hi_val, ↓reduceIte, mul_assoc, Nat.mul_mod_right]
          rw [htail, add_zero, Nat.mod_mod]; simp [b]
        exact Nat.odd_iff.mpr (by rw [← hpar]; exact Nat.odd_iff.mp hM_odd)
      have hx0_pos : 1 ≤ x ⟨0, Nat.succ_pos k⟩ := by obtain ⟨m, hm⟩ := hx0_odd; omega
      have hbound : M + (2 * k - 1) * x ⟨0, Nat.succ_pos k⟩ ≤ 2 * k * ∑ i, x i := by
        rw [← hx_sum,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, Nat.succ_pos k⟩ : Fin (k + 1))),
          ← Finset.add_sum_erase (Finset.univ : Finset (Fin (k + 1))) x
            (Finset.mem_univ (⟨0, Nat.succ_pos k⟩ : Fin (k + 1))),
          mul_add, Finset.mul_sum]
        have hb_erase : ∑ i ∈ Finset.univ.erase ⟨0, Nat.succ_pos k⟩, b i * x i ≤
            ∑ i ∈ Finset.univ.erase ⟨0, Nat.succ_pos k⟩, 2 * k * x i :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right (x i)
            (by have := Nat.lt_succ_iff.mp i.2; dsimp only [b]; split_ifs <;> omega)
        have hx0_eq : b ⟨0, Nat.succ_pos k⟩ * x ⟨0, Nat.succ_pos k⟩ +
            (2 * k - 1) * x ⟨0, Nat.succ_pos k⟩ = 2 * k * x ⟨0, Nat.succ_pos k⟩ := by
          simp only [b, ↓reduceIte, one_mul]
          zify [(by omega : 1 ≤ 2 * k)]; ring
        linarith
      by_contra! hlt
      have h2k_le : M + (2 * k - 1) * x ⟨0, Nat.succ_pos k⟩ ≤ 2 * k * (q + 1) :=
        hbound.trans (Nat.mul_le_mul_left (2 * k) (Nat.lt_succ_iff.mp hlt))
      rw [hM_decomp, mul_add, mul_one] at h2k_le
      rcases eq_or_lt_of_le hx0_pos with hx0_1 | hx0_gt
      · rw [← hx0_1, mul_one] at h2k_le; omega
      · have : 2 * (2 * k - 1) ≤ (2 * k - 1) * x ⟨0, Nat.succ_pos k⟩ := by
          rw [mul_comm]; exact Nat.mul_le_mul_left (2 * k - 1) hx0_gt
        omega

/-- Exact Apéry minima for the even-plus-one progression
`A = (a, ha + d, ha + 2d, ha + 4d, ..., ha + 2kd)`: for `a.Coprime d`, `1 ≤ k`,
`2 * k ≤ a - 1`, and `1 ≤ r < a`, `S.aperyMin a (d * r)` equals
`h * a * ((r - 1) / (2 * k) + if Even r ∨ r % (2 * k) = 1 then 1 else 2) + d * r`. -/
theorem aperyMin_evenPlusOneProgression {k a h d r : ℕ} (had : a.Coprime d)
    (hk : 1 ≤ k) (hka : 2 * k ≤ a - 1) (hr1 : 1 ≤ r) (hra : r < a) :
    (AddSubmonoid.closure (insert a (Set.range
        (fun i : Fin (k + 1) ↦ h * a + d * (if i.1 = 0 then 1 else 2 * i.1))))).aperyMin
        a (d * r) =
      h * a * ((r - 1) / (2 * k) + if Even r ∨ r % (2 * k) = 1 then 1 else 2) + d * r := by
  have hstep : ∀ M : ℕ, 1 ≤ M →
      optRepCount (fun i : Fin (k + 1) ↦ if i.1 = 0 then 1 else 2 * i.1) M ≤
        optRepCount (fun i : Fin (k + 1) ↦ if i.1 = 0 then 1 else 2 * i.1) (M + a) := by
    intro M hM
    rw [optRepCount_evenPlusOneProgression hk hM,
      optRepCount_evenPlusOneProgression hk (by omega : 1 ≤ M + a)]
    have hdiv_le : (M - 1) / (2 * k) + 1 ≤ (M + a - 1) / (2 * k) := by
      have h2 := Nat.div_le_div_right (c := 2 * k) (by omega : M - 1 + 2 * k ≤ M + a - 1)
      rwa [Nat.add_div_right _ (by omega)] at h2
    split_ifs <;> omega
  rw [aperyMin_shift_eq_base_of_step (h := h) (d := d) (by omega) had rfl hr1 hra hstep,
    optRepCount_evenPlusOneProgression hk hr1]
  ring

/-- Frobenius number of the even-plus-one progression
`A = (a, ha + d, ha + 2d, ha + 4d, ..., ha + 2kd)` when `Even a` and `a - 1 = 2 * k * s + t`
with `1 ≤ t ≤ 2 * k`:
`g(A) = h * a * ((a - 2) / (2 * k) + 1) + (a - 1) * d - a` when `t = 1`, and
`g(A) = h * a * ((a - 2) / (2 * k) + 2) + (a - 1) * d - a` when `t ≠ 1`. -/
theorem numericalFrobenius_evenPlusOneProgression_even {k a h d s t : ℕ}
    (had : a.Coprime d) (hk : 1 ≤ k) (hka : 2 * k ≤ a - 1) (ha_even : Even a)
    (hst : a - 1 = 2 * k * s + t) (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * k) :
    (AddSubmonoid.closure (insert a (Set.range
        (fun i : Fin (k + 1) ↦ h * a + d * (if i.1 = 0 then 1 else 2 * i.1))))).numericalFrobenius =
      if t = 1 then
        (h : ℤ) * a * (((a - 2) / (2 * k) : ℕ) + 1) + ((a : ℤ) - 1) * d - a
      else
        (h : ℤ) * a * (((a - 2) / (2 * k) : ℕ) + 2) + ((a : ℤ) - 1) * d - a := by
  have ha_ge : 3 ≤ a := by omega
  let S := AddSubmonoid.closure (insert a (Set.range
    (fun i : Fin (k + 1) ↦ h * a + d * (if i.1 = 0 then 1 else 2 * i.1))))
  have ha1_odd : Odd (a - 1) := by obtain ⟨m, rfl⟩ := ha_even; exact ⟨m - 1, by omega⟩
  have hmod_top : (a - 1) % (2 * k) = t % (2 * k) := by rw [hst, Nat.mul_add_mod]
  have hsup : (Finset.Ico 1 a).sup (fun r ↦ S.aperyMin a (d * r)) =
      if t = 1 then h * a * ((a - 2) / (2 * k) + 1) + d * (a - 1)
      else h * a * ((a - 2) / (2 * k) + 2) + d * (a - 1) := by
    by_cases ht_eq : t = 1
    · simp only [ht_eq, ↓reduceIte]
      have hs_pos : 1 ≤ s := by
        by_contra! hs0; have : s = 0 := Nat.lt_one_iff.mp hs0; rw [this, ht_eq] at hst; omega
      have ha2_eq : a - 2 = 2 * k * s := by
        have := Nat.add_sub_assoc ht1 (2 * k * s); omega
      have hdiv_a2 : (a - 2) / (2 * k) = s := by
        rw [ha2_eq, mul_comm, Nat.mul_div_left _ (by omega)]
      have hcond_top : Even (a - 1) ∨ (a - 1) % (2 * k) = 1 :=
        Or.inr (by rw [hmod_top, ht_eq, Nat.mod_eq_of_lt (by omega)])
      have hap_top : S.aperyMin a (d * (a - 1)) =
          h * a * ((a - 2) / (2 * k) + 1) + d * (a - 1) := by
        rw [aperyMin_evenPlusOneProgression had hk hka (by omega) (by omega),
          show a - 1 - 1 = a - 2 by omega]; simp [hcond_top]
      refine le_antisymm (Finset.sup_le fun r hr ↦ ?_) ?_
      · rw [Finset.mem_Ico] at hr
        rw [aperyMin_evenPlusOneProgression had hk hka hr.1 hr.2]
        rcases eq_or_lt_of_le (show r ≤ a - 1 by omega) with rfl | hr_lt
        · rw [show a - 1 - 1 = a - 2 by omega]; simp [hcond_top]
        · rcases eq_or_lt_of_le (show r ≤ a - 2 by omega) with rfl | hr_lt2
          · have ha2_even : Even (a - 2) := ⟨k * s, by rw [ha2_eq]; ring⟩
            simp only [Or.inl ha2_even, ↓reduceIte]
            have hq : (a - 2 - 1) / (2 * k) ≤ (a - 2) / (2 * k) := Nat.div_le_div_right (by omega)
            refine mul_add_mul_le (Nat.add_le_add_right hq 1) ?_
            omega
          · have hr1_lt : r - 1 < 2 * k * s := by omega
            have hq_lt : (r - 1) / (2 * k) < s :=
              (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact hr1_lt)
            have hif : (if Even r ∨ r % (2 * k) = 1 then 1 else 2) ≤ 2 := by split_ifs <;> omega
            refine mul_add_mul_le ?_ ?_
            · rw [hdiv_a2]; omega
            · omega
      · rw [← hap_top]
        exact Finset.le_sup (f := fun r ↦ S.aperyMin a (d * r))
          (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    · simp only [ht_eq, ↓reduceIte]
      have hcond_false : ¬ (Even (a - 1) ∨ (a - 1) % (2 * k) = 1) := by
        rw [not_or, Nat.not_even_iff_odd]
        refine ⟨ha1_odd, ?_⟩
        rw [hmod_top]
        rcases lt_or_eq_of_le ht2 with ht_lt | ht_full
        · rw [Nat.mod_eq_of_lt ht_lt]; exact ht_eq
        · rw [ht_full, Nat.mod_self]; omega
      have hap_top : S.aperyMin a (d * (a - 1)) =
          h * a * ((a - 2) / (2 * k) + 2) + d * (a - 1) := by
        rw [aperyMin_evenPlusOneProgression had hk hka (by omega) (by omega),
          show a - 1 - 1 = a - 2 by omega]; simp [hcond_false]
      refine le_antisymm (Finset.sup_le fun r hr ↦ ?_) ?_
      · rw [Finset.mem_Ico] at hr
        rw [aperyMin_evenPlusOneProgression had hk hka hr.1 hr.2]
        have hq : (r - 1) / (2 * k) ≤ (a - 2) / (2 * k) := Nat.div_le_div_right (by omega)
        have hif : (if Even r ∨ r % (2 * k) = 1 then 1 else 2) ≤ 2 := by split_ifs <;> omega
        refine mul_add_mul_le (Nat.add_le_add hq hif) ?_
        omega
      · rw [← hap_top]
        exact Finset.le_sup (f := fun r ↦ S.aperyMin a (d * r))
          (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  rw [numericalFrobenius_shift_eq_sup_Ico (by omega) had rfl, hsup]
  split_ifs <;> push_cast [show 1 ≤ a by omega] <;> ring

/-- Frobenius number of the even-plus-one progression
`A = (a, ha + d, ha + 2d, ha + 4d, ..., ha + 2kd)` when `Odd a` and `a - 2 = 2 * k * s + t`
with `1 ≤ t ≤ 2 * k`:
`g(A) = h * a * ((a - 2) / (2 * k) + 1) + (a - 1) * d - a` when `t = 1`, and
`g(A) = max (h * a * ((a - 2) / (2 * k) + 1) + (a - 1) * d - a)
  (h * a * ((a - 3) / (2 * k) + 2) + (a - 2) * d - a)` when `t ≠ 1`. -/
theorem numericalFrobenius_evenPlusOneProgression_odd {k a h d s t : ℕ}
    (had : a.Coprime d) (hk : 1 ≤ k) (hka : 2 * k ≤ a - 1) (ha_odd : Odd a)
    (hst : a - 2 = 2 * k * s + t) (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * k) :
    (AddSubmonoid.closure (insert a (Set.range
        (fun i : Fin (k + 1) ↦ h * a + d * (if i.1 = 0 then 1 else 2 * i.1))))).numericalFrobenius =
      if t = 1 then
        (h : ℤ) * a * (((a - 2) / (2 * k) : ℕ) + 1) + ((a : ℤ) - 1) * d - a
      else
        max
          ((h : ℤ) * a * (((a - 2) / (2 * k) : ℕ) + 1) + ((a : ℤ) - 1) * d - a)
          ((h : ℤ) * a * (((a - 3) / (2 * k) : ℕ) + 2) + ((a : ℤ) - 2) * d - a) := by
  have ha_ge : 3 ≤ a := by omega
  let S := AddSubmonoid.closure (insert a (Set.range
    (fun i : Fin (k + 1) ↦ h * a + d * (if i.1 = 0 then 1 else 2 * i.1))))
  let M₁ := h * a * ((a - 2) / (2 * k) + 1) + d * (a - 1)
  let M₂ := h * a * ((a - 3) / (2 * k) + 2) + d * (a - 2)
  have ha1_even : Even (a - 1) := by obtain ⟨m, rfl⟩ := ha_odd; exact ⟨m, by omega⟩
  have hap_top : S.aperyMin a (d * (a - 1)) = M₁ := by
    rw [aperyMin_evenPlusOneProgression had hk hka (by omega) (by omega),
      show a - 1 - 1 = a - 2 by omega]; simp [M₁, ha1_even]
  have ha3_eq : a - 3 = 2 * k * s + (t - 1) := by
    have := Nat.add_sub_assoc ht1 (2 * k * s); omega
  have hdiv_a3 : (a - 3) / (2 * k) = s := by
    rw [ha3_eq, Nat.mul_add_div (by omega) s (t - 1), Nat.div_eq_of_lt (by omega), add_zero]
  have hsup : (Finset.Ico 1 a).sup (fun r ↦ S.aperyMin a (d * r)) =
      if t = 1 then M₁ else max M₁ M₂ := by
    by_cases ht_eq : t = 1
    · simp only [ht_eq, ↓reduceIte]
      have hdiv_a2 : (a - 2) / (2 * k) = s := by
        rw [hst, ht_eq, Nat.mul_add_div (by omega) s 1, Nat.div_eq_of_lt (by omega), add_zero]
      refine le_antisymm (Finset.sup_le fun r hr ↦ ?_) ?_
      · rw [Finset.mem_Ico] at hr
        rw [aperyMin_evenPlusOneProgression had hk hka hr.1 hr.2]
        rcases eq_or_lt_of_le (show r ≤ a - 1 by omega) with rfl | hr_lt
        · rw [show a - 1 - 1 = a - 2 by omega]; simp [M₁, ha1_even]
        · rcases eq_or_lt_of_le (show r ≤ a - 2 by omega) with rfl | hr_lt2
          · have hmod_a2 : (a - 2) % (2 * k) = 1 := by
              rw [hst, ht_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            simp only [Or.inr hmod_a2, ↓reduceIte]
            dsimp only [M₁]
            refine mul_add_mul_le ?_ ?_
            · rw [show a - 2 - 1 = a - 3 by omega, hdiv_a3, hdiv_a2]
            · omega
          · rcases eq_or_lt_of_le (show r ≤ a - 3 by omega) with rfl | hr_lt3
            · have ha3_even : Even (a - 3) := by
                obtain ⟨m, rfl⟩ := ha_odd; exact ⟨m - 1, by omega⟩
              simp only [Or.inl ha3_even, ↓reduceIte]
              dsimp only [M₁]
              have hq : (a - 3 - 1) / (2 * k) ≤ (a - 2) / (2 * k) :=
                Nat.div_le_div_right (by omega)
              refine mul_add_mul_le (Nat.add_le_add_right hq 1) ?_
              omega
            · have hs_pos : 1 ≤ s := by
                by_contra! hs0; have : s = 0 := Nat.lt_one_iff.mp hs0; rw [this, ht_eq] at hst
                omega
              have hq_lt : (r - 1) / (2 * k) < s :=
                (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; omega)
              have hif : (if Even r ∨ r % (2 * k) = 1 then 1 else 2) ≤ 2 := by
                split_ifs <;> omega
              dsimp only [M₁]
              refine mul_add_mul_le ?_ ?_
              · rw [hdiv_a2]; omega
              · omega
      · rw [← hap_top]
        exact Finset.le_sup (f := fun r ↦ S.aperyMin a (d * r))
          (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    · simp only [ht_eq, ↓reduceIte]
      have ha2_odd : Odd (a - 2) := by obtain ⟨m, rfl⟩ := ha_odd; exact ⟨m - 1, by omega⟩
      have hcond_false : ¬ (Even (a - 2) ∨ (a - 2) % (2 * k) = 1) := by
        rw [not_or, Nat.not_even_iff_odd]
        refine ⟨ha2_odd, ?_⟩
        rw [hst, Nat.mul_add_mod]
        rcases lt_or_eq_of_le ht2 with ht_lt | ht_full
        · rw [Nat.mod_eq_of_lt ht_lt]; exact ht_eq
        · rw [ht_full, Nat.mod_self]; omega
      have ha2_pos : 1 ≤ a - 2 := by omega
      have hap_sec : S.aperyMin a (d * (a - 2)) = M₂ := by
        rw [aperyMin_evenPlusOneProgression had hk hka ha2_pos (by omega),
          show a - 2 - 1 = a - 3 by omega]; simp [M₂, hcond_false]
      refine le_antisymm (Finset.sup_le fun r hr ↦ ?_) (max_le ?_ ?_)
      · rw [Finset.mem_Ico] at hr
        rcases eq_or_lt_of_le (show r ≤ a - 1 by omega) with rfl | hr_lt
        · exact hap_top ▸ le_max_left M₁ M₂
        · refine le_trans ?_ (le_max_right M₁ M₂)
          rw [aperyMin_evenPlusOneProgression had hk hka hr.1 hr.2]
          have hq : (r - 1) / (2 * k) ≤ (a - 3) / (2 * k) := Nat.div_le_div_right (by omega)
          have hif : (if Even r ∨ r % (2 * k) = 1 then 1 else 2) ≤ 2 := by split_ifs <;> omega
          dsimp only [M₂]
          refine mul_add_mul_le (Nat.add_le_add hq hif) ?_
          omega
      · rw [← hap_top]
        exact Finset.le_sup (f := fun r ↦ S.aperyMin a (d * r))
          (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      · rw [← hap_sec]
        exact Finset.le_sup (f := fun r ↦ S.aperyMin a (d * r))
          (Finset.mem_Ico.mpr ⟨ha2_pos, by omega⟩)
  rw [numericalFrobenius_shift_eq_sup_Ico (by omega) had rfl, hsup]
  split_ifs
  · dsimp only [M₁]; push_cast [show 1 ≤ a by omega]; ring
  · rw [Nat.cast_max, max_sub_sub_right]
    dsimp only [M₁, M₂]
    push_cast [show 1 ≤ a by omega, show 2 ≤ a by omega]
    congr 1
    refine congrArg₂ max ?_ ?_ <;> ring

private lemma sum_range_evenPlusOne_weight_rat (k s t : ℕ) (hk : 1 ≤ k) (ht1 : 1 ≤ t)
    (ht2 : t ≤ 2 * k) :
    ∑ u ∈ Finset.range (2 * k * s + t),
        ((if Even (u + 1) ∨ (u + 1) % (2 * k) = 1 then 1 else 2 : ℕ) : ℚ) =
      ((2 * k : ℚ) + k - 1) * s + (t + (((t + 1) / 2 : ℕ) : ℚ) - 1) := by
  rw [sum_range_mul_add]
  have hterm : ∀ q j : ℕ, j < 2 * k →
      ((if Even (2 * k * q + j + 1) ∨ (2 * k * q + j + 1) % (2 * k) = 1 then 1 else 2 : ℕ) : ℚ) =
        if Odd j ∨ j = 0 then 1 else 2 := fun q j hj ↦ by
    simp only [evenPlusOne_mod_cond_iff hk hj]; split_ifs <;> norm_num
  have hsum_even : ∀ n : ℕ, 1 ≤ n →
      ∑ m ∈ Finset.range n, (if Odd (2 * m) ∨ 2 * m = 0 then (1 : ℚ) else 2) = 2 * n - 1 := by
    intro n hn
    rw [← Nat.sub_add_cancel hn, Finset.sum_range_succ']
    simp only [mul_zero, or_true, ↓reduceIte]
    have h2 : ∀ m ∈ Finset.range (n - 1),
        (if Odd (2 * (m + 1)) ∨ 2 * (m + 1) = 0 then (1 : ℚ) else 2) = 2 := fun m _ ↦ by
      simp [Nat.not_odd_iff_even.mpr (even_two_mul (m + 1))]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_sub hn, Nat.cast_one]
    push_cast [hn]
    ring
  have hsum_odd : ∀ n : ℕ,
      ∑ m ∈ Finset.range n, (if Odd (2 * m + 1) ∨ 2 * m + 1 = 0 then (1 : ℚ) else 2) = n := by
    intro n
    have h1 : ∀ m ∈ Finset.range n,
        (if Odd (2 * m + 1) ∨ 2 * m + 1 = 0 then (1 : ℚ) else 2) = 1 := fun m _ ↦ by
      simp [show Odd (2 * m + 1) from ⟨m, rfl⟩]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hblock : ∀ q ∈ Finset.range s,
      ∑ j ∈ Finset.range (2 * k),
        ((if Even (2 * k * q + j + 1) ∨ (2 * k * q + j + 1) % (2 * k) = 1
          then 1 else 2 : ℕ) : ℚ) =
      2 * k + k - 1 := fun q _ ↦ by
    rw [Finset.sum_congr rfl fun j hj ↦ hterm q j (Finset.mem_range.mp hj),
      sum_range_two_mul, hsum_even k hk, hsum_odd]
    ring
  have htail :
      ∑ j ∈ Finset.range t,
        ((if Even (2 * k * s + j + 1) ∨ (2 * k * s + j + 1) % (2 * k) = 1
          then 1 else 2 : ℕ) : ℚ) =
      t + (((t + 1) / 2 : ℕ) : ℚ) - 1 := by
    rw [Finset.sum_congr rfl fun j hj ↦
      hterm s j ((Finset.mem_range.mp hj).trans_le ht2)]
    rcases Nat.even_or_odd t with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [← two_mul, sum_range_two_mul, hsum_even p (by omega), hsum_odd,
        show (2 * p + 1) / 2 = p by omega]
      push_cast; ring
    · rw [sum_range_two_mul_add_one, hsum_even (p + 1) (by omega), hsum_odd,
        show (2 * p + 1 + 1) / 2 = p + 1 by omega]
      push_cast; ring
  rw [Finset.sum_congr rfl hblock, htail, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Sylvester number (genus) of the even-plus-one progression
`A = (a, ha + d, ha + 2d, ha + 4d, ..., ha + 2kd)` where `s = (a - 2) / (2 * k)` and
`t = a - 1 - 2 * k * s`:
`n(A) = h * (s ^ 2 * k + s * t - s - 1) + (a - 1) * (h + d / 2 - 1 / 2) + h * ⌈t / 2⌉`. -/
theorem numericalGenus_evenPlusOneProgression {k a h d s t : ℕ}
    (had : a.Coprime d) (hk : 1 ≤ k) (hka : 2 * k ≤ a - 1)
    (hs : s = (a - 2) / (2 * k)) (ht : t = a - 1 - 2 * k * s) :
    ((AddSubmonoid.closure (insert a (Set.range (fun i : Fin (k + 1) ↦
        h * a + d * (if i.1 = 0 then 1 else 2 * i.1))))).numericalGenus : ℚ) =
      (h : ℚ) * ((s : ℚ) ^ 2 * k + s * t - s - 1) +
        ((a : ℚ) - 1) * (h + (d : ℚ) / 2 - 1 / 2) + (h : ℚ) * (⌈(t : ℚ) / 2⌉ : ℚ) := by
  have ha1 : 1 ≤ a := by omega
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha2_div : 2 * k * s ≤ a - 2 := by
    rw [hs, mul_comm]; exact Nat.div_mul_le_self (a - 2) (2 * k)
  have ht_ge1 : 1 ≤ t := by omega
  have ht_le2k : t ≤ 2 * k := by
    have hlt := Nat.lt_div_mul_add (a := a - 2) (b := 2 * k) (by omega)
    rw [← hs, mul_comm s (2 * k)] at hlt
    omega
  have hst : a - 1 = 2 * k * s + t := by omega
  have hceil_t : (⌈(t : ℚ) / 2⌉ : ℚ) = (((t + 1) / 2 : ℕ) : ℚ) := by
    have hcz : ⌈(t : ℚ) / 2⌉ = (((t + 1) / 2 : ℕ) : ℤ) := by
      rw [Int.ceil_eq_iff]
      rcases Nat.even_or_odd t with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · rw [← two_mul, show (2 * p + 1) / 2 = p by omega]; push_cast; constructor <;> linarith
      · rw [show 2 * p + 1 + 1 = 2 * (p + 1) by omega, Nat.mul_div_right _ (by omega)]
        push_cast; constructor <;> linarith
    rw [hcz, Int.cast_natCast]
  rw [numericalGenus_shift_eq_sum_Ico (by omega) had rfl, hceil_t]
  have hcongr : ∑ r ∈ Finset.Ico 1 a,
      ((AddSubmonoid.closure (insert a (Set.range
          (fun i : Fin (k + 1) ↦ h * a + d * (if i.1 = 0 then 1 else 2 * i.1))))).aperyMin
        a (d * r) : ℚ) =
      (h : ℚ) * a *
          ((∑ u ∈ Finset.range (2 * k * s + t), ((u / (2 * k) : ℕ) : ℚ)) +
            ∑ u ∈ Finset.range (2 * k * s + t),
              ((if Even (u + 1) ∨ (u + 1) % (2 * k) = 1 then 1 else 2 : ℕ) : ℚ)) +
        (d : ℚ) * ∑ r ∈ Finset.Ico 1 a, (r : ℚ) := by
    have h1 : ∑ r ∈ Finset.Ico 1 a,
        ((AddSubmonoid.closure (insert a (Set.range
          (fun i : Fin (k + 1) ↦ h * a + d * (if i.1 = 0 then 1 else 2 * i.1))))).aperyMin
            a (d * r) : ℚ) =
        (h : ℚ) * a * ∑ r ∈ Finset.Ico 1 a,
          (((r - 1) / (2 * k) : ℕ) +
            ((if Even r ∨ r % (2 * k) = 1 then 1 else 2 : ℕ) : ℚ)) +
          (d : ℚ) * ∑ r ∈ Finset.Ico 1 a, (r : ℚ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      rw [aperyMin_evenPlusOneProgression had hk hka hr.1 hr.2]; push_cast; ring
    rw [h1, sum_Ico_one_eq_sum_range a, hst, Finset.sum_add_distrib]; simp
  rw [hcongr, sum_range_div_rat (2 * k) s t (by omega) ht_le2k,
    sum_range_evenPlusOne_weight_rat k s t hk ht_ge1 ht_le2k, sum_Ico_id_rat a ha1]
  have ha_q : (a : ℚ) = 2 * k * s + t + 1 := by
    have := congrArg (Nat.cast : ℕ → ℚ) hst; push_cast [ha1] at this; linarith
  field_simp [ha0]; push_cast; rw [ha_q]; ring

/-- Rational-function Apéry polynomial formula in `RatFunc K` for the even-plus-one progression
`A = (a, ha + d, ha + 2d, ha + 4d, ..., ha + 2kd)` when `a - 1 = 2 * k * s + t` with
`1 ≤ t ≤ 2 * k`, valid over any field `K` and for all `h` and coprime `a, d` without requiring
`d > h`. -/
theorem aperyPolynomial_evenPlusOneProgression {K : Type*} [Field K] {k a h d s t : ℕ}
    (had : a.Coprime d) (hk : 1 ≤ k) (hka : 2 * k ≤ a - 1)
    (hst : a - 1 = 2 * k * s + t) (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * k) :
    algebraMap K[X] (RatFunc K) ((AddSubmonoid.closure (insert a (Set.range
        (fun i : Fin (k + 1) ↦ h * a + d * (if i.1 = 0 then 1 else 2 * i.1))))).aperyPolynomial
        K a) =
      1 +
        (RatFunc.X : RatFunc K) ^ (h * a + d) *
            (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * k * d) * (s + 1))) /
          (1 - (RatFunc.X : RatFunc K) ^ (h * a + 2 * k * d)) +
        (RatFunc.X : RatFunc K) ^ (h * a + 2 * d) *
            (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * k * d) * s)) *
            (1 - (RatFunc.X : RatFunc K) ^ (2 * d * k)) /
          ((1 - (RatFunc.X : RatFunc K) ^ (h * a + 2 * k * d)) *
            (1 - (RatFunc.X : RatFunc K) ^ (2 * d))) +
        (RatFunc.X : RatFunc K) ^ (2 * h * a + 3 * d) *
            (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * k * d) * s)) *
            (1 - (RatFunc.X : RatFunc K) ^ (2 * d * (k - 1))) /
          ((1 - (RatFunc.X : RatFunc K) ^ (h * a + 2 * k * d)) *
            (1 - (RatFunc.X : RatFunc K) ^ (2 * d))) +
        if Odd t then
          (RatFunc.X : RatFunc K) ^ (h * a * (s + 1) + d * (2 * k * s + 2)) *
              (1 - (RatFunc.X : RatFunc K) ^ (d * (t - 1))) /
            (1 - (RatFunc.X : RatFunc K) ^ (2 * d)) +
          (RatFunc.X : RatFunc K) ^ (h * a * (s + 2) + d * (2 * k * s + 3)) *
              (1 - (RatFunc.X : RatFunc K) ^ (d * (t - 1))) /
            (1 - (RatFunc.X : RatFunc K) ^ (2 * d))
        else
          (RatFunc.X : RatFunc K) ^ (h * a * (s + 1) + d * (2 * k * s + 2)) *
              (1 - (RatFunc.X : RatFunc K) ^ (d * t)) /
            (1 - (RatFunc.X : RatFunc K) ^ (2 * d)) +
          (RatFunc.X : RatFunc K) ^ (h * a * (s + 2) + d * (2 * k * s + 3)) *
              (1 - (RatFunc.X : RatFunc K) ^ (d * (t - 2))) /
            (1 - (RatFunc.X : RatFunc K) ^ (2 * d)) := by
  have hd_pos : 0 < d := coprime_pos_of_two_le (by omega) had
  have hp_ne : (1 - (RatFunc.X : RatFunc K) ^ (h * a + 2 * k * d)) ≠ 0 :=
    one_sub_ratFunc_X_pow_ne_zero (by positivity)
  have he_ne : (1 - (RatFunc.X : RatFunc K) ^ (2 * d)) ≠ 0 :=
    one_sub_ratFunc_X_pow_ne_zero (by positivity)
  rw [aperyPolynomial_ratFunc_eq_one_add_sum_Ico had (by omega) rfl, sum_Ico_one_eq_sum_range a]
  have hcongr : ∑ u ∈ Finset.range (a - 1), (RatFunc.X : RatFunc K) ^
      ((AddSubmonoid.closure (insert a (Set.range
          (fun i : Fin (k + 1) ↦ h * a + d * (if i.1 = 0 then 1 else 2 * i.1))))).aperyMin
        a (d * (u + 1))) =
      ∑ u ∈ Finset.range (2 * k * s + t), (RatFunc.X : RatFunc K) ^
        (h * a * (u / (2 * k) + if Even (u + 1) ∨ (u + 1) % (2 * k) = 1 then 1 else 2) +
          d * (u + 1)) := by
    rw [← hst]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [aperyMin_evenPlusOneProgression had hk hka (by omega)
      (by rw [Finset.mem_range] at hu; omega)]; simp
  rw [hcongr, sum_range_mul_add]
  let F : ℕ → ℕ → RatFunc K := fun q j ↦
    (RatFunc.X : RatFunc K) ^
      (h * a * ((2 * k * q + j) / (2 * k) +
        if Even (2 * k * q + j + 1) ∨ (2 * k * q + j + 1) % (2 * k) = 1 then 1 else 2) +
        d * (2 * k * q + j + 1))
  have hF0 : ∀ q : ℕ, F q 0 =
      (RatFunc.X : RatFunc K) ^ (h * a + d + (h * a + 2 * k * d) * q) := fun q ↦ by
    simp only [F, add_zero, mul_comm (2 * k) q, Nat.mul_div_left _ (by positivity : 0 < 2 * k)]
    have hmod : (q * (2 * k) + 1) % (2 * k) = 1 := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : 1 < 2 * k)]
    simp [hmod]; ring_nf
  have hF_succ : ∀ q j : ℕ, j < 2 * k - 1 →
      F q (j + 1) = (RatFunc.X : RatFunc K) ^
        ((if Even j then h * a * (q + 1) + d * (2 * k * q + 2)
          else h * a * (q + 2) + d * (2 * k * q + 2)) + d * j) := fun q j hj ↦ by
    simp only [F]
    rw [Nat.mul_add_div (by omega) q (j + 1), Nat.div_eq_of_lt (by omega : j + 1 < 2 * k),
      add_zero]
    have h2 : 2 * k * q + (j + 1) + 1 = 2 * k * q + j + 2 := by omega
    have hev : Even (2 * k * q + j + 2) ↔ Even j := by
      have hsum : 2 * k * q + j + 2 = 2 * (k * q + 1) + j := by ring
      rw [hsum, Nat.even_add, iff_true_intro (even_iff_two_dvd.mpr ⟨k * q + 1, rfl⟩), true_iff]
    have hmod_ne : (2 * k * q + j + 2) % (2 * k) ≠ 1 := by
      rcases lt_or_eq_of_le (show j + 2 ≤ 2 * k by omega) with hlt | heq
      · rw [show 2 * k * q + j + 2 = 2 * k * q + (j + 2) by ring, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hlt]
        omega
      · rw [show 2 * k * q + j + 2 = 2 * k * q + (j + 2) by ring, heq,
          ← Nat.mul_succ, Nat.mul_mod_right]; omega
    rw [h2]
    simp only [hev, hmod_ne, or_false]
    split_ifs <;> ring_nf
  have hsplit : ∀ q ∈ Finset.range s,
      ∑ j ∈ Finset.range (2 * k), F q j =
        F q 0 +
          ((RatFunc.X : RatFunc K) ^ (h * a + 2 * d + (h * a + 2 * k * d) * q) *
              (1 - (RatFunc.X : RatFunc K) ^ (2 * d * k)) /
            (1 - (RatFunc.X : RatFunc K) ^ (2 * d)) +
          (RatFunc.X : RatFunc K) ^ (2 * h * a + 3 * d + (h * a + 2 * k * d) * q) *
              (1 - (RatFunc.X : RatFunc K) ^ (2 * d * (k - 1))) /
            (1 - (RatFunc.X : RatFunc K) ^ (2 * d))) := fun q _ ↦ by
    conv_lhs => arg 1; rw [show 2 * k = (2 * (k - 1) + 1) + 1 by omega]
    rw [Finset.sum_range_succ', add_comm _ (F q 0),
      Finset.sum_congr rfl fun j hj ↦ hF_succ q j (by rw [Finset.mem_range] at hj; omega),
      sum_range_ratFunc_two_mul_add_one_ite _ _ d (k - 1) he_ne, show k - 1 + 1 = k by omega]
    ring_nf
  have hF0_sum : (∑ q ∈ Finset.range s, F q 0) + F s 0 =
      (RatFunc.X : RatFunc K) ^ (h * a + d) *
          (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * k * d) * (s + 1))) /
        (1 - (RatFunc.X : RatFunc K) ^ (h * a + 2 * k * d)) := by
    rw [← Finset.sum_range_succ (fun q ↦ F q 0) s]
    simp_rw [hF0]
    exact sum_range_ratFunc_geom (h * a + d) (h * a + 2 * k * d) (s + 1) hp_ne
  change 1 + ((∑ q ∈ Finset.range s, ∑ j ∈ Finset.range (2 * k), F q j) +
      ∑ j ∈ Finset.range t, F s j) = _
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_range_ratFunc_block_geom _ _ _ _ _ hp_ne,
    sum_range_ratFunc_block_geom _ _ _ _ _ hp_ne]
  conv_lhs => arg 2; arg 2; arg 1; rw [← Nat.sub_add_cancel ht1]
  rw [Finset.sum_range_succ', add_comm _ (F s 0),
    Finset.sum_congr rfl fun j hj ↦ hF_succ s j (by rw [Finset.mem_range] at hj; omega)]
  rcases Nat.even_or_odd t with ht_even | ht_odd
  · simp only [Nat.not_odd_iff_even.mpr ht_even, ↓reduceIte]
    obtain ⟨p, rfl⟩ := ht_even
    have hp1 : 1 ≤ p := by omega
    rw [show p + p - 1 = 2 * (p - 1) + 1 by omega,
      sum_range_ratFunc_two_mul_add_one_ite _ _ d (p - 1) he_ne,
      show p - 1 + 1 = p by omega, show 2 * d * p = d * (p + p) by ring,
      show 2 * d * (p - 1) = d * (p + p - 2) by rw [show p + p - 2 = 2 * (p - 1) by omega]; ring]
    linear_combination hF0_sum
  · simp only [ht_odd, ↓reduceIte]
    obtain ⟨p, rfl⟩ := ht_odd
    rw [show 2 * p + 1 - 1 = 2 * p by omega, sum_range_ratFunc_two_mul_ite _ _ d p he_ne,
      show d * (2 * p) = 2 * d * p by ring]
    linear_combination hF0_sum

end EvenPlusOneProgression

section Witnesses

private lemma range_odd_seven_eq :
    insert (7 : ℕ) (Set.range (fun i : Fin 3 ↦ 1 * 7 + 1 * (2 * i.1 + 1))) =
      ({7, 8, 10, 12} : Set ℕ) := by
  ext n
  simp only [Set.mem_insert_iff, Set.mem_range, Set.mem_singleton_iff,
    Fin.exists_fin_succ, Fin.isValue, Fin.val_zero, Fin.val_succ, IsEmpty.exists_iff, or_false]
  omega

private lemma range_evenPlusOne_six_eq :
    insert (6 : ℕ) (Set.range
      (fun i : Fin 3 ↦ 1 * 6 + 1 * (if i.1 = 0 then 1 else 2 * i.1))) =
      ({6, 7, 8, 10} : Set ℕ) := by
  ext n
  simp only [Set.mem_insert_iff, Set.mem_range, Set.mem_singleton_iff,
    Fin.exists_fin_succ, Fin.isValue, Fin.val_zero, Fin.val_succ, IsEmpty.exists_iff, or_false]
  norm_num; omega

/-- Concrete positive witness for the odd progression `A = (7, 8, 10, 12)` (`k = 2, a = 7, h = 1,
d = 1, s = 1, t = 1` odd): Frobenius number `13`, genus `9`, and Apéry polynomial
`1 + X^8 + X^10 + X^12 + X^16 + X^18 + X^20` in `RatFunc ℚ`, together with the parity witness
`Papers.arxiv_2303_07149.optRepCount ![1, 3] 4 = 2` (`t = 1` odd rather than `Even 4`). -/
theorem oddProgression_odd_witness :
    (AddSubmonoid.closure ({7, 8, 10, 12} : Set ℕ)).numericalFrobenius = 13 ∧
      (AddSubmonoid.closure ({7, 8, 10, 12} : Set ℕ)).numericalGenus = 9 ∧
      algebraMap ℚ[X] (RatFunc ℚ) ((AddSubmonoid.closure ({7, 8, 10,
        12} : Set ℕ)).aperyPolynomial ℚ 7) =
        1 + (RatFunc.X : RatFunc ℚ) ^ 8 + (RatFunc.X : RatFunc ℚ) ^ 10 +
          (RatFunc.X : RatFunc ℚ) ^ 12 + (RatFunc.X : RatFunc ℚ) ^ 16 +
          (RatFunc.X : RatFunc ℚ) ^ 18 + (RatFunc.X : RatFunc ℚ) ^ 20 ∧
      optRepCount (fun i : Fin 2 ↦ 2 * i.1 + 1) 4 = 2 := by
  have hf := numericalFrobenius_oddProgression_odd (k := 2) (a := 7) (h := 1) (d := 1)
    (s := 1) (t := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨0, rfl⟩
  have hg := numericalGenus_oddProgression (k := 2) (a := 7) (h := 1) (d := 1) (s := 1) (t := 1)
    (by decide) (by decide) (by decide) (by decide)
  have hp := aperyPolynomial_oddProgression (K := ℚ) (k := 2) (a := 7) (h := 1) (d := 1)
    (s := 1) (t := 1) (by decide) (by decide) (by decide) (by decide)
  rw [range_odd_seven_eq] at hf hg hp
  norm_num at hf hg
  refine ⟨hf, by exact_mod_cast hg, ?_, ?_⟩
  · rw [hp]
    simp only [show Odd (1 : ℕ) from ⟨0, rfl⟩, ↓reduceIte]
    have h12 : (1 - (RatFunc.X : RatFunc ℚ) ^ 12) ≠ 0 := one_sub_ratFunc_X_pow_ne_zero (by decide)
    have h2 : (1 - (RatFunc.X : RatFunc ℚ) ^ 2) ≠ 0 := one_sub_ratFunc_X_pow_ne_zero (by decide)
    norm_num; field_simp [h12, h2]; ring
  · rw [optRepCount_oddProgression (k := 1) (M := 4) (by decide)]; decide

/-- Concrete positive witness for the even-plus-one progression `A = (6, 7, 8, 10)` (`k = 2,
a = 6, h = 1, d = 1, s = 1, t = 1` with `Even a` and `t = 1`): Frobenius number `11`, genus `7`,
and Apéry polynomial `1 + X^7 + X^8 + X^10 + X^15 + X^17` in `RatFunc ℚ`. -/
theorem evenPlusOneProgression_even_witness :
    (AddSubmonoid.closure ({6, 7, 8, 10} : Set ℕ)).numericalFrobenius = 11 ∧
      (AddSubmonoid.closure ({6, 7, 8, 10} : Set ℕ)).numericalGenus = 7 ∧
      algebraMap ℚ[X] (RatFunc ℚ) ((AddSubmonoid.closure ({6, 7, 8,
        10} : Set ℕ)).aperyPolynomial ℚ 6) =
        1 + (RatFunc.X : RatFunc ℚ) ^ 7 + (RatFunc.X : RatFunc ℚ) ^ 8 +
          (RatFunc.X : RatFunc ℚ) ^ 10 + (RatFunc.X : RatFunc ℚ) ^ 15 +
          (RatFunc.X : RatFunc ℚ) ^ 17 := by
  have hf := numericalFrobenius_evenPlusOneProgression_even (k := 2) (a := 6) (h := 1) (d := 1)
    (s := 1) (t := 1) (by decide) (by decide) (by decide) ⟨3, rfl⟩ (by decide) (by decide)
    (by decide)
  have hg := numericalGenus_evenPlusOneProgression (k := 2) (a := 6) (h := 1) (d := 1)
    (s := 1) (t := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hp := aperyPolynomial_evenPlusOneProgression (K := ℚ) (k := 2) (a := 6) (h := 1) (d := 1)
    (s := 1) (t := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [range_evenPlusOne_six_eq] at hf hg hp
  norm_num at hf hg
  refine ⟨hf, by exact_mod_cast hg, ?_⟩
  rw [hp]
  simp only [show Odd (1 : ℕ) from ⟨0, rfl⟩, ↓reduceIte]
  have h10 : (1 - (RatFunc.X : RatFunc ℚ) ^ 10) ≠ 0 := one_sub_ratFunc_X_pow_ne_zero (by decide)
  have h2 : (1 - (RatFunc.X : RatFunc ℚ) ^ 2) ≠ 0 := one_sub_ratFunc_X_pow_ne_zero (by decide)
  norm_num; field_simp [h10, h2]; ring

private lemma range_odd_six_eq :
    insert (6 : ℕ) (Set.range (fun i : Fin 2 ↦ 1 * 6 + 1 * (2 * i.1 + 1))) =
      ({6, 7, 9} : Set ℕ) := by
  ext n
  simp only [Set.mem_insert_iff, Set.mem_range, Set.mem_singleton_iff,
    Fin.exists_fin_succ, Fin.isValue, Fin.val_zero, Fin.val_succ, IsEmpty.exists_iff, or_false]
  omega

private lemma range_evenPlusOne_five_eq :
    insert (5 : ℕ) (Set.range
      (fun i : Fin 3 ↦ 1 * 5 + 1 * (if i.1 = 0 then 1 else 2 * i.1))) =
      ({5, 6, 7, 9} : Set ℕ) := by
  ext n
  simp only [Set.mem_insert_iff, Set.mem_range, Set.mem_singleton_iff,
    Fin.exists_fin_succ, Fin.isValue, Fin.val_zero, Fin.val_succ, IsEmpty.exists_iff, or_false]
  norm_num; omega

/-- Concrete positive witness for the even-`t` odd-progression branch `A = (6, 7, 9)` (`k = 1,
a = 6, h = 1, d = 1, s = 1, t = 2` even): Frobenius number `17`, genus `9`, and Apéry
polynomial `1 + X^7 + X^9 + X^14 + X^16 + X^23` in `RatFunc ℚ`. -/
theorem oddProgression_even_witness :
    (AddSubmonoid.closure ({6, 7, 9} : Set ℕ)).numericalFrobenius = 17 ∧
      (AddSubmonoid.closure ({6, 7, 9} : Set ℕ)).numericalGenus = 9 ∧
      algebraMap ℚ[X] (RatFunc ℚ) ((AddSubmonoid.closure ({6, 7, 9} : Set ℕ)).aperyPolynomial ℚ 6) =
        1 + (RatFunc.X : RatFunc ℚ) ^ 7 + (RatFunc.X : RatFunc ℚ) ^ 9 +
          (RatFunc.X : RatFunc ℚ) ^ 14 + (RatFunc.X : RatFunc ℚ) ^ 16 +
          (RatFunc.X : RatFunc ℚ) ^ 23 := by
  have hf := numericalFrobenius_oddProgression_even (k := 1) (a := 6) (h := 1) (d := 1)
    (s := 1) (t := 2) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨1, rfl⟩
  have hg := numericalGenus_oddProgression (k := 1) (a := 6) (h := 1) (d := 1) (s := 1) (t := 2)
    (by decide) (by decide) (by decide) (by decide)
  have hp := aperyPolynomial_oddProgression (K := ℚ) (k := 1) (a := 6) (h := 1) (d := 1)
    (s := 1) (t := 2) (by decide) (by decide) (by decide) (by decide)
  rw [range_odd_six_eq] at hf hg hp
  norm_num at hf hg
  refine ⟨hf, by exact_mod_cast hg, ?_⟩
  rw [hp]
  simp only [Nat.not_odd_iff_even.mpr ⟨1, rfl⟩, ↓reduceIte]
  have h9 : (1 - (RatFunc.X : RatFunc ℚ) ^ 9) ≠ 0 := one_sub_ratFunc_X_pow_ne_zero (by decide)
  have h2 : (1 - (RatFunc.X : RatFunc ℚ) ^ 2) ≠ 0 := one_sub_ratFunc_X_pow_ne_zero (by decide)
  norm_num; field_simp [h9, h2]; ring

/-- Concrete positive witness for the odd-`a`, `t ≠ 1` even-plus-one branch `A = (5, 6, 7, 9)`
(`k = 2, a = 5, h = 1, d = 1`): Frobenius number `8`, genus `5`, and Apéry polynomial
`1 + X^6 + X^7 + X^9 + X^13` in `RatFunc ℚ`. -/
theorem evenPlusOneProgression_odd_witness :
    (AddSubmonoid.closure ({5, 6, 7, 9} : Set ℕ)).numericalFrobenius = 8 ∧
      (AddSubmonoid.closure ({5, 6, 7, 9} : Set ℕ)).numericalGenus = 5 ∧
      algebraMap ℚ[X] (RatFunc ℚ) ((AddSubmonoid.closure ({5, 6, 7,
        9} : Set ℕ)).aperyPolynomial ℚ 5) =
        1 + (RatFunc.X : RatFunc ℚ) ^ 6 + (RatFunc.X : RatFunc ℚ) ^ 7 +
          (RatFunc.X : RatFunc ℚ) ^ 9 + (RatFunc.X : RatFunc ℚ) ^ 13 := by
  have hf := numericalFrobenius_evenPlusOneProgression_odd (k := 2) (a := 5) (h := 1) (d := 1)
    (s := 0) (t := 3) (by decide) (by decide) (by decide) ⟨2, rfl⟩ (by decide) (by decide)
    (by decide)
  have hg := numericalGenus_evenPlusOneProgression (k := 2) (a := 5) (h := 1) (d := 1)
    (s := 0) (t := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hp := aperyPolynomial_evenPlusOneProgression (K := ℚ) (k := 2) (a := 5) (h := 1) (d := 1)
    (s := 0) (t := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [range_evenPlusOne_five_eq] at hf hg hp
  norm_num at hf hg
  refine ⟨hf, by exact_mod_cast hg, ?_⟩
  rw [hp]
  simp only [Nat.not_odd_iff_even.mpr ⟨2, rfl⟩, ↓reduceIte]
  have h9 : (1 - (RatFunc.X : RatFunc ℚ) ^ 9) ≠ 0 := one_sub_ratFunc_X_pow_ne_zero (by decide)
  have h2 : (1 - (RatFunc.X : RatFunc ℚ) ^ 2) ≠ 0 := one_sub_ratFunc_X_pow_ne_zero (by decide)
  norm_num; field_simp [h9, h2]; ring

end Witnesses

end Papers.arxiv_2303_07149
