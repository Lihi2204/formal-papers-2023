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
# Frobenius Invariants and Apéry Polynomials for Short Three-Variable-Shift Families
Formalization of Sections 3.2, 3.3, and the corresponding Appendix propositions of
Feihu Liu and Guoce Xin, *A Combinatorial Approach to Frobenius Numbers of Some Special Sequences*
(`arXiv:2303.07149v1`), building on `Papers.arxiv_2303_07149.Reduction`.
## Main declarations
- `Papers.arxiv_2303_07149.optRepCount_one_two_j`: `M / j + (M % j + 1) / 2` for `2 ≤ j`.
- `Papers.arxiv_2303_07149.aperyMin_closure_one_two_j`,
  `Papers.arxiv_2303_07149.numericalFrobenius_closure_one_two_j_eq_{max,ite}`,
  `Papers.arxiv_2303_07149.numericalGenus_closure_one_two_j_of_*`: repaired invariants for
  `A = (a, ha + d, ha + 2d, ha + jd)`.
- `Papers.arxiv_2303_07149.numericalFrobenius_closure_one_two_{four,five,six}`:
  Dulmage–Mendelsohn formulas.
- `Papers.arxiv_2303_07149.aperyPolynomial_closure_one_two_j_of_*`: repaired four-case `RatFunc K`
  identities.
- `Papers.arxiv_2303_07149.optRepCount_one_a_succ`,
  `Papers.arxiv_2303_07149.aperyMin_closure_sq_shift`,
  `Papers.arxiv_2303_07149.numericalFrobenius_closure_sq_shift`,
  `Papers.arxiv_2303_07149.numericalGenus_closure_sq_shift`,
  `Papers.arxiv_2303_07149.gapPowerSum_one_closure_sq_shift`,
  `Papers.arxiv_2303_07149.aperyPolynomial_closure_sq_shift_{eq_sum,ratFunc}`: complete invariant
  package and `RatFunc K` identity for `A = (a^2, ha^2 + d, ha^2 + ad, ha^2 + (a + 1)d)`.
- `Papers.arxiv_2303_07149.one_two_j_witness`, `Papers.arxiv_2303_07149.sq_shift_witness`,
  `Papers.arxiv_2303_07149.one_two_j_threshold_sharpness_witness`: concrete verification
  witnesses.
## Source correspondence
Source: `main.tex` (Sections 3.2–3.3, lines 443–700; Appendix,
lines 1482–1516, 1527–1537). Section 3.2 maps to `Papers.arxiv_2303_07149.optRepCount_one_two_j`,
repaired `\label{012j}`, and Appendix `\label{aha12jdd}`. Section 3.3 maps to
`\label{1aa1}`, the unlabelled theorem (`closure_sq_shift` invariants), and Appendix Prop 4.
Generality: `Papers.arxiv_2303_07149.aperyMin_closure_one_two_j`,
`Papers.arxiv_2303_07149.numericalFrobenius_closure_one_two_j_eq_max`,
`Papers.arxiv_2303_07149.numericalGenus_closure_one_two_j_of_*`, and
`Papers.arxiv_2303_07149.aperyPolynomial_closure_one_two_j_of_*` hold without `d ≤ h`;
`Papers.arxiv_2303_07149.optRepCount_one_a_succ` holds for all `M : ℕ`; Section 3.3 / Appendix
Prop 4 hold for all `h : ℕ` under `1 < a` and `a.Coprime d`.
## Formalization notes
- On `\label{012j}` and `\label{aha12jdd}`, `k + 1 - ⌈t / 2⌉ ≥ 0` is replaced by
  `h * k + d - h * ⌈t / 2⌉ ≥ 0` (`(t + 1) / 2` in `ℤ`), with standing `a.Coprime d`. In Case 2 of
  `\label{012j}`, `⌈(r₁ - t)/2⌉ - ⌈r₁/2⌉ ≥ 1 - ⌈t/2⌉` fails at `r₁ = t ≥ 1` and `ad` was factored
  out instead of `a`; for `a = 4, j = 7, h = 2, d = 1` (`k = 1, t = 3`), `k + 1 - ⌈t/2⌉ = 0 ≥ 0`
  holds while `h * k + d - h * ⌈t/2⌉ = -1 < 0` and `\label{012j}`, `\label{aha12jdd}` fail.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2303_07149

open AddSubmonoid

section CommonHelpers

private lemma pos_of_two_le_coprime {a d : ℕ} (ha : 2 ≤ a) (had : a.Coprime d) : 0 < d := by
  by_contra! hd0; obtain rfl : d = 0 := Nat.eq_zero_of_le_zero hd0; simp at had; omega

private lemma setGcd_eq_one_of_mem {s : Set ℕ} {a h d : ℕ} (ha : a ∈ s) (hd : h * a + d ∈ s)
    (had : a.Coprime d) : Nat.setGcd s = 1 := by
  have hga := Nat.setGcd_dvd_of_mem ha
  have hgd := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hga h)).mpr (Nat.setGcd_dvd_of_mem hd)
  exact Nat.dvd_one.mp (had.gcd_eq_one ▸ Nat.dvd_gcd hga hgd)

private lemma closure_three_shift_eq (a h d b₁ b₂ b₃ : ℕ) :
    AddSubmonoid.closure ({a, h * a + b₁ * d, h * a + b₂ * d, h * a + b₃ * d} : Set ℕ) =
      AddSubmonoid.closure (insert a (Set.range (fun i : Fin 3 ↦ h * a +
        d * ![b₁, b₂, b₃] i))) := by
  congr 1; ext n; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl | rfl)
    exacts [Or.inl rfl, Or.inr ⟨0, by simp [mul_comm]⟩, Or.inr ⟨1, by simp [mul_comm]⟩,
      Or.inr ⟨2, by simp [mul_comm]⟩]
  · rintro (rfl | ⟨i, rfl⟩)
    · exact Or.inl rfl
    · fin_cases i <;> [exact Or.inr (Or.inl (by simp [mul_comm]));
        exact Or.inr (Or.inr (Or.inl (by simp [mul_comm])));
        exact Or.inr (Or.inr (Or.inr (by simp [mul_comm])))]

private lemma int_ceil_nat_div_two (n : ℕ) : ⌈(n : ℚ) / 2⌉ = (((n + 1) / 2 : ℕ) : ℤ) := by
  rw [Int.ceil_eq_iff]
  have h1q : (2 : ℚ) * (((n + 1) / 2 : ℕ) : ℤ) < (n : ℚ) + 2 :=
    by exact_mod_cast (by omega : 2 * ((n + 1) / 2) < n + 2)
  have h2q : (n : ℚ) ≤ (2 : ℚ) * (((n + 1) / 2 : ℕ) : ℤ) :=
    by exact_mod_cast (by omega : n ≤ 2 * ((n + 1) / 2))
  constructor <;> linarith

private lemma int_floor_nat_div {a b : ℕ} (hb : 0 < b) : ⌊(a : ℚ) / b⌋ = ((a / b : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]
  have hb_q : (0 : ℚ) < b := (by exact_mod_cast hb); have hdiv : (a / b) * b + a % b = a := by
    rw [mul_comm, Nat.div_add_mod]
  have hmod : a % b < b := Nat.mod_lt a hb
  exact ⟨(le_div_iff₀ hb_q).mpr (by exact_mod_cast (by omega : (a / b) * b ≤ a)),
    (div_lt_iff₀ hb_q).mpr (by exact_mod_cast (by nlinarith : a < (a / b + 1) * b))⟩

private lemma sum_range_mul_eq {M : Type*} [AddCommMonoid M] (m j : ℕ) (f : ℕ → M) :
    ∑ r ∈ Finset.range (m * j), f r =
      ∑ s ∈ Finset.range m, ∑ r₁ ∈ Finset.range j, f (s * j + r₁) := by
  induction m with | zero => simp | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

private lemma sum_range_id_rat (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℚ) =
    (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_sq_rat (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℚ) ^ 2 =
    (n : ℚ) * ((n : ℚ) - 1) * (2 * n - 1) / 6 := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_cube_rat (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℚ) ^ 3 =
    (n : ℚ) ^ 2 * ((n : ℚ) - 1) ^ 2 / 4 := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_lin_rat (n : ℕ) (c₀ c₁ : ℚ) :
    ∑ i ∈ Finset.range n, (c₀ + c₁ * (i : ℚ)) =
      (n : ℚ) * c₀ + c₁ * ((n : ℚ) * ((n : ℚ) - 1) / 2) := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, sum_range_id_rat]

private lemma sum_range_quad_rat (n : ℕ) (c₀ c₁ c₂ : ℚ) :
    ∑ i ∈ Finset.range n, (c₀ + c₁ * (i : ℚ) + c₂ * (i : ℚ) ^ 2) =
      (n : ℚ) * c₀ + c₁ * ((n : ℚ) * ((n : ℚ) - 1) / 2) +
        c₂ * ((n : ℚ) * ((n : ℚ) - 1) * (2 * n - 1) / 6) := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, sum_range_id_rat, sum_range_sq_rat]

private lemma one_sub_ratFunc_X_pow_ne_zero {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) :
    (1 - (RatFunc.X : RatFunc K) ^ n) ≠ 0 := by
  have hpoly : (1 - Polynomial.X ^ n : K[X]) ≠ 0 := fun h0 ↦ by
    have hev := congrArg (fun P : K[X] ↦ P.coeff 0) h0; simp [hn.ne] at hev
  rw [← map_one (algebraMap K[X] (RatFunc K)), ← RatFunc.algebraMap_X, ← map_pow, ← map_sub]
  exact RatFunc.algebraMap_ne_zero hpoly

private lemma sum_range_ratFunc_X_pow {K : Type*} [Field K] {d n : ℕ} (hd : 0 < d) :
    ∑ i ∈ Finset.range n, (RatFunc.X : RatFunc K) ^ (d * i) =
      (1 - (RatFunc.X : RatFunc K) ^ (d * n)) / (1 - (RatFunc.X : RatFunc K) ^ d) := by
  have hne := one_sub_ratFunc_X_pow_ne_zero (K := K) hd
  have hgeom := mul_geom_sum ((RatFunc.X : RatFunc K) ^ d) n
  have hpow : ∑ i ∈ Finset.range n, ((RatFunc.X : RatFunc K) ^ d) ^ i =
      ∑ i ∈ Finset.range n, (RatFunc.X : RatFunc K) ^ (d * i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul]
  rw [hpow, ← pow_mul] at hgeom; exact eq_div_of_mul_eq hne (by linear_combination -hgeom)

private lemma sum_ratFunc_geom_mul {K : Type*} [Field K] {c d n : ℕ} (hd : 0 < d) :
    ∑ i ∈ Finset.range n, algebraMap K[X] (RatFunc K) ((Polynomial.X : K[X]) ^ (c + d * i)) =
      (RatFunc.X : RatFunc K) ^ c *
        (1 - (RatFunc.X : RatFunc K) ^ (d * n)) / (1 - (RatFunc.X : RatFunc K) ^ d) := by
  rw [show ∑ i ∈ Finset.range n, algebraMap K[X] (RatFunc K)
        ((Polynomial.X : K[X]) ^ (c + d * i)) =
      (RatFunc.X : RatFunc K) ^ c * ∑ i ∈ Finset.range n, (RatFunc.X : RatFunc K) ^ (d * i) from by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_pow, RatFunc.algebraMap_X, ← pow_add], sum_range_ratFunc_X_pow hd, mul_div_assoc']
end CommonHelpers

section CaseOneTwoJ

private lemma mem_closure_one_two_j (j M : ℕ) : M ∈ AddSubmonoid.closure (Set.range (![1, 2,
    j] : Fin 3 → ℕ)) :=
  mem_closure_range_iff.mpr ⟨![M, 0, 0], by simp [Fin.sum_univ_three]⟩

/-- Exact solution of the optimization problem `O_{(1, 2, j)}(M)` for `2 ≤ j` and `M : ℕ`:
`optRepCount ![1, 2, j] M = M / j + (M % j + 1) / 2`. -/
theorem optRepCount_one_two_j {j : ℕ} (hj : 2 ≤ j) (M : ℕ) :
    optRepCount ![1, 2, j] M = M / j + (M % j + 1) / 2 := by
  have hj0 : 0 < j := (by omega); refine (optRepCount_eq_iff (mem_closure_one_two_j j M) _).mpr
    ⟨⟨![(M % j) % 2, (M % j) / 2, M / j], ?_, ?_⟩, ?_⟩
  · simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have h2 := Nat.div_add_mod (M % j) 2; have hj_eq := Nat.div_add_mod M j; omega
  · simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; omega
  · rintro c ⟨x, hx_sum, rfl⟩
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hx_sum ⊢
    have hx2 : x 2 ≤ M / j := Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left (by
      have hdiv := Nat.div_add_mod M j; have hmod := Nat.mod_lt M hj0
      nlinarith : j * x 2 < j * (M / j + 1)))
    have hrem : x 0 + 2 * x 1 = j * (M / j - x 2) + M % j := by
      have hdiv := Nat.div_add_mod M j; have hsub := Nat.mul_sub_left_distrib j (M / j) (x 2)
      have hle := Nat.mul_le_mul_left j hx2; omega
    have h2 := Nat.mul_le_mul_right (M / j - x 2) hj; omega

private lemma setGcd_one_two_j_eq_one {a h d j : ℕ} (had : a.Coprime d) :
    Nat.setGcd (insert a (Set.range (fun i : Fin 3 ↦ h * a + d * ![1, 2, j] i))) = 1 :=
  setGcd_eq_one_of_mem (h := h) (d := d) (Set.mem_insert a _)
    (Set.mem_insert_of_mem a ⟨0, by simp⟩) had

private lemma mem_closure_one_two_j_gen (a h d j : ℕ) :
    a ∈ AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a + j * d} : Set ℕ) :=
  subset_closure (Set.mem_insert a _)

private lemma closure_one_two_j_eq (a h d j : ℕ) :
    AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a + j * d} : Set ℕ) =
      AddSubmonoid.closure (insert a (Set.range (fun i : Fin 3 ↦ h * a + d * ![1, 2, j] i))) :=
  by simpa using closure_three_shift_eq a h d 1 2 j

private lemma isNumericalSemigroup_one_two_j {a h d j : ℕ} (had : a.Coprime d) :
    (AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a +
      j * d} : Set ℕ)).IsNumericalSemigroup := by
  rw [closure_one_two_j_eq, isNumericalSemigroup_closure_iff]
  exact setGcd_one_two_j_eq_one had

private lemma monotone_one_two_j {a j h d k t r : ℕ} (hj : 2 ≤ j) (hk : 1 ≤ k) (ht : t < j)
    (hat : a + t = k * j) (hcond : 0 ≤ (h : ℤ) * k + d - h * ((t + 1) / 2 : ℕ)) :
    Monotone (fun m : ℕ ↦ optRepCount ![1, 2, j] (m * a + r) * (h * a) + (m * a + r) * d) := by
  have hj0 : 0 < j := (by omega); refine monotone_nat_of_le_succ fun m ↦ ?_
  rw [optRepCount_one_two_j hj, optRepCount_one_two_j hj]
  set M := m * a + r; set s := M / j; set r₁ := M % j
  have hM : M = s * j + r₁ := by rw [mul_comm s j]; exact (Nat.div_add_mod M j).symm
  have hr₁ : r₁ < j := Nat.mod_lt M hj0; have hMa : (m + 1) * a + r = M + a := (by ring); rw [hMa]
  by_cases hlt : r₁ < t
  · have hEq : M + a = (s + k - 1) * j + (r₁ + j - t) := by
      zify [Nat.le_trans hk (Nat.le_add_left k s), show t ≤ r₁ + j by omega]
      linarith [show (M : ℤ) = s * j + r₁ from by exact_mod_cast hM,
        show (a : ℤ) + t = k * j from by exact_mod_cast hat]
    have hr₁' : r₁ + j - t < j := by omega
    rw [show (M + a) / j = s + k - 1 by
        rw [hEq, mul_comm (s + k - 1) j, Nat.mul_add_div hj0, Nat.div_eq_of_lt hr₁', add_zero],
      show (M + a) % j = r₁ + j - t by
        rw [hEq, mul_comm (s + k - 1) j, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁']]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
  · have hge : t ≤ r₁ := Nat.le_of_not_lt hlt
    have hEq : M + a = (s + k) * j + (r₁ - t) := by
      zify [hge]
      linarith [show (M : ℤ) = s * j + r₁ from by exact_mod_cast hM,
        show (a : ℤ) + t = k * j from by exact_mod_cast hat]
    have hr₁' : r₁ - t < j := by omega
    rw [show (M + a) / j = s + k by
        rw [hEq, mul_comm (s + k) j, Nat.mul_add_div hj0, Nat.div_eq_of_lt hr₁', add_zero],
      show (M + a) % j = r₁ - t by
        rw [hEq, mul_comm (s + k) j, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁']]
    have hsubadd : (((r₁ + 1) / 2 : ℕ) : ℤ) ≤
        (((r₁ - t + 1) / 2 : ℕ) : ℤ) + (((t + 1) / 2 : ℕ) : ℤ) := by
      exact_mod_cast (by omega : (r₁ + 1) / 2 ≤ (r₁ - t + 1) / 2 + (t + 1) / 2)
    have hdiff : (((s + k + (r₁ - t + 1) / 2) * (h * a) + (M + a) * d : ℕ) : ℤ) -
        (((s + (r₁ + 1) / 2) * (h * a) + M * d : ℕ) : ℤ) =
        (a : ℤ) * (((k : ℤ) + (((r₁ - t + 1) / 2 : ℕ) : ℤ) -
          (((r₁ + 1) / 2 : ℕ) : ℤ)) * h + d) := by
      simp only [Nat.cast_add, Nat.cast_mul]; ring
    have hge0 : (0 : ℤ) ≤
        ((k : ℤ) + (((r₁ - t + 1) / 2 : ℕ) : ℤ) - (((r₁ + 1) / 2 : ℕ) : ℤ)) * h + d := by
      nlinarith [show (0 : ℤ) ≤ h from Int.natCast_nonneg h]
    exact_mod_cast (by linarith [mul_nonneg (Int.natCast_nonneg a) hge0, hdiff] :
      (((s + (r₁ + 1) / 2) * (h * a) + M * d : ℕ) : ℤ) ≤
        (((s + k + (r₁ - t + 1) / 2) * (h * a) + (M + a) * d : ℕ) : ℤ))

/-- Apéry minima for `A = (a, ha + d, ha + 2d, ha + jd)` under the repaired condition
`h * k + d - h * ⌈t / 2⌉ ≥ 0`: for `r < a`,
`S.aperyMin a (d * r) = (r / j + (r % j + 1) / 2) * (h * a) + r * d`. -/
theorem aperyMin_closure_one_two_j {a j h d k t r : ℕ} (ha : 0 < a) (hj : 2 ≤ j)
    (had : a.Coprime d) (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j)
    (hcond : 0 ≤ (h : ℤ) * k + d - h * ((t + 1) / 2 : ℕ)) (hr : r < a) :
    (AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a +
      j * d} : Set ℕ)).aperyMin a (d * r) =
      (r / j + (r % j + 1) / 2) * (h * a) + r * d := by
  rw [closure_one_two_j_eq,
    aperyMin_shift_eq_base_of_monotone ha had hr (setGcd_one_two_j_eq_one had)
      (mem_closure_one_two_j j r) (monotone_one_two_j hj hk ht hat hcond),
    optRepCount_one_two_j hj r]

private lemma one_two_j_ceil_floor_eq {a j : ℕ} (ha : 1 ≤ a) (hj : 1 ≤ j) :
    ⌊((a - 1 : ℚ) / j)⌋ = (((a - 1) / j : ℕ) : ℤ) ∧
      ⌈((a - 1 : ℚ) / 2 - (j : ℚ) / 2 * (⌊((a - 1 : ℚ) / j)⌋ : ℚ))⌉ =
        ((((a - 1) % j + 1) / 2 : ℕ) : ℤ) ∧
      ⌈((j - 1 : ℚ) / 2)⌉ = ((j / 2 : ℕ) : ℤ) := by
  have ha1_q : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by push_cast [ha]; ring
  have hj1_q : ((j - 1 : ℕ) : ℚ) = (j : ℚ) - 1 := by push_cast [hj]; ring
  have hfloor : ⌊((a - 1 : ℚ) / j)⌋ = (((a - 1) / j : ℕ) : ℤ) := by
    rw [← ha1_q]; exact int_floor_nat_div hj
  have hrem : (a : ℚ) - 1 = (((a - 1) / j : ℕ) : ℚ) * j + (((a - 1) % j : ℕ) : ℚ) := by
    have h1 := congrArg (Nat.cast : ℕ → ℚ) (Nat.div_add_mod (a - 1) j).symm
    push_cast [ha] at h1; linarith
  have hq : (a - 1 : ℚ) / 2 - (j : ℚ) / 2 * ((((a - 1) / j : ℕ) : ℤ) : ℚ) =
      (((a - 1) % j : ℕ) : ℚ) / 2 := by linear_combination hrem / 2
  refine ⟨hfloor, by rw [hfloor, hq, int_ceil_nat_div_two],
    by rw [← hj1_q, int_ceil_nat_div_two, Nat.sub_add_cancel hj]⟩

/-- Repaired `max` formula for the Frobenius number of `A = (a, ha + d, ha + 2d, ha + jd)` under
`2 ≤ a`, `4 ≤ j`, `1 ≤ d`, `a.Coprime d`, `a + t = k * j` (`1 ≤ k`, `t < j`), and
`h * k + d - h * ⌈t / 2⌉ ≥ 0`. -/
theorem numericalFrobenius_closure_one_two_j_eq_max {a j h d k t : ℕ} (ha : 2 ≤ a) (hj : 4 ≤ j)
    (hd : 1 ≤ d) (had : a.Coprime d) (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j)
    (hcond : 0 ≤ (h : ℤ) * k + d - h * ((t + 1) / 2 : ℕ)) :
    (AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a +
      j * d} : Set ℕ)).numericalFrobenius =
      max
        ((h : ℤ) * a * (⌊((a - 1 : ℚ) / j)⌋ +
            ⌈((a - 1 : ℚ) / 2 - (j : ℚ) / 2 * (⌊((a - 1 : ℚ) / j)⌋ : ℚ))⌉) +
          ((a : ℤ) - 1) * d - a)
        ((h : ℤ) * a * (⌊((a - 1 : ℚ) / j)⌋ + ⌈((j - 1 : ℚ) / 2)⌉ - 1) +
          ((j : ℤ) * ⌊((a - 1 : ℚ) / j)⌋ - 1) * d - a) := by
  have ha_pos : 0 < a := (by omega); have hj2 : 2 ≤ j := (by omega); have hj_pos : 0 < j :=
    (by omega)
  have hd_pos : 0 < d := hd
  rw [numericalFrobenius_eq_sup_aperyMin (isNumericalSemigroup_one_two_j had)
    (mem_closure_one_two_j_gen a h d j) ha_pos,
    ← sup_aperyMin_mul _ ha_pos had]
  let f : ℕ → ℕ := fun r ↦ (r / j + (r % j + 1) / 2) * (h * a) + r * d
  rw [Finset.sup_congr rfl fun r hr ↦
    aperyMin_closure_one_two_j ha_pos hj2 had hk ht hat hcond (Finset.mem_range.mp hr)]
  obtain ⟨hfl, hcr, hcj⟩ := one_two_j_ceil_floor_eq (a := a) (j := j) (by omega) hj_pos
  rw [hcr, hfl, hcj]
  set s₀ := (a - 1) / j; set r₀ := (a - 1) % j
  have ha1_eq : a - 1 = s₀ * j + r₀ := by rw [mul_comm s₀ j]; exact (Nat.div_add_mod (a - 1) j).symm
  have hr₀_lt : r₀ < j := Nat.mod_lt (a - 1) hj_pos
  have hf_le1 : ∀ r < a, r / j = s₀ → f r ≤ f (a - 1) := fun r hr hsr ↦ by
    have hre := (Nat.div_add_mod r j).symm; rw [hsr, mul_comm j s₀] at hre
    dsimp only [f]; rw [hsr]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
  rcases Nat.eq_zero_or_pos s₀ with hs₀0 | hs₀_pos
  · have hlt_j : a - 1 < j := by rw [ha1_eq, hs₀0, zero_mul, zero_add]; exact hr₀_lt
    have hsup_eq : (Finset.range a).sup f = f (a - 1) :=
      le_antisymm (Finset.sup_le fun r hr ↦ hf_le1 r (Finset.mem_range.mp hr)
        ((Nat.div_eq_of_lt (by have := Finset.mem_range.mp hr; omega)).trans hs₀0.symm))
        (Finset.le_sup (Finset.mem_range.mpr (by omega)))
    have hk1 : k = 1 :=
      le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right (by omega : k * j < 2 * j))) hk
    have hjt : j = a + t := by nlinarith
    have hr₀_eq : r₀ = a - 1 := by rw [hs₀0, zero_mul, zero_add] at ha1_eq; exact ha1_eq.symm
    have hhalf_z : ((j / 2 : ℕ) : ℤ) - 1 - ((a / 2 : ℕ) : ℤ) ≤ (((t + 1) / 2 : ℕ) : ℤ) - 1 := by
      linarith [show ((j / 2 : ℕ) : ℤ) ≤ ((a / 2 : ℕ) : ℤ) + (((t + 1) / 2 : ℕ) : ℤ) from by
        exact_mod_cast (by omega : j / 2 ≤ a / 2 + (t + 1) / 2)]
    have hT₂_le :
        (h : ℤ) * a * ((s₀ : ℤ) + ((j / 2 : ℕ) : ℤ) - 1) + ((j : ℤ) * s₀ - 1) * d - a ≤
          (h : ℤ) * a * ((s₀ : ℤ) + (((r₀ + 1) / 2 : ℕ) : ℤ)) + ((a : ℤ) - 1) * d - a := by
      rw [hs₀0, hr₀_eq, Nat.sub_add_cancel (by omega : 1 ≤ a)]
      have h1 := mul_le_mul_of_nonneg_left hhalf_z (show (0 : ℤ) ≤ h * a by positivity)
      have h2 := mul_le_mul_of_nonneg_left (by simpa [hk1] using hcond :
        0 ≤ (h : ℤ) + d - h * (((t + 1) / 2 : ℕ) : ℤ)) (show (0 : ℤ) ≤ a by positivity)
      push_cast at h1 h2 ⊢; linarith
    rw [hsup_eq, max_eq_left hT₂_le]
    change (((s₀ + (r₀ + 1) / 2) * (h * a) + (a - 1) * d : ℕ) : ℤ) - a = _
    push_cast [show 1 ≤ a by omega]; ring
  · set r' := (s₀ - 1) * j + (j - 1)
    have hr'_eq : r' + 1 = s₀ * j := by dsimp only [r']; zify [hs₀_pos, show 1 ≤ j by omega]; ring
    have hr'_lt : r' < a := by omega
    have hdiv' : r' / j = s₀ - 1 := by
      rw [show r' = (s₀ - 1) * j + (j - 1) by rfl, mul_comm (s₀ - 1) j, Nat.mul_add_div hj_pos,
        Nat.div_eq_of_lt (by omega : j - 1 < j), add_zero]
    have hmod' : r' % j = j - 1 := by
      rw [show r' = (s₀ - 1) * j + (j - 1) by rfl, mul_comm (s₀ - 1) j, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega : j - 1 < j)]
    have hsup_eq : (Finset.range a).sup f = max (f (a - 1)) (f r') := by
      refine le_antisymm (Finset.sup_le fun r hr ↦ ?_)
        (max_le (Finset.le_sup (Finset.mem_range.mpr (by omega)))
          (Finset.le_sup (Finset.mem_range.mpr hr'_lt)))
      rcases (Nat.div_le_div_right (show r ≤ a - 1 by
        have := Finset.mem_range.mp hr; omega) : r / j ≤ s₀).eq_or_lt with hseq | hslt
      · exact le_trans (hf_le1 r (Finset.mem_range.mp hr) hseq) (le_max_left _ _)
      · refine le_trans ?_ (le_max_right _ _)
        have h1 : r / j + (r % j + 1) / 2 ≤ r' / j + (r' % j + 1) / 2 := by
          rw [hdiv', hmod', Nat.sub_add_cancel (by omega : 1 ≤ j)]
          have := Nat.mod_lt r hj_pos; omega
        have h2 : r ≤ r' := by
          have hr_eq := (Nat.div_add_mod r j).symm; have hrm := Nat.mod_lt r hj_pos
          have hs_le := Nat.mul_le_mul_left j (Nat.le_sub_one_of_lt hslt)
          have hr'_m : r' = j * (s₀ - 1) + (j - 1) := by dsimp only [r']; ring
          have hrm1 := Nat.le_sub_one_of_lt hrm; linarith
        exact Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h2)
    rw [hsup_eq, Nat.cast_max, sub_eq_add_neg, ← max_add_add_right _ _ (-(a : ℤ)),
      ← sub_eq_add_neg, ← sub_eq_add_neg, show ((f (a - 1) : ℕ) : ℤ) - a =
        (h : ℤ) * a * ((s₀ : ℤ) + (((r₀ + 1) / 2 : ℕ) : ℤ)) + ((a : ℤ) - 1) * d - a by
      change (((s₀ + (r₀ + 1) / 2) * (h * a) + (a - 1) * d : ℕ) : ℤ) - a = _
      push_cast [show 1 ≤ a by omega]; ring, show ((f r' : ℕ) : ℤ) - a =
        (h : ℤ) * a * ((s₀ : ℤ) + ((j / 2 : ℕ) : ℤ) - 1) + ((j : ℤ) * s₀ - 1) * d - a by
      dsimp only [f]; rw [hdiv', hmod', Nat.sub_add_cancel (by omega : 1 ≤ j)]
      have hr'_z : (r' : ℤ) = (j : ℤ) * s₀ - 1 := by
        have := congrArg (Nat.cast : ℕ → ℤ) hr'_eq; push_cast at this; linarith
      push_cast [hs₀_pos, show 1 ≤ j / 2 by omega]; rw [hr'_z]; ring]

/-- Repaired piecewise `if ... then ... else ...` formula for the Frobenius number of
`A = (a, ha + d, ha + 2d, ha + jd)` under `2 ≤ a`, `4 ≤ j`, `1 ≤ d`, `d ≤ h`, `a.Coprime d`,
`a + t = k * j` (`1 ≤ k`, `t < j`), and `h * k + d - h * ⌈t / 2⌉ ≥ 0`. -/
theorem numericalFrobenius_closure_one_two_j_eq_ite {a j h d k t : ℕ} (ha : 2 ≤ a) (hj : 4 ≤ j)
    (hd : 1 ≤ d) (hdh : d ≤ h) (had : a.Coprime d) (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j)
    (hcond : 0 ≤ (h : ℤ) * k + d - h * ((t + 1) / 2 : ℕ)) :
    (AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a +
      j * d} : Set ℕ)).numericalFrobenius =
      if ⌈((j - 1 : ℚ) / 2)⌉ - 1 ≤
          ⌈((a - 1 : ℚ) / 2 - (j : ℚ) / 2 * (⌊((a - 1 : ℚ) / j)⌋ : ℚ))⌉ then
        (h : ℤ) * a * (⌊((a - 1 : ℚ) / j)⌋ +
            ⌈((a - 1 : ℚ) / 2 - (j : ℚ) / 2 * (⌊((a - 1 : ℚ) / j)⌋ : ℚ))⌉) +
          ((a : ℤ) - 1) * d - a
      else
        (h : ℤ) * a * (⌊((a - 1 : ℚ) / j)⌋ + ⌈((j - 1 : ℚ) / 2)⌉ - 1) +
          ((j : ℤ) * ⌊((a - 1 : ℚ) / j)⌋ - 1) * d - a := by
  rw [numericalFrobenius_closure_one_two_j_eq_max ha hj hd had hk ht hat hcond]
  obtain ⟨hfl, _, _⟩ := one_two_j_ceil_floor_eq (a := a) (j := j) (by omega) (by omega)
  have hr_bound : ((a : ℤ) - 1) - ((j : ℤ) * ⌊((a - 1 : ℚ) / j)⌋ - 1) =
      (((a - 1) % j : ℕ) : ℤ) + 1 := by
    rw [hfl]; have hdiv := Nat.div_add_mod (a - 1) j; zify [show 1 ≤ a by omega] at hdiv ⊢; linarith
  have hr_le_a : (((a - 1) % j : ℕ) : ℤ) + 1 ≤ a := by have := Nat.mod_le (a - 1) j; omega
  have hr_pos : (0 : ℤ) < (((a - 1) % j : ℕ) : ℤ) + 1 := by positivity
  have hha : (0 : ℤ) ≤ (h : ℤ) * a := (by positivity); have ha0 : (0 : ℤ) ≤ a := (by positivity)
  have hd_pos : (0 : ℤ) < d := (by exact_mod_cast hd); have hdh_z : (d : ℤ) ≤ h :=
    (by exact_mod_cast hdh)
  split_ifs with hcmp
  · exact max_eq_left (by nlinarith)
  · exact max_eq_right (by nlinarith [show ⌈((a - 1 : ℚ) / 2 - (j : ℚ) / 2 *
      (⌊((a - 1 : ℚ) / j)⌋ : ℚ))⌉ - (⌈((j - 1 : ℚ) / 2)⌉ - 1) ≤ -1 by omega])

private lemma sum_range_ceil_half_even {L : ℕ} (hL : 1 ≤ L) (hpar : Even (L - 1)) :
    ∑ r ∈ Finset.range L, (((r + 1) / 2 : ℕ) : ℚ) = ((L : ℚ) - 1) * (L + 1) / 4 := by
  obtain ⟨q, hq⟩ := hpar; rw [show L = 2 * q + 1 by omega]; clear hL hq
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) + 1 = (2 * q + 1) + 2 by ring, Finset.sum_range_add, ih,
      Finset.sum_range_succ, Finset.sum_range_one]
    have h1 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    have h2 : (2 * q + 1 + 1 + 1) / 2 = q + 1 := by omega
    simp only [h1, h2]; push_cast; ring

private lemma sum_range_ceil_half_odd {L : ℕ} (hL : 1 ≤ L) (hpar : Odd (L - 1)) :
    ∑ r ∈ Finset.range L, (((r + 1) / 2 : ℕ) : ℚ) = (L : ℚ) ^ 2 / 4 := by
  obtain ⟨m, hm⟩ := hpar; have hL2 : 2 ≤ L := (by omega)
  have heven := sum_range_ceil_half_even (L := L - 1) (by omega) ⟨m, by omega⟩
  rw [show L = (L - 1) + 1 by omega, Finset.sum_range_succ, heven]
  have hdiv_q : (((L - 1 + 1) / 2 : ℕ) : ℚ) = (L : ℚ) / 2 := by
    have h1 : (L - 1 + 1) / 2 = m + 1 := by omega
    have h2 : (L : ℚ) = 2 * (m + 1) := by exact_mod_cast (by omega : L = 2 * (m + 1))
    rw [h1]; push_cast; linarith
  rw [hdiv_q]; push_cast [hL]; ring

private lemma numericalGenus_one_two_j_base {a j h d k t : ℕ} (ha : 2 ≤ a) (hj : 4 ≤ j)
    (hd : 1 ≤ d) (had : a.Coprime d) (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j)
    (hcond : 0 ≤ (h : ℤ) * k + d - h * ((t + 1) / 2 : ℕ)) :
    ((AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a +
      j * d} : Set ℕ)).numericalGenus : ℚ) =
      ((a : ℚ) - 1) * ((d : ℚ) - 1) / 2 +
        (h : ℚ) * ((k : ℚ) - 1) / 2 * (j * k - 2 * t) +
        (h : ℚ) * ((k - 1 : ℕ) : ℚ) * (∑ r₁ ∈ Finset.range j, (((r₁ + 1) / 2 : ℕ) : ℚ)) +
        (h : ℚ) * (∑ r₁ ∈ Finset.range (j - t), (((r₁ + 1) / 2 : ℕ) : ℚ)) := by
  have ha_pos : 0 < a := (by omega); have hj2 : 2 ≤ j := (by omega); have hj_pos : 0 < j :=
    (by omega)
  have hd_pos : 0 < d := hd
  have hS := isNumericalSemigroup_one_two_j (h := h) (j := j) had
  rw [numericalGenus_eq_sum_aperyMin hS (mem_closure_one_two_j_gen a h d j) ha_pos,
    ← sum_aperyMin_mul _ ha_pos had]
  have hcongr :
      ∑ r ∈ Finset.range a,
        ((AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a +
          j * d} : Set ℕ)).aperyMin a (d * r) : ℚ) =
        ((h : ℚ) * a) * (∑ r ∈ Finset.range a, ((r / j : ℕ) : ℚ) +
          ∑ r ∈ Finset.range a, (((r % j + 1) / 2 : ℕ) : ℚ)) +
        (d : ℚ) * ∑ r ∈ Finset.range a, (r : ℚ) := by
    have h1 :
        ∑ r ∈ Finset.range a, ((AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d,
            h * a + j * d} : Set ℕ)).aperyMin a (d * r) : ℚ) =
          ∑ r ∈ Finset.range a, (((r / j + (r % j + 1) / 2) * (h * a) + r * d : ℕ) : ℚ) :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [aperyMin_closure_one_two_j ha_pos hj2 had hk ht hat hcond (Finset.mem_range.mp hr)]
    rw [h1]
    simp only [Nat.cast_add, Nat.cast_mul, add_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  rw [hcongr]
  have ha_split : a = (k - 1) * j + (j - t) := by zify [hk, show t ≤ j by omega] at hat ⊢; linarith
  have hdiv_sum :
      ∑ r ∈ Finset.range a, ((r / j : ℕ) : ℚ) = ((k : ℚ) - 1) / 2 * (j * k - 2 * t) := by
    rw [show Finset.range a = Finset.range ((k - 1) * j + (j - t)) by rw [ha_split],
      Finset.sum_range_add, sum_range_mul_eq]
    have h1 : ∑ s ∈ Finset.range (k - 1), ∑ r₁ ∈ Finset.range j, (((s * j + r₁) / j : ℕ) : ℚ) =
        (j : ℚ) * ∑ s ∈ Finset.range (k - 1), (s : ℚ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_congr rfl fun r₁ hr₁ ↦ by
          rw [mul_comm s j, Nat.mul_add_div hj_pos, Nat.div_eq_of_lt (Finset.mem_range.mp hr₁),
            add_zero], Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : ∑ r₁ ∈ Finset.range (j - t), ((((k - 1) * j + r₁) / j : ℕ) : ℚ) =
        ((j - t : ℕ) : ℚ) * ((k - 1 : ℕ) : ℚ) := by
      rw [Finset.sum_congr rfl fun r₁ hr₁ ↦ by
          rw [mul_comm (k - 1) j, Nat.mul_add_div hj_pos,
            Nat.div_eq_of_lt ((Finset.mem_range.mp hr₁).trans_le (Nat.sub_le j t)), add_zero],
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h1, h2, sum_range_id_rat]; push_cast [hk, show t ≤ j by omega]; ring
  have hmod_sum : ∑ r ∈ Finset.range a, (((r % j + 1) / 2 : ℕ) : ℚ) =
      ((k - 1 : ℕ) : ℚ) * (∑ r₁ ∈ Finset.range j, (((r₁ + 1) / 2 : ℕ) : ℚ)) +
        ∑ r₁ ∈ Finset.range (j - t), (((r₁ + 1) / 2 : ℕ) : ℚ) := by
    rw [show Finset.range a = Finset.range ((k - 1) * j + (j - t)) by rw [ha_split],
      Finset.sum_range_add, sum_range_mul_eq]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun r₁ hr₁ ↦ by
      rw [mul_comm (k - 1) j, Nat.mul_add_mod,
        Nat.mod_eq_of_lt ((Finset.mem_range.mp hr₁).trans_le (Nat.sub_le j t))])
    rw [Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r₁ hr₁ ↦ by
        rw [mul_comm s j, Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hr₁)],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hdiv_sum, hmod_sum, sum_range_id_rat]
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'; field_simp [ha0]; linarith

/-- Repaired Sylvester number (genus) of `A = (a, ha + d, ha + 2d, ha + jd)` when `j - 1` is even
and `t` is even. -/
theorem numericalGenus_closure_one_two_j_of_even_even {a j h d k t : ℕ} (ha : 2 ≤ a) (hj : 4 ≤ j)
    (hd : 1 ≤ d) (had : a.Coprime d) (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j)
    (hcond : 0 ≤ (h : ℤ) * k + d - h * ((t + 1) / 2 : ℕ))
    (hj_par : Even (j - 1)) (ht_par : Even t) :
    ((AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a +
      j * d} : Set ℕ)).numericalGenus : ℚ) =
      ((a : ℚ) - 1) * ((d : ℚ) - 1) / 2 +
        (h : ℚ) * ((k : ℚ) - 1) / 2 * (j * k - 2 * t) +
        (h : ℚ) * (j - 1) * (j + 1) * (k - 1) / 4 +
        (h : ℚ) * (j - t - 1) * (j - t + 1) / 4 := by
  obtain ⟨p, hp⟩ := hj_par; obtain ⟨q, hq⟩ :=
    ht_par; rw [numericalGenus_one_two_j_base ha hj hd had hk ht hat hcond,
    sum_range_ceil_half_even (by omega) ⟨p, hp⟩,
    sum_range_ceil_half_even (by omega) ⟨p - q, by omega⟩]
  push_cast [hk, show t ≤ j by omega]; ring

/-- Repaired Sylvester number (genus) of `A = (a, ha + d, ha + 2d, ha + jd)` when `j - 1` is even
and `t` is odd. -/
theorem numericalGenus_closure_one_two_j_of_even_odd {a j h d k t : ℕ} (ha : 2 ≤ a) (hj : 4 ≤ j)
    (hd : 1 ≤ d) (had : a.Coprime d) (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j)
    (hcond : 0 ≤ (h : ℤ) * k + d - h * ((t + 1) / 2 : ℕ))
    (hj_par : Even (j - 1)) (ht_par : Odd t) :
    ((AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a +
      j * d} : Set ℕ)).numericalGenus : ℚ) =
      ((a : ℚ) - 1) * ((d : ℚ) - 1) / 2 +
        (h : ℚ) * ((k : ℚ) - 1) / 2 * (j * k - 2 * t) +
        (h : ℚ) * (j - 1) * (j + 1) * (k - 1) / 4 +
        (h : ℚ) * (j - t) ^ 2 / 4 := by
  obtain ⟨p, hp⟩ := hj_par; obtain ⟨q, hq⟩ :=
    ht_par; rw [numericalGenus_one_two_j_base ha hj hd had hk ht hat hcond,
    sum_range_ceil_half_even (by omega) ⟨p, hp⟩,
    sum_range_ceil_half_odd (by omega) ⟨p - q - 1, by omega⟩]
  push_cast [hk, show t ≤ j by omega]; ring

/-- Repaired Sylvester number (genus) of `A = (a, ha + d, ha + 2d, ha + jd)` when `j - 1` is odd
and `t` is even. -/
theorem numericalGenus_closure_one_two_j_of_odd_even {a j h d k t : ℕ} (ha : 2 ≤ a) (hj : 4 ≤ j)
    (hd : 1 ≤ d) (had : a.Coprime d) (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j)
    (hcond : 0 ≤ (h : ℤ) * k + d - h * ((t + 1) / 2 : ℕ))
    (hj_par : Odd (j - 1)) (ht_par : Even t) :
    ((AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a +
      j * d} : Set ℕ)).numericalGenus : ℚ) =
      ((a : ℚ) - 1) * ((d : ℚ) - 1) / 2 +
        (h : ℚ) * ((k : ℚ) - 1) / 2 * (j * k - 2 * t) +
        (h : ℚ) * j ^ 2 * (k - 1) / 4 +
        (h : ℚ) * (j - t) ^ 2 / 4 := by
  obtain ⟨p, hp⟩ := hj_par; obtain ⟨q, hq⟩ :=
    ht_par; rw [numericalGenus_one_two_j_base ha hj hd had hk ht hat hcond,
    sum_range_ceil_half_odd (by omega) ⟨p, hp⟩,
    sum_range_ceil_half_odd (by omega) ⟨p - q, by omega⟩]
  push_cast [hk, show t ≤ j by omega]; ring

/-- Repaired Sylvester number (genus) of `A = (a, ha + d, ha + 2d, ha + jd)` when `j - 1` is odd
and `t` is odd. -/
theorem numericalGenus_closure_one_two_j_of_odd_odd {a j h d k t : ℕ} (ha : 2 ≤ a) (hj : 4 ≤ j)
    (hd : 1 ≤ d) (had : a.Coprime d) (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j)
    (hcond : 0 ≤ (h : ℤ) * k + d - h * ((t + 1) / 2 : ℕ))
    (hj_par : Odd (j - 1)) (ht_par : Odd t) :
    ((AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a +
      j * d} : Set ℕ)).numericalGenus : ℚ) =
      ((a : ℚ) - 1) * ((d : ℚ) - 1) / 2 +
        (h : ℚ) * ((k : ℚ) - 1) / 2 * (j * k - 2 * t) +
        (h : ℚ) * j ^ 2 * (k - 1) / 4 +
        (h : ℚ) * (j - t - 1) * (j - t + 1) / 4 := by
  obtain ⟨p, hp⟩ := hj_par; obtain ⟨q, hq⟩ :=
    ht_par; rw [numericalGenus_one_two_j_base ha hj hd had hk ht hat hcond,
    sum_range_ceil_half_odd (by omega) ⟨p, hp⟩,
    sum_range_ceil_half_even (by omega) ⟨p - q, by omega⟩]
  push_cast [hk, show t ≤ j by omega]; ring

private lemma dulmage_mendelsohn_aux {a j : ℕ} (ha : 2 ≤ a) (hj : 4 ≤ j) (hj6 : j ≤ 6) :
    (AddSubmonoid.closure ({a, a + 1, a + 2, a + j} : Set ℕ)).numericalFrobenius =
      max
        ((a : ℤ) * ((((a - 1) / j : ℕ) : ℤ) + ((((a - 1) % j + 1) / 2 : ℕ) : ℤ)) - 1)
        ((a : ℤ) * ((((a - 1) / j : ℕ) : ℤ) + ((j / 2 : ℕ) : ℤ) - 1) +
          ((j : ℤ) * (((a - 1) / j : ℕ) : ℤ) - 1) - a) := by
  have hj_pos : 0 < j := by omega
  set k := (a + j - 1) / j; set t := k * j - a
  have hdiv := Nat.div_add_mod (a + j - 1) j; have hmod := Nat.mod_lt (a + j - 1) hj_pos
  have hk_pos : 1 ≤ k := (Nat.le_div_iff_mul_le hj_pos).mpr (by omega)
  have hkj : j ≤ k * j := by nlinarith
  have hat_lt : a + t = k * j ∧ t < j := by
    have : k * j = j * ((a + j - 1) / j) := mul_comm k j; omega
  have hcond : 0 ≤ (1 : ℤ) * k + 1 - 1 * ((t + 1) / 2 : ℕ) := by
    by_cases ht4 : t ≤ 4
    · omega
    · have : j = 6 := by omega
      have hkj6 : k * j = k * 6 := by rw [this]
      omega
  have hfrob := numericalFrobenius_closure_one_two_j_eq_max ha hj (hd := le_rfl)
    (a.coprime_one_right) hk_pos hat_lt.2 hat_lt.1 hcond
  have hset : ({a, 1 * a + 1, 1 * a + 2 * 1, 1 * a + j * 1} : Set ℕ) =
      ({a, a + 1, a + 2, a + j} : Set ℕ) := by simp
  obtain ⟨hfl, hcr, hcj⟩ := one_two_j_ceil_floor_eq (a := a) (j := j) (by omega) hj_pos
  rw [hset] at hfrob; rw [hfrob, hcr, hfl, hcj]
  congr 1 <;> push_cast <;> ring

/-- Dulmage–Mendelsohn Frobenius formula for `A = (a, a + 1, a + 2, a + 4)` with `2 ≤ a`. -/
theorem numericalFrobenius_closure_one_two_four {a : ℕ} (ha : 2 ≤ a) :
    (AddSubmonoid.closure ({a, a + 1, a + 2, a + 4} : Set ℕ)).numericalFrobenius =
      ((a : ℤ) + 1) * ((a / 4 : ℕ) : ℤ) + (((a + 1) / 4 : ℕ) : ℤ) +
        2 * (((a + 2) / 4 : ℕ) : ℤ) - 1 := by
  rw [dulmage_mendelsohn_aux ha (by decide) (by decide)]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ a = 4 * q + r :=
    ⟨a / 4, a % 4, Nat.mod_lt a (by decide), (Nat.div_add_mod a 4).symm⟩
  interval_cases r
  · have hq1 : 1 ≤ q := by omega
    rw [show 4 * q + 0 - 1 = 4 * (q - 1) + 3 by omega, add_zero,
      show 4 * q / 4 = q by omega]
    simp only [Nat.mul_add_div (by decide : 0 < 4), Nat.mul_add_mod, Nat.reduceAdd, Nat.reduceDiv,
      Nat.reduceMod]; push_cast [hq1]; rw [max_eq_left (by nlinarith)]; ring
  · have hq1 : 1 ≤ q := by omega
    simp only [show 4 * q + 1 - 1 = 4 * q + 0 by omega, add_assoc,
      Nat.mul_add_div (by decide : 0 < 4), Nat.mul_add_mod, Nat.reduceAdd, Nat.reduceDiv,
      Nat.reduceMod]; push_cast [hq1]; rw [max_eq_right (by nlinarith)]; ring
  · simp only [show 4 * q + 2 - 1 = 4 * q + 1 by omega, add_assoc,
      Nat.mul_add_div (by decide : 0 < 4), Nat.mul_add_mod, Nat.reduceAdd, Nat.reduceDiv,
      Nat.reduceMod]; push_cast; rw [max_eq_left (by nlinarith)]; ring
  · simp only [show 4 * q + 3 - 1 = 4 * q + 2 by omega, add_assoc,
      Nat.mul_add_div (by decide : 0 < 4), Nat.mul_add_mod, Nat.reduceAdd, Nat.reduceDiv,
      Nat.reduceMod]; push_cast; rw [max_eq_left (by nlinarith)]; ring

/-- Dulmage–Mendelsohn Frobenius formula for `A = (a, a + 1, a + 2, a + 5)` with `2 ≤ a`. -/
theorem numericalFrobenius_closure_one_two_five {a : ℕ} (ha : 2 ≤ a) :
    (AddSubmonoid.closure ({a, a + 1, a + 2, a + 5} : Set ℕ)).numericalFrobenius =
      (a : ℤ) * (((a + 1) / 5 : ℕ) : ℤ) + ((a / 5 : ℕ) : ℤ) + (((a + 1) / 5 : ℕ) : ℤ) +
        (((a + 2) / 5 : ℕ) : ℤ) + 2 * (((a + 3) / 5 : ℕ) : ℤ) - 1 := by
  rw [dulmage_mendelsohn_aux ha (by decide) (by decide)]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 5 ∧ a = 5 * q + r :=
    ⟨a / 5, a % 5, Nat.mod_lt a (by decide), (Nat.div_add_mod a 5).symm⟩
  interval_cases r
  · have hq1 : 1 ≤ q := by omega
    rw [show 5 * q + 0 - 1 = 5 * (q - 1) + 4 by omega, add_zero,
      show 5 * q / 5 = q by omega]
    simp only [Nat.mul_add_div (by decide : 0 < 5), Nat.mul_add_mod, Nat.reduceAdd, Nat.reduceDiv,
      Nat.reduceMod]; push_cast [hq1]; rw [max_eq_left (by nlinarith)]; ring
  · have hq1 : 1 ≤ q := by omega
    simp only [show 5 * q + 1 - 1 = 5 * q + 0 by omega, add_assoc,
      Nat.mul_add_div (by decide : 0 < 5), Nat.mul_add_mod, Nat.reduceAdd, Nat.reduceDiv,
      Nat.reduceMod]; push_cast [hq1]; rw [max_eq_right (by nlinarith)]; ring
  · simp only [show 5 * q + 2 - 1 = 5 * q + 1 by omega, add_assoc,
      Nat.mul_add_div (by decide : 0 < 5), Nat.mul_add_mod, Nat.reduceAdd, Nat.reduceDiv,
      Nat.reduceMod]; push_cast; rw [max_eq_left (by nlinarith)]; ring
  · simp only [show 5 * q + 3 - 1 = 5 * q + 2 by omega, add_assoc,
      Nat.mul_add_div (by decide : 0 < 5), Nat.mul_add_mod, Nat.reduceAdd, Nat.reduceDiv,
      Nat.reduceMod]; push_cast; rw [max_eq_left (by nlinarith)]; ring
  · simp only [show 5 * q + 4 - 1 = 5 * q + 3 by omega, add_assoc,
      Nat.mul_add_div (by decide : 0 < 5), Nat.mul_add_mod, Nat.reduceAdd, Nat.reduceDiv,
      Nat.reduceMod]; push_cast; rw [max_eq_left (by nlinarith)]; ring

/-- Dulmage–Mendelsohn Frobenius formula for `A = (a, a + 1, a + 2, a + 6)` with `2 ≤ a`. -/
theorem numericalFrobenius_closure_one_two_six {a : ℕ} (ha : 2 ≤ a) :
    (AddSubmonoid.closure ({a, a + 1, a + 2, a + 6} : Set ℕ)).numericalFrobenius =
      (a : ℤ) * ((a / 6 : ℕ) : ℤ) + 2 * ((a / 6 : ℕ) : ℤ) + 2 * (((a + 1) / 6 : ℕ) : ℤ) +
        5 * (((a + 2) / 6 : ℕ) : ℤ) + (((a + 3) / 6 : ℕ) : ℤ) +
        (((a + 4) / 6 : ℕ) : ℤ) + (((a + 5) / 6 : ℕ) : ℤ) - 1 := by
  rw [dulmage_mendelsohn_aux ha (by decide) (by decide)]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ a = 6 * q + r :=
    ⟨a / 6, a % 6, Nat.mod_lt a (by decide), (Nat.div_add_mod a 6).symm⟩
  interval_cases r
  · have hq1 : 1 ≤ q := by omega
    rw [show 6 * q + 0 - 1 = 6 * (q - 1) + 5 by omega, add_zero,
      show 6 * q / 6 = q by omega]
    simp only [Nat.mul_add_div (by decide : 0 < 6), Nat.mul_add_mod, Nat.reduceAdd, Nat.reduceDiv,
      Nat.reduceMod]; push_cast [hq1]; rw [max_eq_left (by nlinarith)]; ring
  · have hq1 : 1 ≤ q := by omega
    simp only [show 6 * q + 1 - 1 = 6 * q + 0 by omega, add_assoc,
      Nat.mul_add_div (by decide : 0 < 6), Nat.mul_add_mod, Nat.reduceAdd, Nat.reduceDiv,
      Nat.reduceMod]; push_cast [hq1]; rw [max_eq_right (by nlinarith)]; ring
  · simp only [show 6 * q + 2 - 1 = 6 * q + 1 by omega, add_assoc,
      Nat.mul_add_div (by decide : 0 < 6), Nat.mul_add_mod, Nat.reduceAdd, Nat.reduceDiv,
      Nat.reduceMod]; push_cast; rw [max_eq_right (by nlinarith)]; ring
  · simp only [show 6 * q + 3 - 1 = 6 * q + 2 by omega, add_assoc,
      Nat.mul_add_div (by decide : 0 < 6), Nat.mul_add_mod, Nat.reduceAdd, Nat.reduceDiv,
      Nat.reduceMod]; push_cast; rw [max_eq_right (by nlinarith)]; ring
  · simp only [show 6 * q + 4 - 1 = 6 * q + 3 by omega, add_assoc,
      Nat.mul_add_div (by decide : 0 < 6), Nat.mul_add_mod, Nat.reduceAdd, Nat.reduceDiv,
      Nat.reduceMod]; push_cast; rw [max_eq_left (by nlinarith)]; ring
  · simp only [show 6 * q + 5 - 1 = 6 * q + 4 by omega, add_assoc,
      Nat.mul_add_div (by decide : 0 < 6), Nat.mul_add_mod, Nat.reduceAdd, Nat.reduceDiv,
      Nat.reduceMod]; push_cast; rw [max_eq_left (by nlinarith)]; ring

private lemma sum_Ico_one_two_j_even {K : Type*} [Field K] {a len h d : ℕ}
    (hpos : 0 < h * a + 2 * d) (hlen : 1 ≤ len) (hpar : Even (len - 1)) :
    ∑ r₁ ∈ Finset.Ico 1 len,
        (RatFunc.X : RatFunc K) ^ (((r₁ + 1) / 2) * (h * a) + r₁ * d) =
      (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * (len - 1) / 2)) *
          ((RatFunc.X : RatFunc K) ^ (h * a + d) + (RatFunc.X : RatFunc K) ^ (h * a + 2 * d)) /
        (1 - (RatFunc.X : RatFunc K) ^ (h * a + 2 * d)) := by
  obtain ⟨q, hq⟩ := hpar
  rw [show (h * a + 2 * d) * (len - 1) / 2 = (h * a + 2 * d) * q by
      rw [show len - 1 = 2 * q by omega, ← mul_assoc, mul_comm (h * a + 2 * d) 2, mul_assoc,
        Nat.mul_div_right _ (by decide : 0 < 2)],
    show len = 2 * q + 1 by omega]
  have hsum_q : ∑ r₁ ∈ Finset.Ico 1 (2 * q + 1),
        (RatFunc.X : RatFunc K) ^ (((r₁ + 1) / 2) * (h * a) + r₁ * d) =
      ((RatFunc.X : RatFunc K) ^ (h * a + d) + (RatFunc.X : RatFunc K) ^ (h * a + 2 * d)) *
        ∑ m ∈ Finset.range q, (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * m) := by
    clear hpos hlen hq; induction q with
    | zero => simp
    | succ q ih =>
      rw [show Finset.Ico 1 (2 * (q + 1) + 1) =
            insert (2 * q + 2) (insert (2 * q + 1) (Finset.Ico 1 (2 * q + 1))) by
            ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Ico]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), ih, Finset.sum_range_succ,
        mul_add, show (2 * q + 1 + 1) / 2 = q + 1 by omega,
        show (2 * q + 2 + 1) / 2 = q + 1 by omega,
        show (q + 1) * (h * a) + (2 * q + 1) * d = (h * a + d) + (h * a + 2 * d) * q by ring,
        show (q + 1) * (h * a) + (2 * q + 2) * d = (h * a + 2 * d) + (h * a + 2 * d) * q by ring,
        pow_add, pow_add]; ring
  rw [hsum_q, sum_range_ratFunc_X_pow hpos]; ring

private lemma sum_Ico_one_two_j_odd {K : Type*} [Field K] {a len h d : ℕ}
    (hpos : 0 < h * a + 2 * d) (hlen : 1 ≤ len) (hpar : Odd (len - 1)) :
    ∑ r₁ ∈ Finset.Ico 1 len,
        (RatFunc.X : RatFunc K) ^ (((r₁ + 1) / 2) * (h * a) + r₁ * d) =
      ((RatFunc.X : RatFunc K) ^ (h * a + d) *
            (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * len / 2)) +
          (RatFunc.X : RatFunc K) ^ (h * a + 2 * d) *
            (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * (len - 2) / 2))) /
        (1 - (RatFunc.X : RatFunc K) ^ (h * a + 2 * d)) := by
  obtain ⟨m_raw, hm_raw⟩ := hpar; set m := m_raw + 1; have hlen_eq : len = 2 * m := by omega
  rw [show Finset.Ico 1 len = insert (len - 1) (Finset.Ico 1 (len - 1)) by
      ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Ico]; omega),
    sum_Ico_one_two_j_even hpos (by omega) ⟨m_raw, by omega⟩,
    show len - 1 - 1 = len - 2 by omega, show (len - 1 + 1) / 2 = m by omega,
    show (h * a + 2 * d) * len / 2 = (h * a + 2 * d) * m by
      rw [hlen_eq, ← mul_assoc, mul_comm _ 2, mul_assoc, Nat.mul_div_right _ (by decide)],
    show (h * a + 2 * d) * (len - 2) / 2 = (h * a + 2 * d) * (m - 1) by
      rw [show len - 2 = 2 * (m - 1) by omega, ← mul_assoc, mul_comm _ 2, mul_assoc,
        Nat.mul_div_right _ (by decide)],
    show m * (h * a) + (len - 1) * d = (h * a + d) + (h * a + 2 * d) * (m - 1) by
      rw [hlen_eq]; zify [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega]; ring,
    show (h * a + 2 * d) * m = (h * a + 2 * d) + (h * a + 2 * d) * (m - 1) by
      zify [show 1 ≤ m by omega]; ring, pow_add, pow_add]
  field_simp [one_sub_ratFunc_X_pow_ne_zero (K := K) hpos]; ring

private lemma aperyPolynomial_one_two_j_ratFunc_base {K : Type*} [Field K]
    {a j h d k t : ℕ} (ha : 2 ≤ a) (hj : 4 ≤ j) (had : a.Coprime d) (hk : 1 ≤ k) (ht : t < j)
    (hat : a + t = k * j) (hcond : 0 ≤ (h : ℤ) * k + d - h * ((t + 1) / 2 : ℕ)) :
    algebraMap K[X] (RatFunc K)
    ((AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a +
      j * d} : Set ℕ)).aperyPolynomial K a) =
      (1 - (RatFunc.X : RatFunc K) ^ ((h * a + j * d) * k)) /
          (1 - (RatFunc.X : RatFunc K) ^ (h * a + j * d)) +
        ((1 - (RatFunc.X : RatFunc K) ^ ((h * a + j * d) * (k - 1))) /
            (1 - (RatFunc.X : RatFunc K) ^ (h * a + j * d))) *
          ∑ r₁ ∈ Finset.Ico 1 j, (RatFunc.X : RatFunc K) ^ (((r₁ + 1) / 2) * (h * a) + r₁ * d) +
        (RatFunc.X : RatFunc K) ^ ((h * a + j * d) * (k - 1)) *
          ∑ r₁ ∈ Finset.Ico 1 (j - t),
            (RatFunc.X : RatFunc K) ^ (((r₁ + 1) / 2) * (h * a) + r₁ * d) := by
  have ha_pos : 0 < a := (by omega); have hj2 : 2 ≤ j := (by omega); have hj_pos : 0 < j :=
    (by omega)
  have hd_pos : 0 < d := pos_of_two_le_coprime ha had
  have hh_pos : 0 < h * a + j * d := by positivity
  rw [aperyPolynomial_eq_sum_range K (isNumericalSemigroup_one_two_j had)
    (mem_closure_one_two_j_gen a h d j) ha_pos,
    ← sum_aperyMin_mul _ ha_pos had, map_sum, Finset.sum_congr rfl fun r hr ↦ by
      rw [aperyMin_closure_one_two_j ha_pos hj2 had hk ht hat hcond (Finset.mem_range.mp hr),
        map_pow, RatFunc.algebraMap_X]]
  have ha_split : a = (k - 1) * j + (j - t) := by zify [hk, show t ≤ j by omega] at hat ⊢; linarith
  have hblock : ∀ s L : ℕ, L ≤ j → 0 < L →
      ∑ r₁ ∈ Finset.range L, (RatFunc.X : RatFunc K) ^
          (((s * j + r₁) / j + ((s * j + r₁) % j + 1) / 2) * (h * a) + (s * j + r₁) * d) =
        (RatFunc.X : RatFunc K) ^ ((h * a + j * d) * s) +
          (RatFunc.X : RatFunc K) ^ ((h * a + j * d) * s) *
            ∑ r₁ ∈ Finset.Ico 1 L, (RatFunc.X : RatFunc K) ^
              (((r₁ + 1) / 2) * (h * a) + r₁ * d) := fun s L hL hL_pos ↦ by
    rw [show Finset.range L = insert 0 (Finset.Ico 1 L) from by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), add_zero, Nat.mul_div_cancel s hj_pos, Nat.mul_mod_left,
      show (s + (0 + 1) / 2) * (h * a) + s * j * d = (h * a + j * d) * s by ring, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_)
    have hr₁_lt : r₁ < j := (Finset.mem_Ico.mp hr₁).2.trans_le hL
    rw [mul_comm s j, Nat.mul_add_div hj_pos, Nat.div_eq_of_lt hr₁_lt, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁_lt,
      show (s + (r₁ + 1) / 2) * (h * a) + (j * s + r₁) * d =
        (h * a + j * d) * s + ((r₁ + 1) / 2 * (h * a) + r₁ * d) by ring, pow_add]
  rw [show Finset.range a = Finset.range ((k - 1) * j + (j - t)) by rw [ha_split],
    Finset.sum_range_add, sum_range_mul_eq,
    Finset.sum_congr rfl (fun s _ ↦ hblock s j le_rfl hj_pos),
    hblock (k - 1) (j - t) (Nat.sub_le j t) (by omega), Finset.sum_add_distrib, ← Finset.sum_mul,
    add_assoc, add_left_comm _ ((RatFunc.X : RatFunc K) ^ ((h * a + j * d) * (k - 1))),
    ← add_assoc _ ((RatFunc.X : RatFunc K) ^ ((h * a + j * d) * (k - 1))),
    show ∑ s ∈ Finset.range (k - 1), (RatFunc.X : RatFunc K) ^ ((h * a + j * d) * s) +
        (RatFunc.X : RatFunc K) ^ ((h * a + j * d) * (k - 1)) =
        ∑ s ∈ Finset.range k, (RatFunc.X : RatFunc K) ^ ((h * a + j * d) * s) by
      rw [show Finset.range k = Finset.range ((k - 1) + 1) by rw [Nat.sub_add_cancel hk],
        Finset.sum_range_succ],
    sum_range_ratFunc_X_pow hh_pos, sum_range_ratFunc_X_pow hh_pos]; ring

private lemma ratFunc_X_mul_tail_pow {K : Type*} [Field K] (a j h d k c : ℕ) (hk : 1 ≤ k) :
    (RatFunc.X : RatFunc K) ^ ((h * a + j * d) * (k - 1)) *
        (RatFunc.X : RatFunc K) ^ (h * a + c * d) =
      (RatFunc.X : RatFunc K) ^ (k * h * a + ((k - 1) * j + c) * d) := by
  rw [← pow_add]; congr 1; zify [hk]; ring

private lemma ratFunc_X_mul_tail_even {K : Type*} [Field K] {a j h d k t : ℕ}
    (hpos : 0 < h * a + 2 * d) (hk : 1 ≤ k) :
    (RatFunc.X : RatFunc K) ^ ((h * a + j * d) * (k - 1)) *
        ((1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * (j - t - 1) / 2)) *
            ((RatFunc.X : RatFunc K) ^ (h * a + d) + (RatFunc.X : RatFunc K) ^ (h * a + 2 * d)) /
          (1 - (RatFunc.X : RatFunc K) ^ (h * a + 2 * d))) =
      (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * (j - t - 1) / 2)) *
          ((RatFunc.X : RatFunc K) ^ (k * h * a + ((k - 1) * j + 1) * d) +
            (RatFunc.X : RatFunc K) ^ (k * h * a + ((k - 1) * j + 2) * d)) /
        (1 - (RatFunc.X : RatFunc K) ^ (h * a + 2 * d)) := by
  have hp1 := ratFunc_X_mul_tail_pow (K := K) a j h d k 1 hk; simp only [one_mul] at hp1
  have hp2 := ratFunc_X_mul_tail_pow (K := K) a j h d k 2 hk
  field_simp [one_sub_ratFunc_X_pow_ne_zero (K := K) hpos]
  linear_combination (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * (j - t - 1) / 2)) *
    (hp1 + hp2)

private lemma ratFunc_X_mul_tail_odd {K : Type*} [Field K] {a j h d k t : ℕ}
    (hpos : 0 < h * a + 2 * d) (hk : 1 ≤ k) :
    (RatFunc.X : RatFunc K) ^ ((h * a + j * d) * (k - 1)) *
        (((RatFunc.X : RatFunc K) ^ (h * a + d) *
              (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * (j - t) / 2)) +
            (RatFunc.X : RatFunc K) ^ (h * a + 2 * d) *
              (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * (j - t - 2) / 2))) /
          (1 - (RatFunc.X : RatFunc K) ^ (h * a + 2 * d))) =
      (RatFunc.X : RatFunc K) ^ (k * h * a + ((k - 1) * j + 1) * d) *
          (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * (j - t) / 2)) /
          (1 - (RatFunc.X : RatFunc K) ^ (h * a + 2 * d)) +
        (RatFunc.X : RatFunc K) ^ (k * h * a + ((k - 1) * j + 2) * d) *
          (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * (j - t - 2) / 2)) /
          (1 - (RatFunc.X : RatFunc K) ^ (h * a + 2 * d)) := by
  have hp1 := ratFunc_X_mul_tail_pow (K := K) a j h d k 1 hk; simp only [one_mul] at hp1
  have hp2 := ratFunc_X_mul_tail_pow (K := K) a j h d k 2 hk
  field_simp [one_sub_ratFunc_X_pow_ne_zero (K := K) hpos]
  linear_combination (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * (j - t) / 2)) * hp1 +
    (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * (j - t - 2) / 2)) * hp2

/-- Repaired rational-function identity for the Apéry polynomial of
`A = (a, ha + d, ha + 2d, ha + jd)` in `RatFunc K` when `j - 1` is even and `t` is even. -/
theorem aperyPolynomial_closure_one_two_j_of_even_even {K : Type*} [Field K] {a j h d k t : ℕ}
    (ha : 2 ≤ a) (hj : 4 ≤ j) (had : a.Coprime d) (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j)
    (hcond : 0 ≤ (h : ℤ) * k + d - h * ((t + 1) / 2 : ℕ))
    (hj_par : Even (j - 1)) (ht_par : Even t) :
    algebraMap K[X] (RatFunc K)
    ((AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a +
      j * d} : Set ℕ)).aperyPolynomial K a) =
      (1 - (RatFunc.X : RatFunc K) ^ ((h * a + j * d) * k)) /
          (1 - (RatFunc.X : RatFunc K) ^ (h * a + j * d)) +
        (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * (j - 1) / 2)) *
            (1 - (RatFunc.X : RatFunc K) ^ ((h * a + j * d) * (k - 1))) *
            ((RatFunc.X : RatFunc K) ^ (h * a + d) + (RatFunc.X : RatFunc K) ^ (h * a + 2 * d)) /
          ((1 - (RatFunc.X : RatFunc K) ^ (h * a + 2 * d)) *
            (1 - (RatFunc.X : RatFunc K) ^ (h * a + j * d))) +
        (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * (j - t - 1) / 2)) *
            ((RatFunc.X : RatFunc K) ^ (k * h * a + ((k - 1) * j + 1) * d) +
              (RatFunc.X : RatFunc K) ^ (k * h * a + ((k - 1) * j + 2) * d)) /
          (1 - (RatFunc.X : RatFunc K) ^ (h * a + 2 * d)) := by
  have hd_pos := pos_of_two_le_coprime ha had; have hpos : 0 < h * a + 2 * d := by positivity
  obtain ⟨p, hp⟩ := hj_par; obtain ⟨q, hq⟩ :=
    ht_par; rw [aperyPolynomial_one_two_j_ratFunc_base ha hj had hk ht hat hcond,
    sum_Ico_one_two_j_even hpos (by omega) ⟨p, hp⟩,
    sum_Ico_one_two_j_even hpos (by omega) ⟨p - q, by omega⟩, ratFunc_X_mul_tail_even hpos hk]
  field_simp [one_sub_ratFunc_X_pow_ne_zero (K := K) (by positivity : 0 < h * a + j * d),
    one_sub_ratFunc_X_pow_ne_zero (K := K) hpos]

/-- Repaired rational-function identity for the Apéry polynomial of
`A = (a, ha + d, ha + 2d, ha + jd)` in `RatFunc K` when `j - 1` is even and `t` is odd. -/
theorem aperyPolynomial_closure_one_two_j_of_even_odd {K : Type*} [Field K] {a j h d k t : ℕ}
    (ha : 2 ≤ a) (hj : 4 ≤ j) (had : a.Coprime d) (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j)
    (hcond : 0 ≤ (h : ℤ) * k + d - h * ((t + 1) / 2 : ℕ))
    (hj_par : Even (j - 1)) (ht_par : Odd t) :
    algebraMap K[X] (RatFunc K)
    ((AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a +
      j * d} : Set ℕ)).aperyPolynomial K a) =
      (1 - (RatFunc.X : RatFunc K) ^ ((h * a + j * d) * k)) /
          (1 - (RatFunc.X : RatFunc K) ^ (h * a + j * d)) +
        (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * (j - 1) / 2)) *
            (1 - (RatFunc.X : RatFunc K) ^ ((h * a + j * d) * (k - 1))) *
            ((RatFunc.X : RatFunc K) ^ (h * a + d) + (RatFunc.X : RatFunc K) ^ (h * a + 2 * d)) /
          ((1 - (RatFunc.X : RatFunc K) ^ (h * a + 2 * d)) *
            (1 - (RatFunc.X : RatFunc K) ^ (h * a + j * d))) +
        (RatFunc.X : RatFunc K) ^ (k * h * a + ((k - 1) * j + 1) * d) *
            (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * (j - t) / 2)) /
            (1 - (RatFunc.X : RatFunc K) ^ (h * a + 2 * d)) +
          (RatFunc.X : RatFunc K) ^ (k * h * a + ((k - 1) * j + 2) * d) *
            (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * (j - t - 2) / 2)) /
            (1 - (RatFunc.X : RatFunc K) ^ (h * a + 2 * d)) := by
  have hd_pos := pos_of_two_le_coprime ha had; have hpos : 0 < h * a + 2 * d := by positivity
  obtain ⟨p, hp⟩ := hj_par; obtain ⟨q, hq⟩ :=
    ht_par; rw [aperyPolynomial_one_two_j_ratFunc_base ha hj had hk ht hat hcond,
    sum_Ico_one_two_j_even hpos (by omega) ⟨p, hp⟩,
    sum_Ico_one_two_j_odd hpos (by omega) ⟨p - q - 1, by omega⟩, ratFunc_X_mul_tail_odd hpos hk]
  field_simp [one_sub_ratFunc_X_pow_ne_zero (K := K) (by positivity : 0 < h * a + j * d),
    one_sub_ratFunc_X_pow_ne_zero (K := K) hpos]; ring

/-- Repaired rational-function identity for the Apéry polynomial of
`A = (a, ha + d, ha + 2d, ha + jd)` in `RatFunc K` when `j - 1` is odd and `t` is odd. -/
theorem aperyPolynomial_closure_one_two_j_of_odd_odd {K : Type*} [Field K] {a j h d k t : ℕ}
    (ha : 2 ≤ a) (hj : 4 ≤ j) (had : a.Coprime d) (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j)
    (hcond : 0 ≤ (h : ℤ) * k + d - h * ((t + 1) / 2 : ℕ))
    (hj_par : Odd (j - 1)) (ht_par : Odd t) :
    algebraMap K[X] (RatFunc K)
    ((AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a +
      j * d} : Set ℕ)).aperyPolynomial K a) =
      (1 - (RatFunc.X : RatFunc K) ^ ((h * a + j * d) * k)) /
          (1 - (RatFunc.X : RatFunc K) ^ (h * a + j * d)) +
        (1 - (RatFunc.X : RatFunc K) ^ ((h * a + j * d) * (k - 1))) *
            ((RatFunc.X : RatFunc K) ^ (h * a + d) *
                (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * j / 2)) +
              (RatFunc.X : RatFunc K) ^ (h * a + 2 * d) *
                (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * (j - 2) / 2))) /
          ((1 - (RatFunc.X : RatFunc K) ^ (h * a + 2 * d)) *
            (1 - (RatFunc.X : RatFunc K) ^ (h * a + j * d))) +
        (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * (j - t - 1) / 2)) *
            ((RatFunc.X : RatFunc K) ^ (k * h * a + ((k - 1) * j + 1) * d) +
              (RatFunc.X : RatFunc K) ^ (k * h * a + ((k - 1) * j + 2) * d)) /
          (1 - (RatFunc.X : RatFunc K) ^ (h * a + 2 * d)) := by
  have hd_pos := pos_of_two_le_coprime ha had; have hpos : 0 < h * a + 2 * d := by positivity
  obtain ⟨p, hp⟩ := hj_par; obtain ⟨q, hq⟩ :=
    ht_par; rw [aperyPolynomial_one_two_j_ratFunc_base ha hj had hk ht hat hcond,
    sum_Ico_one_two_j_odd hpos (by omega) ⟨p, hp⟩,
    sum_Ico_one_two_j_even hpos (by omega) ⟨p - q, by omega⟩, ratFunc_X_mul_tail_even hpos hk]
  field_simp [one_sub_ratFunc_X_pow_ne_zero (K := K) (by positivity : 0 < h * a + j * d),
    one_sub_ratFunc_X_pow_ne_zero (K := K) hpos]

/-- Repaired rational-function identity for the Apéry polynomial of
`A = (a, ha + d, ha + 2d, ha + jd)` in `RatFunc K` when `j - 1` is odd and `t` is even. -/
theorem aperyPolynomial_closure_one_two_j_of_odd_even {K : Type*} [Field K] {a j h d k t : ℕ}
    (ha : 2 ≤ a) (hj : 4 ≤ j) (had : a.Coprime d) (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j)
    (hcond : 0 ≤ (h : ℤ) * k + d - h * ((t + 1) / 2 : ℕ))
    (hj_par : Odd (j - 1)) (ht_par : Even t) :
    algebraMap K[X] (RatFunc K)
    ((AddSubmonoid.closure ({a, h * a + d, h * a + 2 * d, h * a +
      j * d} : Set ℕ)).aperyPolynomial K a) =
      (1 - (RatFunc.X : RatFunc K) ^ ((h * a + j * d) * k)) /
          (1 - (RatFunc.X : RatFunc K) ^ (h * a + j * d)) +
        (1 - (RatFunc.X : RatFunc K) ^ ((h * a + j * d) * (k - 1))) *
            ((RatFunc.X : RatFunc K) ^ (h * a + d) *
                (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * j / 2)) +
              (RatFunc.X : RatFunc K) ^ (h * a + 2 * d) *
                (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * (j - 2) / 2))) /
          ((1 - (RatFunc.X : RatFunc K) ^ (h * a + 2 * d)) *
            (1 - (RatFunc.X : RatFunc K) ^ (h * a + j * d))) +
        (RatFunc.X : RatFunc K) ^ (k * h * a + ((k - 1) * j + 1) * d) *
            (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * (j - t) / 2)) /
            (1 - (RatFunc.X : RatFunc K) ^ (h * a + 2 * d)) +
          (RatFunc.X : RatFunc K) ^ (k * h * a + ((k - 1) * j + 2) * d) *
            (1 - (RatFunc.X : RatFunc K) ^ ((h * a + 2 * d) * (j - t - 2) / 2)) /
            (1 - (RatFunc.X : RatFunc K) ^ (h * a + 2 * d)) := by
  have hd_pos := pos_of_two_le_coprime ha had; have hpos : 0 < h * a + 2 * d := by positivity
  obtain ⟨p, hp⟩ := hj_par; obtain ⟨q, hq⟩ :=
    ht_par; rw [aperyPolynomial_one_two_j_ratFunc_base ha hj had hk ht hat hcond,
    sum_Ico_one_two_j_odd hpos (by omega) ⟨p, hp⟩,
    sum_Ico_one_two_j_odd hpos (by omega) ⟨p - q, by omega⟩, ratFunc_X_mul_tail_odd hpos hk]
  field_simp [one_sub_ratFunc_X_pow_ne_zero (K := K) (by positivity : 0 < h * a + j * d),
    one_sub_ratFunc_X_pow_ne_zero (K := K) hpos]; ring
end CaseOneTwoJ

section CaseSquareShift

private lemma mem_closure_one_a_succ (a M : ℕ) : M ∈ AddSubmonoid.closure (Set.range (![1, a, a +
    1] : Fin 3 → ℕ)) :=
  mem_closure_range_iff.mpr ⟨![M, 0, 0], by simp [Fin.sum_univ_three]⟩

/-- Exact solution of the optimization problem `O_{(1, a, a + 1)}(M)` for `2 ≤ a` and `M : ℕ`:
`optRepCount ![1, a, a + 1] M = 1 + M / (a + 1)` when `¬ (a + 1 ∣ M)` and
`a * (M / (a + 1) + 1) ≤ M`, and `M - a * (M / (a + 1))` otherwise. -/
theorem optRepCount_one_a_succ {a : ℕ} (ha : 2 ≤ a) (M : ℕ) :
    optRepCount ![1, a, a + 1] M =
      if ¬ (a + 1 ∣ M) ∧ a * (M / (a + 1) + 1) ≤ M then
        1 + M / (a + 1)
      else
        M - a * (M / (a + 1)) := by
  have ha0 : 0 < a := (by omega); set s := M / (a + 1); set r₁ := M % (a + 1)
  have hM : M = s * (a + 1) + r₁ := by
    rw [mul_comm s (a + 1)]; exact (Nat.div_add_mod M (a + 1)).symm
  have hr₁ : r₁ < a + 1 := Nat.mod_lt M (by omega)
  refine (optRepCount_eq_iff (mem_closure_one_a_succ a M) _).mpr ?_
  split_ifs with hcond
  · rcases hcond with ⟨hndvd, hge⟩
    have hr₁_pos : 0 < r₁ := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hs_ge : a ≤ s + r₁ := by nlinarith
    refine ⟨⟨![0, a + 1 - r₁, s + r₁ - a], ?_, ?_⟩, ?_⟩
    · simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; zify [show r₁ ≤ a + 1 by omega, hs_ge]
      linarith [show (M : ℤ) = s * (a + 1) + r₁ from by exact_mod_cast hM]
    · simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; omega
    · rintro c ⟨x, hx_sum, rfl⟩
      simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hx_sum ⊢
      have hle : M ≤ (a + 1) * (x 0 + x 1 + x 2) := by nlinarith
      have hslt : s < x 0 + x 1 + x 2 := by nlinarith
      omega
  · have hsub_eq : M - a * s = s + r₁ := Nat.sub_eq_of_eq_add (by linarith)
    rw [hsub_eq]; refine ⟨⟨![r₁, 0, s], ?_, ?_⟩, ?_⟩
    · simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; nlinarith
    · simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; omega
    · rintro c ⟨x, hx_sum, rfl⟩
      simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hx_sum ⊢
      by_cases hdvd : a + 1 ∣ M
      · have hr₁0 : r₁ = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hsl : s ≤ x 0 + x 1 + x 2 := by nlinarith
        omega
      · have hlt : M < a * (s + 1) := by by_contra! hge; exact hcond ⟨hdvd, hge⟩
        have hx12_lt := Nat.lt_of_mul_lt_mul_left (by nlinarith : a * (x 1 + x 2) < a * (s + 1))
        have hid : (x 0 + x 1 + x 2) + a * (x 1 + x 2) = a * s + (s + r₁) + x 1 := by nlinarith
        have hax := Nat.mul_le_mul_left a (Nat.lt_succ_iff.mp hx12_lt); linarith

private lemma setGcd_sq_shift_eq_one {a h d : ℕ} (had : a.Coprime d) :
    Nat.setGcd (insert (a ^ 2) (Set.range (fun i : Fin 3 ↦ h * a ^ 2 + d * ![1, a, a + 1] i))) =
      1 :=
  setGcd_eq_one_of_mem (h := h) (d := d) (Set.mem_insert (a ^ 2) _)
    (Set.mem_insert_of_mem (a ^ 2) ⟨0, by simp⟩) (had.pow_left 2)

private lemma mem_closure_sq_shift_gen (a h d : ℕ) :
    a ^ 2 ∈ AddSubmonoid.closure ({a ^ 2, h * a ^ 2 + d, h * a ^ 2 + a * d,
      h * a ^ 2 + (a + 1) * d} : Set ℕ) := subset_closure (Set.mem_insert (a ^ 2) _)

private lemma closure_sq_shift_eq (a h d : ℕ) :
    AddSubmonoid.closure ({a ^ 2, h * a ^ 2 + d, h * a ^ 2 + a * d, h * a ^ 2 + (a +
      1) * d} : Set ℕ) =
      AddSubmonoid.closure (insert (a ^ 2) (Set.range (fun i : Fin 3 ↦ h * a ^ 2 + d * ![1, a, a +
        1] i))) := by
  simpa using closure_three_shift_eq (a ^ 2) h d 1 a (a + 1)

private lemma isNumericalSemigroup_sq_shift {a h d : ℕ} (had : a.Coprime d) :
    (AddSubmonoid.closure ({a ^ 2, h * a ^ 2 + d, h * a ^ 2 + a * d,
        h * a ^ 2 + (a + 1) * d} : Set ℕ)).IsNumericalSemigroup := by
  rw [closure_sq_shift_eq, isNumericalSemigroup_closure_iff]; exact setGcd_sq_shift_eq_one had

private lemma monotone_sq_shift {a h d r : ℕ} (ha : 1 < a) :
    Monotone (fun m : ℕ ↦
      optRepCount ![1, a, a + 1] (m * a ^ 2 + r) * (h * a ^ 2) + (m * a ^ 2 + r) * d) := by
  have ha1 : 0 < a + 1 := (by omega); refine monotone_nat_of_le_succ fun m ↦ ?_
  set M := m * a ^ 2 + r; rw [show (m + 1) * a ^ 2 + r = M + a ^ 2 by ring]
  have hopt_le : optRepCount ![1, a, a + 1] M ≤ optRepCount ![1, a, a + 1] (M + a ^ 2) := by
    rw [optRepCount_one_a_succ ha, optRepCount_one_a_succ ha]
    set s := M / (a + 1); set r₁ := M % (a + 1)
    have hM_eq : M = s * (a + 1) + r₁ := by
      rw [mul_comm s (a + 1)]; exact (Nat.div_add_mod M (a + 1)).symm
    have hM' : M = (s + r₁) + a * s := (by linarith); have hM_sub : M - a * s = s + r₁ :=
      Nat.sub_eq_of_eq_add hM'
    have hr₁ : r₁ < a + 1 := Nat.mod_lt M ha1
    have hLHS_le : (if ¬ (a + 1 ∣ M) ∧ a * (s + 1) ≤ M then 1 + s else M - a * s) ≤ s + a := by
      split_ifs <;> omega
    rcases Nat.eq_zero_or_pos r₁ with hr₁0 | hr₁_pos
    · have ha2_eq : M + a ^ 2 = (s + a - 1) * (a + 1) + 1 := by
        zify [show 1 ≤ s + a by omega]
        linarith [show (M : ℤ) = s * (a + 1) + r₁ from by exact_mod_cast hM_eq,
          show (r₁ : ℤ) = 0 from by exact_mod_cast hr₁0]
      have hdiv' : (M + a ^ 2) / (a + 1) = s + a - 1 := by
        rw [ha2_eq, mul_comm (s + a - 1) (a + 1), Nat.mul_add_div ha1,
          Nat.div_eq_of_lt (by omega : 1 < a + 1), add_zero]
      have hLHS' : (if ¬ (a + 1 ∣ M) ∧ a * (s + 1) ≤ M then 1 + s else M - a * s) ≤ s := by
        split_ifs with hL; exacts [absurd (Nat.dvd_of_mod_eq_zero hr₁0) hL.1, by omega]
      have ha2_sub : M + a ^ 2 - a * (s + a - 1) = s + a := Nat.sub_eq_of_eq_add (by
        zify [show 1 ≤ s + a by omega]; linarith)
      rw [hdiv']; split_ifs <;> omega
    · by_cases hr₁a : r₁ = a
      · have ha2_eq : M + a ^ 2 = (s + a) * (a + 1) := by nlinarith
        have hdiv' : (M + a ^ 2) / (a + 1) = s + a := by rw [ha2_eq, Nat.mul_div_cancel _ ha1]
        have hdvd' : a + 1 ∣ M + a ^ 2 := ⟨s + a, by rw [ha2_eq, mul_comm]⟩
        have ha2_sub : M + a ^ 2 - a * (s + a) = s + a := Nat.sub_eq_of_eq_add (by linarith)
        rw [hdiv']; refine hLHS_le.trans ?_
        split_ifs with hR
        · exact absurd hdvd' hR.1
        · rw [ha2_sub]
      · have ha2_eq : M + a ^ 2 = (s + a - 1) * (a + 1) + (r₁ + 1) := by
          zify [show 1 ≤ s + a by omega]
          linarith [show (M : ℤ) = s * (a + 1) + r₁ from by exact_mod_cast hM_eq]
        have hdiv' : (M + a ^ 2) / (a + 1) = s + a - 1 := by
          rw [ha2_eq, mul_comm (s + a - 1) (a + 1), Nat.mul_add_div ha1,
            Nat.div_eq_of_lt (by omega : r₁ + 1 < a + 1), add_zero]
        have ha2_sub : M + a ^ 2 - a * (s + a - 1) = s + a + r₁ := Nat.sub_eq_of_eq_add (by
          zify [show 1 ≤ s + a by omega]; linarith)
        rw [hdiv']; exact hLHS_le.trans (by split_ifs <;> omega)
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hopt_le) (Nat.mul_le_mul_right _ (by omega))

/-- Two-branch Apéry minima for `A = (a^2, ha^2 + d, ha^2 + ad, ha^2 + (a + 1)d)` when
`1 < a`, `a.Coprime d`, and `r < a^2`. -/
theorem aperyMin_closure_sq_shift {a h d r : ℕ} (ha : 1 < a) (had : a.Coprime d)
    (hr : r < a ^ 2) :
    (AddSubmonoid.closure ({a ^ 2, h * a ^ 2 + d, h * a ^ 2 + a * d,
        h * a ^ 2 + (a + 1) * d} : Set ℕ)).aperyMin (a ^ 2) (d * r) =
      if r % (a + 1) ≠ 0 ∧ a - r / (a + 1) ≤ r % (a + 1) then
        (r / (a + 1) + 1) * (h * a ^ 2) + r * d
      else
        (r / (a + 1) + r % (a + 1)) * (h * a ^ 2) + r * d := by
  have ha2_pos : 0 < a ^ 2 := (by positivity); rw [closure_sq_shift_eq,
    aperyMin_shift_eq_base_of_monotone ha2_pos (had.pow_left 2) hr (setGcd_sq_shift_eq_one had)
      (mem_closure_one_a_succ a r) (monotone_sq_shift ha), optRepCount_one_a_succ ha]
  set s := r / (a + 1); set r₁ := r % (a + 1)
  have hr_eq : r = s * (a + 1) + r₁ := by
    rw [mul_comm s (a + 1)]; exact (Nat.div_add_mod r (a + 1)).symm
  have hr' : r = (s + r₁) + a * s := (by linarith)
  have hs_lt : s < a := Nat.lt_of_mul_lt_mul_right (by nlinarith : s * (a + 1) < a * (a + 1))
  have hcond_iff : (¬ (a + 1 ∣ r) ∧ a * (s + 1) ≤ r) ↔ (r₁ ≠ 0 ∧ a - s ≤ r₁) := by
    rw [Nat.dvd_iff_mod_eq_zero]
    refine and_congr Iff.rfl ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩ <;> zify [hs_lt.le] at hle ⊢ <;>
      linarith [show (r : ℤ) = (s + r₁) + a * s from by exact_mod_cast hr']
  have hsub : r - a * s = s + r₁ := Nat.sub_eq_of_eq_add hr'
  split_ifs with hL hR₁ hR₂
  exacts [by ring, absurd (hcond_iff.mp hL) hR₁, absurd (hcond_iff.mpr hR₂) hL, by rw [hsub]]

/-- Frobenius number of `A = (a^2, ha^2 + d, ha^2 + ad, ha^2 + (a + 1)d)` for `1 < a` and
`a.Coprime d`: `g(A) = h * a^3 + (d - h - 1) * a^2 - d`. -/
theorem numericalFrobenius_closure_sq_shift {a h d : ℕ} (ha : 1 < a) (had : a.Coprime d) :
    (AddSubmonoid.closure ({a ^ 2, h * a ^ 2 + d, h * a ^ 2 + a * d,
        h * a ^ 2 + (a + 1) * d} : Set ℕ)).numericalFrobenius =
      (h : ℤ) * a ^ 3 + ((d : ℤ) - h - 1) * a ^ 2 - d := by
  have ha2_pos : 0 < a ^ 2 := (by positivity); have had2 : (a ^ 2).Coprime d := had.pow_left 2
  rw [numericalFrobenius_eq_sup_aperyMin (isNumericalSemigroup_sq_shift had)
    (mem_closure_sq_shift_gen a h d) ha2_pos,
    ← sup_aperyMin_mul _ ha2_pos had2]
  have hsup_eq : (Finset.range (a ^ 2)).sup (fun r ↦
        (AddSubmonoid.closure ({a ^ 2, h * a ^ 2 + d, h * a ^ 2 + a * d,
            h * a ^ 2 + (a + 1) * d} : Set ℕ)).aperyMin (a ^ 2) (d * r)) =
        (a - 1) * (h * a ^ 2) + (a ^ 2 - 1) * d := by
    refine le_antisymm (Finset.sup_le fun r hr ↦ ?_) ?_
    · have hr_lt : r < a ^ 2 := Finset.mem_range.mp hr
      rw [aperyMin_closure_sq_shift ha had hr_lt]
      set s := r / (a + 1); set r₁ := r % (a + 1)
      have hr_eq : r = s * (a + 1) + r₁ := by
        rw [mul_comm s (a + 1)]; exact (Nat.div_add_mod r (a + 1)).symm
      have ha_sq : (a - 1) * (a + 1) + 1 = a ^ 2 := by zify [show 1 ≤ a by omega]; ring
      have hs_le : s ≤ a - 1 := by nlinarith
      split_ifs with hcond
      · have hs_lt : s < a - 1 := by
          by_contra! hge; have := le_antisymm hs_le hge; exact hcond.1 (by nlinarith)
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hs_lt) (Nat.mul_le_mul_right _ (by omega))
      · push Not at hcond
        have hsum_le : s + r₁ ≤ a - 1 := by
          rcases Nat.eq_zero_or_pos r₁ with hr₁0 | hr₁_pos
          · rw [hr₁0, add_zero]; exact hs_le
          · have := hcond hr₁_pos.ne'; omega
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hsum_le) (Nat.mul_le_mul_right _ (by omega))
    · have ha1_pos : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a (by omega)
      have hle := Finset.le_sup (f :=
        fun r ↦ (AddSubmonoid.closure ({a ^ 2, h * a ^ 2 + d, h * a ^ 2 + a * d,
            h * a ^ 2 + (a + 1) * d} : Set ℕ)).aperyMin (a ^ 2) (d * r))
        (Finset.mem_range.mpr (Nat.sub_lt ha2_pos Nat.one_pos))
      rw [aperyMin_closure_sq_shift ha had (Nat.sub_lt ha2_pos Nat.one_pos)] at hle
      have ha_sq : a ^ 2 - 1 = (a - 1) * (a + 1) := by zify [ha1_pos, show 1 ≤ a by omega]; ring
      rw [show (a ^ 2 - 1) / (a + 1) = a - 1 by rw [ha_sq, Nat.mul_div_cancel _ (by omega)],
        show (a ^ 2 - 1) % (a + 1) = 0 by rw [ha_sq, Nat.mul_mod_left]] at hle
      simpa using hle
  rw [hsup_eq]; zify [show 1 ≤ a by omega, Nat.one_le_pow 2 a (by omega)]; ring

private lemma sum_range_sq_shift_decomp {M : Type*} [AddCommMonoid M] {a h d : ℕ}
    (ha : 1 < a) (had : a.Coprime d) (f : ℕ → M) :
    ∑ r ∈ Finset.range (a ^ 2),
        f ((AddSubmonoid.closure ({a ^ 2, h * a ^ 2 + d, h * a ^ 2 + a * d,
            h * a ^ 2 + (a + 1) * d} : Set ℕ)).aperyMin (a ^ 2) (d * r)) =
      ∑ m ∈ Finset.range a, ∑ i ∈ Finset.range (a - m),
          f ((m + i) * h * a ^ 2 + (m * (a + 1) + i) * d) +
        ∑ m ∈ Finset.range (a - 1), ∑ i ∈ Finset.range (m + 1),
          f ((m + 1) * h * a ^ 2 + ((m + 1) * a + i) * d) := by
  let g : ℕ → ℕ := fun r ↦
    if r % (a + 1) ≠ 0 ∧ a - r / (a + 1) ≤ r % (a + 1) then
      (r / (a + 1) + 1) * (h * a ^ 2) + r * d
    else (r / (a + 1) + r % (a + 1)) * (h * a ^ 2) + r * d
  change ∑ r ∈ Finset.range (a ^ 2), _ = _
  rw [Finset.sum_congr rfl fun r hr ↦ by
    rw [aperyMin_closure_sq_shift ha had (Finset.mem_range.mp hr)]]
  have ha2_eq : a ^ 2 = (a - 1) * (a + 1) + 1 := by zify [show 1 ≤ a by omega]; ring
  have ha1 : 0 < a + 1 :=
    (by omega); rw [show Finset.range (a ^ 2) = Finset.range ((a - 1) * (a + 1) + 1) by rw [ha2_eq],
    Finset.sum_range_add, sum_range_mul_eq]
  have hlast : ∑ r ∈ Finset.range 1, f (g ((a - 1) * (a + 1) + r)) =
      f (((a - 1) + 0) * h * a ^ 2 + ((a - 1) * (a + 1) + 0) * d) := by
    rw [Finset.sum_range_one]; dsimp only [g]
    rw [add_zero, Nat.mul_div_cancel _ ha1, Nat.mul_mod_left]; simp [mul_assoc]
  have hmid : ∑ m ∈ Finset.range (a - 1), ∑ r₁ ∈ Finset.range (a + 1), f (g (m * (a + 1) + r₁)) =
      ∑ m ∈ Finset.range (a - 1), ∑ i ∈ Finset.range (a - m),
          f ((m + i) * h * a ^ 2 + (m * (a + 1) + i) * d) +
        ∑ m ∈ Finset.range (a - 1), ∑ i ∈ Finset.range (m + 1),
          f ((m + 1) * h * a ^ 2 + ((m + 1) * a + i) * d) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < a - 1 := Finset.mem_range.mp hm
    rw [show Finset.range (a + 1) = Finset.range ((a - m) + (m + 1)) by
      rw [show (a - m) + (m + 1) = a + 1 by omega], Finset.sum_range_add]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i hi ↦ ?_) (Finset.sum_congr rfl fun i hi ↦ ?_)
    · have hi_lt : i < a - m := Finset.mem_range.mp hi; dsimp only [g]
      rw [show (m * (a + 1) + i) / (a + 1) = m by
          rw [mul_comm m (a + 1), Nat.mul_add_div ha1, Nat.div_eq_of_lt (by omega), add_zero],
        show (m * (a + 1) + i) % (a + 1) = i by
          rw [mul_comm m (a + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)],
        ite_eq_right_iff.mpr (by omega), mul_assoc]
    · have hi_lt : i < m + 1 := Finset.mem_range.mp hi
      have hr₁_lt : a - m + i < a + 1 := by omega
      dsimp only [g]
      rw [show (m * (a + 1) + (a - m + i)) / (a + 1) = m by
          rw [mul_comm m (a + 1), Nat.mul_add_div ha1, Nat.div_eq_of_lt hr₁_lt, add_zero],
        show (m * (a + 1) + (a - m + i)) % (a + 1) = a - m + i by
          rw [mul_comm m (a + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁_lt],
        ite_eq_left_iff.mpr (by omega), mul_assoc,
        show m * (a + 1) + (a - m + i) = (m + 1) * a + i by zify [show m ≤ a by omega]; ring]
  have hfirst : ∑ m ∈ Finset.range a, ∑ i ∈ Finset.range (a - m),
        f ((m + i) * h * a ^ 2 + (m * (a + 1) + i) * d) =
      ∑ m ∈ Finset.range (a - 1), ∑ i ∈ Finset.range (a - m),
          f ((m + i) * h * a ^ 2 + (m * (a + 1) + i) * d) +
        f ((a - 1 + 0) * h * a ^ 2 + ((a - 1) * (a + 1) + 0) * d) := by
    rw [show Finset.range a = Finset.range ((a - 1) + 1) by rw [Nat.sub_add_cancel (by omega)],
      Finset.sum_range_succ, show a - (a - 1) = 1 by omega, Finset.sum_range_one]
  exact (congrArg₂ (· + ·) hmid hlast).trans (by rw [hfirst]; abel)

private lemma sum_aperyMin_sq_shift_rat {a h d : ℕ} (ha : 1 < a) (had : a.Coprime d) :
    ∑ r ∈ Finset.range (a ^ 2),
        ((AddSubmonoid.closure ({a ^ 2, h * a ^ 2 + d, h * a ^ 2 + a * d,
            h * a ^ 2 + (a + 1) * d} : Set ℕ)).aperyMin (a ^ 2) (d * r) : ℚ) =
      2 / 3 * (h : ℚ) * a ^ 5 + 1 / 2 * ((d : ℚ) - h) * a ^ 4 -
        1 / 6 * (h : ℚ) * a ^ 3 - 1 / 2 * (d : ℚ) * a ^ 2 := by
  have hsum := congrArg (Nat.cast : ℕ → ℚ) (sum_range_sq_shift_decomp (h := h) ha had id)
  rw [Nat.cast_add] at hsum; simp only [Nat.cast_sum, id_eq] at hsum
  have h1 : ∀ m ∈ Finset.range a,
      ∑ i ∈ Finset.range (a - m), (((m + i) * h * a ^ 2 + (m * (a + 1) + i) * d : ℕ) : ℚ) =
        ((a : ℚ) * ((h : ℚ) * a ^ 2 + d) * (a - 1) / 2) +
          ((a : ℚ) * h * a ^ 2 + a * (a + 1) * d - ((h : ℚ) * a ^ 2 + d) * (2 * a - 1) / 2) * m +
          (((h : ℚ) * a ^ 2 + d) / 2 - ((h : ℚ) * a ^ 2 + (a + 1) * d)) *
            (m : ℚ) ^ 2 := fun m hm ↦ by
    rw [Finset.sum_congr rfl fun i _ ↦ (by push_cast; ring :
        (((m + i) * h * a ^ 2 + (m * (a + 1) + i) * d : ℕ) : ℚ) =
          ((m : ℚ) * h * a ^ 2 + m * (a + 1) * d) + ((h : ℚ) * a ^ 2 + d) * i),
      sum_range_lin_rat]; push_cast [(Finset.mem_range.mp hm).le]; ring
  have h2 : ∀ m ∈ Finset.range (a - 1),
      ∑ i ∈ Finset.range (m + 1), (((m + 1) * h * a ^ 2 + ((m + 1) * a + i) * d : ℕ) : ℚ) =
        ((h : ℚ) * a ^ 2 + a * d) + (2 * ((h : ℚ) * a ^ 2 + a * d) + (d : ℚ) / 2) * m +
          ((h : ℚ) * a ^ 2 + a * d + (d : ℚ) / 2) * (m : ℚ) ^ 2 := fun m _ ↦ by
    rw [Finset.sum_congr rfl fun i _ ↦ (by push_cast; ring :
        (((m + 1) * h * a ^ 2 + ((m + 1) * a + i) * d : ℕ) : ℚ) =
          (((m : ℚ) + 1) * h * a ^ 2 + ((m : ℚ) + 1) * a * d) + (d : ℚ) * i),
      sum_range_lin_rat]; push_cast; ring
  rw [hsum, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sum_range_id_rat, sum_range_sq_rat]
  push_cast [show 1 ≤ a by omega]; ring

private lemma sum_aperyMin_sq_shift_sq_rat {a h d : ℕ} (ha : 1 < a) (had : a.Coprime d) :
    ∑ r ∈ Finset.range (a ^ 2),
        ((AddSubmonoid.closure ({a ^ 2, h * a ^ 2 + d, h * a ^ 2 + a * d,
            h * a ^ 2 + (a + 1) * d} : Set ℕ)).aperyMin (a ^ 2) (d * r) : ℚ) ^ 2 =
      (a : ℚ) ^ 2 / 12 *
        (6 * (h : ℚ) ^ 2 * a ^ 6 + (9 * d * h - 8 * h ^ 2) * a ^ 5 +
          (4 * d ^ 2 - 5 * d * h) * a ^ 4 + (2 * h ^ 2 - 11 * d * h) * a ^ 3 +
          (5 * d * h - 6 * d ^ 2) * a ^ 2 + 2 * d * h * a + 2 * d ^ 2) := by
  have hsum := congrArg (Nat.cast : ℕ → ℚ)
    (sum_range_sq_shift_decomp (h := h) ha had (fun n ↦ n ^ 2))
  rw [Nat.cast_add] at hsum; simp only [Nat.cast_sum, Nat.cast_pow] at hsum
  set A : ℚ := (h : ℚ) * a ^ 2 + d; set B : ℚ := (h : ℚ) * a ^ 2 + (a + 1) * d
  set C : ℚ := (h : ℚ) * a ^ 2 + a * d
  have h1 : ∀ m ∈ Finset.range a,
      ∑ i ∈ Finset.range (a - m), (((m + i) * h * a ^ 2 + (m * (a + 1) + i) * d : ℕ) : ℚ) ^ 2 =
        (A ^ 2 * a * (a - 1) * (2 * a - 1) / 6) +
          (A * B * a * (a - 1) - A ^ 2 * (6 * a ^ 2 - 6 * a + 1) / 6) * m +
          (B ^ 2 * a - A * B * (2 * a - 1) + A ^ 2 * (2 * a - 1) / 2) * (m : ℚ) ^ 2 +
          (-B ^ 2 + A * B - A ^ 2 / 3) * (m : ℚ) ^ 3 := fun m hm ↦ by
    rw [Finset.sum_congr rfl fun i _ ↦ (by dsimp only [A, B]; push_cast; ring :
        (((m + i) * h * a ^ 2 + (m * (a + 1) + i) * d : ℕ) : ℚ) ^ 2 =
          (B * m) ^ 2 + 2 * (B * m) * A * i + A ^ 2 * (i : ℚ) ^ 2),
      sum_range_quad_rat]; push_cast [(Finset.mem_range.mp hm).le]; ring
  have h2 : ∀ m ∈ Finset.range (a - 1),
      ∑ i ∈ Finset.range (m + 1), (((m + 1) * h * a ^ 2 + ((m + 1) * a + i) * d : ℕ) : ℚ) ^ 2 =
        C ^ 2 + (3 * C ^ 2 + C * d + (d : ℚ) ^ 2 / 6) * m +
          (3 * C ^ 2 + 2 * C * d + (d : ℚ) ^ 2 / 2) * (m : ℚ) ^ 2 +
          (C ^ 2 + C * d + (d : ℚ) ^ 2 / 3) * (m : ℚ) ^ 3 := fun m _ ↦ by
    rw [Finset.sum_congr rfl fun i _ ↦ (by dsimp only [C]; push_cast; ring :
        (((m + 1) * h * a ^ 2 + ((m + 1) * a + i) * d : ℕ) : ℚ) ^ 2 =
          (C * (m + 1)) ^ 2 + 2 * (C * (m + 1)) * d * i + (d : ℚ) ^ 2 * (i : ℚ) ^ 2),
      sum_range_quad_rat]; push_cast; ring
  rw [hsum, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sum_range_id_rat, sum_range_sq_rat, sum_range_cube_rat]
  dsimp only [A, B, C]; push_cast [show 1 ≤ a by omega]; ring

/-- Sylvester number (genus) of `A = (a^2, ha^2 + d, ha^2 + ad, ha^2 + (a + 1)d)` for `1 < a`
and `a.Coprime d`. -/
theorem numericalGenus_closure_sq_shift {a h d : ℕ} (ha : 1 < a) (had : a.Coprime d) :
    ((AddSubmonoid.closure ({a ^ 2, h * a ^ 2 + d, h * a ^ 2 + a * d,
        h * a ^ 2 + (a + 1) * d} : Set ℕ)).numericalGenus : ℚ) =
      2 / 3 * (h : ℚ) * a ^ 3 + 1 / 2 * ((d : ℚ) - h - 1) * a ^ 2 -
        1 / 6 * (h : ℚ) * a + 1 / 2 * (1 - (d : ℚ)) := by
  have ha2_pos : 0 < a ^ 2 :=
    (by positivity); rw [numericalGenus_eq_sum_aperyMin (isNumericalSemigroup_sq_shift had)
    (mem_closure_sq_shift_gen a h d) ha2_pos,
    ← sum_aperyMin_mul _ ha2_pos (had.pow_left 2), sum_aperyMin_sq_shift_rat ha had]
  push_cast; field_simp [(by positivity : (a : ℚ) ≠ 0)]; ring

/-- First gap power sum (Sylvester sum `s(A)`) of
`A = (a^2, ha^2 + d, ha^2 + ad, ha^2 + (a + 1)d)` for `1 < a` and `a.Coprime d`. -/
theorem gapPowerSum_one_closure_sq_shift {a h d : ℕ} (ha : 1 < a) (had : a.Coprime d) :
    ((AddSubmonoid.closure ({a ^ 2, h * a ^ 2 + d, h * a ^ 2 + a * d,
        h * a ^ 2 + (a + 1) * d} : Set ℕ)).gapPowerSum 1 : ℚ) =
      1 / 24 * (6 * (h : ℚ) ^ 2 * a ^ 6 + (9 * d * h - 8 * h ^ 2 - 8 * h) * a ^ 5 +
        (4 * d ^ 2 - 5 * d * h - 6 * d + 6 * h + 2) * a ^ 4 +
        (2 * h ^ 2 - 11 * d * h + 2 * h) * a ^ 3 +
        (5 * d * h - 6 * d ^ 2 + 6 * d) * a ^ 2 + 2 * d * h * a + 2 * d ^ 2 - 2) := by
  have ha2_pos : 0 < a ^ 2 := (by positivity); have had2 : (a ^ 2).Coprime d := had.pow_left 2
  rw [gapPowerSum_one_eq_sum_aperyMin (isNumericalSemigroup_sq_shift had)
    (mem_closure_sq_shift_gen a h d) ha2_pos,
    ← sum_aperyMin_mul _ ha2_pos had2 (fun n : ℕ ↦ (n : ℚ) ^ 2),
    ← sum_aperyMin_mul _ ha2_pos had2 (fun n : ℕ ↦ (n : ℚ)),
    sum_aperyMin_sq_shift_rat ha had, sum_aperyMin_sq_shift_sq_rat ha had]
  push_cast; field_simp [(by positivity : (a : ℚ) ≠ 0)]; ring

/-- Double-sum polynomial formula for the Apéry polynomial of
`A = (a^2, ha^2 + d, ha^2 + ad, ha^2 + (a + 1)d)` over any commutative semiring `R` for
`1 < a` and `a.Coprime d`. -/
theorem aperyPolynomial_closure_sq_shift_eq_sum (R : Type*) [CommSemiring R] {a h d : ℕ}
    (ha : 1 < a) (had : a.Coprime d) :
    (AddSubmonoid.closure ({a ^ 2, h * a ^ 2 + d, h * a ^ 2 + a * d,
        h * a ^ 2 + (a + 1) * d} : Set ℕ)).aperyPolynomial R (a ^ 2) =
      ∑ m ∈ Finset.range a, ∑ i ∈ Finset.range (a - m),
          (Polynomial.X : R[X]) ^ ((m + i) * h * a ^ 2 + (m * (a + 1) + i) * d) +
        ∑ m ∈ Finset.range (a - 1), ∑ i ∈ Finset.range (m + 1),
          (Polynomial.X : R[X]) ^ ((m + 1) * h * a ^ 2 + ((m + 1) * a + i) * d) := by
  have ha2_pos : 0 < a ^ 2 :=
    (by positivity); rw [aperyPolynomial_eq_sum_range R (isNumericalSemigroup_sq_shift had)
    (mem_closure_sq_shift_gen a h d) ha2_pos,
    ← sum_aperyMin_mul _ ha2_pos (had.pow_left 2)]
  exact sum_range_sq_shift_decomp ha had (fun n ↦ (Polynomial.X : R[X]) ^ n)

/-- Four-term rational-function identity for the Apéry polynomial of
`A = (a^2, ha^2 + d, ha^2 + ad, ha^2 + (a + 1)d)` in `RatFunc K` over any field `K` for
`1 < a` and `a.Coprime d`. -/
theorem aperyPolynomial_closure_sq_shift_ratFunc {K : Type*} [Field K] {a h d : ℕ}
    (ha : 1 < a) (had : a.Coprime d) :
    algebraMap K[X] (RatFunc K)
    ((AddSubmonoid.closure ({a ^ 2, h * a ^ 2 + d, h * a ^ 2 + a * d,
        h * a ^ 2 + (a + 1) * d} : Set ℕ)).aperyPolynomial K (a ^ 2)) =
      ((RatFunc.X : RatFunc K) ^ (a * (h * a ^ 2 + a * d + d)) -
          (RatFunc.X : RatFunc K) ^ (a * (h * a ^ 2 + d))) /
          ((1 - (RatFunc.X : RatFunc K) ^ (a * d)) *
            (1 - (RatFunc.X : RatFunc K) ^ (h * a ^ 2 + d))) +
        (1 - (RatFunc.X : RatFunc K) ^ (a * (h * a ^ 2 + a * d + d))) /
          ((1 - (RatFunc.X : RatFunc K) ^ (h * a ^ 2 + d)) *
            (1 - (RatFunc.X : RatFunc K) ^ (h * a ^ 2 + a * d + d))) +
        ((RatFunc.X : RatFunc K) ^ (a * (h * a ^ 2 + a * d + d)) -
          (RatFunc.X : RatFunc K) ^ (h * a ^ 2 + a * d + d)) /
          ((1 - (RatFunc.X : RatFunc K) ^ (h * a ^ 2 + a * d + d)) *
            (1 - (RatFunc.X : RatFunc K) ^ d)) +
        ((RatFunc.X : RatFunc K) ^ (h * a ^ 2 + a * d) -
          (RatFunc.X : RatFunc K) ^ (a ^ 2 * (h * a + d))) /
          ((1 - (RatFunc.X : RatFunc K) ^ (h * a ^ 2 + a * d)) *
            (1 - (RatFunc.X : RatFunc K) ^ d)) := by
  have hd_pos := pos_of_two_le_coprime ha had; have had_pos : 0 < a * d := (by positivity)
  have hB1_pos : 0 < h * a ^ 2 + d := (by positivity); have hC_pos : 0 < h * a ^ 2 + a * d :=
    (by positivity)
  have hA1_pos : 0 < h * a ^ 2 + a * d + d := (by positivity)
  rw [aperyPolynomial_closure_sq_shift_eq_sum K ha had, map_add, map_sum, map_sum,
    add_assoc (_ + _)]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_congr rfl fun m hm ↦ by
        rw [Finset.sum_congr rfl fun i _ ↦ by
            rw [show (m + i) * h * a ^ 2 + (m * (a + 1) + i) * d =
              (h * a ^ 2 + a * d + d) * m + (h * a ^ 2 + d) * i by ring],
          map_sum, sum_ratFunc_geom_mul hB1_pos, mul_sub, mul_one, ← pow_add,
          show (h * a ^ 2 + a * d + d) * m + (h * a ^ 2 + d) * (a - m) =
            a * (h * a ^ 2 + d) + a * d * m by zify [(Finset.mem_range.mp hm).le]; ring, pow_add],
      ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_range_ratFunc_X_pow hA1_pos, sum_range_ratFunc_X_pow had_pos, mul_div_assoc', mul_sub,
      mul_one, ← pow_add, show (h * a ^ 2 + a * d + d) * a = a * (h * a ^ 2 + a * d + d) by ring,
      show a * (h * a ^ 2 + d) + a * d * a = a * (h * a ^ 2 + a * d + d) by ring]
    field_simp [one_sub_ratFunc_X_pow_ne_zero (K := K) hB1_pos,
      one_sub_ratFunc_X_pow_ne_zero (K := K) hA1_pos,
      one_sub_ratFunc_X_pow_ne_zero (K := K) had_pos]; ring
  · rw [Finset.sum_congr rfl fun m _ ↦ by
        rw [Finset.sum_congr rfl fun i _ ↦ by
            rw [show (m + 1) * h * a ^ 2 + ((m + 1) * a + i) * d =
              (h * a ^ 2 + a * d) * (m + 1) + d * i by ring],
          map_sum, sum_ratFunc_geom_mul hd_pos, mul_sub, mul_one, ← pow_add,
          show (h * a ^ 2 + a * d) * (m + 1) + d * (m + 1) =
            (h * a ^ 2 + a * d + d) + (h * a ^ 2 + a * d + d) * m by ring,
          show (h * a ^ 2 + a * d) * (m + 1) =
            (h * a ^ 2 + a * d) + (h * a ^ 2 + a * d) * m by ring,
          pow_add (RatFunc.X : RatFunc K) (h * a ^ 2 + a * d + d),
          pow_add (RatFunc.X : RatFunc K) (h * a ^ 2 + a * d)],
      ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_range_ratFunc_X_pow hC_pos, sum_range_ratFunc_X_pow hA1_pos, mul_div_assoc', mul_sub,
      mul_one, mul_div_assoc', mul_sub, mul_one, ← pow_add, ← pow_add,
      show (h * a ^ 2 + a * d) + (h * a ^ 2 + a * d) * (a - 1) = a ^ 2 * (h * a + d) by
        zify [show 1 ≤ a by omega]; ring,
      show (h * a ^ 2 + a * d + d) + (h * a ^ 2 + a * d + d) * (a - 1) =
        a * (h * a ^ 2 + a * d + d) by zify [show 1 ≤ a by omega]; ring]
    field_simp [one_sub_ratFunc_X_pow_ne_zero (K := K) hd_pos,
      one_sub_ratFunc_X_pow_ne_zero (K := K) hC_pos,
      one_sub_ratFunc_X_pow_ne_zero (K := K) hA1_pos]; ring
end CaseSquareShift

section Witnesses

/-- Positive witness for `A = (5, 6, 7, 9)` (`a = 5, h = 1, d = 1, j = 4, k = 2, t = 3`):
Apéry minima `[0, 6, 7, 13, 9]`, Frobenius number `8`, genus `5`, and `RatFunc ℚ` identity. -/
theorem one_two_j_witness :
    (AddSubmonoid.closure ({5, 6, 7, 9} : Set ℕ)).aperyMin 5 3 = 13 ∧
      (AddSubmonoid.closure ({5, 6, 7, 9} : Set ℕ)).aperyMin 5 4 = 9 ∧
      (AddSubmonoid.closure ({5, 6, 7, 9} : Set ℕ)).numericalFrobenius = 8 ∧
      (AddSubmonoid.closure ({5, 6, 7, 9} : Set ℕ)).numericalGenus = 5 ∧
      algebraMap ℚ[X] (RatFunc ℚ)
          ((AddSubmonoid.closure ({5, 6, 7, 9} : Set ℕ)).aperyPolynomial ℚ 5) =
        1 + (RatFunc.X : RatFunc ℚ) ^ 6 + RatFunc.X ^ 7 + RatFunc.X ^ 9 + RatFunc.X ^ 13 := by
  have hset : ({5, 1 * 5 + 1, 1 * 5 + 2 * 1, 1 * 5 + 4 * 1} : Set ℕ) = {5, 6, 7, 9} := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [hset] using aperyMin_closure_one_two_j (a := 5) (j := 4) (h := 1) (d := 1) (k := 2)
      (t := 3) (r := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · simpa [hset] using aperyMin_closure_one_two_j (a := 5) (j := 4) (h := 1) (d := 1) (k := 2)
      (t := 3) (r := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · have h := numericalFrobenius_closure_one_two_four (a := 5) (by decide); norm_num at h; exact h
  · have h := numericalGenus_closure_one_two_j_of_odd_odd (a := 5) (j := 4) (h := 1) (d := 1)
      (k := 2) (t := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    rw [hset] at h; norm_num at h; exact Nat.cast_injective h
  · have h := aperyPolynomial_closure_one_two_j_of_odd_odd (K := ℚ) (a := 5) (j := 4) (h := 1)
      (d := 1) (k := 2) (t := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    rw [hset] at h; rw [h]; norm_num
    field_simp [one_sub_ratFunc_X_pow_ne_zero (K := ℚ) (n := 7) (by decide),
      one_sub_ratFunc_X_pow_ne_zero (K := ℚ) (n := 9) (by decide)]; ring

/-- Positive witness for `A = (4, 5, 6, 7)` (`a = 2, h = 1, d = 1`): Apéry minima `[0, 5, 6, 7]`,
Frobenius number `3`, genus `3`, first gap power sum `6`, and `RatFunc ℚ` identity. -/
theorem sq_shift_witness :
    (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)).aperyMin 4 2 = 6 ∧
      (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)).numericalFrobenius = 3 ∧
      (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)).numericalGenus = 3 ∧
      (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)).gapPowerSum 1 = 6 ∧
      algebraMap ℚ[X] (RatFunc ℚ)
          ((AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)).aperyPolynomial ℚ 4) =
        1 + (RatFunc.X : RatFunc ℚ) ^ 5 + RatFunc.X ^ 6 + RatFunc.X ^ 7 := by
  have hset : ({2 ^ 2, 1 * 2 ^ 2 + 1, 1 * 2 ^ 2 + 2 * 1,
      1 * 2 ^ 2 + (2 + 1) * 1} : Set ℕ) = {4, 5, 6, 7} := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [hset] using aperyMin_closure_sq_shift (a := 2) (h := 1) (d := 1) (r := 2)
      (by decide) (by decide) (by decide)
  · have h := numericalFrobenius_closure_sq_shift (a := 2) (h := 1) (d := 1) (by decide) (by decide)
    rw [hset] at h; norm_num at h; exact h
  · have h := numericalGenus_closure_sq_shift (a := 2) (h := 1) (d := 1) (by decide) (by decide)
    rw [hset] at h; norm_num at h; exact Nat.cast_injective h
  · have h := gapPowerSum_one_closure_sq_shift (a := 2) (h := 1) (d := 1) (by decide) (by decide)
    rw [hset] at h; norm_num at h; exact Nat.cast_injective h
  · have h := aperyPolynomial_closure_sq_shift_eq_sum ℚ (a := 2) (h := 1) (d := 1) (by decide)
      (by decide)
    rw [hset] at h; norm_num at h; rw [h]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceSub,
      Nat.reduceAdd, zero_mul, add_zero, one_mul, pow_zero, map_add, map_one, map_pow,
      RatFunc.algebraMap_X]; ring

/-- Counterexample showing why `k + 1 - ⌈t / 2⌉ ≥ 0` is insufficient for `(a, ha + d, ha + 2d,
ha + jd)`: for `A = (4, 9, 10, 15)` (`a = 4, j = 7, h = 2, d = 1, k = 1, t = 3`),
`k + 1 - ⌈t / 2⌉ = 0 ≥ 0`, yet `h * k + d - h * ⌈t / 2⌉ = -1 < 0`, `g(A) = 11`, `n(A) = 7`. -/
theorem one_two_j_threshold_sharpness_witness :
    (0 : ℤ) ≤ (1 : ℤ) + 1 - (((3 + 1) / 2 : ℕ) : ℤ) ∧
      (2 : ℤ) * 1 + 1 - 2 * (((3 + 1) / 2 : ℕ) : ℤ) < 0 ∧
      (AddSubmonoid.closure ({4, 9, 10, 15} : Set ℕ)).numericalFrobenius = 11 ∧
      (AddSubmonoid.closure ({4, 9, 10, 15} : Set ℕ)).numericalGenus = 7 := by
  have hmem_iff : ∀ n : ℕ, n ∈ AddSubmonoid.closure ({4, 9, 10, 15} : Set ℕ) ↔
      n ∉ ({1, 2, 3, 5, 6, 7, 11} : Set ℕ) := fun n ↦ by
    rw [show ({4, 9, 10, 15} : Set ℕ) = Set.range ![4, 9, 10, 15] by ext m; simp; tauto,
      mem_closure_range_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hnot ↦ ?_⟩
    · have hv : ∑ i, ![4, 9, 10, 15] i * x i = 4 * x 0 + 9 * x 1 + 10 * x 2 + 15 * x 3 := by
        simp [Fin.sum_univ_four]
      rw [← hx, hv]; rintro (h | h | h | h | h | h | h) <;>
        (have : x 3 = 0 := by omega) <;> (have : x 1 ≤ 1 := by omega) <;> omega
    · by_cases hn12 : n < 12
      · interval_cases n <;> simp at hnot <;>
          first | exact ⟨![0, 0, 0, 0], by decide⟩ | exact ⟨![1, 0, 0, 0], by decide⟩ |
            exact ⟨![2, 0, 0, 0], by decide⟩ | exact ⟨![0, 1, 0, 0], by decide⟩ |
            exact ⟨![0, 0, 1, 0], by decide⟩
      · have hmod := Nat.div_add_mod n 4; have hr : n % 4 < 4 := Nat.mod_lt n (by decide)
        interval_cases hrem : n % 4 <;>
          [refine ⟨![n / 4, 0, 0, 0], ?_⟩; refine ⟨![n / 4 - 2, 1, 0, 0], ?_⟩;
           refine ⟨![n / 4 - 2, 0, 1, 0], ?_⟩; refine ⟨![n / 4 - 3, 0, 0, 1], ?_⟩] <;>
          · simp [Fin.sum_univ_four]; omega
  have hgaps : (AddSubmonoid.closure ({4, 9, 10, 15} : Set ℕ)).numericalGaps =
      {1, 2, 3, 5, 6, 7, 11} := by ext n; rw [mem_numericalGaps, hmem_iff, not_not]
  refine ⟨by decide, by decide, ?_, by rw [numericalGenus_def, hgaps]; norm_num⟩
  rw [show (11 : ℤ) = (11 : ℕ) by rfl, numericalFrobenius_eq_natCast_iff]
  exact ⟨(hmem_iff 11).not.mpr (by simp), fun k hk ↦ (hmem_iff k).mpr (by simp; omega)⟩
end Witnesses
end Papers.arxiv_2303_07149
