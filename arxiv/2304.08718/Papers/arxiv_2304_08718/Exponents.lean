module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yansong Feng, Abderrahmane Nitaj, Yanbin
   Pan, "Generalized Implicit Factorization Problem", arXiv:2304.08718,
   https://arxiv.org/abs/2304.08718, DOI: https://doi.org/10.1007/978-3-031-53368-6_18. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Appendix Combinatorial Sums and Optimization (`arXiv:2304.08718`, Section 3.2 & Appendix A)

Formalizes the combinatorial identities of Appendix A (`main.tex:557-608`) and the asymptotic
determinant optimization of Section 3.2 (`main.tex:413-475`, plus the Section 4 remark without
variable `w` at `main.tex:517`):

- **Appendix A Lemma** (`main.tex:560-562`): `sum_choose_two`, proving
  `∑_{i=0}^n C(i, 2) = C(n + 1, 3)`.
- **Lattice dimension and exponent closed forms** (`main.tex:415-431, 564-608`):
  `gifpDim`, `expX`, `expY`, `expZ`, `expW`, `expN`, `expM` and their exact closed forms,
  the exact cancellation identity `expX m + expM m = m * gifpDim m`, and the Table 2 check
  for `m = 3, s = 2, t = 2` (`table2_check`).
- **Optimization of the asymptotic exponent** (`main.tex:460-475`): `gifpObjective`, its value
  `4α(1 - √α) - γ` at `(σ₀, τ₀) = (√α, 1 - √α)` (`gifpObjective_opt`), global optimality on
  `σ ≥ 0, τ ≤ 1` (`gifpObjective_min`), the `s = 0` bound `2α(2 - √α) - γ` (`gifpObjective_no_w`),
  and existence of finite lattice parameters `(m, s, t)` achieving a strictly negative asymptotic
  slope whenever `γ > 4α(1 - √α)` (`exists_gifp_asymptotic_params`).
-/

public section

namespace Papers.arxiv_2304_08718

/-! ### Appendix A Lemma (`main.tex:560-562`) -/

/-- Appendix A Lemma (`main.tex:560-562`): `∑_{i=0}^n C(i, 2) = C(n + 1, 3)` for every `n : ℕ`. -/
theorem sum_choose_two (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), Nat.choose i 2 = Nat.choose (n + 1) 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (n + 1) 2, add_comm]

/-! ### Lattice Dimension and Determinant Exponents (`main.tex:415-431, 564-608`) -/

/-- Dimension `ω = (m + 1)(m + 2) / 2` of the GIFP lattice (`main.tex:415`). -/
@[expose] def gifpDim (m : ℕ) : ℕ :=
  (m + 1) * (m + 2) / 2

/-- Double sum for the lattice dimension: `∑_{i=0}^m ∑_{j=0}^{m-i} 1 = (m + 1)(m + 2) / 2`
(`main.tex:415`). -/
theorem sum_one_eq_gifpDim (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (m - i + 1), 1) = gifpDim m := by
  have h2 : 2 * (∑ i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (m - i + 1), 1) =
      (m + 1) * (m + 2) := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at ih ⊢
      rw [Finset.sum_range_succ]
      have hshift : ∑ i ∈ Finset.range (m + 1), (m + 1 - i + 1) =
          ∑ i ∈ Finset.range (m + 1), (m - i + 1) + (m + 1) := by
        have hpt : ∀ i ∈ Finset.range (m + 1), m + 1 - i + 1 = (m - i + 1) + 1 := by
          intro i hi
          have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          omega
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          smul_eq_mul, mul_one]
      rw [hshift, Nat.sub_self]
      linarith
  rw [gifpDim]
  omega

/-- Exact doubled form `2 * gifpDim m = (m + 1) * (m + 2)`. -/
theorem two_mul_gifpDim (m : ℕ) : 2 * gifpDim m = (m + 1) * (m + 2) := by
  have h := sum_one_eq_gifpDim m
  have h2 : 2 ∣ (m + 1) * (m + 2) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    · exact ⟨(k + 1) * (2 * k + 3), by ring⟩
  rw [gifpDim]
  exact Nat.mul_div_cancel' h2

/-- Real cast of `gifpDim m = (1 / 2) * (m + 1) * (m + 2)`. -/
theorem gifpDim_cast (m : ℕ) : (gifpDim m : ℝ) = (1 / 2 : ℝ) * (m + 1) * (m + 2) := by
  have h : ((2 * gifpDim m : ℕ) : ℝ) = (((m + 1) * (m + 2) : ℕ) : ℝ) :=
    congrArg Nat.cast (two_mul_gifpDim m)
  push_cast at h
  linarith

/-- Exponent `e_X = ∑_{i=0}^m ∑_{j=0}^{m-i} i` (`main.tex:423`). -/
@[expose] def expX (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (m - i + 1), i

/-- Exponent `e_Y = ∑_{i=0}^m ∑_{j=0}^{m-i} j` (`main.tex:424`). -/
@[expose] def expY (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1), j

/-- Exponent `e_Z = ∑_{i=0}^m ∑_{j=0}^{m-i} (i + j - min(s, i + j))` (`main.tex:425`). -/
@[expose] def expZ (m s : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1), (i + j - min s (i + j))

/-- Exponent `e_W = ∑_{i=0}^m ∑_{j=0}^{m-i} (s - min(s, i + j))` (`main.tex:427`). -/
@[expose] def expW (m s : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1), (s - min s (i + j))

/-- Exponent `e_N = ∑_{i=0}^m ∑_{j=0}^{m-i} max(t - i, 0)` (`main.tex:429`). -/
@[expose] def expN (m t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (m - i + 1), (t - i)

/-- Exponent `e_M = ∑_{i=0}^m ∑_{j=0}^{m-i} (m - i)` (`main.tex:430`). -/
@[expose] def expM (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (m - i + 1), (m - i)

private theorem two_mul_sum_range_succ (n : ℕ) :
    2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Closed form `6 * e_X = m * (m + 1) * (m + 2)` (`main.tex:423, 566-570`). -/
theorem six_mul_expX (m : ℕ) : 6 * expX m = m * (m + 1) * (m + 2) := by
  induction m with
  | zero => simp [expX]
  | succ m ih =>
    rw [expX, Finset.sum_range_succ]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.sub_self, zero_add, one_mul]
    have hsplit : ∑ i ∈ Finset.range (m + 1), (m + 1 - i + 1) * i =
        expX m + ∑ i ∈ Finset.range (m + 1), i := by
      rw [expX]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : m + 1 - i + 1 = (m - i + 1) + 1 := by omega
      rw [hsub, add_mul, one_mul]
    rw [hsplit]
    have hsum := two_mul_sum_range_succ m
    nlinarith

/-- Real cast `e_X = (1 / 6) * m * (m + 1) * (m + 2)` (`main.tex:423`). -/
theorem expX_cast (m : ℕ) : (expX m : ℝ) = (1 / 6 : ℝ) * m * (m + 1) * (m + 2) := by
  have h : ((6 * expX m : ℕ) : ℝ) = ((m * (m + 1) * (m + 2) : ℕ) : ℝ) :=
    congrArg Nat.cast (six_mul_expX m)
  push_cast at h
  linarith

/-- Closed form `6 * e_Y = m * (m + 1) * (m + 2)` (`main.tex:424, 573`). -/
theorem six_mul_expY (m : ℕ) : 6 * expY m = m * (m + 1) * (m + 2) := by
  induction m with
  | zero => simp [expY]
  | succ m ih =>
    rw [expY, Finset.sum_range_succ]
    simp only [Nat.sub_self, zero_add, Finset.sum_range_one, add_zero]
    have hsplit : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1 - i + 1), j =
        expY m + ∑ i ∈ Finset.range (m + 1), (m + 1 - i) := by
      rw [expY, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : m + 1 - i + 1 = (m - i + 1) + 1 := by omega
      rw [hsub, Finset.sum_range_succ]
      have hsub2 : m - i + 1 = m + 1 - i := by omega
      rw [hsub2]
    have hrev : 2 * ∑ i ∈ Finset.range (m + 1), (m + 1 - i) = (m + 1) * (m + 2) := by
      have h1 : ∑ i ∈ Finset.range (m + 1), (m + 1 - i) =
          ∑ i ∈ Finset.range (m + 1), (m - i + 1) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        omega
      have h2 := sum_one_eq_gifpDim m
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h2
      rw [h1, h2, two_mul_gifpDim]
    rw [hsplit]
    nlinarith

/-- Symmetry `e_Y = e_X` (`main.tex:573`). -/
theorem expY_eq_expX (m : ℕ) : expY m = expX m := by
  have hx := six_mul_expX m
  have hy := six_mul_expY m
  omega

/-- Real cast `e_Y = (1 / 6) * m * (m + 1) * (m + 2)` (`main.tex:424`). -/
theorem expY_cast (m : ℕ) : (expY m : ℝ) = (1 / 6 : ℝ) * m * (m + 1) * (m + 2) := by
  rw [expY_eq_expX, expX_cast]

/-- Exact sum identity `e_X + e_M = m * gifpDim m`. -/
theorem expX_add_expM (m : ℕ) : expX m + expM m = m * gifpDim m := by
  rw [expX, expM, ← Finset.sum_add_distrib]
  have h1 : ∑ i ∈ Finset.range (m + 1),
      ((∑ _j ∈ Finset.range (m - i + 1), i) + ∑ _j ∈ Finset.range (m - i + 1), (m - i)) =
      ∑ i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (m - i + 1), m := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    omega
  rw [h1]
  have h2 := sum_one_eq_gifpDim m
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h2
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [← Finset.sum_mul, h2, mul_comm]

/-- Closed form `3 * e_M = m * (m + 1) * (m + 2)` (`main.tex:430, 607`). -/
theorem three_mul_expM (m : ℕ) : 3 * expM m = m * (m + 1) * (m + 2) := by
  have h1 := expX_add_expM m
  have h2 := six_mul_expX m
  have h3 := two_mul_gifpDim m
  nlinarith

/-- Real cast `e_M = (1 / 3) * m * (m + 1) * (m + 2)` (`main.tex:430`). -/
theorem expM_cast (m : ℕ) : (expM m : ℝ) = (1 / 3 : ℝ) * m * (m + 1) * (m + 2) := by
  have h : ((3 * expM m : ℕ) : ℝ) = ((m * (m + 1) * (m + 2) : ℕ) : ℝ) :=
    congrArg Nat.cast (three_mul_expM m)
  push_cast at h
  linarith

private theorem expW_succ_of_le {m s : ℕ} (hs : s ≤ m) : expW (m + 1) s = expW m s := by
  rw [expW, expW, Finset.sum_range_succ]
  have hlast : ∑ j ∈ Finset.range (m + 1 - (m + 1) + 1), (s - min s (m + 1 + j)) = 0 := by
    simp only [Nat.sub_self, zero_add, Finset.sum_range_one, add_zero]
    omega
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : m + 1 - i + 1 = (m - i + 1) + 1 := by omega
  rw [hsub, Finset.sum_range_succ]
  have htail : s - min s (i + (m - i + 1)) = 0 := by omega
  rw [htail, add_zero]

private theorem expW_self_add (s : ℕ) : expW s s + expX s + expY s = s * gifpDim s := by
  rw [expW, expX, expY, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have h1 : ∑ i ∈ Finset.range (s + 1),
      (((∑ j ∈ Finset.range (s - i + 1), (s - min s (i + j))) +
        ∑ _j ∈ Finset.range (s - i + 1), i) +
        ∑ j ∈ Finset.range (s - i + 1), j) =
      ∑ i ∈ Finset.range (s + 1), ∑ _j ∈ Finset.range (s - i + 1), s := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hi' : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ s - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    omega
  rw [h1]
  have h2 := sum_one_eq_gifpDim s
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h2
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [← Finset.sum_mul, h2, mul_comm]

/-- Closed form `6 * e_W = s * (s + 1) * (s + 2)` for `s ≤ m` (`main.tex:427, 590-594`). -/
theorem six_mul_expW {m s : ℕ} (hs : s ≤ m) : 6 * expW m s = s * (s + 1) * (s + 2) := by
  have heq : expW m s = expW s s := by
    induction m with
    | zero =>
      have : s = 0 := Nat.eq_zero_of_le_zero hs
      subst this; rfl
    | succ m ih =>
      rcases eq_or_lt_of_le hs with rfl | hlt
      · rfl
      · rw [expW_succ_of_le (Nat.lt_succ_iff.mp hlt), ih (Nat.lt_succ_iff.mp hlt)]
  rw [heq]
  have hsum := expW_self_add s
  have hx := six_mul_expX s
  have hy := six_mul_expY s
  have hd := two_mul_gifpDim s
  nlinarith

/-- Real cast `e_W = (1 / 6) * s * (s + 1) * (s + 2)` for `s ≤ m` (`main.tex:427`). -/
theorem expW_cast {m s : ℕ} (hs : s ≤ m) :
    (expW m s : ℝ) = (1 / 6 : ℝ) * s * (s + 1) * (s + 2) := by
  have h : ((6 * expW m s : ℕ) : ℝ) = ((s * (s + 1) * (s + 2) : ℕ) : ℝ) :=
    congrArg Nat.cast (six_mul_expW hs)
  push_cast at h
  linarith

/-- Exact `ℕ`-identity linking `e_Z`, `e_X`, `e_Y`, `e_W`, and `gifpDim`:
`e_Z + s * gifpDim m = e_X + e_Y + e_W`. -/
theorem expZ_add_mul_dim (m s : ℕ) :
    expZ m s + s * gifpDim m = expX m + expY m + expW m s := by
  have hdim : s * gifpDim m =
      ∑ i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (m - i + 1), s := by
    have h := sum_one_eq_gifpDim m
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [← Finset.sum_mul, h, mul_comm]
  rw [expZ, expX, expY, expW, hdim, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  omega

/-- Closed form for `e_Z` (`main.tex:425-426, 585`) for `s ≤ m`:
`e_Z = (1/3) m(m+1)(m+2) + (1/6) s(s+1)(s+2) - (1/2) s(m+1)(m+2)`. -/
theorem expZ_cast {m s : ℕ} (hs : s ≤ m) :
    (expZ m s : ℝ) = (1 / 3 : ℝ) * m * (m + 1) * (m + 2) +
      (1 / 6 : ℝ) * s * (s + 1) * (s + 2) - (1 / 2 : ℝ) * s * (m + 1) * (m + 2) := by
  have h : ((expZ m s + s * gifpDim m : ℕ) : ℝ) =
      ((expX m + expY m + expW m s : ℕ) : ℝ) := congrArg Nat.cast (expZ_add_mul_dim m s)
  push_cast at h
  rw [gifpDim_cast, expX_cast, expY_cast, expW_cast hs] at h
  linarith

private theorem expN_succ_of_le {m t : ℕ} (ht : t ≤ m) :
    expN (m + 1) t = expN m t + ∑ i ∈ Finset.range (t + 1), (t - i) := by
  rw [expN, expN, Finset.sum_range_succ]
  have hlast : ∑ _j ∈ Finset.range (m + 1 - (m + 1) + 1), (t - (m + 1)) = 0 := by
    simp only [Nat.sub_self, zero_add, Finset.sum_range_one]
    omega
  rw [hlast, add_zero]
  have hsplit : ∑ i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (m + 1 - i + 1), (t - i) =
      (∑ i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (m - i + 1), (t - i)) +
      ∑ i ∈ Finset.range (m + 1), (t - i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : m + 1 - i + 1 = (m - i + 1) + 1 := by omega
    rw [hsub, Finset.sum_range_succ]
  rw [hsplit]
  congr 1
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ ht)) fun i hi hnot => ?_
  simp only [Finset.mem_range] at hi hnot
  omega

private theorem two_mul_sum_sub_self (t : ℕ) :
    2 * ∑ i ∈ Finset.range (t + 1), (t - i) = t * (t + 1) := by
  have hsum : (∑ i ∈ Finset.range (t + 1), (t - i)) + (∑ i ∈ Finset.range (t + 1), i) =
      t * (t + 1) := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ i ∈ Finset.range (t + 1), (t - i) + i = t := by
      intro i hi
      have hi' : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  have h2 := two_mul_sum_range_succ t
  omega

/-- Closed form `6 * e_N = t * (t + 1) * (3 * m - t + 4)` for `t ≤ m`
(`main.tex:429, 599-602`). -/
theorem six_mul_expN {m t : ℕ} (ht : t ≤ m) :
    6 * expN m t = t * (t + 1) * (3 * m - t + 4) := by
  induction m with
  | zero =>
    have : t = 0 := Nat.eq_zero_of_le_zero ht
    subst this; simp [expN]
  | succ m ih =>
    rcases eq_or_lt_of_le ht with rfl | hlt
    · have hself : expN (m + 1) (m + 1) = expM (m + 1) := rfl
      rw [hself]
      have hm := three_mul_expM (m + 1)
      have hsub : 3 * (m + 1) - (m + 1) + 4 = 2 * (m + 1 + 2) := by omega
      rw [hsub]
      nlinarith
    · have ht' : t ≤ m := Nat.lt_succ_iff.mp hlt
      rw [expN_succ_of_le ht', mul_add, ih ht']
      have h2 := two_mul_sum_sub_self t
      have hsub : 3 * (m + 1) - t + 4 = (3 * m - t + 4) + 3 := by omega
      rw [hsub]
      nlinarith

/-- Real cast `e_N = (1 / 6) * t * (t + 1) * (3 * m - t + 4)` for `t ≤ m` (`main.tex:429`). -/
theorem expN_cast {m t : ℕ} (ht : t ≤ m) :
    (expN m t : ℝ) = (1 / 6 : ℝ) * t * (t + 1) * (3 * (m : ℝ) - t + 4) := by
  have h : ((6 * expN m t : ℕ) : ℝ) = ((t * (t + 1) * (3 * m - t + 4) : ℕ) : ℝ) :=
    congrArg Nat.cast (six_mul_expN ht)
  have hle : t ≤ 3 * m := by omega
  push_cast [Nat.cast_sub hle] at h
  linarith

/-- Concrete verification matching Table 2 (`TableGIFP0`, `main.tex:388-411`) for
`m = 3, s = 2, t = 2`: `ω = 10, e_X = 10, e_Y = 10, e_Z = 4, e_W = 4, e_N = 11, e_M = 20`. -/
theorem table2_check :
    gifpDim 3 = 10 ∧ expX 3 = 10 ∧ expY 3 = 10 ∧ expZ 3 2 = 4 ∧
    expW 3 2 = 4 ∧ expN 3 2 = 11 ∧ expM 3 = 20 := by
  decide

/-! ### Asymptotic Objective Optimization (`main.tex:460-475, 517`) -/

/-- The scaled asymptotic objective polynomial (`main.tex:466`):
`τ²(3 - τ) - 3(1 - α)τ + σ³ - 3ασ + 1 - γ + α`. -/
def gifpObjective (α γ σ τ : ℝ) : ℝ :=
  τ ^ 2 * (3 - τ) - 3 * (1 - α) * τ + σ ^ 3 - 3 * α * σ + 1 - γ + α

/-- Evaluating `gifpObjective` at the optimal pair `(σ₀, τ₀) = (√α, 1 - √α)` yields
`4α(1 - √α) - γ` (`main.tex:468-474`). -/
theorem gifpObjective_opt {α : ℝ} (hα : 0 ≤ α) (γ : ℝ) :
    gifpObjective α γ (Real.sqrt α) (1 - Real.sqrt α) = 4 * α * (1 - Real.sqrt α) - γ := by
  rw [gifpObjective]
  have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα
  have hcube : Real.sqrt α ^ 3 = α * Real.sqrt α := by
    rw [pow_succ, hsq]
  nlinarith [hsq, hcube]

/-- Global optimality of `(σ₀, τ₀) = (√α, 1 - √α)` on `{σ ≥ 0, τ ≤ 1}`:
`4α(1 - √α) - γ ≤ gifpObjective α γ σ τ`. -/
theorem gifpObjective_min {α γ σ τ : ℝ} (hα : 0 ≤ α) (hσ : 0 ≤ σ) (hτ : τ ≤ 1) :
    4 * α * (1 - Real.sqrt α) - γ ≤ gifpObjective α γ σ τ := by
  have hu : 0 ≤ Real.sqrt α := Real.sqrt_nonneg α
  have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα
  have hcube : Real.sqrt α ^ 3 = α * Real.sqrt α := by
    rw [pow_succ, hsq]
  have hdiff : gifpObjective α γ σ τ - (4 * α * (1 - Real.sqrt α) - γ) =
      (σ - Real.sqrt α) ^ 2 * (σ + 2 * Real.sqrt α) +
      (1 - τ - Real.sqrt α) ^ 2 * (1 - τ + 2 * Real.sqrt α) := by
    rw [gifpObjective]
    nlinarith [hsq, hcube]
  have h1 : 0 ≤ (σ - Real.sqrt α) ^ 2 * (σ + 2 * Real.sqrt α) := by positivity
  have h2 : 0 ≤ (1 - τ - Real.sqrt α) ^ 2 * (1 - τ + 2 * Real.sqrt α) := by
    have : 0 ≤ 1 - τ + 2 * Real.sqrt α := by linarith
    positivity
  linarith [hdiff]

/-- Section 4 remark (`main.tex:517`): abandoning the variable `w` (`σ = 0`, `τ = 1 - √α`)
gives the weaker threshold `γ > 2α(2 - √α)`. -/
theorem gifpObjective_no_w {α : ℝ} (hα : 0 ≤ α) (γ : ℝ) :
    gifpObjective α γ 0 (1 - Real.sqrt α) = 2 * α * (2 - Real.sqrt α) - γ := by
  rw [gifpObjective]
  have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα
  have hcube : Real.sqrt α ^ 3 = α * Real.sqrt α := by
    rw [pow_succ, hsq]
  nlinarith [hsq, hcube]

/-! ### Asymptotic Limit for Integer Lattice Parameters `(m, s, t)` -/

/-- Exact coefficient of `n` in the base-2 logarithm of the LLL + Howgrave-Graham ratio for
lattice parameters `(m, s, t)` and `k` reduced polynomials (`main.tex:444-466`). -/
def gifpMainCoeff (α γ : ℝ) (k m s t : ℕ) : ℝ :=
  (1 - α - γ) * (expY m : ℝ) + α * (expZ m s : ℝ) + (1 - α) * (expW m s : ℝ) +
    (expN m t : ℝ) - (1 - α) * (t : ℝ) * ((gifpDim m : ℝ) + 1 - (k : ℝ)) +
    ((k - 1 : ℕ) : ℝ) * (m : ℝ)

/-- Distributed form of `gifpMainCoeff α γ k m s t * n` (`main.tex:460-466`). -/
theorem gifpMainCoeff_mul (α γ n : ℝ) (k m s t : ℕ) :
    gifpMainCoeff α γ k m s t * n =
      (1 - α - γ) * n * (expY m : ℝ) + α * n * (expZ m s : ℝ) +
        (1 - α) * n * (expW m s : ℝ) + n * (expN m t : ℝ) -
        (1 - α) * n * (t : ℝ) * ((gifpDim m : ℝ) + 1 - (k : ℝ)) +
        ((k - 1 : ℕ) : ℝ) * (m : ℝ) * n := by
  rw [gifpMainCoeff]; ring

private theorem tendsto_floor_mul_div (c : ℝ) (hc : 0 ≤ c) :
    Filter.Tendsto (fun m : ℕ => (⌊c * (m : ℝ)⌋₊ : ℝ) / (m : ℝ))
      Filter.atTop (nhds c) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun m : ℕ => c - 1 / (m : ℝ)) (h := fun _ : ℕ => c) ?_ tendsto_const_nhds ?_ ?_
  · have h1 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub h1
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with m hm
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hlt : c * (m : ℝ) - 1 < (⌊c * (m : ℝ)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one (c * (m : ℝ))]
    rw [le_div_iff₀ hmR]
    have hmul : (c - 1 / (m : ℝ)) * (m : ℝ) = c * (m : ℝ) - 1 := by
      field_simp
    linarith
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with m hm
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [div_le_iff₀ hmR]
    exact Nat.floor_le (mul_nonneg hc (Nat.cast_nonneg m))

private theorem tendsto_inv_nat :
    Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_one_div_atTop_nhds_zero_nat

/-- Normalized by `m³ / 6`, `gifpMainCoeff` with `s = ⌊√α · m⌋` and `t = ⌊(1 - √α) · m⌋`
converges to `4α(1 - √α) - γ` as `m → ∞` for every fixed `k : ℕ`. -/
theorem tendsto_gifpMainCoeff {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (k : ℕ) :
    Filter.Tendsto
      (fun m : ℕ =>
        gifpMainCoeff α γ k m ⌊Real.sqrt α * (m : ℝ)⌋₊ ⌊(1 - Real.sqrt α) * (m : ℝ)⌋₊ /
          ((m : ℝ) ^ 3 / 6))
      Filter.atTop (nhds (4 * α * (1 - Real.sqrt α) - γ)) := by
  have hu0 : 0 ≤ Real.sqrt α := Real.sqrt_nonneg α
  have hu1 : Real.sqrt α ≤ 1 := by
    rw [Real.sqrt_le_one]; exact hα1
  have hv0 : 0 ≤ 1 - Real.sqrt α := by linarith
  have hσ : Filter.Tendsto (fun m : ℕ => (⌊Real.sqrt α * (m : ℝ)⌋₊ : ℝ) / (m : ℝ))
      Filter.atTop (nhds (Real.sqrt α)) := tendsto_floor_mul_div _ hu0
  have hτ : Filter.Tendsto (fun m : ℕ => (⌊(1 - Real.sqrt α) * (m : ℝ)⌋₊ : ℝ) / (m : ℝ))
      Filter.atTop (nhds (1 - Real.sqrt α)) := tendsto_floor_mul_div _ hv0
  have hinv := tendsto_inv_nat
  have hlim_expr : Filter.Tendsto
      (fun m : ℕ =>
        let r : ℝ := 1 / (m : ℝ)
        let σ : ℝ := (⌊Real.sqrt α * (m : ℝ)⌋₊ : ℝ) / (m : ℝ)
        let τ : ℝ := (⌊(1 - Real.sqrt α) * (m : ℝ)⌋₊ : ℝ) / (m : ℝ)
        (1 - α - γ) * ((1 + r) * (1 + 2 * r)) +
        α * (2 * (1 + r) * (1 + 2 * r) + σ * (σ + r) * (σ + 2 * r) -
          3 * σ * (1 + r) * (1 + 2 * r)) +
        (1 - α) * (σ * (σ + r) * (σ + 2 * r)) +
        τ * (τ + r) * (3 - τ + 4 * r) -
        (1 - α) * τ * (3 * (1 + r) * (1 + 2 * r) + 6 * (1 - (k : ℝ)) * r * r) +
        6 * ((k - 1 : ℕ) : ℝ) * r * r)
      Filter.atTop
      (nhds (gifpObjective α γ (Real.sqrt α) (1 - Real.sqrt α))) := by
    have hobj : gifpObjective α γ (Real.sqrt α) (1 - Real.sqrt α) =
        (1 - α - γ) * ((1 + 0) * (1 + 2 * 0)) +
        α * (2 * (1 + 0) * (1 + 2 * 0) +
          Real.sqrt α * (Real.sqrt α + 0) * (Real.sqrt α + 2 * 0) -
          3 * Real.sqrt α * (1 + 0) * (1 + 2 * 0)) +
        (1 - α) * (Real.sqrt α * (Real.sqrt α + 0) * (Real.sqrt α + 2 * 0)) +
        (1 - Real.sqrt α) * ((1 - Real.sqrt α) + 0) * (3 - (1 - Real.sqrt α) + 4 * 0) -
        (1 - α) * (1 - Real.sqrt α) * (3 * (1 + 0) * (1 + 2 * 0) + 6 * (1 - (k : ℝ)) * 0 * 0) +
        6 * ((k - 1 : ℕ) : ℝ) * 0 * 0 := by
      rw [gifpObjective]; ring
    rw [hobj]
    have ht1 : Filter.Tendsto
        (fun m : ℕ => (1 + 1 / (m : ℝ)) * (1 + 2 * (1 / (m : ℝ))))
        Filter.atTop (nhds ((1 + 0) * (1 + 2 * 0))) :=
      (tendsto_const_nhds.add hinv).mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv))
    have ht2 : Filter.Tendsto
        (fun m : ℕ =>
          let r := 1 / (m : ℝ)
          let σ := (⌊Real.sqrt α * (m : ℝ)⌋₊ : ℝ) / (m : ℝ)
          σ * (σ + r) * (σ + 2 * r))
        Filter.atTop (nhds (Real.sqrt α * (Real.sqrt α + 0) * (Real.sqrt α + 2 * 0))) :=
      (hσ.mul (hσ.add hinv)).mul (hσ.add (tendsto_const_nhds.mul hinv))
    have ht3 : Filter.Tendsto
        (fun m : ℕ =>
          let r := 1 / (m : ℝ)
          let σ := (⌊Real.sqrt α * (m : ℝ)⌋₊ : ℝ) / (m : ℝ)
          3 * σ * (1 + r) * (1 + 2 * r))
        Filter.atTop (nhds (3 * Real.sqrt α * (1 + 0) * (1 + 2 * 0))) :=
      ((tendsto_const_nhds.mul hσ).mul (tendsto_const_nhds.add hinv)).mul
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv))
    have ht4 : Filter.Tendsto
        (fun m : ℕ =>
          let r := 1 / (m : ℝ)
          let τ := (⌊(1 - Real.sqrt α) * (m : ℝ)⌋₊ : ℝ) / (m : ℝ)
          τ * (τ + r) * (3 - τ + 4 * r))
        Filter.atTop
        (nhds ((1 - Real.sqrt α) * ((1 - Real.sqrt α) + 0) * (3 - (1 - Real.sqrt α) + 4 * 0))) :=
      (hτ.mul (hτ.add hinv)).mul
        ((tendsto_const_nhds.sub hτ).add (tendsto_const_nhds.mul hinv))
    have ht5 : Filter.Tendsto
        (fun m : ℕ =>
          let r := 1 / (m : ℝ)
          let τ := (⌊(1 - Real.sqrt α) * (m : ℝ)⌋₊ : ℝ) / (m : ℝ)
          (1 - α) * τ * (3 * (1 + r) * (1 + 2 * r) + 6 * (1 - (k : ℝ)) * r * r))
        Filter.atTop
        (nhds ((1 - α) * (1 - Real.sqrt α) *
          (3 * (1 + 0) * (1 + 2 * 0) + 6 * (1 - (k : ℝ)) * 0 * 0))) :=
      (tendsto_const_nhds.mul hτ).mul
        (((tendsto_const_nhds.mul (tendsto_const_nhds.add hinv)).mul
          (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv))).add
          ((tendsto_const_nhds.mul hinv).mul hinv))
    have ht6 : Filter.Tendsto
        (fun m : ℕ => 6 * ((k - 1 : ℕ) : ℝ) * (1 / (m : ℝ)) * (1 / (m : ℝ)))
        Filter.atTop (nhds (6 * ((k - 1 : ℕ) : ℝ) * 0 * 0)) :=
      (tendsto_const_nhds.mul hinv).mul hinv
    have ht2a : Filter.Tendsto
        (fun m : ℕ =>
          let r := 1 / (m : ℝ)
          2 * (1 + r) * (1 + 2 * r))
        Filter.atTop (nhds (2 * (1 + 0) * (1 + 2 * 0))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.add hinv)).mul
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv))
    exact (((((tendsto_const_nhds.mul ht1).add
      (tendsto_const_nhds.mul ((ht2a.add ht2).sub ht3))).add
      (tendsto_const_nhds.mul ht2)).add ht4).sub ht5).add ht6
  rw [gifpObjective_opt hα0 γ] at hlim_expr
  refine hlim_expr.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with m hm
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_le : ⌊Real.sqrt α * (m : ℝ)⌋₊ ≤ m := by
    have h1 : (⌊Real.sqrt α * (m : ℝ)⌋₊ : ℝ) ≤ (m : ℝ) :=
      (Nat.floor_le (mul_nonneg hu0 (Nat.cast_nonneg m))).trans
        (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    exact_mod_cast h1
  have ht_le : ⌊(1 - Real.sqrt α) * (m : ℝ)⌋₊ ≤ m := by
    have h1 : (⌊(1 - Real.sqrt α) * (m : ℝ)⌋₊ : ℝ) ≤ (m : ℝ) :=
      (Nat.floor_le (mul_nonneg hv0 (Nat.cast_nonneg m))).trans
        (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    exact_mod_cast h1
  simp only [gifpMainCoeff, expY_cast, expZ_cast hs_le, expW_cast hs_le, expN_cast ht_le,
    gifpDim_cast]
  field_simp [hmR]
  ring

/-- Existence of fixed integer lattice parameters `(m, s, t)` (independent of `n`) achieving
`gifpMainCoeff α γ k m s t < 0` and `k ≤ gifpDim m` whenever `γ > 4α(1 - √α)` and `α + γ ≤ 1`. -/
theorem exists_gifp_asymptotic_params {α γ : ℝ} (hα0 : 0 ≤ α) (hγ0 : 0 ≤ γ)
    (hαγ : α + γ ≤ 1) (hbound : 4 * α * (1 - Real.sqrt α) < γ) (k : ℕ) :
    ∃ m s t : ℕ, 1 ≤ m ∧ s ≤ m ∧ t ≤ m ∧ k ≤ gifpDim m ∧ gifpMainCoeff α γ k m s t < 0 := by
  have hα1 : α ≤ 1 := by linarith
  have hu0 : 0 ≤ Real.sqrt α := Real.sqrt_nonneg α
  have hu1 : Real.sqrt α ≤ 1 := by rw [Real.sqrt_le_one]; exact hα1
  have hlim := tendsto_gifpMainCoeff (γ := γ) hα0 hα1 k
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      gifpMainCoeff α γ k m ⌊Real.sqrt α * (m : ℝ)⌋₊ ⌊(1 - Real.sqrt α) * (m : ℝ)⌋₊ /
        ((m : ℝ) ^ 3 / 6) < 0 :=
    hlim.eventually (gt_mem_nhds (sub_lt_zero.mpr hbound))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M₀, hM₀⟩ := hev
  let m : ℕ := max (max M₀ 1) k
  have hm1 : 1 ≤ m := le_trans (le_max_right M₀ 1) (le_max_left _ _)
  have hmM : M₀ ≤ m := le_trans (le_max_left M₀ 1) (le_max_left _ _)
  have hmk : k ≤ m := le_max_right _ _
  let s : ℕ := ⌊Real.sqrt α * (m : ℝ)⌋₊
  let t : ℕ := ⌊(1 - Real.sqrt α) * (m : ℝ)⌋₊
  have hs : s ≤ m := by
    have h1 : (⌊Real.sqrt α * (m : ℝ)⌋₊ : ℝ) ≤ (m : ℝ) :=
      (Nat.floor_le (mul_nonneg hu0 (Nat.cast_nonneg m))).trans
        (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    exact_mod_cast h1
  have ht : t ≤ m := by
    have hv0 : 0 ≤ 1 - Real.sqrt α := by linarith
    have h1 : (⌊(1 - Real.sqrt α) * (m : ℝ)⌋₊ : ℝ) ≤ (m : ℝ) :=
      (Nat.floor_le (mul_nonneg hv0 (Nat.cast_nonneg m))).trans
        (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    exact_mod_cast h1
  have hdim : k ≤ gifpDim m := by
    have h2 := two_mul_gifpDim m
    nlinarith
  have hneg : gifpMainCoeff α γ k m s t < 0 := by
    have hdiv := hM₀ m hmM
    have hden : (0 : ℝ) < (m : ℝ) ^ 3 / 6 := by
      have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      positivity
    have hmul := mul_neg_of_neg_of_pos hdiv hden
    rwa [div_mul_cancel₀ _ hden.ne'] at hmul
  exact ⟨m, s, t, hm1, hs, ht, hdim, hneg⟩

end Papers.arxiv_2304_08718
