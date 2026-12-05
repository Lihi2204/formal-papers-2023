module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Semenyakin, Yevheniia Cheipesh, and
   Yaroslav Herasymenko, "Classifying fermionic states via many-body correlation measures",
   arXiv:2309.07956v1, https://arxiv.org/abs/2309.07956v1, DOI:
   https://doi.org/10.22331/q-2025-04-15-1705, Quantum 9, 1705 (2025). Original paper copyright
   (c) 2025 Mykola Semenyakin, Yevheniia Cheipesh, and Yaroslav Herasymenko, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# Multiplicity Vectors, Recursive Wick Coefficients, and Generating Series

Multiplicity vector combinatorics, recursive Wick coefficients $\nu(\mathbf{m})$, truncated
generating series and Cauchy-product PDE, and homogeneous degree-$N$ Taylor coefficients
`degreeTaylorCoeff` of $f(\lambda) = F(x_1\lambda, \dots, x_k\lambda^k)$ (`arXiv:2309.07956v1`).

* Main declarations: `multiplicityNorm`, `multiplicityWeight`, `multiplicityFactorial`,
  `multiplicityBinom`, `subMultiplicities`, `properSubMultiplicities`, `multiplicitiesUpTo`,
  `wickCoeffNu`, `wickCoeffNuPrinted`, `wickTaylorCoeff`, `ansatzTaylorTrunc`,
  `wickTaylorCoeff_cauchy_pde`, `degreeTaylorCoeff`, `ansatzTaylorTrunc_scaled_eq`,
  `degreeTaylorCoeff_recurrence`.
* Source correspondence: Appendix H (Eqs. (77), (80)) and Appendix I
  (Eqs. (85), (92)–(94)).
* Erratum: Appendix H Eq. (77), Appendix H Eq. (80) (lines 881–889), and
  Appendix I Eq. (92) print $\prod \binom{m'_{k'}}{m_{k'}}$, so
  `wickCoeffNuPrinted` vanishes for $|\mathbf{m}| > 1$
  (`wickCoeffNuPrinted_eq_zero_of_one_lt_norm`).
-/

public section

namespace Papers.arxiv_2309_07956

/-! ### 1. Multiplicity vectors, one-norm, weighted degree, and multi-index binomials -/

section MultiplicityVectors

variable {k : ℕ}

/-- The one-norm $|\mathbf{m}| = \sum_{k'=1}^k m_{k'}$ of a multiplicity vector. -/
def multiplicityNorm (m : Fin k → ℕ) : ℕ := ∑ i : Fin k, m i

theorem multiplicityNorm_def (m : Fin k → ℕ) : multiplicityNorm m = ∑ i : Fin k, m i := by
  rw [multiplicityNorm]
@[simp] theorem multiplicityNorm_zero : multiplicityNorm (0 : Fin k → ℕ) = 0 := by
  simp [multiplicityNorm]
@[simp] theorem multiplicityNorm_eq_zero_iff {m : Fin k → ℕ} :
    multiplicityNorm m = 0 ↔ m = 0 := by
  simp [multiplicityNorm, Finset.sum_eq_zero_iff, funext_iff]
theorem multiplicityNorm_pos_iff {m : Fin k → ℕ} : 0 < multiplicityNorm m ↔ m ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, multiplicityNorm_eq_zero_iff]
@[simp] theorem multiplicityNorm_add (m₁ m₂ : Fin k → ℕ) :
    multiplicityNorm (m₁ + m₂) = multiplicityNorm m₁ + multiplicityNorm m₂ := by
  simp [multiplicityNorm, Finset.sum_add_distrib]
theorem multiplicityNorm_sub {m m' : Fin k → ℕ} (h : m' ≤ m) :
    multiplicityNorm (m - m') = multiplicityNorm m - multiplicityNorm m' := by
  have hs := congrArg multiplicityNorm (funext fun i ↦ Nat.sub_add_cancel (h i) : m - m' + m' = m)
  rw [multiplicityNorm_add] at hs; omega
@[simp] theorem multiplicityNorm_single (i : Fin k) (c : ℕ) :
    multiplicityNorm (Pi.single i c) = c := by simp [multiplicityNorm]
@[simp] theorem multiplicityNorm_fin_one (m : Fin 1 → ℕ) : multiplicityNorm m = m 0 := by
  simp [multiplicityNorm]
theorem multiplicityNorm_le_of_le {m₁ m₂ : Fin k → ℕ} (h : m₁ ≤ m₂) :
    multiplicityNorm m₁ ≤ multiplicityNorm m₂ := Finset.sum_le_sum fun i _ ↦ h i
theorem multiplicityNorm_lt_of_lt {m₁ m₂ : Fin k → ℕ} (hle : m₁ ≤ m₂) (hne : m₁ ≠ m₂) :
    multiplicityNorm m₁ < multiplicityNorm m₂ := by
  rcases (by by_contra! h; exact hne (funext fun i ↦ le_antisymm (hle i) (h i)) :
    ∃ i : Fin k, m₁ i < m₂ i) with ⟨i, hi⟩
  exact Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hi⟩
theorem multiplicityNorm_eq_one_iff {m : Fin k → ℕ} :
    multiplicityNorm m = 1 ↔ ∃ i : Fin k, m = Pi.single i 1 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨i, rfl⟩; simp⟩
  have hex : ∃ i : Fin k, m i ≠ 0 := by
    by_contra! h0; have hm0 : m = 0 := funext h0; simp [hm0] at h
  rcases hex with ⟨i, hi⟩
  have hmi : m i = 1 := by
    have hle := Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [← multiplicityNorm_def] at hle; omega
  refine ⟨i, funext fun j ↦ ?_⟩; by_cases hji : j = i
  · subst hji; simp [hmi]
  · have hle2 : m i + m j ≤ multiplicityNorm m := by
      rw [multiplicityNorm_def]; exact Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i) (Finset.mem_univ j) (Ne.symm hji)
    rw [Pi.single_eq_of_ne hji]; omega

/-- The weighted degree $\mathbf{k} \cdot \mathbf{m} = \sum_{k'=1}^k k' m_{k'}$. -/
def multiplicityWeight (m : Fin k → ℕ) : ℕ := ∑ i : Fin k, ((i : ℕ) + 1) * m i

theorem multiplicityWeight_def (m : Fin k → ℕ) :
    multiplicityWeight m = ∑ i : Fin k, ((i : ℕ) + 1) * m i := by rw [multiplicityWeight]
@[simp] theorem multiplicityWeight_zero : multiplicityWeight (0 : Fin k → ℕ) = 0 := by
  simp [multiplicityWeight]
@[simp] theorem multiplicityWeight_eq_zero_iff {m : Fin k → ℕ} :
    multiplicityWeight m = 0 ↔ m = 0 := by
  simp [multiplicityWeight, Finset.sum_eq_zero_iff, funext_iff]
theorem multiplicityWeight_pos_iff {m : Fin k → ℕ} : 0 < multiplicityWeight m ↔ m ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, multiplicityWeight_eq_zero_iff]
@[simp] theorem multiplicityWeight_add (m₁ m₂ : Fin k → ℕ) :
    multiplicityWeight (m₁ + m₂) = multiplicityWeight m₁ + multiplicityWeight m₂ := by
  simp [multiplicityWeight, mul_add, Finset.sum_add_distrib]
theorem multiplicityWeight_sub {m m' : Fin k → ℕ} (h : m' ≤ m) :
    multiplicityWeight (m - m') = multiplicityWeight m - multiplicityWeight m' := by
  have hs :=
    congrArg multiplicityWeight (funext fun i ↦ Nat.sub_add_cancel (h i) : m - m' + m' = m)
  rw [multiplicityWeight_add] at hs; omega
@[simp] theorem multiplicityWeight_single (i : Fin k) (c : ℕ) :
    multiplicityWeight (Pi.single i c) = ((i : ℕ) + 1) * c := by
  rw [multiplicityWeight, Finset.sum_eq_single i
    (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp
@[simp] theorem multiplicityWeight_fin_one (m : Fin 1 → ℕ) : multiplicityWeight m = m 0 := by
  simp [multiplicityWeight]
theorem multiplicityWeight_le_of_le {m₁ m₂ : Fin k → ℕ} (h : m₁ ≤ m₂) :
    multiplicityWeight m₁ ≤ multiplicityWeight m₂ :=
  Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (h i)
theorem multiplicityNorm_le_multiplicityWeight (m : Fin k → ℕ) :
    multiplicityNorm m ≤ multiplicityWeight m :=
  Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_left (m i) (Nat.succ_pos (i : ℕ))
theorem apply_le_multiplicityWeight (m : Fin k → ℕ) (i : Fin k) : m i ≤ multiplicityWeight m :=
  (Nat.le_mul_of_pos_left (m i) (Nat.succ_pos (i : ℕ))).trans <| Finset.single_le_sum
    (f := fun j : Fin k ↦ ((j : ℕ) + 1) * m j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- The multi-index factorial $m_1! \cdots m_k!$ of a multiplicity vector. -/
def multiplicityFactorial (m : Fin k → ℕ) : ℕ := ∏ i : Fin k, (m i).factorial

theorem multiplicityFactorial_def (m : Fin k → ℕ) :
    multiplicityFactorial m = ∏ i : Fin k, (m i).factorial := by rw [multiplicityFactorial]
@[simp] theorem multiplicityFactorial_zero : multiplicityFactorial (0 : Fin k → ℕ) = 1 := by
  simp [multiplicityFactorial]
theorem multiplicityFactorial_pos (m : Fin k → ℕ) : 0 < multiplicityFactorial m :=
  Finset.prod_pos fun i _ ↦ Nat.factorial_pos (m i)
theorem multiplicityFactorial_ne_zero (m : Fin k → ℕ) : multiplicityFactorial m ≠ 0 :=
  (multiplicityFactorial_pos m).ne'
@[simp] theorem multiplicityFactorial_single (i : Fin k) (c : ℕ) :
    multiplicityFactorial (Pi.single i c) = c.factorial := by
  rw [multiplicityFactorial, Finset.prod_eq_single i
    (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp
theorem multiplicityFactorial_single_one (i : Fin k) :
    multiplicityFactorial (Pi.single i 1) = 1 := by simp
@[simp] theorem multiplicityFactorial_fin_one (m : Fin 1 → ℕ) :
    multiplicityFactorial m = (m 0).factorial := by simp [multiplicityFactorial]
theorem multiplicityFactorial_add_single (m : Fin k → ℕ) (i : Fin k) :
    multiplicityFactorial (m + Pi.single i 1) = (m i + 1) * multiplicityFactorial m := by
  rw [multiplicityFactorial, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    show (m + (Pi.single i 1 : Fin k → ℕ)) i = m i + 1 by simp, Nat.factorial_succ,
    Finset.prod_congr rfl fun j hj ↦ show ((m + (Pi.single i 1 : Fin k → ℕ)) j).factorial =
      (m j).factorial by simp [Pi.add_apply, Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1],
    mul_assoc, Finset.mul_prod_erase Finset.univ (fun j ↦ (m j).factorial) (Finset.mem_univ i),
    ← multiplicityFactorial]
theorem multiplicityFactorial_le {m₁ m₂ : Fin k → ℕ} (h : m₁ ≤ m₂) :
    multiplicityFactorial m₁ ≤ multiplicityFactorial m₂ :=
  Finset.prod_le_prod (fun i _ ↦ Nat.factorial_le (h i))
theorem multiplicityFactorial_eq_one_of_norm_le_one {m : Fin k → ℕ}
    (h : multiplicityNorm m ≤ 1) : multiplicityFactorial m = 1 := by
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hi : m i ≤ 1 :=
    (Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h
  interval_cases m i <;> rfl

/-- The multi-index binomial coefficient $\prod_{k'=1}^k \binom{m_{k'}}{m'_{k'}}$. -/
def multiplicityBinom (m m' : Fin k → ℕ) : ℕ := ∏ i : Fin k, (m i).choose (m' i)

theorem multiplicityBinom_def (m m' : Fin k → ℕ) :
    multiplicityBinom m m' = ∏ i : Fin k, (m i).choose (m' i) := by rw [multiplicityBinom]
@[simp] theorem multiplicityBinom_self (m : Fin k → ℕ) : multiplicityBinom m m = 1 := by
  simp [multiplicityBinom]
@[simp] theorem multiplicityBinom_zero_right (m : Fin k → ℕ) : multiplicityBinom m 0 = 1 := by
  simp [multiplicityBinom]
@[simp] theorem multiplicityBinom_fin_one (m m' : Fin 1 → ℕ) :
    multiplicityBinom m m' = (m 0).choose (m' 0) := by simp [multiplicityBinom]
theorem multiplicityBinom_eq_zero_of_not_le {m m' : Fin k → ℕ} (h : ¬m' ≤ m) :
    multiplicityBinom m m' = 0 := by
  have hex : ∃ i : Fin k, m i < m' i := by by_contra! hle; exact h fun i ↦ hle i
  rcases hex with ⟨i, hi⟩
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hi)
theorem multiplicityBinom_pos_iff {m m' : Fin k → ℕ} : 0 < multiplicityBinom m m' ↔ m' ≤ m := by
  refine ⟨fun hpos ↦ ?_, fun hle ↦ Finset.prod_pos fun i _ ↦ Nat.choose_pos (hle i)⟩
  by_contra hnot; rw [multiplicityBinom_eq_zero_of_not_le hnot] at hpos; omega

/-- Multi-index factorial cancellation identity for $\mathbf{m}' \le \mathbf{m}$. -/
theorem multiplicityBinom_mul_multiplicityFactorial {m m' : Fin k → ℕ} (h : m' ≤ m) :
    multiplicityBinom m m' * (multiplicityFactorial m' * multiplicityFactorial (m - m')) =
      multiplicityFactorial m := by
  rw [multiplicityBinom_def, multiplicityFactorial_def, multiplicityFactorial_def,
    multiplicityFactorial_def, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Pi.sub_apply, ← mul_assoc, Nat.choose_mul_factorial_mul_factorial (h i)]

/-- The finite set $\{\mathbf{m}' \mid \mathbf{0} < \mathbf{m}' < \mathbf{m}\}$. -/
def subMultiplicities (m : Fin k → ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun i : Fin k ↦ Finset.Iic (m i)).filter fun m' ↦ m' ≠ 0 ∧ m' ≠ m

theorem subMultiplicities_def (m : Fin k → ℕ) : subMultiplicities m =
    (Fintype.piFinset fun i : Fin k ↦ Finset.Iic (m i)).filter fun m' ↦ m' ≠ 0 ∧ m' ≠ m := by
  rw [subMultiplicities]

/-- The finite set $\{\mathbf{m}' \mid \mathbf{m}' < \mathbf{m}\}$. -/
def properSubMultiplicities (m : Fin k → ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun i : Fin k ↦ Finset.Iic (m i)).erase m

theorem properSubMultiplicities_def (m : Fin k → ℕ) :
    properSubMultiplicities m = (Fintype.piFinset fun i : Fin k ↦ Finset.Iic (m i)).erase m := by
  rw [properSubMultiplicities]
@[simp] theorem mem_subMultiplicities {m m' : Fin k → ℕ} :
    m' ∈ subMultiplicities m ↔ m' ≤ m ∧ m' ≠ 0 ∧ m' ≠ m := by
  simp [subMultiplicities, Fintype.mem_piFinset, Pi.le_def]
@[simp] theorem mem_properSubMultiplicities {m m' : Fin k → ℕ} :
    m' ∈ properSubMultiplicities m ↔ m' ≠ m ∧ m' ≤ m := by
  simp [properSubMultiplicities, Fintype.mem_piFinset, Pi.le_def]
theorem subMultiplicities_eq_erase_zero (m : Fin k → ℕ) :
    subMultiplicities m = (properSubMultiplicities m).erase 0 := by
  ext m'; simp only [mem_subMultiplicities, Finset.mem_erase, ne_eq, mem_properSubMultiplicities]
  tauto
theorem le_of_mem_subMultiplicities {m m' : Fin k → ℕ} (h : m' ∈ subMultiplicities m) :
    m' ≤ m := (mem_subMultiplicities.mp h).1
theorem le_of_mem_properSubMultiplicities {m m' : Fin k → ℕ}
    (h : m' ∈ properSubMultiplicities m) : m' ≤ m := (mem_properSubMultiplicities.mp h).2
theorem multiplicityNorm_lt_of_mem_subMultiplicities {m m' : Fin k → ℕ}
    (h : m' ∈ subMultiplicities m) : multiplicityNorm m' < multiplicityNorm m :=
  multiplicityNorm_lt_of_lt (mem_subMultiplicities.mp h).1 (mem_subMultiplicities.mp h).2.2
theorem multiplicityNorm_lt_of_mem_properSubMultiplicities {m m' : Fin k → ℕ}
    (h : m' ∈ properSubMultiplicities m) : multiplicityNorm m' < multiplicityNorm m :=
  let hm := mem_properSubMultiplicities.mp h; multiplicityNorm_lt_of_lt hm.2 hm.1
theorem multiplicityNorm_sub_lt_of_mem_subMultiplicities {m m' : Fin k → ℕ}
    (h : m' ∈ subMultiplicities m) : multiplicityNorm (m - m') < multiplicityNorm m := by
  rcases mem_subMultiplicities.mp h with ⟨hle, hne0, _⟩; rw [multiplicityNorm_sub hle]
  have := multiplicityNorm_pos_iff.mpr hne0
  have := multiplicityNorm_lt_of_mem_subMultiplicities h; omega
theorem subMultiplicities_eq_empty_of_norm_le_one {m : Fin k → ℕ}
    (h : multiplicityNorm m ≤ 1) : subMultiplicities m = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro m' hm'
  have := multiplicityNorm_lt_of_mem_subMultiplicities hm'
  have := multiplicityNorm_pos_iff.mpr (mem_subMultiplicities.mp hm').2.1; omega

end MultiplicityVectors

/-! ### 2. Recursive Wick coefficient $\nu(\mathbf{m})$ and the printed binomial discrepancy -/

section WickCoeffNu

variable {k : ℕ}

/-- The recursive Wick coefficient $\nu(\mathbf{m})$: $\nu(\mathbf{m}) = 1$ for
$|\mathbf{m}| \le 1$, and for $|\mathbf{m}| > 1$,
$$\nu(\mathbf{m}) = \sum_{\mathbf{0} < \mathbf{m}' < \mathbf{m}}
  (-1)^{\mathbf{k}\cdot(\mathbf{m}-\mathbf{m}')+1}
  \frac{\mathbf{k}\cdot\mathbf{m}'}{\mathbf{k}\cdot\mathbf{m}}
  \nu(\mathbf{m}') \nu(\mathbf{m}-\mathbf{m}')
  \prod_{k'=1}^k \binom{m_{k'}}{m'_{k'}}.$$ -/
noncomputable def wickCoeffNu (m : Fin k → ℕ) : ℝ :=
  if _ : multiplicityNorm m ≤ 1 then 1
  else
    ∑ m' ∈ (subMultiplicities m).attach,
      (-1 : ℝ) ^ (multiplicityWeight (m - m'.1) + 1) *
      ((multiplicityWeight m'.1 : ℝ) / (multiplicityWeight m : ℝ)) *
      wickCoeffNu m'.1 * wickCoeffNu (m - m'.1) * (multiplicityBinom m m'.1 : ℝ)
termination_by multiplicityNorm m
decreasing_by
  · exact multiplicityNorm_lt_of_mem_subMultiplicities m'.2
  · exact multiplicityNorm_sub_lt_of_mem_subMultiplicities m'.2

/-- For $|\mathbf{m}| \le 1$, the recursive Wick coefficient satisfies $\nu(\mathbf{m}) = 1$. -/
theorem wickCoeffNu_of_norm_le_one {m : Fin k → ℕ} (h : multiplicityNorm m ≤ 1) :
    wickCoeffNu m = 1 := by rw [wickCoeffNu]; simp [h]
@[simp] theorem wickCoeffNu_zero : wickCoeffNu (0 : Fin k → ℕ) = 1 :=
  wickCoeffNu_of_norm_le_one (by simp)
@[simp] theorem wickCoeffNu_single (i : Fin k) : wickCoeffNu (Pi.single i 1) = 1 :=
  wickCoeffNu_of_norm_le_one (by simp)

/-- Recursive formula for $\nu(\mathbf{m})$ when $|\mathbf{m}| > 1$, summed over
$\mathbf{0} < \mathbf{m}' < \mathbf{m}$. -/
theorem wickCoeffNu_of_one_lt_norm {m : Fin k → ℕ} (h : 1 < multiplicityNorm m) :
    wickCoeffNu m = ∑ m' ∈ subMultiplicities m,
      (-1 : ℝ) ^ (multiplicityWeight (m - m') + 1) *
      ((multiplicityWeight m' : ℝ) / (multiplicityWeight m : ℝ)) *
      wickCoeffNu m' * wickCoeffNu (m - m') * (multiplicityBinom m m' : ℝ) := by
  rw [wickCoeffNu]; simp only [not_le.mpr h, ↓reduceDIte]
  exact Finset.sum_attach (subMultiplicities m) fun m' ↦
    (-1 : ℝ) ^ (multiplicityWeight (m - m') + 1) *
      ((multiplicityWeight m' : ℝ) / (multiplicityWeight m : ℝ)) *
      wickCoeffNu m' * wickCoeffNu (m - m') * (multiplicityBinom m m' : ℝ)

/-- Recursive formula for $\nu(\mathbf{m})$ when $|\mathbf{m}| > 1$, summed over
$\mathbf{m}' < \mathbf{m}$. -/
theorem wickCoeffNu_of_one_lt_norm_properSubMultiplicities {m : Fin k → ℕ}
    (h : 1 < multiplicityNorm m) :
    wickCoeffNu m = ∑ m' ∈ properSubMultiplicities m,
      (-1 : ℝ) ^ (multiplicityWeight (m - m') + 1) *
      ((multiplicityWeight m' : ℝ) / (multiplicityWeight m : ℝ)) *
      wickCoeffNu m' * wickCoeffNu (m - m') * (multiplicityBinom m m' : ℝ) := by
  rw [wickCoeffNu_of_one_lt_norm h, subMultiplicities_eq_erase_zero]; apply Finset.sum_erase; simp

/-- Weighted recursion $(\mathbf{k}\cdot\mathbf{m})\,\nu(\mathbf{m})$ for $|\mathbf{m}| > 1$. -/
theorem multiplicityWeight_mul_wickCoeffNu_of_one_lt_norm {m : Fin k → ℕ}
    (h : 1 < multiplicityNorm m) :
    (multiplicityWeight m : ℝ) * wickCoeffNu m = ∑ m' ∈ subMultiplicities m,
      (-1 : ℝ) ^ (multiplicityWeight (m - m') + 1) * (multiplicityWeight m' : ℝ) *
      wickCoeffNu m' * wickCoeffNu (m - m') * (multiplicityBinom m m' : ℝ) := by
  have hw0 : (multiplicityWeight m : ℝ) ≠ 0 := by
    exact_mod_cast (multiplicityWeight_pos_iff.mpr (multiplicityNorm_pos_iff.mp (by omega))).ne'
  rw [wickCoeffNu_of_one_lt_norm h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m' _ ↦ by field_simp [hw0]

private lemma alternating_sum_Ico_choose (n : ℕ) (hn : 1 < n) :
    ∑ r ∈ Finset.Ico 1 n,
      (-1 : ℝ) ^ (n - r + 1) * ((r : ℝ) / (n : ℝ)) * (n.choose r : ℝ) = 1 := by
  rcases Nat.exists_eq_add_of_lt hn with ⟨m, rfl⟩; rw [show 1 + m + 1 = m + 2 by omega]
  have hbij :
      ∑ r ∈ Finset.Ico 1 (m + 2), (-1 : ℝ) ^ (m + 2 - r + 1) *
          ((r : ℝ) / ((m + 2 : ℕ) : ℝ)) * ((m + 2).choose r : ℝ) =
        ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m + 1 - j + 1) * ((m + 1).choose j : ℝ) := by
    refine Finset.sum_bij (fun r _ ↦ r - 1)
      (fun r hr ↦ by rcases Finset.mem_Ico.mp hr with ⟨_, _⟩; rw [Finset.mem_range]; omega)
      (fun r₁ hr₁ r₂ hr₂ _ ↦ by rcases Finset.mem_Ico.mp hr₁ with ⟨_, _⟩
                                rcases Finset.mem_Ico.mp hr₂ with ⟨_, _⟩; omega)
      (fun j hj ↦ by rw [Finset.mem_range] at hj
                     exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun r hr ↦ ?_)
    · rcases Finset.mem_Ico.mp hr with ⟨hr1, _⟩; rcases r with _ | j
      · omega
      · have hch : ((j + 1 : ℕ) : ℝ) * ((m + 2).choose (j + 1) : ℝ) =
            ((m + 2 : ℕ) : ℝ) * ((m + 1).choose j : ℝ) := by
          exact_mod_cast (by
            rw [mul_comm]; exact (Nat.add_one_mul_choose_eq (m + 1) j).symm :
            (j + 1) * (m + 2).choose (j + 1) = (m + 2) * (m + 1).choose j)
        have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel, show m + 2 - (j + 1) + 1 = m + 1 - j + 1 by omega]
        field_simp [hm2]; exact hch
  rw [hbij]; have hbinom := add_pow (1 : ℝ) (-1 : ℝ) (m + 1)
  simp only [add_neg_cancel, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, zero_pow] at hbinom
  rw [Finset.sum_range_succ] at hbinom
  simp only [one_pow, one_mul, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one] at hbinom
  have hneg : ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m + 1 - j + 1) * ((m + 1).choose j : ℝ) =
      - ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
  rw [hneg]; linarith

/-- For $k = 1$, the recursive Wick coefficient satisfies $\nu(m_1) = 1$. -/
@[simp] theorem wickCoeffNu_fin_one (m : Fin 1 → ℕ) : wickCoeffNu m = 1 := by
  suffices h : ∀ n : ℕ, ∀ m : Fin 1 → ℕ, m 0 = n → wickCoeffNu m = 1 from h (m 0) m rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hm; by_cases hn : n ≤ 1
    · exact wickCoeffNu_of_norm_le_one (by simpa [hm] using hn)
    · push Not at hn; rw [wickCoeffNu_of_one_lt_norm (by simpa [hm] using hn)]
      have hbij :
          ∑ m' ∈ subMultiplicities m, (-1 : ℝ) ^ (multiplicityWeight (m - m') + 1) *
            ((multiplicityWeight m' : ℝ) / (multiplicityWeight m : ℝ)) *
            wickCoeffNu m' * wickCoeffNu (m - m') * (multiplicityBinom m m' : ℝ) =
          ∑ r ∈ Finset.Ico 1 n,
            (-1 : ℝ) ^ (n - r + 1) * ((r : ℝ) / (n : ℝ)) * (n.choose r : ℝ) := by
        refine Finset.sum_bij (fun m' _ ↦ m' 0) (fun m' hm' ↦ ?_)
          (fun m₁ _ m₂ _ hEq ↦ by ext i; rw [Subsingleton.elim i 0]; exact hEq)
          (fun r hr ↦ ?_) (fun m' hm' ↦ ?_)
        · rcases mem_subMultiplicities.mp hm' with ⟨hle, hne0, hnem⟩
          refine Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ hne0 (funext fun i ↦ by
            rw [Subsingleton.elim i 0, Pi.zero_apply, h0]),
            lt_of_le_of_ne (by simpa [hm] using hle 0)
              fun h0 ↦ hnem (funext fun i ↦ by rw [Subsingleton.elim i 0, hm, h0])⟩
        · rcases Finset.mem_Ico.mp hr with ⟨_, hrn⟩
          refine ⟨fun _ ↦ r, mem_subMultiplicities.mpr ⟨fun i ↦ by
            rw [Subsingleton.elim i 0, hm]; exact hrn.le,
            fun h0 ↦ by have : r = (0 : Fin 1 → ℕ) 0 := congrFun h0 0; simp at this; omega,
            fun heq ↦ by have : r = m 0 := congrFun heq 0; omega⟩, rfl⟩
        · have h1 : wickCoeffNu m' = 1 := ih (m' 0) (by simpa [multiplicityNorm_fin_one, hm] using
            multiplicityNorm_lt_of_mem_subMultiplicities hm') m' rfl
          have h2 : wickCoeffNu (m - m') = 1 := ih ((m - m') 0) (by
            simpa [multiplicityNorm_fin_one, hm] using
              multiplicityNorm_sub_lt_of_mem_subMultiplicities hm') (m - m') rfl
          simp [h1, h2, hm]
      rw [hbij, alternating_sum_Ico_choose n hn]

/-- Literal printed multi-index binomial $\prod_{k'=1}^k \binom{m'_{k'}}{m_{k'}}$ with inverted
arguments. -/
def multiplicityBinomPrinted (m m' : Fin k → ℕ) : ℕ := ∏ i : Fin k, (m' i).choose (m i)

theorem multiplicityBinomPrinted_def (m m' : Fin k → ℕ) :
    multiplicityBinomPrinted m m' = ∏ i : Fin k, (m' i).choose (m i) := by
  rw [multiplicityBinomPrinted]

/-- Whenever $\mathbf{m}' < \mathbf{m}$, `multiplicityBinomPrinted m m' = 0`. -/
theorem multiplicityBinomPrinted_eq_zero_of_mem_properSubMultiplicities {m m' : Fin k → ℕ}
    (h : m' ∈ properSubMultiplicities m) : multiplicityBinomPrinted m m' = 0 := by
  rcases mem_properSubMultiplicities.mp h with ⟨hne, hle⟩
  rcases (by by_contra! hge; exact hne (funext fun i ↦ le_antisymm (hle i) (hge i)) :
    ∃ i : Fin k, m' i < m i) with ⟨i, hi⟩
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hi)
theorem multiplicityBinomPrinted_eq_zero_of_mem_subMultiplicities {m m' : Fin k → ℕ}
    (h : m' ∈ subMultiplicities m) : multiplicityBinomPrinted m m' = 0 :=
  let hm := mem_subMultiplicities.mp h
  multiplicityBinomPrinted_eq_zero_of_mem_properSubMultiplicities <|
    mem_properSubMultiplicities.mpr ⟨hm.2.2, hm.1⟩

/-- Literal printed recursion for $\nu(\mathbf{m})$ using `multiplicityBinomPrinted`. -/
noncomputable def wickCoeffNuPrinted (m : Fin k → ℕ) : ℝ :=
  if _ : multiplicityNorm m ≤ 1 then 1
  else
    ∑ m' ∈ (subMultiplicities m).attach,
      (-1 : ℝ) ^ (multiplicityWeight (m - m'.1) + 1) *
      ((multiplicityWeight m'.1 : ℝ) / (multiplicityWeight m : ℝ)) *
      wickCoeffNuPrinted m'.1 * wickCoeffNuPrinted (m - m'.1) *
      (multiplicityBinomPrinted m m'.1 : ℝ)
termination_by multiplicityNorm m
decreasing_by
  · exact multiplicityNorm_lt_of_mem_subMultiplicities m'.2
  · exact multiplicityNorm_sub_lt_of_mem_subMultiplicities m'.2

theorem wickCoeffNuPrinted_of_norm_le_one {m : Fin k → ℕ} (h : multiplicityNorm m ≤ 1) :
    wickCoeffNuPrinted m = 1 := by rw [wickCoeffNuPrinted]; simp [h]
@[simp] theorem wickCoeffNuPrinted_zero : wickCoeffNuPrinted (0 : Fin k → ℕ) = 1 :=
  wickCoeffNuPrinted_of_norm_le_one (by simp)
@[simp] theorem wickCoeffNuPrinted_single (i : Fin k) : wickCoeffNuPrinted (Pi.single i 1) = 1 :=
  wickCoeffNuPrinted_of_norm_le_one (by simp)

/-- The literal printed upside-down-binomial recursion evaluates to $0$ for $|\mathbf{m}| > 1$. -/
theorem wickCoeffNuPrinted_eq_zero_of_one_lt_norm {m : Fin k → ℕ}
    (h : 1 < multiplicityNorm m) : wickCoeffNuPrinted m = 0 := by
  rw [wickCoeffNuPrinted]; simp only [not_le.mpr h, ↓reduceDIte]
  exact Finset.sum_eq_zero fun m' _ ↦ by
    rw [multiplicityBinomPrinted_eq_zero_of_mem_subMultiplicities m'.2]; simp

/-- Witness that `wickCoeffNuPrinted` disagrees with `wickCoeffNu` at $k = 1$, $m_1 = 2$. -/
theorem wickCoeffNuPrinted_ne_wickCoeffNu_fin_one_two :
    wickCoeffNuPrinted (fun _ : Fin 1 ↦ 2) ≠ wickCoeffNu (fun _ : Fin 1 ↦ 2) := by
  rw [wickCoeffNuPrinted_eq_zero_of_one_lt_norm (by decide), wickCoeffNu_fin_one]; norm_num

end WickCoeffNu

/-! ### 3. Truncated Taylor generating series, Cauchy-product PDE, and homogeneous degrees -/

section TaylorRecurrence

variable {k : ℕ}

/-- Finite set of multiplicity vectors with weighted degree $\mathbf{k}\cdot\mathbf{m} \le N$. -/
def multiplicitiesUpTo (k N : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic N).filter fun m ↦ multiplicityWeight m ≤ N

theorem multiplicitiesUpTo_def (k N : ℕ) : multiplicitiesUpTo k N =
    (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic N).filter fun m ↦ multiplicityWeight m ≤ N := by
  rw [multiplicitiesUpTo]
@[simp] theorem mem_multiplicitiesUpTo {N : ℕ} {m : Fin k → ℕ} :
    m ∈ multiplicitiesUpTo k N ↔ multiplicityWeight m ≤ N := by
  simp only [multiplicitiesUpTo, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic,
    and_iff_right_iff_imp]
  intro h i; exact (apply_le_multiplicityWeight m i).trans h
@[simp] theorem multiplicitiesUpTo_zero (k : ℕ) : multiplicitiesUpTo k 0 = {0} := by ext m; simp
theorem multiplicitiesUpTo_mono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    multiplicitiesUpTo k N₁ ⊆ multiplicitiesUpTo k N₂ := fun _ hm ↦
  mem_multiplicitiesUpTo.mpr ((mem_multiplicitiesUpTo.mp hm).trans h)

/-- The factorial-scaled Taylor coefficient $\frac{\nu(\mathbf{m})}{m_1! \cdots m_k!}$. -/
noncomputable def wickTaylorCoeff (m : Fin k → ℕ) : ℝ :=
  wickCoeffNu m / (multiplicityFactorial m : ℝ)

theorem wickTaylorCoeff_def (m : Fin k → ℕ) :
    wickTaylorCoeff m = wickCoeffNu m / (multiplicityFactorial m : ℝ) := by rw [wickTaylorCoeff]
theorem wickTaylorCoeff_of_norm_le_one {m : Fin k → ℕ} (h : multiplicityNorm m ≤ 1) :
    wickTaylorCoeff m = 1 := by
  rw [wickTaylorCoeff, wickCoeffNu_of_norm_le_one h,
    multiplicityFactorial_eq_one_of_norm_le_one h]; simp
@[simp] theorem wickTaylorCoeff_zero : wickTaylorCoeff (0 : Fin k → ℕ) = 1 :=
  wickTaylorCoeff_of_norm_le_one (by simp)
@[simp] theorem wickTaylorCoeff_single (i : Fin k) : wickTaylorCoeff (Pi.single i 1) = 1 :=
  wickTaylorCoeff_of_norm_le_one (by simp)
@[simp] theorem wickTaylorCoeff_fin_one (m : Fin 1 → ℕ) :
    wickTaylorCoeff m = 1 / ((m 0).factorial : ℝ) := by
  rw [wickTaylorCoeff_def, wickCoeffNu_fin_one, multiplicityFactorial_fin_one]
theorem wickTaylorCoeff_add_single (m : Fin k → ℕ) (i : Fin k) :
    wickTaylorCoeff (m + Pi.single i 1) =
      wickCoeffNu (m + Pi.single i 1) / (((m i : ℝ) + 1) * (multiplicityFactorial m : ℝ)) := by
  rw [wickTaylorCoeff_def, multiplicityFactorial_add_single]; push_cast; rfl

/-- Truncated Taylor polynomial of weighted degree $\mathbf{k}\cdot\mathbf{m} \le N$. -/
noncomputable def ansatzTaylorTrunc (N : ℕ) (x : Fin k → ℝ) : ℝ :=
  ∑ m ∈ multiplicitiesUpTo k N, wickTaylorCoeff m * ∏ i : Fin k, x i ^ (m i)

theorem ansatzTaylorTrunc_def (N : ℕ) (x : Fin k → ℝ) : ansatzTaylorTrunc N x =
    ∑ m ∈ multiplicitiesUpTo k N, wickTaylorCoeff m * ∏ i : Fin k, x i ^ (m i) := by
  rw [ansatzTaylorTrunc]
@[simp] theorem ansatzTaylorTrunc_zero (x : Fin k → ℝ) : ansatzTaylorTrunc 0 x = 1 := by
  simp [ansatzTaylorTrunc]

/-- Factorial-cancellation Cauchy-product recurrence for `wickTaylorCoeff` when
$|\mathbf{m}| > 1$. -/
theorem wickTaylorCoeff_recurrence_of_one_lt_norm {m : Fin k → ℕ}
    (h : 1 < multiplicityNorm m) :
    (multiplicityWeight m : ℝ) * wickTaylorCoeff m = ∑ m' ∈ subMultiplicities m,
      ((multiplicityWeight m' : ℝ) * wickTaylorCoeff m') *
      ((-1 : ℝ) ^ (multiplicityWeight (m - m') + 1) * wickTaylorCoeff (m - m')) := by
  rw [wickTaylorCoeff, mul_div_assoc', multiplicityWeight_mul_wickCoeffNu_of_one_lt_norm h,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun m' hm' ↦ ?_; have hle := le_of_mem_subMultiplicities hm'
  have hfac : (multiplicityFactorial m : ℝ) = (multiplicityBinom m m' : ℝ) *
      ((multiplicityFactorial m' : ℝ) * (multiplicityFactorial (m - m') : ℝ)) := by
    exact_mod_cast (multiplicityBinom_mul_multiplicityFactorial hle).symm
  have hbin0 : (multiplicityBinom m m' : ℝ) ≠ 0 := by
    exact_mod_cast (multiplicityBinom_pos_iff.mpr hle).ne'
  rw [wickTaylorCoeff, wickTaylorCoeff, hfac]; field_simp [hbin0]

/-- Coefficientwise form of the generating-function PDE
$\left(\sum_{k'=1}^k k' x_{k'} \partial_{x_{k'}} F\right)
F(-x_1, x_2, \dots, (-1)^k x_k) = \sum_{k'=1}^k k' x_{k'}$. -/
theorem wickTaylorCoeff_cauchy_pde {m : Fin k → ℕ} (hm : m ≠ 0) :
    ∑ m' ∈ Fintype.piFinset (fun i : Fin k ↦ Finset.Iic (m i)),
      ((multiplicityWeight m' : ℝ) * wickTaylorCoeff m') *
      ((-1 : ℝ) ^ (multiplicityWeight (m - m')) * wickTaylorCoeff (m - m')) =
    if multiplicityNorm m = 1 then (multiplicityWeight m : ℝ) else 0 := by
  let S := Fintype.piFinset (fun i : Fin k ↦ Finset.Iic (m i))
  have hm_mem : m ∈ S := by simp [S, Fintype.mem_piFinset]
  have h0_mem : (0 : Fin k → ℕ) ∈ S.erase m := by simp [S, Fintype.mem_piFinset, hm.symm]
  have hsub_eq : subMultiplicities m = (S.erase m).erase 0 := subMultiplicities_eq_erase_zero m
  rw [← Finset.add_sum_erase S _ hm_mem, ← Finset.add_sum_erase (S.erase m) _ h0_mem, ← hsub_eq]
  have hmm : m - m = 0 := funext fun _ ↦ Nat.sub_self _
  simp only [hmm, multiplicityWeight_zero, pow_zero, wickTaylorCoeff_zero, mul_one,
    Nat.cast_zero, zero_mul, zero_add]
  have hsum_neg :
      ∑ m' ∈ subMultiplicities m, ((multiplicityWeight m' : ℝ) * wickTaylorCoeff m') *
        ((-1 : ℝ) ^ (multiplicityWeight (m - m')) * wickTaylorCoeff (m - m')) =
      - ∑ m' ∈ subMultiplicities m, ((multiplicityWeight m' : ℝ) * wickTaylorCoeff m') *
        ((-1 : ℝ) ^ (multiplicityWeight (m - m') + 1) * wickTaylorCoeff (m - m')) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun m' _ ↦ by rw [pow_succ]; ring
  rw [hsum_neg]; have hpos := multiplicityNorm_pos_iff.mpr hm
  by_cases h1 : multiplicityNorm m = 1
  · simp only [h1, ↓reduceIte, subMultiplicities_eq_empty_of_norm_le_one h1.le,
      wickTaylorCoeff_of_norm_le_one h1.le, Finset.sum_empty, neg_zero, add_zero, mul_one]
  · simp only [h1, ↓reduceIte]; rw [← wickTaylorCoeff_recurrence_of_one_lt_norm (by omega)]; ring

/-- Homogeneous degree-$N$ Taylor coefficient of
$\lambda \mapsto F(x_1 \lambda, \dots, x_k \lambda^k)$. -/
noncomputable def degreeTaylorCoeff (k N : ℕ) (x : Fin k → ℝ) : ℝ :=
  ∑ m ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic N).filter
      (fun m ↦ multiplicityWeight m = N), wickTaylorCoeff m * ∏ i : Fin k, x i ^ (m i)

theorem degreeTaylorCoeff_def (k N : ℕ) (x : Fin k → ℝ) :
    degreeTaylorCoeff k N x = ∑ m ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic N).filter
        (fun m ↦ multiplicityWeight m = N), wickTaylorCoeff m * ∏ i : Fin k, x i ^ (m i) := by
  rw [degreeTaylorCoeff]

private lemma mem_degreeFilter {n : ℕ} {m : Fin k → ℕ} :
    m ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic n).filter
        (fun m ↦ multiplicityWeight m = n) ↔ multiplicityWeight m = n := by
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic, and_iff_right_iff_imp]
  intro h i; exact (apply_le_multiplicityWeight m i).trans h.le

@[simp] theorem degreeTaylorCoeff_zero (k : ℕ) (x : Fin k → ℝ) : degreeTaylorCoeff k 0 x = 1 := by
  rw [degreeTaylorCoeff_def, show (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic 0).filter
    (fun m ↦ multiplicityWeight m = 0) = {0} from by ext m; simp [funext_iff]]
  simp

@[simp] theorem degreeTaylorCoeff_succ_zero_vec (k N : ℕ) :
    degreeTaylorCoeff k (N + 1) (0 : Fin k → ℝ) = 0 := by
  rw [degreeTaylorCoeff_def]; refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm0 : m ≠ 0 := multiplicityWeight_pos_iff.mp (by rw [mem_degreeFilter.mp hm]; omega)
  rcases (by by_contra! h; exact hm0 (funext h) : ∃ i : Fin k, m i ≠ 0) with ⟨i, hi⟩
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]

theorem degreeTaylorCoeff_fin_one (N : ℕ) (x : Fin 1 → ℝ) :
    degreeTaylorCoeff 1 N x = x 0 ^ N / (N.factorial : ℝ) := by
  rw [degreeTaylorCoeff_def]
  have hset : (Fintype.piFinset fun _ : Fin 1 ↦ Finset.Iic N).filter
      (fun m ↦ multiplicityWeight m = N) = {fun _ ↦ N} := by
    ext m; rw [mem_degreeFilter, Finset.mem_singleton, multiplicityWeight_fin_one, funext_iff]
    exact ⟨fun h i ↦ by rw [Subsingleton.elim i 0]; exact h, fun h ↦ h 0⟩
  rw [hset, Finset.sum_singleton, wickTaylorCoeff_fin_one]; simp [div_eq_mul_inv, mul_comm]

private lemma prod_scaled_pow (x : Fin k → ℝ) (lam : ℝ) (m : Fin k → ℕ) :
    (∏ i : Fin k, (x i * lam ^ ((i : ℕ) + 1)) ^ (m i)) =
      (∏ i : Fin k, x i ^ (m i)) * lam ^ multiplicityWeight m := by
  rw [show (∏ i : Fin k, (x i * lam ^ ((i : ℕ) + 1)) ^ (m i)) =
    (∏ i : Fin k, x i ^ (m i)) * ∏ i : Fin k, (lam ^ ((i : ℕ) + 1)) ^ (m i) from by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ mul_pow _ _ _]
  rw [multiplicityWeight_def]; congr 1; simp_rw [← pow_mul]
  exact Finset.prod_pow_eq_pow_sum Finset.univ (fun i : Fin k ↦ ((i : ℕ) + 1) * m i) lam

/-- Expansion of the truncated generating polynomial at $(x_1\lambda, \dots, x_k\lambda^k)$
in powers of $\lambda$ via `degreeTaylorCoeff`. -/
theorem ansatzTaylorTrunc_scaled_eq (N : ℕ) (x : Fin k → ℝ) (lam : ℝ) :
    ansatzTaylorTrunc N (fun i ↦ x i * lam ^ ((i : ℕ) + 1)) =
      ∑ n ∈ Finset.range (N + 1), degreeTaylorCoeff k n x * lam ^ n := by
  rw [ansatzTaylorTrunc_def]
  rw [show ∑ m ∈ multiplicitiesUpTo k N,
      wickTaylorCoeff m * ∏ i : Fin k, (x i * lam ^ ((i : ℕ) + 1)) ^ (m i) =
    ∑ m ∈ multiplicitiesUpTo k N,
      (wickTaylorCoeff m * ∏ i : Fin k, x i ^ (m i)) * lam ^ multiplicityWeight m from
    Finset.sum_congr rfl fun m _ ↦ by rw [prod_scaled_pow, mul_assoc]]
  rw [← Finset.sum_fiberwise_of_maps_to (s := multiplicitiesUpTo k N)
    (t := Finset.range (N + 1)) (g := multiplicityWeight)
    (fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_multiplicitiesUpTo.mp hm)))
    (fun m ↦ (wickTaylorCoeff m * ∏ i : Fin k, x i ^ (m i)) * lam ^ multiplicityWeight m)]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hfilt : (multiplicitiesUpTo k N).filter (fun m ↦ multiplicityWeight m = n) =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic n).filter
        (fun m ↦ multiplicityWeight m = n) := by
    ext m; rw [Finset.mem_filter, mem_multiplicitiesUpTo, mem_degreeFilter]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.symm ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hn), h⟩⟩
  rw [hfilt, degreeTaylorCoeff_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m hm ↦ by rw [mem_degreeFilter.mp hm]

theorem ansatzTaylorTrunc_eq_sum_degreeTaylorCoeff (N : ℕ) (x : Fin k → ℝ) :
    ansatzTaylorTrunc N x = ∑ n ∈ Finset.range (N + 1), degreeTaylorCoeff k n x := by
  simpa using ansatzTaylorTrunc_scaled_eq N x 1

@[simp] theorem ansatzTaylorTrunc_zero_vec (N : ℕ) : ansatzTaylorTrunc N (0 : Fin k → ℝ) = 1 := by
  rw [ansatzTaylorTrunc_eq_sum_degreeTaylorCoeff, Finset.sum_range_succ']; simp

private lemma degree_cauchy_rhs (k N : ℕ) (x : Fin k → ℝ) :
    ∑ m ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic (N + 1)).filter
          (fun m ↦ multiplicityWeight m = N + 1),
        (if multiplicityNorm m = 1 then (multiplicityWeight m : ℝ) else 0) *
          ∏ i : Fin k, x i ^ (m i) =
      if h : N + 1 ≤ k then ((N : ℝ) + 1) * x ⟨N, h⟩ else 0 := by
  by_cases hk : N + 1 ≤ k
  · simp only [hk, ↓reduceDIte]; let m₀ : Fin k → ℕ := Pi.single (⟨N, hk⟩ : Fin k) 1
    rw [Finset.sum_eq_single m₀]
    · rw [Finset.prod_eq_single (⟨N, hk⟩ : Fin k)
        (fun j _ hj ↦ by simp [m₀, Pi.single_eq_of_ne hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [m₀]
    · intro m hm hmne; by_cases h1 : multiplicityNorm m = 1
      · rcases multiplicityNorm_eq_one_iff.mp h1 with ⟨i, rfl⟩
        have : (i : ℕ) + 1 = N + 1 := by
          simpa [multiplicityWeight_single] using mem_degreeFilter.mp hm
        exact absurd (congrArg (fun j ↦ Pi.single j 1)
          (Fin.ext (by dsimp; omega) : i = ⟨N, hk⟩)) hmne
      · simp [h1]
    · intro hnot; exact absurd (mem_degreeFilter.mpr (by simp [m₀])) hnot
  · simp only [hk, ↓reduceDIte]; refine Finset.sum_eq_zero fun m hm ↦ ?_
    by_cases h1 : multiplicityNorm m = 1
    · rcases multiplicityNorm_eq_one_iff.mp h1 with ⟨i, rfl⟩
      have : (i : ℕ) + 1 = N + 1 := by
        simpa [multiplicityWeight_single] using mem_degreeFilter.mp hm
      exact absurd (by have := i.isLt; omega : N + 1 ≤ k) hk
    · simp [h1]

/-- Symmetric univariate Cauchy-product identity for `degreeTaylorCoeff`. -/
theorem degreeTaylorCoeff_cauchy_sum (k N : ℕ) (x : Fin k → ℝ) :
    ∑ j ∈ Finset.range (N + 1), ((j + 1 : ℝ) * degreeTaylorCoeff k (j + 1) x) *
        ((-1 : ℝ) ^ (N - j) * degreeTaylorCoeff k (N - j) x) =
      if h : N + 1 ≤ k then (N + 1 : ℝ) * x ⟨N, h⟩ else 0 := by
  let D : ℕ → Finset (Fin k → ℕ) := fun n ↦
    (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic n).filter (fun m ↦ multiplicityWeight m = n)
  let g : (Fin k → ℕ) → (Fin k → ℕ) → ℝ := fun m' m'' ↦
    ((multiplicityWeight m' : ℝ) * wickTaylorCoeff m') *
      ((-1 : ℝ) ^ (multiplicityWeight m'') * wickTaylorCoeff m'') *
      ∏ i : Fin k, x i ^ (m' i + m'' i)
  calc
    ∑ j ∈ Finset.range (N + 1), ((j + 1 : ℝ) * degreeTaylorCoeff k (j + 1) x) *
        ((-1 : ℝ) ^ (N - j) * degreeTaylorCoeff k (N - j) x)
      = ∑ r ∈ Finset.range (N + 2), ((r : ℝ) * degreeTaylorCoeff k r x) *
          ((-1 : ℝ) ^ (N + 1 - r) * degreeTaylorCoeff k (N + 1 - r) x) := by
        rw [Finset.sum_range_succ' _ (N + 1)]; simp only [Nat.cast_zero, zero_mul, add_zero]
        exact Finset.sum_congr rfl fun j _ ↦ by push_cast; rfl
    _ = ∑ r ∈ Finset.range (N + 2), ∑ m' ∈ D r, ∑ m'' ∈ D (N + 1 - r), g m' m'' := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [degreeTaylorCoeff_def, degreeTaylorCoeff_def, Finset.mul_sum, Finset.mul_sum,
          Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun m' hm' ↦ Finset.sum_congr rfl fun m'' hm'' ↦ ?_
        dsimp [g]; rw [mem_degreeFilter.mp hm', mem_degreeFilter.mp hm'']
        rw [show (∏ i : Fin k, x i ^ (m' i + m'' i)) =
            (∏ i : Fin k, x i ^ m' i) * (∏ i : Fin k, x i ^ m'' i) from by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun _ _ ↦ pow_add _ _ _]
        ring
    _ = ∑ p ∈ (multiplicitiesUpTo k (N + 1)).sigma (fun m' ↦ D (N + 1 - multiplicityWeight m')),
          g p.1 p.2 := by
        rw [Finset.sum_sigma]; symm
        rw [← Finset.sum_fiberwise_of_maps_to (s := multiplicitiesUpTo k (N + 1))
          (t := Finset.range (N + 2)) (g := multiplicityWeight)
          (fun m' hm' ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_multiplicitiesUpTo.mp hm')))
          (fun m' ↦ ∑ m'' ∈ D (N + 1 - multiplicityWeight m'), g m' m'')]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [show (multiplicitiesUpTo k (N + 1)).filter (fun m' ↦ multiplicityWeight m' = r) = D r
          from by ext m'; rw [Finset.mem_filter, mem_multiplicitiesUpTo, mem_degreeFilter]
                  exact ⟨fun ⟨_, h⟩ ↦ h,
                    fun h ↦ ⟨h.symm ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hr), h⟩⟩]
        exact Finset.sum_congr rfl fun m' hm' ↦ by rw [mem_degreeFilter.mp hm']
    _ = ∑ q ∈ (D (N + 1)).sigma (fun m ↦ Fintype.piFinset (fun i : Fin k ↦ Finset.Iic (m i))),
          g q.2 (q.1 - q.2) := by
        refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) (fun p hp ↦ ?_)
          (fun p₁ _ p₂ _ hEq ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_)
        · rcases Finset.mem_sigma.mp hp with ⟨hm', hm''⟩
          have hw' := mem_multiplicitiesUpTo.mp hm'; have hw'' := mem_degreeFilter.mp hm''
          refine Finset.mem_sigma.mpr ⟨mem_degreeFilter.mpr ?_, by simp [Fintype.mem_piFinset]⟩
          dsimp; rw [multiplicityWeight_add, hw'']; omega
        · rcases p₁ with ⟨m₁', m₁''⟩; rcases p₂ with ⟨m₂', m₂''⟩
          have hsnd : m₁' = m₂' := by simpa using congrArg Sigma.snd hEq
          subst hsnd; have hfst := congrArg Sigma.fst hEq
          have hm'' : m₁'' = m₂'' := funext fun i ↦ Nat.add_left_cancel (congrFun hfst i)
          subst hm''; rfl
        · rcases Finset.mem_sigma.mp hq with ⟨hm, hm'⟩
          have hwm := mem_degreeFilter.mp hm
          have hle : q.2 ≤ q.1 := by simpa [Fintype.mem_piFinset, Pi.le_def] using hm'
          have hadd : q.2 + (q.1 - q.2) = q.1 := funext fun i ↦ Nat.add_sub_cancel' (hle i)
          refine ⟨⟨q.2, q.1 - q.2⟩, Finset.mem_sigma.mpr ⟨mem_multiplicitiesUpTo.mpr
            ((multiplicityWeight_le_of_le hle).trans hwm.le),
            mem_degreeFilter.mpr (by rw [multiplicityWeight_sub hle, hwm])⟩, by simp [hadd]⟩
        · have hsub : p.1 + p.2 - p.1 = p.2 := funext fun i ↦ Nat.add_sub_cancel_left _ _
          change g p.1 p.2 = g p.1 ((p.1 + p.2) - p.1); rw [hsub]
    _ = ∑ m ∈ D (N + 1), (if multiplicityNorm m = 1 then (multiplicityWeight m : ℝ) else 0) *
          ∏ i : Fin k, x i ^ (m i) := by
        rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm0 : m ≠ 0 := multiplicityWeight_pos_iff.mp (by rw [mem_degreeFilter.mp hm]; omega)
        rw [show ∑ m' ∈ Fintype.piFinset (fun i : Fin k ↦ Finset.Iic (m i)), g m' (m - m') =
            (∑ m' ∈ Fintype.piFinset (fun i : Fin k ↦ Finset.Iic (m i)),
              ((multiplicityWeight m' : ℝ) * wickTaylorCoeff m') *
                ((-1 : ℝ) ^ (multiplicityWeight (m - m')) * wickTaylorCoeff (m - m'))) *
              ∏ i : Fin k, x i ^ (m i) from by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m' hm' ↦ ?_
          have hle : m' ≤ m := by simpa [Fintype.mem_piFinset, Pi.le_def] using hm'
          dsimp [g]; rw [Finset.prod_congr rfl fun i _ ↦ by rw [Nat.add_sub_cancel' (hle i)]],
          wickTaylorCoeff_cauchy_pde hm0]
    _ = if h : N + 1 ≤ k then (N + 1 : ℝ) * x ⟨N, h⟩ else 0 := degree_cauchy_rhs k N x

/-- Univariate Cauchy-product recurrence for `degreeTaylorCoeff`. -/
theorem degreeTaylorCoeff_recurrence (k N : ℕ) (x : Fin k → ℝ) :
    (N + 1 : ℝ) * degreeTaylorCoeff k (N + 1) x =
      (if h : N + 1 ≤ k then (N + 1 : ℝ) * x ⟨N, h⟩ else 0) -
        ∑ j ∈ Finset.range N, ((j + 1 : ℝ) * degreeTaylorCoeff k (j + 1) x) *
          ((-1 : ℝ) ^ (N - j) * degreeTaylorCoeff k (N - j) x) := by
  have hsum := degreeTaylorCoeff_cauchy_sum k N x; rw [Finset.sum_range_succ] at hsum
  simp only [Nat.sub_self, pow_zero, degreeTaylorCoeff_zero, mul_one] at hsum; linarith

theorem degreeTaylorCoeff_one (k : ℕ) (x : Fin k → ℝ) :
    degreeTaylorCoeff k 1 x = if h : 0 < k then x ⟨0, h⟩ else 0 := by
  have h := degreeTaylorCoeff_recurrence k 0 x
  simp only [Nat.cast_zero, zero_add, one_mul, Finset.range_zero, Finset.sum_empty, sub_zero] at h
  exact h

end TaylorRecurrence

end Papers.arxiv_2309_07956
