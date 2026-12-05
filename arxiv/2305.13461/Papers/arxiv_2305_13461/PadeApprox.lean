module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Lelis, Diego Marques, Carlos Gustavo
   Moreira, Pavel Trojovský, "A Note On Transcendental Analytic Functions With Rational
   Coefficients Mapping $\mathbb{Q}$ Into Itself", arXiv:2305.13461,
   https://arxiv.org/abs/2305.13461. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Algebraic Padé Approximation and Denominator Clearing

Pure algebraic Padé rational approximation over $\mathbb{Q}$ and Diophantine denominator
clearing at $x = 1 / M$ for the proof of Lelis, Marques, Moreira, and Trojovský
(`arXiv:2305.13461`) under standard Lean axioms.

## Main declarations

* `exists_pade_approx_rat`: Constructs for every positive integer $t \ge 1$ (both even and odd)
  a Padé approximation pair $(P_1, Q_1)$ of degree at most $\lfloor (t + 1) / 2 \rfloor - j$
  with $Q_1(0) = 1$ and $Q_1(X) F(X) - P_1(X) = X^{t + 1 - j} S(X)$.
* `exists_common_den_poly_pair`: Produces a uniform positive integer common denominator $D$
  clearing $D \cdot M^m \cdot Q_1(1 / M)$ and $D \cdot M^m \cdot P_1(1 / M)$ to integers for
  all positive integers $M$.
* `pade_eval_lower_bound`: Establishes the Diophantine lower bound
  $(D \cdot \mathrm{den}(y) \cdot M^m)^{-1} \le \|Q_1(1 / M) y - P_1(1 / M)\|$ whenever
  $Q_1(1 / M) y - P_1(1 / M) \neq 0$.

## Source correspondence

Corresponds to the Padé approximation linear system, denominator clearing, and nonvanishing
lower-bound steps in Section 2 of `arXiv:2305.13461`, generalized uniformly to all positive
integers $t \ge 1$ by setting $d_P = \lfloor t / 2 \rfloor$ and
$d_Q = \lfloor (t + 1) / 2 \rfloor$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_13461

/-- Existence of an algebraic Padé rational approximation `(P₁, Q₁)` over `ℚ` to a truncated
power series `F(X) = ∑_{k=1}^t a_k X^k` with `a 0 = 0`, uniformly for every positive integer
`t ≥ 1`. Shifting by the trailing multiplicity `j` of the kernel polynomial yields `Q₁(0) = 1`,
degree bounds `Q₁.natDegree ≤ (t + 1) / 2 - j` and `P₁.natDegree ≤ (t + 1) / 2 - j`, and order
`t + 1 - j` divisibility `Q₁ * F - P₁ = X ^ (t + 1 - j) * S`. -/
theorem exists_pade_approx_rat {t : ℕ} (ht : 0 < t) (a : ℕ → ℚ) (ha0 : a 0 = 0) :
    let dQ := (t + 1) / 2
    let F : Polynomial ℚ := ∑ k ∈ Finset.Icc 1 t, Polynomial.C (a k) * Polynomial.X ^ k
    ∃ (j : ℕ) (P₁ Q₁ S : Polynomial ℚ),
      j ≤ dQ ∧ Q₁.coeff 0 = 1 ∧ Q₁.natDegree ≤ dQ - j ∧ P₁.natDegree ≤ dQ - j ∧
        Q₁ * F - P₁ = Polynomial.X ^ (t + 1 - j) * S := by
  intro dQ F
  let dP : ℕ := t / 2
  have hdPQ : dP + dQ = t := by dsimp [dP, dQ]; omega
  have hdP_le_dQ : dP ≤ dQ := by dsimp [dP, dQ]; omega
  have hdQ_le_t : dQ ≤ t := by dsimp [dQ]; omega
  let L : (Fin (dQ + 1) → ℚ) →ₗ[ℚ] (Fin dQ → ℚ) :=
    { toFun := fun q m ↦
        ((∑ i : Fin (dQ + 1), Polynomial.C (q i) * Polynomial.X ^ (i : ℕ)) * F).coeff
          (dP + 1 + (m : ℕ))
      map_add' := fun q₁ q₂ ↦ by
        ext m
        simp [Finset.sum_add_distrib, add_mul, map_add]
      map_smul' := fun c q ↦ by
        ext m
        simp [Polynomial.C_mul, mul_assoc, ← Finset.mul_sum, Polynomial.coeff_C_mul] }
  have hfin : Module.finrank ℚ (Fin dQ → ℚ) < Module.finrank ℚ (Fin (dQ + 1) → ℚ) := by
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun]
    exact Nat.lt_succ_self dQ
  have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hfin
  obtain ⟨q, hq_ker, hq_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hLq : L q = 0 := LinearMap.mem_ker.mp hq_ker
  let Q₀ : Polynomial ℚ :=
    ∑ i : Fin (dQ + 1), Polynomial.C (q i) * Polynomial.X ^ (i : ℕ)
  have hQ₀_coeff : ∀ k : ℕ,
      Q₀.coeff k = if hk : k < dQ + 1 then q ⟨k, hk⟩ else 0 := by
    intro k
    dsimp [Q₀]
    rw [Polynomial.finsetSum_coeff]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro i _ hi
        have hik : k ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
        simp [hik]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hik : k ≠ (i : ℕ) := fun h ↦ hk (h ▸ i.isLt)
      simp [hik]
  have hQ₀_ne : Q₀ ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hq_ne
    intro hzero
    have hci : Q₀.coeff (i : ℕ) = 0 := by rw [hzero, Polynomial.coeff_zero]
    rw [hQ₀_coeff] at hci
    split_ifs at hci with hk
    · exact hi hci
    · exact hk i.isLt
  have hQ₀_deg : Q₀.natDegree ≤ dQ := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
    rw [hQ₀_coeff]
    split_ifs with hlt
    · omega
    · rfl
  let j : ℕ := Q₀.natTrailingDegree
  have hj_nz : Q₀.coeff j ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hQ₀_ne
  have hj_le : j ≤ dQ := by
    by_contra hj_gt
    apply hj_nz
    rw [hQ₀_coeff]
    split_ifs with hlt
    · omega
    · rfl
  have hj_lt : ∀ k < j, Q₀.coeff k = 0 :=
    fun k hk ↦ Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk
  let Q : Polynomial ℚ := Polynomial.C (Q₀.coeff j)⁻¹ * Q₀
  have hQ_j : Q.coeff j = 1 := by
    simp [Q, Polynomial.coeff_C_mul, inv_mul_cancel₀ hj_nz]
  have hQ_lt : ∀ k < j, Q.coeff k = 0 := by
    intro k hk
    simp [Q, Polynomial.coeff_C_mul, hj_lt k hk]
  have hQ_deg : Q.natDegree ≤ dQ := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
    have hQ₀_N : Q₀.coeff N = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ₀_deg hN)
    simp [Q, Polynomial.coeff_C_mul, hQ₀_N]
  have hQF_mid : ∀ m : Fin dQ, (Q * F).coeff (dP + 1 + (m : ℕ)) = 0 := by
    intro m
    have hm : (Q₀ * F).coeff (dP + 1 + (m : ℕ)) = 0 := by
      have hLqm : L q m = 0 := by rw [hLq]; rfl
      exact hLqm
    have hmul : Q * F = Polynomial.C (Q₀.coeff j)⁻¹ * (Q₀ * F) := by
      dsimp [Q]
      rw [mul_assoc]
    rw [hmul, Polynomial.coeff_C_mul, hm, mul_zero]
  have hF_full : F = ∑ k ∈ Finset.Icc 0 t, Polynomial.C (a k) * Polynomial.X ^ k := by
    have hIcc : Finset.Icc 0 t = insert 0 (Finset.Icc 1 t) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert (by simp), ha0, Polynomial.C_0, zero_mul, zero_add]
  have hF0 : F.coeff 0 = 0 := by
    rw [hF_full, Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · simp [ha0]
    · intro k _ hk0
      simp [hk0.symm]
    · intro hmem
      exact False.elim (hmem (Finset.left_mem_Icc.mpr (Nat.zero_le t)))
  have hXdvdF : Polynomial.X ∣ F := Polynomial.X_dvd_iff.mpr hF0
  have hXjdvdQ : Polynomial.X ^ j ∣ Q := Polynomial.X_pow_dvd_iff.mpr hQ_lt
  have hXdvdQF : Polynomial.X ^ (j + 1) ∣ Q * F := by
    rw [pow_succ]
    exact mul_dvd_mul hXjdvdQ hXdvdF
  have hQF_low : ∀ k ≤ j, (Q * F).coeff k = 0 :=
    fun k hk ↦ Polynomial.X_pow_dvd_iff.mp hXdvdQF k (Nat.lt_succ_of_le hk)
  let P : Polynomial ℚ :=
    ∑ k ∈ Finset.Icc (j + 1) dP, Polynomial.C ((Q * F).coeff k) * Polynomial.X ^ k
  have hP_coeff : ∀ k : ℕ,
      P.coeff k = if k ∈ Finset.Icc (j + 1) dP then (Q * F).coeff k else 0 := by
    intro k
    dsimp [P]
    rw [Polynomial.finsetSum_coeff]
    split_ifs with hk
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        simp [hik.symm]
      · intro hmem
        exact False.elim (hmem hk)
    · refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : k ≠ i := fun h ↦ hk (h ▸ hi)
      simp [hik]
  have hsub_coeff : ∀ k < t + 1, (Q * F - P).coeff k = 0 := by
    intro k hk
    rw [Polynomial.coeff_sub, hP_coeff]
    by_cases hkj : k ≤ j
    · have hk_not : k ∉ Finset.Icc (j + 1) dP := by
        rw [Finset.mem_Icc]
        omega
      simp [hk_not, hQF_low k hkj]
    · by_cases hkdP : k ≤ dP
      · have hk_in : k ∈ Finset.Icc (j + 1) dP := by
          rw [Finset.mem_Icc]
          omega
        simp [hk_in]
      · have hk_not : k ∉ Finset.Icc (j + 1) dP := by
          rw [Finset.mem_Icc]
          omega
        have hm_lt : k - (dP + 1) < dQ := by omega
        let m : Fin dQ := ⟨k - (dP + 1), hm_lt⟩
        have hm_eq : dP + 1 + (m : ℕ) = k := by dsimp [m]; omega
        have hQF_k : (Q * F).coeff k = 0 := by
          rw [← hm_eq]
          exact hQF_mid m
        simp [hk_not, hQF_k]
  obtain ⟨S, hS⟩ := Polynomial.X_pow_dvd_iff.mpr hsub_coeff
  let Q₁ : Polynomial ℚ :=
    ∑ i ∈ Finset.range (dQ + 1 - j), Polynomial.C (Q.coeff (j + i)) * Polynomial.X ^ i
  let P₁ : Polynomial ℚ :=
    ∑ k ∈ Finset.Icc (j + 1) dP, Polynomial.C ((Q * F).coeff k) * Polynomial.X ^ (k - j)
  have hQ₁_coeff : ∀ i : ℕ,
      Q₁.coeff i = if i < dQ + 1 - j then Q.coeff (j + i) else 0 := by
    intro i
    dsimp [Q₁]
    rw [Polynomial.finsetSum_coeff]
    split_ifs with hi
    · rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hri
        simp [hri.symm]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr hi))
    · refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      have hri : i ≠ r := by omega
      simp [hri]
  have hQ₁_zero : Q₁.coeff 0 = 1 := by
    rw [hQ₁_coeff]
    split_ifs with h0
    · simpa using hQ_j
    · omega
  have hQ₁_deg : Q₁.natDegree ≤ dQ - j := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [hQ₁_coeff]
    split_ifs with hlt
    · omega
    · rfl
  have hP₁_deg : P₁.natDegree ≤ dQ - j := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    dsimp [P₁]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hkn : n ≠ k - j := by omega
    simp [hkn]
  have hQ_eq : Q = Polynomial.X ^ j * Q₁ := by
    ext k
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hjk
    · rw [hQ₁_coeff]
      split_ifs with hlt
      · rw [Nat.add_sub_cancel' hjk]
      · have hk_gt : dQ < k := by omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ_deg hk_gt)
    · exact hQ_lt k (lt_of_not_ge hjk)
  have hP_eq : P = Polynomial.X ^ j * P₁ := by
    calc
      P = ∑ k ∈ Finset.Icc (j + 1) dP, Polynomial.C ((Q * F).coeff k) * Polynomial.X ^ k := rfl
      _ = ∑ k ∈ Finset.Icc (j + 1) dP,
            Polynomial.X ^ j * (Polynomial.C ((Q * F).coeff k) * Polynomial.X ^ (k - j)) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          have hjk : j ≤ k := by omega
          calc
            Polynomial.C ((Q * F).coeff k) * Polynomial.X ^ k
                = Polynomial.C ((Q * F).coeff k) *
                    (Polynomial.X ^ j * Polynomial.X ^ (k - j)) := by
                  rw [← pow_add, Nat.add_sub_cancel' hjk]
            _ = Polynomial.X ^ j *
                  (Polynomial.C ((Q * F).coeff k) * Polynomial.X ^ (k - j)) := by ring
      _ = Polynomial.X ^ j * P₁ := (Finset.mul_sum _ _ _).symm
  have h_eq : Q₁ * F - P₁ = Polynomial.X ^ (t + 1 - j) * S := by
    have hXj_ne : (Polynomial.X ^ j : Polynomial ℚ) ≠ 0 :=
      pow_ne_zero j Polynomial.X_ne_zero
    apply mul_left_cancel₀ hXj_ne
    have hpow :
        (Polynomial.X ^ (t + 1) : Polynomial ℚ) =
          Polynomial.X ^ j * Polynomial.X ^ (t + 1 - j) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      Polynomial.X ^ j * (Q₁ * F - P₁)
          = (Polynomial.X ^ j * Q₁) * F - Polynomial.X ^ j * P₁ := by ring
      _ = Q * F - P := by rw [← hQ_eq, ← hP_eq]
      _ = Polynomial.X ^ (t + 1) * S := hS
      _ = Polynomial.X ^ j * (Polynomial.X ^ (t + 1 - j) * S) := by rw [hpow, mul_assoc]
  exact ⟨j, P₁, Q₁, S, hj_le, hQ₁_zero, hQ₁_deg, hP₁_deg, h_eq⟩

private lemma mul_eval_one_div_mem_range_intCast {R : Polynomial ℚ} {m D M : ℕ}
    (hR : R.natDegree ≤ m) (hD_dvd : ∀ i ∈ Finset.range (m + 1), (R.coeff i).den ∣ D)
    (hM : 0 < M) :
    (D : ℚ) * (M : ℚ) ^ m * R.eval ((1 : ℚ) / M) ∈ Set.range ((↑) : ℤ → ℚ) := by
  have hM_ne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hR), Finset.mul_sum]
  let z : ℕ → ℤ := fun i ↦
    ((D / (R.coeff i).den : ℕ) : ℤ) * (R.coeff i).num * (M : ℤ) ^ (m - i)
  refine ⟨∑ i ∈ Finset.range (m + 1), z i, ?_⟩
  rw [Int.cast_sum]
  symm
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hden_ne : ((R.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (R.coeff i).den_nz
  have hk_nat : D / (R.coeff i).den * (R.coeff i).den = D := Nat.div_mul_cancel (hD_dvd i hi)
  have hk_rat : ((D / (R.coeff i).den : ℕ) : ℚ) * (R.coeff i).den = (D : ℚ) := by
    exact_mod_cast hk_nat
  have hD_rat :
      (D : ℚ) * R.coeff i = (((D / (R.coeff i).den : ℕ) : ℤ) * (R.coeff i).num : ℤ) := by
    calc
      (D : ℚ) * R.coeff i
          = (((D / (R.coeff i).den : ℕ) : ℚ) * (R.coeff i).den) *
              (((R.coeff i).num : ℚ) / (R.coeff i).den) := by
            rw [hk_rat, Rat.num_div_den]
      _ = ((D / (R.coeff i).den : ℕ) : ℚ) * (R.coeff i).num := by field_simp [hden_ne]
      _ = (((D / (R.coeff i).den : ℕ) : ℤ) * (R.coeff i).num : ℤ) := by push_cast; rfl
  have hM_pow : (M : ℚ) ^ m * ((1 : ℚ) / M) ^ i = (((M : ℤ) ^ (m - i) : ℤ) : ℚ) := by
    have hm_eq : (m - i) + i = m := Nat.sub_add_cancel hi_le
    calc
      (M : ℚ) ^ m * ((1 : ℚ) / M) ^ i
          = (M : ℚ) ^ (m - i) * ((M : ℚ) ^ i * ((1 : ℚ) / M) ^ i) := by
            rw [← mul_assoc, ← pow_add, hm_eq]
      _ = (M : ℚ) ^ (m - i) * ((M : ℚ) * ((1 : ℚ) / M)) ^ i := by rw [← mul_pow]
      _ = (M : ℚ) ^ (m - i) := by rw [mul_div_cancel₀ _ hM_ne, one_pow, mul_one]
      _ = (((M : ℤ) ^ (m - i) : ℤ) : ℚ) := by push_cast; rfl
  calc
    (D : ℚ) * (M : ℚ) ^ m * (R.coeff i * ((1 : ℚ) / M) ^ i)
        = ((D : ℚ) * R.coeff i) * ((M : ℚ) ^ m * ((1 : ℚ) / M) ^ i) := by ring
    _ = ((((D / (R.coeff i).den : ℕ) : ℤ) * (R.coeff i).num : ℤ) : ℚ) *
          (((M : ℤ) ^ (m - i) : ℤ) : ℚ) := by
          rw [hD_rat, hM_pow]
    _ = (z i : ℚ) := by dsimp [z]; push_cast; rfl

/-- Given rational polynomials `P₁` and `Q₁` of degree at most `m`, there exists a positive
integer common denominator `D` such that `(D : ℚ) * (M : ℚ) ^ m * Q₁.eval (1 / M)` and
`(D : ℚ) * (M : ℚ) ^ m * P₁.eval (1 / M)` are integers for every positive integer `M`. -/
theorem exists_common_den_poly_pair (P₁ Q₁ : Polynomial ℚ) (m : ℕ)
    (hP : P₁.natDegree ≤ m) (hQ : Q₁.natDegree ≤ m) :
    ∃ D : ℕ, 0 < D ∧ ∀ M : ℕ, 0 < M →
      ((D : ℚ) * (M : ℚ) ^ m * Q₁.eval ((1 : ℚ) / M) ∈ Set.range ((↑) : ℤ → ℚ)) ∧
      ((D : ℚ) * (M : ℚ) ^ m * P₁.eval ((1 : ℚ) / M) ∈ Set.range ((↑) : ℤ → ℚ)) := by
  let D : ℕ := ∏ i ∈ Finset.range (m + 1), (P₁.coeff i).den * (Q₁.coeff i).den
  have hD_pos : 0 < D := by
    refine Finset.prod_pos fun i _ ↦ ?_
    exact Nat.mul_pos (P₁.coeff i).pos (Q₁.coeff i).pos
  have hP_dvd : ∀ i ∈ Finset.range (m + 1), (P₁.coeff i).den ∣ D := by
    intro i hi
    exact dvd_trans (dvd_mul_right _ _) (Finset.dvd_prod_of_mem _ hi)
  have hQ_dvd : ∀ i ∈ Finset.range (m + 1), (Q₁.coeff i).den ∣ D := by
    intro i hi
    exact dvd_trans (dvd_mul_left _ _) (Finset.dvd_prod_of_mem _ hi)
  refine ⟨D, hD_pos, fun M hM ↦ ⟨?_, ?_⟩⟩
  · exact mul_eval_one_div_mem_range_intCast hQ hQ_dvd hM
  · exact mul_eval_one_div_mem_range_intCast hP hP_dvd hM

/-- Diophantine lower bound for a nonvanishing linear form `Q₁(1 / M) * y - P₁(1 / M)` with
`y : ℚ`, using a common denominator `D` clearing `Q₁(1 / M)` and `P₁(1 / M)` up to `M ^ m`. -/
theorem pade_eval_lower_bound {P₁ Q₁ : Polynomial ℚ} {m D : ℕ} (hD : 0 < D)
    (hQ_int : ∀ M : ℕ, 0 < M →
      (D : ℚ) * (M : ℚ) ^ m * Q₁.eval ((1 : ℚ) / M) ∈ Set.range ((↑) : ℤ → ℚ))
    (hP_int : ∀ M : ℕ, 0 < M →
      (D : ℚ) * (M : ℚ) ^ m * P₁.eval ((1 : ℚ) / M) ∈ Set.range ((↑) : ℤ → ℚ))
    {M : ℕ} (hM : 0 < M) {y : ℚ}
    (hne : Q₁.eval ((1 : ℚ) / M) * y - P₁.eval ((1 : ℚ) / M) ≠ 0) :
    ((D : ℝ) * (y.den : ℝ) * (M : ℝ) ^ m)⁻¹ ≤
      ‖(Q₁.map (algebraMap ℚ ℂ)).eval (((1 : ℚ) / M : ℚ) : ℂ) * ((y : ℚ) : ℂ) -
        (P₁.map (algebraMap ℚ ℂ)).eval (((1 : ℚ) / M : ℚ) : ℂ)‖ := by
  obtain ⟨aQ, haQ⟩ := hQ_int M hM
  obtain ⟨aP, haP⟩ := hP_int M hM
  let r : ℚ := Q₁.eval ((1 : ℚ) / M) * y - P₁.eval ((1 : ℚ) / M)
  let z₀ : ℤ := aQ * y.num - (y.den : ℤ) * aP
  have hden_ne : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hy_clear : (y.den : ℚ) * y = (y.num : ℚ) := by
    calc
      (y.den : ℚ) * y = (y.den : ℚ) * ((y.num : ℚ) / (y.den : ℚ)) := by rw [Rat.num_div_den]
      _ = (y.num : ℚ) := mul_div_cancel₀ _ hden_ne
  have hmul_eq : (D : ℚ) * (y.den : ℚ) * (M : ℚ) ^ m * r = (z₀ : ℚ) := by
    calc
      (D : ℚ) * (y.den : ℚ) * (M : ℚ) ^ m * r
          = ((D : ℚ) * (M : ℚ) ^ m * Q₁.eval ((1 : ℚ) / M)) * ((y.den : ℚ) * y) -
              (y.den : ℚ) * ((D : ℚ) * (M : ℚ) ^ m * P₁.eval ((1 : ℚ) / M)) := by
            dsimp [r]; ring
      _ = (aQ : ℚ) * (y.num : ℚ) - (y.den : ℚ) * (aP : ℚ) := by
            rw [← haQ, ← haP, hy_clear]
      _ = (z₀ : ℚ) := by dsimp [z₀]; push_cast; ring
  have hD_pos_q : (0 : ℚ) < D := Nat.cast_pos.mpr hD
  have hden_pos_q : (0 : ℚ) < y.den := Nat.cast_pos.mpr y.pos
  have hM_pos_q : (0 : ℚ) < M := Nat.cast_pos.mpr hM
  have hfactor_pos_q : (0 : ℚ) < (D : ℚ) * (y.den : ℚ) * (M : ℚ) ^ m := by positivity
  have hz₀_ne : z₀ ≠ 0 := by
    intro hz
    have hq_zero : (D : ℚ) * (y.den : ℚ) * (M : ℚ) ^ m * r = 0 := by
      rw [hmul_eq, hz, Int.cast_zero]
    rcases mul_eq_zero.mp hq_zero with hfac | hr
    · exact ne_of_gt hfactor_pos_q hfac
    · exact hne hr
  have hz₀_abs : (1 : ℝ) ≤ |(z₀ : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |z₀| := Int.one_le_abs hz₀_ne
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|z₀| : ℤ) : ℝ) := Int.cast_le.mpr h1
    simpa [Int.cast_abs] using h2
  have hmul_real : ((D : ℝ) * (y.den : ℝ) * (M : ℝ) ^ m) * (r : ℝ) = (z₀ : ℝ) := by
    have h := congrArg ((↑) : ℚ → ℝ) hmul_eq
    simpa [Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_pow] using h
  have hD_pos_r : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hden_pos_r : (0 : ℝ) < y.den := Nat.cast_pos.mpr y.pos
  have hM_pos_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hfactor_pos_r : (0 : ℝ) < (D : ℝ) * (y.den : ℝ) * (M : ℝ) ^ m := by positivity
  have hprod_abs : ((D : ℝ) * (y.den : ℝ) * (M : ℝ) ^ m) * |(r : ℝ)| = |(z₀ : ℝ)| := by
    rw [← abs_of_pos hfactor_pos_r, ← abs_mul, hmul_real]
  have hinv_le : ((D : ℝ) * (y.den : ℝ) * (M : ℝ) ^ m)⁻¹ ≤ |(r : ℝ)| := by
    rw [inv_le_iff_one_le_mul₀' hfactor_pos_r, hprod_abs]
    exact hz₀_abs
  have hQ_eval : (Q₁.map (algebraMap ℚ ℂ)).eval (((1 : ℚ) / M : ℚ) : ℂ) =
      ((Q₁.eval ((1 : ℚ) / M) : ℚ) : ℂ) := by
    rw [Polynomial.eval_map, ← eq_ratCast (algebraMap ℚ ℂ) ((1 : ℚ) / M),
      Polynomial.eval₂_hom, eq_ratCast]
  have hP_eval : (P₁.map (algebraMap ℚ ℂ)).eval (((1 : ℚ) / M : ℚ) : ℂ) =
      ((P₁.eval ((1 : ℚ) / M) : ℚ) : ℂ) := by
    rw [Polynomial.eval_map, ← eq_ratCast (algebraMap ℚ ℂ) ((1 : ℚ) / M),
      Polynomial.eval₂_hom, eq_ratCast]
  have hr_norm : ‖(Q₁.map (algebraMap ℚ ℂ)).eval (((1 : ℚ) / M : ℚ) : ℂ) * ((y : ℚ) : ℂ) -
      (P₁.map (algebraMap ℚ ℂ)).eval (((1 : ℚ) / M : ℚ) : ℂ)‖ = |(r : ℝ)| := by
    rw [hQ_eval, hP_eval]
    have hcast : ((Q₁.eval ((1 : ℚ) / M) : ℚ) : ℂ) * ((y : ℚ) : ℂ) -
        ((P₁.eval ((1 : ℚ) / M) : ℚ) : ℂ) = ((r : ℚ) : ℂ) := by
      dsimp [r]
      push_cast
      rfl
    rw [hcast, Complex.norm_ratCast]
  rw [hr_norm]
  exact hinv_le

end Papers.arxiv_2305_13461
