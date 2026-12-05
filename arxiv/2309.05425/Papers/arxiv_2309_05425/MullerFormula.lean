module

public import Papers.arxiv_2309_05425.LegendrePoly

/-!
# Iterated Müller Formula and Derivative Bounds for Orthonormal Legendre Polynomials

Develops the recursive and closed-form product representations of the iterated Müller expansion
coefficients `mullerCoeff`, proves the first-order and `r`-th order Müller expansions of
`legendreONDeriv`, and establishes polynomial upper bounds, benchmark-range lower bounds, and
uniform `L^∞([-1, 1])` derivative estimates for orthonormal Legendre polynomials.

## Main declarations

* `mullerCoeff`, `mullerCoeff_zero`, `mullerCoeff_one`, `mullerCoeff_succ_succ`,
  `mullerCoeff_nonneg`, `mullerCoeff_eq_zero_of_gt`.
* `legendreONDeriv_one`, `legendreONDeriv_eq_mullerSum`, `mullerCoeff_eq_closed`,
  `mullerCoeff_eq_zero_of_not_even`, `mullerCoeff_le_pow`, `mullerCoeff_ge_of_range`.
* `abs_legendreONDeriv_le_at_one`, `abs_legendreONDeriv_le_sqrt_two_mul_pow`,
  `abs_legendreONDeriv_le_mul_pow`.

## Source correspondence

* `Leg_r,0__Ver6.tex` (`arXiv:2309.05425v1`):
  - Section 3 (`\label{Muller}`, L414–480): Müller derivative expansion,
    iterated `r`-th derivative representation, and polynomial-growth bound on iterated
    coefficients.
  - Section 5 (L1016–1050, L1205–1236): benchmark-range lower bounds for `mullerCoeff` and
    derivative bounds on `[-1, 1]`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Nat Real Polynomial

namespace Papers.arxiv_2309_05425

/-- Iterated Müller coefficient `mullerCoeff r k l` representing the weight of `\varphi_l` in
`(2^r \sqrt{k + 1/2})⁻¹ \varphi_k^{(r)}`. -/
def mullerCoeff : ℕ → ℕ → ℕ → ℝ
  | 0, k, l => if k = l then 1 else 0
  | 1, k, l => if l < k ∧ Odd (k + l) then 1 else 0
  | r + 2, k, l =>
    ∑ l₁ ∈ Finset.range k,
      if Odd (k + l₁) then ((l₁ : ℝ) + 1 / 2) * mullerCoeff (r + 1) l₁ l else 0

/-- Base case `mullerCoeff 0 k l`. -/
@[simp] theorem mullerCoeff_zero (k l : ℕ) :
    mullerCoeff 0 k l = if k = l then 1 else 0 := rfl

/-- First-order case `mullerCoeff 1 k l`. -/
@[simp] theorem mullerCoeff_one (k l : ℕ) :
    mullerCoeff 1 k l = if l < k ∧ Odd (k + l) then 1 else 0 := rfl

/-- Recursive recurrence step for `mullerCoeff (r + 2) k l`. -/
theorem mullerCoeff_succ_succ (r k l : ℕ) :
    mullerCoeff (r + 2) k l =
      ∑ l₁ ∈ Finset.range k,
        if Odd (k + l₁) then ((l₁ : ℝ) + 1 / 2) * mullerCoeff (r + 1) l₁ l else 0 := rfl

/-- Nonnegativity of `mullerCoeff r k l`. -/
theorem mullerCoeff_nonneg (r k l : ℕ) : 0 ≤ mullerCoeff r k l := by
  induction r generalizing k with
  | zero => rw [mullerCoeff_zero]; split_ifs <;> norm_num
  | succ r ih =>
    rcases r with _ | r
    · rw [mullerCoeff_one]; split_ifs <;> norm_num
    · rw [mullerCoeff_succ_succ]
      exact Finset.sum_nonneg fun l₁ _ ↦ by
        split_ifs
        · exact mul_nonneg (by positivity) (ih l₁)
        · exact le_rfl

/-- Vanishing of `mullerCoeff r k l` when `k < l + r` and `1 ≤ r`. -/
theorem mullerCoeff_eq_zero_of_gt {r k l : ℕ} (hr : 1 ≤ r) (h : k < l + r) :
    mullerCoeff r k l = 0 := by
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
    rcases r with _ | r
    · rw [mullerCoeff_one]; simp [show ¬ l < k by omega]
    · rw [mullerCoeff_succ_succ]
      refine Finset.sum_eq_zero fun l₁ hl₁ ↦ ?_
      have hl₁_lt : l₁ < k := Finset.mem_range.mp hl₁
      split_ifs
      · rw [ih (by omega) (by omega), mul_zero]
      · rfl

private lemma iterate_derivative_C_mul (r : ℕ) (c : ℝ) (p : ℝ[X]) :
    Polynomial.derivative^[r] (Polynomial.C c * p) =
      Polynomial.C c * Polynomial.derivative^[r] p := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      Polynomial.derivative_C_mul]

private lemma filter_odd_range_succ_succ (k : ℕ) :
    (Finset.range (k + 2)).filter (fun l ↦ Odd ((k + 2) + l)) =
      insert (k + 1) ((Finset.range k).filter (fun l ↦ Odd (k + l))) := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ⟨hl, hodd⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl1 | rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hl1 with hlk | hlk
      · right; refine ⟨hlk, ?_⟩
        rw [show (k + 2) + l = (k + l) + 2 by omega, Nat.odd_add] at hodd; simpa using hodd
      · subst l; exfalso; exact Nat.not_even_iff_odd.mpr hodd ⟨k + 1, by omega⟩
    · left; rfl
  · rintro (rfl | ⟨hlk, hodd⟩)
    · refine ⟨Nat.lt_succ_self _, ⟨k + 1, by omega⟩⟩
    · refine ⟨by omega, ?_⟩
      rw [show (k + 2) + l = (k + l) + 2 by omega, Nat.odd_add]; simpa using hodd

private lemma derivative_legendre_eq_sum (k : ℕ) :
    Polynomial.derivative (Polynomial.legendre k) =
      ∑ l ∈ (Finset.range k).filter (fun l ↦ Odd (k + l)),
        Polynomial.C (2 * (l : ℝ) + 1) * Polynomial.legendre l := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · simp [Finset.filter_singleton]
    · have hstep : Polynomial.derivative (Polynomial.legendre (k + 2)) =
          Polynomial.C (2 * (k : ℝ) + 3) * Polynomial.legendre (k + 1) +
            Polynomial.derivative (Polynomial.legendre k) :=
        eq_add_of_sub_eq (derivative_legendre_succ_two_sub k)
      rw [hstep, ih k (by omega), filter_odd_range_succ_succ, Finset.sum_insert (by simp),
        show (2 : ℝ) * ((k + 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 3 by push_cast; ring]

private lemma derivative_legendrePolyON_eq_sum (k : ℕ) :
    Polynomial.derivative (legendrePolyON k) =
      Polynomial.C (2 * Real.sqrt ((k : ℝ) + 1 / 2)) *
        ∑ l ∈ (Finset.range k).filter (fun l ↦ Odd (k + l)),
          Polynomial.C (Real.sqrt ((l : ℝ) + 1 / 2)) * legendrePolyON l := by
  rw [legendrePolyON_def, Polynomial.derivative_C_mul, derivative_legendre_eq_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [legendrePolyON_def, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul,
    ← Polynomial.C_mul, ← Polynomial.C_mul]
  congr 1
  rw [show 2 * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) *
      Real.sqrt ((l : ℝ) + 1 / 2) =
      Real.sqrt ((k : ℝ) + 1 / 2) * (2 * (Real.sqrt ((l : ℝ) + 1 / 2) *
        Real.sqrt ((l : ℝ) + 1 / 2))) by ring,
    Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (l : ℝ) + 1 / 2)]
  congr 1; ring

/-- **Müller formula** for the first derivative of `\varphi_k`:
`\varphi_k'(t) = 2\sqrt{k + 1/2} \sum^*_{l=0}^{k-1} \sqrt{l + 1/2}\, \varphi_l(t)`. -/
theorem legendreONDeriv_one (k : ℕ) (t : ℝ) :
    legendreONDeriv 1 k t = 2 * Real.sqrt ((k : ℝ) + 1 / 2) *
      ∑ l ∈ (Finset.range k).filter (fun l ↦ Odd (k + l)),
        Real.sqrt ((l : ℝ) + 1 / 2) * legendreON l t := by
  rw [legendreONDeriv_def]
  dsimp only
  rw [Function.iterate_one, derivative_legendrePolyON_eq_sum, Polynomial.eval_mul,
    Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, legendreON_def]

private lemma iterate_derivative_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (r : ℕ) :
    Polynomial.derivative^[r] (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.derivative^[r] (f i) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_sum]
    simp_rw [Function.iterate_succ_apply']

/-- Iterated Müller representation for `\varphi_k^{(r)}(t)` (`1 ≤ r`). -/
theorem legendreONDeriv_eq_mullerSum {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (t : ℝ) :
    legendreONDeriv r k t = (2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) *
      ∑ l ∈ Finset.Icc 0 (k - r),
        Real.sqrt ((l : ℝ) + 1 / 2) * mullerCoeff r k l * legendreON l t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction m generalizing k with
  | zero =>
    rw [zero_add, pow_one, legendreONDeriv_one]; congr 1
    by_cases hk : k = 0
    · subst hk; simp
    · have hsub : Finset.Icc 0 (k - 1) = Finset.range k := by
        ext l; simp only [Finset.mem_Icc, Finset.mem_range, zero_le, true_and]; omega
      rw [hsub, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hiff : (l < k ∧ Odd (k + l)) ↔ Odd (k + l) := and_iff_right (Finset.mem_range.mp hl)
      simp only [mullerCoeff_one, hiff]; split_ifs <;> ring
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have hpoly : Polynomial.derivative^[m + 2] (legendrePolyON k) =
        Polynomial.C (2 * Real.sqrt ((k : ℝ) + 1 / 2)) *
          ∑ l₁ ∈ (Finset.range k).filter (fun l₁ ↦ Odd (k + l₁)),
            Polynomial.C (Real.sqrt ((l₁ : ℝ) + 1 / 2)) *
              Polynomial.derivative^[m + 1] (legendrePolyON l₁) := by
      rw [Function.iterate_succ_apply, derivative_legendrePolyON_eq_sum, iterate_derivative_C_mul,
        iterate_derivative_sum]
      congr 1; exact Finset.sum_congr rfl fun l₁ _ ↦ iterate_derivative_C_mul (m + 1) _ _
    have hev : legendreONDeriv (m + 2) k t = 2 * Real.sqrt ((k : ℝ) + 1 / 2) *
        ∑ l₁ ∈ (Finset.range k).filter (fun l₁ ↦ Odd (k + l₁)),
          Real.sqrt ((l₁ : ℝ) + 1 / 2) * legendreONDeriv (m + 1) l₁ t := by
      rw [legendreONDeriv_def]
      dsimp only
      rw [hpoly, Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum]
      congr 1; refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        legendreONDeriv_def]
    rw [hev]
    have hterm (l₁ : ℕ) (hl₁ : l₁ ∈ (Finset.range k).filter (fun l₁ ↦ Odd (k + l₁))) :
        Real.sqrt ((l₁ : ℝ) + 1 / 2) * legendreONDeriv (m + 1) l₁ t =
        (2 : ℝ) ^ (m + 1) * ∑ l ∈ Finset.Icc 0 (k - (m + 2)),
          ((l₁ : ℝ) + 1 / 2) * mullerCoeff (m + 1) l₁ l *
            (Real.sqrt ((l : ℝ) + 1 / 2) * legendreON l t) := by
      have hl₁_lt : l₁ < k := (Finset.mem_filter.mp hl₁).1 |> Finset.mem_range.mp
      have hsubset : Finset.Icc 0 (l₁ - (m + 1)) ⊆ Finset.Icc 0 (k - (m + 2)) :=
        Finset.Icc_subset_Icc_right (by omega)
      have hsq : Real.sqrt ((l₁ : ℝ) + 1 / 2) * Real.sqrt ((l₁ : ℝ) + 1 / 2) =
          (l₁ : ℝ) + 1 / 2 := Real.mul_self_sqrt (by positivity)
      have hsub_eq : ∑ l ∈ Finset.Icc 0 (l₁ - (m + 1)),
            Real.sqrt ((l : ℝ) + 1 / 2) * mullerCoeff (m + 1) l₁ l * legendreON l t =
          ∑ l ∈ Finset.Icc 0 (k - (m + 2)),
            Real.sqrt ((l : ℝ) + 1 / 2) * mullerCoeff (m + 1) l₁ l * legendreON l t := by
        refine Finset.sum_subset hsubset fun l hl hln ↦ ?_
        have hl_gt : l₁ - (m + 1) < l := by
          simp only [Finset.mem_Icc, zero_le, true_and] at hl hln; omega
        rw [mullerCoeff_eq_zero_of_gt hm1 (by omega), mul_zero, zero_mul]
      rw [ih l₁ hm1, hsub_eq, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hmul : Real.sqrt ((l₁ : ℝ) + 1 / 2) * ((2 : ℝ) ^ (m + 1) *
          Real.sqrt ((l₁ : ℝ) + 1 / 2)) = (2 : ℝ) ^ (m + 1) * ((l₁ : ℝ) + 1 / 2) := by
        calc
          Real.sqrt ((l₁ : ℝ) + 1 / 2) * ((2 : ℝ) ^ (m + 1) * Real.sqrt ((l₁ : ℝ) + 1 / 2))
              = (2 : ℝ) ^ (m + 1) * (Real.sqrt ((l₁ : ℝ) + 1 / 2) *
                  Real.sqrt ((l₁ : ℝ) + 1 / 2)) := by ring
          _ = _ := by rw [hsq]
      rw [hmul]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc,
      show 2 * Real.sqrt ((k : ℝ) + 1 / 2) * (2 : ℝ) ^ (m + 1) =
        (2 : ℝ) ^ (m + 2) * Real.sqrt ((k : ℝ) + 1 / 2) by rw [pow_succ]; ring,
      Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mullerCoeff_succ_succ, Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    split_ifs <;> ring

private def mullerClosed (r k l : ℕ) : ℝ :=
  if l + r ≤ k ∧ Even (k - l - r) then
    (1 / ((2 : ℝ) ^ (r - 1) * ((r - 1)! : ℝ))) *
      ∏ j ∈ Finset.Icc 1 (r - 1),
        ((((k - l - r) / 2 + j : ℕ) : ℝ) * (((k + l - r + 2 * j + 1 : ℕ) : ℝ)))
  else 0

private lemma prod_Icc_succ_split (r : ℕ) (hr : 1 ≤ r) (f : ℕ → ℝ) :
    ∏ j ∈ Finset.Icc 1 r, f j = (∏ j ∈ Finset.Icc 1 (r - 1), f j) * f r := by
  have hmem : r ∉ Finset.Icc 1 (r - 1) := by simp; omega
  have hIcc : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by ext j; simp; omega
  rw [hIcc, Finset.prod_insert hmem, mul_comm]

private lemma prod_Icc_shift_one (r : ℕ) (hr : 1 ≤ r) (f : ℕ → ℝ) :
    ∏ j ∈ Finset.Icc 1 r, f j = f 1 * ∏ j ∈ Finset.Icc 1 (r - 1), f (j + 1) := by
  have hIcc : Finset.Icc 1 r = insert 1 ((Finset.Icc 1 (r - 1)).image (fun j ↦ j + 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]; constructor
    · rintro ⟨h1, hrj⟩
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · left; rfl
      · right; exact ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨j', ⟨h1, hrj⟩, rfl⟩)
      · exact ⟨le_rfl, hr⟩
      · exact ⟨by omega, by omega⟩
  have h1 : (1 : ℕ) ∉ (Finset.Icc 1 (r - 1)).image (fun j ↦ j + 1) := by
    simp only [Finset.mem_image, Finset.mem_Icc]; rintro ⟨j', ⟨h1, _⟩, heq⟩; omega
  rw [hIcc, Finset.prod_insert h1, Finset.prod_image]
  intro a _ b _ h; dsimp only at h; omega

/-- Closed-form product formula for `mullerCoeff r k l` when `1 ≤ r`. -/
theorem mullerCoeff_eq_closed {r : ℕ} (hr : 1 ≤ r) (k l : ℕ) :
    mullerCoeff r k l =
      if l + r ≤ k ∧ Even (k - l - r) then
        (1 / ((2 : ℝ) ^ (r - 1) * ((r - 1)! : ℝ))) *
          ∏ j ∈ Finset.Icc 1 (r - 1),
            ((((k - l - r) / 2 + j : ℕ) : ℝ) * (((k + l - r + 2 * j + 1 : ℕ) : ℝ)))
      else 0 := by
  change mullerCoeff r k l = mullerClosed r k l
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr; clear hr
  induction m generalizing k with
  | zero =>
    rw [zero_add, mullerCoeff_one, mullerClosed]
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
      show Finset.Icc 1 0 = ∅ from rfl, Finset.prod_empty]
    by_cases h1 : l < k ∧ Odd (k + l)
    · obtain ⟨q, hq⟩ := h1.2
      have h2 : l + 1 ≤ k ∧ Even (k - l - 1) := ⟨h1.1, ⟨q - l, by omega⟩⟩
      simp only [h1, h2]
    · have h2 : ¬(l + 1 ≤ k ∧ Even (k - l - 1)) :=
        fun ⟨hlk, q, hq⟩ ↦ h1 ⟨hlk, ⟨l + q, by omega⟩⟩
      simp only [h1, h2, ↓reduceIte]
  | succ m ih =>
    rw [mullerCoeff_succ_succ]; simp_rw [ih]
    let r' := m + 1
    have hr' : 1 ≤ r' := by omega
    by_cases hcond : l + (r' + 1) ≤ k ∧ Even (k - l - (r' + 1))
    · obtain ⟨hlrk, M, hM⟩ := hcond
      have hk_eq : k = l + r' + 1 + 2 * M := by omega
      let idxMap : ℕ → ℕ := fun i ↦ l + r' + 2 * i
      let P : ℕ → ℝ := fun i ↦ ∏ j ∈ Finset.Icc 1 (r' - 1),
        (((i + j : ℕ) : ℝ) * (((2 * l + 2 * i + 2 * j + 1 : ℕ) : ℝ)))
      let T : ℕ → ℝ := fun i ↦ ∏ j ∈ Finset.Icc 1 r',
        (((i + j : ℕ) : ℝ) * (((2 * l + 2 * i + 2 * j + 1 : ℕ) : ℝ)))
      let S : ℕ → ℝ := fun n ↦ if n = 0 then 0 else T (n - 1)
      have hterm_eq (i : ℕ) :
          ((idxMap i : ℝ) + 1 / 2) * mullerClosed r' (idxMap i) l =
            (1 / ((2 : ℝ) ^ r' * (r' ! : ℝ))) * (S (i + 1) - S i) := by
        have hcond_i : l + r' ≤ idxMap i ∧ Even (idxMap i - l - r') :=
          ⟨by dsimp [idxMap]; omega, ⟨i, by dsimp [idxMap]; omega⟩⟩
        have hdiv : (idxMap i - l - r') / 2 = i := by dsimp [idxMap]; omega
        have hS : S (i + 1) - S i =
            (r' : ℝ) * (2 * (l : ℝ) + 2 * (r' : ℝ) + 4 * (i : ℝ) + 1) * P i := by
          rcases i with _ | i
          · dsimp only [S]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, sub_zero]
            rw [show T 0 = _ from prod_Icc_succ_split r' hr' _]; dsimp only [P]; push_cast; ring
          · dsimp only [S]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            have h1 := prod_Icc_succ_split r' hr' (fun j ↦
              (((i + 1 + j : ℕ) : ℝ) * (((2 * l + 2 * (i + 1) + 2 * j + 1 : ℕ) : ℝ))))
            have h2 := prod_Icc_shift_one r' hr' (fun j ↦
              (((i + j : ℕ) : ℝ) * (((2 * l + 2 * i + 2 * j + 1 : ℕ) : ℝ))))
            have hP_eq : ∏ j ∈ Finset.Icc 1 (r' - 1),
                (((i + (j + 1) : ℕ) : ℝ) * (((2 * l + 2 * i + 2 * (j + 1) + 1 : ℕ) : ℝ))) =
                P (i + 1) :=
              Finset.prod_congr rfl fun j _ ↦ by congr 1 <;> [norm_cast; norm_cast] <;> omega
            change T (i + 1) - T i = _; dsimp only [T]
            rw [h1, h2, hP_eq]; dsimp only [P]; push_cast; ring
        dsimp only [mullerClosed]; split_ifs
        have hP_mull : ∏ j ∈ Finset.Icc 1 (r' - 1),
            ((((idxMap i - l - r') / 2 + j : ℕ) : ℝ) *
              (((idxMap i + l - r' + 2 * j + 1 : ℕ) : ℝ))) = P i :=
          Finset.prod_congr rfl fun j _ ↦ by
            rw [hdiv, show idxMap i + l - r' + 2 * j + 1 = 2 * l + 2 * i + 2 * j + 1 by
              dsimp [idxMap]; omega]
        rw [hP_mull, hS]
        have hphi : (idxMap i : ℝ) + 1 / 2 =
            (2 * (l : ℝ) + 2 * (r' : ℝ) + 4 * (i : ℝ) + 1) / 2 := by
          dsimp [idxMap]; push_cast; ring
        have hfac : (r' ! : ℝ) = (r' : ℝ) * ((r' - 1)! : ℝ) := by
          rw [← Nat.mul_factorial_pred (by omega : r' ≠ 0)]; push_cast; rfl
        have hr_pow : (2 : ℝ) ^ r' = 2 * (2 : ℝ) ^ (r' - 1) := by
          conv_lhs => rw [show r' = (r' - 1) + 1 by omega, pow_succ']
        rw [hphi, hfac, hr_pow]
        have hne : (2 : ℝ) * (2 : ℝ) ^ (r' - 1) * ((r' : ℝ) * ((r' - 1)! : ℝ)) ≠ 0 := by
          positivity
        field_simp [hne]
      have hsum_bij :
          ∑ l₁ ∈ Finset.range k,
            (if Odd (k + l₁) then ((l₁ : ℝ) + 1 / 2) * mullerClosed r' l₁ l else 0) =
          ∑ i ∈ Finset.range (M + 1),
            ((idxMap i : ℝ) + 1 / 2) * mullerClosed r' (idxMap i) l := by
        have h_eq : ∑ l₁ ∈ (Finset.range (M + 1)).image idxMap,
              (if Odd (k + l₁) then ((l₁ : ℝ) + 1 / 2) * mullerClosed r' l₁ l else 0) =
            ∑ l₁ ∈ Finset.range k,
              (if Odd (k + l₁) then ((l₁ : ℝ) + 1 / 2) * mullerClosed r' l₁ l else 0) := by
          refine Finset.sum_subset (fun l₁ hl₁ ↦ ?_) (fun l₁ hl₁ hnot ↦ ?_)
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl₁
            rw [Finset.mem_range] at hi ⊢; dsimp [idxMap]; omega
          · split_ifs with hodd
            · by_cases hcr : l + (m + 1) ≤ l₁ ∧ Even (l₁ - l - (m + 1))
              · exfalso; apply hnot; rw [Finset.mem_image]; obtain ⟨i, hi⟩ := hcr.2
                exact ⟨i, Finset.mem_range.mpr (by rw [Finset.mem_range] at hl₁; omega),
                  by dsimp [idxMap]; omega⟩
              · dsimp only [mullerClosed]
                split_ifs with hcr' <;> [exact (hcr hcr').elim; exact mul_zero _]
            · rfl
        rw [← h_eq, Finset.sum_image (fun a _ b _ h ↦ by dsimp [idxMap] at h; omega)]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [show Odd (k + idxMap i) from ⟨l + r' + M + i, by dsimp [idxMap]; omega⟩,
            ↓reduceIte]
      rw [hsum_bij]; simp_rw [hterm_eq, ← Finset.mul_sum, Finset.sum_range_sub S (M + 1)]
      dsimp only [S]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, sub_zero]
      dsimp only [mullerClosed]
      simp only [show l + (m + 2) ≤ k ∧ Even (k - l - (m + 2)) from ⟨hlrk, M, hM⟩,
        Nat.add_sub_cancel]
      congr 1; dsimp only [T]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [show (k - l - (r' + 1)) / 2 = M by omega,
        show k + l - (r' + 1) + 2 * j + 1 = 2 * l + 2 * M + 2 * j + 1 by omega]
    · dsimp only [mullerClosed]
      simp only [show ¬(l + (m + 2) ≤ k ∧ Even (k - l - (m + 2))) from hcond, ↓reduceIte]
      refine Finset.sum_eq_zero fun l₁ hl₁ ↦ ?_
      split_ifs with hodd hcr
      · exfalso; apply hcond; have hl₁_lt : l₁ < k := Finset.mem_range.mp hl₁
        refine ⟨by omega, ?_⟩; obtain ⟨q, hq⟩ := hcr.2
        have hkl1_odd : Odd (k - l₁) := by
          rw [show k + l₁ = 2 * l₁ + (k - l₁) by omega] at hodd
          rcases Nat.even_or_odd (k - l₁) with ⟨t, ht⟩ | hod
          · exfalso; exact Nat.not_even_iff_odd.mpr hodd ⟨l₁ + t, by omega⟩
          · exact hod
        obtain ⟨t, ht⟩ := hkl1_odd; exact ⟨t + q, by omega⟩
      · exact mul_zero _
      · rfl

/-- Vanishing of `mullerCoeff r k l` when `1 ≤ r` and `¬ Even (k - l - r)`. -/
theorem mullerCoeff_eq_zero_of_not_even {r k l : ℕ} (hr : 1 ≤ r) (h : ¬ Even (k - l - r)) :
    mullerCoeff r k l = 0 := by
  rw [mullerCoeff_eq_closed hr]; simp [h]

/-- Polynomial upper bound `mullerCoeff r k l ≤ k^{2(r-1)}` (`1 ≤ r`). -/
theorem mullerCoeff_le_pow {r : ℕ} (hr : 1 ≤ r) (k l : ℕ) :
    mullerCoeff r k l ≤ (k : ℝ) ^ (2 * (r - 1)) := by
  rw [mullerCoeff_eq_closed hr]; split_ifs with hcond
  · obtain ⟨hlrk, _⟩ := hcond
    have hprod : ∏ j ∈ Finset.Icc 1 (r - 1),
        ((((k - l - r) / 2 + j : ℕ) : ℝ) * (((k + l - r + 2 * j + 1 : ℕ) : ℝ))) ≤
        ∏ _j ∈ Finset.Icc 1 (r - 1), (2 : ℝ) * (k : ℝ) ^ 2 := by
      refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j hj ↦ ?_
      have hj_le : j ≤ r - 1 := (Finset.mem_Icc.mp hj).2
      have hf1 : (((k - l - r) / 2 + j : ℕ) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (by omega : (k - l - r) / 2 + j ≤ k)
      have hf2 : (((k + l - r + 2 * j + 1 : ℕ) : ℝ)) ≤ 2 * (k : ℝ) := by
        exact_mod_cast (by omega : k + l - r + 2 * j + 1 ≤ 2 * k)
      exact (mul_le_mul hf1 hf2 (by positivity) (by positivity)).trans_eq (by ring)
    rw [Finset.prod_const, Nat.card_Icc, show r - 1 + 1 - 1 = r - 1 by omega, mul_pow,
      ← pow_mul] at hprod
    have hden_ge : (2 : ℝ) ^ (r - 1) ≤ (2 : ℝ) ^ (r - 1) * ((r - 1)! : ℝ) :=
      le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.factorial_pos (r - 1))
    refine (mul_le_mul_of_nonneg_left hprod
      (by positivity : 0 ≤ 1 / ((2 : ℝ) ^ (r - 1) * ((r - 1)! : ℝ)))).trans ?_
    rw [show 1 / ((2 : ℝ) ^ (r - 1) * ((r - 1)! : ℝ)) *
        ((2 : ℝ) ^ (r - 1) * (k : ℝ) ^ (2 * (r - 1))) =
        ((2 : ℝ) ^ (r - 1) / ((2 : ℝ) ^ (r - 1) * ((r - 1)! : ℝ))) *
          (k : ℝ) ^ (2 * (r - 1)) by ring]
    exact (mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hden_ge)
      (by positivity)).trans_eq (one_mul _)
  · positivity

/-- Lower bound on `mullerCoeff r k l` on the benchmark range `r ≤ N`, `N + r ≤ k`, `l ≤ N / 2`
with matching parity `Even (k - l - r)`. -/
theorem mullerCoeff_ge_of_range {r N k l : ℕ} (hr : 1 ≤ r) (hN : r ≤ N) (hk : N + r ≤ k)
    (hl : l ≤ N / 2) (hpar : Even (k - l - r)) :
    (N : ℝ) ^ (2 * r - 2) / ((2 : ℝ) ^ (3 * r - 3) * ((r - 1)! : ℝ)) ≤ mullerCoeff r k l := by
  rw [mullerCoeff_eq_closed hr]
  have hcond : l + r ≤ k ∧ Even (k - l - r) := ⟨by omega, hpar⟩
  simp only [hcond]
  have hprod : ∏ _j ∈ Finset.Icc 1 (r - 1), ((N : ℝ) ^ 2 / 4) ≤
      ∏ j ∈ Finset.Icc 1 (r - 1),
        ((((k - l - r) / 2 + j : ℕ) : ℝ) * (((k + l - r + 2 * j + 1 : ℕ) : ℝ))) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    obtain ⟨m, hm⟩ := hpar
    have hdiv : (k - l - r) / 2 = m := by omega
    have hf1 : (N : ℝ) / 4 ≤ (((k - l - r) / 2 + j : ℕ) : ℝ) := by
      rw [hdiv]
      have hleR : (N : ℝ) ≤ 4 * ((m + j : ℕ) : ℝ) := by
        exact_mod_cast (by omega : N ≤ 4 * (m + j))
      linarith
    have hf2 : (N : ℝ) ≤ (((k + l - r + 2 * j + 1 : ℕ) : ℝ)) := by
      exact_mod_cast (by omega : N ≤ k + l - r + 2 * j + 1)
    exact (mul_le_mul hf1 hf2 (by positivity) (by positivity)).trans_eq' (by ring)
  rw [Finset.prod_const, Nat.card_Icc, show r - 1 + 1 - 1 = r - 1 by omega, div_pow, ← pow_mul,
    show (4 : ℝ) ^ (r - 1) = (2 : ℝ) ^ (2 * (r - 1)) by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm]] at hprod
  refine (mul_le_mul_of_nonneg_left hprod
    (by positivity : 0 ≤ 1 / ((2 : ℝ) ^ (r - 1) * ((r - 1)! : ℝ)))).trans_eq' ?_
  rw [show 2 * r - 2 = 2 * (r - 1) by omega, show 3 * r - 3 = (r - 1) + 2 * (r - 1) by omega,
    pow_add]
  have hden : (2 : ℝ) ^ (r - 1) * ((r - 1)! : ℝ) ≠ 0 := by positivity
  have hden2 : (2 : ℝ) ^ (2 * (r - 1)) ≠ 0 := by positivity
  field_simp [hden, hden2]

/-- Maximum of `|\varphi_k^{(r)}(t)|` on `[-1, 1]` is attained at `t = 1`. -/
theorem abs_legendreONDeriv_le_at_one {r : ℕ} (hr : 1 ≤ r) (k : ℕ) {t : ℝ}
    (ht : t ∈ unitIntervalIcc) : |legendreONDeriv r k t| ≤ legendreONDeriv r k 1 := by
  rw [legendreONDeriv_eq_mullerSum hr k t, legendreONDeriv_eq_mullerSum hr k 1, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
    Finset.sum_le_sum fun l _ ↦ ?_) (by positivity)
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (mullerCoeff_nonneg r k l), legendreON_at_one]
  exact mul_le_mul_of_nonneg_left (abs_legendreON_le l ht)
    (mul_nonneg (Real.sqrt_nonneg _) (mullerCoeff_nonneg r k l))

private lemma iterate_derivative_legendre_eval_one_le_pow {r k : ℕ} (hk : 1 ≤ k) (hrk : r ≤ k) :
    (Polynomial.derivative^[r] (Polynomial.legendre k)).eval 1 ≤ (k : ℝ) ^ (2 * r) := by
  induction r with
  | zero => rw [Function.iterate_zero_apply, Polynomial.legendre_eval_one, mul_zero, pow_zero]
  | succ r ih =>
    have hode := Polynomial.iterate_derivative_legendre_eval_ode k r 1
    rw [one_pow, sub_self, zero_mul, zero_sub, mul_one] at hode
    have hne : (2 : ℝ) * ((r : ℝ) + 1) ≠ 0 := by positivity
    have hstep : (Polynomial.derivative^[r + 1] (Polynomial.legendre k)).eval 1 =
        (((k : ℝ) - r) * ((k : ℝ) + r + 1)) / (2 * ((r : ℝ) + 1)) *
          (Polynomial.derivative^[r] (Polynomial.legendre k)).eval 1 := by
      field_simp [hne]; linarith [hode]
    have hkr_nn : 0 ≤ (k : ℝ) - r := sub_nonneg.mpr (Nat.cast_le.mpr (Nat.le_of_succ_le hrk))
    have hnum_le : ((k : ℝ) - r) * ((k : ℝ) + r + 1) ≤ (k : ℝ) * (2 * (k : ℝ)) :=
      mul_le_mul (sub_le_self _ (Nat.cast_nonneg r))
        (by exact_mod_cast (by omega : k + r + 1 ≤ 2 * k)) (by positivity) (Nat.cast_nonneg k)
    have hfrac : (((k : ℝ) - r) * ((k : ℝ) + r + 1)) / (2 * ((r : ℝ) + 1)) ≤ (k : ℝ) ^ 2 :=
      (div_le_div₀ (by positivity) hnum_le (by norm_num : (0 : ℝ) < 2)
        (by linarith [Nat.cast_nonneg (α := ℝ) r])).trans_eq (by ring)
    have hprev_nn : 0 ≤ (Polynomial.derivative^[r] (Polynomial.legendre k)).eval 1 := by
      rw [iteratedDerivative_legendre_eval_one (Nat.le_of_succ_le hrk)]; positivity
    rw [hstep, show 2 * (r + 1) = 2 * r + 2 by omega, pow_add, mul_comm ((k : ℝ) ^ (2 * r))]
    exact mul_le_mul hfrac (ih (Nat.le_of_succ_le hrk)) hprev_nn (by positivity)

/-- Sharp uniform derivative bound on `[-1, 1]`:
`|\varphi_k^{(r)}(t)| ≤ \sqrt{2}\, k^{2r + 1/2}` for `1 ≤ r`. -/
theorem abs_legendreONDeriv_le_sqrt_two_mul_pow {r : ℕ} (hr : 1 ≤ r) (k : ℕ) {t : ℝ}
    (ht : t ∈ unitIntervalIcc) :
    |legendreONDeriv r k t| ≤ Real.sqrt 2 * (k : ℝ) ^ (2 * r + 1 / 2 : ℝ) := by
  by_cases hkr : k < r
  · rw [legendreONDeriv_eq_zero_of_lt hkr, abs_zero]; positivity
  · have hrk : r ≤ k := Nat.le_of_not_lt hkr
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    refine (abs_legendreONDeriv_le_at_one hr k ht).trans ?_
    rw [legendreONDeriv_apply]
    have hsqrt : Real.sqrt ((k : ℝ) + 1 / 2) ≤ Real.sqrt 2 * (k : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk1])
    refine (mul_le_mul hsqrt (iterate_derivative_legendre_eval_one_le_pow hk1 hrk)
      (by rw [iteratedDerivative_legendre_eval_one hrk]; positivity) (by positivity)).trans_eq ?_
    rw [mul_assoc, ← Real.rpow_natCast (k : ℝ) (2 * r), ← Real.rpow_add hk_pos,
      show (1 / 2 : ℝ) + ((2 * r : ℕ) : ℝ) = (2 * r + 1 / 2 : ℝ) by push_cast; ring]

/-- Uniform derivative bound on `[-1, 1]`:
`|\varphi_k^{(r)}(t)| ≤ 2^{r+1}\, k^{2r + 1/2}` for `1 ≤ r`. -/
theorem abs_legendreONDeriv_le_mul_pow {r : ℕ} (hr : 1 ≤ r) (k : ℕ) {t : ℝ}
    (ht : t ∈ unitIntervalIcc) :
    |legendreONDeriv r k t| ≤ (2 : ℝ) ^ (r + 1) * (k : ℝ) ^ (2 * r + 1 / 2 : ℝ) := by
  refine (abs_legendreONDeriv_le_sqrt_two_mul_pow hr k ht).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have h1 : Real.sqrt 2 ≤ 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ r + 1)
  exact h1.trans h2

end Papers.arxiv_2309_05425
