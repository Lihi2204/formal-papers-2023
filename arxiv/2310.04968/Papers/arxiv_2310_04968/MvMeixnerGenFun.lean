module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki,
   "Multivariate Meixner polynomials as Birth and Death polynomials",
   arXiv:2310.04968 (v1), https://arxiv.org/abs/2310.04968v1. Copyright (c) 2023
   Ryu Sasaki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2310_04968.MvMeixnerPoly

/-!
# Generating Function Power-Series Expansion of Multivariate Meixner Polynomials

Lean 4 formalization of the multivariate power-series expansion of the generating function
$G(\beta, \mathbf{u}, \mathbf{x}; \mathbf{t})$ around $\mathbf{t} = \mathbf{0}$
(`\label{nmpoly}`, `\eqref{GPolexp}`), together with its absolute majorant bound and multivariate
power-series coefficient uniqueness on open polydiscs, from Section 4 (`main.tex` lines 285–328)
of Ryu Sasaki, *Multivariate Meixner polynomials as Birth and Death polynomials*
(`arXiv:2310.04968v1`, `main.tex`).

## Main declarations

* `Papers.arxiv_2310_04968.hasSum_mvMeixnerGenFun`,
  `Papers.arxiv_2310_04968.tsum_mvMeixnerGenFun_eq`: power-series expansion
  $G(\beta, \mathbf{u}, \mathbf{x}; \mathbf{t}) =
  \sum_{\mathbf{m} \in \mathbb{N}_0^n} \frac{(\beta)_{|\mathbf{m}|}}{\mathbf{m}!}
  P_{\mathbf{m}}(\beta, \mathbf{u}; \mathbf{x}) \mathbf{t}^{\mathbf{m}}$ (`\eqref{GPolexp}`).
* `Papers.arxiv_2310_04968.hasSum_mvMeixnerGenFun_abs_bound`: termwise absolute bound and
  explicit majorant sum for `\eqref{GPolexp}`.
* `Papers.arxiv_2310_04968.mvPowerSeries_eq_zero_of_ball`: multivariate power-series uniqueness
  on an open polydisc around $\mathbf{0}$.

## Source correspondence

* `\label{nmpoly}`, `\eqref{GPolexp}`: `hasSum_mvMeixnerGenFun`, `tsum_mvMeixnerGenFun_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_04968

open scoped Nat Topology
open Finset Filter Matrix MvPolynomial Polynomial

/-! ### Multinomial Expansions on `Fin n` -/

section Multinomial

/-- Multi-indices `v : Fin n → ℕ` with `∑ j, v j ≤ k`. -/
def finVecSumLe (n k : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (k + 1)).filter fun v ↦ ∑ j : Fin n, v j ≤ k

/-- Membership characterization for `finVecSumLe n k`. -/
lemma mem_finVecSumLe {n k : ℕ} {v : Fin n → ℕ} :
    v ∈ finVecSumLe n k ↔ ∑ j : Fin n, v j ≤ k := by
  simp only [finVecSumLe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  intro hsum j
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hsum

/-- Multi-indices `v : Fin n → ℕ` with `∑ j, v j = k`. -/
def finVecSumEq (n k : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (k + 1)).filter fun v ↦ ∑ j : Fin n, v j = k

/-- Membership characterization for `finVecSumEq n k`. -/
lemma mem_finVecSumEq {n k : ℕ} {v : Fin n → ℕ} :
    v ∈ finVecSumEq n k ↔ ∑ j : Fin n, v j = k := by
  simp only [finVecSumEq, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  intro hsum j
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hsum.le

/-- Multinomial expansion of `(a₀ + ∑ j, a j) ^ k` over `finVecSumLe n k`. -/
lemma finMultinomial_pow :
    ∀ (n k : ℕ) (a₀ : ℝ) (a : Fin n → ℝ),
      (a₀ + ∑ j : Fin n, a j) ^ k =
        ∑ v ∈ finVecSumLe n k,
          ((k ! : ℝ) / (((k - ∑ j : Fin n, v j)! : ℝ) * ∏ j : Fin n, ((v j)! : ℝ))) *
            a₀ ^ (k - ∑ j : Fin n, v j) * ∏ j : Fin n, a j ^ v j
  | 0, k, a₀, a => by
    have huniv : finVecSumLe 0 k = {0} := by
      ext v
      simp only [mem_finVecSumLe, Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_le, true_iff,
        Finset.mem_singleton]
      exact funext fun j ↦ j.elim0
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    simp only [huniv, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Finset.sum_singleton,
      tsub_zero, Finset.prod_empty, mul_one]
    field_simp [hkf]
  | n + 1, k, a₀, a => by
    rw [Fin.sum_univ_succ, ← add_assoc, finMultinomial_pow n k (a₀ + a 0) (fun j ↦ a j.succ)]
    let P : Finset (Σ _ : Fin n → ℕ, ℕ) :=
      (finVecSumLe n k).sigma fun v' ↦ Finset.range (k - ∑ j : Fin n, v' j + 1)
    let f : (Σ _ : Fin n → ℕ, ℕ) → (Fin (n + 1) → ℕ) := fun p ↦ Fin.cons p.2 p.1
    have hf_inj : Set.InjOn f P := by
      rintro ⟨v₁, d₁⟩ _ ⟨v₂, d₂⟩ _ h
      have h0 : d₁ = d₂ := by simpa [f] using congr_fun h 0
      have ht : v₁ = v₂ := funext fun j ↦ by simpa [f] using congr_fun h j.succ
      cases h0; cases ht; rfl
    have hf_img : P.image f = finVecSumLe (n + 1) k := by
      ext v
      simp only [Finset.mem_image, Finset.mem_sigma, mem_finVecSumLe, Finset.mem_range,
        Nat.lt_succ_iff, P, f]
      constructor
      · rintro ⟨⟨v', d⟩, ⟨hv', hd⟩, rfl⟩
        change ∑ j : Fin n, v' j ≤ k at hv'
        change d ≤ k - ∑ j : Fin n, v' j at hd
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      · intro hv
        rw [Fin.sum_univ_succ] at hv
        refine ⟨⟨Fin.tail v, v 0⟩, ⟨?_, ?_⟩, Fin.cons_self_tail v⟩
        · exact (Nat.le_add_left _ _).trans hv
        · dsimp only [Fin.tail]; omega
    rw [← hf_img, Finset.sum_image hf_inj, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun v' hv' ↦ ?_
    have hv'_le : ∑ j : Fin n, v' j ≤ k := mem_finVecSumLe.mp hv'
    set r : ℕ := k - ∑ j : Fin n, v' j
    rw [add_comm a₀ (a 0), add_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdr : d ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have hsub_cons : k - ∑ j : Fin (n + 1), Fin.cons d v' j = r - d := by
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
    have hchoose : (r.choose d : ℝ) * (d ! : ℝ) * ((r - d)! : ℝ) = (r ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hdr
    have hrf : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    have hrdf : ((r - d)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (r - d).factorial_ne_zero
    have hdf : (d ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
    have hprod_f : (∏ j : Fin n, ((v' j)! : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (v' j).factorial_ne_zero
    dsimp only [f]
    rw [hsub_cons, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    field_simp [hrf, hrdf, hdf, hprod_f]
    rw [← hchoose]
    ring

/-- Homogeneous multinomial expansion of `(∑ j, a j) ^ k` over `finVecSumEq n k`. -/
lemma finMultinomial_pow_eq (n k : ℕ) (a : Fin n → ℝ) :
    (∑ j : Fin n, a j) ^ k =
      ∑ v ∈ finVecSumEq n k,
        ((k ! : ℝ) / ∏ j : Fin n, ((v j)! : ℝ)) * ∏ j : Fin n, a j ^ v j := by
  have h := finMultinomial_pow n k 0 a
  rw [zero_add] at h
  have hsub : finVecSumEq n k ⊆ finVecSumLe n k := fun v hv ↦
    mem_finVecSumLe.mpr (mem_finVecSumEq.mp hv).le
  rw [h, ← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hveq : ∑ j : Fin n, v j = k := mem_finVecSumEq.mp hv
    simp [hveq]
  · intro v hv hne
    have hv_le : ∑ j : Fin n, v j ≤ k := mem_finVecSumLe.mp hv
    have hv_ne : ∑ j : Fin n, v j ≠ k := mt mem_finVecSumEq.mpr hne
    have hpos : 0 < k - ∑ j : Fin n, v j := by omega
    simp [zero_pow hpos.ne']

private lemma ascPochhammer_eval_add_nat_real (m k : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (m + k)).eval a =
      (ascPochhammer ℝ m).eval a * (ascPochhammer ℝ k).eval (a + (m : ℝ)) := by
  have h1 : (Polynomial.X + (m : ℝ[X])) =
      (Polynomial.X + (m : ℕ[X])).map (algebraMap ℕ ℝ) := by simp
  rw [← ascPochhammer_mul, Polynomial.eval_mul, h1, ascPochhammer_eval_comp]; simp

/-- Evaluation of the ascending Pochhammer polynomial at a negative natural number `-(m : ℝ)`. -/
lemma ascPochhammer_eval_neg_natCast_real (m k : ℕ) :
    (ascPochhammer ℝ k).eval (-(m : ℝ)) = (-1 : ℝ) ^ k * (k ! : ℝ) * (m.choose k : ℝ) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

end Multinomial

/-! ### Generating Function Power-Series Expansion (`\eqref{GPolexp}`) -/

section GenFunExpansion

variable {n : ℕ}

/-- Matrix index box `{A : Fin n × Fin n → ℕ | ∀ i, ∑ j, A (i, j) ≤ x i}`. -/
def mvMeixnerRowBox (x : Fin n → ℕ) : Finset (Fin n × Fin n → ℕ) :=
  (Fintype.piFinset fun p : Fin n × Fin n ↦ Finset.range (x p.1 + 1)).filter
    fun A ↦ ∀ i : Fin n, ∑ j : Fin n, A (i, j) ≤ x i

/-- Membership characterization for `mvMeixnerRowBox x`. -/
lemma mem_mvMeixnerRowBox {x : Fin n → ℕ} {A : Fin n × Fin n → ℕ} :
    A ∈ mvMeixnerRowBox x ↔ ∀ i : Fin n, ∑ j : Fin n, A (i, j) ≤ x i := by
  simp only [mvMeixnerRowBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  intro h p
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p.2)).trans (h p.1)

private lemma rowBox_prod_expansion {β : ℝ} (hβ : 0 < β) (u : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℕ) (t : Fin n → ℝ) :
    (1 - ∑ j : Fin n, t j) ^ (-β - ((∑ i : Fin n, x i : ℕ) : ℝ)) *
      ∏ i : Fin n, (1 - ∑ j : Fin n, (1 - u i j) * t j) ^ x i =
      ∑ A ∈ mvMeixnerRowBox x,
        ((∏ i : Fin n, ((x i)! : ℝ) / (((x i - ∑ j : Fin n, A (i, j))! : ℝ))) *
          ((∏ p : Fin n × Fin n, u p.1 p.2 ^ A p) / (∏ p : Fin n × Fin n, ((A p)! : ℝ))) *
          (∏ j : Fin n, t j ^ (∑ i : Fin n, A (i, j)))) *
          (1 - ∑ j : Fin n, t j) ^ (-β - ((∑ p : Fin n × Fin n, A p : ℕ) : ℝ)) := by
  have hexp : ∀ i : Fin n, (1 - ∑ j : Fin n, (1 - u i j) * t j) ^ x i =
      ∑ v ∈ finVecSumLe n (x i),
        (((x i)! : ℝ) / (((x i - ∑ j : Fin n, v j)! : ℝ) * ∏ j : Fin n, ((v j)! : ℝ))) *
          (1 - ∑ j : Fin n, t j) ^ (x i - ∑ j : Fin n, v j) *
          ∏ j : Fin n, (u i j * t j) ^ v j := by
    intro i
    have hbase : 1 - ∑ j : Fin n, (1 - u i j) * t j =
        (1 - ∑ j : Fin n, t j) + ∑ j : Fin n, u i j * t j := by
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
      ring
    rw [hbase, finMultinomial_pow]
  have hprod_eq : (∏ i : Fin n, (1 - ∑ j : Fin n, (1 - u i j) * t j) ^ x i) =
      ∏ i : Fin n, ∑ v : finVecSumLe n (x i),
        (((x i)! : ℝ) / (((x i - ∑ j : Fin n, v.1 j)! : ℝ) * ∏ j : Fin n, ((v.1 j)! : ℝ))) *
          (1 - ∑ j : Fin n, t j) ^ (x i - ∑ j : Fin n, v.1 j) *
          ∏ j : Fin n, (u i j * t j) ^ v.1 j :=
    Finset.prod_congr rfl fun i _ ↦ (hexp i).trans (Finset.sum_coe_sort _ _).symm
  rw [hprod_eq]
  rw [Fintype.prod_sum]
  rw [Finset.mul_sum]
  let e : (∀ i : Fin n, {v : Fin n → ℕ // v ∈ finVecSumLe n (x i)}) ≃
      {A : Fin n × Fin n → ℕ // A ∈ mvMeixnerRowBox x} :=
    { toFun := fun f ↦ ⟨fun p ↦ (f p.1).1 p.2, mem_mvMeixnerRowBox.mpr fun i ↦
        mem_finVecSumLe.mp (f i).2⟩
      invFun := fun A i ↦ ⟨fun j ↦ A.1 (i, j), mem_finVecSumLe.mpr
        (mem_mvMeixnerRowBox.mp A.2 i)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Finset.sum_attach (mvMeixnerRowBox x)]
  refine (Equiv.sum_comp e.symm _).symm.trans ?_
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  dsimp only [e, Equiv.coe_fn_symm_mk]
  have h1t : (1 - ∑ j : Fin n, t j) ^ (-β - ((∑ i : Fin n, x i : ℕ) : ℝ)) *
      ∏ i : Fin n, (1 - ∑ j : Fin n, t j) ^ (x i - ∑ j : Fin n, A.1 (i, j)) =
      (1 - ∑ j : Fin n, t j) ^ (-β - ((∑ p : Fin n × Fin n, A.1 p : ℕ) : ℝ)) := by
    by_cases h0 : 1 - ∑ j : Fin n, t j = 0
    · rw [h0]
      by_cases hall : ∀ i : Fin n, x i - ∑ j : Fin n, A.1 (i, j) = 0
      · have heq_sum : (∑ i : Fin n, x i) = ∑ p : Fin n × Fin n, A.1 p := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hle := mem_mvMeixnerRowBox.mp A.2 i
          have hsub := hall i
          omega
        simp [hall, heq_sum]
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        have hp0 : (∏ i : Fin n, (0 : ℝ) ^ (x i - ∑ j : Fin n, A.1 (i, j))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (zero_pow hi₀)
        rw [hp0, mul_zero]
        by_cases h0' : -β - ((∑ p : Fin n × Fin n, A.1 p : ℕ) : ℝ) = 0
        · exfalso
          have hA_nn : 0 ≤ ((∑ p : Fin n × Fin n, A.1 p : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
        · rw [Real.zero_rpow h0']
    · rw [Finset.prod_pow_eq_pow_sum, ← Real.rpow_add_natCast h0]
      congr 1
      have hcast : ((∑ i : Fin n, (x i - ∑ j : Fin n, A.1 (i, j)) : ℕ) : ℝ) =
          ((∑ i : Fin n, x i : ℕ) : ℝ) - ((∑ p : Fin n × Fin n, A.1 p : ℕ) : ℝ) := by
        rw [Fintype.sum_prod_type]
        have hsub_sum : ∑ i : Fin n, (x i - ∑ j : Fin n, A.1 (i, j)) =
            ∑ i : Fin n, x i - ∑ i : Fin n, ∑ j : Fin n, A.1 (i, j) := by
          have : ∀ i ∈ (Finset.univ : Finset (Fin n)),
              (x i - ∑ j : Fin n, A.1 (i, j)) + ∑ j : Fin n, A.1 (i, j) = x i :=
            fun i _ ↦ Nat.sub_add_cancel (mem_mvMeixnerRowBox.mp A.2 i)
          have htot := Finset.sum_congr rfl this
          rw [Finset.sum_add_distrib] at htot
          change (∑ i : Fin n, (x i - ∑ j : Fin n, A.1 (i, j))) +
            (∑ i : Fin n, ∑ j : Fin n, A.1 (i, j)) = ∑ i : Fin n, x i at htot
          omega
        rw [hsub_sum, Nat.cast_sub (Finset.sum_le_sum fun i _ ↦ mem_mvMeixnerRowBox.mp A.2 i)]
      rw [hcast]
      ring
  have hprod_split : (∏ i : Fin n,
      (((x i)! : ℝ) / (((x i - ∑ j : Fin n, A.1 (i, j))! : ℝ) *
        ∏ j : Fin n, ((A.1 (i, j))! : ℝ))) *
        (1 - ∑ j : Fin n, t j) ^ (x i - ∑ j : Fin n, A.1 (i, j)) *
        ∏ j : Fin n, (u i j * t j) ^ A.1 (i, j)) =
      (∏ i : Fin n, ((x i)! : ℝ) / (((x i - ∑ j : Fin n, A.1 (i, j))! : ℝ))) *
        ((∏ p : Fin n × Fin n, u p.1 p.2 ^ A.1 p) / (∏ p : Fin n × Fin n, ((A.1 p)! : ℝ))) *
        (∏ j : Fin n, t j ^ (∑ i : Fin n, A.1 (i, j))) *
        ∏ i : Fin n, (1 - ∑ j : Fin n, t j) ^ (x i - ∑ j : Fin n, A.1 (i, j)) := by
    have hrow_i : ∀ i : Fin n,
        (((x i)! : ℝ) / (((x i - ∑ j : Fin n, A.1 (i, j))! : ℝ) *
          ∏ j : Fin n, ((A.1 (i, j))! : ℝ))) *
          (1 - ∑ j : Fin n, t j) ^ (x i - ∑ j : Fin n, A.1 (i, j)) *
          ∏ j : Fin n, (u i j * t j) ^ A.1 (i, j) =
        (((x i)! : ℝ) / (((x i - ∑ j : Fin n, A.1 (i, j))! : ℝ))) *
          (∏ j : Fin n, ((A.1 (i, j))! : ℝ))⁻¹ *
          (∏ j : Fin n, u i j ^ A.1 (i, j)) *
          (∏ j : Fin n, t j ^ A.1 (i, j)) *
          (1 - ∑ j : Fin n, t j) ^ (x i - ∑ j : Fin n, A.1 (i, j)) := fun i ↦ by
      rw [Finset.prod_congr rfl fun j _ ↦ mul_pow _ _ _, Finset.prod_mul_distrib,
        div_eq_mul_inv, mul_inv]
      ring
    rw [Finset.prod_congr rfl fun i _ ↦ hrow_i i, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hfac_prod : (∏ i : Fin n, (∏ j : Fin n, ((A.1 (i, j))! : ℝ))⁻¹) =
        (∏ p : Fin n × Fin n, ((A.1 p)! : ℝ))⁻¹ := by
      rw [Fintype.prod_prod_type, Finset.prod_inv_distrib]
    have hu_prod : (∏ i : Fin n, ∏ j : Fin n, u i j ^ A.1 (i, j)) =
        ∏ p : Fin n × Fin n, u p.1 p.2 ^ A.1 p :=
      (Fintype.prod_prod_type fun p : Fin n × Fin n ↦ u p.1 p.2 ^ A.1 p).symm
    have ht_comm : (∏ i : Fin n, ∏ j : Fin n, t j ^ A.1 (i, j)) =
        ∏ j : Fin n, t j ^ (∑ i : Fin n, A.1 (i, j)) := by
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Finset.prod_pow_eq_pow_sum]
    rw [hfac_prod, hu_prod, ht_comm, div_eq_mul_inv]
    ring
  rw [hprod_split]
  calc (1 - ∑ j : Fin n, t j) ^ (-β - ((∑ i : Fin n, x i : ℕ) : ℝ)) *
      ((∏ i : Fin n, ((x i)! : ℝ) / (((x i - ∑ j : Fin n, A.1 (i, j))! : ℝ))) *
        ((∏ p : Fin n × Fin n, u p.1 p.2 ^ A.1 p) / (∏ p : Fin n × Fin n, ((A.1 p)! : ℝ))) *
        (∏ j : Fin n, t j ^ (∑ i : Fin n, A.1 (i, j))) *
        ∏ i : Fin n, (1 - ∑ j : Fin n, t j) ^ (x i - ∑ j : Fin n, A.1 (i, j)))
      = ((∏ i : Fin n, ((x i)! : ℝ) / (((x i - ∑ j : Fin n, A.1 (i, j))! : ℝ))) *
          ((∏ p : Fin n × Fin n, u p.1 p.2 ^ A.1 p) / (∏ p : Fin n × Fin n, ((A.1 p)! : ℝ))) *
          (∏ j : Fin n, t j ^ (∑ i : Fin n, A.1 (i, j)))) *
          ((1 - ∑ j : Fin n, t j) ^ (-β - ((∑ i : Fin n, x i : ℕ) : ℝ)) *
            ∏ i : Fin n, (1 - ∑ j : Fin n, t j) ^ (x i - ∑ j : Fin n, A.1 (i, j))) := by ring
    _ = _ := by rw [h1t]

private lemma hasSum_negBinom_nonneg {γ : ℝ} (hγ : 0 < γ)
    {q : Fin n → ℝ} (hq0 : ∀ j : Fin n, 0 ≤ q j) (hq_sum : ∑ j : Fin n, q j < 1) :
    HasSum (fun s : Fin n → ℕ ↦
      (ascPochhammer ℝ (∑ j : Fin n, s j)).eval γ / (∏ j : Fin n, ((s j)! : ℝ)) *
        ∏ j : Fin n, q j ^ s j)
      ((1 - ∑ j : Fin n, q j) ^ (-γ)) := by
  have h1q : 0 < 1 - ∑ j : Fin n, q j := sub_pos.mpr hq_sum
  have hw := (hasSum_mvMeixnerWeight hγ hq0 hq_sum).mul_right ((1 - ∑ j : Fin n, q j) ^ (-γ))
  rw [one_mul] at hw
  refine hw.congr_fun fun s ↦ ?_
  rw [mvMeixnerWeight_def]
  rw [mul_div_right_comm, mul_assoc, ← Real.rpow_add h1q, add_neg_cancel, Real.rpow_zero, mul_one]

private lemma hasSum_negBinom_mv :
    ∀ (n : ℕ) {γ : ℝ}, 0 < γ → ∀ {t : Fin n → ℝ}, ∑ j : Fin n, |t j| < 1 →
      HasSum (fun s : Fin n → ℕ ↦
        (ascPochhammer ℝ (∑ j : Fin n, s j)).eval γ / (∏ j : Fin n, ((s j)! : ℝ)) *
          ∏ j : Fin n, t j ^ s j)
        ((1 - ∑ j : Fin n, t j) ^ (-γ))
  | 0, γ, _, t, _ => by
    have huniv : (Finset.univ : Finset (Fin 0 → ℕ)) = {0} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact funext fun j ↦ j.elim0
    have h0 := hasSum_fintype (fun s : Fin 0 → ℕ ↦
      (ascPochhammer ℝ (∑ j : Fin 0, s j)).eval γ / (∏ j : Fin 0, ((s j)! : ℝ)) *
        ∏ j : Fin 0, t j ^ s j)
    rw [huniv] at h0
    simp [Finset.univ_eq_empty] at h0 ⊢
  | n + 1, γ, hγ, t, ht => by
    have ht_abs_bound := hasSum_negBinom_nonneg hγ (fun j ↦ abs_nonneg (t j)) ht
    rw [Fin.sum_univ_succ] at ht
    have ht0_abs : |t 0| < 1 := lt_of_le_of_lt (le_add_of_nonneg_right
      (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)) ht
    have h1t0 : 0 < 1 - t 0 := sub_pos.mpr (abs_lt.mp ht0_abs).2
    have h1t0_abs : 1 - |t 0| ≤ 1 - t 0 := sub_le_sub_left (le_abs_self _) 1
    let t' : Fin n → ℝ := fun j ↦ t j.succ / (1 - t 0)
    have ht'_sum : ∑ j : Fin n, |t' j| < 1 := by
      have hpos_den : 0 < 1 - |t 0| := sub_pos.mpr ht0_abs
      calc ∑ j : Fin n, |t j.succ / (1 - t 0)|
          = (∑ j : Fin n, |t j.succ|) / (1 - t 0) := by
            simp_rw [abs_div, abs_of_pos h1t0, ← Finset.sum_div]
        _ ≤ (∑ j : Fin n, |t j.succ|) / (1 - |t 0|) :=
            div_le_div_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ abs_nonneg _) hpos_den h1t0_abs
        _ < 1 := (div_lt_one hpos_den).mpr (by linarith)
    have h1t_factor : (1 - t 0) ^ (-γ) * (1 - ∑ j : Fin n, t' j) ^ (-γ) =
        (1 - ∑ j : Fin (n + 1), t j) ^ (-γ) := by
      have h1t'_pos : 0 < 1 - ∑ j : Fin n, t' j := by
        have hle : ∑ j : Fin n, t' j ≤ ∑ j : Fin n, |t' j| :=
          Finset.sum_le_sum fun j _ ↦ le_abs_self _
        linarith
      have hprod_eq : (1 - t 0) * (1 - ∑ j : Fin n, t' j) = 1 - ∑ j : Fin (n + 1), t j := by
        dsimp only [t']
        rw [Fin.sum_univ_succ, ← Finset.sum_div]
        field_simp [h1t0.ne']
        ring
      rw [← Real.mul_rpow h1t0.le h1t'_pos.le, hprod_eq]
    have hIH := (hasSum_negBinom_mv n hγ ht'_sum).mul_left ((1 - t 0) ^ (-γ))
    rw [h1t_factor] at hIH
    let F : (Fin n → ℕ) → ℕ → ℝ := fun s' s₀ ↦
      (ascPochhammer ℝ (s₀ + ∑ j : Fin n, s' j)).eval γ /
        ((s₀ ! : ℝ) * ∏ j : Fin n, ((s' j)! : ℝ)) *
        (t 0 ^ s₀ * ∏ j : Fin n, t j.succ ^ s' j)
    have hinner : ∀ s' : Fin n → ℕ,
        HasSum (F s')
          ((1 - t 0) ^ (-γ) *
            ((ascPochhammer ℝ (∑ j : Fin n, s' j)).eval γ / (∏ j : Fin n, ((s' j)! : ℝ)) *
              ∏ j : Fin n, t' j ^ s' j)) := by
      intro s'
      have h1d := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one
        (r := γ + ((∑ j : Fin n, s' j : ℕ) : ℝ)) ht0_abs).mul_left
        ((ascPochhammer ℝ (∑ j : Fin n, s' j)).eval γ / (∏ j : Fin n, ((s' j)! : ℝ)) *
          ∏ j : Fin n, t j.succ ^ s' j)
      have htarget : ((ascPochhammer ℝ (∑ j : Fin n, s' j)).eval γ /
            (∏ j : Fin n, ((s' j)! : ℝ)) * ∏ j : Fin n, t j.succ ^ s' j) *
          (1 / (1 - t 0) ^ (γ + ((∑ j : Fin n, s' j : ℕ) : ℝ))) =
          (1 - t 0) ^ (-γ) *
            ((ascPochhammer ℝ (∑ j : Fin n, s' j)).eval γ / (∏ j : Fin n, ((s' j)! : ℝ)) *
              ∏ j : Fin n, t' j ^ s' j) := by
        have ht'_prod : (∏ j : Fin n, t' j ^ s' j) =
            (∏ j : Fin n, t j.succ ^ s' j) * (1 - t 0) ^ (-((∑ j : Fin n, s' j : ℕ) : ℝ)) := by
          dsimp only [t']
          simp_rw [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
            ← Real.rpow_natCast (1 - t 0), div_eq_mul_inv, ← Real.rpow_neg h1t0.le]
        rw [ht'_prod, one_div, ← Real.rpow_neg h1t0.le,
          show -(γ + ((∑ j : Fin n, s' j : ℕ) : ℝ)) =
            -γ + -((∑ j : Fin n, s' j : ℕ) : ℝ) by ring, Real.rpow_add h1t0]
        ring
      rw [htarget] at h1d
      refine h1d.congr_fun fun s₀ ↦ ?_
      dsimp only [F]
      have hmc : (s₀ ! : ℝ) * Ring.multichoose (γ + ((∑ j : Fin n, s' j : ℕ) : ℝ)) s₀ =
          (ascPochhammer ℝ s₀).eval (γ + ((∑ j : Fin n, s' j : ℕ) : ℝ)) := by
        simpa [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] using
          Ring.factorial_nsmul_multichoose_eq_ascPochhammer
            (γ + ((∑ j : Fin n, s' j : ℕ) : ℝ)) s₀
      have hpoch_add : (ascPochhammer ℝ (s₀ + ∑ j : Fin n, s' j)).eval γ =
          (ascPochhammer ℝ (∑ j : Fin n, s' j)).eval γ *
            (ascPochhammer ℝ s₀).eval (γ + ((∑ j : Fin n, s' j : ℕ) : ℝ)) := by
        rw [add_comm, ascPochhammer_eval_add_nat_real]
      have hs₀f : (s₀ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr s₀.factorial_ne_zero
      have hprod_f : (∏ j : Fin n, ((s' j)! : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (s' j).factorial_ne_zero
      rw [hpoch_add]
      field_simp [hs₀f, hprod_f]
      rw [← hmc]
      ring
    let e : (Σ _ : Fin n → ℕ, ℕ) ≃ (Fin (n + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.2 p.1
        invFun := fun s ↦ ⟨Fin.tail s, s 0⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun s ↦ Fin.cons_self_tail s }
    let F_sigma : (Σ _ : Fin n → ℕ, ℕ) → ℝ := fun p ↦ F p.1 p.2
    have heq_sigma : Summable F_sigma := by
      have hcomp_summ := e.summable_iff.mpr ht_abs_bound.summable
      have hnorm_summ : Summable (fun p : Σ _ : Fin n → ℕ, ℕ ↦ ‖F_sigma p‖) := by
        refine hcomp_summ.congr fun p ↦ ?_
        change (ascPochhammer ℝ
              (∑ j : Fin (n + 1), (Fin.cons p.2 p.1 : Fin (n + 1) → ℕ) j)).eval γ /
            (∏ j : Fin (n + 1), (((Fin.cons p.2 p.1 : Fin (n + 1) → ℕ) j)! : ℝ)) *
            ∏ j : Fin (n + 1), |t j| ^ (Fin.cons p.2 p.1 : Fin (n + 1) → ℕ) j = ‖F p.1 p.2‖
        dsimp only [F]
        rw [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hpoch_pos : 0 < (ascPochhammer ℝ (p.2 + ∑ j : Fin n, p.1 j)).eval γ :=
          ascPochhammer_pos _ γ hγ
        have hfac_pos : 0 < ((p.2)! : ℝ) * ∏ j : Fin n, ((p.1 j)! : ℝ) := by
          have : 0 < ∏ j : Fin n, ((p.1 j)! : ℝ) :=
            Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
          positivity
        rw [norm_mul, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpoch_pos,
          abs_of_pos hfac_pos, Real.norm_eq_abs, abs_mul, abs_pow, Finset.abs_prod]
        simp only [abs_pow]
      exact summable_norm_iff.mp hnorm_summ
    have hprod_hasSum : HasSum F_sigma ((1 - ∑ j : Fin (n + 1), t j) ^ (-γ)) :=
      HasSum.sigma_of_hasSum hIH hinner heq_sigma
    have hcomp_hasSum : HasSum ((fun s : Fin (n + 1) → ℕ ↦
        (ascPochhammer ℝ (∑ j : Fin (n + 1), s j)).eval γ / (∏ j : Fin (n + 1), ((s j)! : ℝ)) *
          ∏ j : Fin (n + 1), t j ^ s j) ∘ e) ((1 - ∑ j : Fin (n + 1), t j) ^ (-γ)) := by
      refine hprod_hasSum.congr_fun fun p ↦ ?_
      change (ascPochhammer ℝ (∑ j : Fin (n + 1), (Fin.cons p.2 p.1 : Fin (n + 1) → ℕ) j)).eval γ /
          (∏ j : Fin (n + 1), (((Fin.cons p.2 p.1 : Fin (n + 1) → ℕ) j)! : ℝ)) *
          ∏ j : Fin (n + 1), t j ^ (Fin.cons p.2 p.1 : Fin (n + 1) → ℕ) j = F p.1 p.2
      dsimp only [F]
      rw [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    exact e.hasSum_iff.mp hcomp_hasSum

/-- Row-box expansion of `(β)_{|m|} / m! * P_m(β, u; x)` over `A ∈ mvMeixnerRowBox x`. -/
lemma mvMeixnerPoly_coeff_eq_rowBox_sum {β : ℝ} (hβ : 0 < β)
    (u : Matrix (Fin n) (Fin n) ℝ) (x m : Fin n → ℕ) :
    (ascPochhammer ℝ (∑ j : Fin n, m j)).eval β / (∏ j : Fin n, ((m j)! : ℝ)) *
        MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m) =
      ∑ A ∈ mvMeixnerRowBox x,
        if ∀ j : Fin n, ∑ i : Fin n, A (i, j) ≤ m j then
          (∏ i : Fin n, ((x i)! : ℝ) / (((x i - ∑ j : Fin n, A (i, j))! : ℝ))) *
            ((∏ p : Fin n × Fin n, u p.1 p.2 ^ A p) / (∏ p : Fin n × Fin n, ((A p)! : ℝ))) *
            ((ascPochhammer ℝ (∑ j : Fin n, (m j - ∑ i : Fin n, A (i, j)))).eval
              (β + ((∑ p : Fin n × Fin n, A p : ℕ) : ℝ)) /
              (∏ j : Fin n, (((m j - ∑ i : Fin n, A (i, j))! : ℝ))))
        else 0 := by
  let S : Finset (Fin n × Fin n → ℕ) :=
    Fintype.piFinset fun p : Fin n × Fin n ↦ Finset.range (max (m p.2) (x p.1) + 1)
  have hSm : ∀ A : Fin n × Fin n → ℕ, (∀ j : Fin n, ∑ i : Fin n, A (i, j) ≤ m j) → A ∈ S := by
    intro A hA
    rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p.1)).trans
      ((hA p.2).trans (le_max_left _ _))
  have hSx : mvMeixnerRowBox x ⊆ S := by
    intro A hA
    rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p.2)).trans
      ((mem_mvMeixnerRowBox.mp hA p.1).trans (le_max_right _ _))
  rw [mvMeixnerPoly_eq_sum_of_subset β u m hSm, map_sum, Finset.mul_sum, ← Finset.sum_subset hSx]
  · refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hA_row : ∀ i : Fin n, ∑ j : Fin n, A (i, j) ≤ x i := mem_mvMeixnerRowBox.mp hA
    split_ifs with hA_col
    · rw [mvMeixnerTerm_def, map_mul, MvPolynomial.eval_C, map_prod]
      have hX_eval : (∏ i : Fin n, MvPolynomial.eval (fun r : Fin n ↦ (x r : ℝ))
          (Polynomial.aeval (-X i : MvPolynomial (Fin n) ℝ)
            (ascPochhammer ℝ (∑ j : Fin n, A (i, j))))) =
          ∏ i : Fin n, (ascPochhammer ℝ (∑ j : Fin n, A (i, j))).eval (-((x i : ℝ))) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂,
          show (MvPolynomial.eval (fun r : Fin n ↦ (x r : ℝ))).comp
            (algebraMap ℝ (MvPolynomial (Fin n) ℝ)) = RingHom.id ℝ from
            RingHom.ext fun a ↦ by simp]
        simp
      rw [hX_eval]
      have hpoch_x : ∀ i : Fin n, (ascPochhammer ℝ (∑ j : Fin n, A (i, j))).eval (-((x i : ℝ))) =
          (-1 : ℝ) ^ (∑ j : Fin n, A (i, j)) *
            (((x i)! : ℝ) / (((x i - ∑ j : Fin n, A (i, j))! : ℝ))) := by
        intro i
        rw [ascPochhammer_eval_neg_natCast_real, mul_assoc]
        congr 1
        have hc : ((x i).choose (∑ j : Fin n, A (i, j)) : ℝ) *
            (((∑ j : Fin n, A (i, j))! : ℝ)) * (((x i - ∑ j : Fin n, A (i, j))! : ℝ)) =
            ((x i)! : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (hA_row i)
        have hsf : (((x i - ∑ j : Fin n, A (i, j))! : ℝ)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [mul_comm]
        exact eq_div_of_mul_eq hsf hc
      have hpoch_m_term : ∀ j : Fin n,
          (ascPochhammer ℝ (∑ i : Fin n, A (i, j))).eval (-((m j : ℝ))) =
            (-1 : ℝ) ^ (∑ i : Fin n, A (i, j)) * (((∑ i : Fin n, A (i, j))! : ℝ)) *
              ((m j).choose (∑ i : Fin n, A (i, j)) : ℝ) := fun j ↦
        ascPochhammer_eval_neg_natCast_real (m j) (∑ i : Fin n, A (i, j))
      rw [Finset.prod_congr rfl fun i _ ↦ hpoch_x i,
        Finset.prod_congr rfl fun j _ ↦ hpoch_m_term j,
        Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have htot_eq_col : (∑ p : Fin n × Fin n, A p) = ∑ j : Fin n, ∑ i : Fin n, A (i, j) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
      have htot_eq_row : (∑ p : Fin n × Fin n, A p) = ∑ i : Fin n, ∑ j : Fin n, A (i, j) := by
        rw [Fintype.sum_prod_type]
      have hm_sum_split : (∑ j : Fin n, m j) =
          (∑ p : Fin n × Fin n, A p) + ∑ j : Fin n, (m j - ∑ i : Fin n, A (i, j)) := by
        rw [htot_eq_col, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact (Nat.add_sub_of_le (hA_col j)).symm
      have hpoch_m : (ascPochhammer ℝ (∑ j : Fin n, m j)).eval β =
          (ascPochhammer ℝ (∑ p : Fin n × Fin n, A p)).eval β *
            (ascPochhammer ℝ (∑ j : Fin n, (m j - ∑ i : Fin n, A (i, j)))).eval
              (β + ((∑ p : Fin n × Fin n, A p : ℕ) : ℝ)) := by
        rw [hm_sum_split, ascPochhammer_eval_add_nat_real]
      have hm_fac : ∀ j : Fin n,
          ((m j).choose (∑ i : Fin n, A (i, j)) : ℝ) * (((∑ i : Fin n, A (i, j))! : ℝ)) *
            (((m j - ∑ i : Fin n, A (i, j))! : ℝ)) = ((m j)! : ℝ) := fun j ↦ by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (hA_col j)
      have hneg_sign : (∏ i : Fin n, (-1 : ℝ) ^ (∑ j : Fin n, A (i, j))) *
          (∏ j : Fin n, (-1 : ℝ) ^ (∑ i : Fin n, A (i, j))) = 1 := by
        rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
          ← htot_eq_row, ← htot_eq_col, ← pow_add, ← two_mul, pow_mul]
        norm_num
      have hpoch_b_ne : (ascPochhammer ℝ (∑ p : Fin n × Fin n, A p)).eval β ≠ 0 :=
        (ascPochhammer_pos _ β hβ).ne'
      have hA_fac_ne : (∏ p : Fin n × Fin n, ((A p)! : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p _ ↦ Nat.cast_ne_zero.mpr (A p).factorial_ne_zero
      have hm_fac_ne : (∏ j : Fin n, ((m j)! : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (m j).factorial_ne_zero
      have hmsub_fac_ne : (∏ j : Fin n, (((m j - ∑ i : Fin n, A (i, j))! : ℝ))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hpoch_m]
      field_simp [hpoch_b_ne, hA_fac_ne, hm_fac_ne, hmsub_fac_ne]
      have hm_prod_id : (∏ j : Fin n, ((m j).choose (∑ i : Fin n, A (i, j)) : ℝ)) *
          (∏ j : Fin n, (((∑ i : Fin n, A (i, j))! : ℝ))) *
          (∏ j : Fin n, (((m j - ∑ i : Fin n, A (i, j))! : ℝ))) =
          ∏ j : Fin n, ((m j)! : ℝ) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ hm_fac j
      calc _ = (ascPochhammer ℝ (∑ j, (m j - ∑ i, A (i, j)))).eval (β + ↑(∑ p, A p)) *
              ((∏ i, (-1 : ℝ) ^ ∑ j, A (i, j)) * (∏ j, (-1 : ℝ) ^ ∑ i, A (i, j))) *
              ((∏ j, ((m j).choose (∑ i, A (i, j)) : ℝ)) *
                (∏ j, ((∑ i, A (i, j))! : ℝ)) *
                (∏ j, ((m j - ∑ i, A (i, j))! : ℝ))) *
              (∏ p, u p.1 p.2 ^ A p) := by ring
        _ = (ascPochhammer ℝ (∑ j, (m j - ∑ i, A (i, j)))).eval (β + ↑(∑ p, A p)) *
              (∏ j, ((m j)! : ℝ)) *
              (∏ p, u p.1 p.2 ^ A p) := by rw [hneg_sign, mul_one, hm_prod_id]
    · push Not at hA_col
      obtain ⟨j, hj⟩ := hA_col
      have hpoch0 : (ascPochhammer ℝ (∑ i : Fin n, A (i, j))).eval (-(m j : ℝ)) = 0 :=
        ascPochhammer_eval_neg_natCast_of_lt hj
      have hprod0 :
          (∏ k : Fin n, (ascPochhammer ℝ (∑ i : Fin n, A (i, k))).eval (-(m k : ℝ))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) hpoch0
      simp [mvMeixnerTerm_def, hprod0]
  · intro A _ hA_not
    have hnot : ¬ ∀ i : Fin n, ∑ j : Fin n, A (i, j) ≤ x i :=
      fun h ↦ hA_not (mem_mvMeixnerRowBox.mpr h)
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    have hpoch0 : (ascPochhammer ℝ (∑ j : Fin n, A (i, j))).eval (-(x i : ℝ)) = 0 :=
      ascPochhammer_eval_neg_natCast_of_lt hi
    rw [mvMeixnerTerm_def, map_mul, map_prod]
    have hX0 : (∏ r : Fin n, MvPolynomial.eval (fun s : Fin n ↦ (x s : ℝ))
        (Polynomial.aeval (-X r : MvPolynomial (Fin n) ℝ)
          (ascPochhammer ℝ (∑ j : Fin n, A (r, j))))) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂,
        show (MvPolynomial.eval (fun s : Fin n ↦ (x s : ℝ))).comp
          (algebraMap ℝ (MvPolynomial (Fin n) ℝ)) = RingHom.id ℝ from
          RingHom.ext fun a ↦ by simp]
      simpa using hpoch0
    rw [hX0, mul_zero, mul_zero]

/-- Power-series expansion `\eqref{GPolexp}` of the multivariate Meixner generating function:
for `0 < β` and `∑ j, |t j| < 1`,
$G(\beta, \mathbf{u}, \mathbf{x}; \mathbf{t}) =
\sum_{\mathbf{m} \in \mathbb{N}_0^n} \frac{(\beta)_{|\mathbf{m}|}}{\mathbf{m}!}
P_{\mathbf{m}}(\beta, \mathbf{u}; \mathbf{x}) \mathbf{t}^{\mathbf{m}}$. -/
theorem hasSum_mvMeixnerGenFun {β : ℝ} (hβ : 0 < β) (u : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℕ) {t : Fin n → ℝ} (ht : ∑ j : Fin n, |t j| < 1) :
    HasSum (fun m : Fin n → ℕ ↦
      (ascPochhammer ℝ (∑ j : Fin n, m j)).eval β / (∏ j : Fin n, ((m j)! : ℝ)) *
        MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m) *
        ∏ j : Fin n, t j ^ m j)
      (mvMeixnerGenFun β u x t) := by
  let cA : (Fin n × Fin n → ℕ) → ℝ := fun A ↦
    (∏ i : Fin n, ((x i)! : ℝ) / (((x i - ∑ j : Fin n, A (i, j))! : ℝ))) *
      ((∏ p : Fin n × Fin n, u p.1 p.2 ^ A p) / (∏ p : Fin n × Fin n, ((A p)! : ℝ)))
  let g : (Fin n × Fin n → ℕ) → (Fin n → ℕ) → ℝ := fun A m ↦
    if ∀ j : Fin n, ∑ i : Fin n, A (i, j) ≤ m j then
      cA A * ((ascPochhammer ℝ (∑ j : Fin n, (m j - ∑ i : Fin n, A (i, j)))).eval
        (β + ((∑ p : Fin n × Fin n, A p : ℕ) : ℝ)) /
        (∏ j : Fin n, (((m j - ∑ i : Fin n, A (i, j))! : ℝ)))) * ∏ j : Fin n, t j ^ m j
    else 0
  have hsum_box : HasSum (fun m : Fin n → ℕ ↦ ∑ A ∈ mvMeixnerRowBox x, g A m)
      (∑ A ∈ mvMeixnerRowBox x,
        ((∏ i : Fin n, ((x i)! : ℝ) / (((x i - ∑ j : Fin n, A (i, j))! : ℝ))) *
          ((∏ p : Fin n × Fin n, u p.1 p.2 ^ A p) / (∏ p : Fin n × Fin n, ((A p)! : ℝ))) *
          (∏ j : Fin n, t j ^ (∑ i : Fin n, A (i, j)))) *
          (1 - ∑ j : Fin n, t j) ^ (-β - ((∑ p : Fin n × Fin n, A p : ℕ) : ℝ))) := by
    refine hasSum_sum fun A _ ↦ ?_
    let k : Fin n → ℕ := fun j ↦ ∑ i : Fin n, A (i, j)
    have hγ : 0 < β + ((∑ p : Fin n × Fin n, A p : ℕ) : ℝ) := by
      have : 0 ≤ ((∑ p : Fin n × Fin n, A p : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hnb := (hasSum_negBinom_mv n hγ ht).mul_left (cA A * ∏ j : Fin n, t j ^ k j)
    have hg_out : ∀ m ∉ Set.range (fun s : Fin n → ℕ ↦ s + k), g A m = 0 := by
      intro m hm
      dsimp only [g, k]
      split_ifs with hle
      · exfalso
        exact hm ⟨fun j ↦ m j - k j, funext fun j ↦ Nat.sub_add_cancel (hle j)⟩
      · rfl
    have htarget : cA A * (∏ j : Fin n, t j ^ k j) *
        (1 - ∑ j : Fin n, t j) ^ (-(β + ((∑ p : Fin n × Fin n, A p : ℕ) : ℝ))) =
        ((∏ i : Fin n, ((x i)! : ℝ) / (((x i - ∑ j : Fin n, A (i, j))! : ℝ))) *
          ((∏ p : Fin n × Fin n, u p.1 p.2 ^ A p) / (∏ p : Fin n × Fin n, ((A p)! : ℝ))) *
          (∏ j : Fin n, t j ^ (∑ i : Fin n, A (i, j)))) *
          (1 - ∑ j : Fin n, t j) ^ (-β - ((∑ p : Fin n × Fin n, A p : ℕ) : ℝ)) := by
      dsimp only [cA, k]
      rw [show -(β + ((∑ p : Fin n × Fin n, A p : ℕ) : ℝ)) =
        -β - ((∑ p : Fin n × Fin n, A p : ℕ) : ℝ) by ring]
    rw [htarget] at hnb
    refine ((add_left_injective k).hasSum_iff hg_out).mp ?_
    refine hnb.congr_fun fun s ↦ ?_
    have hle_s : ∀ j : Fin n, k j ≤ (s + k) j := fun j ↦ by simp
    dsimp only [Function.comp_apply, g, k]
    split_ifs with h
    · simp only [Pi.add_apply, Nat.add_sub_cancel_right, pow_add, Finset.prod_mul_distrib]
      ring
    · exact absurd hle_s h
  rw [mvMeixnerGenFun_def, rowBox_prod_expansion hβ]
  refine hsum_box.congr_fun fun m ↦ ?_
  rw [mvMeixnerPoly_coeff_eq_rowBox_sum hβ u x m, Finset.sum_mul]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  dsimp only [g, cA]
  split_ifs <;> ring

/-- `tsum` form of `\eqref{GPolexp}`: for `0 < β` and `∑ j, |t j| < 1`,
$\sum_{\mathbf{m} \in \mathbb{N}_0^n} \frac{(\beta)_{|\mathbf{m}|}}{\mathbf{m}!}
P_{\mathbf{m}}(\beta, \mathbf{u}; \mathbf{x}) \mathbf{t}^{\mathbf{m}} =
G(\beta, \mathbf{u}, \mathbf{x}; \mathbf{t})$. -/
theorem tsum_mvMeixnerGenFun_eq {β : ℝ} (hβ : 0 < β) (u : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℕ) {t : Fin n → ℝ} (ht : ∑ j : Fin n, |t j| < 1) :
    (∑' m : Fin n → ℕ,
      (ascPochhammer ℝ (∑ j : Fin n, m j)).eval β / (∏ j : Fin n, ((m j)! : ℝ)) *
        MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m) *
        ∏ j : Fin n, t j ^ m j) =
      mvMeixnerGenFun β u x t :=
  (hasSum_mvMeixnerGenFun hβ u x ht).tsum_eq

/-- Termwise absolute bound and explicit majorant sum for the generating function expansion
`\eqref{GPolexp}`. -/
lemma hasSum_mvMeixnerGenFun_abs_bound {β : ℝ} (hβ : 0 < β)
    (u : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℕ) {t : Fin n → ℝ}
    (ht : ∑ j : Fin n, |t j| < 1) :
    (∀ m : Fin n → ℕ,
      ‖(ascPochhammer ℝ (∑ j : Fin n, m j)).eval β / (∏ j : Fin n, ((m j)! : ℝ)) *
        MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m) *
        ∏ j : Fin n, t j ^ m j‖ ≤
      (ascPochhammer ℝ (∑ j : Fin n, m j)).eval β / (∏ j : Fin n, ((m j)! : ℝ)) *
        MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β (u.map abs) m) *
        ∏ j : Fin n, |t j| ^ m j) ∧
    HasSum (fun m : Fin n → ℕ ↦
      (ascPochhammer ℝ (∑ j : Fin n, m j)).eval β / (∏ j : Fin n, ((m j)! : ℝ)) *
        MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β (u.map abs) m) *
        ∏ j : Fin n, |t j| ^ m j)
      ((1 - ∑ j : Fin n, |t j|) ^ (-β) *
        ∏ i : Fin n, (1 + (∑ j : Fin n, |u i j| * |t j|) / (1 - ∑ j : Fin n, |t j|)) ^ x i) := by
  have h1t : 0 < 1 - ∑ j : Fin n, |t j| := sub_pos.mpr ht
  constructor
  · intro m
    have hpoch_b : 0 < (ascPochhammer ℝ (∑ j : Fin n, m j)).eval β := ascPochhammer_pos _ β hβ
    have hm_fac : 0 < ∏ j : Fin n, ((m j)! : ℝ) :=
      Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hcoeff_pos : 0 < (ascPochhammer ℝ (∑ j : Fin n, m j)).eval β /
        (∏ j : Fin n, ((m j)! : ℝ)) := div_pos hpoch_b hm_fac
    have hpoly_le : (ascPochhammer ℝ (∑ j : Fin n, m j)).eval β / (∏ j : Fin n, ((m j)! : ℝ)) *
        |MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m)| ≤
        (ascPochhammer ℝ (∑ j : Fin n, m j)).eval β / (∏ j : Fin n, ((m j)! : ℝ)) *
          MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β (u.map abs) m) := by
      have h1 : |((ascPochhammer ℝ (∑ j : Fin n, m j)).eval β / (∏ j : Fin n, ((m j)! : ℝ))) *
          MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m)| ≤
          (ascPochhammer ℝ (∑ j : Fin n, m j)).eval β / (∏ j : Fin n, ((m j)! : ℝ)) *
            MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β (u.map abs) m) := by
        rw [mvMeixnerPoly_coeff_eq_rowBox_sum hβ u x m,
          mvMeixnerPoly_coeff_eq_rowBox_sum hβ (u.map abs) x m]
        refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ ↦ ?_)
        split_ifs
        · rw [abs_mul, abs_mul, abs_div, abs_div, Finset.abs_prod, Finset.abs_prod,
            Finset.abs_prod, Finset.abs_prod,
            abs_of_nonneg (ascPochhammer_pos _ _ (by positivity)).le]
          simp only [Matrix.map_apply, abs_pow, abs_div, Nat.abs_cast]
          rfl
        · simp
      rwa [abs_mul, abs_of_pos hcoeff_pos] at h1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hcoeff_pos, Finset.abs_prod]
    simp only [abs_pow]
    exact mul_le_mul_of_nonneg_right hpoly_le
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (abs_nonneg _) _)
  · have hsum := hasSum_mvMeixnerGenFun hβ (u.map abs) (t := fun j ↦ |t j|) x
      (by simpa [abs_abs] using ht)
    have hval : mvMeixnerGenFun β (u.map abs) x (fun j ↦ |t j|) =
        (1 - ∑ j : Fin n, |t j|) ^ (-β) *
          ∏ i : Fin n, (1 + (∑ j : Fin n, |u i j| * |t j|) / (1 - ∑ j : Fin n, |t j|)) ^ x i := by
      rw [mvMeixnerGenFun_def]
      have hfactor : ∀ i : Fin n, 1 - ∑ j : Fin n, (1 - (u.map abs) i j) * |t j| =
          (1 - ∑ j : Fin n, |t j|) *
            (1 + (∑ j : Fin n, |u i j| * |t j|) / (1 - ∑ j : Fin n, |t j|)) := fun i ↦ by
        simp only [Matrix.map_apply, sub_mul, one_mul, Finset.sum_sub_distrib]
        field_simp [h1t.ne']
        ring
      simp_rw [hfactor, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        ← Real.rpow_natCast (1 - ∑ j : Fin n, |t j|)]
      rw [← mul_assoc, ← Real.rpow_add h1t]
      congr 2
      ring
    exact hval ▸ hsum

end GenFunExpansion

/-! ### Multivariate Power-Series Coefficient Uniqueness -/

section PowerSeriesUniqueness

private lemma powerSeries1D_eq_zero_of_ball {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hsum : ∀ x : ℝ, |x| < r → HasSum (fun k : ℕ ↦ a k * x ^ k) 0) : ∀ k : ℕ, a k = 0 := by
  have hp : HasFPowerSeriesAt (0 : ℝ → ℝ) (FormalMultilinearSeries.ofScalars ℝ a) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with z hz
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
    simpa [FormalMultilinearSeries.coeff_ofScalars, mul_comm] using hsum z hz
  intro k
  simpa [FormalMultilinearSeries.ofScalars] using
    congrArg (fun s : FormalMultilinearSeries ℝ ℝ ℝ ↦ s k (fun _ ↦ 1)) hp.eq_zero

/-- Uniqueness of multivariate power-series coefficients on an open polydisc around $\mathbf{0}$:
if `∑' m : Fin n → ℕ, a m * ∏ j, t j ^ m j = 0` for all `t` with `∀ j, |t j| < δ` (`0 < δ`), then
`a m = 0` for every multi-index `m : Fin n → ℕ`. -/
theorem mvPowerSeries_eq_zero_of_ball :
    ∀ {n : ℕ} {a : (Fin n → ℕ) → ℝ} {δ : ℝ}, 0 < δ →
      (∀ t : Fin n → ℝ, (∀ j : Fin n, |t j| < δ) →
        HasSum (fun m : Fin n → ℕ ↦ a m * ∏ j : Fin n, t j ^ m j) 0) →
      ∀ m : Fin n → ℕ, a m = 0
  | 0, a, δ, hδ, hsum, m => by
    have h0 := hsum 0 (fun j ↦ j.elim0)
    have huniv : (Finset.univ : Finset (Fin 0 → ℕ)) = {0} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact funext fun j ↦ j.elim0
    have h0_eq := (hasSum_fintype (fun m : Fin 0 → ℕ ↦ a m * ∏ j : Fin 0, (0 : ℝ) ^ m j)).unique h0
    rw [huniv] at h0_eq
    simp only [Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h0_eq
    have hm0 : m = 0 := funext fun j ↦ j.elim0
    rwa [hm0]
  | n + 1, a, δ, hδ, hsum, m => by
    let e : (Σ _ : ℕ, Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun s ↦ ⟨s 0, Fin.tail s⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun s ↦ Fin.cons_self_tail s }
    have hcoeff_sum : ∀ (t' : Fin n → ℝ), (∀ j : Fin n, |t' j| < δ) → ∀ k : ℕ,
        (∑' m' : Fin n → ℕ, a (Fin.cons k m') * ∏ j : Fin n, t' j ^ m' j) = 0 := by
      intro t' ht' k
      refine powerSeries1D_eq_zero_of_ball
        (a := fun r : ℕ ↦ ∑' m' : Fin n → ℕ, a (Fin.cons r m') * ∏ j : Fin n, t' j ^ m' j)
        hδ (fun t₀ ht₀ ↦ ?_) k
      have hcons_bound : ∀ j : Fin (n + 1), |(Fin.cons t₀ t' : Fin (n + 1) → ℝ) j| < δ := by
        refine Fin.cases ?_ ?_
        · simpa using ht₀
        · intro j; simpa using ht' j
      have hs := e.hasSum_iff.mpr (hsum (Fin.cons t₀ t') hcons_bound)
      let G : ℕ → (Fin n → ℕ) → ℝ := fun r m' ↦
        a (Fin.cons r m') * (t₀ ^ r * ∏ j : Fin n, t' j ^ m' j)
      have hsummable_sigma : Summable (fun p : Σ _ : ℕ, Fin n → ℕ ↦ G p.1 p.2) := by
        refine hs.summable.congr fun p ↦ ?_
        change a (Fin.cons p.1 p.2) *
            ∏ j : Fin (n + 1), (Fin.cons t₀ t' : Fin (n + 1) → ℝ) j ^ Fin.cons p.1 p.2 j =
          G p.1 p.2
        dsimp only [G]
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
      have hrow : ∀ r : ℕ, HasSum (G r)
          ((∑' m' : Fin n → ℕ, a (Fin.cons r m') * ∏ j : Fin n, t' j ^ m' j) * t₀ ^ r) := by
        intro r
        have hsr : Summable (fun m' : Fin n → ℕ ↦
            a (Fin.cons r m') * ∏ j : Fin n, t' j ^ m' j) := by
          by_cases ht0 : t₀ ^ r = 0
          · have hhalf : |δ / 2| < δ := by rw [abs_of_pos (by linarith)]; linarith
            have hcons_half : ∀ j : Fin (n + 1),
                |(Fin.cons (δ / 2) t' : Fin (n + 1) → ℝ) j| < δ :=
              Fin.cases (by simpa using hhalf) (fun j ↦ by simpa using ht' j)
            have hs_half := (e.hasSum_iff.mpr (hsum (Fin.cons (δ / 2) t') hcons_half)).summable
            have hrow_half := (hs_half.sigma_factor r).mul_left ((δ / 2) ^ r)⁻¹
            refine hrow_half.congr fun m' ↦ ?_
            change ((δ / 2) ^ r)⁻¹ * (a (Fin.cons r m') *
                ∏ j : Fin (n + 1),
                  (Fin.cons (δ / 2) t' : Fin (n + 1) → ℝ) j ^ Fin.cons r m' j) =
              a (Fin.cons r m') * ∏ j : Fin n, t' j ^ m' j
            rw [Fin.prod_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            have hne : (δ / 2) ^ r ≠ 0 := pow_ne_zero r (by linarith)
            field_simp [hne]
          · have hrow_r := (hsummable_sigma.sigma_factor r).mul_left (t₀ ^ r)⁻¹
            refine hrow_r.congr fun m' ↦ ?_
            dsimp only [Function.comp_apply, G]
            field_simp [ht0]
        refine (hsr.hasSum.mul_right (t₀ ^ r)).congr_fun fun m' ↦ ?_
        dsimp only [G]; ring
      have houter : HasSum (fun r : ℕ ↦
          (∑' m' : Fin n → ℕ, a (Fin.cons r m') * ∏ j : Fin n, t' j ^ m' j) * t₀ ^ r)
          (∑' p : Σ _ : ℕ, Fin n → ℕ, G p.1 p.2) :=
        hsummable_sigma.hasSum.sigma hrow
      have htotal : (∑' p : Σ _ : ℕ, Fin n → ℕ, G p.1 p.2) = 0 := by
        refine (hs.congr_fun fun p ↦ ?_).tsum_eq
        change G p.1 p.2 = a (Fin.cons p.1 p.2) *
          ∏ j : Fin (n + 1), (Fin.cons t₀ t' : Fin (n + 1) → ℝ) j ^ Fin.cons p.1 p.2 j
        dsimp only [G]
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
      rwa [htotal] at houter
    have hIH := mvPowerSeries_eq_zero_of_ball
      (a := fun m' : Fin n → ℕ ↦ a (Fin.cons (m 0) m')) hδ
      (fun t' ht' ↦ ?_) (Fin.tail m)
    · simpa [Fin.cons_self_tail] using hIH
    · have hhalf : |δ / 2| < δ := by rw [abs_of_pos (by linarith)]; linarith
      have hcons_half : ∀ j : Fin (n + 1),
          |(Fin.cons (δ / 2) t' : Fin (n + 1) → ℝ) j| < δ :=
        Fin.cases (by simpa using hhalf) (fun j ↦ by simpa using ht' j)
      have hs_half := (e.hasSum_iff.mpr (hsum (Fin.cons (δ / 2) t') hcons_half)).summable
      have hrow_half := (hs_half.sigma_factor (m 0)).mul_left ((δ / 2) ^ m 0)⁻¹
      have hsumm_slice : Summable (fun m' : Fin n → ℕ ↦
          a (Fin.cons (m 0) m') * ∏ j : Fin n, t' j ^ m' j) := by
        refine hrow_half.congr fun m' ↦ ?_
        change ((δ / 2) ^ m 0)⁻¹ * (a (Fin.cons (m 0) m') *
            ∏ j : Fin (n + 1),
              (Fin.cons (δ / 2) t' : Fin (n + 1) → ℝ) j ^ Fin.cons (m 0) m' j) =
          a (Fin.cons (m 0) m') * ∏ j : Fin n, t' j ^ m' j
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hne : (δ / 2) ^ m 0 ≠ 0 := pow_ne_zero (m 0) (by linarith)
        field_simp [hne]
      rw [← hcoeff_sum t' ht' (m 0)]
      exact hsumm_slice.hasSum

end PowerSeriesUniqueness

end Papers.arxiv_2310_04968
