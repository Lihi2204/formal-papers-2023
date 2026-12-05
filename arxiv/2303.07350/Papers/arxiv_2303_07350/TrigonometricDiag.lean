module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Belousov, S. Derkachov, S. Kharchev, S.
   Khoroshkin, "Hypergeometric identities related to Ruijsenaars systems", arXiv:2303.07350,
   https://arxiv.org/abs/2303.07350, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.033.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/-
Copyright (c) 2026 The Formal Papers contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2303_07350.TrigonometricDefs
public import TauCeti.Analysis.Contour.Residue.Quotient
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Diagonal Regularity and Residue Cancellation for Trigonometric Hypergeometric Sums

Formalization of Lemma 1 (`\label{lemmap1}`, eqs. `\label{p25b}` and `\label{p25a}`) and
Corollary 1 in N. Belousov, S. Derkachov, S. Kharchev, and
S. Khoroshkin, *Hypergeometric identities related to Ruijsenaars systems* (`arXiv:2303.07350`).

## Main declarations

- `Papers.arxiv_2303_07350.lemmap1_residue_u`,
  `Papers.arxiv_2303_07350.lemmap1_residue_v`:
  paired diagonal residue cancellation for `symSumU` and `symSumV`.
- `Papers.arxiv_2303_07350.corollaryp1_residue_u`,
  `Papers.arxiv_2303_07350.corollaryp1_residue_v`,
  `Papers.arxiv_2303_07350.corollaryp1_nonneg_order_u`,
  `Papers.arxiv_2303_07350.corollaryp1_nonneg_order_v`,
  `Papers.arxiv_2303_07350.corollaryp1_analyticAt_u`,
  `Papers.arxiv_2303_07350.corollaryp1_analyticAt_v`: regularity of both sums along
  same-group diagonals `u_i = q^p u_j` and `v_a = q^p v_b`.
- `Papers.arxiv_2303_07350.analyticAt_trigSumRHS_update_u`,
  `Papers.arxiv_2303_07350.analyticAt_trigSumLHS_update_v`: regularity of opposite-group sums
  along same-group diagonals.

## Source correspondence

Source file: `main.tex`:
- `\label{lemmap1}`: `lemmap1_residue_u`, `lemmap1_residue_v`.
- `\label{corollaryp1}`: `corollaryp1_residue_u`, `corollaryp1_residue_v`,
  `corollaryp1_analyticAt_u`, `corollaryp1_analyticAt_v`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2303_07350

/-! ### Reduced symmetric denominators and pairing identity -/

section FieldAlgebra

variable {K : Type*} [Field K]

private def symQPochhammerRed (sz sq : K) (m r₀ : ℕ) : K :=
  ∏ r ∈ (Finset.range m).erase r₀, (sq ^ r * sz - (sq ^ r * sz)⁻¹)

private theorem symQPochhammerNat_neg_zpow {sq : K} (hsq : sq ≠ 0) {m a : ℕ} (hm : m ≤ a) :
    symQPochhammerNat (sq ^ (-(a : ℤ))) sq m =
      (-1 : K) ^ m * symQPochhammerNat (sq ^ (a - m + 1)) sq m := by
  rw [symQPochhammerNat_def, symQPochhammerNat_def]; nth_rw 2 [← Finset.prod_range_reflect]
  have hsign : (-1 : K) ^ m = ∏ _r ∈ Finset.range m, (-1 : K) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hsign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  rw [show sq ^ r * sq ^ (-(a : ℤ)) = (sq ^ (m - 1 - r) * sq ^ (a - m + 1))⁻¹ by
    rw [← zpow_natCast sq r, ← zpow_add₀ hsq,
      show (r : ℤ) + -(a : ℤ) = -(((m - 1 - r + (a - m + 1) : ℕ) : ℤ)) by omega,
      zpow_neg, zpow_natCast, pow_add], inv_inv]; ring

private theorem symQPochhammerRed_neg_nat {sq : K} (hsq : sq ≠ 0) {m r₀ : ℕ} (hr₀ : r₀ < m) :
    symQPochhammerRed (sq ^ (-(r₀ : ℤ))) sq m r₀ =
      (-1 : K) ^ r₀ * symQPochhammerNat sq sq r₀ * symQPochhammerNat sq sq (m - 1 - r₀) := by
  rw [symQPochhammerRed, show (Finset.range m).erase r₀ = Finset.range r₀ ∪ Finset.Ico (r₀ + 1) m by
    ext r; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
    Finset.prod_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)]
  have hpre : (∏ r ∈ Finset.range r₀,
      (sq ^ r * sq ^ (-(r₀ : ℤ)) - (sq ^ r * sq ^ (-(r₀ : ℤ)))⁻¹)) =
      (-1 : K) ^ r₀ * symQPochhammerNat sq sq r₀ := by
    have hinv := symQPochhammerNat_inv_shift (sz := sq) hsq r₀
    rwa [show sq ^ (1 - (r₀ : ℤ)) * sq⁻¹ = sq ^ (-(r₀ : ℤ)) by
      rw [← zpow_neg_one sq, ← zpow_add₀ hsq]; congr 1; ring, symQPochhammerNat_def] at hinv
  have hsuf : (∏ r ∈ Finset.Ico (r₀ + 1) m,
      (sq ^ r * sq ^ (-(r₀ : ℤ)) - (sq ^ r * sq ^ (-(r₀ : ℤ)))⁻¹)) =
      symQPochhammerNat sq sq (m - 1 - r₀) := by
    rw [symQPochhammerNat_def]
    refine Finset.prod_bij (fun r _ ↦ r - (r₀ + 1))
      (fun _ hr ↦ by rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega)
      (fun _ ha _ hb _ ↦ by rw [Finset.mem_Ico] at ha hb; omega)
      (fun s hs ↦ by rw [Finset.mem_range] at hs; exact ⟨r₀ + 1 + s, Finset.mem_Ico.mpr
        ⟨by omega, by omega⟩, by omega⟩) fun r hr ↦ by
        rw [Finset.mem_Ico] at hr
        rw [show sq ^ r * sq ^ (-(r₀ : ℤ)) = sq ^ (r - (r₀ + 1)) * sq by
          rw [← zpow_natCast sq r, ← zpow_add₀ hsq,
            show (r : ℤ) + -(r₀ : ℤ) = ((r - (r₀ + 1) : ℕ) : ℤ) + 1 by omega,
            zpow_add₀ hsq, zpow_natCast, zpow_one]]
  rw [hpre, hsuf]

private def symDenRed (sq : K) {n : ℕ} (su sv : Fin n → K) (a b : Fin n)
    (k : Fin n → ℕ) (r₀ : ℕ) : K :=
  (∏ i : Fin n, symQPochhammerNat sq sq (k i)) *
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
      if i = a ∧ j = b then symQPochhammerRed (sq ^ (-(k j : ℤ)) * (su i / su j)) sq (k i) r₀
      else symQPochhammerNat (sq ^ (-(k j : ℤ)) * (su i / su j)) sq (k i)) *
    (∏ c : Fin n, ∏ j : Fin n, symQPochhammerNat (su j / sv c) sq (k j))

private theorem symNumU_one_eq_mul_symDenRed (sq : K) {n : ℕ} (su sv : Fin n → K)
    {a b : Fin n} (hab : a ≠ b) (k : Fin n → ℕ) {r₀ : ℕ} (hr₀ : r₀ < k a) :
    symNumU sq 1 su sv k = (sq ^ r₀ * (sq ^ (-(k b : ℤ)) * (su a / su b)) -
      (sq ^ r₀ * (sq ^ (-(k b : ℤ)) * (su a / su b)))⁻¹) * symDenRed sq su sv a b k r₀ := by
  rw [symNumU_one_eq_den, symDenRed]
  set g1 : Fin n → Fin n → K := fun i j ↦
    symQPochhammerNat (sq ^ (-(k j : ℤ)) * (su i / su j)) sq (k i)
  set g2 : Fin n → Fin n → K := fun i j ↦
    if i = a ∧ j = b then symQPochhammerRed (sq ^ (-(k j : ℤ)) * (su i / su j)) sq (k i) r₀
    else g1 i j
  have hmid : (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, g1 i j) =
      (sq ^ r₀ * (sq ^ (-(k b : ℤ)) * (su a / su b)) -
        (sq ^ r₀ * (sq ^ (-(k b : ℤ)) * (su a / su b)))⁻¹) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, g2 i j := by
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    have hmain : g1 a b = (sq ^ r₀ * (sq ^ (-(k b : ℤ)) * (su a / su b)) -
        (sq ^ r₀ * (sq ^ (-(k b : ℤ)) * (su a / su b)))⁻¹) * g2 a b := by
      simp only [g1, g2, true_and, ↓reduceIte, symQPochhammerNat_def, symQPochhammerRed]
      exact (Finset.mul_prod_erase (Finset.range (k a)) _ (Finset.mem_range.mpr hr₀)).symm
    have hrest_j : ∏ j ∈ (Finset.univ.erase a).erase b, g1 a j =
        ∏ j ∈ (Finset.univ.erase a).erase b, g2 a j :=
      Finset.prod_congr rfl fun j hj ↦ by simp [g2, Finset.ne_of_mem_erase hj]
    have hrest_i : ∏ i ∈ Finset.univ.erase a, ∏ j ∈ Finset.univ.erase i, g1 i j =
        ∏ i ∈ Finset.univ.erase a, ∏ j ∈ Finset.univ.erase i, g2 i j :=
      Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun j _ ↦ by
        simp [g2, Finset.ne_of_mem_erase hi]
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ ∏ j ∈ Finset.univ.erase i, g1 i j)
        (Finset.mem_univ a),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ ∏ j ∈ Finset.univ.erase i, g2 i j)
        (Finset.mem_univ a), ← Finset.mul_prod_erase (Finset.univ.erase a) (g1 a) hb,
      ← Finset.mul_prod_erase (Finset.univ.erase a) (g2 a) hb, hmain, hrest_j, hrest_i]; ring
  rw [hmid]; ring

private theorem symDenRed_eq_swapShift {sq : K} (hsq : sq ≠ 0) {n M : ℕ}
    (su sv : Fin n → K) {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂) {p : ℤ} {k : Fin n → ℕ}
    (hk : k ∈ groupI n M i₁ i₂ p) (hsu₂ : su i₂ ≠ 0) (hu : su i₁ = sq ^ p * su i₂) :
    symDenRed sq su sv i₁ i₂ k ((k i₂ : ℤ) - p).toNat =
      symDenRed sq su sv i₂ i₁ (swapShift i₁ i₂ p k) (k i₂) := by
  set k' := swapShift i₁ i₂ p k; set r₀ := ((k i₂ : ℤ) - p).toNat; set r₁ := k i₂
  rw [symDenRed, symDenRed,
    show (∏ i : Fin n, symQPochhammerNat sq sq (k i)) =
      ∏ i : Fin n, symQPochhammerNat (sq * 1) sq (k i) by simp,
    show (∏ i : Fin n, symQPochhammerNat sq sq (k' i)) =
      ∏ i : Fin n, symQPochhammerNat (sq * 1) sq (k' i) by simp,
    show (∏ c : Fin n, ∏ j : Fin n, symQPochhammerNat (su j / sv c) sq (k j)) =
      ∏ c : Fin n, ∏ j : Fin n, symQPochhammerNat (1 * (su j / sv c)) sq (k j) by simp,
    show (∏ c : Fin n, ∏ j : Fin n, symQPochhammerNat (su j / sv c) sq (k' j)) =
      ∏ c : Fin n, ∏ j : Fin n, symQPochhammerNat (1 * (su j / sv c)) sq (k' j) by simp]
  refine symProd_pair_eq (st := 1) hsq su sv hi hk hu _ _
    (fun i j h12 _ ↦ by simp only [h12, ↓reduceIte, inv_one, one_mul])
    (fun i j _ h21 ↦ by dsimp only [k']; simp only [h21, ↓reduceIte, inv_one, one_mul]) ?_
  have hne1 : ¬ (i₂ = i₁ ∧ i₁ = i₂) := fun h ↦ hi h.1.symm
  have hne2 : ¬ (i₁ = i₂ ∧ i₂ = i₁) := fun h ↦ hi h.1
  simp only [mul_one, and_true, hne1, hne2, ↓reduceIte]
  rw [mem_groupI] at hk; rcases hk with ⟨_, hlo, hhi⟩
  have hr₀_lt : r₀ < k i₁ := by dsimp [r₀]; omega
  have hk'1 : k' i₁ = r₀ := swapShift_apply_left hi p k
  have hk'2 : k' i₂ = ((k i₁ : ℤ) + p).toNat := swapShift_apply_right i₁ i₂ p k
  have hr₁_lt : r₁ < k' i₂ := by dsimp [r₁]; rw [hk'2]; omega
  have hr12 : su i₁ / su i₂ = sq ^ p := by rw [hu, mul_div_cancel_right₀ _ hsu₂]
  have hr21 : su i₂ / su i₁ = sq ^ (-p) := by
    rw [hu, div_mul_eq_div_div_swap, div_self hsu₂, one_div, zpow_neg]
  rw [show sq ^ (-(k i₂ : ℤ)) * (su i₁ / su i₂) = sq ^ (-(r₀ : ℤ)) by
      rw [hr12, ← zpow_add₀ hsq]; congr 1; dsimp [r₀]; omega,
    show sq ^ (-(k i₁ : ℤ)) * (su i₂ / su i₁) = sq ^ (-((k' i₂ : ℤ))) by
      rw [hr21, ← zpow_add₀ hsq]; congr 1; rw [hk'2]; omega,
    show sq ^ (-(k' i₂ : ℤ)) * (su i₁ / su i₂) = sq ^ (-(k i₁ : ℤ)) by
      rw [hr12, ← zpow_add₀ hsq]; congr 1; rw [hk'2]; omega,
    show sq ^ (-(k' i₁ : ℤ)) * (su i₂ / su i₁) = sq ^ (-(r₁ : ℤ)) by
      rw [hr21, ← zpow_add₀ hsq]; congr 1; dsimp [r₁]; rw [hk'1]; omega,
    symQPochhammerRed_neg_nat hsq hr₀_lt, symQPochhammerRed_neg_nat hsq hr₁_lt, hk'1,
    symQPochhammerNat_neg_zpow hsq (le_of_lt hr₁_lt),
    symQPochhammerNat_neg_zpow hsq (le_of_lt hr₀_lt)]
  set d := k i₁ - 1 - r₀
  dsimp only [k'] at hk'1 hk'2
  have hadd1 : symQPochhammerNat sq sq (k i₁) =
      symQPochhammerNat sq sq (d + 1) * symQPochhammerNat (sq ^ (d + 2)) sq r₀ := by
    rw [show k i₁ = (d + 1) + r₀ by dsimp [d, r₀]; omega, symQPochhammerNat_add,
      show sq ^ (d + 1) * sq = sq ^ (d + 2) by ring]
  have hadd2 : symQPochhammerNat sq sq (swapShift i₁ i₂ p k i₂) =
      symQPochhammerNat sq sq (d + 1) * symQPochhammerNat (sq ^ (d + 2)) sq r₁ := by
    rw [show swapShift i₁ i₂ p k i₂ = (d + 1) + r₁ by dsimp [d, r₀, r₁]; rw [hk'2]; omega,
      symQPochhammerNat_add, show sq ^ (d + 1) * sq = sq ^ (d + 2) by ring]
  rw [show k' i₂ - 1 - r₁ = d by dsimp [d, r₀, r₁, k']; rw [hk'2]; omega,
    show k' i₂ - r₁ + 1 = d + 2 by dsimp [d, r₀, r₁, k']; rw [hk'2]; omega,
    show k i₁ - r₀ + 1 = d + 2 by dsimp [d, r₀]; omega, hadd1, hadd2, hk'1]; ring

end FieldAlgebra

/-! ### Complex analyticity and Lemma 1 -/

section ComplexResidues

private theorem sq_zpow_sq {K : Type*} [Field K] (x : K) (m : ℤ) : (x ^ m) ^ 2 = (x ^ 2) ^ m := by
  rw [← zpow_natCast (x ^ m) 2, ← zpow_mul, mul_comm m _, zpow_mul, zpow_natCast]

private theorem complex_exists_sq (w : ℂ) : ∃ s : ℂ, s ^ 2 = w := by
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw]⟩
  · refine ⟨Complex.exp (Complex.log w / 2), ?_⟩
    rw [← Complex.exp_nat_mul]; simp only [Nat.cast_ofNat]
    rw [show (2 : ℂ) * (Complex.log w / 2) = Complex.log w by ring, Complex.exp_log hw]

private theorem exists_local_sqrt {w₀ : ℂ} (hw₀ : w₀ ≠ 0) :
    ∃ w : ℂ → ℂ, w (w₀ ^ 2) = w₀ ∧ AnalyticAt ℂ w (w₀ ^ 2) ∧
      ∀ z : ℂ, z ≠ 0 → w z ^ 2 = z ∧ w z ≠ 0 := by
  set z₀ := w₀ ^ 2; have hz₀ : z₀ ≠ 0 := pow_ne_zero 2 hw₀
  refine ⟨fun z ↦ w₀ * Complex.exp (Complex.log (z / z₀) / 2), by simp [div_self hz₀], ?_, ?_⟩
  · have hdiv : AnalyticAt ℂ (fun z ↦ z / z₀) z₀ := by
      simp_rw [div_eq_mul_inv]; exact analyticAt_id.mul analyticAt_const
    have hlog : AnalyticAt ℂ Complex.log ((fun z ↦ z / z₀) z₀) := by
      dsimp only; rw [div_self hz₀]
      exact DifferentiableOn.analyticAt
        (fun _ hx ↦ (Complex.differentiableAt_log hx).differentiableWithinAt)
        (Complex.isOpen_slitPlane.mem_nhds (Or.inl zero_lt_one))
    have hhalf : AnalyticAt ℂ (fun z ↦ Complex.log (z / z₀) / 2) z₀ := by
      simp_rw [div_eq_mul_inv]
      exact (AnalyticAt.comp (f := fun z ↦ z / z₀) hlog hdiv).mul analyticAt_const
    exact analyticAt_const.mul (AnalyticAt.comp (f := fun z ↦ Complex.log (z / z₀) / 2)
      (Complex.differentiable_exp.differentiableOn.analyticAt Filter.univ_mem) hhalf)
  · intro z hznz
    refine ⟨?_, mul_ne_zero hw₀ (Complex.exp_ne_zero _)⟩
    rw [mul_pow, ← Complex.exp_nat_mul]; simp only [Nat.cast_ofNat]
    rw [show (2 : ℂ) * (Complex.log (z / z₀) / 2) = Complex.log (z / z₀) by ring,
      Complex.exp_log (div_ne_zero hznz hz₀), mul_div_cancel₀ _ hz₀]

private theorem analyticAt_symQPochhammer_finset {s : Finset ℕ} {a : ℂ → ℂ} {sq : ℂ} {w₀ : ℂ}
    (hsq : sq ≠ 0) (ha : AnalyticAt ℂ a w₀) (ha0 : a w₀ ≠ 0) :
    AnalyticAt ℂ (fun w ↦ ∏ r ∈ s, (sq ^ r * a w - (sq ^ r * a w)⁻¹)) w₀ :=
  Finset.analyticAt_fun_prod s fun r _ ↦
    (analyticAt_const.mul ha).sub
      ((analyticAt_const.mul ha).inv (mul_ne_zero (pow_ne_zero r hsq) ha0))

private theorem analyticAt_symProd3 {sq st : ℂ} (hsq : sq ≠ 0) (hst : st ≠ 0) {n : ℕ}
    {su sv : Fin n → ℂ} (hsu : ∀ i, su i ≠ 0) (hsv : ∀ c, sv c ≠ 0) (i₁ : Fin n) (k : Fin n → ℕ)
    (S : Fin n → Fin n → Finset ℕ) :
    AnalyticAt ℂ (fun w ↦ (∏ i : Fin n, symQPochhammerNat (sq * st) sq (k i)) *
      (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ∏ r ∈ S i j,
        (sq ^ r * (st⁻¹ * sq ^ (-(k j : ℤ)) *
            (Function.update su i₁ w i / Function.update su i₁ w j)) -
          (sq ^ r * (st⁻¹ * sq ^ (-(k j : ℤ)) *
            (Function.update su i₁ w i / Function.update su i₁ w j)))⁻¹)) *
      (∏ c : Fin n, ∏ j : Fin n,
        symQPochhammerNat (st * (Function.update su i₁ w j / sv c)) sq (k j))) (su i₁) := by
  refine (analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦
    Finset.analyticAt_fun_prod (Finset.univ.erase i) fun j _ ↦
      analyticAt_symQPochhammer_finset hsq (analyticAt_const.mul (by
        by_cases hi : i = i₁ <;> by_cases hj : j = i₁
        · simp only [hi, hj, Function.update_self]; exact analyticAt_id.div analyticAt_id (hsu i₁)
        · simp only [hi, Function.update_self, Function.update_of_ne hj, div_eq_mul_inv]
          exact analyticAt_id.mul analyticAt_const
        · simp only [hj, Function.update_self, Function.update_of_ne hi]
          exact analyticAt_const.div analyticAt_id (hsu i₁)
        · simp only [Function.update_of_ne hi, Function.update_of_ne hj]; exact analyticAt_const))
        (by simp only [Pi.mul_apply, Function.update_eq_self]
            exact mul_ne_zero (mul_ne_zero (inv_ne_zero hst) (zpow_ne_zero _ hsq))
              (div_ne_zero (hsu i) (hsu j))))).mul
    (Finset.analyticAt_fun_prod Finset.univ fun c _ ↦
      Finset.analyticAt_fun_prod Finset.univ fun j _ ↦ by
        simp_rw [symQPochhammerNat_def]
        refine analyticAt_symQPochhammer_finset hsq ?_ (by
          rw [Function.update_eq_self]; exact mul_ne_zero hst (div_ne_zero (hsu j) (hsv c)))
        by_cases hj : j = i₁
        · simp only [hj, Function.update_self, div_eq_mul_inv]
          exact analyticAt_const.mul (analyticAt_id.mul analyticAt_const)
        · simp only [Function.update_of_ne hj]; exact analyticAt_const)
private theorem analyticAt_symNumU_update {sq st : ℂ} (hsq : sq ≠ 0) (hst : st ≠ 0) {n : ℕ}
    {su sv : Fin n → ℂ} (hsu : ∀ i, su i ≠ 0) (hsv : ∀ a, sv a ≠ 0) (i₁ : Fin n) (k : Fin n → ℕ) :
    AnalyticAt ℂ (fun w ↦ symNumU sq st (Function.update su i₁ w) sv k) (su i₁) := by
  simpa only [symNumU_def, symQPochhammerNat_def] using
    analyticAt_symProd3 hsq hst hsu hsv i₁ k (fun i _ ↦ Finset.range (k i))
private theorem analyticAt_symDenRed_update {sq : ℂ} (hsq : sq ≠ 0) {n : ℕ}
    {su sv : Fin n → ℂ} (hsu : ∀ i, su i ≠ 0) (hsv : ∀ c, sv c ≠ 0) (i₁ a b : Fin n)
    (k : Fin n → ℕ) (r₀ : ℕ) :
    AnalyticAt ℂ (fun w ↦ symDenRed sq (Function.update su i₁ w) sv a b k r₀) (su i₁) := by
  refine (analyticAt_symProd3 hsq one_ne_zero hsu hsv i₁ k (fun i j ↦
    if i = a ∧ j = b then (Finset.range (k i)).erase r₀ else Finset.range (k i))).congr
      (Filter.Eventually.of_forall fun w ↦ ?_)
  simp only [symDenRed, mul_one, inv_one, one_mul]
  refine congrArg (· * _) (congrArg (_ * ·) (Finset.prod_congr rfl fun i _ ↦
    Finset.prod_congr rfl fun j _ ↦ ?_))
  by_cases hij : i = a ∧ j = b <;> simp [hij, symQPochhammerRed, symQPochhammerNat_def]

private theorem q_zpow_div_eq_one {q a b : ℂ} (hq0 : q ≠ 0) (hb : b ≠ 0) {kj r : ℕ}
    (h : q ^ (-(kj : ℤ)) * (a / b) * q ^ r = 1) : a = q ^ ((kj : ℤ) - (r : ℤ)) * b := by
  have h3 : q ^ (-(kj : ℤ)) * q ^ r * a = b := by
    simpa [one_mul] using (div_eq_iff hb).mp (show q ^ (-(kj : ℤ)) * q ^ r * a / b = 1 by
      rw [← h]; ring)
  have ha : a = (q ^ r)⁻¹ * (q ^ (-(kj : ℤ)))⁻¹ * b := by
    rw [← h3]; field_simp [pow_ne_zero r hq0, zpow_ne_zero (-(kj : ℤ)) hq0]
  rw [ha, ← zpow_natCast q r, ← zpow_neg, ← zpow_neg, neg_neg, ← zpow_add₀ hq0, neg_add_eq_sub]

private theorem sym_sub_inv_ne_zero {x : ℂ} (hx0 : x ≠ 0) (hx : x ^ 2 ≠ 1) : x - x⁻¹ ≠ 0 :=
  fun h ↦ hx (by have := sub_eq_zero.mp h; field_simp [hx0] at this; exact this)

private theorem qPochhammer_uv_ne_zero {q : ℂ} (hq0 : q ≠ 0) {n : ℕ} {u v : Fin n → ℂ}
    {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂) (p : ℤ) (hv0 : ∀ a, v a ≠ 0)
    (huv : ∀ j, j ≠ i₁ → ∀ a, ∀ m : ℤ, u j ≠ q ^ m * v a) (a j : Fin n) (m : ℕ) :
    TauCeti.qPochhammer (Function.update u i₁ (q ^ p * u i₂) j / v a) q m ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]; intro r _ heq
  have hsol := q_zpow_div_eq_one hq0 (hv0 a) (by simpa using heq : q ^ (-(0 : ℕ) : ℤ) *
    (Function.update u i₁ (q ^ p * u i₂) j / v a) * q ^ r = 1)
  by_cases hj : j = i₁
  · subst hj; simp only [Function.update_self, Nat.cast_zero, zero_sub] at hsol
    exact huv i₂ hi.symm a (-(p + (r : ℤ))) (by
      have h1 : u i₂ = (q ^ p)⁻¹ * (q ^ (-(r : ℤ)) * v a) := by
        rw [← hsol]; field_simp [zpow_ne_zero p hq0]
      rwa [← zpow_neg, ← mul_assoc, ← zpow_add₀ hq0,
        show -p + -(r : ℤ) = -(p + (r : ℤ)) by ring] at h1)
  · simp only [Function.update_of_ne hj, Nat.cast_zero, zero_sub] at hsol
    exact huv j hj a (-(r : ℤ)) hsol

private theorem symDen_prod_ne_zero {sq : ℂ} (hsq : sq ≠ 0)
    (hq : ∀ m : ℤ, m ≠ 0 → (sq ^ 2) ^ m ≠ 1) {n : ℕ} {u v su sv : Fin n → ℂ} {i₁ i₂ : Fin n}
    (hi : i₁ ≠ i₂) (p : ℤ) (hu0 : ∀ j, j ≠ i₁ → u j ≠ 0) (hv0 : ∀ a, v a ≠ 0)
    (huu : ∀ i, i ≠ i₁ → ∀ j, j ≠ i₁ → i ≠ j → ∀ m : ℤ, u i ≠ (sq ^ 2) ^ m * u j)
    (huv : ∀ j, j ≠ i₁ → ∀ a, ∀ m : ℤ, u j ≠ (sq ^ 2) ^ m * v a)
    (hsu2 : ∀ j, su j ^ 2 = Function.update u i₁ ((sq ^ 2) ^ p * u i₂) j)
    (hsv2 : ∀ a, sv a ^ 2 = v a) (hsu : ∀ j, su j ≠ 0) (hsv : ∀ a, sv a ≠ 0)
    (k : Fin n → ℕ) (f : Fin n → Fin n → ℂ) (hf12 : f i₁ i₂ ≠ 0) (hf21 : f i₂ i₁ ≠ 0)
    (hf_rest : ∀ i j, i ≠ j → ¬ (i = i₁ ∧ j = i₂) → ¬ (i = i₂ ∧ j = i₁) →
      f i j = symQPochhammerNat (sq ^ (-(k j : ℤ)) * (su i / su j)) sq (k i)) :
    (∏ i : Fin n, symQPochhammerNat sq sq (k i)) *
      (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, f i j) *
      (∏ c : Fin n, ∏ j : Fin n, symQPochhammerNat (su j / sv c) sq (k j)) ≠ 0 := by
  have hq0 : sq ^ 2 ≠ 0 := pow_ne_zero 2 hsq
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun r _ ↦
      sym_sub_inv_ne_zero (mul_ne_zero (pow_ne_zero r hsq) hsq) ?_
    rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul, ← pow_succ, ← zpow_natCast]
    exact hq ((r + 1 : ℕ) : ℤ) (by omega)
  · refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    by_cases h12 : i = i₁ ∧ j = i₂
    · rcases h12 with ⟨rfl, rfl⟩; exact hf12
    · by_cases h21 : i = i₂ ∧ j = i₁
      · rcases h21 with ⟨rfl, rfl⟩; exact hf21
      · rw [hf_rest i j hij h12 h21, symQPochhammerNat_def]
        refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ sym_sub_inv_ne_zero
          (mul_ne_zero (pow_ne_zero r hsq) (mul_ne_zero (zpow_ne_zero _ hsq)
            (div_ne_zero (hsu i) (hsu j)))) ?_
        rw [mul_pow, mul_pow, div_pow, sq_zpow_sq, hsu2 i, hsu2 j, ← pow_mul, mul_comm r 2,
          pow_mul, mul_comm ((sq ^ 2) ^ r)]
        intro heq; set u' := Function.update u i₁ ((sq ^ 2) ^ p * u i₂)
        have hu'0 : ∀ l : Fin n, u' l ≠ 0 := fun l ↦ by
          by_cases hl : l = i₁
          · subst hl; simp only [u', Function.update_self]
            exact mul_ne_zero (zpow_ne_zero p hq0) (hu0 i₂ hi.symm)
          · simp only [u', Function.update_of_ne hl]; exact hu0 l hl
        have hsol := q_zpow_div_eq_one hq0 (hu'0 j) heq
        by_cases hi1 : i = i₁
        · have hj1 : j ≠ i₁ := fun h ↦ hij (hi1.trans h.symm)
          have hj2 : j ≠ i₂ := fun h ↦ h12 ⟨hi1, h⟩
          simp only [u', hi1, Function.update_self, Function.update_of_ne hj1] at hsol
          exact huu i₂ hi.symm j hj1 hj2.symm ((k j : ℤ) - (r : ℤ) - p) (by
            have h1 : u i₂ = ((sq ^ 2) ^ p)⁻¹ * ((sq ^ 2) ^ ((k j : ℤ) - (r : ℤ)) * u j) := by
              rw [← hsol]; field_simp [zpow_ne_zero p hq0]
            rwa [← zpow_neg, ← mul_assoc, ← zpow_add₀ hq0,
              show -p + ((k j : ℤ) - (r : ℤ)) = (k j : ℤ) - (r : ℤ) - p by ring] at h1)
        · by_cases hj1 : j = i₁
          · have hi2 : i ≠ i₂ := fun h ↦ h21 ⟨h, hj1⟩
            simp only [u', hj1, Function.update_self, Function.update_of_ne hi1] at hsol
            exact huu i hi1 i₂ hi.symm hi2 ((k j : ℤ) - (r : ℤ) + p) (by
              rw [hj1, hsol, ← mul_assoc, ← zpow_add₀ hq0])
          · simp only [u', Function.update_of_ne hi1, Function.update_of_ne hj1] at hsol
            exact huu i hi1 j hj1 hij ((k j : ℤ) - (r : ℤ)) hsol
  · refine Finset.prod_ne_zero_iff.mpr fun c _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    rw [symQPochhammerNat_def]
    refine Finset.prod_ne_zero_iff.mpr fun r hr ↦ sym_sub_inv_ne_zero
      (mul_ne_zero (pow_ne_zero r hsq) (div_ne_zero (hsu j) (hsv c))) ?_
    rw [mul_pow, div_pow, hsu2 j, hsv2 c, ← pow_mul, mul_comm r 2, pow_mul,
      mul_comm ((sq ^ 2) ^ r)]
    exact (TauCeti.qPochhammer_ne_zero_iff.mp
      (qPochhammer_uv_ne_zero hq0 hi p hv0 huv c j (k j))) r (Finset.mem_range.mp hr)

private theorem exists_diag_sq_roots {q t : ℂ} {n : ℕ} {u v : Fin n → ℂ} {i₁ i₂ : Fin n}
    (hi : i₁ ≠ i₂) (p : ℤ) (hq0 : q ≠ 0) (ht0 : t ≠ 0)
    (hu0 : ∀ j, j ≠ i₁ → u j ≠ 0) (hv0 : ∀ a, v a ≠ 0) :
    ∃ (sq st : ℂ) (su sv : Fin n → ℂ), sq ^ 2 = q ∧ st ^ 2 = t ∧ sq ≠ 0 ∧ st ≠ 0 ∧
      (∀ j, su j ^ 2 = Function.update u i₁ (q ^ p * u i₂) j) ∧ (∀ a, sv a ^ 2 = v a) ∧
      (∀ j, su j ≠ 0) ∧ (∀ a, sv a ≠ 0) ∧ su i₁ = sq ^ p * su i₂ := by
  obtain ⟨sq, hsq2⟩ := complex_exists_sq q; obtain ⟨st, hst2⟩ := complex_exists_sq t
  have hsq : sq ≠ 0 := fun h ↦ by simp [h] at hsq2; exact hq0 hsq2.symm
  have hst : st ≠ 0 := fun h ↦ by simp [h] at hst2; exact ht0 hst2.symm
  let su : Fin n → ℂ := fun j ↦
    if j = i₁ then sq ^ p * (complex_exists_sq (u i₂)).choose else (complex_exists_sq (u j)).choose
  let sv : Fin n → ℂ := fun a ↦ (complex_exists_sq (v a)).choose
  have hsu2 : ∀ j, su j ^ 2 = Function.update u i₁ (q ^ p * u i₂) j := fun j ↦ by
    by_cases hj : j = i₁
    · subst hj; simp only [su, ↓reduceIte, Function.update_self]
      rw [mul_pow, sq_zpow_sq, hsq2, (complex_exists_sq (u i₂)).choose_spec]
    · simp only [su, hj, ↓reduceIte, Function.update_of_ne hj]
      exact (complex_exists_sq (u j)).choose_spec
  have hsu_ne : ∀ j, su j ≠ 0 := fun j hj0 ↦ by
    have hsqz := congrArg (· ^ 2) hj0; rw [zero_pow (by norm_num), hsu2 j] at hsqz
    by_cases hj : j = i₁
    · subst hj; simp only [Function.update_self] at hsqz
      exact (mul_ne_zero (zpow_ne_zero p hq0) (hu0 i₂ hi.symm)) hsqz
    · simp only [Function.update_of_ne hj] at hsqz; exact (hu0 j hj) hsqz
  exact ⟨sq, st, su, sv, hsq2, hst2, hsq, hst, hsu2, fun a ↦ (complex_exists_sq (v a)).choose_spec,
    hsu_ne, fun a ha0 ↦ hv0 a (by
      have hsqz := congrArg (· ^ 2) ha0; rw [zero_pow (by norm_num)] at hsqz
      simpa [sv, (complex_exists_sq (v a)).choose_spec] using hsqz),
    by simp only [su, ↓reduceIte, hi.symm]⟩

private theorem sym_pole_of_red {sq st : ℂ} {n M : ℕ} {u v su sv : Fin n → ℂ} {i₁ a b : Fin n}
    {w : ℂ → ℂ} {z₀ sgn : ℂ} {k : Fin n → ℕ} {r₀ : ℕ} (hsq : sq ≠ 0) (hst : st ≠ 0)
    (hsu : ∀ j, su j ≠ 0) (hsv : ∀ c, sv c ≠ 0) (hab : a ≠ b) (hw0 : w z₀ = su i₁)
    (hw₀2 : su i₁ ^ 2 = z₀) (hwan : AnalyticAt ℂ w z₀)
    (hwsq : ∀ z, z ≠ 0 → w z ^ 2 = z ∧ w z ≠ 0)
    (hbridge : ∀ z, z ≠ 0 → trigTermLHS (sq ^ 2) (st ^ 2) (Function.update u i₁ z) v k =
      st ^ (2 * (M : ℤ)) * symTermU sq st (Function.update su i₁ (w z)) sv k)
    (hr₀ : r₀ < k a) (hden_ne : symDenRed sq su sv a b k r₀ ≠ 0) (hsgn : sgn = 1 ∨ sgn = -1)
    (hlin : ∀ z, z ≠ 0 → sq ^ r₀ * (sq ^ (-(k b : ℤ)) *
      (Function.update su i₁ (w z) a / Function.update su i₁ (w z) b)) -
      (sq ^ r₀ * (sq ^ (-(k b : ℤ)) *
        (Function.update su i₁ (w z) a / Function.update su i₁ (w z) b)))⁻¹ =
      sgn * ((z - z₀) / (w z * su i₁))) :
    MeromorphicAt (fun z ↦ trigTermLHS (sq ^ 2) (st ^ 2) (Function.update u i₁ z) v k) z₀ ∧
      (-1 : WithTop ℤ) ≤ meromorphicOrderAt
        (fun z ↦ trigTermLHS (sq ^ 2) (st ^ 2) (Function.update u i₁ z) v k) z₀ ∧
      TauCeti.Contour.residue (fun z ↦ trigTermLHS (sq ^ 2) (st ^ 2) (Function.update u i₁ z) v k)
        z₀ = sgn * (st ^ (2 * (M : ℤ)) * z₀ *
          (symNumU sq st su sv k / symDenRed sq su sv a b k r₀)) := by
  have hz₀ : z₀ ≠ 0 := hw₀2 ▸ pow_ne_zero 2 (hsu i₁)
  let G : ℂ → ℂ := fun z ↦ sgn * (st ^ (2 * (M : ℤ)) * (w z * su i₁) *
    (symNumU sq st (Function.update su i₁ (w z)) sv k /
      symDenRed sq (Function.update su i₁ (w z)) sv a b k r₀))
  have hG : AnalyticAt ℂ G z₀ := analyticAt_const.mul
    ((analyticAt_const.mul (hwan.mul analyticAt_const)).mul
      ((AnalyticAt.comp (g := fun x ↦ symNumU sq st (Function.update su i₁ x) sv k)
          (hw0.symm ▸ analyticAt_symNumU_update hsq hst hsu hsv i₁ k) hwan).div
        (AnalyticAt.comp (g := fun x ↦ symDenRed sq (Function.update su i₁ x) sv a b k r₀)
          (hw0.symm ▸ analyticAt_symDenRed_update hsq hsu hsv i₁ a b k r₀) hwan)
        (by rw [hw0, Function.update_eq_self]; exact hden_ne)))
  have hfeq : (fun z ↦ trigTermLHS (sq ^ 2) (st ^ 2) (Function.update u i₁ z) v k)
      =ᶠ[nhdsWithin z₀ {z₀}ᶜ] fun z ↦ G z / (z - z₀) := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz₀), self_mem_nhdsWithin]
      with z hznz hz_ne
    rw [hbridge z hznz, symTermU_def,
      symNumU_one_eq_mul_symDenRed sq (Function.update su i₁ (w z)) sv hab k hr₀, hlin z hznz]
    have hwz := (hwsq z hznz).2; have hsub := sub_ne_zero.mpr hz_ne; have hd1 := hsu i₁
    dsimp only [G]; rcases hsgn with rfl | rfl <;> field_simp [hwz, hd1, hsub]
  have hmero : MeromorphicAt (fun z ↦ trigTermLHS (sq ^ 2) (st ^ 2) (Function.update u i₁ z) v k)
      z₀ :=
    (hG.meromorphicAt.div (analyticAt_id.sub analyticAt_const).meromorphicAt).congr hfeq.symm
  have htend : Filter.Tendsto (fun z ↦ (z - z₀) * trigTermLHS (sq ^ 2) (st ^ 2)
      (Function.update u i₁ z) v k) (nhdsWithin z₀ {z₀}ᶜ) (nhds (G z₀)) := by
    refine (hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hfeq, self_mem_nhdsWithin] with z hz hne
    rw [hz, mul_div_cancel₀ _ (sub_ne_zero.mpr hne)]
  exact ⟨hmero, TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul htend, by
    rw [TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero htend]
    dsimp only [G]; rw [hw0, Function.update_eq_self, ← pow_two, hw₀2]⟩

private theorem meromorphicOrderAt_sum_ge {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z₀ : ℂ}
    {m : ℤ} (hm : ∀ i ∈ s, MeromorphicAt (f i) z₀ ∧ (m : WithTop ℤ) ≤ meromorphicOrderAt (f i) z₀) :
    MeromorphicAt (∑ i ∈ s, f i) z₀ ∧ (m : WithTop ℤ) ≤ meromorphicOrderAt (∑ i ∈ s, f i) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨analyticAt_const.meromorphicAt, by simp⟩
  | insert a s ha ih =>
    have hmem := hm a (Finset.mem_insert_self a s)
    have hrest := ih fun i hi ↦ hm i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha]
    exact ⟨hmem.1.add hrest.1,
      le_trans (le_min hmem.2 hrest.2) (meromorphicOrderAt_add hmem.1 hrest.1)⟩

private theorem nonneg_meromorphicOrderAt_of_neg_one_le_of_residue_zero {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : MeromorphicAt f z₀) (hord : (-1 : WithTop ℤ) ≤ meromorphicOrderAt f z₀)
    (hres : TauCeti.Contour.residue f z₀ = 0) : 0 ≤ meromorphicOrderAt f z₀ := by
  rcases eq_or_ne (meromorphicOrderAt f z₀) ⊤ with htop | htop
  · rw [htop]; exact le_top
  · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp htop
    have hm1 : -1 ≤ m := by rw [← WithTop.coe_le_coe, hm]; exact hord
    rcases eq_or_lt_of_le hm1 with rfl | hgt
    · have hres_eq :=
        TauCeti.Contour.residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one hm.symm
      rw [hres] at hres_eq; exact absurd hres_eq.symm (hf.meromorphicTrailingCoeffAt_ne_zero htop)
    · rw [← hm]; exact WithTop.coe_le_coe.mpr (by omega)

section DiagU

variable {q t : ℂ} {n M : ℕ} {u v : Fin n → ℂ} {i₁ i₂ : Fin n}
  (hi : i₁ ≠ i₂) (p : ℤ) (hq0 : q ≠ 0) (ht0 : t ≠ 0) (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1)
  (hu0 : ∀ j, j ≠ i₁ → u j ≠ 0) (hv0 : ∀ a, v a ≠ 0)
  (huu : ∀ i, i ≠ i₁ → ∀ j, j ≠ i₁ → i ≠ j → ∀ m : ℤ, u i ≠ q ^ m * u j)
  (huv : ∀ j, j ≠ i₁ → ∀ a, ∀ m : ℤ, u j ≠ q ^ m * v a)

include hi p hq hu0 hv0 huu huv

private theorem trigTermLHS_pole_summary {sq st : ℂ} {su sv : Fin n → ℂ}
    (hsq : sq ≠ 0) (hst : st ≠ 0) (hsq2 : sq ^ 2 = q) (hst2 : st ^ 2 = t)
    (hsu2 : ∀ j, su j ^ 2 = Function.update u i₁ (q ^ p * u i₂) j) (hsv2 : ∀ a, sv a ^ 2 = v a)
    (hsu : ∀ j, su j ≠ 0) (hsv : ∀ a, sv a ≠ 0) (hrel : su i₁ = sq ^ p * su i₂)
    {k : Fin n → ℕ} (hk_mem : k ∈ weakCompositions n M) :
    let z₀ := q ^ p * u i₂
    MeromorphicAt (fun z ↦ trigTermLHS q t (Function.update u i₁ z) v k) z₀ ∧
      (-1 : WithTop ℤ) ≤
        meromorphicOrderAt (fun z ↦ trigTermLHS q t (Function.update u i₁ z) v k) z₀ ∧
      (k ∈ groupI n M i₁ i₂ p →
        TauCeti.Contour.residue (fun z ↦ trigTermLHS q t (Function.update u i₁ z) v k) z₀ =
          st ^ (2 * (M : ℤ)) * z₀ *
            (symNumU sq st su sv k / symDenRed sq su sv i₁ i₂ k ((k i₂ : ℤ) - p).toNat)) ∧
      (k ∈ groupII n M i₁ i₂ p →
        TauCeti.Contour.residue (fun z ↦ trigTermLHS q t (Function.update u i₁ z) v k) z₀ =
          -(st ^ (2 * (M : ℤ)) * z₀ *
            (symNumU sq st su sv k / symDenRed sq su sv i₂ i₁ k ((k i₁ : ℤ) + p).toNat))) ∧
      (k ∉ groupI n M i₁ i₂ p ∪ groupII n M i₁ i₂ p →
        TauCeti.Contour.residue (fun z ↦ trigTermLHS q t (Function.update u i₁ z) v k) z₀ = 0) := by
  subst hsq2 hst2; set z₀ := (sq ^ 2) ^ p * u i₂
  have hw₀2 : su i₁ ^ 2 = z₀ := by simpa only [Function.update_self] using hsu2 i₁
  have hz₀ : z₀ ≠ 0 := mul_ne_zero (zpow_ne_zero p (pow_ne_zero 2 hsq)) (hu0 i₂ hi.symm)
  obtain ⟨w, hw0, hwan, hwsq⟩ := exists_local_sqrt (hsu i₁); rw [hw₀2] at hw0 hwan
  have hbridge : ∀ z : ℂ, z ≠ 0 → trigTermLHS (sq ^ 2) (st ^ 2) (Function.update u i₁ z) v k =
      st ^ (2 * (M : ℤ)) * symTermU sq st (Function.update su i₁ (w z)) sv k := fun z hznz ↦ by
    have hsu' : ∀ j, Function.update su i₁ (w z) j ≠ 0 := fun j ↦ by
      by_cases hj : j = i₁
      · simp only [hj, Function.update_self]; exact (hwsq z hznz).2
      · simp only [Function.update_of_ne hj]; exact hsu j
    have hb := symTermU_eq_mul_trigTermLHS hsq hst hsu' hsv hk_mem
    have hupd : (fun j ↦ Function.update su i₁ (w z) j ^ 2) = Function.update u i₁ z := by
      funext j; by_cases hj : j = i₁
      · simp only [hj, Function.update_self]; exact (hwsq z hznz).1
      · simp only [Function.update_of_ne hj]; simpa [hj] using hsu2 j
    rw [hupd, show (fun a ↦ sv a ^ 2) = v from funext hsv2] at hb
    rw [hb, ← mul_assoc, ← zpow_add₀ hst, show 2 * (M : ℤ) + -2 * (M : ℤ) = 0 by ring,
      zpow_zero, one_mul]
  have hq0 : sq ^ 2 ≠ 0 := pow_ne_zero 2 hsq
  have hpow_ne : ∀ (s : Finset ℕ) (m : ℤ), (∀ r ∈ s, (r : ℤ) + m ≠ 0) →
      (∏ r ∈ s, (sq ^ r * sq ^ m - (sq ^ r * sq ^ m)⁻¹)) ≠ 0 := fun s m hs ↦
    Finset.prod_ne_zero_iff.mpr fun r hr ↦ sym_sub_inv_ne_zero
      (mul_ne_zero (pow_ne_zero r hsq) (zpow_ne_zero m hsq)) (by
      rw [mul_pow, sq_zpow_sq, ← pow_mul, mul_comm r 2, pow_mul, ← zpow_natCast (sq ^ 2) r,
        ← zpow_add₀ hq0]; exact hq _ (hs r hr))
  have hrat1 : sq ^ (-(k i₂ : ℤ)) * (su i₁ / su i₂) = sq ^ (-(k i₂ : ℤ) + p) := by
    rw [hrel, mul_div_cancel_right₀ _ (hsu i₂), ← zpow_add₀ hsq]
  have hrat2 : sq ^ (-(k i₁ : ℤ)) * (su i₂ / su i₁) = sq ^ (-(k i₁ : ℤ) - p) := by
    rw [hrel, div_mul_eq_div_div_swap, div_self (hsu i₂), one_div, ← zpow_neg, ← zpow_add₀ hsq,
      sub_eq_add_neg]
  have hp1 : ∀ s : Finset ℕ, (∀ r ∈ s, (r : ℤ) - (k i₂ : ℤ) + p ≠ 0) →
      (∏ r ∈ s, (sq ^ r * (sq ^ (-(k i₂ : ℤ)) * (su i₁ / su i₂)) -
        (sq ^ r * (sq ^ (-(k i₂ : ℤ)) * (su i₁ / su i₂)))⁻¹)) ≠ 0 := fun s hs ↦ by
    rw [hrat1]; exact hpow_ne s _ fun r hr ↦ by have := hs r hr; omega
  have hp2 : ∀ s : Finset ℕ, (∀ r ∈ s, (r : ℤ) - (k i₁ : ℤ) - p ≠ 0) →
      (∏ r ∈ s, (sq ^ r * (sq ^ (-(k i₁ : ℤ)) * (su i₂ / su i₁)) -
        (sq ^ r * (sq ^ (-(k i₁ : ℤ)) * (su i₂ / su i₁)))⁻¹)) ≠ 0 := fun s hs ↦ by
    rw [hrat2]; exact hpow_ne s _ fun r hr ↦ by have := hs r hr; omega
  by_cases hkI : k ∈ groupI n M i₁ i₂ p
  · set r₀ := ((k i₂ : ℤ) - p).toNat; have hr₀ := (unique_zero_idx_of_mem_groupI hkI).mpr rfl
    have hk_notII := Finset.disjoint_left.mp (disjoint_groupI_groupII n M i₁ i₂ p) hkI
    have hden_ne : symDenRed sq su sv i₁ i₂ k r₀ ≠ 0 :=
      symDen_prod_ne_zero hsq hq hi p hu0 hv0 huu huv hsu2 hsv2 hsu hsv k _
        (by simp only [true_and, ↓reduceIte, symQPochhammerRed]
            exact hp1 _ fun r hr heq ↦ (Finset.mem_erase.mp hr).1
              ((unique_zero_idx_of_mem_groupI hkI).mp
                ⟨Finset.mem_range.mp (Finset.mem_erase.mp hr).2, heq⟩))
        (by simp only [hi.symm, false_and, ↓reduceIte, symQPochhammerNat_def]
            exact hp2 _ fun r hr ↦
              (not_mem_groupII_iff hk_mem).mp hk_notII r (Finset.mem_range.mp hr))
        (fun i j _ h12 _ ↦ by simp only [h12, ↓reduceIte])
    obtain ⟨hm, ho, hr⟩ := sym_pole_of_red hsq hst hsu hsv hi hw0 hw₀2 hwan hwsq hbridge hr₀.1
      hden_ne (Or.inl rfl) fun z hznz ↦ by
        simp only [Function.update_self, Function.update_of_ne hi.symm]
        rw [show sq ^ r₀ * (sq ^ (-(k i₂ : ℤ)) * (w z / su i₂)) = w z / su i₁ by
          rw [hrel, ← mul_assoc, ← zpow_natCast sq r₀, ← zpow_add₀ hsq,
            show (r₀ : ℤ) + -(k i₂ : ℤ) = -p by omega, zpow_neg]
          field_simp [zpow_ne_zero p hsq, hsu i₂], one_mul]
        have hwz := (hwsq z hznz).2; have hws := (hwsq z hznz).1
        field_simp [hwz, hsu i₁]; rw [hws, hw₀2]
    exact ⟨hm, ho, fun _ ↦ by simpa using hr, fun hII ↦ absurd hII hk_notII,
      fun hnot ↦ absurd (Finset.mem_union_left _ hkI) hnot⟩
  · by_cases hkII : k ∈ groupII n M i₁ i₂ p
    · set r₁ := ((k i₁ : ℤ) + p).toNat; have hr₁ := (unique_zero_idx_of_mem_groupII hkII).mpr rfl
      have hden_ne : symDenRed sq su sv i₂ i₁ k r₁ ≠ 0 :=
        symDen_prod_ne_zero hsq hq hi p hu0 hv0 huu huv hsu2 hsv2 hsu hsv k _
          (by simp only [hi, false_and, ↓reduceIte, symQPochhammerNat_def]
              exact hp1 _ fun r hr ↦ (not_mem_groupI_iff hk_mem).mp hkI r (Finset.mem_range.mp hr))
          (by simp only [true_and, ↓reduceIte, symQPochhammerRed]
              exact hp2 _ fun r hr heq ↦ (Finset.mem_erase.mp hr).1
                ((unique_zero_idx_of_mem_groupII hkII).mp
                  ⟨Finset.mem_range.mp (Finset.mem_erase.mp hr).2, heq⟩))
          (fun i j _ _ h21 ↦ by simp only [h21, ↓reduceIte])
      obtain ⟨hm, ho, hr⟩ := sym_pole_of_red hsq hst hsu hsv hi.symm hw0 hw₀2 hwan hwsq hbridge
        hr₁.1 hden_ne (Or.inr rfl) fun z hznz ↦ by
          simp only [Function.update_self, Function.update_of_ne hi.symm]
          rw [show sq ^ r₁ * (sq ^ (-(k i₁ : ℤ)) * (su i₂ / w z)) = su i₁ / w z by
            rw [hrel, ← mul_assoc, ← zpow_natCast sq r₁, ← zpow_add₀ hsq,
              show (r₁ : ℤ) + -(k i₁ : ℤ) = p by omega]; field_simp [(hwsq z hznz).2]]
          have hwz := (hwsq z hznz).2; have hws := (hwsq z hznz).1
          field_simp [hwz, hsu i₁]; rw [hws, hw₀2]; ring
      exact ⟨hm, ho, fun hI ↦ absurd hI hkI, fun _ ↦ by simpa using hr,
        fun hnot ↦ absurd (Finset.mem_union_right _ hkII) hnot⟩
    · have hden_ne : symNumU sq 1 su sv k ≠ 0 := by
        rw [symNumU_one_eq_den]
        exact symDen_prod_ne_zero hsq hq hi p hu0 hv0 huu huv hsu2 hsv2 hsu hsv k _
          (hp1 _ fun r hr ↦ (not_mem_groupI_iff hk_mem).mp hkI r (Finset.mem_range.mp hr))
          (hp2 _ fun r hr ↦ (not_mem_groupII_iff hk_mem).mp hkII r (Finset.mem_range.mp hr))
          (fun _ _ _ _ _ ↦ rfl)
      have hG : AnalyticAt ℂ (fun z ↦
          st ^ (2 * (M : ℤ)) * symTermU sq st (Function.update su i₁ (w z)) sv k) z₀ :=
        analyticAt_const.mul
          ((AnalyticAt.comp (g := fun x ↦ symNumU sq st (Function.update su i₁ x) sv k)
              (hw0.symm ▸ analyticAt_symNumU_update hsq hst hsu hsv i₁ k) hwan).div
            (AnalyticAt.comp (g := fun x ↦ symNumU sq 1 (Function.update su i₁ x) sv k)
              (hw0.symm ▸ analyticAt_symNumU_update hsq one_ne_zero hsu hsv i₁ k) hwan)
            (by rw [hw0, Function.update_eq_self]; exact hden_ne))
      have hnz : ∀ᶠ z in nhds z₀, z ≠ 0 := isOpen_ne.mem_nhds hz₀
      have han := hG.congr (Filter.EventuallyEq.symm (hnz.mono hbridge))
      exact ⟨han.meromorphicAt,
        le_trans (WithTop.coe_le_coe.mpr (by omega : (-1 : ℤ) ≤ 0)) han.meromorphicOrderAt_nonneg,
        fun hI ↦ absurd hI hkI, fun hII ↦ absurd hII hkII,
        fun _ ↦ TauCeti.Contour.residue_eq_zero_of_analyticAt han⟩

include hq0 ht0

/-- Lemma 1: diagonal residue cancellation for `trigTermLHS`
along `u_{i₁} = q^p u_{i₂}` for paired indices `k ∈ groupI n M i₁ i₂ p` and
`swapShift i₁ i₂ p k ∈ groupII n M i₁ i₂ p`. -/
theorem lemmap1_residue_u {k : Fin n → ℕ} (hk : k ∈ groupI n M i₁ i₂ p) :
    TauCeti.Contour.residue (fun z ↦ trigTermLHS q t (Function.update u i₁ z) v k)
        (q ^ p * u i₂) +
      TauCeti.Contour.residue
        (fun z ↦ trigTermLHS q t (Function.update u i₁ z) v (swapShift i₁ i₂ p k))
        (q ^ p * u i₂) = 0 := by
  obtain ⟨sq, st, su, sv, hsq2, hst2, hsq, hst, hsu2, hsv2, hsu, hsv, hrel⟩ :=
    exists_diag_sq_roots hi p hq0 ht0 hu0 hv0
  have hk' := swapShift_mem_groupII_of_mem_groupI hi hk
  have h1 := (trigTermLHS_pole_summary hi p hq hu0 hv0 huu huv hsq hst hsq2 hst2 hsu2 hsv2 hsu hsv
    hrel (mem_weakCompositions.mpr (mem_groupI.mp hk).1)).2.2.1 hk
  have h2 := (trigTermLHS_pole_summary hi p hq hu0 hv0 huu huv hsq hst hsq2 hst2 hsu2 hsv2 hsu hsv
    hrel (mem_weakCompositions.mpr (mem_groupII.mp hk').1)).2.2.2.1 hk'
  have hk'1p : ((swapShift i₁ i₂ p k i₁ : ℤ) + p).toNat = k i₂ := by
    have hhi := (mem_groupI.mp hk).2.2; rw [swapShift_apply_left hi p k]; omega
  rw [h1, h2, hk'1p, symNumU_eq_swapShift_of_mem_groupI hsq su sv hi hk (hsu i₂) hrel,
    symDenRed_eq_swapShift hsq su sv hi hk (hsu i₂) hrel]; ring

/-- Corollary 1 (`\label{corollaryp1}`, non-negative meromorphic order): `trigSumLHS` has no pole
at `u_{i₁} = q^p u_{i₂}`. -/
theorem corollaryp1_nonneg_order_u :
    MeromorphicAt (fun z ↦ trigSumLHS q t M (Function.update u i₁ z) v) (q ^ p * u i₂) ∧
      0 ≤ meromorphicOrderAt (fun z ↦ trigSumLHS q t M (Function.update u i₁ z) v)
        (q ^ p * u i₂) := by
  obtain ⟨sq, st, su, sv, hsq2, hst2, hsq, hst, hsu2, hsv2, hsu, hsv, hrel⟩ :=
    exists_diag_sq_roots hi p hq0 ht0 hu0 hv0
  have hsum := fun (k : Fin n → ℕ) (hk : k ∈ weakCompositions n M) ↦
    trigTermLHS_pole_summary hi p hq hu0 hv0 huu huv hsq hst hsq2 hst2 hsu2 hsv2 hsu hsv hrel hk
  have hsum_fn : (fun z ↦ trigSumLHS q t M (Function.update u i₁ z) v) =
      ∑ k ∈ weakCompositions n M, fun z ↦ trigTermLHS q t (Function.update u i₁ z) v k := by
    funext z; simp [trigSumLHS_def]
  have hdata := meromorphicOrderAt_sum_ge (weakCompositions n M) (z₀ := q ^ p * u i₂) (m := -1)
    fun k hk ↦ ⟨(hsum k hk).1, (hsum k hk).2.1⟩
  have hres : TauCeti.Contour.residue (fun z ↦ trigSumLHS q t M (Function.update u i₁ z) v)
      (q ^ p * u i₂) = 0 := by
    rw [hsum_fn, TauCeti.Contour.residue_sum _ (fun k hk ↦ (hsum k hk).1),
      sum_weakCompositions_eq_sum_groupI_add_rest n M hi p,
      Finset.sum_eq_zero fun k hk ↦ lemmap1_residue_u hi p hq0 ht0 hq hu0 hv0 huu huv hk,
      Finset.sum_eq_zero fun k hk ↦ (hsum k (Finset.mem_sdiff.mp hk).1).2.2.2.2
        (Finset.mem_sdiff.mp hk).2, add_zero]
  rw [← hsum_fn] at hdata
  exact ⟨hdata.1, nonneg_meromorphicOrderAt_of_neg_one_le_of_residue_zero hdata.1 hdata.2 hres⟩

/-- Corollary 1: total residue of `trigSumLHS` vanishes at
`u_{i₁} = q^p u_{i₂}`. -/
theorem corollaryp1_residue_u :
    TauCeti.Contour.residue (fun z ↦ trigSumLHS q t M (Function.update u i₁ z) v)
      (q ^ p * u i₂) = 0 :=
  TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg
    (corollaryp1_nonneg_order_u hi p hq0 ht0 hq hu0 hv0 huu huv).2
/-- Corollary 1 (`\label{corollaryp1}`, analytic continuation across the diagonal): `trigSumLHS`
agrees on a punctured neighborhood of `q^p u_{i₂}` with an analytic function at `q^p u_{i₂}`. -/
theorem corollaryp1_analyticAt_u :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (q ^ p * u i₂) ∧
      (fun z ↦ trigSumLHS q t M (Function.update u i₁ z) v) =ᶠ[nhdsWithin (q ^ p * u i₂)
        {q ^ p * u i₂}ᶜ] g := by
  obtain ⟨hmero, hord⟩ := corollaryp1_nonneg_order_u hi p hq0 ht0 hq hu0 hv0 huu huv
  exact hmero.meromorphicOrderAt_nonneg_iff.mp hord
end DiagU

private theorem tendsto_inv_nhdsWithin_ne {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    Filter.Tendsto (fun z : ℂ ↦ z⁻¹) (nhdsWithin z₀ {z₀}ᶜ) (nhdsWithin z₀⁻¹ {z₀⁻¹}ᶜ) :=
  tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_inv₀ hz₀).tendsto.mono_left nhdsWithin_le_nhds,
    by filter_upwards [self_mem_nhdsWithin] with z hz; exact inv_inj.ne.mpr hz⟩

private theorem inv_swap_diag_hyps {q : ℂ} {n : ℕ} {u v : Fin n → ℂ} {a₂ : Fin n}
    (hu0 : ∀ j, u j ≠ 0) (hv0 : ∀ b, b ≠ a₂ → v b ≠ 0)
    (hvv : ∀ a, a ≠ a₂ → ∀ b, b ≠ a₂ → a ≠ b → ∀ m : ℤ, v a ≠ q ^ m * v b)
    (huv : ∀ j, ∀ b, b ≠ a₂ → ∀ m : ℤ, u j ≠ q ^ m * v b) :
    (∀ b, b ≠ a₂ → (v b)⁻¹ ≠ 0) ∧ (∀ j, (u j)⁻¹ ≠ 0) ∧
      (∀ a, a ≠ a₂ → ∀ b, b ≠ a₂ → a ≠ b → ∀ m : ℤ, (v a)⁻¹ ≠ q ^ m * (v b)⁻¹) ∧
      (∀ b, b ≠ a₂ → ∀ j, ∀ m : ℤ, (v b)⁻¹ ≠ q ^ m * (u j)⁻¹) := by
  refine ⟨fun b hb ↦ inv_ne_zero (hv0 b hb), fun j ↦ inv_ne_zero (hu0 j), ?_, ?_⟩
  · intro a ha' b hb' hab m h; apply hvv b hb' a ha' hab.symm m
    have h' : (v a)⁻¹ = q ^ m * (v b)⁻¹ := h
    field_simp [hv0 a ha', hv0 b hb'] at h'; rw [mul_comm _ (q ^ m)] at h'; exact h'
  · intro b hb' j m h; apply huv j b hb' m
    have h' : (v b)⁻¹ = q ^ m * (u j)⁻¹ := h
    field_simp [hu0 j, hv0 b hb'] at h'; rw [mul_comm _ (q ^ m)] at h'; exact h'

private theorem residue_comp_inv {f : ℂ → ℂ} {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (hf_mero : MeromorphicAt f z₀⁻¹) (hf_ord : (-1 : WithTop ℤ) ≤ meromorphicOrderAt f z₀⁻¹) :
    TauCeti.Contour.residue (fun z ↦ f z⁻¹) z₀ = -z₀ ^ 2 * TauCeti.Contour.residue f z₀⁻¹ := by
  have htend_mul : Filter.Tendsto (fun z ↦ -(z * z₀)) (nhdsWithin z₀ {z₀}ᶜ) (nhds (-z₀ ^ 2)) := by
    have hcont : ContinuousAt (fun z : ℂ ↦ -(z * z₀)) z₀ := by fun_prop
    simpa [sq] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have htend : Filter.Tendsto (fun z ↦ (z - z₀) * f z⁻¹) (nhdsWithin z₀ {z₀}ᶜ)
      (nhds (-z₀ ^ 2 * TauCeti.Contour.residue f z₀⁻¹)) := by
    refine (htend_mul.mul ((TauCeti.Contour.tendsto_sub_mul_nhds_residue hf_mero hf_ord).comp
      (tendsto_inv_nhdsWithin_ne hz₀))).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz₀)] with z hznz
    rw [show z - z₀ = -(z * z₀) * (z⁻¹ - z₀⁻¹) by field_simp [hznz, hz₀]; ring,
      Function.comp_apply, mul_assoc]
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (hf_mero.comp_analyticAt (analyticAt_inv hz₀)) htend

section DiagV

variable {q t : ℂ} {n M : ℕ} {u v : Fin n → ℂ} {a₁ a₂ : Fin n}
  (ha : a₁ ≠ a₂) (p : ℤ) (hq0 : q ≠ 0) (ht0 : t ≠ 0) (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1)
  (hu0 : ∀ j, u j ≠ 0) (hv0 : ∀ b, b ≠ a₂ → v b ≠ 0)
  (hvv : ∀ a, a ≠ a₂ → ∀ b, b ≠ a₂ → a ≠ b → ∀ m : ℤ, v a ≠ q ^ m * v b)
  (huv : ∀ j, ∀ b, b ≠ a₂ → ∀ m : ℤ, u j ≠ q ^ m * v b)

include ha p hq0 ht0 hq hu0 hv0 hvv huv

/-- Lemma 1: diagonal residue cancellation for `trigTermRHS`
along `v_{a₂} = q^p v_{a₁}` for paired indices `k ∈ groupI n M a₁ a₂ p` and
`swapShift a₁ a₂ p k ∈ groupII n M a₁ a₂ p`. -/
theorem lemmap1_residue_v {k : Fin n → ℕ} (hk : k ∈ groupI n M a₁ a₂ p) :
    TauCeti.Contour.residue (fun z ↦ trigTermRHS q t u (Function.update v a₂ z) k)
        (q ^ p * v a₁) +
      TauCeti.Contour.residue
        (fun z ↦ trigTermRHS q t u (Function.update v a₂ z) (swapShift a₁ a₂ p k))
        (q ^ p * v a₁) = 0 := by
  set z₀ := q ^ p * v a₁; have hz₀ : z₀ ≠ 0 := mul_ne_zero (zpow_ne_zero p hq0) (hv0 a₁ ha)
  obtain ⟨hu'0, hv'0, hu'u', hu'v'⟩ := inv_swap_diag_hyps hu0 hv0 hvv huv
  have hz₀_inv : z₀⁻¹ = q ^ (-p) * (v a₁)⁻¹ := by dsimp [z₀]; rw [mul_inv, zpow_neg]
  set k' := swapShift a₁ a₂ p k
  have hk'_mem : k' ∈ groupI n M a₂ a₁ (-p) := by
    have hkII := swapShift_mem_groupII_of_mem_groupI ha hk
    rw [mem_groupII] at hkII; rw [mem_groupI]; dsimp [k']; omega
  obtain ⟨sq, st, su, sv, hsq2, hst2, hsq, hst, hsu2, hsv2, hsu, hsv, hrel⟩ :=
    exists_diag_sq_roots ha.symm (-p) hq0 ht0 hu'0 hv'0
  have hd1 := trigTermLHS_pole_summary ha.symm (-p) hq hu'0 hv'0 hu'u' hu'v' hsq hst hsq2 hst2 hsu2
    hsv2 hsu hsv hrel (mem_weakCompositions.mpr (mem_groupI.mp hk).1)
  have hd2 := trigTermLHS_pole_summary ha.symm (-p) hq hu'0 hv'0 hu'u' hu'v' hsq hst hsq2 hst2 hsu2
    hsv2 hsu hsv hrel (mem_weakCompositions.mpr (mem_groupI.mp hk'_mem).1)
  have hr1 := residue_comp_inv hz₀ (hz₀_inv ▸ hd1.1) (hz₀_inv ▸ hd1.2.1)
  have hr2 := residue_comp_inv hz₀ (hz₀_inv ▸ hd2.1) (hz₀_inv ▸ hd2.2.1)
  have hu_res := lemmap1_residue_u ha.symm (-p) hq0 ht0 hq hu'0 hv'0 hu'u' hu'v' hk'_mem
  have hk_back : swapShift a₂ a₁ (-p) k' = k := by
    have hsw : swapShift a₂ a₁ (-p) k' = swapShift a₁ a₂ p k' := by
      funext j; by_cases hj1 : j = a₁
      · subst hj1; rw [swapShift_apply_right, swapShift_apply_left ha, sub_eq_add_neg]
      · by_cases hj2 : j = a₂
        · subst hj2; rw [swapShift_apply_left ha.symm, swapShift_apply_right]; congr 1; ring
        · rw [swapShift_apply_of_ne hj2 hj1, swapShift_apply_of_ne hj1 hj2]
    rw [hsw]; exact swapShift_involutive_of_mem_groupI ha hk
  rw [hk_back, ← hz₀_inv] at hu_res
  have hupd : ∀ m z, trigTermRHS q t u (Function.update v a₂ z) m =
      trigTermLHS q t (Function.update (fun i ↦ (v i)⁻¹) a₂ z⁻¹) (fun a ↦ (u a)⁻¹) m :=
    fun m z ↦ by rw [← trigTermLHS_inv_swap]; congr 1; funext i; by_cases hi : i = a₂ <;> simp [hi]
  simp_rw [hupd]; rw [hr1, hr2, ← mul_add, add_comm (TauCeti.Contour.residue _ z₀⁻¹), hu_res,
    mul_zero]

/-- Corollary 1 (`\label{corollaryp1}`, non-negative meromorphic order): `trigSumRHS` has no pole
at `v_{a₂} = q^p v_{a₁}`. -/
theorem corollaryp1_nonneg_order_v :
    MeromorphicAt (fun z ↦ trigSumRHS q t M u (Function.update v a₂ z)) (q ^ p * v a₁) ∧
      0 ≤ meromorphicOrderAt (fun z ↦ trigSumRHS q t M u (Function.update v a₂ z))
        (q ^ p * v a₁) := by
  set z₀ := q ^ p * v a₁; have hz₀ : z₀ ≠ 0 := mul_ne_zero (zpow_ne_zero p hq0) (hv0 a₁ ha)
  obtain ⟨hu'0, hv'0, hu'u', hu'v'⟩ := inv_swap_diag_hyps hu0 hv0 hvv huv
  have hz₀_inv : z₀⁻¹ = q ^ (-p) * (v a₁)⁻¹ := by dsimp [z₀]; rw [mul_inv, zpow_neg]
  have hfun : (fun z ↦ trigSumRHS q t M u (Function.update v a₂ z)) =
      fun z ↦ trigSumLHS q t M (Function.update (fun i ↦ (v i)⁻¹) a₂ z⁻¹) (fun a ↦ (u a)⁻¹) := by
    funext z; rw [← trigSumLHS_inv_swap]; congr 1; funext i; by_cases hi : i = a₂ <;> simp [hi]
  obtain ⟨g, hg, hev⟩ := corollaryp1_analyticAt_u (t := t) ha.symm (-p)
    hq0 ht0 hq hu'0 hv'0 hu'u' hu'v'
  rw [← hz₀_inv] at hg hev
  have hcomp_an : AnalyticAt ℂ (fun z ↦ g z⁻¹) z₀ := hg.comp (analyticAt_inv hz₀)
  have hcomp_ev : (fun z ↦ trigSumRHS q t M u (Function.update v a₂ z)) =ᶠ[nhdsWithin z₀ {z₀}ᶜ]
      fun z ↦ g z⁻¹ := by rw [hfun]; exact (tendsto_inv_nhdsWithin_ne hz₀).eventually hev
  have hmero : MeromorphicAt (fun z ↦ trigSumRHS q t M u (Function.update v a₂ z)) z₀ :=
    hcomp_an.meromorphicAt.congr hcomp_ev.symm
  exact ⟨hmero, hmero.meromorphicOrderAt_nonneg_iff.mpr ⟨_, hcomp_an, hcomp_ev⟩⟩

/-- Corollary 1 (`\label{corollaryp1}`, analytic continuation across the diagonal): `trigSumRHS`
agrees on a punctured neighborhood of `q^p v_{a₁}` with an analytic function at `q^p v_{a₁}`. -/
theorem corollaryp1_analyticAt_v :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (q ^ p * v a₁) ∧
      (fun z ↦ trigSumRHS q t M u (Function.update v a₂ z)) =ᶠ[nhdsWithin (q ^ p * v a₁)
        {q ^ p * v a₁}ᶜ] g := by
  obtain ⟨hmero, hord⟩ := corollaryp1_nonneg_order_v ha p hq0 ht0 hq hu0 hv0 hvv huv
  exact hmero.meromorphicOrderAt_nonneg_iff.mp hord
/-- Corollary 1: total residue of `trigSumRHS` vanishes at
`v_{a₂} = q^p v_{a₁}`. -/
theorem corollaryp1_residue_v :
    TauCeti.Contour.residue (fun z ↦ trigSumRHS q t M u (Function.update v a₂ z))
      (q ^ p * v a₁) = 0 :=
  TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg
    (corollaryp1_nonneg_order_v ha p hq0 ht0 hq hu0 hv0 hvv huv).2
end DiagV

/-- Regularity of `trigSumRHS` as a function of `u_{i₁}` at `u_{i₁} = q^p u_{i₂}`. -/
theorem analyticAt_trigSumRHS_update_u {q t : ℂ} {n M : ℕ} {u v : Fin n → ℂ} {i₁ i₂ : Fin n}
    (hi : i₁ ≠ i₂) (p : ℤ) (hq0 : q ≠ 0) (hv0 : ∀ a, v a ≠ 0)
    (hvv : ∀ a b, a ≠ b → ∀ m : ℤ, v a ≠ q ^ m * v b)
    (huv : ∀ j, j ≠ i₁ → ∀ a, ∀ m : ℤ, u j ≠ q ^ m * v a) :
    AnalyticAt ℂ (fun z ↦ trigSumRHS q t M (Function.update u i₁ z) v) (q ^ p * u i₂) := by
  simp_rw [trigSumRHS_def, trigTermRHS_def]
  refine Finset.analyticAt_fun_sum (weakCompositions n M) fun k _ ↦
    (analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun a _ ↦
      Finset.analyticAt_fun_prod (Finset.univ.erase a) fun b hb ↦
        analyticAt_const.div analyticAt_const (by
          rw [TauCeti.qPochhammer_ne_zero_iff]; intro r _ heq
          exact hvv a b (Finset.ne_of_mem_erase hb).symm ((k a : ℤ) - (r : ℤ))
            (q_zpow_div_eq_one hq0 (hv0 b) heq)))).mul
    (Finset.analyticAt_fun_prod Finset.univ fun a _ ↦
      Finset.analyticAt_fun_prod Finset.univ fun j _ ↦ ?_)
  have han : AnalyticAt ℂ (fun z ↦ Function.update u i₁ z j / v a) (q ^ p * u i₂) := by
    by_cases hj : j = i₁
    · simp only [hj, Function.update_self, div_eq_mul_inv]; exact analyticAt_id.mul analyticAt_const
    · simp only [Function.update_of_ne hj]; exact analyticAt_const
  have hqp : ∀ {a : ℂ → ℂ} {m : ℕ}, AnalyticAt ℂ a (q ^ p * u i₂) →
      AnalyticAt ℂ (fun z ↦ TauCeti.qPochhammer (a z) q m) (q ^ p * u i₂) := fun ha ↦ by
    simp_rw [TauCeti.qPochhammer_def]
    exact Finset.analyticAt_fun_prod _ fun _ _ ↦ analyticAt_const.sub (ha.mul analyticAt_const)
  exact (hqp (analyticAt_const.mul han)).div (hqp han)
    (qPochhammer_uv_ne_zero hq0 hi p hv0 huv a j (k a))

/-- Regularity of `trigSumLHS` as a function of `v_{a₂}` at `v_{a₂} = q^p v_{a₁}`. -/
theorem analyticAt_trigSumLHS_update_v {q t : ℂ} {n M : ℕ} {u v : Fin n → ℂ} {a₁ a₂ : Fin n}
    (ha : a₁ ≠ a₂) (p : ℤ) (hq0 : q ≠ 0) (hu0 : ∀ j, u j ≠ 0) (hv0 : ∀ b, b ≠ a₂ → v b ≠ 0)
    (huu : ∀ i j, i ≠ j → ∀ m : ℤ, u i ≠ q ^ m * u j)
    (huv : ∀ j, ∀ b, b ≠ a₂ → ∀ m : ℤ, u j ≠ q ^ m * v b) :
    AnalyticAt ℂ (fun z ↦ trigSumLHS q t M u (Function.update v a₂ z)) (q ^ p * v a₁) := by
  set z₀ := q ^ p * v a₁; have hz₀ : z₀ ≠ 0 := mul_ne_zero (zpow_ne_zero p hq0) (hv0 a₁ ha)
  let u' : Fin n → ℂ := fun i ↦ (v i)⁻¹; let v' : Fin n → ℂ := fun a ↦ (u a)⁻¹
  have hv'v' : ∀ a b, a ≠ b → ∀ m : ℤ, v' a ≠ q ^ m * v' b := fun a b hab m h ↦ huu b a hab.symm m
    (by have h' : (u a)⁻¹ = q ^ m * (u b)⁻¹ := h
        field_simp [hu0 a, hu0 b] at h'; rw [mul_comm _ (q ^ m)] at h'; exact h')
  have hu'v' : ∀ b, b ≠ a₂ → ∀ j, ∀ m : ℤ, u' b ≠ q ^ m * v' j := fun b hb j m h ↦ huv j b hb m
    (by have h' : (v b)⁻¹ = q ^ m * (u j)⁻¹ := h
        field_simp [hu0 j, hv0 b hb] at h'; rw [mul_comm _ (q ^ m)] at h'; exact h')
  have hfun : (fun z ↦ trigSumLHS q t M u (Function.update v a₂ z)) =
      fun z ↦ trigSumRHS q t M (Function.update u' a₂ z⁻¹) v' := by
    funext z; rw [← trigSumRHS_inv_swap]; congr 1; funext i; by_cases hi : i = a₂ <;> simp [u', hi]
  have hrhs := analyticAt_trigSumRHS_update_u (t := t) (M := M) ha.symm (-p) hq0
    (fun j ↦ inv_ne_zero (hu0 j)) hv'v' hu'v'
  rw [show q ^ (-p) * u' a₁ = z₀⁻¹ by dsimp [z₀, u']; rw [mul_inv, zpow_neg]] at hrhs
  rw [hfun]; exact hrhs.comp (analyticAt_inv hz₀)

end ComplexResidues
end Papers.arxiv_2303_07350
end
