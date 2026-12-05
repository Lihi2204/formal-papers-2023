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

public import Papers.arxiv_2303_07350.TrigonometricMixedResidues
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Analytic Mixed-Pole Residue Recursion and Prefactor Erratum Counterexample

Complex analyticity at mixed poles `v_{i₀} = q^{p - 1} u_{i₀}`, Lemma 2
(`\label{lemmap2}`, eqs. `\label{p15}` and `\label{p15a}`), the summed mixed-pole
residue recursion, and the counterexample to the literal prefactor formula
`\label{p15b}` in N. Belousov, S. Derkachov, S. Kharchev, and S. Khoroshkin,
*Hypergeometric identities related to Ruijsenaars systems* (`arXiv:2303.07350`).

## Main declarations

- `Papers.arxiv_2303_07350.lemmap2_residue_v`, `Papers.arxiv_2303_07350.lemmap2_residue_u`:
  mixed-pole residue recursion for individual summands.
- `Papers.arxiv_2303_07350.residue_trigDiff_mixed`: summed mixed-pole residue recursion for
  `trigSumLHS - trigSumRHS`.
- `Papers.arxiv_2303_07350.mixed_nonneg_order_of_res_zero`: non-negative meromorphic order at a
  mixed pole when the lower-degree difference vanishes.
- `Papers.arxiv_2303_07350.phiFactorPaper_not_lemmap2`: explicit counterexample on `ℂ` to the
  literal `[tq; q]_{2p}` prefactor in eq. `(2.16)`.

## Source correspondence

Source file: `main.tex`:
- `\label{p15b}`: `phiFactorPaper_not_lemmap2`.
- `\label{lemmap2}`: `lemmap2_residue_v`,
  `lemmap2_residue_u`.
- `\label{p25}`: `residue_trigDiff_mixed`.

## Formalization Notes

In `main.tex` eq. `(2.16)`, the leading numerator
of $\varphi_p(\mathbf{u};\mathbf{v})$ is written as $[tq; q]_{2p}$ instead of
$[t q^{1-p}; q]_{2p}$. `phiFactorPaper_not_lemmap2` proves that the literal formula evaluates
to $-5005/108$ at $n = 1, p = 1, q^{1/2} = 2, t^{1/2} = 3, u_1^{1/2} = v_1^{1/2} = 1,
k_1 = 1$, whereas the true residue is $-280/27$.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2303_07350

/-! ### Complex analyticity, Lemma 2, and counterexample to `\label{p15b}` -/

section Lemma2Complex

private theorem complex_exists_sq' (w : ℂ) : ∃ s : ℂ, s ^ 2 = w := by
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw]⟩
  · refine ⟨Complex.exp (Complex.log w / 2), ?_⟩
    rw [← Complex.exp_nat_mul]; simp only [Nat.cast_ofNat]
    rw [show (2 : ℂ) * (Complex.log w / 2) = Complex.log w by ring, Complex.exp_log hw]

private theorem exists_local_sqrt' {w₀ : ℂ} (hw₀ : w₀ ≠ 0) :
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

private theorem analyticAt_symQPoch_finset {s : Finset ℕ} {a : ℂ → ℂ} {sq w₀ : ℂ}
    (hsq : sq ≠ 0) (ha : AnalyticAt ℂ a w₀) (ha0 : a w₀ ≠ 0) :
    AnalyticAt ℂ (fun w ↦ ∏ r ∈ s, (sq ^ r * a w - (sq ^ r * a w)⁻¹)) w₀ :=
  Finset.analyticAt_fun_prod s fun r _ ↦
    (analyticAt_const.mul ha).sub
      ((analyticAt_const.mul ha).inv (mul_ne_zero (pow_ne_zero r hsq) ha0))

private theorem analyticAt_symProdV {sq st : ℂ} (hsq : sq ≠ 0) (hst : st ≠ 0) {n : ℕ}
    {su sv : Fin n → ℂ} (hsu : ∀ i, su i ≠ 0) (hsv : ∀ b, sv b ≠ 0) (i₀ : Fin n) (k : Fin n → ℕ)
    (S : Fin n → Fin n → Finset ℕ) :
    AnalyticAt ℂ (fun w ↦ (∏ a : Fin n, symQPochhammerNat (sq * st) sq (k a)) *
      (∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
        symQPochhammerNat (st⁻¹ * sq ^ (-(k a : ℤ)) *
          (Function.update sv i₀ w a / Function.update sv i₀ w b)) sq (k b)) *
      (∏ a : Fin n, ∏ j : Fin n, ∏ r ∈ S a j,
        (sq ^ r * (st * (su j / Function.update sv i₀ w a)) -
          (sq ^ r * (st * (su j / Function.update sv i₀ w a)))⁻¹))) (sv i₀) := by
  refine (analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun a _ ↦
    Finset.analyticAt_fun_prod (Finset.univ.erase a) fun b _ ↦ by
      simp_rw [symQPochhammerNat_def]
      refine analyticAt_symQPoch_finset hsq (analyticAt_const.mul ?_) (by
        rw [Function.update_eq_self]
        exact mul_ne_zero (mul_ne_zero (inv_ne_zero hst) (zpow_ne_zero _ hsq))
          (div_ne_zero (hsv a) (hsv b)))
      by_cases ha : a = i₀ <;> by_cases hb : b = i₀
      · simp only [ha, hb, Function.update_self]; exact analyticAt_id.div analyticAt_id (hsv i₀)
      · simp only [ha, Function.update_self, Function.update_of_ne hb, div_eq_mul_inv]
        exact analyticAt_id.mul analyticAt_const
      · simp only [hb, Function.update_self, Function.update_of_ne ha]
        exact analyticAt_const.div analyticAt_id (hsv i₀)
      · simp only [Function.update_of_ne ha, Function.update_of_ne hb]; exact analyticAt_const)).mul
    (Finset.analyticAt_fun_prod Finset.univ fun a _ ↦
      Finset.analyticAt_fun_prod Finset.univ fun j _ ↦
        analyticAt_symQPoch_finset hsq (analyticAt_const.mul (by
          by_cases ha : a = i₀
          · simp only [ha, Function.update_self]; exact analyticAt_const.div analyticAt_id (hsv i₀)
          · simp only [Function.update_of_ne ha]; exact analyticAt_const))
          (by rw [Function.update_eq_self]; exact mul_ne_zero hst (div_ne_zero (hsu j) (hsv a))))

private theorem analyticAt_symNumV_update {sq st : ℂ} (hsq : sq ≠ 0) (hst : st ≠ 0) {n : ℕ}
    {su sv : Fin n → ℂ} (hsu : ∀ i, su i ≠ 0) (hsv : ∀ b, sv b ≠ 0) (i₀ : Fin n) (k : Fin n → ℕ) :
    AnalyticAt ℂ (fun w ↦ symNumV sq st su (Function.update sv i₀ w) k) (sv i₀) := by
  simpa only [symNumV_def, symQPochhammerNat_def] using
    analyticAt_symProdV hsq hst hsu hsv i₀ k (fun a _ ↦ Finset.range (k a))

private theorem analyticAt_symDenVRed_update {sq : ℂ} (hsq : sq ≠ 0) {n : ℕ}
    {su sv : Fin n → ℂ} (hsu : ∀ i, su i ≠ 0) (hsv : ∀ b, sv b ≠ 0) (i₀ : Fin n)
    (k : Fin n → ℕ) (r₀ : ℕ) :
    AnalyticAt ℂ (fun w ↦ symDenVRed sq su (Function.update sv i₀ w) i₀ k r₀) (sv i₀) := by
  refine (analyticAt_symProdV hsq one_ne_zero hsu hsv i₀ k (fun a j ↦
    if a = i₀ ∧ j = i₀ then (Finset.range (k a)).erase r₀ else Finset.range (k a))).congr
      (Filter.Eventually.of_forall fun w ↦ ?_)
  simp only [symDenVRed_def, mul_one, inv_one, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hij : a = i₀ ∧ j = i₀ <;> simp [hij, symQPochRed_def, symQPochhammerNat_def]

private theorem q_zpow_div_eq_one' {q a b : ℂ} (hq0 : q ≠ 0) (hb : b ≠ 0) {ka r : ℕ}
    (h : q ^ (-(ka : ℤ)) * (a / b) * q ^ r = 1) : a = q ^ ((ka : ℤ) - (r : ℤ)) * b := by
  have h3 : q ^ (-(ka : ℤ)) * q ^ r * a = b := by
    simpa [one_mul] using (div_eq_iff hb).mp (show q ^ (-(ka : ℤ)) * q ^ r * a / b = 1 by
      rw [← h]; ring)
  have ha : a = (q ^ r)⁻¹ * (q ^ (-(ka : ℤ)))⁻¹ * b := by
    rw [← h3]; field_simp [pow_ne_zero r hq0, zpow_ne_zero (-(ka : ℤ)) hq0]
  rw [ha, ← zpow_natCast q r, ← zpow_neg, ← zpow_neg, neg_neg, ← zpow_add₀ hq0, neg_add_eq_sub]

private theorem sym_sub_inv_ne_zero' {x : ℂ} (hx0 : x ≠ 0) (hx : x ^ 2 ≠ 1) : x - x⁻¹ ≠ 0 :=
  fun h ↦ hx (by have := sub_eq_zero.mp h; field_simp [hx0] at this; exact this)

private theorem sq_zpow_sq_aux (x : ℂ) (m : ℤ) : (x ^ m) ^ 2 = (x ^ 2) ^ m := by
  rw [← zpow_natCast (x ^ m) 2, ← zpow_mul, mul_comm m _, zpow_mul, zpow_natCast]

private theorem exists_mixed_sq_roots {q t : ℂ} {n : ℕ} {u v : Fin n → ℂ} (i₀ : Fin n) (p : ℕ)
    (hq0 : q ≠ 0) (ht0 : t ≠ 0) (hu0 : ∀ i, u i ≠ 0) (hv0 : ∀ b, b ≠ i₀ → v b ≠ 0) :
    ∃ (sq st : ℂ) (su sv : Fin n → ℂ), sq ^ 2 = q ∧ st ^ 2 = t ∧ sq ≠ 0 ∧ st ≠ 0 ∧
      (∀ i, su i ^ 2 = u i) ∧ (∀ b, sv b ^ 2 = Function.update v i₀ (q ^ (p - 1) * u i₀) b) ∧
      (∀ i, su i ≠ 0) ∧ (∀ b, sv b ≠ 0) ∧ sv i₀ = sq ^ (p - 1) * su i₀ := by
  obtain ⟨sq, hsq2⟩ := complex_exists_sq' q; obtain ⟨st, hst2⟩ := complex_exists_sq' t
  have hsq : sq ≠ 0 := fun h ↦ by simp [h] at hsq2; exact hq0 hsq2.symm
  have hst : st ≠ 0 := fun h ↦ by simp [h] at hst2; exact ht0 hst2.symm
  let su : Fin n → ℂ := fun i ↦ (complex_exists_sq' (u i)).choose
  let sv : Fin n → ℂ := fun b ↦
    if b = i₀ then sq ^ (p - 1) * su i₀ else (complex_exists_sq' (v b)).choose
  have hsu2 : ∀ i, su i ^ 2 = u i := fun i ↦ (complex_exists_sq' (u i)).choose_spec
  have hsu_ne : ∀ i, su i ≠ 0 := fun i hi0 ↦ hu0 i (by
    have hsqz := congrArg (· ^ 2) hi0; rw [zero_pow (by norm_num), hsu2 i] at hsqz; exact hsqz)
  have hsv2 : ∀ b, sv b ^ 2 = Function.update v i₀ (q ^ (p - 1) * u i₀) b := fun b ↦ by
    by_cases hb : b = i₀
    · rw [hb]; simp only [sv, ↓reduceIte, Function.update_self]
      rw [mul_pow, ← pow_mul, mul_comm (p - 1) 2, pow_mul, hsq2, hsu2 i₀]
    · simp only [sv, hb, ↓reduceIte, Function.update_of_ne hb]
      exact (complex_exists_sq' (v b)).choose_spec
  have hsv_ne : ∀ b, sv b ≠ 0 := fun b hb0 ↦ by
    have hsqz := congrArg (· ^ 2) hb0; rw [zero_pow (by norm_num), hsv2 b] at hsqz
    by_cases hb : b = i₀
    · rw [hb] at hsqz; simp only [Function.update_self] at hsqz
      exact mul_ne_zero (pow_ne_zero (p - 1) hq0) (hu0 i₀) hsqz
    · simp only [Function.update_of_ne hb] at hsqz; exact hv0 b hb hsqz
  exact ⟨sq, st, su, sv, hsq2, hst2, hsq, hst, hsu2, hsv2, hsu_ne, hsv_ne, by simp [sv]⟩

private theorem symDenV_mixed_ne_zero {sq : ℂ} (hsq : sq ≠ 0)
    (hq : ∀ m : ℤ, m ≠ 0 → (sq ^ 2) ^ m ≠ 1) {n : ℕ} {u v su sv : Fin n → ℂ} (i₀ : Fin n) (p : ℕ)
    (hp1 : 1 ≤ p) (hu0 : ∀ i, u i ≠ 0) (hv0 : ∀ b, b ≠ i₀ → v b ≠ 0)
    (huu : ∀ i j, i ≠ j → ∀ m : ℤ, u i ≠ (sq ^ 2) ^ m * u j)
    (hvv : ∀ a, a ≠ i₀ → ∀ b, b ≠ i₀ → a ≠ b → ∀ m : ℤ, v a ≠ (sq ^ 2) ^ m * v b)
    (huv : ∀ j, ∀ b, b ≠ i₀ → ∀ m : ℤ, u j ≠ (sq ^ 2) ^ m * v b)
    (hsu2 : ∀ i, su i ^ 2 = u i)
    (hsv2 : ∀ b, sv b ^ 2 = Function.update v i₀ ((sq ^ 2) ^ (p - 1) * u i₀) b)
    (hsu : ∀ i, su i ≠ 0) (hsv : ∀ b, sv b ≠ 0) (k : Fin n → ℕ) (S : Finset ℕ)
    (hS : ∀ r ∈ S, r ≠ p - 1) :
    (∏ a : Fin n, symQPochhammerNat sq sq (k a)) *
      (∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
        symQPochhammerNat (sq ^ (-(k a : ℤ)) * (sv a / sv b)) sq (k b)) *
      (∏ a : Fin n, ∏ j : Fin n,
        if a = i₀ ∧ j = i₀ then ∏ r ∈ S, (sq ^ r * (su j / sv a) - (sq ^ r * (su j / sv a))⁻¹)
        else symQPochhammerNat (su j / sv a) sq (k a)) ≠ 0 := by
  have _ := hp1
  have hq0 : sq ^ 2 ≠ 0 := pow_ne_zero 2 hsq
  set v' := Function.update v i₀ ((sq ^ 2) ^ (p - 1) * u i₀)
  have hv'0 : ∀ b : Fin n, v' b ≠ 0 := fun b ↦ by
    by_cases hb : b = i₀
    · rw [hb]; simp only [v', Function.update_self]; exact mul_ne_zero (pow_ne_zero _ hq0) (hu0 i₀)
    · simp only [v', Function.update_of_ne hb]; exact hv0 b hb
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · refine Finset.prod_ne_zero_iff.mpr fun a _ ↦ Finset.prod_ne_zero_iff.mpr fun r _ ↦
      sym_sub_inv_ne_zero' (mul_ne_zero (pow_ne_zero r hsq) hsq) ?_
    rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul, ← pow_succ, ← zpow_natCast]
    exact hq ((r + 1 : ℕ) : ℤ) (by omega)
  · refine Finset.prod_ne_zero_iff.mpr fun a _ ↦ Finset.prod_ne_zero_iff.mpr fun b hb ↦
      Finset.prod_ne_zero_iff.mpr fun r _ ↦ sym_sub_inv_ne_zero'
        (mul_ne_zero (pow_ne_zero r hsq) (mul_ne_zero (zpow_ne_zero _ hsq)
          (div_ne_zero (hsv a) (hsv b)))) ?_
    have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
    rw [mul_pow, mul_pow, div_pow, sq_zpow_sq_aux, hsv2 a, hsv2 b, ← pow_mul, mul_comm r 2,
      pow_mul, mul_comm ((sq ^ 2) ^ r)]
    intro heq; have hsol := q_zpow_div_eq_one' hq0 (hv'0 b) heq
    by_cases ha : a = i₀
    · have hbi : b ≠ i₀ := fun h ↦ hab (ha.trans h.symm)
      rw [ha] at hsol
      simp only [v', Function.update_self, Function.update_of_ne hbi] at hsol
      exact huv i₀ b hbi ((k i₀ : ℤ) - (r : ℤ) - ((p - 1 : ℕ) : ℤ)) (by
        have h1 : u i₀ = ((sq ^ 2) ^ (p - 1))⁻¹ * ((sq ^ 2) ^ ((k i₀ : ℤ) - (r : ℤ)) * v b) := by
          rw [← hsol]; field_simp [pow_ne_zero (p - 1) hq0]
        rwa [← zpow_natCast _ (p - 1), ← zpow_neg, ← mul_assoc, ← zpow_add₀ hq0,
          show -((p - 1 : ℕ) : ℤ) + ((k i₀ : ℤ) - (r : ℤ)) =
            (k i₀ : ℤ) - (r : ℤ) - ((p - 1 : ℕ) : ℤ) by ring] at h1)
    · by_cases hbi : b = i₀
      · simp only [v', hbi, Function.update_self, Function.update_of_ne ha] at hsol
        exact huv i₀ a ha (-((k a : ℤ) - (r : ℤ) + ((p - 1 : ℕ) : ℤ))) (by
          have h1 : v a = (sq ^ 2) ^ ((k a : ℤ) - (r : ℤ) + ((p - 1 : ℕ) : ℤ)) * u i₀ := by
            rw [hsol, ← zpow_natCast _ (p - 1), ← mul_assoc, ← zpow_add₀ hq0]
          rw [h1, ← mul_assoc, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, one_mul])
      · simp only [v', Function.update_of_ne ha, Function.update_of_ne hbi] at hsol
        exact hvv a ha b hbi hab ((k a : ℤ) - (r : ℤ)) hsol
  · refine Finset.prod_ne_zero_iff.mpr fun a _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    by_cases hij : a = i₀ ∧ j = i₀
    · rw [hij.1, hij.2]
      simp only [and_self, ↓reduceIte]
      refine Finset.prod_ne_zero_iff.mpr fun r hr ↦ sym_sub_inv_ne_zero'
        (mul_ne_zero (pow_ne_zero r hsq) (div_ne_zero (hsu i₀) (hsv i₀))) ?_
      rw [mul_pow, div_pow, hsu2 i₀, hsv2 i₀, ← pow_mul, mul_comm r 2, pow_mul]
      simp only [v', Function.update_self]
      rw [div_mul_eq_div_div_swap, div_self (hu0 i₀), one_div, ← zpow_natCast (sq ^ 2) r,
        ← zpow_natCast (sq ^ 2) (p - 1), ← zpow_neg, ← zpow_add₀ hq0]
      exact hq _ (by have := hS r hr; omega)
    · simp only [hij, ↓reduceIte, symQPochhammerNat_def]
      refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ sym_sub_inv_ne_zero'
        (mul_ne_zero (pow_ne_zero r hsq) (div_ne_zero (hsu j) (hsv a))) ?_
      rw [mul_pow, div_pow, hsu2 j, hsv2 a, ← pow_mul, mul_comm r 2, pow_mul,
        mul_comm ((sq ^ 2) ^ r)]
      intro heq
      have hsol := q_zpow_div_eq_one' hq0 (hv'0 a) (by simpa using heq :
        (sq ^ 2) ^ (-(0 : ℕ) : ℤ) * (u j / v' a) * (sq ^ 2) ^ r = 1)
      simp only [Nat.cast_zero, zero_sub] at hsol
      by_cases ha : a = i₀
      · have hji : j ≠ i₀ := fun h ↦ hij ⟨ha, h⟩
        simp only [v', ha, Function.update_self] at hsol
        exact huu j i₀ hji (-(r : ℤ) + ((p - 1 : ℕ) : ℤ)) (by
          rw [hsol, ← zpow_natCast _ (p - 1), ← mul_assoc, ← zpow_add₀ hq0])
      · simp only [v', Function.update_of_ne ha] at hsol
        exact huv j a ha (-(r : ℤ)) hsol

private theorem meromorphicOrderAt_sum_ge' {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z₀ : ℂ}
    {m : ℤ}
    (hm : ∀ i ∈ s, MeromorphicAt (f i) z₀ ∧ (m : WithTop ℤ) ≤ meromorphicOrderAt (f i) z₀) :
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

section MixedResidues

variable {q t : ℂ} {n : ℕ} {u v : Fin n → ℂ} {i₀ : Fin n} {p : ℕ}
  (hp1 : 1 ≤ p) (hq0 : q ≠ 0) (ht0 : t ≠ 0) (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1)
  (hu0 : ∀ i, u i ≠ 0) (hv0 : ∀ b, b ≠ i₀ → v b ≠ 0)
  (huu : ∀ i j, i ≠ j → ∀ m : ℤ, u i ≠ q ^ m * u j)
  (hvv : ∀ a, a ≠ i₀ → ∀ b, b ≠ i₀ → a ≠ b → ∀ m : ℤ, v a ≠ q ^ m * v b)
  (huv : ∀ j, ∀ b, b ≠ i₀ → ∀ m : ℤ, u j ≠ q ^ m * v b)

include hp1 hq0 ht0 hq hu0 hv0 huu hvv huv

private theorem trigTermRHS_mixed_summary (k : Fin n → ℕ) :
    let z₀ := q ^ (p - 1) * u i₀
    MeromorphicAt (fun z ↦ z⁻¹ * trigTermRHS q t u (Function.update v i₀ z) k) z₀ ∧
      (-1 : WithTop ℤ) ≤
        meromorphicOrderAt (fun z ↦ z⁻¹ * trigTermRHS q t u (Function.update v i₀ z) k) z₀ ∧
      (p ≤ k i₀ →
        TauCeti.Contour.residue (fun z ↦ z⁻¹ * trigTermRHS q t u (Function.update v i₀ z) k) z₀ =
          phiFactorStd q t u (Function.update v i₀ z₀) i₀ p *
            trigTermRHS q t (Function.update u i₀ (q ^ p * u i₀))
              (Function.update v i₀ (q⁻¹ * u i₀)) (Function.update k i₀ (k i₀ - p))) ∧
      (k i₀ < p →
        AnalyticAt ℂ (fun z ↦ z⁻¹ * trigTermRHS q t u (Function.update v i₀ z) k) z₀) := by
  set M := ∑ i, k i
  have hk_mem : k ∈ weakCompositions n M := mem_weakCompositions.mpr rfl
  obtain ⟨sq, st, su, sv, hsq2, hst2, hsq, hst, hsu2, hsv2, hsu, hsv, hrel⟩ :=
    exists_mixed_sq_roots i₀ p hq0 ht0 hu0 hv0
  subst hsq2 hst2
  set z₀ := (sq ^ 2) ^ (p - 1) * u i₀
  have hw₀2 : sv i₀ ^ 2 = z₀ := by simpa only [Function.update_self] using hsv2 i₀
  have hz₀ : z₀ ≠ 0 := mul_ne_zero (pow_ne_zero (p - 1) (pow_ne_zero 2 hsq)) (hu0 i₀)
  obtain ⟨w, hw0, hwan, hwsq⟩ := exists_local_sqrt' (hsv i₀); rw [hw₀2] at hw0 hwan
  have hbridge : ∀ z : ℂ, z ≠ 0 →
      trigTermRHS (sq ^ 2) (st ^ 2) u (Function.update v i₀ z) k =
        st ^ (2 * (M : ℤ)) * symTermV sq st su (Function.update sv i₀ (w z)) k := fun z hznz ↦ by
    have hsv' : ∀ b, Function.update sv i₀ (w z) b ≠ 0 := fun b ↦ by
      by_cases hb : b = i₀
      · simp only [hb, Function.update_self]; exact (hwsq z hznz).2
      · simp only [Function.update_of_ne hb]; exact hsv b
    have hb := symTermV_eq_mul_trigTermRHS hsq hst hsu hsv' hk_mem
    have hupd : (fun b ↦ Function.update sv i₀ (w z) b ^ 2) = Function.update v i₀ z := by
      funext b; by_cases hb : b = i₀
      · simp only [hb, Function.update_self]; exact (hwsq z hznz).1
      · simp only [Function.update_of_ne hb]; simpa [hb] using hsv2 b
    rw [hupd, show (fun i ↦ su i ^ 2) = u from funext hsu2] at hb
    rw [hb, ← mul_assoc, ← zpow_add₀ hst, show 2 * (M : ℤ) + -2 * (M : ℤ) = 0 by ring,
      zpow_zero, one_mul]
  by_cases hpk : p ≤ k i₀
  · have hden_ne : symDenVRed sq su sv i₀ k (p - 1) ≠ 0 := by
      have hite : (∏ a : Fin n, ∏ j : Fin n,
          if a = i₀ ∧ j = i₀ then symQPochRed (su j / sv a) sq (k a) (p - 1)
          else symQPochhammerNat (su j / sv a) sq (k a)) =
          ∏ a : Fin n, ∏ j : Fin n,
            if a = i₀ ∧ j = i₀ then
              ∏ r ∈ (Finset.range (k i₀)).erase (p - 1),
                (sq ^ r * (su j / sv a) - (sq ^ r * (su j / sv a))⁻¹)
            else symQPochhammerNat (su j / sv a) sq (k a) :=
        Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun j _ ↦ by
          by_cases h : a = i₀ ∧ j = i₀
          · rw [h.1, h.2]; simp [symQPochRed_def]
          · simp [h]
      rw [symDenVRed_def, hite]
      exact symDenV_mixed_ne_zero hsq hq i₀ p hp1 hu0 hv0 huu hvv huv hsu2 hsv2 hsu hsv k
        ((Finset.range (k i₀)).erase (p - 1)) fun r hr ↦ (Finset.mem_erase.mp hr).1
    let G : ℂ → ℂ := fun z ↦
      -(st ^ (2 * (M : ℤ)) * (w z * sv i₀ / z) *
        (symNumV sq st su (Function.update sv i₀ (w z)) k /
          symDenVRed sq su (Function.update sv i₀ (w z)) i₀ k (p - 1)))
    have han_num : AnalyticAt ℂ (fun x ↦ symNumV sq st su (Function.update sv i₀ x) k) (w z₀) := by
      rw [hw0]; exact analyticAt_symNumV_update hsq hst hsu hsv i₀ k
    have han_den :
        AnalyticAt ℂ (fun x ↦ symDenVRed sq su (Function.update sv i₀ x) i₀ k (p - 1)) (w z₀) := by
      rw [hw0]; exact analyticAt_symDenVRed_update hsq hsu hsv i₀ k (p - 1)
    have hG : AnalyticAt ℂ G z₀ :=
      ((analyticAt_const.fun_mul
        ((hwan.fun_mul analyticAt_const).fun_div (by exact analyticAt_id) hz₀)).fun_mul
        ((han_num.fun_comp hwan).fun_div (han_den.fun_comp hwan)
          (by rw [hw0, Function.update_eq_self]; exact hden_ne))).fun_neg
    have hfeq : (fun z ↦ z⁻¹ * trigTermRHS (sq ^ 2) (st ^ 2) u (Function.update v i₀ z) k)
        =ᶠ[nhdsWithin z₀ {z₀}ᶜ] fun z ↦ G z / (z - z₀) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz₀), self_mem_nhdsWithin]
        with z hznz hz_ne
      rw [hbridge z hznz, symTermV_def,
        symNumV_one_eq_mul_symDenVRed (r₀ := p - 1) sq su
          (Function.update sv i₀ (w z)) i₀ k (by omega)]
      have hlin : sq ^ (p - 1) * (su i₀ / Function.update sv i₀ (w z) i₀) -
            (sq ^ (p - 1) * (su i₀ / Function.update sv i₀ (w z) i₀))⁻¹ =
          -((z - z₀) / (w z * sv i₀)) := by
        simp only [Function.update_self]
        rw [show sq ^ (p - 1) * (su i₀ / w z) = sv i₀ / w z by
          rw [hrel]; ring]
        have hwz := (hwsq z hznz).2; have hws := (hwsq z hznz).1
        field_simp [hwz, hsv i₀]; rw [hws, hw₀2]; ring
      rw [hlin]
      have hwz := (hwsq z hznz).2; have hsub := sub_ne_zero.mpr hz_ne
      dsimp only [G]; field_simp [hznz, hwz, hsv i₀, hsub]
    have hmero : MeromorphicAt
        (fun z ↦ z⁻¹ * trigTermRHS (sq ^ 2) (st ^ 2) u (Function.update v i₀ z) k) z₀ :=
      (hG.meromorphicAt.div (analyticAt_id.sub analyticAt_const).meromorphicAt).congr hfeq.symm
    have htend : Filter.Tendsto (fun z ↦ (z - z₀) *
        (z⁻¹ * trigTermRHS (sq ^ 2) (st ^ 2) u (Function.update v i₀ z) k))
        (nhdsWithin z₀ {z₀}ᶜ) (nhds (G z₀)) := by
      refine (hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [hfeq, self_mem_nhdsWithin] with z hz hne
      rw [hz, mul_div_cancel₀ _ (sub_ne_zero.mpr hne)]
    refine ⟨hmero, TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul htend,
      fun _ ↦ ?_, fun hlt ↦ absurd hpk (not_le.mpr hlt)⟩
    rw [TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero htend]
    dsimp only [G]
    rw [hw0, Function.update_eq_self, ← pow_two, hw₀2, div_self hz₀, mul_one,
      ← mul_neg, neg_symNumV_div_symDenVRed_eq hsq hst hsu hsv i₀ hp1 hpk hrel hden_ne]
    -- Convert back to `phiFactorStd` and `trigTermRHS`
    have hphi := phiFactor_eq_mul_phiFactorStd hsq hst hsu hsv i₀ hp1
    have hk'_mem : Function.update k i₀ (k i₀ - p) ∈ weakCompositions n (M - p) := by
      rw [mem_weakCompositions, Finset.sum_update_of_mem (Finset.mem_univ i₀),
        Finset.sdiff_singleton_eq_erase]
      have hadd := Finset.add_sum_erase Finset.univ k (Finset.mem_univ i₀)
      omega
    have hsu'_ne : ∀ i, Function.update su i₀ (sq ^ p * su i₀) i ≠ 0 := fun i ↦ by
      by_cases hi : i = i₀
      · simp only [hi, Function.update_self]; exact mul_ne_zero (pow_ne_zero p hsq) (hsu i₀)
      · simp only [Function.update_of_ne hi]; exact hsu i
    have hsv'_ne : ∀ b, Function.update sv i₀ (sq⁻¹ * su i₀) b ≠ 0 := fun b ↦ by
      by_cases hb : b = i₀
      · simp only [hb, Function.update_self]; exact mul_ne_zero (inv_ne_zero hsq) (hsu i₀)
      · simp only [Function.update_of_ne hb]; exact hsv b
    have hterm := symTermV_eq_mul_trigTermRHS hsq hst hsu'_ne hsv'_ne hk'_mem
    have hsu'2 : (fun i ↦ Function.update su i₀ (sq ^ p * su i₀) i ^ 2) =
        Function.update u i₀ ((sq ^ 2) ^ p * u i₀) := by
      funext i; by_cases hi : i = i₀
      · simp only [hi, Function.update_self, mul_pow, hsu2 i₀]
        rw [← pow_mul, mul_comm p 2, pow_mul]
      · simp only [Function.update_of_ne hi, hsu2 i]
    have hsv'2 : (fun b ↦ Function.update sv i₀ (sq⁻¹ * su i₀) b ^ 2) =
        Function.update v i₀ ((sq ^ 2)⁻¹ * u i₀) := by
      funext b; by_cases hb : b = i₀
      · simp only [hb, Function.update_self, mul_pow, inv_pow, hsu2 i₀]
      · simp only [Function.update_of_ne hb]; simpa [hb] using hsv2 b
    rw [hsu'2, hsv'2] at hterm
    rw [show (fun i ↦ su i ^ 2) = u from funext hsu2,
      show (fun b ↦ sv b ^ 2) = Function.update v i₀ z₀ from funext hsv2] at hphi
    rw [hphi, hterm]
    have hMp : (M : ℤ) = (p : ℤ) + ((M - p : ℕ) : ℤ) := by
      have hle : k i₀ ≤ M := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
      omega
    have hst_cancel : st ^ (2 * (M : ℤ)) * (st ^ (-2 * (p : ℤ)) * st ^ (-2 * ((M - p : ℕ) : ℤ))) =
        1 := by
      rw [← zpow_add₀ hst, ← zpow_add₀ hst,
        show 2 * (M : ℤ) + (-2 * (p : ℤ) + -2 * ((M - p : ℕ) : ℤ)) = 0 by linarith, zpow_zero]
    calc _ = (st ^ (2 * (M : ℤ)) * (st ^ (-2 * (p : ℤ)) * st ^ (-2 * ((M - p : ℕ) : ℤ)))) *
          (phiFactorStd (sq ^ 2) (st ^ 2) u (Function.update v i₀ z₀) i₀ p *
            trigTermRHS (sq ^ 2) (st ^ 2) (Function.update u i₀ ((sq ^ 2) ^ p * u i₀))
              (Function.update v i₀ ((sq ^ 2)⁻¹ * u i₀)) (Function.update k i₀ (k i₀ - p))) := by
          ring
      _ = _ := by rw [hst_cancel, one_mul]
  · have hlt : k i₀ < p := not_le.mp hpk
    have hden_ne : symNumV sq 1 su sv k ≠ 0 := by
      rw [symNumV_one_eq_den]
      have hne := symDenV_mixed_ne_zero hsq hq i₀ p hp1 hu0 hv0 huu hvv huv hsu2 hsv2 hsu hsv k
        (Finset.range (k i₀)) fun r hr ↦ by rw [Finset.mem_range] at hr; omega
      have hite_eq : (∏ a : Fin n, ∏ j : Fin n,
          if a = i₀ ∧ j = i₀ then
            ∏ r ∈ Finset.range (k i₀), (sq ^ r * (su j / sv a) - (sq ^ r * (su j / sv a))⁻¹)
          else symQPochhammerNat (su j / sv a) sq (k a)) =
          ∏ a : Fin n, ∏ j : Fin n, symQPochhammerNat (su j / sv a) sq (k a) :=
        Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun j _ ↦ by
          by_cases h : a = i₀ ∧ j = i₀
          · rw [h.1, h.2]; simp [symQPochhammerNat_def]
          · simp [h]
      rwa [hite_eq] at hne
    have han_num : AnalyticAt ℂ (fun x ↦ symNumV sq st su (Function.update sv i₀ x) k) (w z₀) := by
      rw [hw0]; exact analyticAt_symNumV_update hsq hst hsu hsv i₀ k
    have han_den : AnalyticAt ℂ (fun x ↦ symNumV sq 1 su (Function.update sv i₀ x) k) (w z₀) := by
      rw [hw0]; exact analyticAt_symNumV_update hsq one_ne_zero hsu hsv i₀ k
    have hG : AnalyticAt ℂ (fun z ↦
        z⁻¹ * (st ^ (2 * (M : ℤ)) * symTermV sq st su (Function.update sv i₀ (w z)) k)) z₀ :=
      (analyticAt_inv hz₀).fun_mul (analyticAt_const.fun_mul
        ((han_num.fun_comp hwan).fun_div (han_den.fun_comp hwan)
          (by rw [hw0, Function.update_eq_self]; exact hden_ne)))
    have hnz : ∀ᶠ z in nhds z₀, z ≠ 0 := isOpen_ne.mem_nhds hz₀
    have han : AnalyticAt ℂ
        (fun z ↦ z⁻¹ * trigTermRHS (sq ^ 2) (st ^ 2) u (Function.update v i₀ z) k) z₀ :=
      hG.congr (Filter.EventuallyEq.symm
        (hnz.mono fun z hznz ↦ congrArg (z⁻¹ * ·) (hbridge z hznz)))
    exact ⟨han.meromorphicAt,
      le_trans (WithTop.coe_le_coe.mpr (by omega : (-1 : ℤ) ≤ 0)) han.meromorphicOrderAt_nonneg,
      fun h ↦ absurd h hpk, fun _ ↦ han⟩

/-- Lemma 2, eq. `\label{p15}`: residue of `z⁻¹ * trigTermRHS` at the mixed
pole `v_{i₀} = q^{p - 1} u_{i₀}` for `1 ≤ p ≤ k i₀`. -/
theorem lemmap2_residue_v {k : Fin n → ℕ} (hpk : p ≤ k i₀) :
    TauCeti.Contour.residue (fun z ↦ z⁻¹ * trigTermRHS q t u (Function.update v i₀ z) k)
        (q ^ (p - 1) * u i₀) =
      phiFactorStd q t u (Function.update v i₀ (q ^ (p - 1) * u i₀)) i₀ p *
        trigTermRHS q t (Function.update u i₀ (q ^ p * u i₀))
          (Function.update v i₀ (q⁻¹ * u i₀)) (Function.update k i₀ (k i₀ - p)) :=
  (trigTermRHS_mixed_summary hp1 hq0 ht0 hq hu0 hv0 huu hvv huv k).2.2.1 hpk

private theorem trigTermLHS_mixed_summary (k : Fin n → ℕ) :
    let z₀ := q ^ (p - 1) * u i₀
    MeromorphicAt (fun z ↦ z⁻¹ * trigTermLHS q t u (Function.update v i₀ z) k) z₀ ∧
      (-1 : WithTop ℤ) ≤
        meromorphicOrderAt (fun z ↦ z⁻¹ * trigTermLHS q t u (Function.update v i₀ z) k) z₀ ∧
      (p ≤ k i₀ →
        TauCeti.Contour.residue (fun z ↦ z⁻¹ * trigTermLHS q t u (Function.update v i₀ z) k) z₀ =
          phiFactorStd q t u (Function.update v i₀ z₀) i₀ p *
            trigTermLHS q t (Function.update u i₀ (q ^ p * u i₀))
              (Function.update v i₀ (q⁻¹ * u i₀)) (Function.update k i₀ (k i₀ - p))) ∧
      (k i₀ < p →
        AnalyticAt ℂ (fun z ↦ z⁻¹ * trigTermLHS q t u (Function.update v i₀ z) k) z₀) := by
  set z₀ := q ^ (p - 1) * u i₀
  have hz₀ : z₀ ≠ 0 := mul_ne_zero (pow_ne_zero (p - 1) hq0) (hu0 i₀)
  have hL_qPoch_ne : ∀ j : Fin n, ∀ a : Fin n, a ≠ i₀ →
      TauCeti.qPochhammer (u j / v a) q (k j) ≠ 0 := fun j a ha ↦ by
    rw [TauCeti.qPochhammer_ne_zero_iff]; intro r _ heq
    have hsol := q_zpow_div_eq_one' hq0 (hv0 a ha)
      (by simpa using heq : q ^ (-(0 : ℕ) : ℤ) * (u j / v a) * q ^ r = 1)
    simp only [Nat.cast_zero, zero_sub] at hsol; exact huv j a ha (-(r : ℤ)) hsol
  have hL_qPoch_j : ∀ j : Fin n, j ≠ i₀ →
      TauCeti.qPochhammer (u j / z₀) q (k j) ≠ 0 := fun j hj ↦ by
    rw [TauCeti.qPochhammer_ne_zero_iff]; intro r _ heq
    have hsol := q_zpow_div_eq_one' hq0 hz₀
      (by simpa using heq : q ^ (-(0 : ℕ) : ℤ) * (u j / z₀) * q ^ r = 1)
    simp only [Nat.cast_zero, zero_sub, z₀] at hsol
    exact huu j i₀ hj (-(r : ℤ) + ((p - 1 : ℕ) : ℤ)) (by
      rw [hsol, ← zpow_natCast q (p - 1), ← mul_assoc, ← zpow_add₀ hq0])
  have hL_qPoch_red : ∀ S : Finset ℕ, (∀ r ∈ S, r ≠ p - 1) →
      (∏ r ∈ S, (1 - (u i₀ / z₀) * q ^ r)) ≠ 0 := fun S hS ↦
    Finset.prod_ne_zero_iff.mpr fun r hr h0 ↦ by
      have h1 : (u i₀ / z₀) * q ^ r = 1 := (sub_eq_zero.mp h0).symm
      rw [show (u i₀ / z₀) * q ^ r = q ^ ((r : ℤ) - ((p - 1 : ℕ) : ℤ)) by
        dsimp [z₀]; rw [div_mul_eq_div_div_swap, div_self (hu0 i₀), one_div,
          ← zpow_natCast q (p - 1), ← zpow_natCast q r, ← zpow_neg, ← zpow_add₀ hq0,
          neg_add_eq_sub]] at h1
      exact hq _ (by have := hS r hr; omega) h1
  -- Define the `v`-independent part and the `a ≠ i₀` part:
  let C_const : ℂ :=
    (∏ i : Fin n, TauCeti.qPochhammer (q * t) q (k i) / TauCeti.qPochhammer q q (k i)) *
      (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
        TauCeti.qPochhammer (t⁻¹ * q ^ (-(k j : ℤ)) * (u i / u j)) q (k i) /
          TauCeti.qPochhammer (q ^ (-(k j : ℤ)) * (u i / u j)) q (k i)) *
      (∏ a ∈ Finset.univ.erase i₀, ∏ j : Fin n,
        TauCeti.qPochhammer (t * (u j / v a)) q (k j) / TauCeti.qPochhammer (u j / v a) q (k j))
  have hsplit_L : ∀ z : ℂ, trigTermLHS q t u (Function.update v i₀ z) k =
      C_const *
        (∏ j ∈ Finset.univ.erase i₀,
          TauCeti.qPochhammer (t * (u j / z)) q (k j) / TauCeti.qPochhammer (u j / z) q (k j)) *
        (TauCeti.qPochhammer (t * (u i₀ / z)) q (k i₀) / TauCeti.qPochhammer (u i₀ / z) q (k i₀)) :=
    fun z ↦ by
      rw [trigTermLHS_def, ← Finset.mul_prod_erase Finset.univ
        (fun a ↦ ∏ j : Fin n, TauCeti.qPochhammer (t * (u j / Function.update v i₀ z a)) q (k j) /
          TauCeti.qPochhammer (u j / Function.update v i₀ z a) q (k j)) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ
          (fun j ↦ TauCeti.qPochhammer (t * (u j / Function.update v i₀ z i₀)) q (k j) /
            TauCeti.qPochhammer (u j / Function.update v i₀ z i₀) q (k j)) (Finset.mem_univ i₀)]
      simp only [Function.update_self]
      have hrest : (∏ a ∈ Finset.univ.erase i₀, ∏ j : Fin n,
          TauCeti.qPochhammer (t * (u j / Function.update v i₀ z a)) q (k j) /
            TauCeti.qPochhammer (u j / Function.update v i₀ z a) q (k j)) =
          ∏ a ∈ Finset.univ.erase i₀, ∏ j : Fin n,
            TauCeti.qPochhammer (t * (u j / v a)) q (k j) /
              TauCeti.qPochhammer (u j / v a) q (k j) :=
        Finset.prod_congr rfl fun a ha ↦ Finset.prod_congr rfl fun j _ ↦ by
          simp [Finset.ne_of_mem_erase ha]
      rw [hrest]; dsimp [C_const]; ring
  have han_qp : ∀ (c : ℂ) (m : ℕ) (S : Finset ℕ),
      AnalyticAt ℂ (fun z ↦ ∏ r ∈ S, (1 - (c / z) * q ^ r)) z₀ := fun c _ S ↦
    Finset.analyticAt_fun_prod S fun _ _ ↦
      analyticAt_const.sub ((analyticAt_const.div analyticAt_id hz₀).mul analyticAt_const)
  have han_j : AnalyticAt ℂ (fun z ↦ ∏ j ∈ Finset.univ.erase i₀,
      TauCeti.qPochhammer (t * (u j / z)) q (k j) / TauCeti.qPochhammer (u j / z) q (k j)) z₀ :=
    Finset.analyticAt_fun_prod _ fun j hj ↦ by
      simp_rw [TauCeti.qPochhammer_def, ← mul_div_assoc]
      exact (han_qp (t * u j) (k j) _).div (han_qp (u j) (k j) _)
        (by simpa only [TauCeti.qPochhammer_def] using hL_qPoch_j j (Finset.ne_of_mem_erase hj))
  by_cases hpk : p ≤ k i₀
  · let G : ℂ → ℂ := fun z ↦
      C_const *
        (∏ j ∈ Finset.univ.erase i₀,
          TauCeti.qPochhammer (t * (u j / z)) q (k j) / TauCeti.qPochhammer (u j / z) q (k j)) *
        (TauCeti.qPochhammer (t * (u i₀ / z)) q (k i₀) /
          ∏ r ∈ (Finset.range (k i₀)).erase (p - 1), (1 - (u i₀ / z) * q ^ r))
    have hnum_an : AnalyticAt ℂ (fun z ↦ TauCeti.qPochhammer (t * (u i₀ / z)) q (k i₀)) z₀ := by
      simpa only [TauCeti.qPochhammer_def, ← mul_div_assoc] using
        han_qp (t * u i₀) (k i₀) (Finset.range (k i₀))
    have hG : AnalyticAt ℂ G z₀ :=
      (analyticAt_const.mul han_j).mul
        (hnum_an.div (han_qp (u i₀) (k i₀) _)
          (hL_qPoch_red _ fun r hr ↦ (Finset.mem_erase.mp hr).1))
    have hfeq : (fun z ↦ z⁻¹ * trigTermLHS q t u (Function.update v i₀ z) k)
        =ᶠ[nhdsWithin z₀ {z₀}ᶜ] fun z ↦ G z / (z - z₀) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz₀), self_mem_nhdsWithin]
        with z hznz hz_ne
      rw [hsplit_L z]
      have hpmem : p - 1 ∈ Finset.range (k i₀) := Finset.mem_range.mpr (by omega)
      have hfac : TauCeti.qPochhammer (u i₀ / z) q (k i₀) =
          (1 - z₀ / z) * ∏ r ∈ (Finset.range (k i₀)).erase (p - 1), (1 - (u i₀ / z) * q ^ r) := by
        rw [TauCeti.qPochhammer_def, ← Finset.mul_prod_erase (Finset.range (k i₀)) _ hpmem]
        congr 2; dsimp [z₀]; ring
      rw [hfac, show 1 - z₀ / z = (z - z₀) / z by field_simp [hznz]]
      dsimp only [G]; field_simp [hznz, sub_ne_zero.mpr hz_ne]
    have hmero : MeromorphicAt
        (fun z ↦ z⁻¹ * trigTermLHS q t u (Function.update v i₀ z) k) z₀ :=
      (hG.meromorphicAt.div (analyticAt_id.sub analyticAt_const).meromorphicAt).congr hfeq.symm
    have htend : Filter.Tendsto (fun z ↦ (z - z₀) *
        (z⁻¹ * trigTermLHS q t u (Function.update v i₀ z) k))
        (nhdsWithin z₀ {z₀}ᶜ) (nhds (G z₀)) := by
      refine (hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [hfeq, self_mem_nhdsWithin] with z hz hne
      rw [hz, mul_div_cancel₀ _ (sub_ne_zero.mpr hne)]
    refine ⟨hmero, TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul htend,
      fun _ ↦ ?_, fun hlt ↦ absurd hpk (not_le.mpr hlt)⟩
    rw [TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero htend]
    let u' : Fin n → ℂ := fun i ↦ (Function.update v i₀ z₀ i)⁻¹
    let v' : Fin n → ℂ := fun a ↦ (u a)⁻¹
    have hu'0 : ∀ i, u' i ≠ 0 := fun i ↦ by
      by_cases hi : i = i₀
      · simp only [u', hi, Function.update_self]; exact inv_ne_zero hz₀
      · simp only [u', Function.update_of_ne hi]; exact inv_ne_zero (hv0 i hi)
    have hv'0 : ∀ b, b ≠ i₀ → v' b ≠ 0 := fun b _ ↦ inv_ne_zero (hu0 b)
    have hu'u' : ∀ i j, i ≠ j → ∀ m : ℤ, u' i ≠ q ^ m * u' j := by
      intro i j hij m h
      by_cases hi : i = i₀
      · have hj : j ≠ i₀ := fun h' ↦ hij (hi.trans h'.symm)
        simp only [u', hi, Function.update_self, Function.update_of_ne hj, z₀] at h
        exact huv i₀ j hj (-m - ((p - 1 : ℕ) : ℤ)) (by
          have h1 : v j = q ^ m * (q ^ (p - 1) * u i₀) := by
            field_simp [hz₀, hv0 j hj, hu0 i₀] at h; linear_combination h
          rw [h1, ← zpow_natCast q (p - 1), ← mul_assoc, ← mul_assoc, ← zpow_add₀ hq0,
            ← zpow_add₀ hq0, show -m - ((p - 1 : ℕ) : ℤ) + m + ((p - 1 : ℕ) : ℤ) = 0 by ring,
            zpow_zero, one_mul])
      · by_cases hj : j = i₀
        · simp only [u', hj, Function.update_self, Function.update_of_ne hi, z₀] at h
          exact huv i₀ i hi (m - ((p - 1 : ℕ) : ℤ)) (by
            have h1 : q ^ (p - 1) * u i₀ = q ^ m * v i := by
              field_simp [hz₀, hv0 i hi, hu0 i₀] at h; linear_combination h
            have h2 : u i₀ = (q ^ (p - 1))⁻¹ * (q ^ m * v i) := by
              rw [← h1]; field_simp [pow_ne_zero (p - 1) hq0]
            rwa [← zpow_natCast q (p - 1), ← zpow_neg, ← mul_assoc, ← zpow_add₀ hq0,
              neg_add_eq_sub] at h2)
        · simp only [u', Function.update_of_ne hi, Function.update_of_ne hj] at h
          exact hvv j hj i hi hij.symm m (by
            field_simp [hv0 i hi, hv0 j hj] at h; linear_combination h)
    have hv'v' : ∀ a, a ≠ i₀ → ∀ b, b ≠ i₀ → a ≠ b → ∀ m : ℤ, v' a ≠ q ^ m * v' b := by
      intro a _ b _ hab m h
      exact huu b a hab.symm m (by
        simp only [v'] at h; field_simp [hu0 a, hu0 b] at h; linear_combination h)
    have hu'v' : ∀ j, ∀ b, b ≠ i₀ → ∀ m : ℤ, u' j ≠ q ^ m * v' b := by
      intro j b hb m h
      by_cases hj : j = i₀
      · simp only [u', v', hj, Function.update_self, z₀] at h
        exact huu b i₀ hb (m + ((p - 1 : ℕ) : ℤ)) (by
          have h1 : u b = q ^ (p - 1) * q ^ m * u i₀ := by
            field_simp [hz₀, hu0 b, hu0 i₀] at h; linear_combination h
          rw [h1, ← zpow_natCast q (p - 1), mul_comm (q ^ ((p - 1 : ℕ) : ℤ)) (q ^ m),
            ← zpow_add₀ hq0])
      · simp only [u', v', Function.update_of_ne hj] at h
        exact huv b j hj m (by
          field_simp [hv0 j hj, hu0 b] at h; linear_combination h)
    have hres_R := lemmap2_residue_v (u := u') (v := v') (i₀ := i₀) hp1 hq0 ht0 hq
      hu'0 hv'0 hu'u' hv'v' hu'v' hpk
    have hw₀ : q ^ (p - 1) * u' i₀ = (u i₀)⁻¹ := by
      simp only [u', Function.update_self, z₀, mul_inv]
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero (p - 1) hq0), one_mul]
    rw [hw₀] at hres_R
    have hRHS_eq_G : TauCeti.Contour.residue
        (fun w ↦ w⁻¹ * trigTermRHS q t u' (Function.update v' i₀ w) k) (u i₀)⁻¹ = G z₀ := by
      have hswap : ∀ w : ℂ, trigTermRHS q t u' (Function.update v' i₀ w) k =
          trigTermLHS q t (Function.update u i₀ w⁻¹) (Function.update v i₀ z₀) k := fun w ↦ by
        rw [← trigTermLHS_inv_swap]
        congr 1
        · funext a; by_cases ha : a = i₀ <;> simp [v', ha]
        · funext i; simp [u']
      let F_pre : ℂ → ℂ := fun w ↦
        (∏ i : Fin n, TauCeti.qPochhammer (q * t) q (k i) / TauCeti.qPochhammer q q (k i)) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
          TauCeti.qPochhammer (t⁻¹ * q ^ (-(k j : ℤ)) *
            (Function.update u i₀ w⁻¹ i / Function.update u i₀ w⁻¹ j)) q (k i) /
          TauCeti.qPochhammer (q ^ (-(k j : ℤ)) *
            (Function.update u i₀ w⁻¹ i / Function.update u i₀ w⁻¹ j)) q (k i)) *
        (∏ a ∈ Finset.univ.erase i₀, ∏ j : Fin n,
          TauCeti.qPochhammer (t * (Function.update u i₀ w⁻¹ j / v a)) q (k j) /
            TauCeti.qPochhammer (Function.update u i₀ w⁻¹ j / v a) q (k j)) *
        (∏ j ∈ Finset.univ.erase i₀,
          TauCeti.qPochhammer (t * (u j / z₀)) q (k j) / TauCeti.qPochhammer (u j / z₀) q (k j))
      let G' : ℂ → ℂ := fun w ↦
        F_pre w *
          (TauCeti.qPochhammer (t * (w⁻¹ / z₀)) q (k i₀) /
            ∏ r ∈ (Finset.range (k i₀)).erase (p - 1), (1 - (w⁻¹ / z₀) * q ^ r))
      have hG'_val : G' (u i₀)⁻¹ = G z₀ := by
        dsimp only [G', F_pre, G, C_const]
        have huupd : Function.update u i₀ (u i₀)⁻¹⁻¹ = u := by simp
        rw [huupd, inv_inv]
      have hG'_an : AnalyticAt ℂ G' (u i₀)⁻¹ := by
        have hqp_a : ∀ {f : ℂ → ℂ} (m : ℕ), AnalyticAt ℂ f (u i₀)⁻¹ →
            AnalyticAt ℂ (fun w ↦ TauCeti.qPochhammer (f w) q m) (u i₀)⁻¹ := fun _ hf ↦ by
          simp_rw [TauCeti.qPochhammer_def]
          exact Finset.analyticAt_fun_prod _ fun _ _ ↦
            analyticAt_const.sub (hf.mul analyticAt_const)
        have hinv_a : AnalyticAt ℂ (fun w : ℂ ↦ w⁻¹) (u i₀)⁻¹ :=
          analyticAt_inv (inv_ne_zero (hu0 i₀))
        have hupd_a : ∀ i : Fin n, AnalyticAt ℂ (fun w : ℂ ↦ Function.update u i₀ w⁻¹ i) (u i₀)⁻¹ :=
          fun i ↦ by
            by_cases hi : i = i₀
            · simp only [hi, Function.update_self]; exact hinv_a
            · simp only [Function.update_of_ne hi]; exact analyticAt_const
        have hne_u : ∀ i j, i ≠ j →
            TauCeti.qPochhammer (q ^ (-(k j : ℤ)) * (u i / u j)) q (k i) ≠ 0 := fun i j hij ↦ by
          rw [TauCeti.qPochhammer_ne_zero_iff]; intro r _ heq
          exact huu i j hij ((k j : ℤ) - (r : ℤ)) (q_zpow_div_eq_one' hq0 (hu0 j) heq)
        have hF_an : AnalyticAt ℂ F_pre (u i₀)⁻¹ :=
          (((analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ ↦
            Finset.analyticAt_fun_prod _ fun j hj ↦
              (hqp_a _ (analyticAt_const.mul ((hupd_a i).div (hupd_a j) (by
                simp only [inv_inv, Function.update_eq_self]; exact hu0 j)))).div
              (hqp_a _ (analyticAt_const.mul ((hupd_a i).div (hupd_a j) (by
                simp only [inv_inv, Function.update_eq_self]; exact hu0 j))))
              (by simp only [Pi.mul_apply, Pi.div_apply, inv_inv, Function.update_eq_self]
                  exact hne_u i j (Finset.ne_of_mem_erase hj).symm))).mul
            (Finset.analyticAt_fun_prod _ fun a ha ↦ Finset.analyticAt_fun_prod _ fun j _ ↦
              (hqp_a _ (analyticAt_const.mul ((hupd_a j).div analyticAt_const
                (hv0 a (Finset.ne_of_mem_erase ha))))).div
              (hqp_a _ ((hupd_a j).div analyticAt_const (hv0 a (Finset.ne_of_mem_erase ha))))
              (by simp only [Pi.div_apply, inv_inv, Function.update_eq_self]
                  exact hL_qPoch_ne j a (Finset.ne_of_mem_erase ha)))).mul
            analyticAt_const)
        exact hF_an.mul ((hqp_a _ (analyticAt_const.mul (hinv_a.div analyticAt_const hz₀))).div
          (Finset.analyticAt_fun_prod _ fun _ _ ↦
            analyticAt_const.sub ((hinv_a.div analyticAt_const hz₀).mul analyticAt_const))
          (by simpa only [inv_inv] using hL_qPoch_red _ fun r hr ↦ (Finset.mem_erase.mp hr).1))
      have htend' : Filter.Tendsto (fun w ↦ (w - (u i₀)⁻¹) *
          (w⁻¹ * trigTermRHS q t u' (Function.update v' i₀ w) k))
          (nhdsWithin (u i₀)⁻¹ {(u i₀)⁻¹}ᶜ) (nhds (G z₀)) := by
        rw [← hG'_val]
        refine (hG'_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds (inv_ne_zero (hu0 i₀))),
          self_mem_nhdsWithin] with w hwnz hw_ne
        rw [hswap w]
        have hLHS_split : trigTermLHS q t (Function.update u i₀ w⁻¹)
            (Function.update v i₀ z₀) k =
            F_pre w *
              (TauCeti.qPochhammer (t * (w⁻¹ / z₀)) q (k i₀) /
                TauCeti.qPochhammer (w⁻¹ / z₀) q (k i₀)) := by
          rw [trigTermLHS_def]
          have hC_split : (∏ a : Fin n, ∏ j : Fin n,
              TauCeti.qPochhammer
                (t * (Function.update u i₀ w⁻¹ j / Function.update v i₀ z₀ a)) q (k j) /
              TauCeti.qPochhammer
                (Function.update u i₀ w⁻¹ j / Function.update v i₀ z₀ a) q (k j)) =
              (∏ a ∈ Finset.univ.erase i₀, ∏ j : Fin n,
                TauCeti.qPochhammer (t * (Function.update u i₀ w⁻¹ j / v a)) q (k j) /
                  TauCeti.qPochhammer (Function.update u i₀ w⁻¹ j / v a) q (k j)) *
              (∏ j ∈ Finset.univ.erase i₀,
                TauCeti.qPochhammer (t * (u j / z₀)) q (k j) /
                  TauCeti.qPochhammer (u j / z₀) q (k j)) *
              (TauCeti.qPochhammer (t * (w⁻¹ / z₀)) q (k i₀) /
                TauCeti.qPochhammer (w⁻¹ / z₀) q (k i₀)) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
              ← Finset.mul_prod_erase Finset.univ (fun j ↦
                TauCeti.qPochhammer
                  (t * (Function.update u i₀ w⁻¹ j / Function.update v i₀ z₀ i₀)) q (k j) /
                TauCeti.qPochhammer
                  (Function.update u i₀ w⁻¹ j / Function.update v i₀ z₀ i₀) q (k j))
                (Finset.mem_univ i₀)]
            simp only [Function.update_self]
            have hr1 : (∏ a ∈ Finset.univ.erase i₀, ∏ j : Fin n,
                TauCeti.qPochhammer
                  (t * (Function.update u i₀ w⁻¹ j / Function.update v i₀ z₀ a)) q (k j) /
                TauCeti.qPochhammer
                  (Function.update u i₀ w⁻¹ j / Function.update v i₀ z₀ a) q (k j)) =
                ∏ a ∈ Finset.univ.erase i₀, ∏ j : Fin n,
                  TauCeti.qPochhammer (t * (Function.update u i₀ w⁻¹ j / v a)) q (k j) /
                    TauCeti.qPochhammer (Function.update u i₀ w⁻¹ j / v a) q (k j) :=
              Finset.prod_congr rfl fun a ha ↦ Finset.prod_congr rfl fun j _ ↦ by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
            have hr2 : (∏ j ∈ Finset.univ.erase i₀,
                TauCeti.qPochhammer (t * (Function.update u i₀ w⁻¹ j / z₀)) q (k j) /
                  TauCeti.qPochhammer (Function.update u i₀ w⁻¹ j / z₀) q (k j)) =
                ∏ j ∈ Finset.univ.erase i₀,
                  TauCeti.qPochhammer (t * (u j / z₀)) q (k j) /
                    TauCeti.qPochhammer (u j / z₀) q (k j) :=
              Finset.prod_congr rfl fun j hj ↦ by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [hr1, hr2]; ring
          rw [hC_split]; dsimp only [F_pre]; ring
        have hpmem : p - 1 ∈ Finset.range (k i₀) := Finset.mem_range.mpr (by omega)
        have hfac : TauCeti.qPochhammer (w⁻¹ / z₀) q (k i₀) =
            ((w - (u i₀)⁻¹) / w) *
              ∏ r ∈ (Finset.range (k i₀)).erase (p - 1), (1 - (w⁻¹ / z₀) * q ^ r) := by
          rw [TauCeti.qPochhammer_def, ← Finset.mul_prod_erase (Finset.range (k i₀)) _ hpmem]
          congr 1; dsimp [z₀]; field_simp [hwnz, hu0 i₀, pow_ne_zero (p - 1) hq0]
        rw [hLHS_split, hfac]
        dsimp only [G']
        set F0 := F_pre w
        set N0 := TauCeti.qPochhammer (t * (w⁻¹ / z₀)) q (k i₀)
        set D0 := ∏ r ∈ (Finset.range (k i₀)).erase (p - 1), (1 - (w⁻¹ / z₀) * q ^ r)
        change F0 * (N0 / D0) =
          (w - (u i₀)⁻¹) * (w⁻¹ * (F0 * (N0 / (((w - (u i₀)⁻¹) / w) * D0))))
        have hsub : w - (u i₀)⁻¹ ≠ 0 := sub_ne_zero.mpr hw_ne
        field_simp [hwnz, hsub]
      have hmero' := (trigTermRHS_mixed_summary (u := u') (v := v') (i₀ := i₀) hp1 hq0 ht0 hq
        hu'0 hv'0 hu'u' hv'v' hu'v' k).1
      rw [hw₀] at hmero'
      exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero' htend'
    rw [← hRHS_eq_G, hres_R]
    have hv'_upd : Function.update v' i₀ (u i₀)⁻¹ = v' := by simp [v']
    have hphi_eq : phiFactorStd q t u' (Function.update v' i₀ (u i₀)⁻¹) i₀ p =
        phiFactorStd q t u (Function.update v i₀ z₀) i₀ p := by
      rw [hv'_upd, ← phiFactorStd_inv_swap q t u (Function.update v i₀ z₀) i₀ p]
    have hterm_eq : trigTermRHS q t (Function.update u' i₀ (q ^ p * u' i₀))
          (Function.update v' i₀ (q⁻¹ * u' i₀)) (Function.update k i₀ (k i₀ - p)) =
        trigTermLHS q t (Function.update u i₀ (q ^ p * u i₀))
          (Function.update v i₀ (q⁻¹ * u i₀)) (Function.update k i₀ (k i₀ - p)) := by
      rw [← trigTermLHS_inv_swap]
      have ha_eq : (fun i ↦ (Function.update v' i₀ (q⁻¹ * u' i₀) i)⁻¹) =
          Function.update u i₀ (q ^ p * u i₀) := by
        funext i; by_cases hi : i = i₀
        · rw [hi]; simp only [Function.update_self, v', u', z₀, mul_inv, inv_inv]
          have hqp : q ^ p = q * q ^ (p - 1) := by
            nth_rw 1 [show p = (p - 1) + 1 by omega]; rw [pow_succ']
          rw [hqp]; field_simp [hq0, hu0 i₀, pow_ne_zero (p - 1) hq0]
        · simp [v', Function.update_of_ne hi]
      have hb_eq : (fun a ↦ (Function.update u' i₀ (q ^ p * u' i₀) a)⁻¹) =
          Function.update v i₀ (q⁻¹ * u i₀) := by
        funext a; by_cases ha : a = i₀
        · rw [ha]; simp only [Function.update_self, u', z₀, mul_inv, inv_inv]
          have hqp : q ^ p = q * q ^ (p - 1) := by
            nth_rw 1 [show p = (p - 1) + 1 by omega]; rw [pow_succ']
          rw [hqp]; field_simp [hq0, hu0 i₀, pow_ne_zero (p - 1) hq0]
        · simp [u', Function.update_of_ne ha]
      rw [ha_eq, hb_eq]
    rw [hphi_eq, hterm_eq]
  · have hlt : k i₀ < p := not_le.mp hpk
    have han : AnalyticAt ℂ (fun z ↦ z⁻¹ * trigTermLHS q t u (Function.update v i₀ z) k) z₀ := by
      simp_rw [hsplit_L]
      refine (analyticAt_inv hz₀).mul ((analyticAt_const.mul han_j).mul ?_)
      simp_rw [TauCeti.qPochhammer_def, ← mul_div_assoc]
      exact (han_qp (t * u i₀) (k i₀) _).div (han_qp (u i₀) (k i₀) _)
        (hL_qPoch_red _ fun r hr ↦ by rw [Finset.mem_range] at hr; omega)
    exact ⟨han.meromorphicAt,
      le_trans (WithTop.coe_le_coe.mpr (by omega : (-1 : ℤ) ≤ 0)) han.meromorphicOrderAt_nonneg,
      fun h ↦ absurd h hpk, fun _ ↦ han⟩

/-- Lemma 2, eq. `\label{p15a}`: residue of `z⁻¹ * trigTermLHS` at the mixed
pole `v_{i₀} = q^{p - 1} u_{i₀}` for `1 ≤ p ≤ k i₀`. -/
theorem lemmap2_residue_u {k : Fin n → ℕ} (hpk : p ≤ k i₀) :
    TauCeti.Contour.residue (fun z ↦ z⁻¹ * trigTermLHS q t u (Function.update v i₀ z) k)
        (q ^ (p - 1) * u i₀) =
      phiFactorStd q t u (Function.update v i₀ (q ^ (p - 1) * u i₀)) i₀ p *
        trigTermLHS q t (Function.update u i₀ (q ^ p * u i₀))
          (Function.update v i₀ (q⁻¹ * u i₀)) (Function.update k i₀ (k i₀ - p)) :=
  (trigTermLHS_mixed_summary hp1 hq0 ht0 hq hu0 hv0 huu hvv huv k).2.2.1 hpk

/-- Summed mixed-pole residue recursion: for `1 ≤ p ≤ M`, the residue of
`z⁻¹ * (trigSumLHS - trigSumRHS)` at `v_{i₀} = q^{p - 1} u_{i₀}` equals
`phiFactorStd * (trigSumLHS - trigSumRHS)` at degree `M - p` and shifted tuples `(u*, v*)`. -/
theorem residue_trigDiff_mixed {M : ℕ} (hpM : p ≤ M) :
    TauCeti.Contour.residue
        (fun z ↦ z⁻¹ *
          (trigSumLHS q t M u (Function.update v i₀ z) -
            trigSumRHS q t M u (Function.update v i₀ z)))
        (q ^ (p - 1) * u i₀) =
      phiFactorStd q t u (Function.update v i₀ (q ^ (p - 1) * u i₀)) i₀ p *
        (trigSumLHS q t (M - p) (Function.update u i₀ (q ^ p * u i₀))
            (Function.update v i₀ (q⁻¹ * u i₀)) -
          trigSumRHS q t (M - p) (Function.update u i₀ (q ^ p * u i₀))
            (Function.update v i₀ (q⁻¹ * u i₀))) := by
  set z₀ := q ^ (p - 1) * u i₀
  have hL := fun k ↦ trigTermLHS_mixed_summary hp1 hq0 ht0 hq hu0 hv0 huu hvv huv k
  have hR := fun k ↦ trigTermRHS_mixed_summary hp1 hq0 ht0 hq hu0 hv0 huu hvv huv k
  have hsum_fn : (fun z ↦ z⁻¹ * (trigSumLHS q t M u (Function.update v i₀ z) -
        trigSumRHS q t M u (Function.update v i₀ z))) =
      (∑ k ∈ weakCompositions n M, fun z ↦ z⁻¹ * trigTermLHS q t u (Function.update v i₀ z) k) -
      (∑ k ∈ weakCompositions n M, fun z ↦ z⁻¹ * trigTermRHS q t u (Function.update v i₀ z) k) := by
    funext z
    simp only [trigSumLHS_def, trigSumRHS_def, Pi.sub_apply, Finset.sum_apply, ← Finset.mul_sum,
      mul_sub]
  have hmL := (meromorphicOrderAt_sum_ge' (weakCompositions n M) (z₀ := z₀) (m := -1)
    fun k _ ↦ ⟨(hL k).1, (hL k).2.1⟩).1
  have hmR := (meromorphicOrderAt_sum_ge' (weakCompositions n M) (z₀ := z₀) (m := -1)
    fun k _ ↦ ⟨(hR k).1, (hR k).2.1⟩).1
  rw [hsum_fn, TauCeti.Contour.residue_sub hmL hmR,
    TauCeti.Contour.residue_sum _ (fun k _ ↦ (hL k).1),
    TauCeti.Contour.residue_sum _ (fun k _ ↦ (hR k).1)]
  have hres_sum : ∀ (F : (Fin n → ℕ) → ℂ) (G : (Fin n → ℕ) → ℂ),
      (∀ k ∈ weakCompositions n M, p ≤ k i₀ → F k = G (Function.update k i₀ (k i₀ - p))) →
      (∀ k ∈ weakCompositions n M, k i₀ < p → F k = 0) →
      ∑ k ∈ weakCompositions n M, F k = ∑ k ∈ weakCompositions n (M - p), G k := by
    intro F G hge hlt
    rw [← Finset.sum_filter_add_sum_filter_not (weakCompositions n M) (fun k ↦ p ≤ k i₀),
      Finset.sum_eq_zero (s := (weakCompositions n M).filter fun k ↦ ¬p ≤ k i₀) fun k hk ↦ by
        rcases Finset.mem_filter.mp hk with ⟨hkm, hnot⟩
        exact hlt k hkm (not_le.mp hnot), add_zero,
      sum_weakCompositions_filter_le_coord i₀ hpM]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : Function.update k i₀ (k i₀ + p) ∈ weakCompositions n M := by
      rw [mem_weakCompositions] at hk ⊢
      rw [Finset.sum_update_of_mem (Finset.mem_univ i₀), Finset.sdiff_singleton_eq_erase]
      have hadd := Finset.add_sum_erase Finset.univ k (Finset.mem_univ i₀)
      omega
    rw [hge _ hk' (by simp), Function.update_idem, Function.update_self, Nat.add_sub_cancel,
      Function.update_eq_self]
  rw [hres_sum _ (fun k ↦ phiFactorStd q t u (Function.update v i₀ z₀) i₀ p *
        trigTermLHS q t (Function.update u i₀ (q ^ p * u i₀))
          (Function.update v i₀ (q⁻¹ * u i₀)) k)
      (fun k _ hpk ↦ (hL k).2.2.1 hpk)
      (fun k _ hlt ↦ TauCeti.Contour.residue_eq_zero_of_analyticAt ((hL k).2.2.2 hlt)),
    hres_sum _ (fun k ↦ phiFactorStd q t u (Function.update v i₀ z₀) i₀ p *
        trigTermRHS q t (Function.update u i₀ (q ^ p * u i₀))
          (Function.update v i₀ (q⁻¹ * u i₀)) k)
      (fun k _ hpk ↦ (hR k).2.2.1 hpk)
      (fun k _ hlt ↦ TauCeti.Contour.residue_eq_zero_of_analyticAt ((hR k).2.2.2 hlt)),
    ← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, ← trigSumLHS_def, ← trigSumRHS_def]

/-- Non-negative meromorphic order of `trigSumLHS - trigSumRHS` at a mixed pole
`v_{i₀} = q^{p - 1} u_{i₀}` when the residue vanishes (or when `M < p`). -/
theorem mixed_nonneg_order_of_res_zero {M : ℕ}
    (hres : p ≤ M →
      trigSumLHS q t (M - p) (Function.update u i₀ (q ^ p * u i₀))
          (Function.update v i₀ (q⁻¹ * u i₀)) =
        trigSumRHS q t (M - p) (Function.update u i₀ (q ^ p * u i₀))
          (Function.update v i₀ (q⁻¹ * u i₀))) :
    MeromorphicAt (fun z ↦ trigSumLHS q t M u (Function.update v i₀ z) -
        trigSumRHS q t M u (Function.update v i₀ z)) (q ^ (p - 1) * u i₀) ∧
      0 ≤ meromorphicOrderAt (fun z ↦ trigSumLHS q t M u (Function.update v i₀ z) -
        trigSumRHS q t M u (Function.update v i₀ z)) (q ^ (p - 1) * u i₀) := by
  set z₀ := q ^ (p - 1) * u i₀
  have hz₀ : z₀ ≠ 0 := mul_ne_zero (pow_ne_zero (p - 1) hq0) (hu0 i₀)
  have hL := fun k ↦ trigTermLHS_mixed_summary hp1 hq0 ht0 hq hu0 hv0 huu hvv huv k
  have hR := fun k ↦ trigTermRHS_mixed_summary hp1 hq0 ht0 hq hu0 hv0 huu hvv huv k
  let D : ℂ → ℂ := fun z ↦
    trigSumLHS q t M u (Function.update v i₀ z) - trigSumRHS q t M u (Function.update v i₀ z)
  have hsum_fn : (fun z ↦ z⁻¹ * D z) =
      (∑ k ∈ weakCompositions n M, fun z ↦ z⁻¹ * trigTermLHS q t u (Function.update v i₀ z) k) -
      (∑ k ∈ weakCompositions n M, fun z ↦ z⁻¹ * trigTermRHS q t u (Function.update v i₀ z) k) := by
    funext z
    simp only [D, trigSumLHS_def, trigSumRHS_def, Pi.sub_apply, Finset.sum_apply, ← Finset.mul_sum,
      mul_sub]
  have hdL := meromorphicOrderAt_sum_ge' (weakCompositions n M) (z₀ := z₀) (m := -1)
    fun k _ ↦ ⟨(hL k).1, (hL k).2.1⟩
  have hdR := meromorphicOrderAt_sum_ge' (weakCompositions n M) (z₀ := z₀) (m := -1)
    fun k _ ↦ ⟨(hR k).1, (hR k).2.1⟩
  have hm_zD : MeromorphicAt (fun z ↦ z⁻¹ * D z) z₀ := by
    rw [hsum_fn]; exact hdL.1.sub hdR.1
  have hord_zD : (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ z⁻¹ * D z) z₀ := by
    have hsum_diff : (fun z ↦ z⁻¹ * D z) = ∑ k ∈ weakCompositions n M,
        fun z ↦ z⁻¹ * trigTermLHS q t u (Function.update v i₀ z) k +
          (-(z⁻¹ * trigTermRHS q t u (Function.update v i₀ z) k)) := by
      funext z
      simp only [D, trigSumLHS_def, trigSumRHS_def, Finset.sum_apply, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    rw [hsum_diff]
    refine (meromorphicOrderAt_sum_ge' (weakCompositions n M) (z₀ := z₀) (m := -1) fun k _ ↦ ?_).2
    have hneg_eq : (fun z ↦ -(z⁻¹ * trigTermRHS q t u (Function.update v i₀ z) k)) =
        (fun _ ↦ (-1 : ℂ)) * fun z ↦ z⁻¹ * trigTermRHS q t u (Function.update v i₀ z) k := by
      funext z; simp
    have hm_neg : MeromorphicAt (fun z ↦ -(z⁻¹ * trigTermRHS q t u (Function.update v i₀ z) k))
        z₀ := (hR k).1.neg
    have hord_neg : (-1 : WithTop ℤ) ≤
        meromorphicOrderAt (fun z ↦ -(z⁻¹ * trigTermRHS q t u (Function.update v i₀ z) k)) z₀ := by
      rw [hneg_eq, meromorphicOrderAt_mul analyticAt_const.meromorphicAt (hR k).1,
        analyticAt_const.meromorphicOrderAt_eq,
        (analyticAt_const (v := (-1 : ℂ))).analyticOrderAt_eq_zero.mpr (by norm_num),
        ENat.map_zero]
      simpa using (hR k).2.1
    exact ⟨(hL k).1.add hm_neg,
      le_trans (le_min (hL k).2.1 hord_neg) (meromorphicOrderAt_add (hL k).1 hm_neg)⟩
  have hres0 : TauCeti.Contour.residue (fun z ↦ z⁻¹ * D z) z₀ = 0 := by
    by_cases hpM : p ≤ M
    · rw [residue_trigDiff_mixed hp1 hq0 ht0 hq hu0 hv0 huu hvv huv hpM, hres hpM, sub_self,
        mul_zero]
    · have hMlt : M < p := not_le.mp hpM
      rw [hsum_fn, TauCeti.Contour.residue_sub hdL.1 hdR.1,
        TauCeti.Contour.residue_sum _ (fun k _ ↦ (hL k).1),
        TauCeti.Contour.residue_sum _ (fun k _ ↦ (hR k).1),
        Finset.sum_eq_zero fun k hk ↦ by
          have hklt : k i₀ < p := lt_of_le_of_lt
            (by rw [mem_weakCompositions] at hk
                exact hk ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
            hMlt
          exact TauCeti.Contour.residue_eq_zero_of_analyticAt ((hL k).2.2.2 hklt),
        Finset.sum_eq_zero fun k hk ↦ by
          have hklt : k i₀ < p := lt_of_le_of_lt
            (by rw [mem_weakCompositions] at hk
                exact hk ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
            hMlt
          exact TauCeti.Contour.residue_eq_zero_of_analyticAt ((hR k).2.2.2 hklt), sub_self]
  have hord_zD0 : 0 ≤ meromorphicOrderAt (fun z ↦ z⁻¹ * D z) z₀ := by
    rcases eq_or_ne (meromorphicOrderAt (fun z ↦ z⁻¹ * D z) z₀) ⊤ with htop | htop
    · rw [htop]; exact le_top
    · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp htop
      have hm1 : -1 ≤ m := by rw [← WithTop.coe_le_coe, hm]; exact hord_zD
      rcases eq_or_lt_of_le hm1 with rfl | hgt
      · have hres_eq :=
          TauCeti.Contour.residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one hm.symm
        rw [hres0] at hres_eq
        exact absurd hres_eq.symm (hm_zD.meromorphicTrailingCoeffAt_ne_zero htop)
      · rw [← hm]; exact WithTop.coe_le_coe.mpr (by omega)
  have hD_eq : D =ᶠ[nhdsWithin z₀ {z₀}ᶜ] fun z ↦ z * (z⁻¹ * D z) := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz₀)] with z hznz
    rw [mul_inv_cancel_left₀ hznz]
  have hm_D : MeromorphicAt D z₀ := (analyticAt_id.meromorphicAt.mul hm_zD).congr hD_eq.symm
  have hord_D : 0 ≤ meromorphicOrderAt D z₀ := by
    rw [meromorphicOrderAt_congr hD_eq]
    change 0 ≤ meromorphicOrderAt (id * fun z ↦ z⁻¹ * D z) z₀
    rw [meromorphicOrderAt_mul analyticAt_id.meromorphicAt hm_zD,
      analyticAt_id.meromorphicOrderAt_eq, analyticAt_id.analyticOrderAt_eq_zero.mpr hz₀,
      ENat.map_zero]
    simpa using hord_zD0
  exact ⟨hm_D, hord_D⟩

end MixedResidues

/-- Counterexample to the literal formula `\label{p15b}` (`phiFactorPaper`) in Lemma 2: at
`n = 1, p = 1, sq = 2, st = 3, su = 1, sv = 1, k = 1`, the residue of
`z⁻¹ * (st ^ (-2) * trigTermRHS)` at `z = 1` equals `phiFactor * 1 = -280 / 27`, whereas
`phiFactorPaper * 1 = -5005 / 108 ≠ -280 / 27`. -/
theorem phiFactorPaper_not_lemmap2 :
    let sq : ℂ := 2
    let st : ℂ := 3
    let su : Fin 1 → ℂ := fun _ ↦ 1
    let sv : Fin 1 → ℂ := fun _ ↦ 1
    let k : Fin 1 → ℕ := fun _ ↦ 1
    TauCeti.Contour.residue
        (fun z ↦ z⁻¹ * ((st ^ 2)⁻¹ * trigTermRHS (sq ^ 2) (st ^ 2) (fun _ ↦ 1) (fun _ ↦ z) k)) 1 =
        phiFactor sq st su sv 0 1 ∧
      phiFactor sq st su sv 0 1 = -(280 : ℂ) / 27 ∧
      phiFactorPaper sq st su sv 0 1 = -(5005 : ℂ) / 108 ∧
      TauCeti.Contour.residue
        (fun z ↦ z⁻¹ * ((st ^ 2)⁻¹ * trigTermRHS (sq ^ 2) (st ^ 2) (fun _ ↦ 1) (fun _ ↦ z) k)) 1 ≠
        phiFactorPaper sq st su sv 0 1 := by
  dsimp only
  have hq : ∀ m : ℤ, m ≠ 0 → ((2 : ℂ) ^ 2) ^ m ≠ 1 := fun m hm h ↦ by
    have hnorm := congrArg (‖·‖) h
    simp only [norm_zpow, norm_pow, Complex.norm_ofNat, norm_one] at hnorm
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · have : ((2 : ℝ) ^ 2) ^ m < 1 := zpow_lt_one_of_neg₀ (by norm_num) hlt
      linarith
    · have : (1 : ℝ) < ((2 : ℝ) ^ 2) ^ m := one_lt_zpow₀ (by norm_num) hgt
      linarith
  have hres := lemmap2_residue_v (q := (2 : ℂ) ^ 2) (t := (3 : ℂ) ^ 2)
    (u := fun _ : Fin 1 ↦ (1 : ℂ)) (v := fun _ : Fin 1 ↦ (1 : ℂ)) (i₀ := (0 : Fin 1)) (p := 1)
    (k := fun _ ↦ 1) (le_refl 1) (by norm_num) (by norm_num) hq (fun _ ↦ one_ne_zero)
    (fun b hb ↦ absurd (Fin.eq_zero b) hb) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (fun a ha ↦ absurd (Fin.eq_zero a) ha) (fun _ b hb ↦ absurd (Fin.eq_zero b) hb) (le_refl 1)
  have hupd_z : ∀ z : ℂ, Function.update (fun _ : Fin 1 ↦ (1 : ℂ)) 0 z = fun _ ↦ z := fun z ↦
    funext fun i ↦ by rw [Fin.eq_zero i, Function.update_self]
  have hupd_k : Function.update (fun _ : Fin 1 ↦ 1) 0 0 = 0 :=
    funext fun i ↦ by rw [Fin.eq_zero i, Function.update_self]; rfl
  simp only [Nat.sub_self, pow_zero, hupd_z, hupd_k, trigTermRHS_zero, mul_one] at hres
  have hres_mul : TauCeti.Contour.residue
      (fun z ↦ z⁻¹ * (((3 : ℂ) ^ 2)⁻¹ *
        trigTermRHS ((2 : ℂ) ^ 2) ((3 : ℂ) ^ 2) (fun _ : Fin 1 ↦ 1) (fun _ ↦ z) (fun _ ↦ 1))) 1 =
      ((3 : ℂ) ^ 2)⁻¹ *
        phiFactorStd ((2 : ℂ) ^ 2) ((3 : ℂ) ^ 2)
          (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) (0 : Fin 1) 1 := by
    rw [show (fun z : ℂ ↦ z⁻¹ * (((3 : ℂ) ^ 2)⁻¹ *
        trigTermRHS ((2 : ℂ) ^ 2) ((3 : ℂ) ^ 2) (fun _ : Fin 1 ↦ 1) (fun _ ↦ z) (fun _ ↦ 1))) =
      fun z ↦ ((3 : ℂ) ^ 2)⁻¹ *
        (z⁻¹ * trigTermRHS ((2 : ℂ) ^ 2) ((3 : ℂ) ^ 2)
          (fun _ : Fin 1 ↦ 1) (fun _ ↦ z) (fun _ ↦ 1)) by
      funext z; ring, TauCeti.Contour.residue_const_mul, hres]
  have hphi_val : phiFactor (2 : ℂ) 3 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) (0 : Fin 1) 1 =
      -(280 : ℂ) / 27 := by
    have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by
      ext i; simp [Fin.eq_zero i]
    simp only [phiFactor_def, herase, Finset.prod_empty, mul_one, Nat.cast_one, sub_self,
      zpow_zero, Nat.sub_self, symQPochhammerNat_def, Finset.prod_range_succ,
      Finset.prod_range_zero, pow_zero, pow_one]
    norm_num
  have hpaper_val :
      phiFactorPaper (2 : ℂ) 3 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) (0 : Fin 1) 1 =
        -(5005 : ℂ) / 108 := by
    have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by
      ext i; simp [Fin.eq_zero i]
    simp only [phiFactorPaper_def, herase, Finset.prod_empty, mul_one, Nat.sub_self,
      symQPochhammerNat_def, Finset.prod_range_succ,
      Finset.prod_range_zero, pow_zero, pow_one]
    norm_num
  have hbridge : phiFactor (2 : ℂ) 3 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) (0 : Fin 1) 1 =
      ((3 : ℂ) ^ 2)⁻¹ *
        phiFactorStd ((2 : ℂ) ^ 2) ((3 : ℂ) ^ 2)
          (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) (0 : Fin 1) 1 := by
    have h := phiFactor_eq_mul_phiFactorStd (sq := (2 : ℂ)) (st := 3) (by norm_num) (by norm_num)
      (su := fun _ : Fin 1 ↦ 1) (sv := fun _ : Fin 1 ↦ 1) (fun _ ↦ one_ne_zero)
      (fun _ ↦ one_ne_zero) (0 : Fin 1) (le_refl 1)
    simpa only [one_pow, Nat.cast_one, mul_one, show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg,
      zpow_natCast] using h
  refine ⟨hres_mul.trans hbridge.symm, hphi_val, hpaper_val, ?_⟩
  rw [hres_mul, ← hbridge, hphi_val, hpaper_val]; norm_num

end Lemma2Complex

end Papers.arxiv_2303_07350

end
