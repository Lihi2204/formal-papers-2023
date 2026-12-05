module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crampé, Julien Gaboriaud, Loïc
   Poulain d’Andecy, Luc Vinet, "Matrix elements of SO(3) in sl3 representations as bispectral
   multivariate functions", arXiv:2308.12809, https://arxiv.org/abs/2308.12809, DOI:
   https://doi.org/10.1063/5.0173787. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12809.KrawtchoukRot
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Krawtchouk Identification, Orthogonality, Limit, and Symmetry (`arXiv:2308.12809v2`)

Formalizes the three-term recurrence, identification of `ρ_φ` with Krawtchouk polynomials,
orthogonality, small-`p` limit, Proposition 4, and Krawtchouk symmetry (with counterexample to the
misstated Section 7.1 formula and corrected identity) of Crampé–Gaboriaud–Poulain d'Andecy–Vinet
(`rotation-su3_v2.tex`) under standard Lean axioms.
-/

namespace Papers.arxiv_2308_12809

open scoped Matrix BigOperators
open Matrix Finset Polynomial

public section
noncomputable section

private def krawGen (N n : ℕ) (p : ℝ) : Polynomial ℝ :=
  (1 + C (1 - 1 / p) * X) ^ n * (1 + X) ^ (N - n)

private theorem d21_22_eq {w : Sl3Weight} (Λ : Sl3GTPattern w) :
    Λ.d21_22 = Λ.k21 + (w.b - Λ.k22) := rfl
private lemma ite_of_pos {α : Type*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hc => absurd h hc
private lemma ite_of_neg {α : Type*} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hc => absurd hc h
private lemma dite_of_pos {α : Type*} {p : Prop} [Decidable p] (h : p)
    (a : p → α) (b : ¬p → α) : (if hp : p then a hp else b hp) = a h := by
  split_ifs; rfl
private lemma dite_of_neg {α : Type*} {p : Prop} [Decidable p] (h : ¬p)
    (a : p → α) (b : ¬p → α) : (if hp : p then a hp else b hp) = b h := by
  split_ifs; rfl
private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  rw [← Polynomial.lcoeff_apply, map_sum]; rfl

/-- Three-term Krawtchouk recurrence for `ρ_φ` arising from `g = H` (eq. `eq:KK`, lines 598–601). -/
theorem rhoMat_recurrence_KK (w : Sl3Weight) (φ : ℝ) (Λ' Λ : Sl3GTPattern w) :
    (2 * Λ'.l11 - Λ'.l21 - Λ'.l22) * rhoMat w φ Λ' Λ =
      -2 * Real.cos φ * Real.sin φ * (Λ.l21 - Λ.l11) * (Λ.l11 - Λ.l22 + 1) *
        (if h : Λ.k11 + 1 ≤ Λ.d21_22 then
          rhoMat w φ Λ' ⟨Λ.k21, Λ.k22, Λ.k11 + 1, Λ.hk21, Λ.hk22, h⟩ else 0) +
      (Real.cos φ ^ 2 - Real.sin φ ^ 2) * (2 * Λ.l11 - Λ.l21 - Λ.l22) * rhoMat w φ Λ' Λ -
      2 * Real.cos φ * Real.sin φ *
        (if h : 1 ≤ Λ.k11 then
          rhoMat w φ Λ' ⟨Λ.k21, Λ.k22, Λ.k11 - 1, Λ.hk21, Λ.hk22,
            by have := Λ.hk11; omega⟩ else 0) := by
  have hsl2 := rhoMat_intertwine_sl2 w φ
  have hH : (gtMat w 0 0 - gtMat w 1 1) * rhoMat w φ =
      rhoMat w φ * (psiGtMat w (rotZ φ) 0 0 - psiGtMat w (rotZ φ) 1 1) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, hsl2.1, hsl2.2.1]
  rw [psiGtMat_rotZ_H] at hH
  have hent := congrArg (fun M => M Λ' Λ) hH
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, (gtMat_diag_mul w φ 0 Λ' Λ).1,
    (gtMat_diag_mul w φ 0 Λ' Λ).2, (gtMat_diag_mul w φ 1 Λ' Λ).1,
    (gtMat_diag_mul w φ 1 Λ' Λ).2] at hent
  have h01 : (rhoMat w φ * gtMat w 0 1) Λ' Λ = (Λ.l21 - Λ.l11) * (Λ.l11 - Λ.l22 + 1) *
      (if h : Λ.k11 + 1 ≤ Λ.d21_22 then
        rhoMat w φ Λ' ⟨Λ.k21, Λ.k22, Λ.k11 + 1, Λ.hk21, Λ.hk22, h⟩ else 0) := by
    rw [Matrix.mul_apply, sum_k11_eq Λ.k21 Λ.k22 (Λ.k11 + 1) _ fun b hb => by
      rw [gtMat_def]; dsimp only; split_ifs; simp]
    by_cases hle : Λ.k11 + 1 ≤ Λ.d21_22
    · rw [dite_of_pos ⟨Λ.hk21, Λ.hk22, hle⟩, dite_of_pos hle, gtMat_def]; dsimp only
      rw [ite_of_pos ⟨rfl, rfl, rfl⟩]; ring
    · rw [dite_of_neg fun h => hle h.2.2, dite_of_neg hle, mul_zero]
  have h10 : (rhoMat w φ * gtMat w 1 0) Λ' Λ = if h : 1 ≤ Λ.k11 then
      rhoMat w φ Λ' ⟨Λ.k21, Λ.k22, Λ.k11 - 1, Λ.hk21, Λ.hk22,
        by have := Λ.hk11; omega⟩ else 0 := by
    rw [Matrix.mul_apply]; split_ifs with h1
    · rw [sum_k11_eq Λ.k21 Λ.k22 (Λ.k11 - 1) _ fun b hb => by
        rw [gtMat_def]; dsimp only; split_ifs with hc
        · exact absurd ⟨hc.1, hc.2.1, by omega⟩ hb
        · simp]
      rw [dite_of_pos ⟨Λ.hk21, Λ.hk22, by have := Λ.hk11; omega⟩, gtMat_def]; dsimp only
      rw [ite_of_pos ⟨rfl, rfl, Nat.sub_add_cancel h1⟩, mul_one]
    · exact Finset.sum_eq_zero fun b _ => by
        rw [gtMat_def]; dsimp only; split_ifs <;> first | omega | simp
  have hL : gtMat w 0 0 Λ' Λ' - gtMat w 1 1 Λ' Λ' = 2 * Λ'.l11 - Λ'.l21 - Λ'.l22 := by
    simp [gtMat_def]; ring
  have hR : gtMat w 0 0 Λ Λ - gtMat w 1 1 Λ Λ = 2 * Λ.l11 - Λ.l21 - Λ.l22 := by
    simp [gtMat_def]; ring
  rw [h01, h10] at hent
  linear_combination hent - rhoMat w φ Λ' Λ * hL +
    (Real.cos φ ^ 2 - Real.sin φ ^ 2) * rhoMat w φ Λ' Λ * hR

/-! ### Identification with Krawtchouk Polynomials, Orthogonality, Limit & Symmetry -/

private lemma ascPochhammer_eval_neg_nat {m k : ℕ} (h : k ≤ m) :
    (ascPochhammer ℝ k).eval (-(m : ℝ)) =
      (-1 : ℝ) ^ k * ((m.factorial : ℝ) / ((m - k).factorial : ℝ)) := by
  induction k with
  | zero => simp [Nat.factorial_ne_zero]
  | succ j ih =>
    have hj : j ≤ m := Nat.le_of_succ_le h
    rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, ih hj]
    have hfac : ((m - j).factorial : ℝ) = ((m - j : ℕ) : ℝ) * ((m - (j + 1)).factorial : ℝ) := by
      conv_lhs => rw [show m - j = (m - (j + 1)) + 1 by omega, Nat.factorial_succ]
      rw [Nat.cast_mul, show ((m - (j + 1) + 1 : ℕ) : ℝ) =
        ((m - j : ℕ) : ℝ) by exact_mod_cast (by omega)]
    rw [hfac, show -(m : ℝ) + (j : ℝ) = -((m - j : ℕ) : ℝ) by rw [Nat.cast_sub hj]; ring, pow_succ]
    field_simp [Nat.cast_ne_zero.mpr (show m - j ≠ 0 by omega),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
    rw [div_self (Nat.cast_ne_zero.mpr (show m - j ≠ 0 by omega))]

private lemma krawtchouk_coeff_eq {N n x k : ℕ} (hn : n ≤ N) (hx : x ≤ N) (p : ℝ) :
    (N.choose x : ℝ) *
      Hypergeometric.generalizedCoeff ![-(n : ℝ), -(x : ℝ)] ![-(N : ℝ)] (1 / p) k =
      if k ≤ x then (n.choose k : ℝ) * ((N - k).choose (x - k) : ℝ) * (-1 / p) ^ k else 0 := by
  by_cases hkx : k ≤ x
  · rw [ite_of_pos hkx]
    by_cases hkn : k ≤ n
    · rw [Hypergeometric.generalizedCoeff_def]
      simp only [Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [ascPochhammer_eval_neg_nat hkn, ascPochhammer_eval_neg_nat hkx,
        ascPochhammer_eval_neg_nat (le_trans hkn hn), choose_eq_fact_div hkn,
        choose_eq_fact_div hx, choose_eq_fact_div (show x - k ≤ N - k by omega),
        show N - k - (x - k) = N - x by omega,
        show (-1 / p) ^ k = (-1 : ℝ) ^ k * (1 / p) ^ k by rw [← mul_pow]; congr 1; ring]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
        pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)]
    · have hlt : n < k := Nat.lt_of_not_le hkn
      rw [Hypergeometric.generalizedCoeff_neg_natCast_eq_zero_of_lt ![-(N : ℝ)] (1 / p)
        (i₀ := 0) (m := n) (by simp) hlt, Nat.choose_eq_zero_of_lt hlt]; simp
  · rw [ite_of_neg hkx,
    Hypergeometric.generalizedCoeff_neg_natCast_eq_zero_of_lt ![-(N : ℝ)] (1 / p)
      (i₀ := 1) (m := x) (by simp) (Nat.lt_of_not_le hkx), mul_zero]

private lemma krawGen_coeff {N n x : ℕ} (hn : n ≤ N) (hx : x ≤ N) (p : ℝ) :
    (krawGen N n p).coeff x = (N.choose x : ℝ) * krawtchouk n x p N := by
  unfold krawGen
  have h1 : (1 : Polynomial ℝ) + C (1 - 1 / p) * X = C (-1 / p) * X + (1 + X) := by
    rw [show (-1 / p : ℝ) = -(1 / p) by ring, map_sub, map_one, map_neg]; ring
  have hcond : (0 : ℤ) ≤ n ∧ (n : ℤ) ≤ N ∧ (0 : ℤ) ≤ x ∧ (x : ℤ) ≤ N :=
    ⟨Int.natCast_nonneg n, Int.ofNat_le.mpr hn, Int.natCast_nonneg x, Int.ofNat_le.mpr hx⟩
  rw [h1, add_pow, Finset.sum_mul, coeff_finset_sum, krawtchouk_def, ite_of_pos hcond,
    Int.toNat_natCast, Hypergeometric.terminatingGeneralized_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hpow : (C (-1 / p) * X) ^ k * (1 + X) ^ (n - k) * (n.choose k : Polynomial ℝ) *
      (1 + X) ^ (N - n) = C ((n.choose k : ℝ) * (-1 / p) ^ k) * (X ^ k * (1 + X) ^ (N - k)) := by
    rw [mul_pow, ← C_pow, ← C_eq_natCast]
    calc _ = (C (n.choose k : ℝ) * C ((-1 / p) ^ k)) *
            (X ^ k * ((1 + X) ^ (n - k) * (1 + X) ^ (N - n))) := by ring
      _ = _ := by rw [← C_mul, ← pow_add, show (n - k) + (N - n) = N - k by omega]
  rw [hpow, coeff_C_mul, coeff_X_pow_mul',
    show (1 + X : Polynomial ℝ) = C (1 : ℝ) * X + C (1 : ℝ) by simp [add_comm],
    linear_pow_coeff]
  simp only [Int.cast_natCast, one_pow, mul_one]
  rw [krawtchouk_coeff_eq hn hx p]
  split_ifs with hkx hxk <;> first | omega | simp | ring

private lemma coeff_comp_C_mul_X (P : Polynomial ℝ) (a : ℝ) (x : ℕ) :
    (P.comp (C a * X)).coeff x = a ^ x * P.coeff x := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp [add_comp, ihp, ihq, mul_add]
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

private lemma krawPoly_coeff_eq_krawtchouk {N n x : ℕ} (hn : n ≤ N) (hx : x ≤ N) (φ : ℝ)
    (hs : Real.sin φ ≠ 0) (hc : Real.cos φ ≠ 0) :
    (krawPoly N n φ).coeff x =
      Real.sin φ ^ n * Real.cos φ ^ (N - n) * (-Real.tan φ) ^ x *
        (N.choose x : ℝ) * krawtchouk n x (Real.sin φ ^ 2) N := by
  have hpoly : krawPoly N n φ = C (Real.sin φ ^ n * Real.cos φ ^ (N - n)) *
      (krawGen N n (Real.sin φ ^ 2)).comp (C (-Real.tan φ) * X) := by
    rw [krawPoly_def]; unfold krawGen
    rw [mul_comp, pow_comp, pow_comp, add_comp, add_comp, one_comp, mul_comp, C_comp, X_comp,
      C_mul, C_pow, C_pow]
    have h1 : C (Real.sin φ) * (1 + C (1 - 1 / Real.sin φ ^ 2) * (C (-Real.tan φ) * X)) =
        C (Real.cos φ) * X + C (Real.sin φ) := by
      have hcs : Real.sin φ * ((1 - 1 / Real.sin φ ^ 2) * (-Real.tan φ)) = Real.cos φ := by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hs, hc]; nlinarith [Real.sin_sq_add_cos_sq φ]
      calc _ = C (Real.sin φ * ((1 - 1 / Real.sin φ ^ 2) * (-Real.tan φ))) * X + C (Real.sin φ) :=
            by simp only [C_mul]; ring
        _ = _ := by rw [hcs]
    have h2 : C (Real.cos φ) * (1 + C (-Real.tan φ) * X) =
      C (-Real.sin φ) * X + C (Real.cos φ) := by
      have ht : Real.cos φ * (-Real.tan φ) = -Real.sin φ := by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hc]
      calc _ = C (Real.cos φ * (-Real.tan φ)) * X + C (Real.cos φ) := by simp only [C_mul]; ring
        _ = _ := by rw [ht]
    calc _ = (C (Real.sin φ) * (1 + C (1 - 1 / Real.sin φ ^ 2) * (C (-Real.tan φ) * X))) ^ n *
          (C (Real.cos φ) * (1 + C (-Real.tan φ) * X)) ^ (N - n) := by rw [h1, h2]
      _ = _ := by rw [mul_pow, mul_pow]; ring
  rw [hpoly, coeff_C_mul, coeff_comp_C_mul_X, krawGen_coeff hn hx (Real.sin φ ^ 2)]; ring

/-- Identification of `ρ_φ` with the Krawtchouk formula `eq:rho` (lines 637–641). -/
theorem rhoMat_eq_krawtchouk (w : Sl3Weight) (φ : ℝ) (hs : Real.sin φ ≠ 0) (hc : Real.cos φ ≠ 0)
    (Λ' Λ : Sl3GTPattern w) :
    rhoMat w φ Λ' Λ =
      if Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 then
        (-1 : ℝ) ^ Λ'.k11 *
          ((Λ.d21_22.factorial : ℝ) * Real.tan φ ^ (Λ'.k11 + Λ.k11) * Real.cos φ ^ Λ.d21_22 /
            ((Λ.k11.factorial : ℝ) * (Λ.d21_22 - Λ'.k11).factorial)) *
          krawtchouk Λ.k11 Λ'.k11 (Real.sin φ ^ 2) Λ.d21_22
      else 0 := by
  rw [rhoMat_eq_krawPoly_coeff]; split_ifs with h
  · have hx : Λ'.k11 ≤ Λ.d21_22 := (show Λ'.d21_22 = Λ.d21_22 by
      simp [d21_22_eq, h.1, h.2]) ▸ Λ'.hk11
    rw [krawPoly_coeff_eq_krawtchouk (show Λ.k11 ≤ Λ.d21_22 from Λ.hk11) hx φ hs hc,
      choose_eq_fact_div hx]
    have htrig : Real.sin φ ^ Λ.k11 * Real.cos φ ^ (Λ.d21_22 - Λ.k11) * (-Real.tan φ) ^ Λ'.k11 =
        (-1 : ℝ) ^ Λ'.k11 * Real.tan φ ^ (Λ'.k11 + Λ.k11) * Real.cos φ ^ Λ.d21_22 := by
      rw [show Real.sin φ =
        Real.tan φ * Real.cos φ by rw [Real.tan_eq_sin_div_cos]; field_simp [hc],
        mul_pow, neg_eq_neg_one_mul (Real.tan φ), mul_pow]
      calc _ = (-1 : ℝ) ^ Λ'.k11 * (Real.tan φ ^ Λ'.k11 * Real.tan φ ^ Λ.k11) *
              (Real.cos φ ^ Λ.k11 * Real.cos φ ^ (Λ.d21_22 - Λ.k11)) := by ring
        _ = _ := by rw [← pow_add, ← pow_add, Nat.add_sub_of_le (show Λ.k11 ≤ Λ.d21_22 from Λ.hk11)]
    calc _ = (Real.sin φ ^ Λ.k11 * Real.cos φ ^ (Λ.d21_22 - Λ.k11) * (-Real.tan φ) ^ Λ'.k11) *
            ((Λ.d21_22.factorial : ℝ) / ((Λ.k11.factorial : ℝ) * ((Λ.d21_22 -
              Λ'.k11).factorial : ℝ))) *
            krawtchouk Λ.k11 Λ'.k11 (Real.sin φ ^ 2) Λ.d21_22 := by
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
      _ = _ := by rw [htrig]; ring
  · rfl

/-- Orthogonality relation of the Krawtchouk polynomials (eq. 630). -/
theorem krawtchouk_orthogonality (N n m : ℕ) (hn : n ≤ N) (hm : m ≤ N) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (N.choose n : ℝ) * ∑ X ∈ Finset.range (N + 1),
      (N.choose X : ℝ) * p ^ (X + n) * (1 - p) ^ ((N : ℤ) - (X : ℤ) - (n : ℤ)) *
        krawtchouk m X p N * krawtchouk n X p N =
      if n = m then 1 else 0 := by
  let φ : ℝ := Real.arcsin (Real.sqrt p)
  have hsp : Real.sin φ = Real.sqrt p :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg p]) (Real.sqrt_le_one.mpr hp1.le)
  have hssq : Real.sin φ ^ 2 = p := by rw [hsp, Real.sq_sqrt hp0.le]
  have hcsq : Real.cos φ ^ 2 = 1 - p := by linarith [Real.sin_sq_add_cos_sq φ, hssq]
  have hsne : Real.sin φ ≠ 0 := by rw [hsp]; exact (Real.sqrt_pos.mpr hp0).ne'
  have hcne : Real.cos φ ≠ 0 := fun h => by rw [h] at hcsq; linarith
  have h1mp : (1 - p) ≠ 0 := by linarith
  have h0 := congrArg (fun P => P.coeff m) (krawPoly_add_eq hn (-φ) φ)
  rw [neg_add_cancel, show krawPoly N n 0 = X ^ n by simp [krawPoly_def], coeff_X_pow,
    coeff_finset_sum] at h0
  have hterm : ∀ X ∈ Finset.range (N + 1),
      (C ((krawPoly N n φ).coeff X) * krawPoly N X (-φ)).coeff m =
      ((N.choose m : ℝ) * Real.sin φ ^ (m + n) * Real.cos φ ^ (2 * N - m - n)) *
        ((N.choose X : ℝ) * p ^ X * (1 - p) ^ (N - X) * (1 - p) ^ (-((N : ℤ))) *
          krawtchouk m X p N * krawtchouk n X p N) := fun X hX => by
    have hXle : X ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hX)
    have hsym := krawPoly_symm hm hXle φ
    have hcoeff_sym : (krawPoly N X (-φ)).coeff m =
        ((N.choose m : ℝ) / (N.choose X : ℝ)) * (krawPoly N m φ).coeff X := by
      rw [choose_eq_fact_div hm, choose_eq_fact_div hXle]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]; linarith
    rw [coeff_C_mul, hcoeff_sym, krawPoly_coeff_eq_krawtchouk hm hXle φ hsne hcne,
      krawPoly_coeff_eq_krawtchouk hn hXle φ hsne hcne, hssq]
    have hNx : (N.choose X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hXle).ne'
    have htrig : (-Real.tan φ) ^ X * (-Real.tan φ) ^ X *
        (Real.sin φ ^ m * Real.cos φ ^ (N - m) * (Real.sin φ ^ n * Real.cos φ ^ (N - n))) =
        Real.sin φ ^ (m + n) * Real.cos φ ^ (2 * N - m - n) *
          (p ^ X * (1 - p) ^ (N - X) * (1 - p) ^ (-((N : ℤ)))) := by
      have htan : (-Real.tan φ) ^ X * (-Real.tan φ) ^ X = p ^ X / (1 - p) ^ X := by
        rw [← mul_pow, show -Real.tan φ * -Real.tan φ = Real.tan φ ^ 2 by ring,
          Real.tan_eq_sin_div_cos, div_pow, hssq, hcsq, div_pow]
      have hz : (1 - p) ^ (N - X) * (1 - p) ^ (-((N : ℤ))) = ((1 - p) ^ X)⁻¹ := by
        rw [← zpow_natCast (1 - p) (N - X), ← zpow_add₀ h1mp,
          show ((N - X : ℕ) : ℤ) + -(N : ℤ) = -(X : ℤ) by rw [Nat.cast_sub hXle]; ring,
          _root_.zpow_neg, zpow_natCast]
      have hcs : Real.cos φ ^ (N - m) * Real.cos φ ^ (N - n) = Real.cos φ ^ (2 * N - m - n) := by
        rw [← pow_add]; congr 1; omega
      rw [htan]; calc _ = (p ^ X / (1 - p) ^ X) * ((Real.sin φ ^ m * Real.sin φ ^ n) *
            (Real.cos φ ^ (N - m) * Real.cos φ ^ (N - n))) := by ring
        _ = Real.sin φ ^ (m + n) * Real.cos φ ^ (2 * N - m - n) * (p ^ X * ((1 - p) ^ X)⁻¹) := by
          rw [← pow_add, hcs, div_eq_mul_inv]; ring
        _ = _ := by rw [← hz]; ring
    calc _ = ((N.choose m : ℝ) / (N.choose X : ℝ)) * (N.choose X : ℝ) * (N.choose X : ℝ) *
            ((-Real.tan φ) ^ X * (-Real.tan φ) ^ X *
              (Real.sin φ ^ m * Real.cos φ ^ (N - m) * (Real.sin φ ^ n * Real.cos φ ^ (N - n)))) *
            krawtchouk m X p N * krawtchouk n X p N := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hNx, htrig]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at h0
  have hsum_rw : (N.choose n : ℝ) * ∑ X ∈ Finset.range (N + 1),
        (N.choose X : ℝ) * p ^ (X + n) * (1 - p) ^ ((N : ℤ) - (X : ℤ) - (n : ℤ)) *
          krawtchouk m X p N * krawtchouk n X p N =
      ((N.choose n : ℝ) * p ^ n * (1 - p) ^ ((N : ℤ) - n)) *
        ∑ X ∈ Finset.range (N + 1), (N.choose X : ℝ) * p ^ X * (1 - p) ^ (N - X) *
          (1 - p) ^ (-((N : ℤ))) * krawtchouk m X p N * krawtchouk n X p N := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun X hX => ?_
    have hz : (1 - p) ^ ((N : ℤ) - (X : ℤ) - (n : ℤ)) =
        (1 - p) ^ (N - X) * (1 - p) ^ (-((N : ℤ))) * (1 - p) ^ ((N : ℤ) - n) := by
      rw [← zpow_natCast (1 - p) (N - X), ← zpow_add₀ h1mp, ← zpow_add₀ h1mp]
      congr 1; rw [Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hX))]; ring
    rw [pow_add, hz]; ring
  rw [hsum_rw]
  have hpref_ne : (N.choose m : ℝ) * Real.sin φ ^ (m + n) * Real.cos φ ^ (2 * N - m - n) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne') (pow_ne_zero _ hsne))
      (pow_ne_zero _ hcne)
  split_ifs with hnm
  · subst hnm; rw [ite_of_pos rfl] at h0
    have hpeq : (N.choose n : ℝ) * Real.sin φ ^ (n + n) * Real.cos φ ^ (2 * N - n - n) =
        (N.choose n : ℝ) * p ^ n * (1 - p) ^ ((N : ℤ) - n) := by
      rw [show n + n = 2 * n by omega, show 2 * N - n - n = 2 * (N - n) by omega, pow_mul,
        pow_mul, hssq, hcsq, show (N : ℤ) - (n : ℤ) = ((N - n : ℕ) : ℤ) by rw [Nat.cast_sub hn],
        zpow_natCast]
    rw [← hpeq]; exact h0.symm
  · rw [ite_of_neg (Ne.symm hnm)] at h0
    rw [(mul_eq_zero.mp h0.symm).resolve_left hpref_ne, mul_zero]

/-- Small-`p` limit `p^{(x+n)/2} C(N, n) K_n(x; p, N) → (-1)^x δ_{x, n}` as `p → 0⁺` (eq. 659). -/
theorem krawtchouk_tendsto_zero (N n x : ℕ) (hn : n ≤ N) (hx : x ≤ N) :
    Filter.Tendsto
      (fun p : ℝ => p ^ (((x + n : ℕ) : ℝ) / 2) * (N.choose n : ℝ) * krawtchouk n x p N)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (if x = n then (-1 : ℝ) ^ x else 0)) := by
  have hfun : ∀ p ∈ Set.Ioi (0 : ℝ),
      p ^ (((x + n : ℕ) : ℝ) / 2) * (N.choose n : ℝ) * krawtchouk n x p N =
      ∑ k ∈ Finset.range (n + 1), if k ≤ x then
        ((N.choose n : ℝ) / (N.choose x : ℝ)) * (n.choose k : ℝ) *
          ((N - k).choose (x - k) : ℝ) * (-1 : ℝ) ^ k *
          p ^ ((((x + n : ℕ) : ℝ) / 2) - (k : ℝ)) else 0 := by
    intro p hp
    have hNx : (N.choose x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hx).ne'
    have hcond : (0 : ℤ) ≤ n ∧ (n : ℤ) ≤ N ∧ (0 : ℤ) ≤ x ∧ (x : ℤ) ≤ N :=
      ⟨Int.natCast_nonneg n, Int.ofNat_le.mpr hn, Int.natCast_nonneg x, Int.ofNat_le.mpr hx⟩
    rw [krawtchouk_def, ite_of_pos hcond, Int.toNat_natCast,
      Hypergeometric.terminatingGeneralized_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Int.cast_natCast]
    have hcoeff := krawtchouk_coeff_eq hn hx p (k := k)
    split_ifs with hkx
    · rw [ite_of_pos hkx] at hcoeff
      have hg : Hypergeometric.generalizedCoeff ![-(n : ℝ), -(x : ℝ)] ![-(N : ℝ)] (1 / p) k =
          ((n.choose k : ℝ) * ((N - k).choose (x - k) : ℝ) * (-1 / p) ^ k) / (N.choose x : ℝ) := by
        rw [← hcoeff]; field_simp [hNx]
      have hpow : p ^ (((x + n : ℕ) : ℝ) / 2) * (-1 / p) ^ k =
          (-1 : ℝ) ^ k * p ^ ((((x + n : ℕ) : ℝ) / 2) - (k : ℝ)) := by
        rw [show (-1 / p : ℝ) = (-1) * p⁻¹ by ring, mul_pow, inv_pow,
          Real.rpow_sub hp, Real.rpow_natCast, div_eq_mul_inv]; ring
      calc p ^ (((x + n : ℕ) : ℝ) / 2) * (N.choose n : ℝ) *
            Hypergeometric.generalizedCoeff ![-(n : ℝ), -(x : ℝ)] ![-(N : ℝ)] (1 / p) k
          = ((N.choose n : ℝ) / (N.choose x : ℝ)) * (n.choose k : ℝ) *
              ((N - k).choose (x - k) : ℝ) * (p ^ (((x + n : ℕ) : ℝ) / 2) * (-1 / p) ^ k) := by
            rw [hg]; ring
        _ = _ := by rw [hpow]; ring
    · rw [ite_of_neg hkx] at hcoeff
      rw [(mul_eq_zero.mp hcoeff).resolve_left hNx, mul_zero]
  refine Filter.Tendsto.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun p hp =>
    (hfun p hp).symm) ?_
  have hlim : (if x = n then (-1 : ℝ) ^ x else 0) =
      ∑ k ∈ Finset.range (n + 1), if k = n ∧ x = n then (-1 : ℝ) ^ x else 0 := by
    split_ifs with hxn
    · subst hxn; simp [Finset.sum_ite_eq']
    · simp [hxn]
  rw [hlim]
  have htsum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ) (g : ℕ → ℝ),
      (∀ k ∈ s, Filter.Tendsto (f k) (nhdsWithin 0 (Set.Ioi 0)) (nhds (g k))) →
      Filter.Tendsto (fun p => ∑ k ∈ s, f k p) (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ k ∈ s,
        g k)) := by
    classical intro s f g hfg; induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hfg a (Finset.mem_insert_self _ _)).add
        (ih fun k hk => hfg k (Finset.mem_insert_of_mem hk))
  refine htsum (Finset.range (n + 1)) _ _ fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  by_cases hkx : k ≤ x
  · have heq_ite : (fun p : ℝ => if k ≤ x then
        ((N.choose n : ℝ) / (N.choose x : ℝ)) * (n.choose k : ℝ) *
          ((N - k).choose (x - k) : ℝ) * (-1 : ℝ) ^ k *
          p ^ ((((x + n : ℕ) : ℝ) / 2) - (k : ℝ)) else 0) = fun p : ℝ =>
        ((N.choose n : ℝ) / (N.choose x : ℝ)) * (n.choose k : ℝ) *
          ((N - k).choose (x - k) : ℝ) * (-1 : ℝ) ^ k *
          p ^ ((((x + n : ℕ) : ℝ) / 2) - (k : ℝ)) := funext fun _ => ite_of_pos hkx _ _
    rw [heq_ite]
    by_cases heq : k = n ∧ x = n
    · rcases heq with ⟨rfl, rfl⟩
      have hNx : (N.choose x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hx).ne'
      simp only [and_self, ↓reduceIte, show (((x + x : ℕ) : ℝ) / 2) - (x : ℝ) =
        0 by push_cast; ring, Real.rpow_zero,
        mul_one, Nat.choose_self, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, div_self hNx]
      simp
    · rw [ite_of_neg heq]
      have hpos : 0 < (((x + n : ℕ) : ℝ) / 2) - (k : ℝ) := by
        have : ((2 * k : ℕ) : ℝ) < ((x + n : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * k < x + n by omega)
        push_cast at this ⊢; linarith
      have hrp : Filter.Tendsto (fun p : ℝ => p ^ ((((x + n : ℕ) : ℝ) / 2) - (k : ℝ)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc := (Real.continuous_rpow_const hpos.le).tendsto 0
        rw [Real.zero_rpow hpos.ne'] at hc; exact hc.mono_left nhdsWithin_le_nhds
      simpa using hrp.const_mul (((N.choose n : ℝ) / (N.choose x : ℝ)) *
        (n.choose k : ℝ) * ((N - k).choose (x - k) : ℝ) * (-1 : ℝ) ^ k)
  · have heq_ite : (fun p : ℝ => if k ≤ x then
        ((N.choose n : ℝ) / (N.choose x : ℝ)) * (n.choose k : ℝ) *
          ((N - k).choose (x - k) : ℝ) * (-1 : ℝ) ^ k *
          p ^ ((((x + n : ℕ) : ℝ) / 2) - (k : ℝ)) else 0) = fun _ => 0 :=
      funext fun _ => ite_of_neg hkx _ _
    rw [heq_ite, ite_of_neg (by omega)]; exact tendsto_const_nhds

/-- Proposition 4 (Section 4, lines 634–643): the matrix `ρ_φ` is the weighted-orthogonal
change of basis for `R^z_φ` satisfying `ρ_0 = 1` and the Krawtchouk formula `eq:rho`. -/
theorem prop_rho (w : Sl3Weight) (φ : ℝ) :
    IsChangeOfBasis w (rotZ φ) (rhoMat w φ) ∧
    IsWeightedOrthogonal w (rhoMat w φ) ∧
    rhoMat w 0 = 1 ∧
    (Real.sin φ ≠ 0 → Real.cos φ ≠ 0 →
      ∀ Λ' Λ : Sl3GTPattern w,
        rhoMat w φ Λ' Λ =
          if Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 then
            (-1 : ℝ) ^ Λ'.k11 *
              ((Λ.d21_22.factorial : ℝ) * Real.tan φ ^ (Λ'.k11 + Λ.k11) *
                Real.cos φ ^ Λ.d21_22 /
                ((Λ.k11.factorial : ℝ) * (Λ.d21_22 - Λ'.k11).factorial)) *
              krawtchouk Λ.k11 Λ'.k11 (Real.sin φ ^ 2) Λ.d21_22
          else 0) :=
  ⟨rhoMat_isChangeOfBasis w φ, rhoMat_isWeightedOrthogonal w φ, rhoMat_zero w,
    fun hs hc Λ' Λ => rhoMat_eq_krawtchouk w φ hs hc Λ' Λ⟩

/-- Counterexample refuting the misstated Krawtchouk symmetry formula in Section 7.1 (line 1151):
at `N = 1, n = 0, x = 0, p = 1/2`, the LHS is `1` whereas the RHS evaluates to `-2`. -/
theorem krawtchouk_symmetry_paper_counterexample :
    ¬ (∀ (N n x : ℕ) (p : ℝ), n ≤ N → x ≤ N → 0 < p → p < 1 →
      krawtchouk n x p N =
        ((n.factorial : ℝ) / ((N - n).factorial : ℝ)) * (-1 : ℝ) ^ (x + n) *
          p ^ ((n : ℤ) - x) * (1 - p) ^ ((x : ℤ) + n - N) *
          krawtchouk (N - n) (N - x) p N) := by
  intro h
  have h1 := h 1 0 0 (1 / 2 : ℝ) (by omega) (by omega) (by norm_num) (by norm_num)
  have hk0 : krawtchouk 0 0 (1 / 2 : ℝ) 1 = 1 := by
    rw [krawtchouk_def]; simp [Hypergeometric.terminatingGeneralized_zero]
  have hk1 : krawtchouk 1 1 (1 / 2 : ℝ) 1 = -1 := by
    rw [krawtchouk_def]
    simp [Hypergeometric.terminatingGeneralized_def, Hypergeometric.generalizedCoeff_def,
      Finset.sum_range_succ, ascPochhammer_one]; norm_num
  simp only [Nat.cast_zero, Nat.cast_one, Nat.sub_zero, sub_zero] at h1
  rw [hk0, hk1] at h1; norm_num at h1

/-- Corrected Krawtchouk symmetry identity valid for all `p ≠ 0, 1` and `0 ≤ n, x ≤ N`:
`K_n(x; p, N) = ((p - 1) / p)^{x + n - N} K_{N - n}(N - x; p, N)`. -/
theorem krawtchouk_symmetry (N n x : ℕ) (hn : n ≤ N) (hx : x ≤ N) {p : ℝ}
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    krawtchouk n x p N =
      ((p - 1) / p) ^ ((x : ℤ) + n - N) * krawtchouk (N - n) (N - x) p N := by
  set q : ℝ := (p - 1) / p
  have hq : q = 1 - 1 / p := by simp only [q]; field_simp [hp0]
  have hq0 : q ≠ 0 := div_ne_zero (sub_ne_zero.mpr hp1) hp0
  set R : Polynomial ℝ := (C q + X) ^ (N - n) * (1 + X) ^ n
  have hR_hom : homEval N 1 X (krawGen N (N - n) p) = R := by
    have h0 : homEval ((N - n) + n) 1 X (krawGen N (N - n) p) = R := by
      unfold krawGen
      rw [Nat.sub_sub_self hn, ← hq,
        show (1 : Polynomial ℝ) + C q * X = C q * X + C 1 by simp [add_comm],
        show (1 : Polynomial ℝ) + X = C 1 * X + C 1 by simp [add_comm],
        homEval_pow_mul (linear_pow_natDegree_le 1 1 n), homEval_pow]
      simp [R, add_comm]
    rwa [Nat.sub_add_cancel hn] at h0
  have hR_coeff : R.coeff x = (N.choose x : ℝ) * krawtchouk (N - n) (N - x) p N := by
    rw [← hR_hom, homEval_def, coeff_finset_sum]
    have hterm : ∀ k ∈ range (N + 1),
        (C ((krawGen N (N - n) p).coeff k) * (1 : Polynomial ℝ) ^ k * X ^ (N - k)).coeff x =
          if k = N - x then (krawGen N (N - n) p).coeff k else 0 := fun k hk => by
      have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [one_pow, mul_one, coeff_C_mul_X_pow]; split_ifs <;> first | rfl | omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      ite_of_pos (Finset.mem_range.mpr (by omega)),
      krawGen_coeff (Nat.sub_le N n) (Nat.sub_le N x) p, Nat.choose_symm hx,
      Nat.cast_sub hn, Nat.cast_sub hx]
  have hR_comp : R.comp (C q * X) = C (q ^ (N - n)) * krawGen N n p := by
    unfold krawGen; rw [← hq]
    simp only [R, mul_comp, pow_comp, add_comp, C_comp, one_comp, X_comp, C_pow]
    rw [show C q + C q * X = C q * (1 + X) by ring, mul_pow]; ring
  have hcomp := congrArg (fun P => P.coeff x) hR_comp
  rw [coeff_comp_C_mul_X, coeff_C_mul, hR_coeff, krawGen_coeff hn hx p] at hcomp
  have hNx : (N.choose x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hx).ne'
  have hcancel : q ^ x * krawtchouk (N - n) (N - x) p N = q ^ (N - n) * krawtchouk n x p N :=
    mul_right_cancel₀ hNx (by linear_combination hcomp)
  rw [show (x : ℤ) + (n : ℤ) - (N : ℤ) = (x : ℤ) - ((N - n : ℕ) : ℤ) by rw [Nat.cast_sub hn]; ring,
    zpow_sub₀ hq0, zpow_natCast, zpow_natCast]
  field_simp [pow_ne_zero (N - n) hq0]
  linarith [hcancel]

end
end

end Papers.arxiv_2308_12809
