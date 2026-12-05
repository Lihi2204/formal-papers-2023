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

public import Papers.arxiv_2308_12809.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Change of Basis for `R^z_φ` and Krawtchouk Polynomials (`arXiv:2308.12809v2`, Section 4)

Formalizes Section 4 and the Krawtchouk symmetry of Section 7.1 of
Crampé–Gaboriaud–Poulain d'Andecy–Vinet (`rotation-su3_v2.tex`)
under standard Lean axioms.
-/

namespace Papers.arxiv_2308_12809

open scoped Matrix BigOperators
open Matrix Finset Polynomial

public section
noncomputable section

/-! ### Polynomial Generating-Function Helpers -/

/-- Generating polynomial `(cos φ · X + sin φ)^n (-sin φ · X + cos φ)^(N - n)` whose coefficients
encode the Krawtchouk matrix elements of `R^z_φ`. -/
@[expose] def krawPoly (N n : ℕ) (φ : ℝ) : Polynomial ℝ :=
  (C (Real.cos φ) * X + C (Real.sin φ)) ^ n *
    (C (-Real.sin φ) * X + C (Real.cos φ)) ^ (N - n)

theorem krawPoly_def (N n : ℕ) (φ : ℝ) :
    krawPoly N n φ = (C (Real.cos φ) * X + C (Real.sin φ)) ^ n *
      (C (-Real.sin φ) * X + C (Real.cos φ)) ^ (N - n) := rfl

/-- Homogeneous degree-`N` bivariate evaluation `∑ k ≤ N, coeff_k(p) · A^k · B^(N - k)`. -/
@[expose] def homEval (N : ℕ) (A B p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ range (N + 1), C (p.coeff k) * A ^ k * B ^ (N - k)

theorem homEval_def (N : ℕ) (A B p : Polynomial ℝ) :
    homEval N A B p = ∑ k ∈ range (N + 1), C (p.coeff k) * A ^ k * B ^ (N - k) := rfl

private theorem d21_22_eq {w : Sl3Weight} (Λ : Sl3GTPattern w) :
    Λ.d21_22 = Λ.k21 + (w.b - Λ.k22) := rfl
private theorem d21_11_eq {w : Sl3Weight} (Λ : Sl3GTPattern w) :
    Λ.d21_11 = Λ.d21_22 - Λ.k11 := rfl
private theorem d31_21_eq {w : Sl3Weight} (Λ : Sl3GTPattern w) :
    Λ.d31_21 = w.a - Λ.k21 := rfl
private theorem d32_22_eq {w : Sl3Weight} (Λ : Sl3GTPattern w) :
    Λ.d32_22 = w.b - Λ.k22 := rfl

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
private lemma coeff_X_mul_ite (p : Polynomial ℝ) (x : ℕ) :
    (X * p).coeff x = if 1 ≤ x then p.coeff (x - 1) else 0 := by cases x <;> simp [coeff_X_mul]

lemma linear_pow_coeff (a b : ℝ) (n k : ℕ) :
    ((C a * X + C b) ^ n).coeff k =
      if k ≤ n then (n.choose k : ℝ) * a ^ k * b ^ (n - k) else 0 := by
  rw [add_pow, coeff_finset_sum]
  have hterm : ∀ j ∈ range (n + 1),
      ((C a * X) ^ j * C b ^ (n - j) * (n.choose j : Polynomial ℝ)).coeff k =
        if j = k then (n.choose j : ℝ) * a ^ j * b ^ (n - j) else 0 := fun j _ => by
    rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast,
      show C (a ^ j) * X ^ j * C (b ^ (n - j)) * C (n.choose j : ℝ) =
        C ((n.choose j : ℝ) * a ^ j * b ^ (n - j)) * X ^ j by rw [C_mul, C_mul]; ring,
      coeff_C_mul_X_pow]
    split_ifs <;> first | rfl | omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.lt_succ_iff]

lemma linear_pow_natDegree_le (a b : ℝ) (n : ℕ) : ((C a * X + C b) ^ n).natDegree ≤ n :=
  natDegree_pow_le.trans <| (Nat.mul_le_mul_left n <|
    (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp))).trans
    (Nat.mul_one n).le

private lemma krawPoly_natDegree_le {N n : ℕ} (hn : n ≤ N) (φ : ℝ) :
    (krawPoly N n φ).natDegree ≤ N :=
  natDegree_mul_le.trans <| by
    have := linear_pow_natDegree_le (Real.cos φ) (Real.sin φ) n
    have := linear_pow_natDegree_le (-Real.sin φ) (Real.cos φ) (N - n); omega

lemma krawPoly_coeff {N n x : ℕ} (hn : n ≤ N) (φ : ℝ) :
    (krawPoly N n φ).coeff x =
      ∑ j ∈ Finset.Icc (x + n - N) (min n x),
        (n.choose j : ℝ) * ((N - n).choose (x - j) : ℝ) * (-1 : ℝ) ^ (x - j) *
          Real.cos φ ^ (N + 2 * j - n - x) * Real.sin φ ^ (n + x - 2 * j) := by
  unfold krawPoly; rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub : Finset.Icc (x + n - N) (min n x) ⊆ range (x + 1) := fun j hj => by
    simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    have hjn : j ≤ n := le_trans hj.2 (min_le_left _ _)
    have hjx : j ≤ x := le_trans hj.2 (min_le_right _ _)
    have hxj : x - j ≤ N - n := by omega
    rw [linear_pow_coeff, linear_pow_coeff, ite_of_pos hjn, ite_of_pos hxj]
    have hc : Real.cos φ ^ j * Real.cos φ ^ (N - n - (x - j)) =
        Real.cos φ ^ (N + 2 * j - n - x) := by rw [← pow_add]; congr 1; omega
    have hs : Real.sin φ ^ (n - j) * (-Real.sin φ) ^ (x - j) =
        (-1 : ℝ) ^ (x - j) * Real.sin φ ^ (n + x - 2 * j) := by
      rw [neg_eq_neg_one_mul (Real.sin φ), mul_pow, ← mul_assoc,
        mul_comm (Real.sin φ ^ (n - j)), mul_assoc, ← pow_add]; congr 2; omega
    calc _ = (n.choose j : ℝ) * ((N - n).choose (x - j) : ℝ) *
            (Real.sin φ ^ (n - j) * (-Real.sin φ) ^ (x - j)) *
            (Real.cos φ ^ j * Real.cos φ ^ (N - n - (x - j))) := by ring
      _ = _ := by rw [hc, hs]; ring
  · intro j hj hnot
    simp only [Finset.mem_range, Finset.mem_Icc, not_and_or, not_le] at hj hnot
    rw [linear_pow_coeff, linear_pow_coeff]; split_ifs <;> first | omega | simp

private lemma hk11_le {w : Sl3Weight} (Λ : Sl3GTPattern w) : Λ.k11 ≤ Λ.d21_22 := Λ.hk11

lemma rhoMat_eq_krawPoly_coeff (w : Sl3Weight) (φ : ℝ) (Λ' Λ : Sl3GTPattern w) :
    rhoMat w φ Λ' Λ = if Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 then
      ((Λ'.k11.factorial : ℝ) / (Λ.k11.factorial : ℝ)) *
        (krawPoly Λ.d21_22 Λ.k11 φ).coeff Λ'.k11 else 0 := by
  rw [rhoMat_def]; split_ifs with h
  · dsimp only; rw [krawPoly_coeff (hk11_le Λ) φ]
  · rfl

private lemma homEval_linear_mul {M : ℕ} {p : Polynomial ℝ} (hp : p.natDegree ≤ M)
    (A B : Polynomial ℝ) (a b : ℝ) :
    homEval (M + 1) A B ((C a * X + C b) * p) = (C a * A + C b * B) * homEval M A B p := by
  unfold homEval
  have hc : ∀ k, ((C a * X + C b) * p).coeff k =
      a * (if 1 ≤ k then p.coeff (k - 1) else 0) + b * p.coeff k := fun k => by
    rw [add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul_ite, coeff_C_mul]
  simp_rw [hc, map_add, map_mul, add_mul, Finset.sum_add_distrib]
  have h1 : (∑ k ∈ range (M + 2), C a * C (if 1 ≤ k then p.coeff (k - 1) else 0) * A ^ k *
      B ^ (M + 1 - k)) = C a * A * ∑ k ∈ range (M + 1), C (p.coeff k) * A ^ k * B ^ (M - k) := by
    rw [Finset.sum_range_succ' (f := fun k => C a * C (if 1 ≤ k then p.coeff (k - 1) else 0) *
      A ^ k * B ^ (M + 1 - k)), Finset.mul_sum]
    simp only [↓reduceIte, Nat.le_add_left, Nat.add_sub_cancel]
    have hz : C a * C (if 1 ≤ 0 then p.coeff (0 - 1) else 0) * A ^ 0 * B ^ (M + 1 - 0) = 0 := by
      simp
    rw [hz, add_zero]
    exact Finset.sum_congr rfl fun k _ => by
      rw [pow_succ, show M + 1 - (k + 1) = M - k by omega]; ring
  have h2 : (∑ k ∈ range (M + 2), C b * C (p.coeff k) * A ^ k * B ^ (M + 1 - k)) =
      C b * B * ∑ k ∈ range (M + 1), C (p.coeff k) * A ^ k * B ^ (M - k) := by
    rw [Finset.sum_range_succ, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < M + 1),
      map_zero, mul_zero, zero_mul, zero_mul, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => by
      have := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [show M + 1 - k = (M - k) + 1 by omega, pow_succ]; ring
  rw [h1, h2]

lemma homEval_pow_mul {m K : ℕ} {q : Polynomial ℝ} (hq : q.natDegree ≤ K)
    (A B : Polynomial ℝ) (a b : ℝ) :
    homEval (m + K) A B ((C a * X + C b) ^ m * q) =
      (C a * A + C b * B) ^ m * homEval K A B q := by
  induction m with
  | zero => simp
  | succ j ih =>
    have hdeg : ((C a * X + C b) ^ j * q).natDegree ≤ j + K :=
      natDegree_mul_le.trans (Nat.add_le_add (linear_pow_natDegree_le a b j) hq)
    rw [show j + 1 + K = (j + K) + 1 by omega, pow_succ', mul_assoc,
      homEval_linear_mul hdeg, ih, pow_succ', mul_assoc]

lemma homEval_pow (m : ℕ) (A B : Polynomial ℝ) (a b : ℝ) :
    homEval m A B ((C a * X + C b) ^ m) = (C a * A + C b * B) ^ m := by
  simpa [homEval] using homEval_pow_mul (m := m) (K := 0) (q := 1) (by simp) A B a b

lemma krawPoly_add_eq {N n : ℕ} (hn : n ≤ N) (φ₁ φ₂ : ℝ) :
    krawPoly N n (φ₁ + φ₂) =
      ∑ k ∈ range (N + 1), C ((krawPoly N n φ₂).coeff k) * krawPoly N k φ₁ := by
  set A := C (Real.cos φ₁) * X + C (Real.sin φ₁)
  set B := C (-Real.sin φ₁) * X + C (Real.cos φ₁)
  have h1 : C (Real.cos (φ₁ + φ₂)) * X + C (Real.sin (φ₁ + φ₂)) =
      C (Real.cos φ₂) * A + C (Real.sin φ₂) * B := by
    simp only [A, B, Real.cos_add, Real.sin_add, map_sub, map_add, map_mul, map_neg]; ring
  have h2 : C (-Real.sin (φ₁ + φ₂)) * X + C (Real.cos (φ₁ + φ₂)) =
      C (-Real.sin φ₂) * A + C (Real.cos φ₂) * B := by
    simp only [A, B, Real.cos_add, Real.sin_add, map_sub, map_add, map_mul, map_neg]; ring
  have hhom : homEval (n + (N - n)) A B (krawPoly N n φ₂) = krawPoly N n (φ₁ + φ₂) := by
    unfold krawPoly
    rw [homEval_pow_mul (linear_pow_natDegree_le _ _ (N - n)), homEval_pow, ← h1, ← h2]
  rw [Nat.add_sub_of_le hn] at hhom; rw [← hhom, homEval]
  exact Finset.sum_congr rfl fun _ _ => by simp only [krawPoly, A, B, mul_assoc]

lemma choose_eq_fact_div {a b : ℕ} (h : b ≤ a) :
    (a.choose b : ℝ) = (a.factorial : ℝ) / ((b.factorial : ℝ) * ((a - b).factorial : ℝ)) := by
  have h1 : (a.choose b : ℝ) * (b.factorial : ℝ) * ((a - b).factorial : ℝ) = a.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]; linarith

lemma krawPoly_symm {N n x : ℕ} (hn : n ≤ N) (hx : x ≤ N) (φ : ℝ) :
    ((x.factorial : ℝ) * ((N - x).factorial : ℝ)) * (krawPoly N n φ).coeff x =
      ((n.factorial : ℝ) * ((N - n).factorial : ℝ)) * (krawPoly N x (-φ)).coeff n := by
  rw [krawPoly_coeff hn φ, krawPoly_coeff hx (-φ), add_comm n x, min_comm x n, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_Icc] at hj
  have hjn : j ≤ n := le_trans hj.2 (min_le_left _ _)
  have hjx : j ≤ x := le_trans hj.2 (min_le_right _ _)
  have hxj : x - j ≤ N - n := by omega
  have hnj : n - j ≤ N - x := by omega
  rw [Real.cos_neg, Real.sin_neg, neg_eq_neg_one_mul (Real.sin φ), mul_pow,
    show N + 2 * j - x - n = N + 2 * j - n - x by omega,
    show x + n - 2 * j = n + x - 2 * j by omega, choose_eq_fact_div hjn, choose_eq_fact_div hxj,
    choose_eq_fact_div hjx, choose_eq_fact_div hnj, show N - n - (x - j) = N - x - (n - j) by omega]
  have hsign : (-1 : ℝ) ^ (n - j) * (-1 : ℝ) ^ (n + x - 2 * j) = (-1 : ℝ) ^ (x - j) := by
    rw [← pow_add, show (n - j) + (n + x - 2 * j) = (x - j) + 2 * (n - j) by omega,
      pow_add, pow_mul]; norm_num
  rw [← hsign]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]

/-! ### Group Law, Continuity, and Weighted Orthogonality of `ρ_φ` -/

/-- At `φ = 0`, `ρ_0` is the identity matrix (eq. 652). -/
theorem rhoMat_zero (w : Sl3Weight) : rhoMat w 0 = 1 := by
  ext Λ' Λ; rw [rhoMat_eq_krawPoly_coeff, Matrix.one_apply]
  have hk0 : krawPoly Λ.d21_22 Λ.k11 0 = X ^ Λ.k11 := by simp [krawPoly]
  by_cases h : Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22
  · by_cases h2 : Λ' = Λ
    · subst h2; simp [hk0, Nat.factorial_ne_zero]
    · simp [h, h2, hk0, coeff_X_pow, show Λ'.k11 ≠ Λ.k11 from fun h11 =>
        h2 (Sl3GTPattern.ext h.1 h.2 h11)]
  · simp [h, show Λ' ≠ Λ from fun heq =>
      h ⟨congrArg Sl3GTPattern.k21 heq, congrArg Sl3GTPattern.k22 heq⟩]

/-- Each matrix entry of `ρ_φ` depends continuously on `φ`. -/
theorem rhoMat_continuous (w : Sl3Weight) (Λ' Λ : Sl3GTPattern w) :
    Continuous (fun φ => rhoMat w φ Λ' Λ) := by
  have heq : (fun φ => rhoMat w φ Λ' Λ) = fun φ =>
      if Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 then
        ((Λ'.k11.factorial : ℝ) / (Λ.k11.factorial : ℝ)) *
          ∑ j ∈ Finset.Icc (Λ'.k11 + Λ.k11 - Λ.d21_22) (min Λ.k11 Λ'.k11),
            ((Λ.k11.choose j : ℝ) * ((Λ.d21_22 - Λ.k11).choose (Λ'.k11 - j) : ℝ) *
              (-1 : ℝ) ^ (Λ'.k11 - j) * Real.cos φ ^ (Λ.d21_22 + 2 * j - Λ.k11 - Λ'.k11) *
              Real.sin φ ^ (Λ.k11 + Λ'.k11 - 2 * j))
      else 0 := funext fun φ => rhoMat_def w φ Λ' Λ
  rw [heq]; split_ifs <;> fun_prop

/-- As `φ → 0`, `ρ_φ` converges entrywise to the identity matrix (eq. 652). -/
theorem rhoMat_tendsto_zero (w : Sl3Weight) (Λ' Λ : Sl3GTPattern w) :
    Filter.Tendsto (fun φ => rhoMat w φ Λ' Λ) (nhds 0)
      (nhds (if Λ' = Λ then (1 : ℝ) else 0)) := by
  have h0 : rhoMat w 0 Λ' Λ = if Λ' = Λ then 1 else 0 := by rw [rhoMat_zero, Matrix.one_apply]
  simpa [h0] using (rhoMat_continuous w Λ' Λ).tendsto 0

/-- One-parameter group law `ρ_{φ₁} ρ_{φ₂} = ρ_{φ₁ + φ₂}`. -/
theorem rhoMat_add (w : Sl3Weight) (φ₁ φ₂ : ℝ) :
    rhoMat w φ₁ * rhoMat w φ₂ = rhoMat w (φ₁ + φ₂) := by
  ext Λ' Λ; rw [Matrix.mul_apply, rhoMat_eq_krawPoly_coeff]
  split_ifs with h
  · have hfilt : ∑ Λ'' : Sl3GTPattern w, rhoMat w φ₁ Λ' Λ'' * rhoMat w φ₂ Λ'' Λ =
        ∑ Λ'' ∈ Finset.univ.filter (fun Λ'' : Sl3GTPattern w =>
          Λ''.k21 = Λ.k21 ∧ Λ''.k22 = Λ.k22),
          rhoMat w φ₁ Λ' Λ'' * rhoMat w φ₂ Λ'' Λ := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun Λ'' _ hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      rw [rhoMat_eq_krawPoly_coeff w φ₂ Λ'' Λ, ite_of_neg hnot, mul_zero]
    have hsum : ∑ Λ'' : Sl3GTPattern w, rhoMat w φ₁ Λ' Λ'' * rhoMat w φ₂ Λ'' Λ =
        ∑ k ∈ range (Λ.d21_22 + 1), ((Λ'.k11.factorial : ℝ) / (Λ.k11.factorial : ℝ)) *
          ((krawPoly Λ.d21_22 k φ₁).coeff Λ'.k11 * (krawPoly Λ.d21_22 Λ.k11 φ₂).coeff k) := by
      rw [hfilt]; refine Finset.sum_bij (fun Λ'' _ => Λ''.k11)
        (fun Λ'' hΛ'' => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hΛ''
          simp only [Finset.mem_range, d21_22_eq]; have := Λ''.hk11; omega)
        (fun a ha b hb heq => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Sl3GTPattern.ext (ha.1.trans hb.1.symm) (ha.2.trans hb.2.symm) heq)
        (fun k hk => ⟨⟨Λ.k21, Λ.k22, k, Λ.hk21, Λ.hk22,
          by simpa [d21_22_eq] using Nat.le_of_lt_succ (Finset.mem_range.mp hk)⟩,
          by simp, rfl⟩)
        (fun Λ'' hΛ'' => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hΛ''
          rw [rhoMat_eq_krawPoly_coeff, rhoMat_eq_krawPoly_coeff,
            ite_of_pos ⟨h.1.trans hΛ''.1.symm, h.2.trans hΛ''.2.symm⟩, ite_of_pos hΛ'']
          rw [show Λ''.d21_22 = Λ.d21_22 by simp [d21_22_eq, hΛ''.1, hΛ''.2]]
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)])
    rw [hsum, ← Finset.mul_sum, krawPoly_add_eq (hk11_le Λ) φ₁ φ₂, coeff_finset_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ => by rw [coeff_C_mul, mul_comm]
  · refine Finset.sum_eq_zero fun Λ'' _ => ?_
    rw [rhoMat_eq_krawPoly_coeff w φ₁ Λ' Λ'', rhoMat_eq_krawPoly_coeff w φ₂ Λ'' Λ]
    split_ifs with h1 h2
    · exact absurd ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩ h
    · simp
    · simp
    · simp

/-- Inverse relation `ρ_{-φ} ρ_φ = 1`. -/
theorem rhoMat_neg_mul (w : Sl3Weight) (φ : ℝ) : rhoMat w (-φ) * rhoMat w φ = 1 := by
  rw [rhoMat_add, neg_add_cancel, rhoMat_zero]

private lemma gtNormSq_pos (w : Sl3Weight) (Λ : Sl3GTPattern w) : 0 < gtNormSq w Λ := by
  rw [gtNormSq_def]; positivity

private lemma gtNormSq_mul_rhoMat_eq (w : Sl3Weight) (φ : ℝ) (Λ' Λ : Sl3GTPattern w) :
    gtNormSq w Λ' * rhoMat w φ Λ' Λ = gtNormSq w Λ * rhoMat w (-φ) Λ Λ' := by
  rw [rhoMat_eq_krawPoly_coeff, rhoMat_eq_krawPoly_coeff]
  by_cases h : Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22
  · have hd : Λ'.d21_22 = Λ.d21_22 := by simp [d21_22_eq, h.1, h.2]
    have hx : Λ'.k11 ≤ Λ.d21_22 := hd ▸ hk11_le Λ'
    rw [ite_of_pos h, ite_of_pos ⟨h.1.symm, h.2.symm⟩, hd]
    have hgt : gtNormSq w Λ' * ((Λ'.k11.factorial : ℝ) / (Λ.k11.factorial : ℝ)) *
        ((Λ.k11.factorial : ℝ) * ((Λ.d21_22 - Λ.k11).factorial : ℝ)) =
        gtNormSq w Λ * ((Λ.k11.factorial : ℝ) / (Λ'.k11.factorial : ℝ)) *
        ((Λ'.k11.factorial : ℝ) * ((Λ.d21_22 - Λ'.k11).factorial : ℝ)) := by
      simp only [gtNormSq_def, d21_11_eq, d31_21_eq, d32_22_eq,
        d21_22_eq, h.1, h.2]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
        show ((Λ.k21 + (w.b - Λ.k22) + 1 : ℕ) : ℝ) ≠ 0 by positivity]
    apply mul_right_cancel₀ (show ((Λ.k11.factorial : ℝ) * ((Λ.d21_22 - Λ.k11).factorial : ℝ)) *
        ((Λ'.k11.factorial : ℝ) * ((Λ.d21_22 - Λ'.k11).factorial : ℝ)) ≠ 0 by positivity)
    calc _ = (gtNormSq w Λ' * ((Λ'.k11.factorial : ℝ) / (Λ.k11.factorial : ℝ)) *
                ((Λ.k11.factorial : ℝ) * ((Λ.d21_22 - Λ.k11).factorial : ℝ))) *
              (((Λ'.k11.factorial : ℝ) * ((Λ.d21_22 - Λ'.k11).factorial : ℝ)) *
                (krawPoly Λ.d21_22 Λ.k11 φ).coeff Λ'.k11) := by ring
      _ = _ := by rw [hgt, krawPoly_symm (hk11_le Λ) hx φ]; ring
  · rw [ite_of_neg h, ite_of_neg fun hc => h ⟨hc.1.symm, hc.2.symm⟩, mul_zero, mul_zero]

/-- Weighted orthogonality of `ρ_φ` with respect to the GT weights `gtNormSq` (eq. `eq:ortho`). -/
theorem rhoMat_isWeightedOrthogonal (w : Sl3Weight) (φ : ℝ) :
    IsWeightedOrthogonal w (rhoMat w φ) := by
  rw [isWeightedOrthogonal_iff]; intro Λ Λ''
  have hsum : ∑ Λ' : Sl3GTPattern w, gtNormSq w Λ' * rhoMat w φ Λ' Λ * rhoMat w φ Λ' Λ'' =
      gtNormSq w Λ * (rhoMat w (-φ) * rhoMat w φ) Λ Λ'' := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun Λ' _ => by rw [gtNormSq_mul_rhoMat_eq, mul_assoc]
  rw [hsum, rhoMat_neg_mul, Matrix.one_apply]; split_ifs <;> simp

/-! ### `sl₃` Intertwining `ρ_φ · Ψ_{R^z_φ}(e_{ij}) = e_{ij} · ρ_φ` -/

private lemma krawPoly_shifts {N n : ℕ} (hn : n ≤ N) (φ : ℝ) :
    (X * krawPoly N n φ =
      C (Real.cos φ) * krawPoly (N + 1) (n + 1) φ - C (Real.sin φ) * krawPoly (N + 1) n φ) ∧
    (krawPoly N n φ =
      C (Real.sin φ) * krawPoly (N + 1) (n + 1) φ + C (Real.cos φ) * krawPoly (N + 1) n φ) := by
  have hcs : C (Real.cos φ) * C (Real.cos φ) + C (Real.sin φ) * C (Real.sin φ) = 1 := by
    rw [← C_mul, ← C_mul, ← C_add, ← sq, ← sq, Real.cos_sq_add_sin_sq, C_1]
  have hX : X = C (Real.cos φ) * (C (Real.cos φ) * X + C (Real.sin φ)) -
      C (Real.sin φ) * (C (-Real.sin φ) * X + C (Real.cos φ)) := by
    calc X = (C (Real.cos φ) * C (Real.cos φ) + C (Real.sin φ) * C (Real.sin φ)) * X := by
          rw [hcs, one_mul]
      _ = _ := by simp only [map_neg]; ring
  have h1 : (1 : Polynomial ℝ) = C (Real.sin φ) * (C (Real.cos φ) * X + C (Real.sin φ)) +
      C (Real.cos φ) * (C (-Real.sin φ) * X + C (Real.cos φ)) := by
    calc (1 : Polynomial ℝ) = _ := hcs.symm
      _ = _ := by simp only [map_neg]; ring
  constructor
  · unfold krawPoly; rw [Nat.add_sub_add_right, show N + 1 - n = (N - n) + 1 by omega, pow_succ,
      pow_succ]
    conv_lhs => arg 1; rw [hX]
    ring
  · unfold krawPoly; rw [Nat.add_sub_add_right, show N + 1 - n = (N - n) + 1 by omega, pow_succ,
      pow_succ]
    conv_lhs => rw [← one_mul (_ * _)]; arg 1; rw [h1]
    ring

private lemma krawPoly_deriv_euler {N n : ℕ} (hn : n ≤ N) (hN : 1 ≤ N) (φ : ℝ) :
    ((krawPoly N n φ).derivative =
      C ((n : ℝ) * Real.cos φ) * krawPoly (N - 1) (n - 1) φ -
        C (((N - n : ℕ) : ℝ) * Real.sin φ) * krawPoly (N - 1) n φ) ∧
    (C (N : ℝ) * krawPoly N n φ - X * (krawPoly N n φ).derivative =
      C ((n : ℝ) * Real.sin φ) * krawPoly (N - 1) (n - 1) φ +
        C (((N - n : ℕ) : ℝ) * Real.cos φ) * krawPoly (N - 1) n φ) := by
  set A := C (Real.cos φ) * X + C (Real.sin φ); set B := C (-Real.sin φ) * X + C (Real.cos φ)
  have hd : (krawPoly N n φ).derivative =
      C ((n : ℝ) * Real.cos φ) * krawPoly (N - 1) (n - 1) φ -
        C (((N - n : ℕ) : ℝ) * Real.sin φ) * krawPoly (N - 1) n φ := by
    unfold krawPoly
    rw [derivative_mul, derivative_pow, derivative_pow,
      show A.derivative = C (Real.cos φ) by simp [A],
      show B.derivative = C (-Real.sin φ) by simp [B]]
    have h1 : C (n : ℝ) * A ^ (n - 1) * C (Real.cos φ) * B ^ (N - n) =
        C ((n : ℝ) * Real.cos φ) * (A ^ (n - 1) * B ^ (N - 1 - (n - 1))) := by
      by_cases hn0 : n = 0
      · simp [hn0]
      · rw [show N - 1 - (n - 1) = N - n by omega, C_mul]; ring
    have h2 : A ^ n * (C ((N - n : ℕ) : ℝ) * B ^ (N - n - 1) * C (-Real.sin φ)) =
        -(C (((N - n : ℕ) : ℝ) * Real.sin φ) * (A ^ n * B ^ (N - 1 - n))) := by
      by_cases hNn : N - n = 0
      · simp [hNn]
      · rw [show N - n - 1 = N - 1 - n by omega, C_mul, map_neg]; ring
    rw [h1, h2, ← sub_eq_add_neg]
  refine ⟨hd, ?_⟩; rw [hd]
  have h1 : C (n : ℝ) * krawPoly N n φ -
      X * (C ((n : ℝ) * Real.cos φ) * krawPoly (N - 1) (n - 1) φ) =
      C ((n : ℝ) * Real.sin φ) * krawPoly (N - 1) (n - 1) φ := by
    by_cases hn0 : n = 0
    · simp [hn0]
    · unfold krawPoly
      rw [show N - 1 - (n - 1) = N - n by omega,
        show A ^ n = A ^ (n -
          1) * A by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]]
      simp only [A, C_mul]; ring
  have h2 : C ((N - n : ℕ) : ℝ) * krawPoly N n φ +
      X * (C (((N - n : ℕ) : ℝ) * Real.sin φ) * krawPoly (N - 1) n φ) =
      C (((N - n : ℕ) : ℝ) * Real.cos φ) * krawPoly (N - 1) n φ := by
    by_cases hNn : N - n = 0
    · simp [hNn]
    · unfold krawPoly
      rw [show B ^ (N - n) = B ^ (N - 1 - n) * B by
        rw [← pow_succ, show N - 1 - n + 1 = N - n by omega]]
      simp only [B, C_mul, map_neg]; ring
  rw [show C (N : ℝ) = C (n : ℝ) + C ((N - n : ℕ) : ℝ) by
    rw [← C_add]; congr 1; exact_mod_cast (Nat.add_sub_of_le hn).symm]
  linear_combination h1 + h2

private lemma krawPoly_coeff_same_block {N n x : ℕ} (hn : n ≤ N) (φ : ℝ) :
    ((x : ℝ) * (krawPoly N n φ).coeff x =
      (Real.cos φ ^ 2 * (n : ℝ) + Real.sin φ ^ 2 * ((N - n : ℕ) : ℝ)) * (krawPoly N n φ).coeff x -
        Real.cos φ * Real.sin φ * ((N - n : ℕ) : ℝ) * (krawPoly N (n + 1) φ).coeff x -
        Real.cos φ * Real.sin φ * (n : ℝ) * (krawPoly N (n - 1) φ).coeff x) ∧
    (((x + 1 : ℕ) : ℝ) * (krawPoly N n φ).coeff (x + 1) =
      Real.cos φ * Real.sin φ * ((n : ℝ) - ((N - n : ℕ) : ℝ)) * (krawPoly N n φ).coeff x -
        Real.sin φ ^ 2 * ((N - n : ℕ) : ℝ) * (krawPoly N (n + 1) φ).coeff x +
        Real.cos φ ^ 2 * (n : ℝ) * (krawPoly N (n - 1) φ).coeff x) ∧
    ((if 1 ≤ x then (((N : ℝ) - ((x - 1 : ℕ) : ℝ)) * (krawPoly N n φ).coeff (x - 1)) else 0) =
      Real.cos φ * Real.sin φ * ((n : ℝ) - ((N - n : ℕ) : ℝ)) * (krawPoly N n φ).coeff x +
        Real.cos φ ^ 2 * ((N - n : ℕ) : ℝ) * (krawPoly N (n + 1) φ).coeff x -
        Real.sin φ ^ 2 * (n : ℝ) * (krawPoly N (n - 1) φ).coeff x) := by
  by_cases hN : N = 0
  · subst hN; obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    have h0 : ∀ k, (krawPoly 0 0 φ).coeff (k + 1) = 0 := fun k => by simp [krawPoly, coeff_one]
    refine ⟨by cases x <;> simp [h0], by simp [h0], ?_⟩
    cases x with | zero => simp | succ k => cases k <;> simp [h0]
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
    have hde := krawPoly_deriv_euler hn hN1 φ
    have hX1 : ∀ a : ℝ, a * (n : ℝ) * (X * krawPoly (N - 1) (n - 1) φ).coeff x = a * (n : ℝ) *
        (Real.cos φ * (krawPoly N n φ).coeff x - Real.sin φ * (krawPoly N (n - 1) φ).coeff x) := by
      intro a; by_cases hn0 : n = 0
      · simp [hn0]
      · have hm := congrArg (fun p => p.coeff x) (krawPoly_shifts (show n - 1 ≤ N - 1 by omega) φ).1
        rw [show N - 1 + 1 = N by omega, show n - 1 + 1 = n by omega] at hm
        simp only [coeff_sub, coeff_C_mul] at hm; rw [hm]
    have hX2 : ∀ a : ℝ, a * ((N - n : ℕ) : ℝ) * (X * krawPoly (N - 1) n φ).coeff x =
        a * ((N - n : ℕ) : ℝ) *
        (Real.cos φ * (krawPoly N (n + 1) φ).coeff x - Real.sin φ * (krawPoly N n φ).coeff x) := by
      intro a; by_cases hNn : N - n = 0
      · simp [hNn]
      · have hm := congrArg (fun p => p.coeff x) (krawPoly_shifts (show n ≤ N - 1 by omega) φ).1
        rw [show N - 1 + 1 = N by omega] at hm; simp only [coeff_sub, coeff_C_mul] at hm; rw [hm]
    have hC1 : (n : ℝ) * (krawPoly (N - 1) (n - 1) φ).coeff x = (n : ℝ) *
        (Real.sin φ * (krawPoly N n φ).coeff x + Real.cos φ * (krawPoly N (n - 1) φ).coeff x) := by
      by_cases hn0 : n = 0
      · simp [hn0]
      · have hm := congrArg (fun p => p.coeff x) (krawPoly_shifts (show n - 1 ≤ N - 1 by omega) φ).2
        rw [show N - 1 + 1 = N by omega, show n - 1 + 1 = n by omega] at hm
        simp only [coeff_add, coeff_C_mul] at hm; rw [hm]
    have hC2 : ((N - n : ℕ) : ℝ) * (krawPoly (N - 1) n φ).coeff x = ((N - n : ℕ) : ℝ) *
        (Real.sin φ * (krawPoly N (n + 1) φ).coeff x + Real.cos φ * (krawPoly N n φ).coeff x) := by
      by_cases hNn : N - n = 0
      · simp [hNn]
      · have hm := congrArg (fun p => p.coeff x) (krawPoly_shifts (show n ≤ N - 1 by omega) φ).2
        rw [show N - 1 + 1 = N by omega] at hm; simp only [coeff_add, coeff_C_mul] at hm; rw [hm]
    have hmulC : ∀ c (p : Polynomial ℝ), X * (C c * p) = C c * (X * p) := fun _ _ => by ring
    refine ⟨?_, ?_, ?_⟩
    · have hd := congrArg (fun p => (X * p).coeff x) hde.1
      simp only [mul_sub, coeff_sub, hmulC, coeff_C_mul] at hd
      have hl : (X * (krawPoly N n φ).derivative).coeff x = (x : ℝ) * (krawPoly N n φ).coeff x := by
        rw [coeff_X_mul_ite]; cases x with
        | zero => simp
        | succ k => simp [coeff_derivative]; ring
      rw [hl] at hd; linear_combination hd + hX1 (Real.cos φ) - hX2 (Real.sin φ)
    · have hd := congrArg (fun p => p.coeff x) hde.1
      simp only [coeff_sub, coeff_C_mul, coeff_derivative] at hd; push_cast
      linear_combination hd + Real.cos φ * hC1 - Real.sin φ * hC2
    · have he := congrArg (fun p => (X * p).coeff x) hde.2
      simp only [mul_add, coeff_add, hmulC, coeff_C_mul] at he
      have hl : (X * (C (N : ℝ) * krawPoly N n φ - X * (krawPoly N n φ).derivative)).coeff x =
          if 1 ≤ x then (((N : ℝ) - ((x - 1 : ℕ) : ℝ)) * (krawPoly N n φ).coeff (x -
            1)) else 0 := by
        rw [coeff_X_mul_ite]; cases x with
        | zero => simp
        | succ k =>
          simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, coeff_sub, coeff_C_mul,
            coeff_X_mul_ite, coeff_derivative]
          cases k with
          | zero => simp
          | succ m => simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]; push_cast; ring
      rw [hl] at he; linear_combination he + hX1 (Real.sin φ) + hX2 (Real.cos φ)

private lemma gt_coords {w : Sl3Weight} (Λ : Sl3GTPattern w) :
    (Λ.l21 - Λ.l22 + 1 = ((Λ.d21_22 + 1 : ℕ) : ℝ)) ∧ (Λ.l21 - Λ.l11 = ((Λ.d21_11 : ℕ) : ℝ)) ∧
    (Λ.l11 - Λ.l22 + 1 = ((Λ.k11 + 1 : ℕ) : ℝ)) ∧ (w.l31 - Λ.l21 = ((Λ.d31_21 : ℕ) : ℝ)) ∧
    (w.l31 - Λ.l22 + 1 = ((w.a + Λ.d32_22 + 1 : ℕ) : ℝ)) ∧ (Λ.l21 - w.l32 = (Λ.k21 : ℝ)) ∧
    (Λ.l21 - w.l33 + 1 = ((Λ.k21 + w.b + 1 : ℕ) : ℝ)) ∧
    (w.l32 - Λ.l22 + 1 = ((Λ.d32_22 + 1 : ℕ) : ℝ)) ∧ (Λ.l22 - w.l33 = (Λ.k22 : ℝ)) := by
  simp only [Sl3GTPattern.l21_def, Sl3GTPattern.l22_def, Sl3GTPattern.l11_def,
    Sl3Weight.l31_def, Sl3Weight.l32_def, Sl3Weight.l33_def, d21_11_eq,
    d31_21_eq, d32_22_eq, d21_22_eq]
  have h1 : ((Λ.k21 + (w.b - Λ.k22) - Λ.k11 : ℕ) : ℝ) =
      (Λ.k21 : ℝ) + ((w.b : ℝ) - (Λ.k22 : ℝ)) - (Λ.k11 : ℝ) := by
    rw [Nat.cast_sub Λ.hk11, Nat.cast_add, Nat.cast_sub Λ.hk22]
  have h2 : ((w.b - Λ.k22 : ℕ) : ℝ) = (w.b : ℝ) - (Λ.k22 : ℝ) := Nat.cast_sub Λ.hk22
  have h3 : ((w.a - Λ.k21 : ℕ) : ℝ) = (w.a : ℝ) - (Λ.k21 : ℝ) := Nat.cast_sub Λ.hk21
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (push_cast; (try rw [h1]); (try rw [h2]); (try rw [h3]); ring)

lemma sum_k11_eq {w : Sl3Weight} (k21 k22 k11 : ℕ) (f : Sl3GTPattern w → ℝ)
    (h0 : ∀ b : Sl3GTPattern w, ¬(b.k21 = k21 ∧ b.k22 = k22 ∧ b.k11 = k11) → f b = 0) :
    (∑ b : Sl3GTPattern w, f b) =
      if h : k21 ≤ w.a ∧ k22 ≤ w.b ∧ k11 ≤ k21 + (w.b - k22) then
        f ⟨k21, k22, k11, h.1, h.2.1, h.2.2⟩
      else 0 := by
  split_ifs with h
  · exact Finset.sum_eq_single ⟨k21, k22, k11, h.1, h.2.1, h.2.2⟩
      (fun b _ hne => h0 b fun hc => hne (Sl3GTPattern.ext hc.1 hc.2.1 hc.2.2))
      (fun hn => absurd (Finset.mem_univ _) hn)
  · exact Finset.sum_eq_zero fun b _ => h0 b fun hc =>
      h ⟨hc.1 ▸ b.hk21, hc.2.1 ▸ b.hk22, hc.1 ▸ hc.2.1 ▸ hc.2.2 ▸ b.hk11⟩

lemma gtMat_diag_mul (w : Sl3Weight) (φ : ℝ) (i : Fin 3) (Λ' Λ : Sl3GTPattern w) :
    (gtMat w i i * rhoMat w φ) Λ' Λ = gtMat w i i Λ' Λ' * rhoMat w φ Λ' Λ ∧
    (rhoMat w φ * gtMat w i i) Λ' Λ = rhoMat w φ Λ' Λ * gtMat w i i Λ Λ := by
  constructor <;> rw [Matrix.mul_apply]
  · exact Finset.sum_eq_single Λ' (fun b _ hne => by fin_cases i <;> simp [gtMat_def, hne.symm])
      (fun hn => absurd (Finset.mem_univ _) hn)
  · exact Finset.sum_eq_single Λ (fun b _ hne => by fin_cases i <;> simp [gtMat_def, hne])
      (fun hn => absurd (Finset.mem_univ _) hn)

private lemma psiGtMat_rotZ_all (w : Sl3Weight) (φ : ℝ) :
    (psiGtMat w (rotZ φ) 0 0 = (Real.cos φ ^ 2) • gtMat w 0 0 -
      (Real.cos φ * Real.sin φ) • gtMat w 0 1 - (Real.cos φ * Real.sin φ) • gtMat w 1 0 +
      (Real.sin φ ^ 2) • gtMat w 1 1) ∧
    (psiGtMat w (rotZ φ) 1 1 = (Real.sin φ ^ 2) • gtMat w 0 0 +
      (Real.cos φ * Real.sin φ) • gtMat w 0 1 + (Real.cos φ * Real.sin φ) • gtMat w 1 0 +
      (Real.cos φ ^ 2) • gtMat w 1 1) ∧
    (psiGtMat w (rotZ φ) 0 1 = (Real.cos φ * Real.sin φ) • (gtMat w 0 0 - gtMat w 1 1) +
      (Real.cos φ ^ 2) • gtMat w 0 1 - (Real.sin φ ^ 2) • gtMat w 1 0) ∧
    (psiGtMat w (rotZ φ) 1 0 = (Real.cos φ * Real.sin φ) • (gtMat w 0 0 - gtMat w 1 1) -
      (Real.sin φ ^ 2) • gtMat w 0 1 + (Real.cos φ ^ 2) • gtMat w 1 0) ∧
    (psiGtMat w (rotZ φ) 0 2 = Real.cos φ • gtMat w 0 2 - Real.sin φ • gtMat w 1 2) ∧
    (psiGtMat w (rotZ φ) 1 2 = Real.sin φ • gtMat w 0 2 + Real.cos φ • gtMat w 1 2) ∧
    (psiGtMat w (rotZ φ) 2 0 = Real.cos φ • gtMat w 2 0 - Real.sin φ • gtMat w 2 1) ∧
    (psiGtMat w (rotZ φ) 2 1 = Real.sin φ • gtMat w 2 0 + Real.cos φ • gtMat w 2 1) ∧
    (psiGtMat w (rotZ φ) 2 2 = gtMat w 2 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (ext Λ' Λ; simp [psiGtMat_def, rotZ_val, rotZMat_def, Fin.sum_univ_three])
  all_goals ring
/-- Action of `Ψ_{R^z_φ}` on the Cartan generator `H = e₁₁ - e₂₂` (eq. 592). -/
theorem psiGtMat_rotZ_H (w : Sl3Weight) (φ : ℝ) :
    psiGtMat w (rotZ φ) 0 0 - psiGtMat w (rotZ φ) 1 1 =
      (Real.cos φ ^ 2 - Real.sin φ ^ 2) • (gtMat w 0 0 - gtMat w 1 1) -
        (2 * Real.cos φ * Real.sin φ) • (gtMat w 0 1 + gtMat w 1 0) := by
  have hp := psiGtMat_rotZ_all w φ; rw [hp.1, hp.2.1]; ext Λ' Λ
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
private lemma fact_mul_pred {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * ((m - 1).factorial : ℝ) = (m.factorial : ℝ) := by
  conv_rhs => rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ]
  rw [Nat.cast_mul, show ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) by exact_mod_cast (by omega)]

private lemma gtMat_01_10_mul_rhoMat (w : Sl3Weight) (φ : ℝ) (Λ' Λ : Sl3GTPattern w) :
    ((gtMat w 0 1 * rhoMat w φ) Λ' Λ = if Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 ∧ 1 ≤ Λ'.k11 then
      ((Λ'.k11.factorial : ℝ) / (Λ.k11.factorial : ℝ)) *
        (((Λ.d21_22 : ℝ) - ((Λ'.k11 - 1 : ℕ) : ℝ)) *
          (krawPoly Λ.d21_22 Λ.k11 φ).coeff (Λ'.k11 - 1)) else 0) ∧
    ((gtMat w 1 0 * rhoMat w φ) Λ' Λ = if Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 then
      ((Λ'.k11.factorial : ℝ) / (Λ.k11.factorial : ℝ)) *
        (((Λ'.k11 + 1 : ℕ) : ℝ) * (krawPoly Λ.d21_22 Λ.k11 φ).coeff (Λ'.k11 + 1)) else 0) ∧
    ((rhoMat w φ * gtMat w 0 1) Λ' Λ = if Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 then
      ((Λ'.k11.factorial : ℝ) / (Λ.k11.factorial : ℝ)) *
        (((Λ.d21_22 - Λ.k11 : ℕ) : ℝ) * (krawPoly Λ.d21_22 (Λ.k11 + 1) φ).coeff Λ'.k11) else 0) ∧
    ((rhoMat w φ * gtMat w 1 0) Λ' Λ = if Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 then
      ((Λ'.k11.factorial : ℝ) / (Λ.k11.factorial : ℝ)) *
        ((Λ.k11 : ℝ) * (krawPoly Λ.d21_22 (Λ.k11 - 1) φ).coeff Λ'.k11) else 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_apply]
    by_cases hx : 1 ≤ Λ'.k11
    · rw [sum_k11_eq Λ'.k21 Λ'.k22 (Λ'.k11 - 1) _ fun b hb => by
        rw [gtMat_def]; dsimp only; split_ifs with hc
        · exact absurd ⟨hc.1.symm, hc.2.1.symm, by omega⟩ hb
        · simp]
      have ha : Λ'.k21 ≤ w.a ∧ Λ'.k22 ≤ w.b ∧ Λ'.k11 - 1 ≤ Λ'.k21 + (w.b - Λ'.k22) :=
        ⟨Λ'.hk21, Λ'.hk22, by have := Λ'.hk11; omega⟩
      rw [dite_of_pos ha, gtMat_def, rhoMat_eq_krawPoly_coeff]; dsimp only
      rw [ite_of_pos ⟨rfl, rfl, (Nat.sub_add_cancel hx).symm⟩]
      by_cases h : Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22
      · rw [ite_of_pos h, ite_of_pos ⟨h.1, h.2, hx⟩]
        have hc := gt_coords (w := w) ⟨Λ'.k21, Λ'.k22, Λ'.k11 - 1, ha.1, ha.2.1, ha.2.2⟩
        rw [hc.2.1, hc.2.2.1, d21_11_eq, d21_22_eq]
        simp only [h.1, h.2, Nat.sub_add_cancel hx,
          show ((Λ.k21 + (w.b - Λ.k22) - (Λ'.k11 - 1) : ℕ) : ℝ) =
            (Λ.d21_22 : ℝ) - ((Λ'.k11 - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub (by have := Λ'.hk11; simp only [h.1, h.2] at this; omega)]; rfl]
        rw [← fact_mul_pred hx]; ring
      · rw [ite_of_neg h, ite_of_neg fun hc => h ⟨hc.1, hc.2.1⟩, mul_zero]
    · rw [ite_of_neg fun hc => hx hc.2.2]
      exact Finset.sum_eq_zero fun b _ => by
        rw [gtMat_def]; dsimp only; split_ifs <;> first | omega | simp
  · rw [Matrix.mul_apply, sum_k11_eq Λ'.k21 Λ'.k22 (Λ'.k11 + 1) _ fun b hb => by
      rw [gtMat_def]; dsimp only; split_ifs with hc
      · exact absurd ⟨hc.1.symm, hc.2.1.symm, hc.2.2.symm⟩ hb
      · simp]
    by_cases h : Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22
    · rw [ite_of_pos h]
      by_cases hb : Λ'.k21 ≤ w.a ∧ Λ'.k22 ≤ w.b ∧ Λ'.k11 + 1 ≤ Λ'.k21 + (w.b - Λ'.k22)
      · rw [dite_of_pos hb, gtMat_def, rhoMat_eq_krawPoly_coeff]; dsimp only
        rw [ite_of_pos ⟨rfl, rfl, rfl⟩, ite_of_pos h, one_mul, Nat.factorial_succ]; push_cast; ring
      · rw [dite_of_neg hb]
        have hdeg : Λ.d21_22 < Λ'.k11 + 1 := by
          have := Λ'.hk21; have := Λ'.hk22; simp only [d21_22_eq, ← h.1, ← h.2]; omega
        rw [coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (krawPoly_natDegree_le (hk11_le Λ) φ) hdeg)]
        ring
    · rw [ite_of_neg h]; split_ifs with hb
      · rw [rhoMat_eq_krawPoly_coeff]; dsimp only; rw [ite_of_neg h, mul_zero]
      · rfl
  · rw [Matrix.mul_apply, sum_k11_eq Λ.k21 Λ.k22 (Λ.k11 + 1) _ fun b hb => by
      rw [gtMat_def]; dsimp only; split_ifs; simp]
    by_cases h : Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22
    · rw [ite_of_pos h]
      by_cases hb : Λ.k21 ≤ w.a ∧ Λ.k22 ≤ w.b ∧ Λ.k11 + 1 ≤ Λ.k21 + (w.b - Λ.k22)
      · rw [dite_of_pos hb, gtMat_def, rhoMat_eq_krawPoly_coeff]; dsimp only
        rw [ite_of_pos h, ite_of_pos ⟨rfl, rfl, rfl⟩, (gt_coords Λ).2.1, (gt_coords Λ).2.2.1,
          d21_11_eq, Nat.factorial_succ]
        have hd : (⟨Λ.k21, Λ.k22, Λ.k11 + 1, hb.1, hb.2.1, hb.2.2⟩ : Sl3GTPattern w).d21_22 =
            Λ.d21_22 := rfl
        rw [hd]; push_cast
        field_simp [show ((Λ.k11 : ℝ) + 1) ≠ 0 by positivity,
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
      · rw [dite_of_neg hb]
        have h0 : Λ.d21_22 - Λ.k11 = 0 := by
          have := Λ.hk21; have := Λ.hk22; simp only [d21_22_eq]; omega
        simp [h0]
    · rw [ite_of_neg h]; split_ifs with hb
      · rw [rhoMat_eq_krawPoly_coeff]; dsimp only; rw [ite_of_neg h, zero_mul]
      · rfl
  · rw [Matrix.mul_apply]
    by_cases hn : 1 ≤ Λ.k11
    · rw [sum_k11_eq Λ.k21 Λ.k22 (Λ.k11 - 1) _ fun b hb => by
        rw [gtMat_def]; dsimp only; split_ifs with hc
        · exact absurd ⟨hc.1, hc.2.1, by omega⟩ hb
        · simp]
      have ha : Λ.k21 ≤ w.a ∧ Λ.k22 ≤ w.b ∧ Λ.k11 - 1 ≤ Λ.k21 + (w.b - Λ.k22) :=
        ⟨Λ.hk21, Λ.hk22, by have := Λ.hk11; omega⟩
      rw [dite_of_pos ha, gtMat_def]; dsimp only
      rw [ite_of_pos ⟨rfl, rfl, Nat.sub_add_cancel hn⟩, rhoMat_eq_krawPoly_coeff, mul_one]
      split_ifs with h
      · have hd : (⟨Λ.k21, Λ.k22, Λ.k11 - 1, ha.1, ha.2.1, ha.2.2⟩ : Sl3GTPattern w).d21_22 =
            Λ.d21_22 := rfl
        rw [hd, ← fact_mul_pred hn]
        field_simp [Nat.cast_ne_zero.mpr (show Λ.k11 ≠ 0 by omega),
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
      · rfl
    · simp only [show Λ.k11 = 0 by omega, Nat.cast_zero, zero_mul, mul_zero, ite_self]
      exact Finset.sum_eq_zero fun b _ => by
        rw [gtMat_def]; dsimp only; split_ifs <;> first | omega | simp

lemma rhoMat_intertwine_sl2 (w : Sl3Weight) (φ : ℝ) :
    (rhoMat w φ * psiGtMat w (rotZ φ) 0 0 = gtMat w 0 0 * rhoMat w φ) ∧
    (rhoMat w φ * psiGtMat w (rotZ φ) 1 1 = gtMat w 1 1 * rhoMat w φ) ∧
    (rhoMat w φ * psiGtMat w (rotZ φ) 0 1 = gtMat w 0 1 * rhoMat w φ) ∧
    (rhoMat w φ * psiGtMat w (rotZ φ) 1 0 = gtMat w 1 0 * rhoMat w φ) := by
  have hp := psiGtMat_rotZ_all w φ
  have hH : ∀ Λ : Sl3GTPattern w,
      gtMat w 0 0 Λ Λ - gtMat w 1 1 Λ Λ = (Λ.k11 : ℝ) - ((Λ.d21_22 - Λ.k11 : ℕ) : ℝ) := fun Λ => by
    have := (gt_coords Λ).2.1
    simp only [gtMat_def, ↓reduceIte, Sl3GTPattern.l11_def, d21_11_eq] at this ⊢; linarith
  have h00 : rhoMat w φ * psiGtMat w (rotZ φ) 0 0 = gtMat w 0 0 * rhoMat w φ := by
    rw [hp.1]; ext Λ' Λ
    have hd0 := gtMat_diag_mul w φ 0 Λ' Λ; have hd1 := gtMat_diag_mul w φ 1 Λ' Λ
    have hm := gtMat_01_10_mul_rhoMat w φ Λ' Λ
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, hd0.1, hd0.2, hd1.2, hm.2.2.1, hm.2.2.2]
    rw [rhoMat_eq_krawPoly_coeff]; split_ifs with h
    · have hg0' : gtMat w 0 0 Λ' Λ' = Λ.l22 + (Λ'.k11 : ℝ) := by
        simp [gtMat_def, Sl3GTPattern.l11_def, Sl3GTPattern.l22_def, h.2]
      have hg0 : gtMat w 0 0 Λ Λ = Λ.l22 + (Λ.k11 : ℝ) := by simp [gtMat_def, Sl3GTPattern.l11_def]
      have hg1 : gtMat w 1 1 Λ Λ = Λ.l22 + ((Λ.d21_22 - Λ.k11 : ℕ) : ℝ) := by
        have := (gt_coords Λ).2.1; simp only [gtMat_def, ↓reduceIte, d21_11_eq] at this ⊢
        linarith
      rw [hg0', hg0, hg1]
      linear_combination ((Λ'.k11.factorial : ℝ) / (Λ.k11.factorial : ℝ)) *
          (krawPoly Λ.d21_22 Λ.k11 φ).coeff Λ'.k11 * Λ.l22 * Real.cos_sq_add_sin_sq φ -
        ((Λ'.k11.factorial : ℝ) / (Λ.k11.factorial : ℝ)) *
          (krawPoly_coeff_same_block (hk11_le Λ) (x := Λ'.k11) φ).1
    · simp
  have h11 : rhoMat w φ * psiGtMat w (rotZ φ) 1 1 = gtMat w 1 1 * rhoMat w φ := by
    have hsum : psiGtMat w (rotZ φ) 0 0 + psiGtMat w (rotZ φ) 1 1 = gtMat w 0 0 + gtMat w 1 1 := by
      rw [hp.1, hp.2.1]; ext Λ' Λ
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination (gtMat w 0 0 Λ' Λ + gtMat w 1 1 Λ' Λ) * Real.cos_sq_add_sin_sq φ
    have hcomm : rhoMat w φ * (gtMat w 0 0 + gtMat w 1 1) =
        (gtMat w 0 0 + gtMat w 1 1) * rhoMat w φ := by
      ext Λ' Λ
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, (gtMat_diag_mul w φ 0 Λ' Λ).1,
        (gtMat_diag_mul w φ 0 Λ' Λ).2, (gtMat_diag_mul w φ 1 Λ' Λ).1, (gtMat_diag_mul w φ 1 Λ' Λ).2]
      by_cases h : Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22
      · have hdg : gtMat w 0 0 Λ' Λ' + gtMat w 1 1 Λ' Λ' = gtMat w 0 0 Λ Λ + gtMat w 1 1 Λ Λ := by
          simp [gtMat_def, Sl3GTPattern.l21_def, Sl3GTPattern.l22_def, h.1, h.2]
        linear_combination -rhoMat w φ Λ' Λ * hdg
      · rw [rhoMat_eq_krawPoly_coeff, ite_of_neg h]; ring
    have hall : rhoMat w φ * psiGtMat w (rotZ φ) 0 0 + rhoMat w φ * psiGtMat w (rotZ φ) 1 1 =
        gtMat w 0 0 * rhoMat w φ + gtMat w 1 1 * rhoMat w φ := by
      rw [← Matrix.mul_add, hsum, hcomm, Matrix.add_mul]
    rw [h00] at hall; exact add_left_cancel hall
  refine ⟨h00, h11, ?_, ?_⟩
  · rw [hp.2.2.1]; ext Λ' Λ
    have hd0 := gtMat_diag_mul w φ 0 Λ' Λ; have hd1 := gtMat_diag_mul w φ 1 Λ' Λ
    have hm := gtMat_01_10_mul_rhoMat w φ Λ' Λ
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, hd0.2, hd1.2, hm.1, hm.2.2.1, hm.2.2.2]
    rw [rhoMat_eq_krawPoly_coeff]
    by_cases h : Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22
    · have hpoly := (krawPoly_coeff_same_block (hk11_le Λ) (x := Λ'.k11) φ).2.2
      by_cases hx : 1 ≤ Λ'.k11 <;>
        (simp only [h.1, h.2, hx, and_self, and_false, ↓reduceIte] at hpoly ⊢
         linear_combination -((Λ'.k11.factorial : ℝ) / (Λ.k11.factorial : ℝ)) * hpoly +
           Real.cos φ * Real.sin φ * (((Λ'.k11.factorial : ℝ) / (Λ.k11.factorial : ℝ)) *
             (krawPoly Λ.d21_22 Λ.k11 φ).coeff Λ'.k11) * hH Λ)
    · simp only [ite_of_neg h, ite_of_neg (fun hc : Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 ∧
        1 ≤ Λ'.k11 => h ⟨hc.1, hc.2.1⟩)]; ring
  · rw [hp.2.2.2.1]; ext Λ' Λ
    have hd0 := gtMat_diag_mul w φ 0 Λ' Λ; have hd1 := gtMat_diag_mul w φ 1 Λ' Λ
    have hm := gtMat_01_10_mul_rhoMat w φ Λ' Λ
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, hd0.2, hd1.2, hm.2.1, hm.2.2.1, hm.2.2.2]
    rw [rhoMat_eq_krawPoly_coeff]; split_ifs with h
    · linear_combination -((Λ'.k11.factorial : ℝ) / (Λ.k11.factorial : ℝ)) *
        (krawPoly_coeff_same_block (hk11_le Λ) (x := Λ'.k11) φ).2.1 +
        Real.cos φ * Real.sin φ * (((Λ'.k11.factorial : ℝ) / (Λ.k11.factorial : ℝ)) *
          (krawPoly Λ.d21_22 Λ.k11 φ).coeff Λ'.k11) * hH Λ
    · simp

private lemma gtMat_02_12_intertwine (w : Sl3Weight) (φ : ℝ) :
    rhoMat w φ * psiGtMat w (rotZ φ) 0 2 = gtMat w 0 2 * rhoMat w φ ∧
    rhoMat w φ * psiGtMat w (rotZ φ) 1 2 = gtMat w 1 2 * rhoMat w φ := by
  have haux : ∀ (Λ' Λ : Sl3GTPattern w),
      (rhoMat w φ * (Real.cos φ • gtMat w 0 2 - Real.sin φ • gtMat w 1 2)) Λ' Λ =
        (gtMat w 0 2 * rhoMat w φ) Λ' Λ ∧
      (rhoMat w φ * (Real.sin φ • gtMat w 0 2 + Real.cos φ • gtMat w 1 2)) Λ' Λ =
        (gtMat w 1 2 * rhoMat w φ) Λ' Λ := by
    intro Λ' Λ
    set N := Λ.d21_22; set n := Λ.k11; set x := Λ'.k11
    have hnN : n ≤ N := Λ.hk11
    by_cases h1 : Λ'.k21 = Λ.k21 + 1 ∧ Λ'.k22 = Λ.k22
    · set F := (w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1)
      have ha1 : Λ.k21 + 1 ≤ w.a ∧ Λ.k22 ≤ w.b ∧ n + 1 ≤ Λ.k21 + 1 + (w.b - Λ.k22) :=
        ⟨h1.1 ▸ Λ'.hk21, Λ.hk22, by have := Λ.hk11; omega⟩
      have ha2 : Λ.k21 + 1 ≤ w.a ∧ Λ.k22 ≤ w.b ∧ n ≤ Λ.k21 + 1 + (w.b - Λ.k22) :=
        ⟨h1.1 ▸ Λ'.hk21, Λ.hk22, by have := Λ.hk11; omega⟩
      have hd1 : Λ.k21 + 1 + (w.b - Λ.k22) = N + 1 := by simp [d21_22_eq, N]; omega
      have h02R : (rhoMat w φ * gtMat w 0 2) Λ' Λ =
          F * ((x.factorial : ℝ) / (n.factorial : ℝ)) * (krawPoly (N + 1) (n + 1) φ).coeff x := by
        rw [Matrix.mul_apply, sum_k11_eq (Λ.k21 + 1) Λ.k22 (n + 1) _ fun b hb => by
          by_cases hρ : Λ'.k21 = b.k21 ∧ Λ'.k22 = b.k22
          · rw [gtMat_def]; dsimp only; split_ifs with c1 c2
            · exact absurd c1 hb
            · omega
            · simp
          · rw [rhoMat_eq_krawPoly_coeff, ite_of_neg hρ, zero_mul]]
        rw [dite_of_pos ha1, gtMat_def, rhoMat_eq_krawPoly_coeff]; dsimp only
        rw [ite_of_pos h1, ite_of_pos ⟨rfl, rfl, rfl⟩, d21_22_eq]; dsimp only; rw [hd1,
          (gt_coords Λ).2.2.1, Nat.factorial_succ]
        dsimp [F, n, x]; push_cast
        field_simp [show ((Λ.k11 : ℝ) + 1) ≠ 0 by positivity,
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
      have h12R : (rhoMat w φ * gtMat w 1 2) Λ' Λ =
          F * ((x.factorial : ℝ) / (n.factorial : ℝ)) * (krawPoly (N + 1) n φ).coeff x := by
        rw [Matrix.mul_apply, sum_k11_eq (Λ.k21 + 1) Λ.k22 n _ fun b hb => by
          by_cases hρ : Λ'.k21 = b.k21 ∧ Λ'.k22 = b.k22
          · rw [gtMat_def]; dsimp only; split_ifs with c1 c2
            · exact absurd c1 hb
            · omega
            · simp
          · rw [rhoMat_eq_krawPoly_coeff, ite_of_neg hρ, zero_mul]]
        rw [dite_of_pos ha2, gtMat_def, rhoMat_eq_krawPoly_coeff]; dsimp only
        rw [ite_of_pos h1, ite_of_pos ⟨rfl, rfl, rfl⟩, d21_22_eq]; dsimp only; rw [hd1]
        dsimp [F, n, x]; simp only [Sl3GTPattern.l21_def, Sl3GTPattern.l22_def, Sl3Weight.l31_def,
          Sl3Weight.l32_def, Sl3Weight.l33_def]; push_cast; ring
      have h02L : (gtMat w 0 2 * rhoMat w φ) Λ' Λ =
          F * ((x.factorial : ℝ) / (n.factorial : ℝ)) * (X * krawPoly N n φ).coeff x := by
        rw [Matrix.mul_apply, coeff_X_mul_ite]
        by_cases hx : 1 ≤ x
        · rw [ite_of_pos hx, sum_k11_eq Λ.k21 Λ.k22 (x - 1) _ fun b hb => by
            by_cases hρ : b.k21 = Λ.k21 ∧ b.k22 = Λ.k22
            · rw [gtMat_def]; dsimp only; split_ifs with c1 c2
              · exact absurd ⟨hρ.1, hρ.2, by omega⟩ hb
              · omega
              · simp
            · rw [rhoMat_eq_krawPoly_coeff, ite_of_neg hρ, mul_zero]]
          have ha : Λ.k21 ≤ w.a ∧ Λ.k22 ≤ w.b ∧ x - 1 ≤ Λ.k21 + (w.b - Λ.k22) :=
            ⟨Λ.hk21, Λ.hk22, by have := Λ'.hk11; simp only [h1.1, h1.2] at this; omega⟩
          rw [dite_of_pos ha, gtMat_def, rhoMat_eq_krawPoly_coeff]; dsimp only
          rw [ite_of_pos ⟨h1.1, h1.2, (Nat.sub_add_cancel hx).symm⟩, ite_of_pos ⟨rfl, rfl⟩]
          have hc := gt_coords (w := w) ⟨Λ.k21, Λ.k22, x - 1, ha.1, ha.2.1, ha.2.2⟩
          rw [hc.2.2.1, Nat.sub_add_cancel hx]
          dsimp [F, N, n]; simp only [Sl3GTPattern.l21_def, Sl3GTPattern.l22_def,
            Sl3Weight.l31_def, Sl3Weight.l32_def, Sl3Weight.l33_def]
          rw [← fact_mul_pred hx]; push_cast; ring
        · rw [ite_of_neg hx, mul_zero]
          refine Finset.sum_eq_zero fun b _ => ?_
          by_cases hρ : b.k21 = Λ.k21 ∧ b.k22 = Λ.k22
          · rw [gtMat_def]; dsimp only; split_ifs <;> first | omega | simp
          · rw [rhoMat_eq_krawPoly_coeff, ite_of_neg hρ, mul_zero]
      have h12L : (gtMat w 1 2 * rhoMat w φ) Λ' Λ =
          F * ((x.factorial : ℝ) / (n.factorial : ℝ)) * (krawPoly N n φ).coeff x := by
        rw [Matrix.mul_apply, sum_k11_eq Λ.k21 Λ.k22 x _ fun b hb => by
          by_cases hρ : b.k21 = Λ.k21 ∧ b.k22 = Λ.k22
          · rw [gtMat_def]; dsimp only; split_ifs with c1 c2
            · exact absurd ⟨hρ.1, hρ.2, c1.2.2.symm⟩ hb
            · omega
            · simp
          · rw [rhoMat_eq_krawPoly_coeff, ite_of_neg hρ, mul_zero]]
        split_ifs with ha
        · rw [gtMat_def, rhoMat_eq_krawPoly_coeff]; dsimp only
          rw [ite_of_pos ⟨h1.1, h1.2, rfl⟩, ite_of_pos ⟨rfl, rfl⟩]
          dsimp [F, N, n]; simp only [Sl3GTPattern.l21_def, Sl3GTPattern.l22_def,
            Sl3Weight.l31_def, Sl3Weight.l32_def, Sl3Weight.l33_def]; push_cast; ring
        · have hxgt : N < x := by
            have := Λ.hk21; have := Λ.hk22; simp only [d21_22_eq, N]; omega
          rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (krawPoly_natDegree_le hnN φ) hxgt),
            mul_zero]
      constructor
      · simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul, h02R, h12R, h02L]
        have hp := congrArg (fun p => p.coeff x) (krawPoly_shifts hnN φ).1
        simp only [coeff_sub, coeff_C_mul] at hp; rw [hp]; ring
      · simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, h02R, h12R, h12L]
        have hp := congrArg (fun p => p.coeff x) (krawPoly_shifts hnN φ).2
        simp only [coeff_add, coeff_C_mul] at hp; rw [hp]; ring
    · by_cases h2 : Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 + 1
      · have hN1 : 1 ≤ N := by have := Λ'.hk22; simp only [d21_22_eq, N]; omega
        have hd1 : Λ.k21 + (w.b - (Λ.k22 + 1)) = N - 1 := by
          have := Λ'.hk22; simp only [d21_22_eq, N]; omega
        set F := (w.l31 - Λ.l22 + 1) / (Λ.l21 - Λ.l22 + 1)
        have h02R : (rhoMat w φ * gtMat w 0 2) Λ' Λ =
            -F * ((x.factorial : ℝ) / (n.factorial : ℝ)) *
              (((N - n : ℕ) : ℝ) * (krawPoly (N - 1) n φ).coeff x) := by
          rw [Matrix.mul_apply, sum_k11_eq Λ.k21 (Λ.k22 + 1) n _ fun b hb => by
            by_cases hρ : Λ'.k21 = b.k21 ∧ Λ'.k22 = b.k22
            · rw [gtMat_def]; dsimp only; split_ifs <;> first | omega | simp
            · rw [rhoMat_eq_krawPoly_coeff, ite_of_neg hρ, zero_mul]]
          split_ifs with ha
          · rw [gtMat_def, rhoMat_eq_krawPoly_coeff]; dsimp only
            rw [ite_of_pos h2, ite_of_neg (by omega), ite_of_pos ⟨rfl, rfl, rfl⟩, d21_22_eq]
            dsimp only; rw [hd1, (gt_coords Λ).2.1, d21_11_eq]
            dsimp [F, N, n, x]; ring
          · have h0 : N - n = 0 := by
              have := Λ.hk21; have := Λ'.hk22; simp only [d21_22_eq, N, n] at ha ⊢; omega
            simp [h0]
        have h12R : (rhoMat w φ * gtMat w 1 2) Λ' Λ =
            F * ((x.factorial : ℝ) / (n.factorial : ℝ)) *
              ((n : ℝ) * (krawPoly (N - 1) (n - 1) φ).coeff x) := by
          rw [Matrix.mul_apply]
          by_cases hn0 : 1 ≤ n
          · rw [sum_k11_eq Λ.k21 (Λ.k22 + 1) (n - 1) _ fun b hb => by
              by_cases hρ : Λ'.k21 = b.k21 ∧ Λ'.k22 = b.k22
              · rw [gtMat_def]; dsimp only; split_ifs with c1 c2
                · omega
                · exact absurd ⟨c2.1, c2.2.1, by omega⟩ hb
                · simp
              · rw [rhoMat_eq_krawPoly_coeff, ite_of_neg hρ, zero_mul]]
            have ha : Λ.k21 ≤ w.a ∧ Λ.k22 + 1 ≤ w.b ∧ n - 1 ≤ Λ.k21 + (w.b - (Λ.k22 + 1)) :=
              ⟨Λ.hk21, h2.2 ▸ Λ'.hk22, by have := Λ.hk11; have := Λ'.hk22; omega⟩
            rw [dite_of_pos ha, gtMat_def, rhoMat_eq_krawPoly_coeff]; dsimp only
            rw [ite_of_pos h2, ite_of_neg (by omega), ite_of_pos ⟨rfl, rfl, Nat.sub_add_cancel hn0⟩,
              d21_22_eq]; dsimp only; rw [hd1]
            dsimp [F, x]; rw [← fact_mul_pred hn0]
            field_simp [Nat.cast_ne_zero.mpr (show n ≠ 0 by omega),
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
          · simp only [show n = 0 by omega, Nat.cast_zero, zero_mul, mul_zero]
            refine Finset.sum_eq_zero fun b _ => ?_
            by_cases hρ : Λ'.k21 = b.k21 ∧ Λ'.k22 = b.k22
            · rw [gtMat_def]; dsimp only; split_ifs <;> first | omega | simp
            · rw [rhoMat_eq_krawPoly_coeff, ite_of_neg hρ, zero_mul]
        have h02L : (gtMat w 0 2 * rhoMat w φ) Λ' Λ =
            -F * ((x.factorial : ℝ) / (n.factorial : ℝ)) *
              (((N : ℝ) - (x : ℝ)) * (krawPoly N n φ).coeff x) := by
          rw [Matrix.mul_apply, sum_k11_eq Λ.k21 Λ.k22 x _ fun b hb => by
            by_cases hρ : b.k21 = Λ.k21 ∧ b.k22 = Λ.k22
            · rw [gtMat_def]; dsimp only; split_ifs with c1 c2
              · omega
              · exact absurd ⟨hρ.1, hρ.2, c2.2.2.symm⟩ hb
              · simp
            · rw [rhoMat_eq_krawPoly_coeff, ite_of_neg hρ, mul_zero]]
          have ha : Λ.k21 ≤ w.a ∧ Λ.k22 ≤ w.b ∧ x ≤ Λ.k21 + (w.b - Λ.k22) :=
            ⟨Λ.hk21, Λ.hk22, by have := Λ'.hk11; have := Λ'.hk22; simp only [h2.2] at this; omega⟩
          rw [dite_of_pos ha, gtMat_def, rhoMat_eq_krawPoly_coeff]; dsimp only
          rw [ite_of_neg (by omega), ite_of_pos ⟨h2.1, h2.2, rfl⟩, ite_of_pos ⟨rfl, rfl⟩]
          have hc := gt_coords (w := w) ⟨Λ.k21, Λ.k22, x, ha.1, ha.2.1, ha.2.2⟩
          rw [hc.2.1, d21_11_eq, d21_22_eq]; dsimp only
          rw [show ((Λ.k21 + (w.b - Λ.k22) - x : ℕ) : ℝ) = (N : ℝ) - (x : ℝ) by
              rw [Nat.cast_sub ha.2.2]; rfl]
          dsimp [F, N, n]; simp only [Sl3GTPattern.l21_def, Sl3GTPattern.l22_def,
            Sl3Weight.l31_def, Sl3Weight.l32_def, Sl3Weight.l33_def]; push_cast; ring
        have h12L : (gtMat w 1 2 * rhoMat w φ) Λ' Λ =
            F * ((x.factorial : ℝ) / (n.factorial : ℝ)) *
              (((x + 1 : ℕ) : ℝ) * (krawPoly N n φ).coeff (x + 1)) := by
          rw [Matrix.mul_apply, sum_k11_eq Λ.k21 Λ.k22 (x + 1) _ fun b hb => by
            by_cases hρ : b.k21 = Λ.k21 ∧ b.k22 = Λ.k22
            · rw [gtMat_def]; dsimp only; split_ifs with c1 c2
              · omega
              · exact absurd ⟨hρ.1, hρ.2, c2.2.2.symm⟩ hb
              · simp
            · rw [rhoMat_eq_krawPoly_coeff, ite_of_neg hρ, mul_zero]]
          have ha : Λ.k21 ≤ w.a ∧ Λ.k22 ≤ w.b ∧ x + 1 ≤ Λ.k21 + (w.b - Λ.k22) :=
            ⟨Λ.hk21, Λ.hk22, by have := Λ'.hk11; have := Λ'.hk22; simp only [h2.2] at this; omega⟩
          rw [dite_of_pos ha, gtMat_def, rhoMat_eq_krawPoly_coeff]; dsimp only
          rw [ite_of_neg (by omega), ite_of_pos ⟨h2.1, h2.2, rfl⟩, ite_of_pos ⟨rfl, rfl⟩,
            Nat.factorial_succ]
          dsimp [F, N, n]; simp only [Sl3GTPattern.l21_def, Sl3GTPattern.l22_def,
            Sl3Weight.l31_def, Sl3Weight.l32_def, Sl3Weight.l33_def]; push_cast; ring
        have hde := krawPoly_deriv_euler hnN hN1 φ
        constructor
        · simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply,
            smul_eq_mul, h02R, h12R, h02L]
          have hpe : ((N : ℝ) - (x : ℝ)) * (krawPoly N n φ).coeff x =
              (n : ℝ) * Real.sin φ * (krawPoly (N - 1) (n - 1) φ).coeff x +
                ((N - n : ℕ) : ℝ) * Real.cos φ * (krawPoly (N - 1) n φ).coeff x := by
            have hp := congrArg (fun p => p.coeff x) hde.2
            simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul_ite, coeff_derivative] at hp
            by_cases hx0 : x = 0
            · rw [hx0] at hp ⊢; simpa using hp
            · have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx0
              rw [ite_of_pos hx1, Nat.sub_add_cancel hx1] at hp
              have hcast : ((x - 1 : ℕ) : ℝ) + 1 = (x : ℝ) := by
                rw [Nat.cast_sub hx1]; push_cast; ring
              rw [hcast] at hp; linarith
          linear_combination F * ((x.factorial : ℝ) / (n.factorial : ℝ)) * hpe
        · simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
            smul_eq_mul, h02R, h12R, h12L]
          have hp := congrArg (fun p => p.coeff x) hde.1
          simp only [coeff_sub, coeff_C_mul, coeff_derivative] at hp; push_cast at hp ⊢
          linear_combination -F * ((x.factorial : ℝ) / (n.factorial : ℝ)) * hp
      · have hzero : ∀ (i : Fin 3), (i = 0 ∨ i = 1) →
            (rhoMat w φ * gtMat w i 2) Λ' Λ = 0 ∧ (gtMat w i 2 * rhoMat w φ) Λ' Λ = 0 := by
          intro i hi; constructor
          · rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun a _ => ?_
            by_cases hρ : Λ'.k21 = a.k21 ∧ Λ'.k22 = a.k22
            · rcases hi with rfl | rfl <;>
              · rw [gtMat_def]; dsimp only; split_ifs with c1 c2
                · exact absurd ⟨hρ.1.trans c1.1, hρ.2.trans c1.2.1⟩ h1
                · exact absurd ⟨hρ.1.trans c2.1, hρ.2.trans c2.2.1⟩ h2
                · simp
            · rw [rhoMat_eq_krawPoly_coeff, ite_of_neg hρ, zero_mul]
          · rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun a _ => ?_
            by_cases hρ : a.k21 = Λ.k21 ∧ a.k22 = Λ.k22
            · rcases hi with rfl | rfl <;>
              · rw [gtMat_def]; dsimp only; split_ifs with c1 c2
                · exact absurd ⟨c1.1.trans (by rw [hρ.1]), c1.2.1.trans hρ.2⟩ h1
                · exact absurd ⟨c2.1.trans hρ.1, c2.2.1.trans (by rw [hρ.2])⟩ h2
                · simp
            · rw [rhoMat_eq_krawPoly_coeff, ite_of_neg hρ, mul_zero]
        have hz0 := hzero 0 (Or.inl rfl); have hz1 := hzero 1 (Or.inr rfl)
        simp [Matrix.mul_sub, Matrix.mul_add, hz0.1, hz0.2, hz1.1, hz1.2]
  have hp := psiGtMat_rotZ_all w φ
  exact ⟨by rw [hp.2.2.2.2.1]; ext Λ' Λ; exact (haux Λ' Λ).1,
    by rw [hp.2.2.2.2.2.1]; ext Λ' Λ; exact (haux Λ' Λ).2⟩

private lemma gtNormSq_mul_gtMat_02_12 (w : Sl3Weight) (Λ Λ' : Sl3GTPattern w) :
    gtNormSq w Λ * gtMat w 0 2 Λ Λ' = gtNormSq w Λ' * gtMat w 2 0 Λ' Λ ∧
    gtNormSq w Λ * gtMat w 1 2 Λ Λ' = gtNormSq w Λ' * gtMat w 2 1 Λ' Λ := by
  have hc := gt_coords Λ; have hc' := gt_coords Λ'
  have hfact : ∀ m : ℕ, ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) :=
    fun m => by rw [Nat.factorial_succ]; push_cast; ring
  constructor
  · rw [gtMat_def, gtMat_def]; dsimp only
    by_cases c1 : Λ.k21 = Λ'.k21 + 1 ∧ Λ.k22 = Λ'.k22 ∧ Λ.k11 = Λ'.k11 + 1
    · rw [ite_of_pos c1, ite_of_pos ⟨c1.1.symm, c1.2.1.symm, c1.2.2.symm⟩,
        hc'.2.2.1, hc'.2.2.2.1, hc'.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.1, gtNormSq_def,
        gtNormSq_def,
        show Λ.d21_11 = Λ'.d21_11 by
          simp only [d21_11_eq, d21_22_eq, c1.1, c1.2.1, c1.2.2]; omega,
        show Λ'.d31_21 = Λ.d31_21 + 1 by
          have := Λ.hk21; simp only [d31_21_eq, c1.1] at this ⊢; omega,
        show Λ.d32_22 = Λ'.d32_22 by simp [d32_22_eq, c1.2.1], c1.1, c1.2.1, c1.2.2,
        hfact Λ.d31_21, hfact Λ'.k21, show Λ'.k21 + 1 + w.b + 1 = (Λ'.k21 + w.b + 1) + 1 by omega,
        hfact (Λ'.k21 + w.b + 1), hfact Λ'.k11]
      field_simp [show ((Λ.d21_22 + 1 : ℕ) : ℝ) ≠ 0 by positivity,
        show ((Λ'.d21_22 + 1 : ℕ) : ℝ) ≠ 0 by positivity,
        show ((Λ'.k11 + 1 : ℕ) : ℝ) ≠ 0 by positivity,
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
    · by_cases c2 : Λ.k21 = Λ'.k21 ∧ Λ.k22 = Λ'.k22 + 1 ∧ Λ.k11 = Λ'.k11
      · rw [ite_of_neg c1, ite_of_pos c2, ite_of_neg (by omega),
          ite_of_pos ⟨c2.1.symm, c2.2.1.symm, c2.2.2.symm⟩, hc'.2.1, hc'.2.2.2.2.1, hc'.1,
          hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2, hc.1, gtNormSq_def, gtNormSq_def,
          show Λ'.d21_11 = Λ.d21_11 + 1 by
            have := Λ.hk11; have := Λ.hk22
            simp only [d21_11_eq, d21_22_eq, c2.1, c2.2.1, c2.2.2] at this ⊢
            omega,
          show Λ.d31_21 = Λ'.d31_21 by simp [d31_21_eq, c2.1],
          show Λ'.d32_22 = Λ.d32_22 + 1 by
            have := Λ.hk22; simp only [d32_22_eq, c2.2.1] at this ⊢; omega,
          c2.1, c2.2.1, c2.2.2, hfact Λ.d21_11,
          show w.a + (Λ.d32_22 + 1) + 1 = (w.a + Λ.d32_22 + 1) + 1 by omega,
          hfact (w.a + Λ.d32_22 + 1), hfact Λ'.k22, hfact Λ.d32_22]
        field_simp [show ((Λ.d21_22 + 1 : ℕ) : ℝ) ≠ 0 by positivity,
          show ((Λ'.d21_22 + 1 : ℕ) : ℝ) ≠ 0 by positivity,
          show ((Λ.d32_22 + 1 : ℕ) : ℝ) ≠ 0 by positivity,
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
      · rw [ite_of_neg c1, ite_of_neg c2, ite_of_neg fun h => c1 ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩,
          ite_of_neg fun h => c2 ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩, mul_zero, mul_zero]
  · rw [gtMat_def, gtMat_def]; dsimp only
    by_cases c1 : Λ.k21 = Λ'.k21 + 1 ∧ Λ.k22 = Λ'.k22 ∧ Λ.k11 = Λ'.k11
    · rw [ite_of_pos c1, ite_of_pos ⟨c1.1.symm, c1.2.1.symm, c1.2.2.symm⟩,
        hc'.2.2.2.1, hc'.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.1, hc.1, gtNormSq_def,
        gtNormSq_def,
        show Λ.d21_11 = Λ'.d21_11 + 1 by
          have := Λ'.hk11
          simp only [d21_11_eq, d21_22_eq, c1.1, c1.2.1, c1.2.2] at this ⊢
          omega,
        show Λ'.d31_21 = Λ.d31_21 + 1 by
          have := Λ.hk21; simp only [d31_21_eq, c1.1] at this ⊢; omega,
        show Λ.d32_22 = Λ'.d32_22 by simp [d32_22_eq, c1.2.1], c1.1, c1.2.1, c1.2.2,
        hfact Λ'.d21_11, hfact Λ.d31_21, hfact Λ'.k21,
        show Λ'.k21 + 1 + w.b + 1 = (Λ'.k21 + w.b + 1) + 1 by omega, hfact (Λ'.k21 + w.b + 1)]
      field_simp [show ((Λ.d21_22 + 1 : ℕ) : ℝ) ≠ 0 by positivity,
        show ((Λ'.d21_22 + 1 : ℕ) : ℝ) ≠ 0 by positivity,
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
    · by_cases c2 : Λ.k21 = Λ'.k21 ∧ Λ.k22 = Λ'.k22 + 1 ∧ Λ.k11 + 1 = Λ'.k11
      · rw [ite_of_neg c1, ite_of_pos c2, ite_of_neg (by omega),
          ite_of_pos ⟨c2.1.symm, c2.2.1.symm, c2.2.2.symm⟩, hc'.2.2.2.2.1, hc'.1, hc.2.2.1,
          hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2, hc.1, gtNormSq_def, gtNormSq_def,
          show Λ.d21_11 = Λ'.d21_11 by
            have := Λ.hk22
            simp only [d21_11_eq, d21_22_eq, c2.1, c2.2.1, ← c2.2.2] at this ⊢
            omega,
          show Λ.d31_21 = Λ'.d31_21 by simp [d31_21_eq, c2.1],
          show Λ'.d32_22 = Λ.d32_22 + 1 by
            have := Λ.hk22; simp only [d32_22_eq, c2.2.1] at this ⊢; omega,
          c2.1, c2.2.1, ← c2.2.2, show w.a + (Λ.d32_22 + 1) + 1 = (w.a + Λ.d32_22 + 1) + 1 by omega,
          hfact (w.a + Λ.d32_22 + 1), hfact Λ'.k22, hfact Λ.k11, hfact Λ.d32_22]
        field_simp [show ((Λ.d21_22 + 1 : ℕ) : ℝ) ≠ 0 by positivity,
          show ((Λ'.d21_22 + 1 : ℕ) : ℝ) ≠ 0 by positivity,
          show ((Λ.k11 + 1 : ℕ) : ℝ) ≠ 0 by positivity,
          show ((Λ.d32_22 + 1 : ℕ) : ℝ) ≠ 0 by positivity,
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
      · rw [ite_of_neg c1, ite_of_neg c2, ite_of_neg fun h => c1 ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩,
          ite_of_neg fun h => c2 ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩, mul_zero, mul_zero]

private lemma gtMat_20_21_intertwine (w : Sl3Weight) (φ : ℝ) :
    rhoMat w φ * psiGtMat w (rotZ φ) 2 0 = gtMat w 2 0 * rhoMat w φ ∧
    rhoMat w φ * psiGtMat w (rotZ φ) 2 1 = gtMat w 2 1 * rhoMat w φ := by
  have hadj : ∀ {P P' Q Q' R R' S S' : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ},
      (∀ a b, gtNormSq w a * P a b = gtNormSq w b * P' b a) →
      (∀ a b, gtNormSq w a * Q a b = gtNormSq w b * Q' b a) →
      (∀ a b, gtNormSq w a * R a b = gtNormSq w b * R' b a) →
      (∀ a b, gtNormSq w a * S a b = gtNormSq w b * S' b a) →
      P * Q = R * S → Q' * P' = S' * R' := by
    intro P P' Q Q' R R' S S' hP hQ hR hS heq
    ext Λ' Λ; apply mul_left_cancel₀ (gtNormSq_pos w Λ').ne'
    have hmul : ∀ (A A' B B' : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ),
        (∀ a b, gtNormSq w a * A a b = gtNormSq w b * A' b a) →
        (∀ a b, gtNormSq w a * B a b = gtNormSq w b * B' b a) →
        gtNormSq w Λ' * (B' * A') Λ' Λ = gtNormSq w Λ * (A * B) Λ Λ' := fun A A' B B' hA hB => by
      simp only [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      calc _ = (gtNormSq w Λ' * B' Λ' a) * A' a Λ := by ring
        _ = (gtNormSq w a * A' a Λ) * B a Λ' := by rw [← hB]; ring
        _ = _ := by rw [← hA]; ring
    rw [hmul P P' Q Q' hP hQ, hmul R R' S S' hR hS, heq]
  have hneg := gtMat_02_12_intertwine w (-φ)
  have hpn := psiGtMat_rotZ_all w (-φ)
  have hρ : ∀ a b, gtNormSq w a * rhoMat w (-φ) a b = gtNormSq w b * rhoMat w φ b a := fun a b => by
    simpa [neg_neg] using gtNormSq_mul_rhoMat_eq w (-φ) a b
  have hA := hneg.1
  rw [hpn.2.2.2.2.1, Real.cos_neg, Real.sin_neg, neg_smul, sub_neg_eq_add] at hA
  have h1 : (Real.cos φ • gtMat w 2 0 + Real.sin φ • gtMat w 2 1) * rhoMat w φ =
      rhoMat w φ * gtMat w 2 0 :=
    hadj (Q := Real.cos φ • gtMat w 0 2 + Real.sin φ • gtMat w 1 2)
      (Q' := Real.cos φ • gtMat w 2 0 + Real.sin φ • gtMat w 2 1) hρ
      (fun a b => by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination Real.cos φ * (gtNormSq_mul_gtMat_02_12 w a b).1 +
          Real.sin φ * (gtNormSq_mul_gtMat_02_12 w a b).2)
      (fun a b => (gtNormSq_mul_gtMat_02_12 w a b).1) hρ hA
  have hB := hneg.2
  rw [hpn.2.2.2.2.2.1, Real.cos_neg, Real.sin_neg] at hB
  have h2 : (-Real.sin φ • gtMat w 2 0 + Real.cos φ • gtMat w 2 1) * rhoMat w φ =
      rhoMat w φ * gtMat w 2 1 :=
    hadj (Q := (-Real.sin φ) • gtMat w 0 2 + Real.cos φ • gtMat w 1 2)
      (Q' := (-Real.sin φ) • gtMat w 2 0 + Real.cos φ • gtMat w 2 1) hρ
      (fun a b => by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination -Real.sin φ * (gtNormSq_mul_gtMat_02_12 w a b).1 +
          Real.cos φ * (gtNormSq_mul_gtMat_02_12 w a b).2)
      (fun a b => (gtNormSq_mul_gtMat_02_12 w a b).2) hρ hB
  have hp := psiGtMat_rotZ_all w φ
  constructor
  · rw [hp.2.2.2.2.2.2.1]; ext Λ' Λ
    have e1 := congrArg (fun M => M Λ' Λ) h1; have e2 := congrArg (fun M => M Λ' Λ) h2
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 ⊢
    linear_combination Real.sin φ * e2 - Real.cos φ * e1 +
      (gtMat w 2 0 * rhoMat w φ) Λ' Λ * Real.cos_sq_add_sin_sq φ
  · rw [hp.2.2.2.2.2.2.2.1]; ext Λ' Λ
    have e1 := congrArg (fun M => M Λ' Λ) h1; have e2 := congrArg (fun M => M Λ' Λ) h2
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul] at e1 e2 ⊢
    linear_combination -Real.sin φ * e1 - Real.cos φ * e2 +
      (gtMat w 2 1 * rhoMat w φ) Λ' Λ * Real.cos_sq_add_sin_sq φ

/-- Full `sl₃` change-of-basis intertwining for `R^z_φ` (eq. `eq:fond1`). -/
theorem rhoMat_isChangeOfBasis (w : Sl3Weight) (φ : ℝ) :
    IsChangeOfBasis w (rotZ φ) (rhoMat w φ) := by
  rw [isChangeOfBasis_iff]
  have hsl2 := rhoMat_intertwine_sl2 w φ
  have h02 := gtMat_02_12_intertwine w φ; have h20 := gtMat_20_21_intertwine w φ
  intro i j; fin_cases i <;> fin_cases j
  · exact hsl2.1
  · exact hsl2.2.2.1
  · exact h02.1
  · exact hsl2.2.2.2
  · exact hsl2.2.1
  · exact h02.2
  · exact h20.1
  · exact h20.2
  · change rhoMat w φ * psiGtMat w (rotZ φ) 2 2 = gtMat w 2 2 * rhoMat w φ
    rw [(psiGtMat_rotZ_all w φ).2.2.2.2.2.2.2.2]; ext Λ' Λ
    rw [(gtMat_diag_mul w φ 2 Λ' Λ).2, (gtMat_diag_mul w φ 2 Λ' Λ).1]
    by_cases h : Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22
    · rw [show gtMat w 2 2 Λ' Λ' = gtMat w 2 2 Λ Λ by
        simp [gtMat_def, Sl3GTPattern.l21_def, Sl3GTPattern.l22_def, h.1, h.2], mul_comm]
    · rw [rhoMat_eq_krawPoly_coeff, ite_of_neg h]; ring

end
end

end Papers.arxiv_2308_12809
