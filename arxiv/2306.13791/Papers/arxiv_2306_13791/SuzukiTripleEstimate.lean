/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenhua Wang, "Suzuki Type Estimates for
   Exponentiated Sums and Generalized Lie-Trotter Formulas in Banach Algebras", arXiv:2306.13791
   (v4), https://arxiv.org/abs/2306.13791. Original paper copyright (c) 2023 Zhenhua Wang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13791.JordanProduct
public import PaperLib.Analysis.JordanBanach.Subalgebras

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Suzuki-Type Error Estimates via Jordan Triple Products and Jordan–Banach Subalgebras

Proves the $O(1/n^2)$ Suzuki-type error bound in a unital Banach algebra $\mathcal{A}$ comparing
$\exp(\sum_{j=1}^{2p+1} A_j)$ with $h_n(\{A_j\})$ via `nestedJordanTripleExpSeries`, deduces
Suzuki's symmetrized product estimate and generalized Lie–Trotter formulas, and transfers both
estimates to closed unital Jordan subalgebras, witnessed on the Pauli JB-algebra. All declarations
hold under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2306_13791.nestedJordanTripleExpSeries`,
  `Papers.arxiv_2306_13791.norm_nestedJordanTripleIter_exp_sub_one_le`,
  `Papers.arxiv_2306_13791.tsuzuki_triple_estimate`
* `Papers.arxiv_2306_13791.suzukiSymmetrizedApprox`,
  `Papers.arxiv_2306_13791.suzuki_symmetrized_estimate`
* `Papers.arxiv_2306_13791.tendsto_suzukiTripleApprox`,
  `Papers.arxiv_2306_13791.tendsto_suzukiSymmetrizedApprox`
* `Papers.arxiv_2306_13791.tsuzuki_jordan_estimate_closedJordanSubalgebra`,
  `Papers.arxiv_2306_13791.tsuzuki_triple_estimate_closedJordanSubalgebra`,
  `Papers.arxiv_2306_13791.pauli_suzuki_witness`

## Source correspondence
* `arXiv:2306.13791v4`, Section 3:
  - Theorem 3.1 — `nestedJordanTripleExpSeries`, `hasSum_nestedJordanTripleExpSeries`,
    `norm_nestedJordanTripleIter_exp_sub_one_le`,
    `norm_nestedJordanTripleIter_exp_sub_quadratic_le`, `tsuzuki_triple_estimate`
  - Remark 3.2 — `symmetrizedTripleFamily`, `suzukiSymmetrizedIter`, `suzukiSymmetrizedApprox`,
    `suzuki_symmetrized_estimate`
  - Corollary 3.3 — `tendsto_suzukiTripleApprox`, `tendsto_suzukiSymmetrizedApprox`
* Extensions beyond `arXiv:2306.13791v4` (closed unital Jordan subalgebra transfer and
  non-associative Pauli JB-algebra witness, motivated by Section 1):
  `exp_mem_closedJordanSubalgebra`, `suzukiJordanApprox_mem_closedJordanSubalgebra`,
  `suzukiTripleApprox_mem_closedJordanSubalgebra`,
  `tsuzuki_jordan_estimate_closedJordanSubalgebra`,
  `tsuzuki_triple_estimate_closedJordanSubalgebra`, `pauli_suzuki_witness`.
-/

public section
noncomputable section
open PaperLib (NormSymAlg)
namespace Papers.arxiv_2306_13791
open scoped Nat

section TripleTaylorSeries
private theorem sum_fin_two_mul_zero {M : Type*} [AddCommMonoid M] (g : Fin (2 * 0 + 1) → M) :
    ∑ j, g j = g 0 := Fin.sum_univ_one g
private theorem sum_fin_two_mul_succ {M : Type*} [AddCommMonoid M] {p : ℕ}
    (g : Fin (2 * (p + 1) + 1) → M) : ∑ j : Fin (2 * (p + 1) + 1), g j =
      (∑ j : Fin (2 * p + 1), g ⟨j.1, by omega⟩) + g ⟨2 * p + 1, by omega⟩ +
        g ⟨2 * p + 2, by omega⟩ := by
  change ∑ j : Fin ((2 * p + 1) + 1 + 1), g j = _
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl
private def assocCauchy {𝔸 : Type*} [NonUnitalNonAssocSemiring 𝔸] (f g : ℕ → 𝔸) (d : ℕ) : 𝔸 :=
  ∑ ij ∈ Finset.antidiagonal d, f ij.1 * g ij.2
private theorem assocCauchy_eq_sum_range {𝔸 : Type*} [NonUnitalNonAssocSemiring 𝔸]
    (f g : ℕ → 𝔸) (d : ℕ) : assocCauchy f g d = ∑ k ∈ Finset.range (d + 1), f k * g (d - k) :=
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l ↦ f k * g l) d
private theorem assocCauchy_zero {𝔸 : Type*} [NonUnitalNonAssocSemiring 𝔸] (f g : ℕ → 𝔸) :
    assocCauchy f g 0 = f 0 * g 0 := by rw [assocCauchy_eq_sum_range, Finset.sum_range_one]
private theorem assocCauchy_one {𝔸 : Type*} [NonUnitalNonAssocSemiring 𝔸] (f g : ℕ → 𝔸) :
    assocCauchy f g 1 = f 0 * g 1 + f 1 * g 0 := by
  rw [assocCauchy_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one]
private theorem assocCauchy_two {𝔸 : Type*} [NonUnitalNonAssocSemiring 𝔸] (f g : ℕ → 𝔸) :
    assocCauchy f g 2 = f 0 * g 2 + f 1 * g 1 + f 2 * g 0 := by
  rw [assocCauchy_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
private theorem sum_antidiagonal_triple_swap {M : Type*} [AddCommMonoid M]
    (F : ℕ → ℕ → ℕ → M) (d : ℕ) :
    (∑ ab ∈ Finset.antidiagonal d, ∑ bc ∈ Finset.antidiagonal ab.2, F ab.1 bc.1 bc.2) =
      ∑ cb ∈ Finset.antidiagonal d, ∑ ba ∈ Finset.antidiagonal cb.2, F ba.2 ba.1 cb.1 := by
  have hmem : ∀ a s b c, ⟨(a, s), (b, c)⟩ ∈
      (Finset.antidiagonal d).sigma (fun x ↦ Finset.antidiagonal x.2) ↔ a + s = d ∧ b + c = s :=
    fun _ _ _ _ ↦ by
      rw [Finset.mem_sigma]; dsimp only; rw [Finset.mem_antidiagonal, Finset.mem_antidiagonal]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨(x.2.2, x.2.1 + x.1.1), (x.2.1, x.1.1)⟩)
    (fun ⟨⟨a, s⟩, ⟨b, c⟩⟩ hx ↦ by rw [hmem] at hx; exact (hmem c (b + a) b a).mpr (by omega))
    (fun ⟨⟨a1, s1⟩, ⟨b1, c1⟩⟩ hx ⟨⟨a2, s2⟩, ⟨b2, c2⟩⟩ hy hxy ↦ ?_)
    (fun ⟨⟨c, s⟩, ⟨b, a⟩⟩ hy ↦ ?_) (fun _ _ ↦ rfl)
  · rw [hmem] at hx hy; simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at hxy ⊢; omega
  · rw [hmem] at hy; exact ⟨⟨(a, b + c), (b, c)⟩, (hmem ..).mpr (by omega),
      by congr 1; exact Prod.ext rfl hy.2⟩

section RingSeries
variable (𝕜 : Type*) {𝔸 : Type*} [RCLike 𝕜] [Ring 𝔸] [Module 𝕜 𝔸]
/-- Homogeneous degree-`d` Taylor term of `nestedJordanTripleIter 𝕜 (fun j ↦ exp (X j))`. -/
def nestedJordanTripleExpSeries : {p : ℕ} → (Fin (2 * p + 1) → 𝔸) → ℕ → 𝔸
  | 0, X, d => (Nat.factorial d : 𝕜)⁻¹ • (X 0) ^ d
  | p + 1, X, d => ∑ ab ∈ Finset.antidiagonal d, ∑ bc ∈ Finset.antidiagonal ab.2,
      jordanTripleProd 𝕜 ((Nat.factorial ab.1 : 𝕜)⁻¹ • (X ⟨2 * p + 1, by omega⟩) ^ ab.1)
        (nestedJordanTripleExpSeries (fun j : Fin (2 * p + 1) ↦ X ⟨j.1, by omega⟩) bc.1)
        ((Nat.factorial bc.2 : 𝕜)⁻¹ • (X ⟨2 * p + 2, by omega⟩) ^ bc.2)
/-- Base case `p = 0` of `nestedJordanTripleExpSeries`. -/
@[simp] theorem nestedJordanTripleExpSeries_zero_p (X : Fin (2 * 0 + 1) → 𝔸) (d : ℕ) :
    nestedJordanTripleExpSeries 𝕜 X d = (Nat.factorial d : 𝕜)⁻¹ • (X 0) ^ d := by rfl
/-- Inductive step `p + 1` of `nestedJordanTripleExpSeries`. -/
theorem nestedJordanTripleExpSeries_succ_p {p : ℕ} (X : Fin (2 * (p + 1) + 1) → 𝔸) (d : ℕ) :
    nestedJordanTripleExpSeries 𝕜 X d = ∑ ab ∈ Finset.antidiagonal d,
      ∑ bc ∈ Finset.antidiagonal ab.2,
        jordanTripleProd 𝕜 ((Nat.factorial ab.1 : 𝕜)⁻¹ • (X ⟨2 * p + 1, by omega⟩) ^ ab.1)
          (nestedJordanTripleExpSeries 𝕜 (fun j : Fin (2 * p + 1) ↦ X ⟨j.1, by omega⟩) bc.1)
          ((Nat.factorial bc.2 : 𝕜)⁻¹ • (X ⟨2 * p + 2, by omega⟩) ^ bc.2) := by rfl
private theorem nestedJordanTripleExpSeries_succ_eq_assoc [IsScalarTower 𝕜 𝔸 𝔸]
    [SMulCommClass 𝕜 𝔸 𝔸] {p : ℕ} (X : Fin (2 * (p + 1) + 1) → 𝔸) (d : ℕ) :
    nestedJordanTripleExpSeries 𝕜 X d = (2 : 𝕜)⁻¹ •
      (assocCauchy (fun a ↦ (a ! : 𝕜)⁻¹ • (X ⟨2 * p + 1, by omega⟩) ^ a)
        (assocCauchy (nestedJordanTripleExpSeries 𝕜 (fun j : Fin (2 * p + 1) ↦ X ⟨j.1, by omega⟩))
          (fun c ↦ (c ! : 𝕜)⁻¹ • (X ⟨2 * p + 2, by omega⟩) ^ c)) d +
      assocCauchy (fun c ↦ (c ! : 𝕜)⁻¹ • (X ⟨2 * p + 2, by omega⟩) ^ c)
        (assocCauchy (nestedJordanTripleExpSeries 𝕜 (fun j : Fin (2 * p + 1) ↦ X ⟨j.1, by omega⟩))
          (fun a ↦ (a ! : 𝕜)⁻¹ • (X ⟨2 * p + 1, by omega⟩) ^ a)) d) := by
  set f : ℕ → 𝔸 := fun a ↦ (a ! : 𝕜)⁻¹ • (X ⟨2 * p + 1, by omega⟩) ^ a
  set g : ℕ → 𝔸 := nestedJordanTripleExpSeries 𝕜 (fun j : Fin (2 * p + 1) ↦ X ⟨j.1, by omega⟩)
  set h : ℕ → 𝔸 := fun c ↦ (c ! : 𝕜)⁻¹ • (X ⟨2 * p + 2, by omega⟩) ^ c
  rw [nestedJordanTripleExpSeries_succ_p]
  simp_rw [jordanTripleProd_eq_assoc 𝕜, ← Finset.smul_sum, Finset.sum_add_distrib]; congr 1
  have h1 : (∑ x ∈ Finset.antidiagonal d, ∑ y ∈ Finset.antidiagonal x.2, f x.1 * g y.1 * h y.2) =
      assocCauchy f (assocCauchy g h) d := by simp only [assocCauchy, Finset.mul_sum, mul_assoc]
  have h2 : (∑ x ∈ Finset.antidiagonal d, ∑ y ∈ Finset.antidiagonal x.2, h y.2 * g y.1 * f x.1) =
      assocCauchy h (assocCauchy g f) d := by
    rw [sum_antidiagonal_triple_swap (fun a b c ↦ h c * g b * f a) d]
    simp only [assocCauchy, Finset.mul_sum, mul_assoc]
  exact congrArg₂ (· + ·) h1 h2
/-- Degree-`0` term of `nestedJordanTripleExpSeries` equals `1`. -/
@[simp] theorem nestedJordanTripleExpSeries_zero [IsScalarTower 𝕜 𝔸 𝔸] [SMulCommClass 𝕜 𝔸 𝔸]
    {p : ℕ} (X : Fin (2 * p + 1) → 𝔸) : nestedJordanTripleExpSeries 𝕜 X 0 = 1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [nestedJordanTripleExpSeries_succ_eq_assoc, assocCauchy_zero, assocCauchy_zero,
      assocCauchy_zero, assocCauchy_zero, ih]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, one_mul,
      ← two_smul 𝕜 (1 : 𝔸), smul_smul, inv_mul_cancel₀ (by norm_num : (2 : 𝕜) ≠ 0)]
/-- Degree-`1` term of `nestedJordanTripleExpSeries` equals `∑ j, X j`. -/
theorem nestedJordanTripleExpSeries_one [IsScalarTower 𝕜 𝔸 𝔸] [SMulCommClass 𝕜 𝔸 𝔸] {p : ℕ}
    (X : Fin (2 * p + 1) → 𝔸) : nestedJordanTripleExpSeries 𝕜 X 1 = ∑ j, X j := by
  induction p with
  | zero => rw [nestedJordanTripleExpSeries_zero_p, sum_fin_two_mul_zero]; simp
  | succ p ih =>
    rw [nestedJordanTripleExpSeries_succ_eq_assoc, assocCauchy_one, assocCauchy_one,
      assocCauchy_one, assocCauchy_one, assocCauchy_zero, assocCauchy_zero,
      nestedJordanTripleExpSeries_zero, ih, sum_fin_two_mul_succ]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one,
      one_smul, one_mul, mul_one]; set s : 𝔸 := ∑ j : Fin (2 * p + 1), X ⟨j.1, by omega⟩
    have hsum : (X ⟨2 * p + 2, by omega⟩ + s + X ⟨2 * p + 1, by omega⟩) +
        (X ⟨2 * p + 1, by omega⟩ + s + X ⟨2 * p + 2, by omega⟩) =
        (2 : 𝕜) • (s + X ⟨2 * p + 1, by omega⟩ + X ⟨2 * p + 2, by omega⟩) := by rw [two_smul]; abel
    rw [hsum, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : 𝕜) ≠ 0), one_smul]
/-- Degree-`2` term of `nestedJordanTripleExpSeries` equals `(2 : 𝕜)⁻¹ • (∑ j, X j) ^ 2`. -/
theorem nestedJordanTripleExpSeries_two [IsScalarTower 𝕜 𝔸 𝔸] [SMulCommClass 𝕜 𝔸 𝔸] {p : ℕ}
    (X : Fin (2 * p + 1) → 𝔸) : nestedJordanTripleExpSeries 𝕜 X 2 = (2 : 𝕜)⁻¹ • (∑ j, X j) ^ 2 := by
  induction p with
  | zero => rw [nestedJordanTripleExpSeries_zero_p, sum_fin_two_mul_zero]; simp
  | succ p ih =>
    rw [nestedJordanTripleExpSeries_succ_eq_assoc, assocCauchy_two, assocCauchy_two,
      assocCauchy_two, assocCauchy_two, assocCauchy_one, assocCauchy_one, assocCauchy_zero,
      assocCauchy_zero, nestedJordanTripleExpSeries_zero, nestedJordanTripleExpSeries_one, ih,
      sum_fin_two_mul_succ]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
      Nat.cast_ofNat, inv_one, pow_zero, pow_one, one_smul, one_mul, mul_one]
    set s : 𝔸 := ∑ j : Fin (2 * p + 1), X ⟨j.1, by omega⟩
    set u : 𝔸 := X ⟨2 * p + 1, by omega⟩; set w : 𝔸 := X ⟨2 * p + 2, by omega⟩; set c : 𝕜 := 2⁻¹
    have h2 : ∀ z : 𝔸, c • z + c • z = z := fun z ↦ by
      rw [← two_smul 𝕜 (c • z), smul_smul, mul_inv_cancel₀ (by norm_num : (2 : 𝕜) ≠ 0), one_smul]
    have hp : (c • w ^ 2 + s * w + c • s ^ 2 + u * (w + s) + c • u ^ 2) +
        (c • u ^ 2 + s * u + c • s ^ 2 + w * (u + s) + c • w ^ 2) =
        (c • u ^ 2 + c • u ^ 2) + (c • s ^ 2 + c • s ^ 2) + (c • w ^ 2 + c • w ^ 2) +
        (s * w + s * u + u * (w + s) + w * (u + s)) := by abel
    congr 1; rw [hp, h2, h2, h2]; simp only [sq, add_mul, mul_add]; abel
end RingSeries

private theorem norm_assocCauchy_le_of_zero_eq_one {𝔸 : Type*} [NormedRing 𝔸]
    {f g : ℕ → 𝔸} {α β : ℕ → ℝ} (hf0 : f 0 = 1) (hg0 : g 0 = 1) (hα0 : α 0 = 1) (hβ0 : β 0 = 1)
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ α n) (hg : ∀ n, 0 < n → ‖g n‖ ≤ β n) {d : ℕ} (hd : 0 < d) :
    ‖assocCauchy f g d‖ ≤ JordanBanach.cauchyMul α β d := by
  rw [assocCauchy, JordanBanach.cauchyMul_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij hij ↦ ?_)
  have hsum : ij.1 + ij.2 = d := Finset.mem_antidiagonal.mp hij
  rcases Nat.eq_zero_or_pos ij.1 with hi0 | hi_pos
  · rw [hi0, hf0, one_mul, hα0, one_mul]; exact hg ij.2 (by omega)
  · rcases Nat.eq_zero_or_pos ij.2 with hj0 | hj_pos
    · rw [hj0, hg0, mul_one, hβ0, mul_one]; exact hf ij.1 hi_pos
    · exact (norm_mul_le _ _).trans (mul_le_mul (hf ij.1 hi_pos) (hg ij.2 hj_pos)
        (norm_nonneg _) (le_trans (norm_nonneg _) (hf ij.1 hi_pos)))
private theorem norm_exp_series_term_le_of_pos (𝕜 : Type*) {𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸]
    [NormedSpace 𝕜 𝔸] (x : 𝔸) {d : ℕ} (hd : 0 < d) :
    ‖(Nat.factorial d : 𝕜)⁻¹ • x ^ d‖ ≤ ‖x‖ ^ d / (Nat.factorial d : ℝ) := by
  rw [norm_smul, norm_inv, RCLike.norm_natCast, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (norm_pow_le' x hd) (Nat.cast_nonneg _)

section NormedSeries
variable (𝕜 : Type*) {𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]
private theorem norm_nestedJordanTripleExpSeries_le_of_pos {p : ℕ} (X : Fin (2 * p + 1) → 𝔸)
    {d : ℕ} (hd : 0 < d) :
    ‖nestedJordanTripleExpSeries 𝕜 X d‖ ≤ (∑ j, ‖X j‖) ^ d / (Nat.factorial d : ℝ) := by
  induction p generalizing d with
  | zero =>
    rw [nestedJordanTripleExpSeries_zero_p, sum_fin_two_mul_zero]
    exact norm_exp_series_term_le_of_pos 𝕜 (X 0) hd
  | succ p ih =>
    rw [nestedJordanTripleExpSeries_succ_eq_assoc, norm_smul, norm_inv, RCLike.norm_ofNat,
      sum_fin_two_mul_succ]
    set g : ℕ → 𝔸 := nestedJordanTripleExpSeries 𝕜 (fun j : Fin (2 * p + 1) ↦ X ⟨j.1, by omega⟩)
    set s : ℝ := ∑ j : Fin (2 * p + 1), ‖X ⟨j.1, by omega⟩‖
    have hg0 : g 0 = 1 := nestedJordanTripleExpSeries_zero 𝕜 _
    have hstep : ∀ x y : 𝔸, ‖assocCauchy (fun a ↦ (a ! : 𝕜)⁻¹ • x ^ a)
        (assocCauchy g (fun c ↦ (c ! : 𝕜)⁻¹ • y ^ c)) d‖ ≤ (s + ‖x‖ + ‖y‖) ^ d / (d ! : ℝ) :=
      fun x y ↦ by
        have hgy0 : assocCauchy g (fun c ↦ (c ! : 𝕜)⁻¹ • y ^ c) 0 = 1 := by
          rw [assocCauchy_zero, hg0]; simp
        have hgy : ∀ m, 0 < m →
            ‖assocCauchy g (fun c ↦ (c ! : 𝕜)⁻¹ • y ^ c) m‖ ≤ (s + ‖y‖) ^ m / (m ! : ℝ) :=
          fun m hm ↦ (norm_assocCauchy_le_of_zero_eq_one hg0 (by simp) (by simp) (by simp)
            (fun _ hn ↦ ih _ hn) (fun _ hn ↦ norm_exp_series_term_le_of_pos 𝕜 y hn) hm).trans_eq
            (Real.cauchyMul_pow_div_factorial s ‖y‖ m)
        exact (norm_assocCauchy_le_of_zero_eq_one (by simp) hgy0 (by simp) (by simp)
          (fun _ hn ↦ norm_exp_series_term_le_of_pos 𝕜 x hn) hgy hd).trans_eq
          (by rw [Real.cauchyMul_pow_div_factorial, show ‖x‖ + (s + ‖y‖) = s + ‖x‖ + ‖y‖ by ring])
    have hb1 := hstep (X ⟨2 * p + 1, by omega⟩) (X ⟨2 * p + 2, by omega⟩)
    have hb2 := hstep (X ⟨2 * p + 2, by omega⟩) (X ⟨2 * p + 1, by omega⟩)
    rw [show s + ‖X ⟨2 * p + 2, by omega⟩‖ + ‖X ⟨2 * p + 1, by omega⟩‖ =
        s + ‖X ⟨2 * p + 1, by omega⟩‖ + ‖X ⟨2 * p + 2, by omega⟩‖ by ring] at hb2
    exact ((mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (by positivity))).trans_eq (by ring)
/-- Norm bound `‖nestedJordanTripleExpSeries 𝕜 X d‖ ≤ (∑ j, ‖X j‖) ^ d / d !` when `‖1‖ ≤ 1`. -/
theorem norm_nestedJordanTripleExpSeries_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) {p : ℕ}
    (X : Fin (2 * p + 1) → 𝔸) (d : ℕ) :
    ‖nestedJordanTripleExpSeries 𝕜 X d‖ ≤ (∑ j, ‖X j‖) ^ d / (Nat.factorial d : ℝ) := by
  cases d with
  | zero => simpa using h1
  | succ m => exact norm_nestedJordanTripleExpSeries_le_of_pos 𝕜 X m.succ_pos
private theorem summable_norm_nestedJordanTripleExpSeries {p : ℕ} (X : Fin (2 * p + 1) → 𝔸) :
    Summable fun d ↦ ‖nestedJordanTripleExpSeries 𝕜 X d‖ := by
  rw [← summable_nat_add_iff 1]; exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun d ↦ norm_nestedJordanTripleExpSeries_le_of_pos 𝕜 X d.succ_pos)
    ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (∑ j, ‖X j‖)))
private theorem summable_norm_assocCauchy {f g : ℕ → 𝔸} (hf : Summable fun n ↦ ‖f n‖)
    (hg : Summable fun n ↦ ‖g n‖) : Summable fun d ↦ ‖assocCauchy f g d‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_mul_le _ _))
    (summable_sum_mul_antidiagonal_of_summable_mul (A := ℕ) (f := fun n ↦ ‖f n‖)
      (g := fun n ↦ ‖g n‖) (hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)))

variable [CompleteSpace 𝔸]
private theorem tsum_mul_tsum_eq_tsum_assocCauchy {f g : ℕ → 𝔸} (hf : Summable fun n ↦ ‖f n‖)
    (hg : Summable fun n ↦ ‖g n‖) : (∑' n, f n) * (∑' n, g n) = ∑' d, assocCauchy f g d :=
  hf.of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.of_norm
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_mul_le _ _)
      (hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))).of_norm
private theorem tsum_nestedJordanTripleExpSeries {p : ℕ} (X : Fin (2 * p + 1) → 𝔸) :
    (∑' d : ℕ, nestedJordanTripleExpSeries 𝕜 X d) =
      nestedJordanTripleIter 𝕜 (fun j ↦ NormedSpace.exp (X j)) := by
  induction p with
  | zero => simpa only [nestedJordanTripleExpSeries_zero_p, nestedJordanTripleIter_zero] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) (X 0)).tsum_eq
  | succ p ih =>
    have hf : Summable fun d : ℕ ↦ ‖(d ! : 𝕜)⁻¹ • (X ⟨2 * p + 1, by omega⟩) ^ d‖ :=
      summable_norm_nestedJordanTripleExpSeries 𝕜 (p := 0) (fun _ ↦ X ⟨2 * p + 1, by omega⟩)
    have hg := summable_norm_nestedJordanTripleExpSeries 𝕜
      (fun j : Fin (2 * p + 1) ↦ X ⟨j.1, by omega⟩)
    have hh : Summable fun d : ℕ ↦ ‖(d ! : 𝕜)⁻¹ • (X ⟨2 * p + 2, by omega⟩) ^ d‖ :=
      summable_norm_nestedJordanTripleExpSeries 𝕜 (p := 0) (fun _ ↦ X ⟨2 * p + 2, by omega⟩)
    have hs1 := (summable_norm_assocCauchy hf (summable_norm_assocCauchy hg hh)).of_norm
    have hs2 := (summable_norm_assocCauchy hh (summable_norm_assocCauchy hg hf)).of_norm
    rw [funext (nestedJordanTripleExpSeries_succ_eq_assoc 𝕜 X), tsum_const_smul'' (2 : 𝕜)⁻¹,
      hs1.tsum_add hs2,
      ← tsum_mul_tsum_eq_tsum_assocCauchy hf (summable_norm_assocCauchy hg hh),
      ← tsum_mul_tsum_eq_tsum_assocCauchy hg hh,
      ← tsum_mul_tsum_eq_tsum_assocCauchy hh (summable_norm_assocCauchy hg hf),
      ← tsum_mul_tsum_eq_tsum_assocCauchy hg hf,
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) (X ⟨2 * p + 1, by omega⟩)).tsum_eq,
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) (X ⟨2 * p + 2, by omega⟩)).tsum_eq,
      ih, nestedJordanTripleIter_succ, jordanTripleProd_eq_assoc, mul_assoc, mul_assoc]
/-- The series `nestedJordanTripleExpSeries 𝕜 X` sums to `nestedJordanTripleIter` of `exp`. -/
theorem hasSum_nestedJordanTripleExpSeries {p : ℕ} (X : Fin (2 * p + 1) → 𝔸) :
    HasSum (nestedJordanTripleExpSeries 𝕜 X)
      (nestedJordanTripleIter 𝕜 (fun j ↦ NormedSpace.exp (X j))) := by
  rw [← tsum_nestedJordanTripleExpSeries 𝕜 X]
  exact (summable_norm_nestedJordanTripleExpSeries 𝕜 X).of_norm.hasSum
/-- Unit-norm-free deviation bound
`‖nestedJordanTripleIter 𝕜 (fun j ↦ exp (X j)) - 1‖ ≤ Real.exp (∑ j, ‖X j‖) - 1`. -/
theorem norm_nestedJordanTripleIter_exp_sub_one_le {p : ℕ} (X : Fin (2 * p + 1) → 𝔸) :
    ‖nestedJordanTripleIter 𝕜 (fun j ↦ NormedSpace.exp (X j)) - 1‖ ≤
      Real.exp (∑ j, ‖X j‖) - 1 := by
  set R : ℝ := ∑ j, ‖X j‖
  have htail := JordanBanach.norm_tsum_sub_sum_range_le_of_ge (N := 1)
    (summable_norm_nestedJordanTripleExpSeries 𝕜 X)
    (fun d hd ↦ norm_nestedJordanTripleExpSeries_le_of_pos 𝕜 X (lt_of_lt_of_le Nat.one_pos hd))
    (Real.summable_pow_div_factorial R) (fun _ _ ↦ rfl)
  have hexp : (∑' n : ℕ, R ^ n / (n ! : ℝ)) = Real.exp R := by
    simpa only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_add] using
      (Real.exp_sub_sum_range_eq_tsum R 0).symm
  rw [tsum_nestedJordanTripleExpSeries 𝕜 X, Finset.sum_range_one,
    nestedJordanTripleExpSeries_zero, hexp, Finset.sum_range_one] at htail
  simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] using htail
/-- Cubic Taylor remainder bound for `nestedJordanTripleIter 𝕜 (fun j ↦ exp (X j))`. -/
theorem norm_nestedJordanTripleIter_exp_sub_quadratic_le {p : ℕ} (X : Fin (2 * p + 1) → 𝔸) :
    ‖nestedJordanTripleIter 𝕜 (fun j ↦ NormedSpace.exp (X j)) -
        (1 + (∑ j, X j) + (2 : 𝕜)⁻¹ • (∑ j, X j) ^ 2)‖ ≤
      ((∑ j, ‖X j‖) ^ 3 / 6) * Real.exp (∑ j, ‖X j‖) := by
  set R : ℝ := ∑ j, ‖X j‖
  have htail := JordanBanach.norm_tsum_sub_sum_range_le_of_ge (N := 3)
    (summable_norm_nestedJordanTripleExpSeries 𝕜 X)
    (fun d hd ↦ norm_nestedJordanTripleExpSeries_le_of_pos 𝕜 X
      (lt_of_lt_of_le (Nat.succ_pos 2) hd)) (Real.summable_pow_div_factorial R) (fun _ _ ↦ rfl)
  have hpoly : ∑ k ∈ Finset.range 3, nestedJordanTripleExpSeries 𝕜 X k =
      1 + (∑ j, X j) + (2 : 𝕜)⁻¹ • (∑ j, X j) ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      nestedJordanTripleExpSeries_zero, nestedJordanTripleExpSeries_one,
      nestedJordanTripleExpSeries_two]
  have hexp : (∑' n : ℕ, R ^ n / (n ! : ℝ)) = Real.exp R := by
    simpa only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_add] using
      (Real.exp_sub_sum_range_eq_tsum R 0).symm
  rw [tsum_nestedJordanTripleExpSeries 𝕜 X, hpoly, hexp, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at htail
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at htail
  exact (htail.trans_eq (by ring)).trans
    (Real.exp_sub_quadratic_le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
end NormedSeries
end TripleTaylorSeries

section SuzukiTripleEstimate
variable {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [CompleteSpace 𝔸] [NormedAlgebra 𝕜 𝔸]
/-- Suzuki-type `O(1 / n ^ 2)` error estimate for `suzukiTripleApprox 𝕜 n A`. -/
theorem tsuzuki_triple_estimate {p : ℕ} (A : Fin (2 * p + 1) → 𝔸) {n : ℕ} (hn : 0 < n) :
    ‖NormedSpace.exp (∑ j, A j) - suzukiTripleApprox 𝕜 n A‖ ≤
      (1 / (3 * (n : ℝ) ^ 2)) * (∑ j, ‖A j‖) ^ 3 * Real.exp (∑ j, ‖A j‖) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnK : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set X : Fin (2 * p + 1) → 𝔸 := fun j ↦ (n : 𝕜)⁻¹ • A j; set S : ℝ := ∑ j, ‖A j‖
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hX_norm : ∑ j, ‖X j‖ = S / (n : ℝ) := by
    simp_rw [X, norm_smul, norm_inv, RCLike.norm_natCast]; rw [← Finset.mul_sum, div_eq_inv_mul]
  have hsum_le : ‖∑ j, X j‖ ≤ S / (n : ℝ) := (norm_sum_le _ _).trans_eq hX_norm
  set G : 𝔸 := NormedSpace.exp (∑ j, X j); set E : 𝔸 := 1 + (∑ j, X j) + (2 : 𝕜)⁻¹ • (∑ j, X j) ^ 2
  set H : 𝔸 := nestedJordanTripleIter 𝕜 (fun j ↦ NormedSpace.exp (X j))
  have hGn : G ^ n = NormedSpace.exp (∑ j, A j) := by
    rw [exp_pow_nat_smul 𝕜 (∑ j, X j) n, ← Finset.smul_sum, smul_smul,
      mul_inv_cancel₀ hnK, one_smul]
  set r : ℝ := Real.exp (S / (n : ℝ)) - 1
  have hr : 0 ≤ r := sub_nonneg.mpr (Real.one_le_exp (div_nonneg hS0 hnR.le))
  have hG_sub : ‖G - 1‖ ≤ r :=
    (norm_exp_sub_one_le 𝕜 (∑ j, X j)).trans (sub_le_sub_right (Real.exp_le_exp.mpr hsum_le) 1)
  have hH_sub : ‖H - 1‖ ≤ r :=
    (norm_nestedJordanTripleIter_exp_sub_one_le 𝕜 X).trans_eq (by rw [hX_norm])
  have hGE : ‖G - E‖ ≤ ((S / (n : ℝ)) ^ 3 / 6) * Real.exp (S / (n : ℝ)) := by
    have h0 := norm_nestedJordanTripleIter_exp_sub_quadratic_le 𝕜
      (p := 0) (fun _ : Fin (2 * 0 + 1) ↦ ∑ j, X j)
    rw [nestedJordanTripleIter_zero, sum_fin_two_mul_zero, sum_fin_two_mul_zero] at h0
    exact h0.trans (by gcongr)
  have hHE : ‖H - E‖ ≤ ((S / (n : ℝ)) ^ 3 / 6) * Real.exp (S / (n : ℝ)) := by
    simpa only [H, E, hX_norm] using norm_nestedJordanTripleIter_exp_sub_quadratic_le 𝕜 X
  have hGH : ‖G - H‖ ≤ ((S / (n : ℝ)) ^ 3 / 3) * Real.exp (S / (n : ℝ)) := by
    rw [show G - H = (G - E) - (H - E) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add hGE hHE).trans_eq (by ring))
  rw [← hGn, suzukiTripleApprox_def]
  calc ‖G ^ n - H ^ n‖ ≤ (n : ℝ) * ‖G - H‖ * (1 + r) ^ (n - 1) :=
        norm_pow_sub_pow_le_of_sub_one_le hr hG_sub hH_sub hn
    _ = (n : ℝ) * ‖G - H‖ * Real.exp (((n : ℝ) - 1) * (S / (n : ℝ))) := by
        rw [show 1 + r = Real.exp (S / (n : ℝ)) by simp only [r, add_sub_cancel],
          ← Real.exp_nat_mul, Nat.cast_pred hn]
    _ ≤ (n : ℝ) * (((S / (n : ℝ)) ^ 3 / 3) * Real.exp (S / (n : ℝ))) *
          Real.exp (((n : ℝ) - 1) * (S / (n : ℝ))) := by gcongr
    _ = (1 / (3 * (n : ℝ) ^ 2)) * S ^ 3 * Real.exp S := by
        rw [div_pow, mul_assoc (n : ℝ), mul_assoc (_ / 3), ← Real.exp_add,
          show S / (n : ℝ) + ((n : ℝ) - 1) * (S / (n : ℝ)) = S by field_simp [hnR.ne']; ring]
        field_simp [hnR.ne']
end SuzukiTripleEstimate

section SuzukiSymmetrized
section Family
variable (𝕜 : Type*) {𝔸 : Type*} [RCLike 𝕜] [Ring 𝔸] [Module 𝕜 𝔸]
/-- Symmetrized `(2 * p + 1)`-tuple sending `0 ↦ B 0` and `2k+1, 2k+2 ↦ 2⁻¹ • B ⟨k + 1, _⟩`. -/
def symmetrizedTripleFamily {p : ℕ} (B : Fin (p + 1) → 𝔸) : Fin (2 * p + 1) → 𝔸
  | ⟨0, _⟩ => B 0
  | ⟨m + 1, _⟩ => (2 : 𝕜)⁻¹ • B ⟨m / 2 + 1, by omega⟩
/-- Evaluation of `symmetrizedTripleFamily` at index `0`. -/
@[simp] theorem symmetrizedTripleFamily_zero {p : ℕ} (B : Fin (p + 1) → 𝔸) :
    symmetrizedTripleFamily 𝕜 B 0 = B 0 := by rfl
/-- Evaluation of `symmetrizedTripleFamily` at odd index `2 * k + 1`. -/
theorem symmetrizedTripleFamily_odd {p : ℕ} (B : Fin (p + 1) → 𝔸) (k : ℕ)
    (hk : 2 * k + 1 < 2 * p + 1) :
    symmetrizedTripleFamily 𝕜 B ⟨2 * k + 1, hk⟩ = (2 : 𝕜)⁻¹ • B ⟨k + 1, by omega⟩ := by
  change (2 : 𝕜)⁻¹ • B ⟨(2 * k) / 2 + 1, _⟩ = _; congr 2; exact Fin.ext (by dsimp only; omega)
/-- Evaluation of `symmetrizedTripleFamily` at positive even index `2 * k + 2`. -/
theorem symmetrizedTripleFamily_even {p : ℕ} (B : Fin (p + 1) → 𝔸) (k : ℕ)
    (hk : 2 * k + 2 < 2 * p + 1) :
    symmetrizedTripleFamily 𝕜 B ⟨2 * k + 2, hk⟩ = (2 : 𝕜)⁻¹ • B ⟨k + 1, by omega⟩ := by
  change (2 : 𝕜)⁻¹ • B ⟨(2 * k + 1) / 2 + 1, _⟩ = _; congr 2; exact Fin.ext (by dsimp only; omega)
private theorem symmetrizedTripleFamily_restrict {p : ℕ} (B : Fin (p + 2) → 𝔸)
    (j : Fin (2 * p + 1)) : symmetrizedTripleFamily 𝕜 B ⟨j.1, by omega⟩ =
      symmetrizedTripleFamily 𝕜 (fun i : Fin (p + 1) ↦ B i.castSucc) j := by
  rcases j with ⟨_ | m, _⟩ <;> rfl
private theorem sum_map_symmetrizedTripleFamily {M : Type*} [AddCommMonoid M] (f : 𝔸 → M)
    (hf : ∀ x, f ((2 : 𝕜)⁻¹ • x) + f ((2 : 𝕜)⁻¹ • x) = f x) {p : ℕ} (B : Fin (p + 1) → 𝔸) :
    ∑ j : Fin (2 * p + 1), f (symmetrizedTripleFamily 𝕜 B j) = ∑ i : Fin (p + 1), f (B i) := by
  induction p with
  | zero => rw [sum_fin_two_mul_zero, Fin.sum_univ_one, symmetrizedTripleFamily_zero]
  | succ p ih =>
    have hsub : (∑ j : Fin (2 * p + 1), f (symmetrizedTripleFamily 𝕜 B ⟨j.1, by omega⟩)) =
        ∑ i : Fin (p + 1), f (B i.castSucc) := by
      simp_rw [symmetrizedTripleFamily_restrict]; exact ih _
    have hlast : B ⟨p + 1, by omega⟩ = B (Fin.last (p + 1)) := rfl
    rw [sum_fin_two_mul_succ, symmetrizedTripleFamily_odd, symmetrizedTripleFamily_even, hsub,
      Fin.sum_univ_castSucc (fun i ↦ f (B i)), hlast, add_assoc, hf]
private theorem sum_symmetrizedTripleFamily {p : ℕ} (B : Fin (p + 1) → 𝔸) :
    ∑ j : Fin (2 * p + 1), symmetrizedTripleFamily 𝕜 B j = ∑ i : Fin (p + 1), B i :=
  sum_map_symmetrizedTripleFamily 𝕜 id (fun x ↦ by
    dsimp only [id]; rw [← two_smul 𝕜 ((2 : 𝕜)⁻¹ • x), smul_smul,
      mul_inv_cancel₀ (by norm_num : (2 : 𝕜) ≠ 0), one_smul]) B
end Family
private theorem sum_norm_symmetrizedTripleFamily (𝕜 : Type*) {𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸]
    [NormedSpace 𝕜 𝔸] {p : ℕ} (B : Fin (p + 1) → 𝔸) :
    ∑ j : Fin (2 * p + 1), ‖symmetrizedTripleFamily 𝕜 B j‖ = ∑ i : Fin (p + 1), ‖B i‖ :=
  sum_map_symmetrizedTripleFamily 𝕜 norm
    (fun x ↦ by rw [norm_smul, norm_inv, RCLike.norm_ofNat]; ring) B
section Approx
variable (𝕜 : Type*) {𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [NormedSpace 𝕜 𝔸]
/-- Single-step Suzuki symmetrized exponential product of `X : Fin (p + 1) → 𝔸`. -/
def suzukiSymmetrizedIter : {p : ℕ} → (Fin (p + 1) → 𝔸) → 𝔸
  | 0, X => NormedSpace.exp (X 0)
  | p + 1, X => NormedSpace.exp ((2 : 𝕜)⁻¹ • X (Fin.last (p + 1))) *
      suzukiSymmetrizedIter (fun i : Fin (p + 1) ↦ X i.castSucc) *
      NormedSpace.exp ((2 : 𝕜)⁻¹ • X (Fin.last (p + 1)))
/-- Base case `p = 0` of `suzukiSymmetrizedIter`. -/
@[simp] theorem suzukiSymmetrizedIter_zero (X : Fin 1 → 𝔸) :
    suzukiSymmetrizedIter 𝕜 X = NormedSpace.exp (X 0) := by rfl
/-- Inductive step `p + 1` of `suzukiSymmetrizedIter`. -/
theorem suzukiSymmetrizedIter_succ {p : ℕ} (X : Fin (p + 2) → 𝔸) :
    suzukiSymmetrizedIter 𝕜 X = NormedSpace.exp ((2 : 𝕜)⁻¹ • X (Fin.last (p + 1))) *
      suzukiSymmetrizedIter 𝕜 (fun i : Fin (p + 1) ↦ X i.castSucc) *
      NormedSpace.exp ((2 : 𝕜)⁻¹ • X (Fin.last (p + 1))) := by rfl
/-- Suzuki's symmetrized product approximant for `exp (∑ i, B i)`. -/
def suzukiSymmetrizedApprox (n : ℕ) {p : ℕ} (B : Fin (p + 1) → 𝔸) : 𝔸 :=
  (suzukiSymmetrizedIter 𝕜 (fun i ↦ (n : 𝕜)⁻¹ • B i)) ^ n
/-- Definitional formula for `suzukiSymmetrizedApprox`. -/
theorem suzukiSymmetrizedApprox_def (n : ℕ) {p : ℕ} (B : Fin (p + 1) → 𝔸) :
    suzukiSymmetrizedApprox 𝕜 n B = (suzukiSymmetrizedIter 𝕜 (fun i ↦ (n : 𝕜)⁻¹ • B i)) ^ n := by
      rfl
end Approx
/-- `suzukiSymmetrizedApprox 𝕜 n B` equals `suzukiTripleApprox 𝕜 n` on `symmetrizedTripleFamily`. -/
theorem suzukiSymmetrizedApprox_eq_suzukiTripleApprox (𝕜 : Type*) {𝔸 : Type*} [RCLike 𝕜]
    [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] (n : ℕ) {p : ℕ} (B : Fin (p + 1) → 𝔸) :
    suzukiSymmetrizedApprox 𝕜 n B = suzukiTripleApprox 𝕜 n (symmetrizedTripleFamily 𝕜 B) := by
  have hiter : ∀ {q : ℕ} (X : Fin (q + 1) → 𝔸), suzukiSymmetrizedIter 𝕜 X =
      nestedJordanTripleIter 𝕜 (fun j ↦ NormedSpace.exp (symmetrizedTripleFamily 𝕜 X j)) := by
    intro q; induction q with
    | zero =>
      intro _
      rw [suzukiSymmetrizedIter_zero, nestedJordanTripleIter_zero, symmetrizedTripleFamily_zero]
    | succ q ih =>
      intro X; rw [suzukiSymmetrizedIter_succ, nestedJordanTripleIter_succ,
        symmetrizedTripleFamily_odd, symmetrizedTripleFamily_even, jordanTripleProd_symm_outer]
      have hmid := funext fun j : Fin (2 * q + 1) ↦
        congrArg NormedSpace.exp (symmetrizedTripleFamily_restrict 𝕜 X j)
      rw [hmid, ← ih]; rfl
  rw [suzukiSymmetrizedApprox_def, hiter, suzukiTripleApprox_def]; congr 1
  refine congrArg (nestedJordanTripleIter 𝕜) (funext fun j ↦ congrArg NormedSpace.exp ?_)
  rcases j with ⟨_ | m, _⟩ <;> [rfl; exact smul_comm _ _ _]
/-- Suzuki's `O(1 / n ^ 2)` symmetrized product estimate for `exp (∑ i, B i)`. -/
theorem suzuki_symmetrized_estimate {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [CompleteSpace 𝔸]
    [NormedAlgebra 𝕜 𝔸] {p : ℕ} (B : Fin (p + 1) → 𝔸) {n : ℕ} (hn : 0 < n) :
    ‖NormedSpace.exp (∑ i, B i) - suzukiSymmetrizedApprox 𝕜 n B‖ ≤
      (1 / (3 * (n : ℝ) ^ 2)) * (∑ i, ‖B i‖) ^ 3 * Real.exp (∑ i, ‖B i‖) := by
  rw [← sum_symmetrizedTripleFamily 𝕜 B, suzukiSymmetrizedApprox_eq_suzukiTripleApprox,
    ← sum_norm_symmetrizedTripleFamily 𝕜 B]
  exact tsuzuki_triple_estimate (symmetrizedTripleFamily 𝕜 B) hn
end SuzukiSymmetrized

section GeneralizedLieTrotter
/-- Nested Jordan triple product in any commutative nonassociative ring `B`. -/
def nestedJordanTriple {B : Type*} [NonAssocCommRing B] : {p : ℕ} → (Fin (2 * p + 1) → B) → B
  | 0, x => x 0
  | p + 1, x => PaperLib.CommJordan.jordanTriple (x ⟨2 * p + 1, by omega⟩)
      (nestedJordanTriple (fun j : Fin (2 * p + 1) ↦ x ⟨j.1, by omega⟩)) (x ⟨2 * p + 2, by omega⟩)
/-- Base case `p = 0` of `nestedJordanTriple`. -/
@[simp] theorem nestedJordanTriple_zero {B : Type*} [NonAssocCommRing B]
    (x : Fin (2 * 0 + 1) → B) : nestedJordanTriple x = x 0 := by rfl
/-- Inductive step `p + 1` of `nestedJordanTriple`. -/
theorem nestedJordanTriple_succ {B : Type*} [NonAssocCommRing B] {p : ℕ}
    (x : Fin (2 * (p + 1) + 1) → B) :
    nestedJordanTriple x = PaperLib.CommJordan.jordanTriple (x ⟨2 * p + 1, by omega⟩)
      (nestedJordanTriple (fun j : Fin (2 * p + 1) ↦ x ⟨j.1, by omega⟩))
      (x ⟨2 * p + 2, by omega⟩) := by rfl
/-- Three-element case `p = 1` of `nestedJordanTriple`. -/
@[simp] theorem nestedJordanTriple_one {B : Type*} [NonAssocCommRing B]
    (x : Fin (2 * 1 + 1) → B) :
    nestedJordanTriple x = PaperLib.CommJordan.jordanTriple (x 1) (x 0) (x 2) := by rfl
private theorem suzukiTripleApprox_eq_ofNormSym (𝕜 : Type*) {𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸]
    [CompleteSpace 𝔸] [NormedAlgebra 𝕜 𝔸] (n : ℕ) {p : ℕ} (A : Fin (2 * p + 1) → 𝔸) :
    suzukiTripleApprox 𝕜 n A = NormSymAlg.ofNormSym (unitalMulPow (nestedJordanTriple
      (fun j ↦ JordanBanach.exp 𝕜 ((n : 𝕜)⁻¹ • NormSymAlg.toNormSym 𝕜 (A j)))) n) := by
  have htr : ∀ x y z : NormSymAlg 𝕜 𝔸,
      NormSymAlg.ofNormSym (PaperLib.CommJordan.jordanTriple x y z) =
      jordanTripleProd 𝕜 (NormSymAlg.ofNormSym x) (NormSymAlg.ofNormSym y)
        (NormSymAlg.ofNormSym z) := fun x y z ↦ by
    simp only [PaperLib.CommJordan.jordanTriple_apply, NormSymAlg.ofNormSym_sub,
      NormSymAlg.ofNormSym_add, ofNormSym_mul_eq_jordanProd 𝕜,
      jordanProd_comm 𝕜 (NormSymAlg.ofNormSym y), jordanTripleProd_def]
  have hiter : ∀ {q : ℕ} (X : Fin (2 * q + 1) → 𝔸), nestedJordanTripleIter 𝕜 X =
      NormSymAlg.ofNormSym (nestedJordanTriple (fun j ↦ NormSymAlg.toNormSym 𝕜 (X j))) := by
    intro q; induction q with
    | zero => intro _; simp
    | succ q ih => intro X; rw [nestedJordanTripleIter_succ, nestedJordanTriple_succ, htr,
        NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_toNormSym, ih]
  rw [suzukiTripleApprox_def, hiter, ofNormSym_unitalMulPow 𝕜]
  refine congrArg (fun f : Fin (2 * p + 1) → NormSymAlg 𝕜 𝔸 ↦
    (NormSymAlg.ofNormSym (nestedJordanTriple f)) ^ n) (funext fun j ↦ ?_)
  apply NormSymAlg.ofNormSym.injective
  rw [NormSymAlg.ofNormSym_toNormSym, ← NormSymAlg.toNormSym_smul, ofNormSym_jordanBanach_exp]
/-- Generalized Lie–Trotter product formula for `suzukiTripleApprox` in any Banach algebra. -/
theorem tendsto_suzukiTripleApprox {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [CompleteSpace 𝔸]
    [NormedAlgebra 𝕜 𝔸] {p : ℕ} (A : Fin (2 * p + 1) → 𝔸) :
    Filter.Tendsto (fun n : ℕ ↦ suzukiTripleApprox 𝕜 n A)
      Filter.atTop (nhds (NormedSpace.exp (∑ j, A j))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set C : ℝ := ((∑ j, ‖A j‖) ^ 3 * Real.exp (∑ j, ‖A j‖)) / 3
  have hzero : Filter.Tendsto (fun n : ℕ ↦ (C / (n : ℝ)) * ((1 : ℝ) / (n : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_const_div_atTop_nhds_zero_nat C).mul (tendsto_const_div_atTop_nhds_zero_nat 1)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) hzero
  rw [norm_sub_rev]
  exact (tsuzuki_triple_estimate A hn).trans_eq (by dsimp only [C]; ring)
/-- Generalized Lie–Trotter product formula for `suzukiSymmetrizedApprox 𝕜 n B`. -/
theorem tendsto_suzukiSymmetrizedApprox {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸]
    [CompleteSpace 𝔸] [NormedAlgebra 𝕜 𝔸] {p : ℕ} (B : Fin (p + 1) → 𝔸) :
    Filter.Tendsto (fun n : ℕ ↦ suzukiSymmetrizedApprox 𝕜 n B)
      Filter.atTop (nhds (NormedSpace.exp (∑ i, B i))) := by
  simp_rw [suzukiSymmetrizedApprox_eq_suzukiTripleApprox, ← sum_symmetrizedTripleFamily 𝕜 B]
  exact tendsto_suzukiTripleApprox (symmetrizedTripleFamily 𝕜 B)
end GeneralizedLieTrotter

section ClosedJordanSubalgebras
variable {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [CompleteSpace 𝔸] [NormedAlgebra 𝕜 𝔸]

private theorem coe_zero_closedJordanSubalgebra
    (J : PaperLib.CommJordan.ClosedJordanSubalgebra 𝕜 (NormSymAlg 𝕜 𝔸)) :
    ((0 : J) : NormSymAlg 𝕜 𝔸) = 0 := rfl

private theorem coe_one_closedJordanSubalgebra
    (J : PaperLib.CommJordan.ClosedJordanSubalgebra 𝕜 (NormSymAlg 𝕜 𝔸)) :
    ((1 : J) : NormSymAlg 𝕜 𝔸) = 1 := rfl

private theorem coe_add_closedJordanSubalgebra
    (J : PaperLib.CommJordan.ClosedJordanSubalgebra 𝕜 (NormSymAlg 𝕜 𝔸)) (x y : J) :
    ((x + y : J) : NormSymAlg 𝕜 𝔸) = (x : NormSymAlg 𝕜 𝔸) + (y : NormSymAlg 𝕜 𝔸) := rfl

private theorem coe_mul_closedJordanSubalgebra
    (J : PaperLib.CommJordan.ClosedJordanSubalgebra 𝕜 (NormSymAlg 𝕜 𝔸)) (x y : J) :
    ((x * y : J) : NormSymAlg 𝕜 𝔸) = (x : NormSymAlg 𝕜 𝔸) * (y : NormSymAlg 𝕜 𝔸) := rfl

private theorem coe_smul_closedJordanSubalgebra
    (J : PaperLib.CommJordan.ClosedJordanSubalgebra 𝕜 (NormSymAlg 𝕜 𝔸)) (c : 𝕜) (x : J) :
    ((c • x : J) : NormSymAlg 𝕜 𝔸) = c • (x : NormSymAlg 𝕜 𝔸) := rfl

private theorem coe_sum_closedJordanSubalgebra
    (J : PaperLib.CommJordan.ClosedJordanSubalgebra 𝕜 (NormSymAlg 𝕜 𝔸)) {ι : Type*}
    (s : Finset ι) (f : ι → J) :
    ((∑ i ∈ s, f i : J) : NormSymAlg 𝕜 𝔸) = ∑ i ∈ s, (f i : NormSymAlg 𝕜 𝔸) := by
  let toAddHom : J →+ NormSymAlg 𝕜 𝔸 :=
    { toFun := fun y ↦ (y : NormSymAlg 𝕜 𝔸)
      map_zero' := coe_zero_closedJordanSubalgebra J
      map_add' := coe_add_closedJordanSubalgebra J }
  exact map_sum toAddHom f s

private theorem coe_unitalMulPow_closedJordanSubalgebra
    (J : PaperLib.CommJordan.ClosedJordanSubalgebra 𝕜 (NormSymAlg 𝕜 𝔸)) (x : J) (n : ℕ) :
    ((unitalMulPow x n : J) : NormSymAlg 𝕜 𝔸) = unitalMulPow (x : NormSymAlg 𝕜 𝔸) n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [unitalMulPow_succ, unitalMulPow_succ]
    induction n with
    | zero => simp [rightMulPow_zero]
    | succ n ih =>
      rw [rightMulPow_succ, rightMulPow_succ, coe_mul_closedJordanSubalgebra, ih]

private theorem coe_leftJordanProd_closedJordanSubalgebra
    (J : PaperLib.CommJordan.ClosedJordanSubalgebra 𝕜 (NormSymAlg 𝕜 𝔸)) {m : ℕ} (x : Fin m → J) :
    ((JordanBanach.leftJordanProd x : J) : NormSymAlg 𝕜 𝔸) =
      JordanBanach.leftJordanProd (fun j ↦ (x j : NormSymAlg 𝕜 𝔸)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [JordanBanach.leftJordanProd_castSucc, JordanBanach.leftJordanProd_castSucc,
      coe_mul_closedJordanSubalgebra, ih]

private theorem coe_nestedJordanTriple_closedJordanSubalgebra
    (J : PaperLib.CommJordan.ClosedJordanSubalgebra 𝕜 (NormSymAlg 𝕜 𝔸)) {p : ℕ}
    (x : Fin (2 * p + 1) → J) :
    ((nestedJordanTriple x : J) : NormSymAlg 𝕜 𝔸) =
      nestedJordanTriple (fun j ↦ (x j : NormSymAlg 𝕜 𝔸)) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [nestedJordanTriple_succ, nestedJordanTriple_succ, ← ih]
    simp only [PaperLib.CommJordan.jordanTriple_apply,
      PaperLib.CommJordan.ClosedJordanSubalgebra.coe_sub,
      coe_add_closedJordanSubalgebra, coe_mul_closedJordanSubalgebra]

private theorem coe_jordanBanach_exp
    (J : PaperLib.CommJordan.ClosedJordanSubalgebra 𝕜 (NormSymAlg 𝕜 𝔸)) (x : J) :
    ((JordanBanach.exp 𝕜 x : J) : NormSymAlg 𝕜 𝔸) =
      JordanBanach.exp 𝕜 (x : NormSymAlg 𝕜 𝔸) := by
  have hiso : Isometry (fun y : J ↦ (y : NormSymAlg 𝕜 𝔸)) :=
    Isometry.of_dist_eq fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm,
        ← PaperLib.CommJordan.ClosedJordanSubalgebra.coe_sub,
        PaperLib.CommJordan.ClosedJordanSubalgebra.norm_coe]
  let toAddHom : J →+ NormSymAlg 𝕜 𝔸 :=
    { toFun := fun y ↦ (y : NormSymAlg 𝕜 𝔸)
      map_zero' := coe_zero_closedJordanSubalgebra J
      map_add' := coe_add_closedJordanSubalgebra J }
  have hsum : HasSum
      (fun k ↦ ((JordanBanach.expTerm 𝕜 x k : J) : NormSymAlg 𝕜 𝔸))
      ((JordanBanach.exp 𝕜 x : J) : NormSymAlg 𝕜 𝔸) :=
    (JordanBanach.hasSum_exp 𝕜 x).map toAddHom hiso.continuous
  have hterm :
      (fun k ↦ ((JordanBanach.expTerm 𝕜 x k : J) : NormSymAlg 𝕜 𝔸)) =
      (fun k ↦ JordanBanach.expTerm 𝕜 (x : NormSymAlg 𝕜 𝔸) k) := by
    ext k
    rw [JordanBanach.expTerm_def, JordanBanach.expTerm_def,
      coe_smul_closedJordanSubalgebra, coe_unitalMulPow_closedJordanSubalgebra]
  rw [hterm] at hsum
  exact hsum.unique (JordanBanach.hasSum_exp 𝕜 (x : NormSymAlg 𝕜 𝔸))

private theorem ofNormSym_unitalMulPow_nestedJordanTriple_exp
    (J : PaperLib.CommJordan.ClosedJordanSubalgebra 𝕜 (NormSymAlg 𝕜 𝔸)) (n : ℕ) {p : ℕ}
    (a : Fin (2 * p + 1) → J) : NormSymAlg.ofNormSym ((unitalMulPow (nestedJordanTriple
      (fun j ↦ JordanBanach.exp 𝕜 ((n : 𝕜)⁻¹ • a j))) n : J) : NormSymAlg 𝕜 𝔸) =
      suzukiTripleApprox 𝕜 n (fun j ↦ NormSymAlg.ofNormSym (a j : NormSymAlg 𝕜 𝔸)) := by
  rw [suzukiTripleApprox_eq_ofNormSym 𝕜 n, coe_unitalMulPow_closedJordanSubalgebra,
    coe_nestedJordanTriple_closedJordanSubalgebra]
  refine congrArg (fun f : Fin (2 * p + 1) → NormSymAlg 𝕜 𝔸 ↦
    NormSymAlg.ofNormSym (unitalMulPow (nestedJordanTriple f) n)) (funext fun j ↦ ?_)
  rw [coe_jordanBanach_exp, coe_smul_closedJordanSubalgebra, NormSymAlg.toNormSym_ofNormSym]

private theorem ofNormSym_unitalMulPow_leftJordanProd_exp
    (J : PaperLib.CommJordan.ClosedJordanSubalgebra 𝕜 (NormSymAlg 𝕜 𝔸)) (n : ℕ) {m : ℕ}
    (a : Fin m → J) : NormSymAlg.ofNormSym ((unitalMulPow (JordanBanach.leftJordanProd
      (fun j ↦ JordanBanach.exp 𝕜 ((n : 𝕜)⁻¹ • a j))) n : J) : NormSymAlg 𝕜 𝔸) =
      suzukiJordanApprox 𝕜 n (fun j ↦ NormSymAlg.ofNormSym (a j : NormSymAlg 𝕜 𝔸)) := by
  rw [suzukiJordanApprox_eq_ofNormSym 𝕜 n, coe_unitalMulPow_closedJordanSubalgebra,
    coe_leftJordanProd_closedJordanSubalgebra]
  refine congrArg (fun f : Fin m → NormSymAlg 𝕜 𝔸 ↦
    NormSymAlg.ofNormSym (unitalMulPow (JordanBanach.leftJordanProd f) n)) (funext fun j ↦ ?_)
  rw [coe_jordanBanach_exp, coe_smul_closedJordanSubalgebra, NormSymAlg.toNormSym_ofNormSym]
private theorem tsuzuki_jordan_estimate_aux {m : ℕ} (A : Fin m → 𝔸) {n : ℕ} (hn : 0 < n) :
    ‖NormedSpace.exp (∑ j, A j) - suzukiJordanApprox 𝕜 n A‖ ≤
      (1 / (3 * (n : ℝ) ^ 2)) * (∑ j, ‖A j‖) ^ 3 * Real.exp (∑ j, ‖A j‖) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnK : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set X : Fin m → 𝔸 := fun j ↦ (n : 𝕜)⁻¹ • A j; set S : ℝ := ∑ j, ‖A j‖
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hX_norm : ∑ j, ‖X j‖ = S / (n : ℝ) := by
    simp_rw [X, norm_smul, norm_inv, RCLike.norm_natCast]; rw [← Finset.mul_sum, div_eq_inv_mul]
  have hsum_le : ‖∑ j, X j‖ ≤ S / (n : ℝ) := (norm_sum_le _ _).trans_eq hX_norm
  set C : 𝔸 := NormedSpace.exp (∑ j, X j)
  set D : 𝔸 := leftJordanIter 𝕜 (fun j ↦ NormedSpace.exp (X j))
  have hCn : C ^ n = NormedSpace.exp (∑ j, A j) := by
    rw [exp_pow_nat_smul 𝕜 (∑ j, X j) n, ← Finset.smul_sum, smul_smul,
      mul_inv_cancel₀ hnK, one_smul]
  set x : Fin m → NormSymAlg 𝕜 𝔸 := fun j ↦ NormSymAlg.toNormSym 𝕜 (X j)
  have hx_norm : ∑ j, ‖x j‖ = S / (n : ℝ) := by
    simpa only [x, NormSymAlg.norm_toNormSym] using hX_norm
  have hD_eq : D = NormSymAlg.ofNormSym
      (JordanBanach.leftJordanProd (fun j ↦ JordanBanach.exp 𝕜 (x j))) := by
    dsimp only [D]
    rw [leftJordanIter_eq_ofNormSym 𝕜]; refine congrArg NormSymAlg.ofNormSym ?_
    refine congrArg JordanBanach.leftJordanProd (funext fun j ↦ ?_)
    apply NormSymAlg.ofNormSym.injective
    rw [NormSymAlg.ofNormSym_toNormSym, ofNormSym_jordanBanach_exp 𝕜]
  set r : ℝ := Real.exp (S / (n : ℝ)) - 1
  have hr : 0 ≤ r := sub_nonneg.mpr (Real.one_le_exp (div_nonneg hS0 hnR.le))
  have hC_sub : ‖C - 1‖ ≤ r :=
    (norm_exp_sub_one_le 𝕜 (∑ j, X j)).trans (sub_le_sub_right (Real.exp_le_exp.mpr hsum_le) 1)
  have hD_sub : ‖D - 1‖ ≤ r := by
    rw [hD_eq, ← NormSymAlg.ofNormSym_one (R := 𝕜), ← NormSymAlg.ofNormSym_sub,
      NormSymAlg.norm_ofNormSym]
    have htail := JordanBanach.norm_tsum_sub_sum_range_le_of_ge (N := 1)
      (JordanBanach.summable_norm_leftJordanExpSeries 𝕜 x)
      (fun d hd ↦ JordanBanach.norm_leftJordanExpSeries_le_of_pos 𝕜 x
        (lt_of_lt_of_le Nat.one_pos hd))
      (Real.summable_pow_div_factorial (∑ j, ‖x j‖)) (fun _ _ ↦ rfl)
    have hexp : (∑' k : ℕ, (∑ j, ‖x j‖) ^ k / (k ! : ℝ)) = Real.exp (∑ j, ‖x j‖) := by
      simpa only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_add] using
        (Real.exp_sub_sum_range_eq_tsum (∑ j, ‖x j‖) 0).symm
    rw [JordanBanach.tsum_leftJordanExpSeries 𝕜 x, Finset.sum_range_one,
      JordanBanach.leftJordanExpSeries_zero 𝕜 x, hexp, Finset.sum_range_one, hx_norm] at htail
    simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, r] using htail
  have hCD : ‖C - D‖ ≤ ((S / (n : ℝ)) ^ 3 / 3) * Real.exp (S / (n : ℝ)) := by
    set s : NormSymAlg 𝕜 𝔸 := ∑ j, x j
    have hs_eq : NormSymAlg.ofNormSym s = ∑ j, X j := by
      have hsum : ∑ j, x j = NormSymAlg.toNormSym 𝕜 (∑ j, X j) := by
        rw [← NormSymAlg.linearEquiv_apply, map_sum]; rfl
      rw [show s = ∑ j, x j from rfl, hsum, NormSymAlg.ofNormSym_toNormSym]
    have hs_norm : ‖s‖ ≤ S / (n : ℝ) := by
      rw [← NormSymAlg.norm_ofNormSym, hs_eq]; exact hsum_le
    have hC_eq : C = NormSymAlg.ofNormSym (JordanBanach.exp 𝕜 s) := by
      dsimp only [C]; rw [← hs_eq, ← ofNormSym_jordanBanach_exp 𝕜, NormSymAlg.toNormSym_ofNormSym]
    rw [hC_eq, hD_eq, ← NormSymAlg.ofNormSym_sub, NormSymAlg.norm_ofNormSym]
    set E' : NormSymAlg 𝕜 𝔸 := JordanBanach.expPartialSum 𝕜 2 s
    have hCE : ‖JordanBanach.exp 𝕜 s - E'‖ ≤ ((S / (n : ℝ)) ^ 3 / 6) * Real.exp (S / (n : ℝ)) := by
      rw [← JordanBanach.expTail_def 𝕜 2 s]
      refine (JordanBanach.norm_expTail_le 𝕜 2 s).trans ?_
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat]
      exact ((by linarith [Real.exp_sub_quadratic_le (norm_nonneg s)] :
        Real.exp ‖s‖ - (1 + ‖s‖ + ‖s‖ ^ 2 / 2) ≤ ‖s‖ ^ 3 / 6 * Real.exp ‖s‖)).trans
        (by gcongr)
    have hDE : ‖JordanBanach.leftJordanProd (fun j ↦ JordanBanach.exp 𝕜 (x j)) - E'‖ ≤
        ((S / (n : ℝ)) ^ 3 / 6) * Real.exp (S / (n : ℝ)) := by
      simpa only [hx_norm] using
        JordanBanach.norm_leftJordanProd_exp_sub_expPartialSum_le (𝕜 := 𝕜) x
    rw [show JordanBanach.exp 𝕜 s -
        JordanBanach.leftJordanProd (fun j ↦ JordanBanach.exp 𝕜 (x j)) =
        (JordanBanach.exp 𝕜 s - E') -
        (JordanBanach.leftJordanProd (fun j ↦ JordanBanach.exp 𝕜 (x j)) - E') by abel]
    exact (norm_sub_le _ _).trans ((add_le_add hCE hDE).trans_eq (by ring))
  rw [← hCn, suzukiJordanApprox_def]
  calc ‖C ^ n - D ^ n‖ ≤ (n : ℝ) * ‖C - D‖ * (1 + r) ^ (n - 1) :=
        norm_pow_sub_pow_le_of_sub_one_le hr hC_sub hD_sub hn
    _ = (n : ℝ) * ‖C - D‖ * Real.exp (((n : ℝ) - 1) * (S / (n : ℝ))) := by
        rw [show 1 + r = Real.exp (S / (n : ℝ)) by simp only [r, add_sub_cancel],
          ← Real.exp_nat_mul, Nat.cast_pred hn]
    _ ≤ (n : ℝ) * (((S / (n : ℝ)) ^ 3 / 3) * Real.exp (S / (n : ℝ))) *
          Real.exp (((n : ℝ) - 1) * (S / (n : ℝ))) := by gcongr
    _ = (1 / (3 * (n : ℝ) ^ 2)) * S ^ 3 * Real.exp S := by
        rw [div_pow, mul_assoc (n : ℝ), mul_assoc (_ / 3), ← Real.exp_add,
          show S / (n : ℝ) + ((n : ℝ) - 1) * (S / (n : ℝ)) = S by field_simp [hnR.ne']; ring]
        field_simp [hnR.ne']
/-- Closure of `J : PaperLib.CommJordan.ClosedJordanSubalgebra 𝕜 (NormSymAlg 𝕜 𝔸)` under `exp`. -/
theorem exp_mem_closedJordanSubalgebra
    (J : PaperLib.CommJordan.ClosedJordanSubalgebra 𝕜 (NormSymAlg 𝕜 𝔸))
    {A : 𝔸} (hA : NormSymAlg.toNormSym 𝕜 A ∈ J) :
    NormSymAlg.toNormSym 𝕜 (NormedSpace.exp A) ∈ J := by
  let x : J := ⟨NormSymAlg.toNormSym 𝕜 A, hA⟩
  have hcoe : ((JordanBanach.exp 𝕜 x : J) : NormSymAlg 𝕜 𝔸) =
      NormSymAlg.toNormSym 𝕜 (NormedSpace.exp A) := by
    rw [coe_jordanBanach_exp, ← ofNormSym_jordanBanach_exp 𝕜 A, NormSymAlg.toNormSym_ofNormSym]
  exact hcoe ▸ (JordanBanach.exp 𝕜 x).2
/-- Closure of `J` under `suzukiJordanApprox 𝕜 n`. -/
theorem suzukiJordanApprox_mem_closedJordanSubalgebra
    (J : PaperLib.CommJordan.ClosedJordanSubalgebra 𝕜 (NormSymAlg 𝕜 𝔸)) (n : ℕ) {m : ℕ}
    {A : Fin m → 𝔸} (hA : ∀ j, NormSymAlg.toNormSym 𝕜 (A j) ∈ J) :
    NormSymAlg.toNormSym 𝕜 (suzukiJordanApprox 𝕜 n A) ∈ J := by
  let a : Fin m → J := fun j ↦ ⟨NormSymAlg.toNormSym 𝕜 (A j), hA j⟩
  let u : J := unitalMulPow
    (JordanBanach.leftJordanProd (fun j ↦ JordanBanach.exp 𝕜 ((n : 𝕜)⁻¹ • a j))) n
  have hcoe := congrArg (NormSymAlg.toNormSym 𝕜)
    (ofNormSym_unitalMulPow_leftJordanProd_exp J n a)
  simp only [NormSymAlg.toNormSym_ofNormSym, a] at hcoe; exact hcoe ▸ u.2
/-- Closure of `J` under `suzukiTripleApprox 𝕜 n`. -/
theorem suzukiTripleApprox_mem_closedJordanSubalgebra
    (J : PaperLib.CommJordan.ClosedJordanSubalgebra 𝕜 (NormSymAlg 𝕜 𝔸)) (n : ℕ) {p : ℕ}
    {A : Fin (2 * p + 1) → 𝔸} (hA : ∀ j, NormSymAlg.toNormSym 𝕜 (A j) ∈ J) :
    NormSymAlg.toNormSym 𝕜 (suzukiTripleApprox 𝕜 n A) ∈ J := by
  let a : Fin (2 * p + 1) → J := fun j ↦ ⟨NormSymAlg.toNormSym 𝕜 (A j), hA j⟩
  let u : J := unitalMulPow
    (nestedJordanTriple (fun j ↦ JordanBanach.exp 𝕜 ((n : 𝕜)⁻¹ • a j))) n
  have hcoe := congrArg (NormSymAlg.toNormSym 𝕜)
    (ofNormSym_unitalMulPow_nestedJordanTriple_exp J n a)
  simp only [NormSymAlg.toNormSym_ofNormSym, a] at hcoe; exact hcoe ▸ u.2
/-- Suzuki-type `O(1 / n ^ 2)` left-iterated Jordan product error estimate in `J`. -/
theorem tsuzuki_jordan_estimate_closedJordanSubalgebra
    (J : PaperLib.CommJordan.ClosedJordanSubalgebra 𝕜 (NormSymAlg 𝕜 𝔸)) {m : ℕ} (a : Fin m → J)
    {n : ℕ} (hn : 0 < n) : ‖JordanBanach.exp 𝕜 (∑ j, a j) - unitalMulPow
        (JordanBanach.leftJordanProd (fun j ↦ JordanBanach.exp 𝕜 ((n : 𝕜)⁻¹ • a j))) n‖ ≤
      (1 / (3 * (n : ℝ) ^ 2)) * (∑ j, ‖a j‖) ^ 3 * Real.exp (∑ j, ‖a j‖) := by
  set A : Fin m → 𝔸 := fun j ↦ NormSymAlg.ofNormSym (a j : NormSymAlg 𝕜 𝔸)
  have hnormA : ∀ j, ‖A j‖ = ‖a j‖ := fun j ↦ by
    rw [NormSymAlg.norm_ofNormSym, PaperLib.CommJordan.ClosedJordanSubalgebra.norm_coe]
  have hexp : NormSymAlg.ofNormSym ((JordanBanach.exp 𝕜 (∑ j, a j) : J) : NormSymAlg 𝕜 𝔸) =
      NormedSpace.exp (∑ j, A j) := by
    rw [coe_jordanBanach_exp, coe_sum_closedJordanSubalgebra]
    have hsum : ∑ j, (a j : NormSymAlg 𝕜 𝔸) = NormSymAlg.toNormSym 𝕜 (∑ j, A j) := by
      rw [← NormSymAlg.linearEquiv_apply, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (NormSymAlg.toNormSym_ofNormSym _).symm
    rw [hsum, ofNormSym_jordanBanach_exp 𝕜]
  rw [← PaperLib.CommJordan.ClosedJordanSubalgebra.norm_coe,
    PaperLib.CommJordan.ClosedJordanSubalgebra.coe_sub,
    ← NormSymAlg.norm_ofNormSym, NormSymAlg.ofNormSym_sub, hexp,
    ofNormSym_unitalMulPow_leftJordanProd_exp J n a]
  simpa only [A, hnormA] using tsuzuki_jordan_estimate_aux A hn
/-- Suzuki-type `O(1 / n ^ 2)` nested Jordan triple product error estimate in `J`. -/
theorem tsuzuki_triple_estimate_closedJordanSubalgebra
    (J : PaperLib.CommJordan.ClosedJordanSubalgebra 𝕜 (NormSymAlg 𝕜 𝔸)) {p : ℕ}
    (a : Fin (2 * p + 1) → J) {n : ℕ} (hn : 0 < n) : ‖JordanBanach.exp 𝕜 (∑ j, a j) - unitalMulPow
        (nestedJordanTriple (fun j ↦ JordanBanach.exp 𝕜 ((n : 𝕜)⁻¹ • a j))) n‖ ≤
      (1 / (3 * (n : ℝ) ^ 2)) * (∑ j, ‖a j‖) ^ 3 * Real.exp (∑ j, ‖a j‖) := by
  set A : Fin (2 * p + 1) → 𝔸 := fun j ↦ NormSymAlg.ofNormSym (a j : NormSymAlg 𝕜 𝔸)
  have hnormA : ∀ j, ‖A j‖ = ‖a j‖ := fun j ↦ by
    rw [NormSymAlg.norm_ofNormSym, PaperLib.CommJordan.ClosedJordanSubalgebra.norm_coe]
  have hexp : NormSymAlg.ofNormSym ((JordanBanach.exp 𝕜 (∑ j, a j) : J) : NormSymAlg 𝕜 𝔸) =
      NormedSpace.exp (∑ j, A j) := by
    rw [coe_jordanBanach_exp, coe_sum_closedJordanSubalgebra]
    have hsum : ∑ j, (a j : NormSymAlg 𝕜 𝔸) = NormSymAlg.toNormSym 𝕜 (∑ j, A j) := by
      rw [← NormSymAlg.linearEquiv_apply, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (NormSymAlg.toNormSym_ofNormSym _).symm
    rw [hsum, ofNormSym_jordanBanach_exp 𝕜]
  rw [← PaperLib.CommJordan.ClosedJordanSubalgebra.norm_coe,
    PaperLib.CommJordan.ClosedJordanSubalgebra.coe_sub,
    ← NormSymAlg.norm_ofNormSym, NormSymAlg.ofNormSym_sub, hexp,
    ofNormSym_unitalMulPow_nestedJordanTriple_exp J n a]
  simpa only [A, hnormA] using tsuzuki_triple_estimate A hn
/-- Non-associative witness instantiating both Suzuki `O(1 / n ^ 2)` estimates on the Pauli
self-adjoint JB-algebra `CStarAlgebra.selfAdjointSubalgebra`. -/
theorem pauli_suzuki_witness :
    ∃ x z : CStarAlgebra.selfAdjointSubalgebra
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      NormSymAlg.ofNormSym x.1 = CStarAlgebra.pauliX ∧
      NormSymAlg.ofNormSym z.1 = CStarAlgebra.pauliZ ∧ x * z * z ≠ x * (z * z) ∧
      (∀ {n : ℕ}, 0 < n → ‖JordanBanach.exp ℝ (∑ j : Fin 2, ![x, z] j) - unitalMulPow
          (JordanBanach.leftJordanProd
            (fun j : Fin 2 ↦ JordanBanach.exp ℝ ((n : ℝ)⁻¹ • ![x, z] j))) n‖ ≤
        (1 / (3 * (n : ℝ) ^ 2)) * (∑ j : Fin 2, ‖![x, z] j‖) ^ 3 *
          Real.exp (∑ j : Fin 2, ‖![x, z] j‖)) ∧
      (∀ {n : ℕ}, 0 < n → ‖JordanBanach.exp ℝ (∑ j : Fin 3, ![x, z, z] j) - unitalMulPow
          (PaperLib.CommJordan.jordanTriple (JordanBanach.exp ℝ ((n : ℝ)⁻¹ • z))
            (JordanBanach.exp ℝ ((n : ℝ)⁻¹ • x)) (JordanBanach.exp ℝ ((n : ℝ)⁻¹ • z))) n‖ ≤
        (1 / (3 * (n : ℝ) ^ 2)) * (∑ j : Fin 3, ‖![x, z, z] j‖) ^ 3 *
          Real.exp (∑ j : Fin 3, ‖![x, z, z] j‖)) := by
  obtain ⟨x, z, hx, hz, hnonassoc, -, -⟩ := CStarAlgebra.pauli_lieTrotter_witness
  let C := EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)
  let J := CStarAlgebra.selfAdjointSubalgebra C
  refine ⟨x, z, hx, hz, hnonassoc,
    fun hn ↦ tsuzuki_jordan_estimate_closedJordanSubalgebra (𝕜 := ℝ) J ![x, z] hn,
    fun {n} hn ↦ ?_⟩
  have htr := tsuzuki_triple_estimate_closedJordanSubalgebra (𝕜 := ℝ) (p := 1) J ![x, z, z] hn
  have h0 : (![x, z, z] : Fin 3 → J) 0 = x := rfl
  have h1' : (![x, z, z] : Fin 3 → J) 1 = z := rfl; have h2 : (![x, z, z] : Fin 3 → J) 2 = z := rfl
  rwa [nestedJordanTriple_one, h0, h1', h2] at htr
end ClosedJordanSubalgebras
end Papers.arxiv_2306_13791
end
