module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "A higher-order
   generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with
   $\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry",
   arXiv:2312.16431 (v1), https://arxiv.org/abs/2312.16431. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.RatFunc.Birational
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Embedding $\widetilde{W}((A_2\rtimes A_1)^{(1)}\times A_1^{(1)})$ in $\widetilde{W}(A_4^{(1)})$

Formalizes Remark 3.3 (`\label{remark:A4_A2A1A1}`, `N = 1`) of Nakazono (`arXiv:2312.16431v1`):
abstract realization (`remark33_group_relations`), concrete $\widetilde{W}(A_4^{(1)})$ action on
`RatFuncA4 K` (`a4S`, `a4Sigma`, `a4Iota`), coordinates (`a0Emb`..`f2Emb`), $N=1$ laws, and
infinite order of $w_0 w_1$ and $\mu_0 \mu_1$.

## Source correspondence
- Section 3.2 (`\label{remark:A4_A2A1A1}`, `\eqref{eqns:fundamental_A2NA1}`,
  `\eqref{eqn:fundamental_mu}` for $N = 1$): all declarations in this module.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2312_16431

section AbstractEmbedding
/-- Embedded $A_2^{(1)}$ reflections: $0 \mapsto s_0$, $1 \mapsto s_3 s_4 s_3$,
$2 \mapsto s_1 s_2 s_1$. -/
def a4EmbS {G : Type*} [Group G] (s : ZMod 5 → G) (k : ZMod 3) : G :=
  if k = 0 then s 0 else if k = 1 then s 3 * s 4 * s 3 else s 1 * s 2 * s 1
/-- Definitional expansion of `a4EmbS`. -/
theorem a4EmbS_def {G : Type*} [Group G] (s : ZMod 5 → G) (k : ZMod 3) : a4EmbS s k =
    if k = 0 then s 0 else if k = 1 then s 3 * s 4 * s 3 else s 1 * s 2 * s 1 := by rfl
/-- Evaluation of `a4EmbS` at $0$. -/
@[simp] theorem a4EmbS_zero {G : Type*} [Group G] (s : ZMod 5 → G) : a4EmbS s 0 = s 0 := by rfl
/-- Evaluation of `a4EmbS` at $1$. -/
@[simp] theorem a4EmbS_one {G : Type*} [Group G] (s : ZMod 5 → G) :
    a4EmbS s 1 = s 3 * s 4 * s 3 := by rw [a4EmbS_def]; simp [show (1 : ZMod 3) ≠ 0 by decide]
/-- Evaluation of `a4EmbS` at $2$. -/
@[simp] theorem a4EmbS_two {G : Type*} [Group G] (s : ZMod 5 → G) :
    a4EmbS s 2 = s 1 * s 2 * s 1 := by
  rw [a4EmbS_def]; simp [show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]
/-- Embedded affine reflection $w_0 = \sigma \iota s_2 s_4$. -/
def a4EmbW0 {G : Type*} [Group G] (s : ZMod 5 → G) (σ ι : G) : G := σ * ι * s 2 * s 4
/-- Definitional expansion of `a4EmbW0`. -/
theorem a4EmbW0_def {G : Type*} [Group G] (s : ZMod 5 → G) (σ ι : G) :
    a4EmbW0 s σ ι = σ * ι * s 2 * s 4 := by rfl
/-- Embedded affine reflection $w_1 = \iota$. -/
def a4EmbW1 {G : Type*} (ι : G) : G := ι
/-- Definitional expansion of `a4EmbW1`. -/
theorem a4EmbW1_def {G : Type*} (ι : G) : a4EmbW1 ι = ι := by rfl
/-- Embedded orthogonal reflection $\mu_0 = s_4 s_0 s_1 s_0 s_4$. -/
def a4EmbMu0 {G : Type*} [Group G] (s : ZMod 5 → G) : G := s 4 * s 0 * s 1 * s 0 * s 4
/-- Definitional expansion of `a4EmbMu0`. -/
theorem a4EmbMu0_def {G : Type*} [Group G] (s : ZMod 5 → G) :
    a4EmbMu0 s = s 4 * s 0 * s 1 * s 0 * s 4 := by rfl
/-- Embedded orthogonal reflection $\mu_1 = s_2 s_3 s_2$. -/
def a4EmbMu1 {G : Type*} [Group G] (s : ZMod 5 → G) : G := s 2 * s 3 * s 2
/-- Definitional expansion of `a4EmbMu1`. -/
theorem a4EmbMu1_def {G : Type*} [Group G] (s : ZMod 5 → G) : a4EmbMu1 s = s 2 * s 3 * s 2 := by
  rfl
/-- Embedded diagram reflection $r = \sigma^3 \iota s_4$. -/
def a4EmbR {G : Type*} [Group G] (s : ZMod 5 → G) (σ ι : G) : G := σ ^ 3 * ι * s 4
/-- Definitional expansion of `a4EmbR`. -/
theorem a4EmbR_def {G : Type*} [Group G] (s : ZMod 5 → G) (σ ι : G) :
    a4EmbR s σ ι = σ ^ 3 * ι * s 4 := by rfl

private theorem inv_of_sq1 {G : Type*} [Group G] {x : G} (hx : x ^ 2 = 1) : x⁻¹ = x :=
  inv_eq_iff_mul_eq_one.mpr (by simpa [sq] using hx)
private theorem mul_self_sq1 {G : Type*} [Group G] {x : G} (hx : x ^ 2 = 1) : x * x = 1 := by
  simpa [sq] using hx
private theorem conj_eq_of_sq1 {G : Type*} [Group G] {r a b : G} (hr : r ^ 2 = 1)
    (h : r * a = b * r) : b = r * a * r := by rw [h, mul_assoc, mul_self_sq1 hr, mul_one]
private theorem conj_inv {G : Type*} [Group G] {a b c : G} (ha : a * a = 1) (h : a * b = c * a) :
    a * c = b * a := by
  rw [← mul_one (a * c), ← ha, ← mul_assoc, mul_assoc a c a, ← h]; simp [← mul_assoc, ha]
private theorem sub_cubed {G : Type*} [Group G] {a b : G} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (hab : (b * a) ^ 3 = 1) : (a * b) ^ 3 = 1 := by
  rw [← inv_inj, ← inv_pow, mul_inv_rev, inv_of_sq1 ha, inv_of_sq1 hb, inv_one]; exact hab
private theorem conj_cubed {G : Type*} [Group G] {t x y : G} (hxy : x = t * y * t⁻¹)
    (hy : y ^ 3 = 1) : x ^ 3 = 1 := by rw [hxy, conj_pow, hy, mul_one, mul_inv_cancel]
private theorem sig_pow_iota {G : Type*} [Group G] {σ ι : G} (hσι : σ * ι = ι * σ⁻¹) (k : ℕ) :
    σ ^ k * ι = ι * (σ⁻¹) ^ k := Nat.rec (by simp) (fun _ ih ↦ by
  rw [pow_succ', mul_assoc, ih, ← mul_assoc, hσι, mul_assoc, ← pow_succ']) k
private theorem zmod3_cases (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
private theorem shift_l {G : Type*} [Group G] {a b c : G} (h : a * b = c * a) (x : G) :
    a * (b * x) = c * (a * x) := by rw [← mul_assoc, h, mul_assoc]
private theorem cancel_l {G : Type*} [Group G] {a : G} (h : a * a = 1) (x : G) :
    a * (a * x) = x := by rw [← mul_assoc, h, one_mul]
private theorem z3_arith : (-1 : ZMod 3) = 2 ∧ (-2 : ZMod 3) = 1 ∧ (1 + 1 : ZMod 3) = 2 ∧
    (2 + 1 : ZMod 3) = 0 ∧ (1 - 2 : ZMod 3) = 2 := by decide
private theorem z5_arith : (-1 : ZMod 5) = 4 ∧ (-2 : ZMod 5) = 3 ∧ (-3 : ZMod 5) = 2 ∧
    (-4 : ZMod 5) = 1 ∧ (1 + 1 : ZMod 5) = 2 ∧ (1 + 2 : ZMod 5) = 3 ∧ (1 + 3 : ZMod 5) = 4 ∧
    (1 + 4 : ZMod 5) = 0 ∧ (2 + 1 : ZMod 5) = 3 ∧ (2 + 2 : ZMod 5) = 4 ∧ (2 + 3 : ZMod 5) = 0 ∧
    (2 + 4 : ZMod 5) = 1 ∧ (3 + 1 : ZMod 5) = 4 ∧ (3 + 2 : ZMod 5) = 0 ∧ (3 + 3 : ZMod 5) = 1 ∧
    (3 + 4 : ZMod 5) = 2 ∧ (4 + 1 : ZMod 5) = 0 ∧ (4 + 2 : ZMod 5) = 1 ∧ (4 + 3 : ZMod 5) = 2 ∧
    (4 + 4 : ZMod 5) = 3 ∧ (3 - 0 : ZMod 5) = 3 ∧ (0 - 1 : ZMod 5) = 4 := by decide

/-- Embedded $\widetilde{W}((A_2\rtimes A_1)^{(1)}\times A_1^{(1)})$ relations in $G$. -/
theorem remark33_group_relations {G : Type*} [Group G] (s : ZMod 5 → G) (σ ι : G)
    (hs2 : ∀ i : ZMod 5, s i ^ 2 = 1) (hs3 : ∀ i : ZMod 5, (s i * s (i + 1)) ^ 3 = 1)
    (hscomm : ∀ i j : ZMod 5, j ≠ i → j ≠ i + 1 → j ≠ i - 1 → Commute (s i) (s j))
    (hσ5 : σ ^ 5 = 1) (hσs : ∀ i : ZMod 5, σ * s i = s (i + 1) * σ) (hι2 : ι ^ 2 = 1)
    (hιs : ∀ i : ZMod 5, ι * s i = s (-i) * ι) (hσι : σ * ι = ι * σ⁻¹) : (∀ i : ZMod 3,
    a4EmbS s i ^ 2 = 1) ∧ (∀ i : ZMod 3, (a4EmbS s i * a4EmbS s (i + 1)) ^ 3 = 1) ∧
    (∀ i : ZMod 3, (a4EmbS s i * a4EmbS s (i - 1)) ^ 3 = 1) ∧ a4EmbW0 s σ ι ^ 2 = 1 ∧
    a4EmbW1 ι ^ 2 = 1 ∧ (∀ i : ZMod 3, a4EmbW0 s σ ι * a4EmbS s i = a4EmbS s (2 - i) *
    a4EmbW0 s σ ι) ∧ (∀ i : ZMod 3, a4EmbW1 ι * a4EmbS s i = a4EmbS s (-i) * a4EmbW1 ι) ∧
    a4EmbR s σ ι ^ 2 = 1 ∧ (∀ i : ZMod 3, a4EmbR s σ ι * a4EmbS s i = a4EmbS s (1 - i) *
    a4EmbR s σ ι) ∧ a4EmbR s σ ι * a4EmbW0 s σ ι = a4EmbW1 ι * a4EmbR s σ ι ∧ a4EmbR s σ ι *
    a4EmbW1 ι = a4EmbW0 s σ ι * a4EmbR s σ ι ∧ a4EmbMu0 s ^ 2 = 1 ∧ a4EmbMu1 s ^ 2 = 1 ∧
    a4EmbR s σ ι * a4EmbMu0 s = a4EmbMu1 s * a4EmbR s σ ι ∧ a4EmbR s σ ι * a4EmbMu1 s =
    a4EmbMu0 s * a4EmbR s σ ι ∧ (∀ i : ZMod 3, Commute (a4EmbMu0 s) (a4EmbS s i)) ∧
    (∀ i : ZMod 3, Commute (a4EmbMu1 s) (a4EmbS s i)) ∧ Commute (a4EmbMu0 s) (a4EmbW0 s σ ι) ∧
    Commute (a4EmbMu0 s) (a4EmbW1 ι) ∧ Commute (a4EmbMu1 s) (a4EmbW0 s σ ι) ∧
    Commute (a4EmbMu1 s) (a4EmbW1 ι) := by
  have hsi (i : ZMod 5) := inv_of_sq1 (hs2 i); have hss (i : ZMod 5) := mul_self_sq1 (hs2 i)
  have hc (i j : ZMod 5) (h0 : j ≠ i := by decide) (h1 : j ≠ i + 1 := by decide)
      (h2 : j ≠ i - 1 := by decide) := (hscomm i j h0 h1 h2).eq
  have hb (i : ZMod 5) : s i * s (i + 1) * s i = s (i + 1) * s i * s (i + 1) := by
    have h1 : (s i * s (i + 1) * s i) * (s (i + 1) * s i * s (i + 1)) = 1 := by
      simpa [pow_three, mul_assoc] using hs3 i
    simpa [mul_inv_rev, mul_assoc, hsi] using eq_inv_of_mul_eq_one_left h1
  have hba : s 1 * s 2 * s 1 = s 2 * s 1 * s 2 ∧ s 2 * s 3 * s 2 = s 3 * s 2 * s 3 ∧
      s 3 * s 4 * s 3 = s 4 * s 3 * s 4 := by simpa [z5_arith] using ⟨hb 1, hb 2, hb 3⟩
  have hbr {a b : G} (h : a * b * a = b * a * b) (x : G) :
      a * (b * (a * x)) = b * (a * (b * x)) := by simp only [← mul_assoc, h]
  have hsi_sq : ∀ i : ZMod 3, a4EmbS s i ^ 2 = 1 := fun i ↦ by
    rcases zmod3_cases i with rfl | rfl | rfl <;> simp [hs2, sq, mul_assoc, cancel_l (hss _), hss]
  have hsc := fun i ↦ sub_cubed (hs2 i) (hs2 (i - 1)) (by simpa using hs3 (i - 1))
  have hsi_add : ∀ i : ZMod 3, (a4EmbS s i * a4EmbS s (i + 1)) ^ 3 = 1 := fun i ↦ by
    rcases zmod3_cases i with rfl | rfl | rfl
    · refine conj_cubed (t := s 3) ?_ (by simpa [z5_arith] using hsc 0)
      rw [zero_add, a4EmbS_zero, a4EmbS_one, hsi 3]; simp only [mul_assoc, shift_l (hc 0 3)]
    · refine conj_cubed (t := s 4 * s 1) ?_ (by simpa [sub_eq_add_neg, z5_arith] using hsc 3)
      rw [z3_arith.2.2.1, a4EmbS_one, a4EmbS_two, hba.2.2, hba.1, mul_inv_rev, hsi 1, hsi 4]
      simp only [mul_assoc]; congr 1; rw [shift_l (hc 2 4).symm, shift_l (hc 1 4).symm,
        (hc 2 4).symm, hbr hba.1.symm, shift_l (hc 1 3).symm]
    · refine conj_cubed (t := s 2) ?_ (by simpa [sub_self] using hsc 1)
      rw [z3_arith.2.2.2.1, a4EmbS_two, a4EmbS_zero, hba.1, hsi 2]; simp only [mul_assoc, hc 0 2]
  have hsi_sub : ∀ i : ZMod 3, (a4EmbS s i * a4EmbS s (i - 1)) ^ 3 = 1 := fun i ↦
    sub_cubed (hsi_sq i) (hsi_sq (i - 1)) (by simpa using hsi_add (i - 1))
  let si := σ * ι; let s3i := σ ^ 3 * ι
  have hsio (i : ZMod 5) : si * s i = s (1 - i) * si := by
    dsimp [si]; rw [mul_assoc, hιs, ← mul_assoc, hσs, mul_assoc]; congr 2; ring
  have hs3io (i : ZMod 5) : s3i * s i = s (3 - i) * s3i := by
    dsimp [s3i]; simp only [pow_three, mul_assoc, hιs, shift_l (hσs _)]
    congr 2; rw [sub_eq_add_neg]; ring
  have hs3i_sh (i : ZMod 5) (x : G) := shift_l (hs3io i) x
  have hsiv : si * s 4 = s 2 * si ∧ si * s 3 = s 3 * si ∧ si * s 2 = s 4 * si ∧
      s3i * s 4 = s 4 * s3i := by
    rw [hsio 4, hsio 3, hsio 2, hs3io 4]; simp [sub_eq_add_neg, z5_arith]
  have hs3io_sq : s3i * s3i = 1 := by
    dsimp [s3i]; nth_rw 1 [sig_pow_iota hσι 3]; simp [mul_assoc, mul_self_sq1 hι2]
  have hw1_s (i : ZMod 3) : a4EmbW1 ι * a4EmbS s i = a4EmbS s (-i) * a4EmbW1 ι := by
    rcases zmod3_cases i with rfl | rfl | rfl <;> simp only [a4EmbW1_def, neg_zero, z3_arith,
      a4EmbS_zero, a4EmbS_one, a4EmbS_two, mul_assoc, shift_l (hιs _), hιs, z5_arith, hbr hba.1,
      hbr hba.2.2]
  have hr_sq : a4EmbR s σ ι ^ 2 = 1 := by
    change (s3i * s 4) ^ 2 = 1
    rw [sq, mul_assoc, shift_l hsiv.2.2.2.symm, ← mul_assoc s3i, hs3io_sq, one_mul, hss 4]
  have hr_inv := mul_self_sq1 hr_sq
  have hr_s (i : ZMod 3) : a4EmbR s σ ι * a4EmbS s i = a4EmbS s (1 - i) * a4EmbR s σ ι := by
    have hr0 : a4EmbR s σ ι * a4EmbS s 0 = a4EmbS s 1 * a4EmbR s σ ι := by
      change (s3i * s 4) * a4EmbS s 0 = a4EmbS s 1 * (s3i * s 4); rw [a4EmbS_zero, a4EmbS_one,
        hba.2.2]; simp only [mul_assoc, hsiv.2.2.2, cancel_l (hss 4), hs3io 0, z5_arith]
    rcases zmod3_cases i with rfl | rfl | rfl
    · exact hr0
    · rw [sub_self]; exact conj_inv hr_inv hr0
    · change (s3i * s 4) * a4EmbS s 2 = a4EmbS s (1 - 2) * (s3i * s 4)
      rw [z3_arith.2.2.2.2, a4EmbS_two, hba.1]; simp only [mul_assoc, shift_l (hc 2 4).symm,
        shift_l (hc 1 4).symm, (hc 2 4).symm, hs3i_sh, sub_eq_add_neg, z5_arith, hbr hba.1]
  have hr_w1 : a4EmbR s σ ι * a4EmbW1 ι = a4EmbW0 s σ ι * a4EmbR s σ ι := by
    have h4ι : s 4 * ι = ι * s 1 := z5_arith.2.2.2.1 ▸ (conj_inv (mul_self_sq1 hι2) (hιs 4)).symm
    have hsig : s3i * ι = si * s3i := by
      dsimp [si, s3i]; rw [mul_assoc, mul_self_sq1 hι2, mul_one, sig_pow_iota hσι 3,
        mul_assoc σ, ← mul_assoc ι, mul_self_sq1 hι2, one_mul, inv_pow, eq_mul_inv_iff_mul_eq,
        ← pow_add, show (3 + 3 : ℕ) = 1 + 5 by rfl, pow_add, pow_one, hσ5, mul_one]
    change (s3i * s 4) * a4EmbW1 ι = (si * s 2 * s 4) * (s3i * s 4)
    rw [a4EmbW1_def, mul_assoc s3i, h4ι, ← mul_assoc s3i, hsig]
    simp only [mul_assoc, hsiv.2.2.2, cancel_l (hss 4), hs3io 1, sub_eq_add_neg, z5_arith]
  have hr_w0 := conj_inv hr_inv hr_w1; have hw0_eq := conj_eq_of_sq1 hr_sq hr_w1
  have hw0_sq : a4EmbW0 s σ ι ^ 2 = 1 := by
    rw [hw0_eq, sq]
    simp only [mul_assoc, cancel_l hr_inv, a4EmbW1_def, cancel_l (mul_self_sq1 hι2), hr_inv]
  have hw0_s (i : ZMod 3) : a4EmbW0 s σ ι * a4EmbS s i = a4EmbS s (2 - i) * a4EmbW0 s σ ι := by
    rw [hw0_eq]; simp only [mul_assoc]; rw [hr_s i, shift_l (hw1_s _), shift_l (hr_s _),
      show (1 - -(1 - i) : ZMod 3) = 2 - i by ring]
  have hmu_sq : a4EmbMu0 s ^ 2 = 1 ∧ a4EmbMu1 s ^ 2 = 1 := by
    simp only [a4EmbMu0_def, a4EmbMu1_def, sq, mul_assoc, cancel_l (hss _), hss, and_self]
  have hr_mu1 : a4EmbR s σ ι * a4EmbMu1 s = a4EmbMu0 s * a4EmbR s σ ι := by
    change (s3i * s 4) * a4EmbMu1 s = a4EmbMu0 s * (s3i * s 4)
    simp only [a4EmbMu1_def, a4EmbMu0_def, mul_assoc, hsiv.2.2.2, cancel_l (hss 4), hs3i_sh,
      hs3io, sub_self, sub_eq_add_neg, z5_arith, hbr (by simpa using hb 0)]
  have hr_mu0 := conj_inv hr_inv hr_mu1
  have hmu1_s (i : ZMod 3) : Commute (a4EmbMu1 s) (a4EmbS s i) := by
    rw [commute_iff_eq, a4EmbMu1_def]; rcases zmod3_cases i with rfl | rfl | rfl
    · rw [a4EmbS_zero]; simp only [mul_assoc]
      rw [(hc 0 2).symm, shift_l (hc 0 3).symm, shift_l (hc 0 2).symm]
    · rw [a4EmbS_one, hba.2.1]; simp only [mul_assoc, cancel_l (hss 3), shift_l (hc 2 4)]
    · rw [a4EmbS_two, hba.1]; simp only [mul_assoc, cancel_l (hss 2), shift_l (hc 1 3).symm]
  have hmu1_w0 : Commute (a4EmbMu1 s) (a4EmbW0 s σ ι) := by
    change Commute (a4EmbMu1 s) (si * s 2 * s 4); rw [commute_iff_eq, a4EmbMu1_def,
      show si * s 2 * s 4 = s 2 * s 4 * si by
        rw [hsiv.2.2.1, mul_assoc (s 4), hsiv.1, ← mul_assoc, (hc 2 4).symm]]
    simp only [mul_assoc, cancel_l (hss 2), shift_l hsiv.2.2.1, shift_l hsiv.2.1, hsiv.2.2.1,
      cancel_l (hss 4)]
  have hmu1_w1 : Commute (a4EmbMu1 s) (a4EmbW1 ι) := by
    rw [commute_iff_eq, a4EmbMu1_def, a4EmbW1_def]; nth_rw 2 [hba.2.1]
    simp only [mul_assoc, shift_l (hιs _), hιs, z5_arith]
  have hmu0_eq := conj_eq_of_sq1 hr_sq hr_mu1
  have hconj {x y : G} (hxy : a4EmbR s σ ι * x = y * a4EmbR s σ ι) (hc : Commute (a4EmbMu1 s) y) :
      Commute (a4EmbMu0 s) x := by
    rw [commute_iff_eq, hmu0_eq, mul_assoc (_ * _), hxy, ← mul_assoc (_ * _) y, mul_assoc _ _ y,
      hc.eq, ← mul_assoc _ y, conj_inv hr_inv hxy]; simp only [mul_assoc]
  exact ⟨hsi_sq, hsi_add, hsi_sub, hw0_sq, hι2, hw0_s, hw1_s, hr_sq, hr_s, hr_w0, hr_w1,
    hmu_sq.1, hmu_sq.2, hr_mu0, hr_mu1, fun i ↦ hconj (hr_s i) (hmu1_s (1 - i)), hmu1_s,
    hconj hr_w0 hmu1_w1, hconj hr_w1 hmu1_w0, hmu1_w0, hmu1_w1⟩
end AbstractEmbedding

section RatFuncA4Field
/-- Ambient field $K({\bm u}_0,\dots,{\bm u}_4,{\bm f}_1^{(2)},{\bm f}_1^{(3)})$. -/
abbrev RatFuncA4 (K : Type*) [Field K] : Type _ := FractionRing (MvPolynomial (Fin 5 ⊕ Fin 2) K)
/-- Twelfth-root parameter coordinate ${\bm u}_i$ ($i \in \mathrm{Fin}\ 5$) in `RatFuncA4 K`. -/
noncomputable def a4ParamU (K : Type*) [Field K] (i : Fin 5) : RatFuncA4 K :=
  RatFunc.mvX K (.inl i)
/-- Definitional expansion of `a4ParamU`. -/
theorem a4ParamU_def (K : Type*) [Field K] (i : Fin 5) : a4ParamU K i =
    RatFunc.mvX K (.inl i) := by rfl
/-- Nonvanishing of `a4ParamU K i`. -/
@[simp] theorem a4ParamU_ne_zero {K : Type*} [Field K] (i : Fin 5) : a4ParamU K i ≠ 0 := by
  rw [a4ParamU_def]; exact RatFunc.mvX_ne_zero (K := K) (σ := Fin 5 ⊕ Fin 2) (.inl i)
/-- Parameter coordinate ${\bm a}_i = {\bm u}_i^{12}$ in `RatFuncA4 K`. -/
noncomputable def a4ParamA (K : Type*) [Field K] (i : Fin 5) : RatFuncA4 K :=
  RatFunc.mvX K (.inl i) ^ 12
/-- Definitional expansion of `a4ParamA`. -/
theorem a4ParamA_def (K : Type*) [Field K] (i : Fin 5) : a4ParamA K i =
    RatFunc.mvX K (.inl i) ^ 12 := by rfl
/-- Relation ${\bm a}_i = {\bm u}_i^{12}$. -/
theorem a4ParamA_eq_u_pow (K : Type*) [Field K] (i : Fin 5) :
    a4ParamA K i = a4ParamU K i ^ 12 := by rw [a4ParamA_def, a4ParamU_def]
/-- Nonvanishing of `a4ParamA K i`. -/
@[simp] theorem a4ParamA_ne_zero {K : Type*} [Field K] (i : Fin 5) : a4ParamA K i ≠ 0 := by
  rw [a4ParamA_eq_u_pow]; exact pow_ne_zero 12 (a4ParamU_ne_zero i)
/-- Product parameter ${\bm q} = \prod_{i=0}^4 {\bm a}_i$ in `RatFuncA4 K`. -/
noncomputable def a4ParamQ (K : Type*) [Field K] : RatFuncA4 K := ∏ i : Fin 5, a4ParamA K i
/-- Definitional expansion of `a4ParamQ`. -/
theorem a4ParamQ_def (K : Type*) [Field K] : a4ParamQ K = ∏ i : Fin 5, a4ParamA K i := by rfl
/-- Nonvanishing of `a4ParamQ K`. -/
@[simp] theorem a4ParamQ_ne_zero {K : Type*} [Field K] : a4ParamQ K ≠ 0 := by
  rw [a4ParamQ_def]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ a4ParamA_ne_zero i
/-- Dependent coordinate ${\bm f}_1^{(2)}$ in `RatFuncA4 K`. -/
noncomputable def a4ParamF2 (K : Type*) [Field K] : RatFuncA4 K := RatFunc.mvX K (.inr 0)
/-- Definitional expansion of `a4ParamF2`. -/
theorem a4ParamF2_def (K : Type*) [Field K] : a4ParamF2 K = RatFunc.mvX K (.inr 0) := by rfl
/-- Nonvanishing of `a4ParamF2 K`. -/
@[simp] theorem a4ParamF2_ne_zero {K : Type*} [Field K] : a4ParamF2 K ≠ 0 := by
  rw [a4ParamF2_def]; exact RatFunc.mvX_ne_zero (K := K) (σ := Fin 5 ⊕ Fin 2) (.inr 0)
/-- Dependent coordinate ${\bm f}_1^{(3)}$ in `RatFuncA4 K`. -/
noncomputable def a4ParamF3 (K : Type*) [Field K] : RatFuncA4 K := RatFunc.mvX K (.inr 1)
/-- Definitional expansion of `a4ParamF3`. -/
theorem a4ParamF3_def (K : Type*) [Field K] : a4ParamF3 K = RatFunc.mvX K (.inr 1) := by rfl
/-- Nonvanishing of `a4ParamF3 K`. -/
@[simp] theorem a4ParamF3_ne_zero {K : Type*} [Field K] : a4ParamF3 K ≠ 0 := by
  rw [a4ParamF3_def]; exact RatFunc.mvX_ne_zero (K := K) (σ := Fin 5 ⊕ Fin 2) (.inr 1)
/-- Extensionality for $K$-algebra automorphisms of `RatFuncA4 K` on coordinates. -/
theorem ratFuncA4_algEquiv_ext {K : Type*} [Field K] {φ ψ : RatFuncA4 K ≃ₐ[K] RatFuncA4 K}
    (hu : ∀ j : Fin 5, φ (a4ParamU K j) = ψ (a4ParamU K j)) (hf2 : φ (a4ParamF2 K) =
    ψ (a4ParamF2 K)) (hf3 : φ (a4ParamF3 K) = ψ (a4ParamF3 K)) : φ = ψ :=
  RatFunc.mvRatFunc_algEquiv_ext fun
    | .inl j => by simpa [a4ParamU_def] using hu j
    | .inr k => by fin_cases k <;> [simpa [a4ParamF2_def] using hf2;
        simpa [a4ParamF3_def] using hf3]
end RatFuncA4Field

section WeylA4Automorphisms
private noncomputable abbrev pX {K : Type*} [Field K] (v : Fin 5 ⊕ Fin 2) :=
  (MvPolynomial.X v : MvPolynomial (Fin 5 ⊕ Fin 2) K)
private noncomputable abbrev a4Poly (K : Type*) [Field K] :=
  algebraMap (MvPolynomial (Fin 5 ⊕ Fin 2) K) (RatFuncA4 K)
@[simp] private theorem a4Poly_X {K : Type*} [Field K] (v : Fin 5 ⊕ Fin 2) :
    a4Poly K (pX v) = RatFunc.mvX K v := rfl
private def fin5Z (i : ZMod 5) : Fin 5 := ⟨i.val, i.val_lt⟩
private theorem cast_fin5Z (i : ZMod 5) : ((fin5Z i).1 : ZMod 5) = i := ZMod.natCast_zmod_val i
private theorem fin5Z_cast (j : Fin 5) : fin5Z (j.1 : ZMod 5) = j :=
  Fin.ext (ZMod.val_natCast_of_lt j.2)
private noncomputable def a4UZ (K : Type*) [Field K] (i : ZMod 5) := a4ParamU K (fin5Z i)
private theorem a4UZ_nz {K : Type*} [Field K] (i : ZMod 5) : a4UZ K i ≠ 0 := a4ParamU_ne_zero _
private theorem a4ParamU_eq_a4UZ {K : Type*} [Field K] (j : Fin 5) :
    a4ParamU K j = a4UZ K (j.1 : ZMod 5) := by rw [a4UZ, fin5Z_cast]
private theorem zmod5_cases (x : ZMod 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  revert x; decide
private noncomputable def a4InvolEquiv {K : Type*} [Field K]
    (num den : Fin 5 ⊕ Fin 2 → MvPolynomial (Fin 5 ⊕ Fin 2) K)
    (hden : ∀ v, RatFunc.mvEvalHom (fun w ↦ a4Poly K (num w) / a4Poly K (den w)) (den v) ≠ 0)
    (hinv : ∀ v, RatFunc.mvEvalHom (fun w ↦ a4Poly K (num w) / a4Poly K (den w)) (num v) /
      RatFunc.mvEvalHom (fun w ↦ a4Poly K (num w) / a4Poly K (den w)) (den v) = RatFunc.mvX K v) :
    RatFuncA4 K ≃ₐ[K] RatFuncA4 K :=
  RatFunc.mvRatFuncAlgEquiv _ _ num den num den (fun _ ↦ rfl) (fun _ ↦ rfl) hden hden hinv hinv
private theorem a4InvolEquiv_X {K : Type*} [Field K]
    {num den : Fin 5 ⊕ Fin 2 → MvPolynomial (Fin 5 ⊕ Fin 2) K} {hden hinv} (v : Fin 5 ⊕ Fin 2) :
    a4InvolEquiv num den hden hinv (RatFunc.mvX K v) = a4Poly K (num v) / a4Poly K (den v) :=
  RatFunc.mvRatFuncAlgEquiv_apply_X _ _ _ _ _ _ _ _ _ _ _ _ v
private noncomputable def s4Num (K : Type*) [Field K] (i : ZMod 5) :
    Fin 5 ⊕ Fin 2 → MvPolynomial (Fin 5 ⊕ Fin 2) K
  | .inl j => if (j.1 : ZMod 5) = i then 1 else if (j.1 : ZMod 5) = i + 1 ∨ (j.1 : ZMod 5) =
      i - 1 then pX (.inl (fin5Z i)) * pX (.inl j) else pX (.inl j)
  | .inr k => pX (.inr k)
private noncomputable def s4Den (K : Type*) [Field K] (i : ZMod 5) :
    Fin 5 ⊕ Fin 2 → MvPolynomial (Fin 5 ⊕ Fin 2) K
  | .inl j => if (j.1 : ZMod 5) = i then pX (.inl (fin5Z i)) else 1 | .inr _ => 1
private noncomputable abbrev s4V (K : Type*) [Field K] (i : ZMod 5) (w : Fin 5 ⊕ Fin 2) :=
  a4Poly K (s4Num K i w) / a4Poly K (s4Den K i w)
private theorem s4_den_ne {K : Type*} [Field K] (i : ZMod 5) (v : Fin 5 ⊕ Fin 2) :
    RatFunc.mvEvalHom (s4V K i) (s4Den K i v) ≠ 0 := by cases v with
  | inr _ => simp [s4Den]
  | inl j => by_cases hji : (j.1 : ZMod 5) = i <;> simp [s4V, s4Den, s4Num, hji, cast_fin5Z]
private theorem s4_inv_eval {K : Type*} [Field K] (i : ZMod 5) (v : Fin 5 ⊕ Fin 2) :
    RatFunc.mvEvalHom (s4V K i) (s4Num K i v) / RatFunc.mvEvalHom (s4V K i) (s4Den K i v) =
      RatFunc.mvX K v := by cases v with
  | inr _ => simp [s4V, s4Num, s4Den]
  | inl j =>
    by_cases h : (j.1 : ZMod 5) = i
    · rw [show j = fin5Z i by rw [← fin5Z_cast j, h]]; simp [s4V, s4Num, s4Den, cast_fin5Z]
    · by_cases a : (j.1 : ZMod 5) = i + 1 ∨ (j.1 : ZMod 5) = i - 1 <;>
        simp [s4V, s4Num, s4Den, h, a, cast_fin5Z]
/-- Birational automorphism $s_i$ fixing ${\bm f}_1^{(2)}, {\bm f}_1^{(3)}$. -/
noncomputable def a4S (K : Type*) [Field K] (i : ZMod 5) : RatFuncA4 K ≃ₐ[K] RatFuncA4 K :=
  a4InvolEquiv (s4Num K i) (s4Den K i) (s4_den_ne i) (s4_inv_eval i)
/-- Coordinate evaluation of `a4S` on `a4ParamU`. -/
@[simp] theorem a4S_apply_u (K : Type*) [Field K] (i : ZMod 5) (j : Fin 5) :
    a4S K i (a4ParamU K j) = if (j.1 : ZMod 5) = i then (a4ParamU K ⟨i.val, i.val_lt⟩)⁻¹
      else if (j.1 : ZMod 5) = i + 1 ∨ (j.1 : ZMod 5) = i - 1 then
        a4ParamU K ⟨i.val, i.val_lt⟩ * a4ParamU K j else a4ParamU K j := by
  rw [a4ParamU_def, a4S, a4InvolEquiv_X]
  split_ifs with h1 h2 <;> simp [s4Num, s4Den, a4ParamU_def, fin5Z, *]
/-- Coordinate evaluation of `a4S` on `a4ParamF2`. -/
@[simp] theorem a4S_apply_f2 (K : Type*) [Field K] (i : ZMod 5) : a4S K i (a4ParamF2 K) =
    a4ParamF2 K := by rw [a4ParamF2_def, a4S, a4InvolEquiv_X]; simp [s4Num, s4Den]
/-- Coordinate evaluation of `a4S` on `a4ParamF3`. -/
@[simp] theorem a4S_apply_f3 (K : Type*) [Field K] (i : ZMod 5) : a4S K i (a4ParamF3 K) =
    a4ParamF3 K := by rw [a4ParamF3_def, a4S, a4InvolEquiv_X]; simp [s4Num, s4Den]
/-- Coordinate characterization of `a4S`. -/
theorem a4S_def (K : Type*) [Field K] (i : ZMod 5) : (∀ j : Fin 5, a4S K i (a4ParamU K j) =
    if (j.1 : ZMod 5) = i then (a4ParamU K ⟨i.val, i.val_lt⟩)⁻¹ else if (j.1 : ZMod 5) = i + 1 ∨
    (j.1 : ZMod 5) = i - 1 then a4ParamU K ⟨i.val, i.val_lt⟩ * a4ParamU K j else a4ParamU K j) ∧
    a4S K i (a4ParamF2 K) = a4ParamF2 K ∧ a4S K i (a4ParamF3 K) = a4ParamF3 K :=
  ⟨a4S_apply_u K i, a4S_apply_f2 K i, a4S_apply_f3 K i⟩
private def shift5Equiv : Fin 5 ≃ Fin 5 :=
  ⟨fun j ↦ ⟨(j.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩, fun j ↦ ⟨(j.1 + 4) % 5, Nat.mod_lt _
    (by decide)⟩, fun j ↦ by fin_cases j <;> decide, fun j ↦ by fin_cases j <;> decide⟩
private theorem shift5_zmod (j : Fin 5) : ((shift5Equiv j).1 : ZMod 5) = (j.1 : ZMod 5) + 1 := by
  fin_cases j <;> decide
/-- Cyclic shift $\sigma$ sending ${\bm u}_j \mapsto {\bm u}_{j+1}$ and fixing $f$-vars. -/
noncomputable def a4Sigma (K : Type*) [Field K] : RatFuncA4 K ≃ₐ[K] RatFuncA4 K :=
  RatFunc.mvRenameAlgEquiv K (Equiv.sumCongr shift5Equiv (Equiv.refl (Fin 2)))
/-- Coordinate evaluation of `a4Sigma` on `a4ParamU`. -/
@[simp] theorem a4Sigma_apply_u (K : Type*) [Field K] (j : Fin 5) :
    a4Sigma K (a4ParamU K j) = a4ParamU K ⟨(j.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ := by
  rw [a4ParamU_def, a4Sigma, RatFunc.mvRenameAlgEquiv_apply_X]; rfl
/-- Coordinate evaluation of `(a4Sigma K)⁻¹` on `a4ParamU`. -/
theorem a4Sigma_inv_apply_u (K : Type*) [Field K] (j : Fin 5) :
    (a4Sigma K)⁻¹ (a4ParamU K j) = a4ParamU K ⟨(j.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩ := by
  change (a4Sigma K).symm (a4ParamU K j) = _; rw [AlgEquiv.symm_apply_eq, a4Sigma_apply_u]
  congr 1; fin_cases j <;> decide
/-- Coordinate evaluation of `a4Sigma` on `a4ParamF2`. -/
@[simp] theorem a4Sigma_apply_f2 (K : Type*) [Field K] : a4Sigma K (a4ParamF2 K) =
    a4ParamF2 K := by rw [a4ParamF2_def, a4Sigma, RatFunc.mvRenameAlgEquiv_apply_X]; rfl
/-- Coordinate evaluation of `a4Sigma` on `a4ParamF3`. -/
@[simp] theorem a4Sigma_apply_f3 (K : Type*) [Field K] : a4Sigma K (a4ParamF3 K) =
    a4ParamF3 K := by rw [a4ParamF3_def, a4Sigma, RatFunc.mvRenameAlgEquiv_apply_X]; rfl
/-- Coordinate characterization of `a4Sigma`. -/
theorem a4Sigma_def (K : Type*) [Field K] : (∀ j : Fin 5, a4Sigma K (a4ParamU K j) =
    a4ParamU K ⟨(j.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩) ∧ a4Sigma K (a4ParamF2 K) =
    a4ParamF2 K ∧ a4Sigma K (a4ParamF3 K) = a4ParamF3 K :=
  ⟨a4Sigma_apply_u K, a4Sigma_apply_f2 K, a4Sigma_apply_f3 K⟩
private def neg5 (j : Fin 5) : Fin 5 := ⟨(5 - j.1) % 5, Nat.mod_lt _ (by decide)⟩
private theorem neg5_neg5 (j : Fin 5) : neg5 (neg5 j) = j := by fin_cases j <;> decide
private theorem neg5_zmod (j : Fin 5) : ((neg5 j).1 : ZMod 5) = -(j.1 : ZMod 5) := by
  fin_cases j <;> decide
private noncomputable def iota4Num (K : Type*) [Field K] :
    Fin 5 ⊕ Fin 2 → MvPolynomial (Fin 5 ⊕ Fin 2) K | .inl _ => 1 | .inr k => pX (.inr k)
private noncomputable def iota4Den (K : Type*) [Field K] :
    Fin 5 ⊕ Fin 2 → MvPolynomial (Fin 5 ⊕ Fin 2) K | .inl j => pX (.inl (neg5 j)) | .inr _ => 1
/-- Reflection $\iota$ sending ${\bm u}_j \mapsto {\bm u}_{-j}^{-1}$ and fixing $f$-vars. -/
noncomputable def a4Iota (K : Type*) [Field K] : RatFuncA4 K ≃ₐ[K] RatFuncA4 K :=
  a4InvolEquiv (iota4Num K) (iota4Den K)
    (fun | .inl _ => by simp [iota4Den, iota4Num] | .inr _ => by simp [iota4Den])
    (fun | .inl j => by simp [iota4Num, iota4Den, neg5_neg5]
         | .inr _ => by simp [iota4Num, iota4Den])
/-- Coordinate evaluation of `a4Iota` on `a4ParamU`. -/
@[simp] theorem a4Iota_apply_u (K : Type*) [Field K] (j : Fin 5) :
    a4Iota K (a4ParamU K j) = (a4ParamU K ⟨(5 - j.1) % 5, Nat.mod_lt _ (by decide)⟩)⁻¹ := by
  rw [a4ParamU_def, a4Iota, a4InvolEquiv_X]; simp [iota4Num, iota4Den, a4ParamU_def, neg5]
/-- Coordinate evaluation of `a4Iota` on `a4ParamF2`. -/
@[simp] theorem a4Iota_apply_f2 (K : Type*) [Field K] : a4Iota K (a4ParamF2 K) =
    a4ParamF2 K := by rw [a4ParamF2_def, a4Iota, a4InvolEquiv_X]; simp [iota4Num, iota4Den]
/-- Coordinate evaluation of `a4Iota` on `a4ParamF3`. -/
@[simp] theorem a4Iota_apply_f3 (K : Type*) [Field K] : a4Iota K (a4ParamF3 K) =
    a4ParamF3 K := by rw [a4ParamF3_def, a4Iota, a4InvolEquiv_X]; simp [iota4Num, iota4Den]
/-- Coordinate characterization of `a4Iota`. -/
theorem a4Iota_def (K : Type*) [Field K] : (∀ j : Fin 5, a4Iota K (a4ParamU K j) =
    (a4ParamU K ⟨(5 - j.1) % 5, Nat.mod_lt _ (by decide)⟩)⁻¹) ∧ a4Iota K (a4ParamF2 K) =
    a4ParamF2 K ∧ a4Iota K (a4ParamF3 K) = a4ParamF3 K :=
  ⟨a4Iota_apply_u K, a4Iota_apply_f2 K, a4Iota_apply_f3 K⟩
private theorem a4S_uZ_tuple {K : Type*} [Field K] (i : ZMod 5) :
    a4S K i (a4UZ K i) = (a4UZ K i)⁻¹ ∧ a4S K i (a4UZ K (i + 1)) = a4UZ K i * a4UZ K (i + 1) ∧
    a4S K i (a4UZ K (i + 2)) = a4UZ K (i + 2) ∧ a4S K i (a4UZ K (i + 3)) = a4UZ K (i + 3) ∧
    a4S K i (a4UZ K (i + 4)) = a4UZ K i * a4UZ K (i + 4) := by
  have hs (d : ZMod 5) : a4S K i (a4UZ K (i + d)) = if d = 0 then (a4UZ K i)⁻¹
      else if d = 1 ∨ d = 4 then a4UZ K i * a4UZ K (i + d) else a4UZ K (i + d) := by
    simp only [a4UZ, a4S_apply_u, cast_fin5Z, add_eq_left, add_right_inj,
      show i + d = i - 1 ↔ d = 4 by rw [sub_eq_add_neg, z5_arith.1]; exact add_right_inj i]; rfl
  have hne : (1 : ZMod 5) ≠ 0 ∧ (2 : ZMod 5) ≠ 0 ∧ (2 : ZMod 5) ≠ 1 ∧ (2 : ZMod 5) ≠ 4 ∧
      (3 : ZMod 5) ≠ 0 ∧ (3 : ZMod 5) ≠ 1 ∧ (3 : ZMod 5) ≠ 4 ∧ (4 : ZMod 5) ≠ 0 := by decide
  refine ⟨by simpa using hs 0, by simpa [hne] using hs 1, by simpa [hne] using hs 2,
    by simpa [hne] using hs 3, by simpa [hne] using hs 4⟩
private theorem a4Sigma_apply_uZ {K : Type*} [Field K] (k : ZMod 5) : a4Sigma K (a4UZ K k) =
    a4UZ K (k + 1) := (a4Sigma_apply_u K (fin5Z k)).trans <|
  (a4ParamU_eq_a4UZ (shift5Equiv (fin5Z k))).trans (by rw [shift5_zmod, cast_fin5Z])
private theorem a4Iota_apply_uZ {K : Type*} [Field K] (k : ZMod 5) : a4Iota K (a4UZ K k) =
    (a4UZ K (-k))⁻¹ := (a4Iota_apply_u K (fin5Z k)).trans <| congrArg (·⁻¹)
  ((a4ParamU_eq_a4UZ (neg5 (fin5Z k))).trans (by rw [neg5_zmod, cast_fin5Z]))
private theorem ratFuncA4_uZ_ext {K : Type*} [Field K] {φ ψ : RatFuncA4 K ≃ₐ[K] RatFuncA4 K}
    (i : ZMod 5) (h0 : φ (a4UZ K i) = ψ (a4UZ K i))
    (h1 : φ (a4UZ K (i + 1)) = ψ (a4UZ K (i + 1))) (h2 : φ (a4UZ K (i + 2)) = ψ (a4UZ K (i + 2)))
    (h3 : φ (a4UZ K (i + 3)) = ψ (a4UZ K (i + 3))) (h4 : φ (a4UZ K (i + 4)) = ψ (a4UZ K (i + 4)))
    (hf2 : φ (a4ParamF2 K) = ψ (a4ParamF2 K)) (hf3 : φ (a4ParamF3 K) = ψ (a4ParamF3 K)) :
    φ = ψ := ratFuncA4_algEquiv_ext (fun j ↦ by
  rw [a4ParamU_eq_a4UZ]; rcases zmod5_cases ((j.1 : ZMod 5) - i) with h | h | h | h | h <;>
    rw [show (j.1 : ZMod 5) = i + ((j.1 : ZMod 5) - i) by ring, h] <;>
    first | simpa using h0 | exact h1 | exact h2 | exact h3 | exact h4) hf2 hf3
/-- Each `a4S K i` is an involution. -/
theorem a4S_sq (K : Type*) [Field K] (i : ZMod 5) : a4S K i ^ 2 = 1 := by
  refine ratFuncA4_uZ_ext i ?_ ?_ ?_ ?_ ?_ (by simp [sq]) (by simp [sq]) <;>
    simp only [sq, AlgEquiv.mul_apply, AlgEquiv.one_apply, a4S_uZ_tuple, map_mul, map_inv₀] <;>
    field_simp [a4UZ_nz]
/-- Braid relation $(s_i s_{i+1})^3 = 1$ for `a4S`. -/
theorem a4S_mul_add_one_cubed (K : Type*) [Field K] (i : ZMod 5) :
    (a4S K i * a4S K (i + 1)) ^ 3 = 1 := by
  let S := a4S K i * a4S K (i + 1)
  have ht := a4S_uZ_tuple (K := K) (i + 1); simp only [add_assoc, z5_arith, add_zero] at ht
  have hS : S (a4UZ K i) = a4UZ K (i + 1) ∧ S (a4UZ K (i + 1)) = (a4UZ K i * a4UZ K (i + 1))⁻¹ ∧
      S (a4UZ K (i + 2)) = a4UZ K i * a4UZ K (i + 1) * a4UZ K (i + 2) ∧ S (a4UZ K (i + 3)) =
      a4UZ K (i + 3) ∧ S (a4UZ K (i + 4)) = a4UZ K i * a4UZ K (i + 4) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [S, AlgEquiv.mul_apply, ht, a4S_uZ_tuple, map_mul,
      map_inv₀, mul_assoc]; field_simp [a4UZ_nz]
  refine ratFuncA4_uZ_ext i ?_ ?_ ?_ ?_ ?_ (by simp [pow_three]) (by simp [pow_three]) <;>
    simp only [pow_three, AlgEquiv.mul_apply, AlgEquiv.one_apply] <;>
    change S (S (S _)) = _ <;> simp only [hS, map_mul, map_inv₀] <;> field_simp [a4UZ_nz]
/-- Non-adjacent reflections `a4S K i` and `a4S K j` commute. -/
theorem a4S_commute_of_nonadj (K : Type*) [Field K] (i j : ZMod 5)
    (h0 : j ≠ i) (h1 : j ≠ i + 1) (hm1 : j ≠ i - 1) : Commute (a4S K i) (a4S K j) := by
  have h2 (a : ZMod 5) : Commute (a4S K a) (a4S K (a + 2)) := by
    have ht := a4S_uZ_tuple (K := K) (a + 2); simp only [add_assoc, z5_arith, add_zero] at ht
    rw [commute_iff_eq]; refine ratFuncA4_uZ_ext a ?_ ?_ ?_ ?_ ?_ (by simp) (by simp) <;>
      simp only [AlgEquiv.mul_apply, a4S_uZ_tuple, ht, map_mul, map_inv₀, mul_comm, mul_assoc]
  rcases (by revert i j h0 h1 hm1; decide : j = i + 2 ∨ j = i + 3) with rfl | rfl
  · exact h2 i
  · simpa [add_assoc, z5_arith] using (h2 (i + 3)).symm
/-- Cyclic order relation $\sigma^5 = 1$ for `a4Sigma`. -/
theorem a4Sigma_pow_five (K : Type*) [Field K] : a4Sigma K ^ 5 = 1 := by
  refine ratFuncA4_algEquiv_ext (fun j ↦ ?_) ?_ ?_ <;>
    simp [pow_succ, a4ParamU_eq_a4UZ, AlgEquiv.mul_apply, a4Sigma_apply_uZ, add_assoc, z5_arith]
/-- Conjugation relation $\sigma s_i = s_{i+1} \sigma$ for `a4Sigma` and `a4S`. -/
theorem a4Sigma_mul_a4S (K : Type*) [Field K] (i : ZMod 5) :
    a4Sigma K * a4S K i = a4S K (i + 1) * a4Sigma K := by
  have hz (k : ZMod 5) : i + k + 1 = (i + 1) + k := add_right_comm i k 1
  refine ratFuncA4_uZ_ext i ?_ ?_ ?_ ?_ ?_ (by simp) (by simp) <;>
    simp only [AlgEquiv.mul_apply, a4S_uZ_tuple, a4Sigma_apply_uZ, map_mul, map_inv₀, hz]
/-- Involution relation $\iota^2 = 1$ for `a4Iota`. -/
theorem a4Iota_sq (K : Type*) [Field K] : a4Iota K ^ 2 = 1 :=
  ratFuncA4_algEquiv_ext (fun j ↦ by simp [a4ParamU_eq_a4UZ, sq, AlgEquiv.mul_apply,
    a4Iota_apply_uZ]) (by simp [sq]) (by simp [sq])
/-- Conjugation relation $\iota s_i = s_{-i} \iota$ for `a4Iota` and `a4S`. -/
theorem a4Iota_mul_a4S (K : Type*) [Field K] (i : ZMod 5) :
    a4Iota K * a4S K i = a4S K (-i) * a4Iota K := by
  refine ratFuncA4_uZ_ext i ?_ ?_ ?_ ?_ ?_ (by simp) (by simp) <;>
    simp only [AlgEquiv.mul_apply, a4S_uZ_tuple, a4Iota_apply_uZ, map_mul, map_inv₀, mul_inv,
      neg_add, z5_arith]
/-- Semidirect relation $\sigma \iota = \iota \sigma^{-1}$ for `a4Sigma` and `a4Iota`. -/
theorem a4Sigma_mul_a4Iota (K : Type*) [Field K] :
    a4Sigma K * a4Iota K = a4Iota K * (a4Sigma K)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]; refine ratFuncA4_algEquiv_ext (fun j ↦ ?_) (by simp) (by simp)
  simp [a4ParamU_eq_a4UZ, AlgEquiv.mul_apply, a4Sigma_apply_uZ, a4Iota_apply_uZ]
/-- Embedded group relations for `a4S`, `a4Sigma`, and `a4Iota`. -/
theorem a4_remark33_group_relations (K : Type*) [Field K] :
    let s := a4EmbS (a4S K); let w0 := a4EmbW0 (a4S K) (a4Sigma K) (a4Iota K)
    let w1 := a4EmbW1 (a4Iota K); let r := a4EmbR (a4S K) (a4Sigma K) (a4Iota K)
    let μ0 := a4EmbMu0 (a4S K); let μ1 := a4EmbMu1 (a4S K)
    (∀ i : ZMod 3, s i ^ 2 = 1) ∧ (∀ i : ZMod 3, (s i * s (i + 1)) ^ 3 = 1) ∧
    (∀ i : ZMod 3, (s i * s (i - 1)) ^ 3 = 1) ∧ w0 ^ 2 = 1 ∧ w1 ^ 2 = 1 ∧
    (∀ i : ZMod 3, w0 * s i = s (2 - i) * w0) ∧ (∀ i : ZMod 3, w1 * s i = s (-i) * w1) ∧
    r ^ 2 = 1 ∧ (∀ i : ZMod 3, r * s i = s (1 - i) * r) ∧ r * w0 = w1 * r ∧
    r * w1 = w0 * r ∧ μ0 ^ 2 = 1 ∧ μ1 ^ 2 = 1 ∧ r * μ0 = μ1 * r ∧ r * μ1 = μ0 * r ∧
    (∀ i : ZMod 3, Commute μ0 (s i)) ∧ (∀ i : ZMod 3, Commute μ1 (s i)) ∧
    Commute μ0 w0 ∧ Commute μ0 w1 ∧ Commute μ1 w0 ∧ Commute μ1 w1 :=
  remark33_group_relations (a4S K) (a4Sigma K) (a4Iota K) (a4S_sq K)
    (a4S_mul_add_one_cubed K) (a4S_commute_of_nonadj K) (a4Sigma_pow_five K)
    (a4Sigma_mul_a4S K) (a4Iota_sq K) (a4Iota_mul_a4S K) (a4Sigma_mul_a4Iota K)
end WeylA4Automorphisms

section Remark33Coordinates
/-- Embedded parameter $a_0 = {\bm a}_0^{-1/6} = {\bm u}_0^{-2}$ in `RatFuncA4 K`. -/
noncomputable def a0Emb (K : Type*) [Field K] : RatFuncA4 K := (a4ParamU K 0)⁻¹ ^ 2
/-- Definitional expansion of `a0Emb`. -/
theorem a0Emb_def (K : Type*) [Field K] : a0Emb K = (a4ParamU K 0)⁻¹ ^ 2 := by rfl
/-- Embedded parameter $a_1 = {\bm a}_3^{-1/6}{\bm a}_4^{-1/6} = {\bm u}_3^{-2}{\bm u}_4^{-2}$. -/
noncomputable def a1Emb (K : Type*) [Field K] : RatFuncA4 K :=
  (a4ParamU K 3)⁻¹ ^ 2 * (a4ParamU K 4)⁻¹ ^ 2
/-- Definitional expansion of `a1Emb`. -/
theorem a1Emb_def (K : Type*) [Field K] : a1Emb K =
    (a4ParamU K 3)⁻¹ ^ 2 * (a4ParamU K 4)⁻¹ ^ 2 := by rfl
/-- Embedded parameter $a_2 = {\bm a}_1^{-1/6}{\bm a}_2^{-1/6} = {\bm u}_1^{-2}{\bm u}_2^{-2}$. -/
noncomputable def a2Emb (K : Type*) [Field K] : RatFuncA4 K :=
  (a4ParamU K 1)⁻¹ ^ 2 * (a4ParamU K 2)⁻¹ ^ 2
/-- Definitional expansion of `a2Emb`. -/
theorem a2Emb_def (K : Type*) [Field K] : a2Emb K =
    (a4ParamU K 1)⁻¹ ^ 2 * (a4ParamU K 2)⁻¹ ^ 2 := by rfl
/-- Indexed embedded parameter $a_k$ ($k \in \mathbb{Z}/3\mathbb{Z}$) in `RatFuncA4 K`. -/
noncomputable def aEmb (K : Type*) [Field K] (k : ZMod 3) : RatFuncA4 K :=
  if k = 0 then a0Emb K else if k = 1 then a1Emb K else a2Emb K
/-- Definitional expansion of `aEmb`. -/
theorem aEmb_def (K : Type*) [Field K] (k : ZMod 3) : aEmb K k =
    if k = 0 then a0Emb K else if k = 1 then a1Emb K else a2Emb K := by rfl
/-- Evaluation `aEmb K 0 = a0Emb K`. -/
@[simp] theorem aEmb_zero (K : Type*) [Field K] : aEmb K 0 = a0Emb K := by rfl
/-- Evaluation `aEmb K 1 = a1Emb K`. -/
@[simp] theorem aEmb_one (K : Type*) [Field K] : aEmb K 1 = a1Emb K := by
  rw [aEmb_def]; simp [show (1 : ZMod 3) ≠ 0 by decide]
/-- Evaluation `aEmb K 2 = a2Emb K`. -/
@[simp] theorem aEmb_two (K : Type*) [Field K] : aEmb K 2 = a2Emb K := by
  rw [aEmb_def]; simp [show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]
/-- Embedded parameter $b = -{\bm u}_0^3 {\bm u}_1^7 {\bm u}_2 {\bm u}_3^5 {\bm u}_4^{-1}$. -/
noncomputable def bEmb (K : Type*) [Field K] : RatFuncA4 K :=
  -(a4ParamU K 0 ^ 3 * a4ParamU K 1 ^ 7 * a4ParamU K 2 * a4ParamU K 3 ^ 5 * (a4ParamU K 4)⁻¹)
/-- Definitional expansion of `bEmb`. -/
theorem bEmb_def (K : Type*) [Field K] : bEmb K = -(a4ParamU K 0 ^ 3 * a4ParamU K 1 ^ 7 *
    a4ParamU K 2 * a4ParamU K 3 ^ 5 * (a4ParamU K 4)⁻¹) := by rfl
/-- Embedded parameter $c = {\bm u}_0^3 {\bm u}_1^3 {\bm u}_4^3 {\bm u}_2^{-3} {\bm u}_3^{-3}$. -/
noncomputable def cEmb (K : Type*) [Field K] : RatFuncA4 K := a4ParamU K 0 ^ 3 *
  a4ParamU K 1 ^ 3 * a4ParamU K 4 ^ 3 * (a4ParamU K 2)⁻¹ ^ 3 * (a4ParamU K 3)⁻¹ ^ 3
/-- Definitional expansion of `cEmb`. -/
theorem cEmb_def (K : Type*) [Field K] : cEmb K = a4ParamU K 0 ^ 3 * a4ParamU K 1 ^ 3 *
    a4ParamU K 4 ^ 3 * (a4ParamU K 2)⁻¹ ^ 3 * (a4ParamU K 3)⁻¹ ^ 3 := by rfl
/-- Embedded parameter $q = {\bm q}^{-1/6} = \left(\prod_{i=0}^4 {\bm u}_i\right)^{-2}$. -/
noncomputable def qEmb (K : Type*) [Field K] : RatFuncA4 K := (∏ i : Fin 5, a4ParamU K i)⁻¹ ^ 2
/-- Definitional expansion of `qEmb`. -/
theorem qEmb_def (K : Type*) [Field K] : qEmb K = (∏ i : Fin 5, a4ParamU K i)⁻¹ ^ 2 := by rfl
/-- Embedded dependent variable $f_1$ from the $A_4^{(1)}$ realization. -/
noncomputable def f1Emb (K : Type*) [Field K] : RatFuncA4 K := (a4ParamU K 0 ^ 6 *
  a4ParamU K 1 ^ 6 / a4ParamU K 2 ^ 6) * (1 - (a4ParamA K 0 * a4ParamA K 4 / (a4ParamA K 2 *
    a4ParamA K 3)) * a4ParamF2 K * a4ParamF3 K)
/-- Definitional expansion of `f1Emb`. -/
theorem f1Emb_def (K : Type*) [Field K] : f1Emb K = (a4ParamU K 0 ^ 6 * a4ParamU K 1 ^ 6 /
    a4ParamU K 2 ^ 6) * (1 - (a4ParamA K 0 * a4ParamA K 4 / (a4ParamA K 2 * a4ParamA K 3)) *
    a4ParamF2 K * a4ParamF3 K) := by rfl
/-- Embedded dependent variable $f_2$ from the $A_4^{(1)}$ realization. -/
noncomputable def f2Emb (K : Type*) [Field K] : RatFuncA4 K :=
  -(a4ParamU K 0 ^ 6 / (a4ParamU K 3 ^ 6 * a4ParamU K 4 ^ 6)) * a4ParamF3 K
/-- Definitional expansion of `f2Emb`. -/
theorem f2Emb_def (K : Type*) [Field K] : f2Emb K =
    -(a4ParamU K 0 ^ 6 / (a4ParamU K 3 ^ 6 * a4ParamU K 4 ^ 6)) * a4ParamF3 K := by rfl
/-- Nonvanishing of `a0Emb K`. -/
@[simp] theorem a0Emb_ne_zero {K : Type*} [Field K] : a0Emb K ≠ 0 := by rw [a0Emb_def]; simp
/-- Nonvanishing of `a1Emb K`. -/
@[simp] theorem a1Emb_ne_zero {K : Type*} [Field K] : a1Emb K ≠ 0 := by rw [a1Emb_def]; simp
/-- Nonvanishing of `a2Emb K`. -/
@[simp] theorem a2Emb_ne_zero {K : Type*} [Field K] : a2Emb K ≠ 0 := by rw [a2Emb_def]; simp
/-- Nonvanishing of `aEmb K k`. -/
@[simp] theorem aEmb_ne_zero {K : Type*} [Field K] (k : ZMod 3) : aEmb K k ≠ 0 := by
  rcases zmod3_cases k with rfl | rfl | rfl <;> simp
/-- Nonvanishing of `bEmb K`. -/
@[simp] theorem bEmb_ne_zero {K : Type*} [Field K] : bEmb K ≠ 0 := by rw [bEmb_def]; simp
/-- Nonvanishing of `cEmb K`. -/
@[simp] theorem cEmb_ne_zero {K : Type*} [Field K] : cEmb K ≠ 0 := by rw [cEmb_def]; simp
/-- Nonvanishing of `qEmb K`. -/
@[simp] theorem qEmb_ne_zero {K : Type*} [Field K] : qEmb K ≠ 0 := by
  rw [qEmb_def]; simp [Finset.prod_ne_zero_iff]
/-- Nonvanishing of `f2Emb K`. -/
@[simp] theorem f2Emb_ne_zero {K : Type*} [Field K] : f2Emb K ≠ 0 := by rw [f2Emb_def]; simp
/-- Nonvanishing of `f1Emb K`. -/
@[simp] theorem f1Emb_ne_zero {K : Type*} [Field K] : f1Emb K ≠ 0 := by
  rw [f1Emb_def]; refine mul_ne_zero (by simp) fun h0 ↦ ?_
  have h1 : a4Poly K (pX (.inl 2) ^ 12 * pX (.inl 3) ^ 12 -
      pX (.inl 0) ^ 12 * pX (.inl 4) ^ 12 * pX (.inr 0) * pX (.inr 1)) = 0 := by
    have hm := congrArg (· * (a4ParamA K 2 * a4ParamA K 3)) h0
    simp only [map_sub, map_mul, map_pow, a4Poly_X, a4ParamA_def, a4ParamF2_def,
      a4ParamF3_def] at hm ⊢; field_simp [RatFunc.mvX_ne_zero] at hm; linear_combination hm
  simpa using congrArg (MvPolynomial.eval fun | .inl _ => (1 : K) | .inr _ => 0)
    (IsFractionRing.injective _ (RatFuncA4 K) (h1.trans (map_zero _).symm))
/-- Fractional-exponent identity $a_0^6 = {\bm a}_0^{-1}$. -/
theorem a0Emb_pow_six (K : Type*) [Field K] : a0Emb K ^ 6 = (a4ParamA K 0)⁻¹ := by
  rw [a0Emb_def, a4ParamA_eq_u_pow, ← pow_mul, inv_pow]
/-- Fractional-exponent identity $a_1^6 = ({\bm a}_3 {\bm a}_4)^{-1}$. -/
theorem a1Emb_pow_six (K : Type*) [Field K] : a1Emb K ^ 6 = (a4ParamA K 3 * a4ParamA K 4)⁻¹ := by
  simp only [a1Emb_def, mul_pow, inv_pow, ← pow_mul, a4ParamA_eq_u_pow, mul_inv]
/-- Fractional-exponent identity $a_2^6 = ({\bm a}_1 {\bm a}_2)^{-1}$. -/
theorem a2Emb_pow_six (K : Type*) [Field K] : a2Emb K ^ 6 = (a4ParamA K 1 * a4ParamA K 2)⁻¹ := by
  simp only [a2Emb_def, mul_pow, inv_pow, ← pow_mul, a4ParamA_eq_u_pow, mul_inv]
/-- Fractional-exponent identity for $b^{12}$. -/
theorem bEmb_pow_twelve (K : Type*) [Field K] : bEmb K ^ 12 = a4ParamA K 0 ^ 3 *
    a4ParamA K 1 ^ 7 * a4ParamA K 2 * a4ParamA K 3 ^ 5 * (a4ParamA K 4)⁻¹ := by
  simp only [bEmb_def, Even.neg_pow (by decide : Even 12), a4ParamA_eq_u_pow, mul_pow, inv_pow,
    ← pow_mul]
/-- Fractional-exponent identity $c^4 = {\bm a}_0 {\bm a}_1 {\bm a}_4 / ({\bm a}_2 {\bm a}_3)$. -/
theorem cEmb_pow_four (K : Type*) [Field K] : cEmb K ^ 4 = a4ParamA K 0 * a4ParamA K 1 *
    a4ParamA K 4 / (a4ParamA K 2 * a4ParamA K 3) := by
  rw [cEmb_def]; simp only [a4ParamA_eq_u_pow, mul_pow, inv_pow, ← pow_mul]
  field_simp [a4ParamU_ne_zero]; ring
/-- Fractional-exponent identity $q^6 = {\bm q}^{-1}$. -/
theorem qEmb_pow_six (K : Type*) [Field K] : qEmb K ^ 6 = (a4ParamQ K)⁻¹ := by
  simp only [qEmb_def, a4ParamQ_def, ← pow_mul, inv_pow, show 2 * 6 = 12 by rfl,
    ← Finset.prod_pow, a4ParamA_eq_u_pow]
/-- Balancing relation $a_0 a_1 a_2 = q$. -/
theorem a0Emb_mul_a1Emb_mul_a2Emb (K : Type*) [Field K] : a0Emb K * a1Emb K * a2Emb K =
    qEmb K := by
  rw [a0Emb_def, a1Emb_def, a2Emb_def, qEmb_def, Fin.prod_univ_five]
  field_simp [a4ParamU_ne_zero]
/-- Quadratic identity $f_2^2 = ({\bm a}_0 / ({\bm a}_3 {\bm a}_4)) ({\bm f}_1^{(3)})^2$. -/
theorem f2Emb_sq (K : Type*) [Field K] : f2Emb K ^ 2 = (a4ParamA K 0 / (a4ParamA K 3 *
    a4ParamA K 4)) * a4ParamF3 K ^ 2 := by
  rw [f2Emb_def]; simp only [a4ParamA_eq_u_pow, mul_pow, div_pow, neg_sq, ← pow_mul]
/-- Recovery of ${\bm f}_1^{(3)}$ from `f2Emb`. -/
theorem a4ParamF3_eq_of_f2Emb (K : Type*) [Field K] : a4ParamF3 K =
    -(a4ParamU K 3 ^ 6 * a4ParamU K 4 ^ 6 / a4ParamU K 0 ^ 6) * f2Emb K := by
  rw [f2Emb_def]; field_simp [a4ParamU_ne_zero]
/-- Recovery of ${\bm f}_1^{(2)}$ from `f1Emb` and `a4ParamF3`. -/
theorem a4ParamF2_eq_of_f1Emb (K : Type*) [Field K] :
    a4ParamF2 K = (a4ParamA K 2 * a4ParamA K 3 / (a4ParamA K 0 * a4ParamA K 4 * a4ParamF3 K)) *
      (1 - f1Emb K * a4ParamU K 2 ^ 6 / (a4ParamU K 0 ^ 6 * a4ParamU K 1 ^ 6)) := by
  rw [f1Emb_def]; field_simp [a4ParamU_ne_zero, a4ParamA_ne_zero, a4ParamF3_ne_zero]; ring
end Remark33Coordinates

section Remark33ActionsAndOrder
private theorem a4U_cast {K : Type*} [Field K] : a4ParamU K 0 = a4UZ K 0 ∧ a4ParamU K 1 =
    a4UZ K 1 ∧ a4ParamU K 2 = a4UZ K 2 ∧ a4ParamU K 3 = a4UZ K 3 ∧ a4ParamU K 4 = a4UZ K 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> · rw [a4ParamU_eq_a4UZ]; congr 1
private theorem aEmb_uZ {K : Type*} [Field K] : aEmb K 0 = (a4UZ K 0)⁻¹ ^ 2 ∧ aEmb K 1 =
    (a4UZ K 3)⁻¹ ^ 2 * (a4UZ K 4)⁻¹ ^ 2 ∧ aEmb K 2 = (a4UZ K 1)⁻¹ ^ 2 * (a4UZ K 2)⁻¹ ^ 2 := by
  simp [a0Emb_def, a1Emb_def, a2Emb_def, a4U_cast]
private theorem bcq_uZ {K : Type*} [Field K] : bEmb K = -(a4UZ K 0 ^ 3 * a4UZ K 1 ^ 7 *
    a4UZ K 2 * a4UZ K 3 ^ 5 * (a4UZ K 4)⁻¹) ∧ cEmb K = a4UZ K 0 ^ 3 * a4UZ K 1 ^ 3 *
    a4UZ K 4 ^ 3 * (a4UZ K 2)⁻¹ ^ 3 * (a4UZ K 3)⁻¹ ^ 3 ∧ qEmb K = (a4UZ K 0 * a4UZ K 1 *
    a4UZ K 2 * a4UZ K 3 * a4UZ K 4)⁻¹ ^ 2 := by
  simp [bEmb_def, cEmb_def, qEmb_def, Fin.prod_univ_five, a4U_cast]
private theorem a4S_conj_uZ {K : Type*} [Field K] (a : ZMod 5) :
    let T := a4S K a * a4S K (a + 1) * a4S K a
    T (a4UZ K a) = (a4UZ K (a + 1))⁻¹ ∧ T (a4UZ K (a + 1)) = (a4UZ K a)⁻¹ ∧
      T (a4UZ K (a + 2)) = a4UZ K a * a4UZ K (a + 1) * a4UZ K (a + 2) ∧ T (a4UZ K (a + 3)) =
      a4UZ K (a + 3) ∧ T (a4UZ K (a + 4)) = a4UZ K a * a4UZ K (a + 1) * a4UZ K (a + 4) := by
  have ht := a4S_uZ_tuple (K := K) (a + 1); simp only [add_assoc, z5_arith, add_zero] at ht
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [AlgEquiv.mul_apply, map_inv₀, map_mul, ht,
    a4S_uZ_tuple, mul_assoc] <;> field_simp [a4UZ_nz]
/-- Action of `a4EmbS (a4S K) i` on `aEmb K j` ($N = 1$ root law). -/
theorem a4EmbS_apply_aEmb (K : Type*) [Field K] (i j : ZMod 3) :
    a4EmbS (a4S K) i (aEmb K j) = if j = i then (aEmb K i)⁻¹ else aEmb K i * aEmb K j := by
  have h0 := a4S_uZ_tuple (K := K) 0; have h1 := a4S_conj_uZ (K := K) 3
  have h2 := a4S_conj_uZ (K := K) 1; simp only [zero_add, z5_arith] at h0 h1 h2
  rcases zmod3_cases i with rfl | rfl | rfl <;> rcases zmod3_cases j with rfl | rfl | rfl <;>
    simp only [aEmb_uZ, a4EmbS_zero, a4EmbS_one, a4EmbS_two, map_mul, map_pow, map_inv₀, h0, h1,
      h2] <;> split_ifs with h <;> first | exact absurd h (by decide) | field_simp [a4UZ_nz]
/-- Invariance of `bEmb`, `cEmb`, `qEmb` under `a4EmbS (a4S K) i`. -/
theorem a4EmbS_apply_bcq (K : Type*) [Field K] (i : ZMod 3) :
    a4EmbS (a4S K) i (bEmb K) = bEmb K ∧ a4EmbS (a4S K) i (cEmb K) = cEmb K ∧
      a4EmbS (a4S K) i (qEmb K) = qEmb K := by
  have h0 := a4S_uZ_tuple (K := K) 0; have h1 := a4S_conj_uZ (K := K) 3
  have h2 := a4S_conj_uZ (K := K) 1; simp only [zero_add, z5_arith] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩ <;> rcases zmod3_cases i with rfl | rfl | rfl <;>
    simp only [bcq_uZ, a4EmbS_zero, a4EmbS_one, a4EmbS_two, map_neg, map_mul, map_pow, map_inv₀,
      h0, h1, h2] <;> field_simp [a4UZ_nz]
/-- Action of `a4EmbW1` on `(aEmb, bEmb, cEmb, qEmb)` ($N = 1$). -/
theorem a4EmbW1_apply_laws (K : Type*) [Field K] : let w1 := a4EmbW1 (a4Iota K)
    (∀ j : ZMod 3, w1 (aEmb K j) = (aEmb K (-j))⁻¹) ∧ w1 (bEmb K) = qEmb K ^ 3 * bEmb K ∧
      w1 (cEmb K) = (cEmb K)⁻¹ ∧ w1 (qEmb K) = (qEmb K)⁻¹ := by
  refine ⟨fun j ↦ by rcases zmod3_cases j with rfl | rfl | rfl <;> simp only [neg_zero,
    z3_arith, aEmb_uZ, a4EmbW1_def, map_mul, map_pow, map_inv₀, a4Iota_apply_uZ, z5_arith] <;>
    field_simp [a4UZ_nz], ?_, ?_, ?_⟩ <;> simp only [bcq_uZ, a4EmbW1_def, map_neg, map_mul,
    map_pow, map_inv₀, a4Iota_apply_uZ, neg_zero, z5_arith] <;> field_simp [a4UZ_nz]
/-- Action of `a4EmbR` on `(aEmb, bEmb, cEmb, qEmb)` ($N = 1$). -/
theorem a4EmbR_apply_laws (K : Type*) [Field K] : let r := a4EmbR (a4S K) (a4Sigma K) (a4Iota K)
    (∀ j : ZMod 3, r (aEmb K j) = (aEmb K (1 - j))⁻¹) ∧ r (bEmb K) = qEmb K ^ 4 * bEmb K ∧
      r (cEmb K) = cEmb K ∧ r (qEmb K) = (qEmb K)⁻¹ := by
  have h4 := a4S_uZ_tuple (K := K) 4; simp only [z5_arith] at h4
  refine ⟨fun j ↦ by rcases zmod3_cases j with rfl | rfl | rfl <;> simp only [sub_zero, sub_self,
    z3_arith, aEmb_uZ, a4EmbR_def, pow_three, AlgEquiv.mul_apply, map_mul, map_pow, map_inv₀, h4,
    a4Iota_apply_uZ, neg_zero, z5_arith, a4Sigma_apply_uZ, zero_add] <;> field_simp [a4UZ_nz],
    ?_, ?_, ?_⟩ <;> simp only [bcq_uZ, a4EmbR_def, pow_three, AlgEquiv.mul_apply, map_neg,
    map_mul, map_pow, map_inv₀, h4, a4Iota_apply_uZ, neg_zero, z5_arith, a4Sigma_apply_uZ,
    zero_add] <;> field_simp [a4UZ_nz]
/-- Action of `a4EmbW0` on `(aEmb, bEmb, cEmb, qEmb)` ($N = 1$). -/
theorem a4EmbW0_apply_laws (K : Type*) [Field K] :
    let w0 := a4EmbW0 (a4S K) (a4Sigma K) (a4Iota K)
    (∀ j : ZMod 3, w0 (aEmb K j) = (aEmb K (2 - j))⁻¹) ∧ w0 (bEmb K) = qEmb K ^ 5 * bEmb K ∧
      w0 (cEmb K) = (cEmb K)⁻¹ ∧ w0 (qEmb K) = (qEmb K)⁻¹ := by
  rcases a4_remark33_group_relations K with ⟨-, -, -, -, -, -, -, hr2, -, -, hr_w1, -⟩
  obtain ⟨hra, hrb, hrc, hrq⟩ := a4EmbR_apply_laws K
  obtain ⟨hw1a, hw1b, hw1c, hw1q⟩ := a4EmbW1_apply_laws K
  simp only [conj_eq_of_sq1 hr2 hr_w1, AlgEquiv.mul_apply]
  refine ⟨fun j ↦ by rw [hra j, map_inv₀, hw1a (1 - j), map_inv₀, map_inv₀, inv_inv,
      hra (-(1 - j)), show (1 - -(1 - j) : ZMod 3) = 2 - j by ring],
    by simp [hrb, hw1q, hw1b, hrq]; field_simp [qEmb_ne_zero], by simp [hrc, hw1c],
    by simp [hrq, hw1q]⟩
/-- Action of `a4EmbMu1` on `(aEmb, bEmb, cEmb, qEmb)` ($N = 1$). -/
theorem a4EmbMu1_apply_laws (K : Type*) [Field K] : let μ1 := a4EmbMu1 (a4S K)
    (∀ j : ZMod 3, μ1 (aEmb K j) = aEmb K j) ∧ μ1 (bEmb K) = bEmb K ∧
      μ1 (cEmb K) = qEmb K ^ (-3 : ℤ) / cEmb K ∧ μ1 (qEmb K) = qEmb K := by
  have hm1 := a4S_conj_uZ (K := K) 2; simp only [z5_arith] at hm1
  refine ⟨fun j ↦ by rcases zmod3_cases j with rfl | rfl | rfl <;> simp only [aEmb_uZ,
    a4EmbMu1_def, map_mul, map_pow, map_inv₀, hm1] <;> field_simp [a4UZ_nz], ?_, ?_, ?_⟩ <;>
    simp only [bcq_uZ, a4EmbMu1_def, map_neg, map_mul, map_pow, map_inv₀, hm1,
      show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast] <;> field_simp [a4UZ_nz]
/-- Action of `a4EmbMu0` on `(aEmb, bEmb, cEmb, qEmb)` ($N = 1$). -/
theorem a4EmbMu0_apply_laws (K : Type*) [Field K] : let μ0 := a4EmbMu0 (a4S K)
    (∀ j : ZMod 3, μ0 (aEmb K j) = aEmb K j) ∧ μ0 (bEmb K) = bEmb K ∧
      μ0 (cEmb K) = (qEmb K ^ (-3 : ℤ) * cEmb K)⁻¹ ∧ μ0 (qEmb K) = qEmb K := by
  rcases a4_remark33_group_relations K with ⟨-, -, -, -, -, -, -, hr2, -, -, -, -, -, -, hrm, -⟩
  obtain ⟨hra, hrb, hrc, hrq⟩ := a4EmbR_apply_laws K
  obtain ⟨hma, hmb, hmc, hmq⟩ := a4EmbMu1_apply_laws K
  simp only [conj_eq_of_sq1 hr2 hrm, AlgEquiv.mul_apply]
  refine ⟨fun j ↦ by simp [hra, hma, sub_sub_cancel], by simp [hrb, hmq, hmb, hrq],
    by simp [hrc, hmc, hrq, zpow_neg]; field_simp [qEmb_ne_zero], by simp [hrq, hmq]⟩
/-- Actions `(w0 * w1)(bEmb) = qEmb ^ 2 * bEmb` and `((w0 * w1) ^ 3)(bEmb) = qEmb ^ 6 * bEmb`. -/
theorem a4Emb_w0_mul_w1_apply_bEmb (K : Type*) [Field K] :
    let w0 := a4EmbW0 (a4S K) (a4Sigma K) (a4Iota K); let w1 := a4EmbW1 (a4Iota K)
    (w0 * w1) (qEmb K) = qEmb K ∧ (w0 * w1) (bEmb K) = qEmb K ^ 2 * bEmb K ∧
      (∀ n : ℕ, ((w0 * w1) ^ n) (bEmb K) = qEmb K ^ (2 * n) * bEmb K) ∧
      ((w0 * w1) ^ 3) (bEmb K) = qEmb K ^ 6 * bEmb K := by
  obtain ⟨_, hw0b, _, hw0q⟩ := a4EmbW0_apply_laws K
  obtain ⟨_, hw1b, _, hw1q⟩ := a4EmbW1_apply_laws K
  set w0 := a4EmbW0 (a4S K) (a4Sigma K) (a4Iota K); set w1 := a4EmbW1 (a4Iota K)
  have hq : (w0 * w1) (qEmb K) = qEmb K := by simp [AlgEquiv.mul_apply, hw1q, hw0q]
  have hb : (w0 * w1) (bEmb K) = qEmb K ^ 2 * bEmb K := by
    simp [AlgEquiv.mul_apply, hw1b, hw0q, hw0b]; field_simp [qEmb_ne_zero]
  have hp : ∀ n : ℕ, ((w0 * w1) ^ n) (bEmb K) = qEmb K ^ (2 * n) * bEmb K := Nat.rec
    (by simp) fun k ih ↦ by rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hq, hb,
      Nat.mul_succ, pow_add]; ring
  exact ⟨hq, hb, hp, hp 3⟩
/-- Action of `μ0 * μ1` on `cEmb` and `qEmb`: `(μ0 * μ1)(cEmb) = qEmb ^ (-6 : ℤ) * cEmb`. -/
theorem a4Emb_mu0_mul_mu1_apply_cEmb (K : Type*) [Field K] :
    let μ0 := a4EmbMu0 (a4S K); let μ1 := a4EmbMu1 (a4S K)
    (μ0 * μ1) (qEmb K) = qEmb K ∧ (μ0 * μ1) (cEmb K) = qEmb K ^ (-6 : ℤ) * cEmb K ∧
      ∀ n : ℕ, ((μ0 * μ1) ^ n) (cEmb K) = qEmb K ^ (-(6 * (n : ℤ))) * cEmb K := by
  obtain ⟨_, _, hm0c, hm0q⟩ := a4EmbMu0_apply_laws K
  obtain ⟨_, _, hm1c, hm1q⟩ := a4EmbMu1_apply_laws K
  set μ0 := a4EmbMu0 (a4S K); set μ1 := a4EmbMu1 (a4S K)
  have hq : (μ0 * μ1) (qEmb K) = qEmb K := by rw [AlgEquiv.mul_apply, hm1q, hm0q]
  have hc : (μ0 * μ1) (cEmb K) = qEmb K ^ (-6 : ℤ) * cEmb K := by
    rw [AlgEquiv.mul_apply, hm1c, map_div₀, map_zpow₀, hm0q, hm0c, div_inv_eq_mul, ← mul_assoc,
      ← zpow_add₀ (qEmb_ne_zero (K := K)), show (-3 : ℤ) + (-3 : ℤ) = -6 by rfl]
  have hp : ∀ n : ℕ, ((μ0 * μ1) ^ n) (cEmb K) = qEmb K ^ (-(6 * (n : ℤ))) * cEmb K := Nat.rec
    (by simp) fun k ih ↦ by rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_zpow₀, hq, hc,
      ← mul_assoc, ← zpow_add₀ (qEmb_ne_zero (K := K))]; congr 2; push_cast; ring
  exact ⟨hq, hc, hp⟩
private theorem qEmb_pow_ne_one {K : Type*} [Field K] {m : ℕ} (hm : m ≠ 0) : qEmb K ^ m ≠ 1 := by
  intro h; rw [qEmb_def, ← pow_mul, inv_pow, inv_eq_one] at h
  have hP : a4Poly K ((∏ i : Fin 5, pX (.inl i)) ^ (2 * m)) = a4Poly K 1 := by
    simpa [map_pow, map_prod, a4ParamU_def] using h
  simpa [show 2 * m ≠ 0 by omega] using congrArg (MvPolynomial.eval fun _ ↦ (0 : K))
    (IsFractionRing.injective _ (RatFuncA4 K) hP)
/-- The element $w_0 w_1$ has infinite order in the $A_4^{(1)}$ birational realization. -/
theorem not_isOfFinOrder_a4Emb_w0_mul_w1 (K : Type*) [Field K] :
    ¬ IsOfFinOrder (a4EmbW0 (a4S K) (a4Sigma K) (a4Iota K) * a4EmbW1 (a4Iota K)) := fun h ↦ by
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have hb : qEmb K ^ (2 * n) * bEmb K = 1 * bEmb K := by
    simpa [(a4Emb_w0_mul_w1_apply_bEmb K).2.2.1 n] using DFunLike.congr_fun hp (bEmb K)
  exact qEmb_pow_ne_one (by omega) (mul_right_cancel₀ bEmb_ne_zero hb)
/-- The element $\mu_0 \mu_1$ has infinite order in the $A_4^{(1)}$ birational realization. -/
theorem not_isOfFinOrder_a4Emb_mu0_mul_mu1 (K : Type*) [Field K] :
    ¬ IsOfFinOrder (a4EmbMu0 (a4S K) * a4EmbMu1 (a4S K)) := fun h ↦ by
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have hc : qEmb K ^ (-(6 * (n : ℤ))) * cEmb K = 1 * cEmb K := by
    simpa [(a4Emb_mu0_mul_mu1_apply_cEmb K).2.2 n] using DFunLike.congr_fun hp (cEmb K)
  have hq : (qEmb K ^ (6 * n))⁻¹ = 1 := by
    simpa [← zpow_natCast, ← zpow_neg] using mul_right_cancel₀ cEmb_ne_zero hc
  exact qEmb_pow_ne_one (by omega) (inv_eq_one.mp hq)
end Remark33ActionsAndOrder
end Papers.arxiv_2312_16431
