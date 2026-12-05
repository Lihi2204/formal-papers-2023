module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rounak Biswas, Falguni Roy, "Additive and
   multiplicative properties of Drazin inverse under new weakly commutativity condition",
   arXiv:2312.05002, https://arxiv.org/abs/2312.05002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05002.WeaklyCommutative
public import Papers.arxiv_2312_05002.GDrazinBasics
public import Mathlib.Data.List.TFAE

import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.TFAE

/-!
# Generalized Drazin Inverse in Banach Algebras under Weak Commutativity

Formalization of additive and multiplicative properties of Koliha's generalized Drazin (g-Drazin)
inverse under weak commutativity (`arXiv:2312.05002`, Section 5).

## Main declarations

* Quasinilpotent laws and erratum counterexamples:
  `isQuasinilpotent_add_of_mul_eq_zero_or_commute`,
  `isQuasinilpotent_mul_of_isLeftWeaklyCommutative`,
  `isQuasinilpotent_add_of_isWeaklyCommutativePair`,
  `isQuasinilpotent_add_of_isRightWeaklyCommutative`,
  `complex_not_isQuasinilpotent_add_of_isWeaklyCommutativePair`,
  `exists_op_not_isQuasinilpotent_add_of_isWeaklyCommutativePair`.
* Intertwining, Peirce splitting, product formula, perturbation results, and four-way equivalence:
  `gDrazin_commute_of_weak_witness`, `commute_mul_gDrazinInverse_of_isLeftWeaklyCommutative`,
  `isGDrazinInvertible_iff_mul_idempotent`,
  `isGDrazinInvertible_mul_of_isWeaklyCommutativePair`,
  `gDrazinInverse_mul_of_isWeaklyCommutativePair`,
  `isUnit_add_of_isUnit_of_isQuasinilpotent`, `ringInverse_add_of_isUnit_of_isQuasinilpotent`,
  `isGDrazinInvertible_add_of_isQuasinilpotent`, `gDrazinInverse_add_of_isQuasinilpotent`,
  `isGDrazinInvertible_add_tfae_of_isWeaklyCommutativePair`.
* Concrete non-degenerate complex Banach algebra witnesses:
  `witnessOpA`, `witnessOpB`, `witnessOp_theorem_mul`, `witnessOp_theorem_add_tfae`.

## Source correspondence

* `FIL-template.tex` (Section 5):
  - Lemma 5.1: `isQuasinilpotent_add_of_mul_eq_zero_or_commute`.
  - Lemma 5.2: `isQuasinilpotent_mul_of_isLeftWeaklyCommutative`,
    `isQuasinilpotent_add_of_isRightWeaklyCommutative`,
    `isQuasinilpotent_add_of_isWeaklyCommutativePair`, and the counterexamples
    `complex_not_isQuasinilpotent_add_of_isWeaklyCommutativePair`,
    `exists_op_not_isQuasinilpotent_add_of_isWeaklyCommutativePair`.
  - Theorem 5.3: `gDrazin_commute_of_weak_witness`.
  - Corollary 5.4: `commute_mul_gDrazinInverse_of_isLeftWeaklyCommutative`.
  - Theorem 5.5: `isGDrazinInvertible_mul_of_isWeaklyCommutativePair`,
    `gDrazinInverse_mul_of_isWeaklyCommutativePair`.
  - Theorem 5.6: `isUnit_add_of_isUnit_of_isQuasinilpotent`,
    `ringInverse_add_of_isUnit_of_isQuasinilpotent`.
  - Theorem 5.7: `isGDrazinInvertible_add_of_isQuasinilpotent`,
    `gDrazinInverse_add_of_isQuasinilpotent`.
  - Theorem 5.8: `isGDrazinInvertible_add_tfae_of_isWeaklyCommutativePair`,
    `isGDrazinInvertible_add_iff_leftProj_mul_add_mul_rightProj`,
    `isGDrazinInvertible_add_iff_leftProj_mul_add`,
    `isGDrazinInvertible_add_iff_add_mul_rightProj`.

## Formalization Notes

* In Section 5, the second sentence states that if $a, b$ are $b$-weakly
  commutative and $b \in \mathcal{A}^{\mathrm{qnil}}$, then $a + b \in \mathcal{A}^{\mathrm{qnil}}$,
  omitting the hypothesis $a \in \mathcal{A}^{\mathrm{qnil}}$ when read standalone. This fails on
  $\mathbb{C}$ ($a = 1, b = 0$) and on non-commuting nonzero operators on
  $(\mathbb{C} \times \mathbb{C}) \times (\mathbb{C} \times \mathbb{C})$
  (`exists_op_not_isQuasinilpotent_add_of_isWeaklyCommutativePair`). Restoring
  $a \in \mathcal{A}^{\mathrm{qnil}}$ yields `isQuasinilpotent_add_of_isRightWeaklyCommutative`
  (without needing $a$-weak commutativity) and `isQuasinilpotent_add_of_isWeaklyCommutativePair`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2312_05002

/-! ### 1. Quasinilpotence under Orthogonality, Commutativity, and Weak Commutativity -/

section QuasinilpotentLemmas

variable {A : Type*} [SeminormedRing A]

/-- Spectral commutativity for quasinilpotence: if $a b$ is quasinilpotent, then so is $b a$. -/
theorem isQuasinilpotent_mul_comm {a b : A} (hab : IsQuasinilpotent (a * b)) :
    IsQuasinilpotent (b * a) := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_) (gelfandRadius_nonneg _)
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (a * b) (r := r) (hab ▸ hr)
  refine gelfandRadius_le_of_bound (C := max ‖(1 : A)‖ (‖b‖ * ‖a‖ * C / r)) hr.le fun n ↦ ?_
  cases n with
  | zero => simp only [pow_zero, mul_one]; exact le_max_left _ _
  | succ k =>
    have hpow : (b * a) ^ (k + 1) = b * (a * b) ^ k * a := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ (b * a) (k + 1), ih, pow_succ (a * b) k]; simp only [mul_assoc]
    calc ‖(b * a) ^ (k + 1)‖ ≤ ‖b‖ * (C * r ^ k) * ‖a‖ := ((congrArg norm hpow).le.trans
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
            (norm_nonneg _)))).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (hC k) (norm_nonneg _)) (norm_nonneg _))
      _ ≤ max ‖(1 : A)‖ (‖b‖ * ‖a‖ * C / r) * r ^ (k + 1) := by
          rw [show ‖b‖ * (C * r ^ k) * ‖a‖ = (‖b‖ * ‖a‖ * C / r) * r ^ (k + 1) by
            rw [pow_succ]; field_simp [hr.ne']]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma pow_add_eq_sum_of_mul_eq_zero {R : Type*} [Semiring R] {a b : R}
    (hab : a * b = 0) (n : ℕ) :
    (a + b) ^ n = ∑ j ∈ Finset.range (n + 1), b ^ j * a ^ (n - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmulb : ∀ j ∈ Finset.range n, b ^ j * a ^ (n - j) * b = 0 := fun j hj ↦ by
      obtain ⟨k, hk⟩ :=
        Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hj))
      rw [mul_assoc, hk, pow_succ, mul_assoc, hab, mul_zero, mul_zero]
    rw [pow_succ, ih, mul_add, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_range_succ (fun j ↦ b ^ j * a ^ (n - j) * b) n, Finset.sum_eq_zero hmulb,
      zero_add, Nat.sub_self, pow_zero, mul_one, ← pow_succ]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        b ^ j * a ^ (n - j) * a = b ^ j * a ^ (n + 1 - j) := fun j hj ↦ by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_range_succ (fun j ↦ b ^ j * a ^ (n + 1 - j)) (n + 1), Nat.sub_self, pow_zero,
      mul_one]

/-- **Orthogonal quasinilpotent sum**: if $a, b \in A$ are quasinilpotent and $a b = 0$, then
$a + b$ is quasinilpotent. -/
theorem isQuasinilpotent_add_of_mul_eq_zero {a b : A} (ha : IsQuasinilpotent a)
    (hb : IsQuasinilpotent b) (hab : a * b = 0) : IsQuasinilpotent (a + b) := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_) (gelfandRadius_nonneg _)
  obtain ⟨Ca, _, hCa⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt a (r := r / 2) (ha ▸ half_pos hr)
  obtain ⟨Cb, _, hCb⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt b (r := r / 2) (hb ▸ half_pos hr)
  refine gelfandRadius_le_of_bound (C := Cb * Ca) hr.le fun n ↦ ?_
  have h2pow : (n + 1 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  calc ‖(a + b) ^ n‖
      ≤ ∑ j ∈ Finset.range (n + 1), (Cb * (r / 2) ^ j) * (Ca * (r / 2) ^ (n - j)) :=
        ((congrArg norm (pow_add_eq_sum_of_mul_eq_zero hab n)).le.trans (norm_sum_le _ _)).trans
          (Finset.sum_le_sum fun j _ ↦ (norm_mul_le _ _).trans
            (mul_le_mul (hCb j) (hCa (n - j)) (norm_nonneg _) (by positivity)))
    _ = ∑ _j ∈ Finset.range (n + 1), (Cb * Ca) * (r / 2) ^ n := Finset.sum_congr rfl fun j hj ↦ by
        rw [show (Cb * (r / 2) ^ j) * (Ca * (r / 2) ^ (n - j)) =
          (Cb * Ca) * ((r / 2) ^ j * (r / 2) ^ (n - j)) by ring, ← pow_add,
          Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    _ = ((n : ℝ) + 1) * (Cb * Ca * (r / 2) ^ n) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (2 : ℝ) ^ n * (Cb * Ca * (r / 2) ^ n) := mul_le_mul_of_nonneg_right h2pow (by positivity)
    _ = (Cb * Ca) * ((2 : ℝ) ^ n * (r / 2) ^ n) := by ring
    _ = (Cb * Ca) * (2 * (r / 2)) ^ n := by rw [← mul_pow]
    _ = (Cb * Ca) * r ^ n := by ring_nf

/-- **Quasinilpotent sum under orthogonality or commutativity**: if $a, b \in A$ are
quasinilpotent with $a b = 0$ or $a b = b a$, then $a + b$ is quasinilpotent. -/
theorem isQuasinilpotent_add_of_mul_eq_zero_or_commute {a b : A} (ha : IsQuasinilpotent a)
    (hb : IsQuasinilpotent b) (h : a * b = 0 ∨ Commute a b) : IsQuasinilpotent (a + b) :=
  h.elim (isQuasinilpotent_add_of_mul_eq_zero ha hb) fun hc ↦ hc.isQuasinilpotent_add ha hb

private def alternatingPair {R : Type*} [Ring R] (b c : R) : ℕ → R × R
  | 0 => (1, 1)
  | n + 1 => ((alternatingPair b c n).2 * b, (alternatingPair b c n).1 * c)

private lemma alternatingPair_comm {R : Type*} [Ring R] {a b c : R}
    (hab : a * b = c * a) (hba : b * a = a * c) (n : ℕ) :
    (alternatingPair b c n).1 * a = a * (alternatingPair b c n).2 ∧
      (alternatingPair b c n).2 * a = a * (alternatingPair b c n).1 := by
  induction n with
  | zero => simp [alternatingPair]
  | succ n ih =>
    exact ⟨by rw [alternatingPair, mul_assoc, hba, ← mul_assoc, ih.2, mul_assoc],
      by rw [alternatingPair, mul_assoc, ← hab, ← mul_assoc, ih.1, mul_assoc]⟩

private lemma pow_mul_eq_pow_mul_alternatingPair {R : Type*} [Ring R] {a b c : R}
    (hab : a * b = c * a) (hba : b * a = a * c) (n : ℕ) :
    (a * b) ^ n = a ^ n * (alternatingPair b c n).1 := by
  induction n with
  | zero => simp [alternatingPair]
  | succ n ih =>
    calc (a * b) ^ (n + 1) = a ^ n * ((alternatingPair b c n).1 * a) * b := by
          rw [pow_succ, ih]; simp only [mul_assoc]
      _ = (a ^ n * a) * ((alternatingPair b c n).2 * b) := by
          rw [(alternatingPair_comm hab hba n).1]; simp only [mul_assoc]
      _ = a ^ (n + 1) * (alternatingPair b c (n + 1)).1 := by rw [← pow_succ]; rfl

private lemma norm_alternatingPair_le {b c : A} (n : ℕ) :
    ‖(alternatingPair b c n).1‖ ≤ max 1 ‖(1 : A)‖ * max 1 (max ‖b‖ ‖c‖) ^ n ∧
      ‖(alternatingPair b c n).2‖ ≤ max 1 ‖(1 : A)‖ * max 1 (max ‖b‖ ‖c‖) ^ n := by
  set C₀ : ℝ := max 1 ‖(1 : A)‖; set K : ℝ := max 1 (max ‖b‖ ‖c‖)
  induction n with
  | zero =>
    simp only [alternatingPair, pow_zero, mul_one]; exact ⟨le_max_right _ _, le_max_right _ _⟩
  | succ n ih =>
    exact ⟨(norm_mul_le _ _).trans <| (mul_le_mul ih.2 ((le_max_left ‖b‖ ‖c‖).trans
        (le_max_right 1 _)) (norm_nonneg _) (by positivity)).trans_eq (by rw [pow_succ, mul_assoc]),
      (norm_mul_le _ _).trans <| (mul_le_mul ih.1 ((le_max_right ‖b‖ ‖c‖).trans
        (le_max_right 1 _)) (norm_nonneg _) (by positivity)).trans_eq (by rw [pow_succ, mul_assoc])⟩

/-- If $a, b \in A$ are $a$-weakly commutative and $a$ is quasinilpotent, then $a b$ is
quasinilpotent. -/
theorem isQuasinilpotent_mul_of_isLeftWeaklyCommutative {a b : A}
    (h : IsLeftWeaklyCommutative a b) (ha : IsQuasinilpotent a) :
    IsQuasinilpotent (a * b) := by
  rcases isLeftWeaklyCommutative_iff.mp h with ⟨c, hab, hba⟩
  set C₀ : ℝ := max 1 ‖(1 : A)‖; set K : ℝ := max 1 (max ‖b‖ ‖c‖)
  have hK : 0 < K := by positivity
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_) (gelfandRadius_nonneg _)
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt a (r := r / K) (ha ▸ div_pos hr hK)
  refine gelfandRadius_le_of_bound (C := C * C₀) hr.le fun n ↦ ?_
  calc ‖(a * b) ^ n‖ ≤ (C * (r / K) ^ n) * (C₀ * K ^ n) :=
        ((congrArg norm (pow_mul_eq_pow_mul_alternatingPair hab hba n)).le.trans
          (norm_mul_le _ _)).trans (mul_le_mul (hC n) (norm_alternatingPair_le n).1
            (norm_nonneg _) (by positivity))
    _ = (C * C₀) * r ^ n := by
        rw [show (C * (r / K) ^ n) * (C₀ * K ^ n) = (C * C₀) * ((r / K) ^ n * K ^ n) by ring,
          div_pow, div_mul_cancel₀ _ (pow_ne_zero n hK.ne')]

/-- If $a, b \in A$ are $a$-weakly commutative and $a$ is quasinilpotent, then $b a$ is
quasinilpotent. -/
theorem isQuasinilpotent_mul_of_isLeftWeaklyCommutative_right {a b : A}
    (h : IsLeftWeaklyCommutative a b) (ha : IsQuasinilpotent a) :
    IsQuasinilpotent (b * a) :=
  isQuasinilpotent_mul_comm (isQuasinilpotent_mul_of_isLeftWeaklyCommutative h ha)

/-- Repaired quasinilpotent sum for $\{a, b\}$-weakly commutative pairs: if $a, b \in A$ are
quasinilpotent and $\{a, b\}$-weakly commutative, then $a + b$ is quasinilpotent. -/
theorem isQuasinilpotent_add_of_isWeaklyCommutativePair {a b : A}
    (ha : IsQuasinilpotent a) (hb : IsQuasinilpotent b) (hwc : IsWeaklyCommutativePair a b) :
    IsQuasinilpotent (a + b) := by
  rcases isWeaklyCommutativePair_iff.mp hwc with ⟨hc₁, hc₂⟩
  have ha2b : Commute (a ^ 2) b := hc₁.commute_sq_left
  have hb2a : Commute (b ^ 2) a := hc₂.commute_sq_right.symm
  have habba : Commute (a * b) (b * a) := by
    rw [Commute, SemiconjBy]
    calc (a * b) * (b * a) = a * (b ^ 2 * a) := by rw [sq b]; simp only [mul_assoc]
      _ = a * (a * b ^ 2) := by rw [hb2a.eq]
      _ = (a ^ 2 * b) * b := by rw [sq a, sq b]; simp only [mul_assoc]
      _ = (b * a ^ 2) * b := by rw [ha2b.eq]
      _ = (b * a) * (a * b) := by rw [sq a]; simp only [mul_assoc]
  have h3 := isQuasinilpotent_mul_of_isLeftWeaklyCommutative hc₁ ha
  have hsum : IsQuasinilpotent ((a + b) ^ 2) := by
    rw [show (a + b) ^ 2 = (a ^ 2 + a * b) + (b * a + b ^ 2) by noncomm_ring]
    refine Commute.isQuasinilpotent_add
      (((ha2b.mul_right ((Commute.refl a).pow_left 2)).add_right (ha2b.pow_right 2)).add_left
        (habba.add_right (hb2a.symm.mul_left ((Commute.refl b).pow_right 2))))
      (((Commute.refl a).pow_left 2 |>.mul_right ha2b).isQuasinilpotent_add (ha.pow two_ne_zero) h3)
      (((Commute.refl b).pow_right 2 |>.mul_left hb2a.symm).isQuasinilpotent_add
        (isQuasinilpotent_mul_comm h3) (hb.pow two_ne_zero))
  rw [isQuasinilpotent_iff, gelfandRadius_pow_of_ne_zero (a + b) two_ne_zero] at hsum
  exact sq_eq_zero_iff.mp (by simpa [sq] using hsum)

private def abWord (a b : A) : ∀ {n : ℕ}, (Fin n → Bool) → A
  | 0, _ => 1
  | n + 1, s => abWord a b (s ∘ Fin.castSucc) * (if s (Fin.last n) then b else a)

private def abTrueCount : ∀ {n : ℕ}, (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, s => abTrueCount (s ∘ Fin.castSucc) + (if s (Fin.last n) then 1 else 0)

private lemma abTrueCount_le {n : ℕ} (s : Fin n → Bool) : abTrueCount s ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => dsimp [abTrueCount]; have h := ih (s ∘ Fin.castSucc); split_ifs <;> omega

private def finSuccBoolEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun s := (s (Fin.last n), s ∘ Fin.castSucc)
  invFun p := Fin.snoc p.2 p.1
  left_inv s := by ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i
  right_inv p := by ext <;> simp

private lemma pow_add_eq_sum_abWord (a b : A) (n : ℕ) :
    (a + b) ^ n = ∑ s : Fin n → Bool, abWord a b s := by
  induction n with
  | zero =>
    rw [pow_zero]
    have : Unique (Fin 0 → Bool) := Pi.uniqueOfIsEmpty _
    rw [Fintype.sum_unique]; rfl
  | succ n ih =>
    rw [pow_succ, ih, ← (finSuccBoolEquiv n).symm.sum_comp (abWord a b), Fintype.sum_prod_type]
    have hstep : ∀ flag : Bool, ∀ s' : Fin n → Bool,
        abWord a b (Fin.snoc s' flag) = abWord a b s' * (if flag then b else a) := fun flag s' ↦ by
      have hsub : Fin.snoc s' flag ∘ Fin.castSucc = s' := by ext i; simp
      simp [abWord, hsub]
    calc (∑ s' : Fin n → Bool, abWord a b s') * (a + b)
        = (∑ s' : Fin n → Bool, abWord a b s' * b) +
            (∑ s' : Fin n → Bool, abWord a b s' * a) := by
          simp_rw [Finset.sum_mul, mul_add, Finset.sum_add_distrib]; rw [add_comm]
      _ = ∑ x : Bool, ∑ s' : Fin n → Bool, abWord a b (Fin.snoc s' x) := by
          rw [Fintype.sum_bool]
          congr 1 <;> exact Finset.sum_congr rfl fun s' _ ↦ by simp [hstep]

private lemma abWord_bound_a {a b : A} {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε)
    (ha : ∀ k : ℕ, ‖a ^ k‖ ≤ M * ε ^ k) {n : ℕ} (s : Fin n → Bool) :
    ∃ (P : A) (r : ℕ), abWord a b s = P * a ^ r ∧ ‖P‖ * ε ^ r ≤
      max 1 ‖(1 : A)‖ * (M * max 1 ‖b‖) ^ abTrueCount s * ε ^ (n - abTrueCount s) := by
  set C₀ : ℝ := max 1 ‖(1 : A)‖; set B₀ : ℝ := max 1 ‖b‖
  induction n with
  | zero =>
    refine ⟨1, 0, by simp [abWord], ?_⟩
    simp only [abTrueCount, pow_zero, mul_one, Nat.sub_zero]; exact le_max_right _ _
  | succ n ih =>
    let s' : Fin n → Bool := s ∘ Fin.castSucc
    obtain ⟨P, r, hword, hbound⟩ := ih s'; have hq' : abTrueCount s' ≤ n := abTrueCount_le s'
    by_cases hlast : s (Fin.last n) = true
    · refine ⟨P * a ^ r * b, 0, by simp [abWord, s', hlast, hword], ?_⟩
      simp only [abTrueCount, s', hlast, ↓reduceIte, pow_zero, mul_one,
        show n + 1 - (abTrueCount s' + 1) = n - abTrueCount s' by omega]
      calc ‖P * a ^ r * b‖ ≤ (‖P‖ * ε ^ r) * (M * B₀) :=
            (((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
              (norm_nonneg _))).trans (mul_le_mul (mul_le_mul_of_nonneg_left (ha r)
              (norm_nonneg _)) (le_max_right 1 ‖b‖) (norm_nonneg _) (by positivity))).trans_eq
              (by ring)
        _ ≤ C₀ * (M * B₀) ^ (abTrueCount s' + 1) * ε ^ (n - abTrueCount s') :=
            (mul_le_mul_of_nonneg_right hbound (by positivity)).trans_eq (by rw [pow_succ]; ring)
    · have hfalse : s (Fin.last n) = false := Bool.eq_false_iff.mpr hlast
      refine ⟨P, r + 1, by simp [abWord, s', hfalse, hword, pow_succ, mul_assoc], ?_⟩
      simp only [abTrueCount, s', hfalse, Bool.false_eq_true, ↓reduceIte, add_zero,
        show n + 1 - abTrueCount s' = (n - abTrueCount s') + 1 by omega, pow_succ]
      exact ((mul_le_mul_of_nonneg_right hbound hε.le).trans_eq' (by ring)).trans_eq (by ring)

private inductive InACWord (a c₂ : A) : ℕ → A → Prop
  | zero : InACWord a c₂ 0 1
  | mul_a {m : ℕ} {v : A} : InACWord a c₂ m v → InACWord a c₂ (m + 1) (v * a)
  | mul_c {m : ℕ} {v : A} : InACWord a c₂ m v → InACWord a c₂ (m + 1) (v * c₂)

private lemma inACWord_norm_le {a c₂ : A} {m : ℕ} {u : A} (hu : InACWord a c₂ m u) :
    ‖u‖ ≤ max 1 ‖(1 : A)‖ * max 1 (max ‖a‖ ‖c₂‖) ^ m := by
  set C₀ : ℝ := max 1 ‖(1 : A)‖; set K : ℝ := max 1 (max ‖a‖ ‖c₂‖)
  induction hu with
  | zero => simp only [pow_zero, mul_one]; exact le_max_right _ _
  | mul_a _ ih => exact (norm_mul_le _ _).trans <| (mul_le_mul ih ((le_max_left ‖a‖ ‖c₂‖).trans
      (le_max_right 1 _)) (norm_nonneg _) (by positivity)).trans_eq (by rw [pow_succ, mul_assoc])
  | mul_c _ ih => exact (norm_mul_le _ _).trans <| (mul_le_mul ih ((le_max_right ‖a‖ ‖c₂‖).trans
      (le_max_right 1 _)) (norm_nonneg _) (by positivity)).trans_eq (by rw [pow_succ, mul_assoc])

private lemma inACWord_mul_swap {a b c₂ : A} (h₁ : a * b = b * c₂) (h₂ : b * a = c₂ * b)
    {m : ℕ} {u : A} (hu : InACWord a c₂ m u) :
    ∃ u' : A, InACWord a c₂ m u' ∧ u * b = b * u' := by
  induction hu with
  | zero => exact ⟨1, InACWord.zero, by simp⟩
  | mul_a _ ih =>
    rcases ih with ⟨v', hv', hvb⟩
    exact ⟨v' * c₂, InACWord.mul_c hv', by rw [mul_assoc, h₁, ← mul_assoc, hvb, mul_assoc]⟩
  | mul_c _ ih =>
    rcases ih with ⟨v', hv', hvb⟩
    exact ⟨v' * a, InACWord.mul_a hv', by rw [mul_assoc, ← h₂, ← mul_assoc, hvb, mul_assoc]⟩

private lemma abWord_bound_b {a b c₂ : A} (h₁ : a * b = b * c₂) (h₂ : b * a = c₂ * b)
    {n : ℕ} (s : Fin n → Bool) :
    ∃ u : A, InACWord a c₂ (n - abTrueCount s) u ∧ abWord a b s = b ^ abTrueCount s * u := by
  induction n with
  | zero => exact ⟨1, InACWord.zero, by simp [abWord, abTrueCount]⟩
  | succ n ih =>
    let s' : Fin n → Bool := s ∘ Fin.castSucc
    obtain ⟨u, hu, hword⟩ := ih s'; have hq' : abTrueCount s' ≤ n := abTrueCount_le s'
    by_cases hlast : s (Fin.last n) = true
    · obtain ⟨u', hu', hub⟩ := inACWord_mul_swap h₁ h₂ hu
      refine ⟨u', ?_, ?_⟩
      · simpa [abTrueCount, s', hlast, show n + 1 - (abTrueCount s' + 1) =
          n - abTrueCount s' by omega] using hu'
      · simp only [abWord, abTrueCount, hlast, ↓reduceIte]
        rw [show s ∘ Fin.castSucc = s' from rfl, hword, mul_assoc, hub, ← mul_assoc, ← pow_succ]
    · have hfalse : s (Fin.last n) = false := Bool.eq_false_iff.mpr hlast
      refine ⟨u * a, ?_, by simp [abWord, abTrueCount, s', hfalse, hword, mul_assoc]⟩
      simp only [abTrueCount, hfalse, Bool.false_eq_true, ↓reduceIte, add_zero]
      have hqsub := abTrueCount_le (s ∘ Fin.castSucc)
      rw [show n + 1 - abTrueCount (s ∘ Fin.castSucc) = n - abTrueCount (s ∘ Fin.castSucc) + 1
        by omega]
      exact InACWord.mul_a hu

/-- **Sharp repaired quasinilpotent sum under one-sided weak commutativity**: if $a, b \in A$
are quasinilpotent and $b$-weakly commutative, then $a + b$ is quasinilpotent. -/
theorem isQuasinilpotent_add_of_isRightWeaklyCommutative {a b : A}
    (ha : IsQuasinilpotent a) (hb : IsQuasinilpotent b) (h : IsRightWeaklyCommutative a b) :
    IsQuasinilpotent (a + b) := by
  rcases isRightWeaklyCommutative_iff.mp h with ⟨c₂, hab, hba⟩
  set C₀ : ℝ := max 1 ‖(1 : A)‖; set B₀ : ℝ := max 1 ‖b‖; set K : ℝ := max 1 (max ‖a‖ ‖c₂‖)
  have hK1 : 1 ≤ K := le_max_left 1 _; have hK : 0 < K := by positivity
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ρ hρ ↦ ?_) (gelfandRadius_nonneg _)
  let r : ℝ := min (ρ / 2) (1 / 2); have hr : 0 < r := lt_min (half_pos hρ) (by norm_num)
  have hr_rho : 2 * r ≤ ρ := by dsimp [r]; linarith [min_le_left (ρ / 2) (1 / 2)]
  let ε : ℝ := r / 2; have hε : 0 < ε := half_pos hr
  obtain ⟨M₀, _, hCa⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt a (r := ε) (ha ▸ hε)
  let M : ℝ := max 1 M₀
  have hCa' : ∀ k : ℕ, ‖a ^ k‖ ≤ M * ε ^ k := fun k ↦
    (hCa k).trans (mul_le_mul_of_nonneg_right (le_max_right 1 M₀) (by positivity))
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (M * B₀ / ε)
  have hMB₀ : M * B₀ ≤ (2 : ℝ) ^ N₀ * ε :=
    (div_le_iff₀ hε).mp <| hN₀.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  let η : ℝ := (r / K) ^ N₀; have hrK_pos : 0 < r / K := div_pos hr hK
  have hrK_le : r / K ≤ 1 :=
    (div_le_one hK).mpr (((min_le_right (ρ / 2) (1 / 2)).trans (by norm_num)).trans hK1)
  obtain ⟨M', _, hCb⟩ :=
    norm_pow_le_mul_pow_of_gelfandRadius_lt b (r := η) (hb ▸ pow_pos hrK_pos N₀)
  let C_tot : ℝ := max (M * C₀) (M' * C₀)
  refine le_trans (gelfandRadius_le_of_bound (C := C_tot) (by positivity) fun n ↦ ?_) hr_rho
  have hword_bound : ∀ s : Fin n → Bool, ‖abWord a b s‖ ≤ C_tot * r ^ n := fun s ↦ by
    set q : ℕ := abTrueCount s; have hqn : q ≤ n := abTrueCount_le s
    by_cases hcase : N₀ * q ≤ n
    · obtain ⟨P, t, hword, hPt⟩ :=
        abWord_bound_a (b := b) (le_trans zero_le_one (le_max_left 1 M₀)) hε hCa' s
      have hq_pow : (M * B₀) ^ q * ε ^ (n - q) ≤ r ^ n := calc
        (M * B₀) ^ q * ε ^ (n - q) ≤ ((2 : ℝ) ^ N₀ * ε) ^ q * ε ^ (n - q) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hMB₀ q) (by positivity)
        _ = (2 : ℝ) ^ (N₀ * q) * ε ^ n := by
          rw [mul_pow, pow_mul, mul_assoc, ← pow_add, Nat.add_sub_of_le hqn]
        _ ≤ r ^ n := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hcase)
            (by positivity)).trans_eq (by rw [← mul_pow]; dsimp [ε]; ring_nf)
      calc ‖abWord a b s‖ ≤ M * (‖P‖ * ε ^ t) := (((congrArg norm hword).le.trans
            (norm_mul_le _ _)).trans (mul_le_mul_of_nonneg_left (hCa' t) (norm_nonneg _))).trans_eq
            (by ring)
        _ ≤ C_tot * r ^ n := ((mul_le_mul_of_nonneg_left hPt (by positivity)).trans_eq
            (by ring)).trans ((mul_le_mul_of_nonneg_left hq_pow (by positivity)).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    · have hnq : n ≤ N₀ * q := by omega
      obtain ⟨u, hu, hword⟩ := abWord_bound_b hab hba s
      have hu_norm : ‖u‖ ≤ C₀ * K ^ n := (inACWord_norm_le hu).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK1 (Nat.sub_le n q)) (by positivity))
      have hηK : η ^ q * K ^ n ≤ r ^ n := calc
        η ^ q * K ^ n = (r / K) ^ (N₀ * q) * K ^ n := by dsimp [η]; rw [← pow_mul]
        _ ≤ (r / K) ^ n * K ^ n := mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one hrK_pos.le hrK_le hnq) (by positivity)
        _ = r ^ n := by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hK.ne')]
      calc ‖abWord a b s‖ ≤ (M' * C₀) * (η ^ q * K ^ n) :=
            (((congrArg norm hword).le.trans (norm_mul_le _ _)).trans
              (mul_le_mul (hCb q) hu_norm (norm_nonneg _) (by positivity))).trans_eq (by ring)
        _ ≤ C_tot * r ^ n := (mul_le_mul_of_nonneg_left hηK (by positivity)).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  calc ‖(a + b) ^ n‖ ≤ ∑ s : Fin n → Bool, ‖abWord a b s‖ :=
        (congrArg norm (pow_add_eq_sum_abWord a b n)).le.trans (norm_sum_le _ _)
    _ ≤ ∑ _s : Fin n → Bool, C_tot * r ^ n := Finset.sum_le_sum fun s _ ↦ hword_bound s
    _ = C_tot * (2 * r) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, mul_pow]; push_cast; ring

end QuasinilpotentLemmas

section QuasinilpotentCounterexamples

/-- Scalar counterexample when $a \in \mathcal{A}^{\mathrm{qnil}}$ is omitted: on $\mathbb{C}$,
$a = 1, b = 0$ are $\{a, b\}$-weakly commutative with $b \in \mathbb{C}^{\mathrm{qnil}}$, yet
$a + b = 1 \notin \mathbb{C}^{\mathrm{qnil}}$. -/
theorem complex_not_isQuasinilpotent_add_of_isWeaklyCommutativePair :
    IsWeaklyCommutativePair (1 : ℂ) 0 ∧ IsQuasinilpotent (0 : ℂ) ∧
      ¬ IsQuasinilpotent ((1 : ℂ) + 0) := by
  refine ⟨isWeaklyCommutativePair_iff.mpr ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩, isQuasinilpotent_zero,
    fun h ↦ by simp [isQuasinilpotent_iff] at h⟩

private abbrev CEBase : Type := ℂ × ℂ
private abbrev CESpace : Type := CEBase × CEBase

private noncomputable def ceSwap : CEBase →L[ℂ] CEBase :=
  ContinuousLinearMap.prod (ContinuousLinearMap.snd ℂ ℂ ℂ) (ContinuousLinearMap.fst ℂ ℂ ℂ)

private noncomputable def ceFlip : CEBase →L[ℂ] CEBase :=
  ContinuousLinearMap.prod (ContinuousLinearMap.fst ℂ ℂ ℂ) (-ContinuousLinearMap.snd ℂ ℂ ℂ)

private noncomputable def ceOpA : CESpace →L[ℂ] CESpace := ceSwap.prodMap ceSwap

private noncomputable def ceOpB : CESpace →L[ℂ] CESpace :=
  (ContinuousLinearMap.inl ℂ CEBase CEBase).comp
    (ceFlip.comp (ContinuousLinearMap.snd ℂ CEBase CEBase))

@[simp] private lemma ceOpA_apply (p : CESpace) : ceOpA p = ((p.1.2, p.1.1), (p.2.2, p.2.1)) := rfl
@[simp] private lemma ceOpB_apply (p : CESpace) : ceOpB p = ((p.2.1, -p.2.2), (0, 0)) := rfl

/-- Nonzero, non-commuting operator counterexample in
$\mathcal{B}((\mathbb{C} \times \mathbb{C}) \times (\mathbb{C} \times \mathbb{C}))$:
$a$ and $b$ are nonzero, do not commute, and are $\{a, b\}$-weakly commutative with
$b \in \mathcal{A}^{\mathrm{qnil}}$, yet $a + b \notin \mathcal{A}^{\mathrm{qnil}}$. -/
theorem exists_op_not_isQuasinilpotent_add_of_isWeaklyCommutativePair :
    ∃ (A : Type) (_ : NormedRing A) (_ : NormedAlgebra ℂ A) (_ : CompleteSpace A) (a b : A),
      a ≠ 0 ∧ b ≠ 0 ∧ a * b ≠ b * a ∧ IsWeaklyCommutativePair a b ∧
        IsQuasinilpotent b ∧ ¬ IsQuasinilpotent (a + b) := by
  refine ⟨CESpace →L[ℂ] CESpace, inferInstance, inferInstance, inferInstance, ceOpA, ceOpB,
    ?_, ?_, ?_, isWeaklyCommutativePair_iff.mpr ⟨⟨-ceOpB, ?_, ?_⟩, ⟨-ceOpA, ?_, ?_⟩⟩, ?_, ?_⟩
  · intro h; have hv := congrArg (fun T : CESpace →L[ℂ] CESpace ↦ (T ((0, 1), (0, 0))).1.1) h
    norm_num at hv
  · intro h; have hv := congrArg (fun T : CESpace →L[ℂ] CESpace ↦ (T ((0, 0), (1, 0))).1.1) h
    norm_num at hv
  · intro h; have hv := congrArg (fun T : CESpace →L[ℂ] CESpace ↦ (T ((0, 0), (1, 0))).1.2) h
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ceOpA_apply, ceOpB_apply] at hv
    norm_num at hv
  · exact ContinuousLinearMap.ext fun p ↦ by simp [ContinuousLinearMap.mul_def]
  · exact ContinuousLinearMap.ext fun p ↦ by simp [ContinuousLinearMap.mul_def]
  · exact ContinuousLinearMap.ext fun p ↦ by simp [ContinuousLinearMap.mul_def]
  · exact ContinuousLinearMap.ext fun p ↦ by simp [ContinuousLinearMap.mul_def]
  · exact IsNilpotent.isQuasinilpotent
      ⟨2, ContinuousLinearMap.ext fun p ↦ by simp [sq, ContinuousLinearMap.mul_def]⟩
  · intro hqn
    have hsq : (ceOpA + ceOpB) ^ 2 = 1 := ContinuousLinearMap.ext fun ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ ↦ by
      simp [sq, ContinuousLinearMap.mul_def]
    have h1 : IsQuasinilpotent (1 : CESpace →L[ℂ] CESpace) := hsq ▸ hqn.pow two_ne_zero
    exact @not_isUnit_zero (CESpace →L[ℂ] CESpace) _ _ (by simpa using h1.isUnit_one_sub)

end QuasinilpotentCounterexamples

/-! ### 2. Intertwining of g-Drazin Inverses, Double Commutant, and Peirce Splitting -/

section IntertwiningAndPeirce

variable {A : Type*} [NormedRing A]

private lemma mul_gDrazinInverse_mul_commute_helper {a b : A} (ha : IsGDrazinInvertible a)
    (ha2b : a ^ 2 * b = b * a ^ 2) :
    a * gDrazinInverse a * b = b * (a * gDrazinInverse a) := by
  set d := gDrazinInverse a; have hd := ha.isGDrazinInverseOf_gDrazinInverse
  have hpow2 : ∀ n : ℕ, a ^ (2 * n) * b = b * a ^ (2 * n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [mul_add, mul_one, pow_add, mul_assoc, ha2b, ← mul_assoc, ih, mul_assoc, ← pow_add]
  have hr : a * d * b * (1 - a * d) = 0 := by
    refine eq_zero_of_norm_le_pow_mul_norm_pow (x := d) (d := a - a ^ 2 * d) (C₀ := ‖b‖)
      hd.isQuasinilpotent_sub_sq_mul fun n hn ↦ ⟨2 * n, by omega, ?_⟩
    have hn2 : 1 ≤ 2 * n := by omega
    have heq : a * d * b * (1 - a * d) = d ^ (2 * n) * b * (a - a ^ 2 * d) ^ (2 * n) := calc
      a * d * b * (1 - a * d) = (d ^ (2 * n) * a ^ (2 * n)) * b * (1 - a * d) := by
        rw [← (hd.commute.pow_pow (2 * n) (2 * n)).eq,
          pow_mul_pow_eq_mul_of_commute_of_mul_self hd.commute hd.mul_self hn2]
      _ = d ^ (2 * n) * b * (a - a ^ 2 * d) ^ (2 * n) := by
        simp only [mul_assoc]
        rw [← mul_assoc (a ^ (2 * n)) b, hpow2 n, mul_assoc, hd.pow_mul_one_sub_mul_eq hn2]
    rw [heq]
    exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (norm_nonneg _))).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (norm_pow_le' d hn2) (norm_nonneg _)) (norm_nonneg _))
  have hl : (1 - a * d) * b * (a * d) = 0 := by
    refine eq_zero_of_norm_le_pow_mul_norm_pow (x := d) (d := a - a ^ 2 * d) (C₀ := ‖b‖)
      hd.isQuasinilpotent_sub_sq_mul fun n hn ↦ ⟨2 * n, by omega, ?_⟩
    have hn2 : 1 ≤ 2 * n := by omega
    have had_pow : a * d = a ^ (2 * n) * d ^ (2 * n) :=
      (pow_mul_pow_eq_mul_of_commute_of_mul_self hd.commute hd.mul_self hn2).symm
    have heq : (1 - a * d) * b * (a * d) = (a - a ^ 2 * d) ^ (2 * n) * b * d ^ (2 * n) := calc
      (1 - a * d) * b * (a * d) = (1 - a * d) * b * (a ^ (2 * n) * d ^ (2 * n)) := by
        nth_rw 2 [had_pow]
      _ = (1 - a * d) * (b * a ^ (2 * n)) * d ^ (2 * n) := by simp only [mul_assoc]
      _ = ((1 - a * d) * a ^ (2 * n)) * b * d ^ (2 * n) := by rw [← hpow2 n]; simp only [mul_assoc]
      _ = (a - a ^ 2 * d) ^ (2 * n) * b * d ^ (2 * n) := by rw [hd.one_sub_mul_mul_pow_eq hn2]
    rw [heq]
    exact (((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (norm_nonneg _))).trans (mul_le_mul_of_nonneg_left (norm_pow_le' d hn2)
        (by positivity))).trans_eq (by ring)
  exact (sub_eq_zero.mp (by simpa [mul_sub] using hr)).trans
    (sub_eq_zero.mp (by simpa [sub_mul, mul_assoc] using hl)).symm

/-- **Intertwining of spectral idempotents and g-Drazin inverses under weak commutativity**:
if $a \in A^d$ and $a b = c a$, $b a = a c$, then $a a^d$ commutes with both $b$ and $c$,
while $a^d b = c a^d$ and $a^d c = b a^d$. -/
theorem gDrazin_commute_of_weak_witness {a b c : A} (ha : IsGDrazinInvertible a)
    (hab : a * b = c * a) (hba : b * a = a * c) :
    a * gDrazinInverse a * b = b * (a * gDrazinInverse a) ∧
      a * gDrazinInverse a * c = c * (a * gDrazinInverse a) ∧
      gDrazinInverse a * b = c * gDrazinInverse a ∧
      gDrazinInverse a * c = b * gDrazinInverse a := by
  have ha2b : a ^ 2 * b = b * a ^ 2 := by rw [sq, mul_assoc, hab, ← mul_assoc, ← hba, ← mul_assoc]
  have ha2c : a ^ 2 * c = c * a ^ 2 := by rw [sq, mul_assoc, ← hba, ← mul_assoc, hab, ← mul_assoc]
  have h1 := mul_gDrazinInverse_mul_commute_helper ha ha2b
  have h2 := mul_gDrazinInverse_mul_commute_helper ha ha2c
  set d := gDrazinInverse a
  have hda : a * d = d * a := (commute_gDrazinInverse a).eq
  have hd_self : d * a * d = d := gDrazinInverse_mul_self a
  have h3 : d * b = c * d := calc
    d * b = (d * a * d) * b := by rw [hd_self]
    _ = d * (a * d * b) := by simp only [mul_assoc]
    _ = d * (b * a) * d := by rw [h1]; simp only [mul_assoc]
    _ = (d * a) * c * d := by rw [hba]; simp only [mul_assoc]
    _ = ((a * d) * c) * d := by rw [← hda]
    _ = (c * (a * d)) * d := by rw [h2]
    _ = c * (d * a * d) := by rw [hda, mul_assoc]
    _ = c * d := by rw [hd_self]
  have h4 : d * c = b * d := calc
    d * c = (d * a * d) * c := by rw [hd_self]
    _ = d * (a * d * c) := by simp only [mul_assoc]
    _ = d * (c * a) * d := by rw [h2]; simp only [mul_assoc]
    _ = (d * a) * b * d := by rw [← hab]; simp only [mul_assoc]
    _ = ((a * d) * b) * d := by rw [← hda]
    _ = (b * (a * d)) * d := by rw [h1]
    _ = b * (d * a * d) := by rw [hda, mul_assoc]
    _ = b * d := by rw [hd_self]
  exact ⟨h1, h2, h3, h4⟩

/-- If $a \in A^d$ and $a, b$ are $a$-weakly commutative, then $a a^d$ commutes with $b$. -/
theorem commute_mul_gDrazinInverse_of_isLeftWeaklyCommutative {a b : A}
    (ha : IsGDrazinInvertible a) (h : IsLeftWeaklyCommutative a b) :
    Commute (a * gDrazinInverse a) b := by
  rcases isLeftWeaklyCommutative_iff.mp h with ⟨c, hab, hba⟩
  exact (gDrazin_commute_of_weak_witness ha hab hba).1

/-- Double-commutant theorem: if $y$ commutes with $a \in A^d$, then $y$ commutes with $a^d$. -/
theorem IsGDrazinInvertible.commute_gDrazinInverse_of_commute {a y : A}
    (ha : IsGDrazinInvertible a) (hy : Commute a y) : Commute (gDrazinInverse a) y :=
  (gDrazin_commute_of_weak_witness ha hy.eq hy.symm.eq).2.2.1

/-- If $y$ commutes with $a \in A$, then $y$ commutes with $a^d$ (even if $a \notin A^d$). -/
theorem commute_gDrazinInverse_of_commute {a y : A} (hy : Commute a y) :
    Commute (gDrazinInverse a) y := by
  by_cases ha : IsGDrazinInvertible a
  · exact ha.commute_gDrazinInverse_of_commute hy
  · rw [gDrazinInverse_eq_zero_of_not_isGDrazinInvertible ha]; exact Commute.zero_left y

/-- If $y$ commutes with $a \in A$, then $y$ commutes with `gDrazinSpectralIdempotent a`. -/
theorem commute_gDrazinSpectralIdempotent_of_commute {a y : A} (hy : Commute a y) :
    Commute (gDrazinSpectralIdempotent a) y :=
  (Commute.one_left y).sub_left (hy.mul_left (commute_gDrazinInverse_of_commute hy))

private lemma sq_mul_idempotent_of_commute {e z : A} (he : IsIdempotentElem e)
    (hce : Commute e z) : (e * z) ^ 2 = e * z ^ 2 := by
  calc (e * z) ^ 2 = e * (z * e) * z := by rw [sq]; simp only [mul_assoc]
    _ = (e * e) * (z * z) := by rw [← hce.eq]; simp only [mul_assoc]
    _ = e * z ^ 2 := by rw [he.eq, sq]

private lemma isGDrazinInverseOf_mul_idempotent_left {e z w : A} (he : IsIdempotentElem e)
    (hce : Commute e z) (hw : IsGDrazinInverseOf z w) (hwe : Commute e w) :
    IsGDrazinInverseOf (e * z) (e * w) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy]
    calc (e * z) * (e * w) = e * ((z * e) * w) := by simp only [mul_assoc]
      _ = e * ((e * z) * w) := by rw [← hce.eq]
      _ = (e * e) * (z * w) := by simp only [mul_assoc]
      _ = (e * e) * (w * z) := by rw [hw.commute.eq]
      _ = e * (e * w) * z := by simp only [mul_assoc]
      _ = e * (w * e) * z := by rw [hwe.eq]
      _ = (e * w) * (e * z) := by simp only [mul_assoc]
  · calc (e * w) * (e * z) * (e * w) = e * (w * e) * (z * (e * w)) := by simp only [mul_assoc]
      _ = e * (e * w) * (z * (w * e)) := by rw [← hwe.eq]
      _ = (e * e) * (w * z * w) * e := by simp only [mul_assoc]
      _ = (e * e) * w * e := by rw [hw.mul_self]
      _ = e * (w * e) := by rw [he.eq]; simp only [mul_assoc]
      _ = e * (e * w) := by rw [← hwe.eq]
      _ = e * w := by rw [← mul_assoc, he.eq]
  · have hsub : e * z - (e * z) ^ 2 * (e * w) = e * (z - z ^ 2 * w) := by
      calc e * z - (e * z) ^ 2 * (e * w)
          = e * z - (e * z ^ 2) * (e * w) := by rw [sq_mul_idempotent_of_commute he hce]
        _ = e * z - e * (z ^ 2 * e) * w := by simp only [mul_assoc]
        _ = e * z - e * (e * z ^ 2) * w := by rw [(hce.pow_right 2).symm.eq]
        _ = e * z - (e * e) * (z ^ 2 * w) := by simp only [mul_assoc]
        _ = e * z - e * (z ^ 2 * w) := by rw [he.eq]
        _ = e * (z - z ^ 2 * w) := by rw [mul_sub]
    rw [hsub]
    exact (hce.sub_right ((hce.pow_right 2).mul_right hwe)).isQuasinilpotent_mul_right
      hw.isQuasinilpotent_sub_sq_mul

private lemma idempotent_mul_eq_of_isGDrazinInverseOf {e z w : A} (he : IsIdempotentElem e)
    (hce : Commute e z) (hz : IsGDrazinInvertible (e * z)) (hw : w = gDrazinInverse (e * z)) :
    e * w = w ∧ w * e = w := by
  have hcz : Commute (e * z) e := by
    rw [Commute, SemiconjBy, mul_assoc, ← hce.eq, ← mul_assoc, he.eq]
  have hwc : Commute w e := hw ▸ hz.commute_gDrazinInverse_of_commute hcz
  have hinv := hw ▸ hz.isGDrazinInverseOf_gDrazinInverse
  have hew : e * w = w := calc
    e * w = w * ((e * e) * z) * w := by
      nth_rw 1 [← hinv.mul_self]; simp only [mul_assoc]; rw [← mul_assoc e w, ← hwc.eq, mul_assoc]
    _ = w := by rw [he.eq, hinv.mul_self]
  exact ⟨hew, hwc.eq.trans hew⟩

/-- **Peirce diagonal splitting for g-Drazin invertibility**: if $p \in A$ is an idempotent
commuting with $z \in A$, then $z \in A^d$ if and only if $p z \in A^d$ and $(1 - p) z \in A^d$. -/
theorem isGDrazinInvertible_iff_mul_idempotent {p z : A} (hp : IsIdempotentElem p)
    (hcp : Commute p z) :
    IsGDrazinInvertible z ↔ IsGDrazinInvertible (p * z) ∧ IsGDrazinInvertible ((1 - p) * z) := by
  have h1p := hp.one_sub; have hc1p : Commute (1 - p) z := (Commute.one_left z).sub_left hcp
  constructor
  · intro hz
    have hpw := (hz.commute_gDrazinInverse_of_commute hcp.symm).symm
    exact ⟨⟨p * gDrazinInverse z, isGDrazinInverseOf_mul_idempotent_left hp hcp
        hz.isGDrazinInverseOf_gDrazinInverse hpw⟩,
      ⟨(1 - p) * gDrazinInverse z, isGDrazinInverseOf_mul_idempotent_left h1p hc1p
        hz.isGDrazinInverseOf_gDrazinInverse ((Commute.one_left _).sub_left hpw)⟩⟩
  · rintro ⟨hz₁, hz₂⟩
    set w₁ := gDrazinInverse (p * z); set w₂ := gDrazinInverse ((1 - p) * z)
    have hw₁ := hz₁.isGDrazinInverseOf_gDrazinInverse
    have hw₂ := hz₂.isGDrazinInverseOf_gDrazinInverse
    obtain ⟨hpw₁, hw₁p⟩ := idempotent_mul_eq_of_isGDrazinInverseOf hp hcp hz₁ (w := w₁) rfl
    obtain ⟨h1pw₂, hw₂1p⟩ := idempotent_mul_eq_of_isGDrazinInverseOf h1p hc1p hz₂ (w := w₂) rfl
    have hw₁1p : w₁ * (1 - p) = 0 := by rw [← hw₁p, mul_assoc, hp.mul_one_sub_self, mul_zero]
    have hw₂p : w₂ * p = 0 := by rw [← hw₂1p, mul_assoc, hp.one_sub_mul_self, mul_zero]
    have hzw₁ : z * w₁ = (p * z) * w₁ := by
      nth_rw 1 [← hpw₁]; rw [← mul_assoc, hcp.eq, mul_assoc]
    have hw₁z : w₁ * z = w₁ * (p * z) := by
      nth_rw 1 [← hw₁p]; rw [mul_assoc w₁ p z]
    have hzw₂ : z * w₂ = ((1 - p) * z) * w₂ := by
      nth_rw 1 [← h1pw₂]; rw [← mul_assoc, hc1p.eq, mul_assoc]
    have hw₂z : w₂ * z = w₂ * ((1 - p) * z) := by
      nth_rw 1 [← hw₂1p]; rw [mul_assoc w₂ (1 - p) z]
    refine ⟨w₁ + w₂, ?_, ?_, ?_⟩
    · rw [Commute, SemiconjBy, mul_add, add_mul, hzw₁, hw₁.commute.eq, ← hw₁z,
        hzw₂, hw₂.commute.eq, ← hw₂z]
    · calc (w₁ + w₂) * z * (w₁ + w₂)
          = w₁ * z * w₁ + (w₁ * (z * w₂) + w₂ * (z * w₁)) + w₂ * z * w₂ := by noncomm_ring
        _ = w₁ * (p * z) * w₁ + (w₁ * ((1 - p) * z * w₂) + w₂ * (p * z * w₁)) +
              w₂ * ((1 - p) * z) * w₂ := by rw [hw₁z, hw₂z, hzw₂, hzw₁]
        _ = w₁ + (w₁ * (1 - p) * (z * w₂) + w₂ * p * (z * w₁)) + w₂ := by
            dsimp only [w₁, w₂] at hw₁ hw₂ ⊢
            rw [hw₁.mul_self, hw₂.mul_self]; simp only [mul_assoc]
        _ = w₁ + w₂ := by rw [hw₁1p, hw₂p]; simp
    · have hz1 : z ^ 2 * w₁ = (p * z) ^ 2 * w₁ := calc
        z ^ 2 * w₁ = z ^ 2 * (p * w₁) := by nth_rw 1 [← hpw₁]
        _ = (p * z ^ 2) * w₁ := by rw [← mul_assoc, (hcp.pow_right 2).eq]
        _ = (p * z) ^ 2 * w₁ := by rw [sq_mul_idempotent_of_commute hp hcp]
      have hz2 : z ^ 2 * w₂ = ((1 - p) * z) ^ 2 * w₂ := calc
        z ^ 2 * w₂ = z ^ 2 * ((1 - p) * w₂) := by nth_rw 1 [← h1pw₂]
        _ = ((1 - p) * z ^ 2) * w₂ := by rw [← mul_assoc, (hc1p.pow_right 2).eq]
        _ = ((1 - p) * z) ^ 2 * w₂ := by rw [sq_mul_idempotent_of_commute h1p hc1p]
      have hsum_sq : z - z ^ 2 * (w₁ + w₂) =
          (p * z - (p * z) ^ 2 * w₁) + ((1 - p) * z - ((1 - p) * z) ^ 2 * w₂) := by
        rw [mul_add, ← hz1, ← hz2]
        calc z - (z ^ 2 * w₁ + z ^ 2 * w₂)
            = (p * z + (1 - p) * z) - (z ^ 2 * w₁ + z ^ 2 * w₂) := by
              rw [← add_mul, add_sub_cancel, one_mul]
          _ = (p * z - z ^ 2 * w₁) + ((1 - p) * z - z ^ 2 * w₂) := by abel
      have hmul0 : (p * z - (p * z) ^ 2 * w₁) * ((1 - p) * z - ((1 - p) * z) ^ 2 * w₂) = 0 := by
        have hL : p * z - (p * z) ^ 2 * w₁ = (z - z ^ 2 * w₁) * p := by
          calc p * z - (p * z) ^ 2 * w₁
              = z * p - (p * z ^ 2) * w₁ := by
                rw [← hcp.eq, sq_mul_idempotent_of_commute hp hcp]
            _ = z * p - z ^ 2 * (p * w₁) := by rw [(hcp.pow_right 2).eq, mul_assoc]
            _ = z * p - z ^ 2 * (w₁ * p) := by rw [hpw₁, hw₁p]
            _ = (z - z ^ 2 * w₁) * p := by rw [sub_mul, mul_assoc]
        have hR : (1 - p) * z - ((1 - p) * z) ^ 2 * w₂ = (1 - p) * (z - z ^ 2 * w₂) := by
          rw [sq_mul_idempotent_of_commute h1p hc1p, mul_assoc (1 - p) (z ^ 2) w₂, mul_sub]
        rw [hL, hR, mul_assoc, ← mul_assoc p (1 - p), hp.mul_one_sub_self, zero_mul, mul_zero]
      rw [hsum_sq]
      exact isQuasinilpotent_add_of_mul_eq_zero hw₁.isQuasinilpotent_sub_sq_mul
        hw₂.isQuasinilpotent_sub_sq_mul hmul0

private lemma isWeaklyCommutativePair_mul_idempotent {e a b : A}
    (he : IsIdempotentElem e) (hca : Commute e a) (hcb : Commute e b)
    (hwc : IsWeaklyCommutativePair a b) :
    IsWeaklyCommutativePair (e * a) (e * b) := by
  rcases isWeaklyCommutativePair_iff.mp hwc with ⟨hc₁, hc₂⟩
  rcases isLeftWeaklyCommutative_iff.mp hc₁ with ⟨c₁, h₁₁, h₁₂⟩
  rcases isRightWeaklyCommutative_iff.mp hc₂ with ⟨c₂, h₂₂, h₂₁⟩
  have heab : (e * a) * (e * b) = e * (a * b) * e := by
    rw [mul_assoc e a (e * b), hcb.eq, ← mul_assoc a b e, ← mul_assoc]
  have heba : (e * b) * (e * a) = e * (b * a) * e := by
    rw [mul_assoc e b (e * a), hca.eq, ← mul_assoc b a e, ← mul_assoc]
  refine isWeaklyCommutativePair_iff.mpr ⟨isLeftWeaklyCommutative_iff.mpr ⟨e * c₁ * e, ?_, ?_⟩,
    isRightWeaklyCommutative_iff.mpr ⟨e * c₂ * e, ?_, ?_⟩⟩
  · calc (e * a) * (e * b) = e * (c₁ * (a * e)) := by rw [heab, h₁₁]; simp only [mul_assoc]
      _ = e * (c₁ * (e * a)) := by rw [← hca.eq]
      _ = e * (c₁ * ((e * e) * a)) := by rw [he.eq]
      _ = (e * c₁ * e) * (e * a) := by simp only [mul_assoc]
  · calc (e * b) * (e * a) = (e * (a * c₁)) * e := by rw [heba, h₁₂]
      _ = ((e * e) * a) * (c₁ * e) := by rw [he.eq]; simp only [mul_assoc]
      _ = (e * (e * a)) * (c₁ * e) := by rw [mul_assoc e e a]
      _ = (e * (a * e)) * (c₁ * e) := by rw [hca.eq]
      _ = (e * a) * (e * c₁ * e) := by simp only [mul_assoc]
  · calc (e * a) * (e * b) = (e * (b * c₂)) * e := by rw [heab, h₂₂]
      _ = ((e * e) * b) * (c₂ * e) := by rw [he.eq]; simp only [mul_assoc]
      _ = (e * (e * b)) * (c₂ * e) := by rw [mul_assoc e e b]
      _ = (e * (b * e)) * (c₂ * e) := by rw [hcb.eq]
      _ = (e * b) * (e * c₂ * e) := by simp only [mul_assoc]
  · calc (e * b) * (e * a) = e * (c₂ * (b * e)) := by rw [heba, h₂₁]; simp only [mul_assoc]
      _ = e * (c₂ * (e * b)) := by rw [← hcb.eq]
      _ = e * (c₂ * ((e * e) * b)) := by rw [he.eq]
      _ = (e * c₂ * e) * (e * b) := by simp only [mul_assoc]

end IntertwiningAndPeirce

/-! ### 3. Multiplicative and Additive g-Drazin Theorems -/

section Section5MainTheorems

section MultiplicativeResult

variable {A : Type*} [NormedRing A]

private lemma mul_one_sub_mul_eq_sub_sq_mul {R : Type*} [Ring R] (a x : R) :
    a * (1 - a * x) = a - a ^ 2 * x := by
  rw [mul_sub, mul_one, sq, mul_assoc]

private lemma isGDrazinInverseOf_mul_of_isWeaklyCommutativePair {a b : A}
    (ha : IsGDrazinInvertible a) (hb : IsGDrazinInvertible b) (hwc : IsWeaklyCommutativePair a b) :
    IsGDrazinInverseOf (a * b) (gDrazinInverse b * gDrazinInverse a) := by
  rcases isWeaklyCommutativePair_iff.mp hwc with ⟨hc₁, hc₂⟩
  rcases isLeftWeaklyCommutative_iff.mp hc₁ with ⟨c₁, h₁₁, h₁₂⟩
  rcases isRightWeaklyCommutative_iff.mp hc₂ with ⟨c₂, h₂₂, h₂₁⟩
  set da := gDrazinInverse a; set db := gDrazinInverse b
  have hda := ha.isGDrazinInverseOf_gDrazinInverse; have hdb := hb.isGDrazinInverseOf_gDrazinInverse
  obtain ⟨hpa_b, hpa_c₁, _, _⟩ := gDrazin_commute_of_weak_witness ha h₁₁ h₁₂
  obtain ⟨hqb_a, hqb_c₂, _, _⟩ := gDrazin_commute_of_weak_witness hb h₂₁ h₂₂
  have hda_c : a * da = da * a := hda.commute.eq; have hda_s : da * a * da = da := hda.mul_self
  have hdb_c : b * db = db * b := hdb.commute.eq; have hdb_s : db * b * db = db := hdb.mul_self
  have hpa_db : Commute (a * da) db :=
    (hb.commute_gDrazinInverse_of_commute (Commute.symm hpa_b)).symm
  have hab_x : (a * b) * (db * da) = (b * db) * (a * da) := by
    calc (a * b) * (db * da) = (a * (b * db)) * da := by simp only [mul_assoc]
      _ = (b * db * a) * da := by rw [← hqb_a]
      _ = (b * db) * (a * da) := by rw [mul_assoc]
  have hx_ab : (db * da) * (a * b) = (a * da) * (b * db) := by
    calc (db * da) * (a * b) = db * (da * a) * b := by simp only [mul_assoc]
      _ = (db * (a * da)) * b := by rw [← hda_c]
      _ = ((a * da) * db) * b := by rw [← hpa_db.eq]
      _ = (a * da) * (db * b) := by rw [mul_assoc]
      _ = (a * da) * (b * db) := by rw [← hdb_c]
  refine ⟨hab_x.trans (((Commute.symm hpa_b).symm.mul_right hpa_db).symm.eq.trans hx_ab.symm),
    ?_, ?_⟩
  · calc (db * da) * (a * b) * (db * da) = (a * da) * ((b * db) * db) * da := by
          rw [hx_ab]; simp only [mul_assoc]
      _ = (a * da) * db * da := by rw [hdb_c, hdb_s]
      _ = db * da := by rw [hpa_db.eq, mul_assoc, hda_c, hda_s]
  · set p := 1 - a * da; set q := 1 - b * db
    have hp_b : Commute p b := (Commute.one_left b).sub_left hpa_b
    have hp_c₁ : Commute p c₁ := (Commute.one_left c₁).sub_left hpa_c₁
    have hq_a : Commute q a := (Commute.one_left a).sub_left hqb_a
    have hq_c₂ : Commute q c₂ := (Commute.one_left c₂).sub_left hqb_c₂
    have hpa_bq : Commute (a * da) (b * q) := (Commute.symm hpa_b).symm.mul_right
      ((Commute.one_right _).sub_right ((Commute.symm hpa_b).symm.mul_right hpa_db))
    have hsq : (a * b) ^ 2 * (db * da) = (a ^ 2 * da) * (b ^ 2 * db) := calc
      (a * b) ^ 2 * (db * da) = a * (b * b * db) * (a * da) := by
        rw [sq, mul_assoc, hab_x]; simp only [mul_assoc]
      _ = (a * (a * da)) * (b ^ 2 * db) := by
        rw [← sq b, mul_assoc a (b ^ 2 * db),
          ((Commute.symm hpa_b |>.symm).pow_right 2 |>.mul_right hpa_db).symm.eq, ← mul_assoc]
      _ = (a ^ 2 * da) * (b ^ 2 * db) := by rw [← mul_assoc a a da, ← sq]
    have hsplit : a * b - (a * b) ^ 2 * (db * da) = (a * p) * b + (a * da) * (a * (b * q)) := by
      rw [hsq]
      calc a * b - (a ^ 2 * da) * (b ^ 2 * db)
          = (a - a ^ 2 * da) * b + (a ^ 2 * da) * (b - b ^ 2 * db) := by noncomm_ring
        _ = (a * p) * b + (a * da) * (a * (b * q)) := by
            rw [← mul_one_sub_mul_eq_sub_sq_mul, ← mul_one_sub_mul_eq_sub_sq_mul]; congr 1
            calc a ^ 2 * da * (b * q)
                = (a * (a * da)) * (b * q) := by rw [sq]; simp only [mul_assoc]
              _ = (a * da) * (a * (b * q)) := by rw [hda.commute_mul.eq, mul_assoc]
    have hqn1 : IsQuasinilpotent ((a * p) * b) := by
      refine isQuasinilpotent_mul_of_isLeftWeaklyCommutative
        (isLeftWeaklyCommutative_iff.mpr ⟨c₁ * p, ?_, ?_⟩)
        (by rw [mul_one_sub_mul_eq_sub_sq_mul]; exact hda.isQuasinilpotent_sub_sq_mul)
      · calc (a * p) * b = c₁ * (a * p) := by rw [mul_assoc, hp_b.eq, ← mul_assoc, h₁₁, mul_assoc]
          _ = c₁ * (p * a * p) := by
              rw [← hda.commute_one_sub_mul.eq, mul_assoc a p, hda.isIdempotentElem_one_sub_mul.eq]
          _ = (c₁ * p) * (a * p) := by simp only [mul_assoc]
      · calc b * (a * p) = a * (c₁ * p) := by rw [← mul_assoc, h₁₂, mul_assoc]
          _ = a * (p * (p * c₁)) := by
              rw [← hp_c₁.eq, ← mul_assoc p p c₁, hda.isIdempotentElem_one_sub_mul.eq]
          _ = (a * p) * (c₁ * p) := by rw [hp_c₁.eq]; simp only [mul_assoc]
    have hqn2 : IsQuasinilpotent ((a * da) * (a * (b * q))) := by
      refine (hda.commute_mul.symm.mul_right hpa_bq).isQuasinilpotent_mul_right ?_
      refine isQuasinilpotent_mul_comm (isQuasinilpotent_mul_of_isLeftWeaklyCommutative
        (isLeftWeaklyCommutative_iff.mpr ⟨c₂ * q, ?_, ?_⟩)
        (by rw [mul_one_sub_mul_eq_sub_sq_mul]; exact hdb.isQuasinilpotent_sub_sq_mul))
      · calc (b * q) * a = c₂ * (b * q) := by rw [mul_assoc, hq_a.eq, ← mul_assoc, h₂₁, mul_assoc]
          _ = c₂ * (q * b * q) := by
              rw [← hdb.commute_one_sub_mul.eq, mul_assoc b q, hdb.isIdempotentElem_one_sub_mul.eq]
          _ = (c₂ * q) * (b * q) := by simp only [mul_assoc]
      · calc a * (b * q) = b * (c₂ * q) := by rw [← mul_assoc, h₂₂, mul_assoc]
          _ = b * (q * (q * c₂)) := by
              rw [← hq_c₂.eq, ← mul_assoc q q c₂, hdb.isIdempotentElem_one_sub_mul.eq]
          _ = (b * q) * (c₂ * q) := by rw [hq_c₂.eq]; simp only [mul_assoc]
    have hmul0 : ((a * p) * b) * ((a * da) * (a * (b * q))) = 0 := by
      calc ((a * p) * b) * ((a * da) * (a * (b * q)))
          = a * b * (p * (a * da)) * (a * (b * q)) := by
            simp only [mul_assoc]; rw [← mul_assoc p b, hp_b.eq, mul_assoc]
        _ = 0 := by dsimp [p]; rw [hda.isIdempotentElem_mul.one_sub_mul_self]; simp
    rw [hsplit]; exact isQuasinilpotent_add_of_mul_eq_zero hqn1 hqn2 hmul0

/-- **Multiplicative property of the g-Drazin inverse**: if $a, b \in A^d$ are
$\{a, b\}$-weakly commutative, then $a b \in A^d$. -/
theorem isGDrazinInvertible_mul_of_isWeaklyCommutativePair {a b : A}
    (ha : IsGDrazinInvertible a) (hb : IsGDrazinInvertible b) (hwc : IsWeaklyCommutativePair a b) :
    IsGDrazinInvertible (a * b) :=
  ⟨gDrazinInverse b * gDrazinInverse a,
    isGDrazinInverseOf_mul_of_isWeaklyCommutativePair ha hb hwc⟩

/-- Formula $(a b)^d = b^d a^d$ for $\{a, b\}$-weakly commutative g-Drazin invertible elements. -/
theorem gDrazinInverse_mul_of_isWeaklyCommutativePair {a b : A}
    (ha : IsGDrazinInvertible a) (hb : IsGDrazinInvertible b) (hwc : IsWeaklyCommutativePair a b) :
    gDrazinInverse (a * b) = gDrazinInverse b * gDrazinInverse a :=
  (isGDrazinInverseOf_mul_of_isWeaklyCommutativePair ha hb hwc).eq_gDrazinInverse.symm

end MultiplicativeResult

section CompleteBanachResults

variable {A : Type*} [NormedRing A] [CompleteSpace A]

private lemma isUnit_one_add_inv_sq_mul {a b : A} (ha : IsUnit a) (hb : IsQuasinilpotent b)
    (hwc : IsWeaklyCommutativePair a b) :
    IsUnit (1 + (↑ha.unit⁻¹ : A) ^ 2 * (a * b)) ∧
      a * (1 + (↑ha.unit⁻¹ : A) ^ 2 * (a * b)) = a + b := by
  rcases isWeaklyCommutativePair_iff.mp hwc with ⟨hc₁, hc₂⟩
  let u := ha.unit; let uinv : A := ↑u⁻¹; have hua : (u : A) = a := ha.unit_spec
  have ha2b : a ^ 2 * b = b * a ^ 2 := hc₁.sq_mul_eq
  have hmul_l : uinv ^ 2 * a ^ 2 = 1 := by
    rw [sq, sq, mul_assoc uinv, ← mul_assoc uinv a, ← hua, u.inv_mul, one_mul, u.inv_mul]
  have hmul_r : a ^ 2 * uinv ^ 2 = 1 := by
    rw [sq, sq, mul_assoc a, ← mul_assoc a uinv, ← hua, u.mul_inv, one_mul, u.mul_inv]
  have hu2_b : Commute (uinv ^ 2) b := by
    rw [Commute, SemiconjBy]
    calc uinv ^ 2 * b = uinv ^ 2 * (b * (a ^ 2 * uinv ^ 2)) := by rw [hmul_r, mul_one]
      _ = uinv ^ 2 * ((b * a ^ 2) * uinv ^ 2) := by rw [mul_assoc b]
      _ = uinv ^ 2 * ((a ^ 2 * b) * uinv ^ 2) := by rw [ha2b]
      _ = (uinv ^ 2 * a ^ 2) * b * uinv ^ 2 := by simp only [mul_assoc]
      _ = b * uinv ^ 2 := by rw [hmul_l, one_mul]
  have hu2_a : Commute (uinv ^ 2) a :=
    (by rw [← hua]; exact u.commute_coe_inv.symm : Commute uinv a).pow_left 2
  have hba_l : IsLeftWeaklyCommutative b a :=
    (isRightWeaklyCommutative_iff_isLeftWeaklyCommutative_swap a b).mp hc₂
  have hqn_ab :=
    isQuasinilpotent_mul_comm (isQuasinilpotent_mul_of_isLeftWeaklyCommutative hba_l hb)
  have hunit : IsUnit (1 + uinv ^ 2 * (a * b)) := by
    simpa [sub_neg_eq_add] using
      ((hu2_a.mul_right hu2_b).isQuasinilpotent_mul_right hqn_ab).neg.isUnit_one_sub
  refine ⟨hunit, ?_⟩
  rw [mul_add, mul_one]; congr 1
  calc a * (uinv ^ 2 * (a * b)) = (a * uinv) * (uinv * a) * b := by rw [sq]; simp only [mul_assoc]
    _ = b := by rw [← hua, u.mul_inv, u.inv_mul, one_mul, one_mul]

/-- **Quasinilpotent perturbation of a unit under weak commutativity**: if $a \in A^\times$,
$b \in A^{\mathrm{qnil}}$, and $a, b$ are $\{a, b\}$-weakly commutative, then
$a + b \in A^\times$. -/
theorem isUnit_add_of_isUnit_of_isQuasinilpotent {a b : A} (ha : IsUnit a)
    (hb : IsQuasinilpotent b) (hwc : IsWeaklyCommutativePair a b) : IsUnit (a + b) := by
  obtain ⟨hv, hfac⟩ := isUnit_one_add_inv_sq_mul ha hb hwc
  exact hfac ▸ ha.mul hv

/-- Explicit inverse $(a + b)^{-1} = (1 + a^{-2} a b)^{-1} a^{-1}$ for $\{a, b\}$-weakly
commutative perturbation of a unit $a$ by a quasinilpotent $b$. -/
theorem ringInverse_add_of_isUnit_of_isQuasinilpotent {a b : A} (ha : IsUnit a)
    (hb : IsQuasinilpotent b) (hwc : IsWeaklyCommutativePair a b) :
    Ring.inverse (a + b) = Ring.inverse (1 + Ring.inverse a ^ 2 * (a * b)) * Ring.inverse a := by
  obtain ⟨hv, hfac⟩ := isUnit_one_add_inv_sq_mul ha hb hwc
  let u := ha.unit; let v := hv.unit; have hua : (u : A) = a := ha.unit_spec
  have hinv_a : Ring.inverse a = (↑u⁻¹ : A) := by rw [← hua, Ring.inverse_unit]
  have hva : (v : A) = 1 + Ring.inverse a ^ 2 * (a * b) := by rw [hinv_a]; exact hv.unit_spec
  have huv : ((u * v : Aˣ) : A) = a + b := by rw [Units.val_mul, hua, hva, hinv_a, hfac]
  rw [← huv, Ring.inverse_unit (u * v), mul_inv_rev, Units.val_mul, ← hinv_a, ← hva,
    Ring.inverse_unit v]

private lemma isGDrazinInverseOf_add_of_isGDrazinInvertible_of_isQuasinilpotent {a b : A}
    (ha : IsGDrazinInvertible a) (hb : IsQuasinilpotent b) (hwc : IsWeaklyCommutativePair a b) :
    IsUnit (1 + gDrazinInverse a * b) ∧
      IsGDrazinInverseOf (a + b) (Ring.inverse (1 + gDrazinInverse a * b) * gDrazinInverse a) := by
  rcases isWeaklyCommutativePair_iff.mp hwc with ⟨hc₁, hc₂⟩
  rcases isLeftWeaklyCommutative_iff.mp hc₁ with ⟨c₁, h₁₁, h₁₂⟩
  set d := gDrazinInverse a; set p := a * d
  have hd := ha.isGDrazinInverseOf_gDrazinInverse
  have hda : a * d = d * a := hd.commute.eq; have hd_self : d * a * d = d := hd.mul_self
  obtain ⟨hpb, _, hdb, hdc₁⟩ := gDrazin_commute_of_weak_witness ha h₁₁ h₁₂
  have hba_l : IsLeftWeaklyCommutative b a :=
    (isRightWeaklyCommutative_iff_isLeftWeaklyCommutative_swap a b).mp hc₂
  have hqn_ba := isQuasinilpotent_mul_of_isLeftWeaklyCommutative hba_l hb
  have hqn_ab := isQuasinilpotent_mul_comm hqn_ba
  have hd2b : Commute (d ^ 2) b := by
    rw [Commute, SemiconjBy, sq, mul_assoc, hdb, ← mul_assoc, hdc₁, mul_assoc]
  have hd2a : Commute (d ^ 2) a := hd.commute.symm.pow_left 2
  have hda_d2 : d = d ^ 2 * a := calc d = d * (a * d) := by rw [← mul_assoc, hd_self]
    _ = d ^ 2 * a := by rw [hda, ← mul_assoc, ← sq]
  have hda_d2r : d = a * d ^ 2 := calc d = (d * a) * d := hd_self.symm
    _ = a * d ^ 2 := by rw [← hda, mul_assoc, sq]
  have hqn_db : IsQuasinilpotent (d * b) := by
    rw [show d * b = d ^ 2 * (a * b) by nth_rw 1 [hda_d2]; rw [mul_assoc]]
    exact (hd2a.mul_right hd2b).isQuasinilpotent_mul_right hqn_ab
  have hqn_bd : IsQuasinilpotent (b * d) := by
    rw [show b * d = (b * a) * d ^ 2 by nth_rw 1 [hda_d2r]; rw [mul_assoc]]
    exact (hd2b.mul_right hd2a).symm.isQuasinilpotent_mul_left hqn_ba
  have hu : IsUnit (1 + d * b) := by simpa [sub_neg_eq_add] using hqn_db.neg.isUnit_one_sub
  have hv : IsUnit (1 + b * d) := by simpa [sub_neg_eq_add] using hqn_bd.neg.isUnit_one_sub
  let u := hu.unit; let v := hv.unit
  have hu_val : (u : A) = 1 + d * b := hu.unit_spec
  have hv_val : (v : A) = 1 + b * d := hv.unit_spec
  have hinv_u : Ring.inverse (1 + d * b) = (↑u⁻¹ : A) := by rw [← hu_val, Ring.inverse_unit]
  have hduv : (↑u⁻¹ : A) * d = d * (↑v⁻¹ : A) := by
    have hdv : d * (v : A) = (u : A) * d := by
      rw [hv_val, hu_val, mul_add, add_mul, mul_one, one_mul, mul_assoc]
    calc (↑u⁻¹ : A) * d = (↑u⁻¹ : A) * (d * (v : A)) * (↑v⁻¹ : A) := by
          simp only [mul_assoc]; rw [v.mul_inv, mul_one]
      _ = ((↑u⁻¹ : A) * (u : A)) * d * (↑v⁻¹ : A) := by rw [hdv]; simp only [mul_assoc]
      _ = d * (↑v⁻¹ : A) := by rw [u.inv_mul, one_mul]
  let x : A := (↑u⁻¹ : A) * d
  have hpd : p * d = d := by dsimp [p]; rw [hda, hd_self]
  have hdp : d * p = d := by dsimp [p]; rw [← mul_assoc, hd_self]
  have hab_x : (a + b) * x = p := by
    have habd : (a + b) * d = p * (v : A) := by
      rw [add_mul, hv_val, mul_add, mul_one]; congr 1
      calc b * d = b * (p * d) := by rw [hpd]
        _ = (b * p) * d := by rw [← mul_assoc]
        _ = (p * b) * d := by dsimp [p]; rw [← hpb]
        _ = p * (b * d) := by rw [mul_assoc]
    calc (a + b) * x = ((a + b) * d) * (↑v⁻¹ : A) := by dsimp [x]; rw [hduv, ← mul_assoc]
      _ = p := by rw [habd, mul_assoc, v.mul_inv, mul_one]
  have hx_ab : x * (a + b) = p := by
    have hdab : d * (a + b) = (u : A) * p := by
      rw [mul_add, hu_val, add_mul, one_mul]; congr 1
      · exact hda.symm
      · calc d * b = d * (p * b) := by rw [← mul_assoc, hdp]
          _ = d * (b * p) := by dsimp [p]; rw [hpb]
          _ = (d * b) * p := by rw [mul_assoc]
    calc x * (a + b) = ((↑u⁻¹ : A) * (u : A)) * p := by
          dsimp [x]; rw [mul_assoc, hdab, ← mul_assoc]
      _ = p := by rw [u.inv_mul, one_mul]
  have hxax : x * (a + b) * x = x := by
    rw [hx_ab]; dsimp [x]; rw [hduv, ← mul_assoc, hpd, ← hduv]
  have hqn_defect : IsQuasinilpotent ((a + b) - (a + b) ^ 2 * x) := by
    have h1p_a : Commute (1 - p) a := hd.commute_one_sub_mul.symm
    have h1p_b : Commute (1 - p) b := (Commute.one_left b).sub_left hpb
    have hdef : (a + b) - (a + b) ^ 2 * x = (1 - p) * a + (1 - p) * b := calc
      (a + b) - (a + b) ^ 2 * x = (a + b) * (1 - p) := by
        rw [mul_sub, mul_one, ← hab_x, sq, mul_assoc]
      _ = (1 - p) * a + (1 - p) * b := by rw [(h1p_a.add_right h1p_b).symm.eq, mul_add]
    have hqn_a' : IsQuasinilpotent ((1 - p) * a) := by
      rw [h1p_a.eq, mul_one_sub_mul_eq_sub_sq_mul]; exact hd.isQuasinilpotent_sub_sq_mul
    have hwc' := isWeaklyCommutativePair_mul_idempotent hd.isIdempotentElem_one_sub_mul
      h1p_a h1p_b hwc
    rw [hdef]
    exact isQuasinilpotent_add_of_isWeaklyCommutativePair hqn_a'
      (h1p_b.isQuasinilpotent_mul_right hb) hwc'
  exact ⟨hu, hinv_u ▸ ⟨hab_x.trans hx_ab.symm, hxax, hqn_defect⟩⟩

/-- **Quasinilpotent perturbation of a g-Drazin invertible element**: if $a \in A^d$,
$b \in A^{\mathrm{qnil}}$, and $a, b$ are $\{a, b\}$-weakly commutative, then $a + b \in A^d$. -/
theorem isGDrazinInvertible_add_of_isQuasinilpotent {a b : A} (ha : IsGDrazinInvertible a)
    (hb : IsQuasinilpotent b) (hwc : IsWeaklyCommutativePair a b) :
    IsGDrazinInvertible (a + b) :=
  ⟨_, (isGDrazinInverseOf_add_of_isGDrazinInvertible_of_isQuasinilpotent ha hb hwc).2⟩

/-- Explicit g-Drazin inverse $(a + b)^d = (1 + a^d b)^{-1} a^d$ when $a \in A^d$,
$b \in A^{\mathrm{qnil}}$, and $a, b$ are $\{a, b\}$-weakly commutative. -/
theorem gDrazinInverse_add_of_isQuasinilpotent {a b : A} (ha : IsGDrazinInvertible a)
    (hb : IsQuasinilpotent b) (hwc : IsWeaklyCommutativePair a b) :
    gDrazinInverse (a + b) = Ring.inverse (1 + gDrazinInverse a * b) * gDrazinInverse a :=
  (isGDrazinInverseOf_add_of_isGDrazinInvertible_of_isQuasinilpotent
    ha hb hwc).2.eq_gDrazinInverse.symm

/-- Symmetric quasinilpotent perturbation: if $a \in A^{\mathrm{qnil}}$, $b \in A^d$, and
$a, b$ are $\{a, b\}$-weakly commutative, then $a + b \in A^d$. -/
theorem isGDrazinInvertible_add_of_isQuasinilpotent_left {a b : A} (ha : IsQuasinilpotent a)
    (hb : IsGDrazinInvertible b) (hwc : IsWeaklyCommutativePair a b) :
    IsGDrazinInvertible (a + b) := by
  rw [add_comm]; exact isGDrazinInvertible_add_of_isQuasinilpotent hb ha hwc.symm

/-- **Four-way g-Drazin invertibility equivalence for sums**: for $\{a, b\}$-weakly
commutative $a, b \in A^d$, the g-Drazin invertibilities of $a + b$,
$a a^d (a + b) b b^d$, $a a^d (a + b)$, and $(a + b) b b^d$ are mutually equivalent. -/
theorem isGDrazinInvertible_add_tfae_of_isWeaklyCommutativePair {a b : A}
    (ha : IsGDrazinInvertible a) (hb : IsGDrazinInvertible b) (hwc : IsWeaklyCommutativePair a b) :
    [IsGDrazinInvertible (a + b),
      IsGDrazinInvertible (a * gDrazinInverse a * (a + b) * b * gDrazinInverse b),
      IsGDrazinInvertible (a * gDrazinInverse a * (a + b)),
      IsGDrazinInvertible ((a + b) * b * gDrazinInverse b)].TFAE := by
  rcases isWeaklyCommutativePair_iff.mp hwc with ⟨hc₁, hc₂⟩
  have hba_l : IsLeftWeaklyCommutative b a :=
    (isRightWeaklyCommutative_iff_isLeftWeaklyCommutative_swap a b).mp hc₂
  set p := a * gDrazinInverse a; set q := b * gDrazinInverse b
  have hda := ha.isGDrazinInverseOf_gDrazinInverse; have hdb := hb.isGDrazinInverseOf_gDrazinInverse
  have hp := hda.isIdempotentElem_mul; have hq := hdb.isIdempotentElem_mul
  have hpa : Commute p a := hda.commute_mul.symm
  have hpb : Commute p b := commute_mul_gDrazinInverse_of_isLeftWeaklyCommutative ha hc₁
  have hqb : Commute q b := hdb.commute_mul.symm
  have hqa : Commute q a := commute_mul_gDrazinInverse_of_isLeftWeaklyCommutative hb hba_l
  have hpab : Commute p (a + b) := hpa.add_right hpb
  have hqab : Commute q (a + b) := hqa.add_right hqb
  have hpq : Commute p q := hpb.mul_right (hb.commute_gDrazinInverse_of_commute hpb.symm).symm
  have h1pa : Commute (1 - p) a := (Commute.one_left a).sub_left hpa
  have h1pb : Commute (1 - p) b := (Commute.one_left b).sub_left hpb
  have h1qa : Commute (1 - q) a := (Commute.one_left a).sub_left hqa
  have h1qb : Commute (1 - q) b := (Commute.one_left b).sub_left hqb
  have h1p_ab : IsGDrazinInvertible ((1 - p) * (a + b)) := by
    rw [mul_add]
    refine isGDrazinInvertible_add_of_isQuasinilpotent_left
      (by rw [h1pa.eq, mul_one_sub_mul_eq_sub_sq_mul]; exact hda.isQuasinilpotent_sub_sq_mul)
      ((isGDrazinInvertible_iff_mul_idempotent hp.one_sub h1pb).mp hb).1
      (isWeaklyCommutativePair_mul_idempotent hp.one_sub h1pa h1pb hwc)
  have h1q_ab : IsGDrazinInvertible ((1 - q) * (a + b)) := by
    rw [mul_add]
    refine isGDrazinInvertible_add_of_isQuasinilpotent
      ((isGDrazinInvertible_iff_mul_idempotent hq.one_sub h1qa).mp ha).1
      (by rw [h1qb.eq, mul_one_sub_mul_eq_sub_sq_mul]; exact hdb.isQuasinilpotent_sub_sq_mul)
      (isWeaklyCommutativePair_mul_idempotent hq.one_sub h1qa h1qb hwc)
  have h13 : IsGDrazinInvertible (a + b) ↔ IsGDrazinInvertible (p * (a + b)) := by
    rw [isGDrazinInvertible_iff_mul_idempotent hp hpab]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h1p_ab⟩⟩
  have h14 :
      IsGDrazinInvertible (a + b) ↔ IsGDrazinInvertible ((a + b) * b * gDrazinInverse b) := by
    rw [mul_assoc (a + b) b (gDrazinInverse b)]
    change IsGDrazinInvertible (a + b) ↔ IsGDrazinInvertible ((a + b) * q)
    rw [isGDrazinInvertible_iff_mul_idempotent hq hqab, hqab.eq]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h1q_ab⟩⟩
  have h32 : IsGDrazinInvertible (p * (a + b)) ↔
      IsGDrazinInvertible (a * gDrazinInverse a * (a + b) * b * gDrazinInverse b) := by
    rw [mul_assoc (p * (a + b)) b (gDrazinInverse b)]
    change IsGDrazinInvertible (p * (a + b)) ↔ IsGDrazinInvertible (p * (a + b) * q)
    have hq_pab : Commute q (p * (a + b)) := hpq.symm.mul_right hqab
    have h1q_pab : IsGDrazinInvertible ((1 - q) * (p * (a + b))) := by
      have hp_1qab : Commute p ((1 - q) * (a + b)) :=
        ((Commute.one_right p).sub_right hpq).mul_right hpab
      rw [← mul_assoc, ((Commute.one_left p).sub_left hpq.symm).eq, mul_assoc]
      exact ((isGDrazinInvertible_iff_mul_idempotent hp hp_1qab).mp h1q_ab).1
    rw [isGDrazinInvertible_iff_mul_idempotent hq hq_pab, hq_pab.eq]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h1q_pab⟩⟩
  tfae_have 1 ↔ 3 := h13; tfae_have 3 ↔ 2 := h32; tfae_have 1 ↔ 4 := h14; tfae_finish

/-- Equivalence between g-Drazin invertibility of $a + b$ and $a a^d (a + b) b b^d$. -/
theorem isGDrazinInvertible_add_iff_leftProj_mul_add_mul_rightProj {a b : A}
    (ha : IsGDrazinInvertible a) (hb : IsGDrazinInvertible b) (hwc : IsWeaklyCommutativePair a b) :
    IsGDrazinInvertible (a + b) ↔
      IsGDrazinInvertible (a * gDrazinInverse a * (a + b) * b * gDrazinInverse b) :=
  (isGDrazinInvertible_add_tfae_of_isWeaklyCommutativePair ha hb hwc).out 1 2

/-- Equivalence between g-Drazin invertibility of $a + b$ and $a a^d (a + b)$. -/
theorem isGDrazinInvertible_add_iff_leftProj_mul_add {a b : A}
    (ha : IsGDrazinInvertible a) (hb : IsGDrazinInvertible b) (hwc : IsWeaklyCommutativePair a b) :
    IsGDrazinInvertible (a + b) ↔ IsGDrazinInvertible (a * gDrazinInverse a * (a + b)) :=
  (isGDrazinInvertible_add_tfae_of_isWeaklyCommutativePair ha hb hwc).out 1 3

/-- Equivalence between g-Drazin invertibility of $a + b$ and $(a + b) b b^d$. -/
theorem isGDrazinInvertible_add_iff_add_mul_rightProj {a b : A}
    (ha : IsGDrazinInvertible a) (hb : IsGDrazinInvertible b) (hwc : IsWeaklyCommutativePair a b) :
    IsGDrazinInvertible (a + b) ↔ IsGDrazinInvertible ((a + b) * b * gDrazinInverse b) :=
  (isGDrazinInvertible_add_tfae_of_isWeaklyCommutativePair ha hb hwc).out 1 4

end CompleteBanachResults

end Section5MainTheorems

/-! ### 4. Non-Degenerate Intended-Domain Complex Banach Algebra Witness -/

section ConcreteWitness

/-- Three-dimensional complex Banach space $\mathbb{C} \times (\mathbb{C} \times \mathbb{C})$. -/
abbrev WTriple : Type := ℂ × (ℂ × ℂ)

/-- Five-dimensional complex Banach space for non-invertible, non-commuting witnesses. -/
abbrev WSpace : Type := WTriple × (ℂ × ℂ)

/-- First coordinate projection on `WTriple`. -/
noncomputable def wtX1 : WTriple →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)

/-- Second coordinate projection on `WTriple`. -/
noncomputable def wtX2 : WTriple →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))

/-- Third coordinate projection on `WTriple`. -/
noncomputable def wtX3 : WTriple →L[ℂ] ℂ :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))

/-- Definitional unfolding of `wtX1`. -/
theorem wtX1_def : wtX1 = ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ) := rfl

/-- Definitional unfolding of `wtX2`. -/
theorem wtX2_def :
    wtX2 = (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)) := rfl

/-- Definitional unfolding of `wtX3`. -/
theorem wtX3_def :
    wtX3 = (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)) := rfl

/-- First $3 \times 3$ block operator of the concrete witness pair. -/
noncomputable def witnessTripleOpA : WTriple →L[ℂ] WTriple :=
  ContinuousLinearMap.prod wtX2 (ContinuousLinearMap.prod (wtX1 + wtX3) wtX2)

/-- Second $3 \times 3$ block operator of the concrete witness pair. -/
noncomputable def witnessTripleOpB : WTriple →L[ℂ] WTriple :=
  ContinuousLinearMap.prod wtX1 (ContinuousLinearMap.prod (-wtX2) wtX3)

private noncomputable def witnessTripleInvSum : WTriple →L[ℂ] WTriple :=
  ContinuousLinearMap.prod ((3⁻¹ : ℂ) • ((2 : ℂ) • wtX1 + wtX2 - wtX3))
    (ContinuousLinearMap.prod ((3⁻¹ : ℂ) • (wtX1 - wtX2 + wtX3))
      ((3⁻¹ : ℂ) • (-wtX1 + wtX2 + (2 : ℂ) • wtX3)))

/-- Non-invertible, non-commuting $\{a, b\}$-weakly commutative operator $a$ on `WSpace`. -/
noncomputable def witnessOpA : WSpace →L[ℂ] WSpace :=
  witnessTripleOpA.prodMap (0 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))

/-- Non-invertible, non-group-invertible operator $b$ on `WSpace` forming an
$\{a, b\}$-weakly commutative pair with `witnessOpA`. -/
noncomputable def witnessOpB : WSpace →L[ℂ] WSpace :=
  witnessTripleOpB.prodMap ContinuousLinearMap.complexShear

/-- Definitional unfolding of `witnessTripleOpA`. -/
theorem witnessTripleOpA_def :
    witnessTripleOpA =
      ContinuousLinearMap.prod wtX2 (ContinuousLinearMap.prod (wtX1 + wtX3) wtX2) := rfl

/-- Definitional unfolding of `witnessTripleOpB`. -/
theorem witnessTripleOpB_def :
    witnessTripleOpB =
      ContinuousLinearMap.prod wtX1 (ContinuousLinearMap.prod (-wtX2) wtX3) := rfl

/-- Definitional unfolding of `witnessOpA`. -/
theorem witnessOpA_def :
    witnessOpA = witnessTripleOpA.prodMap (0 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) := rfl

/-- Definitional unfolding of `witnessOpB`. -/
theorem witnessOpB_def :
    witnessOpB = witnessTripleOpB.prodMap ContinuousLinearMap.complexShear := rfl

@[simp] private lemma witnessTripleOpA_apply (x : WTriple) :
    witnessTripleOpA x = (x.2.1, (x.1 + x.2.2, x.2.1)) := rfl
@[simp] private lemma witnessTripleOpB_apply (x : WTriple) :
    witnessTripleOpB x = (x.1, (-x.2.1, x.2.2)) := rfl
@[simp] private lemma witnessTripleInvSum_apply (x : WTriple) :
    witnessTripleInvSum x = (3⁻¹ * (2 * x.1 + x.2.1 - x.2.2),
      (3⁻¹ * (x.1 - x.2.1 + x.2.2), 3⁻¹ * (-x.1 + x.2.1 + 2 * x.2.2))) := rfl
@[simp] private lemma witnessOpA_apply (p : WSpace) :
    witnessOpA p = ((p.1.2.1, (p.1.1 + p.1.2.2, p.1.2.1)), (0, 0)) := rfl
@[simp] private lemma witnessOpB_apply (p : WSpace) :
    witnessOpB p = ((p.1.1, (-p.1.2.1, p.1.2.2)), (p.2.2, 0)) := rfl

/-- The witness operators satisfy $a b = - b a$. -/
theorem witnessOpA_mul_witnessOpB_eq_neg :
    witnessOpA * witnessOpB = -(witnessOpB * witnessOpA) :=
  ContinuousLinearMap.ext fun p ↦ by simp [ContinuousLinearMap.mul_def]

/-- The witness operators do not commute: $a b \ne b a$. -/
theorem witnessOpA_mul_ne_mul_witnessOpA :
    witnessOpA * witnessOpB ≠ witnessOpB * witnessOpA := by
  intro h
  have hv := congrArg (fun T : WSpace →L[ℂ] WSpace ↦ (T ((1, (0, 0)), (0, 0))).1.2.1) h
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp, Function.comp_apply,
    witnessOpA_apply, witnessOpB_apply] at hv
  norm_num at hv

/-- `witnessOpA` and `witnessOpB` are $\{a, b\}$-weakly commutative. -/
theorem witnessOpA_isWeaklyCommutativePair_witnessOpB :
    IsWeaklyCommutativePair witnessOpA witnessOpB :=
  isWeaklyCommutativePair_iff.mpr
    ⟨⟨-witnessOpB, by simp [witnessOpA_mul_witnessOpB_eq_neg],
        by simp [witnessOpA_mul_witnessOpB_eq_neg]⟩,
      ⟨-witnessOpA, by simp [witnessOpA_mul_witnessOpB_eq_neg],
        by simp [witnessOpA_mul_witnessOpB_eq_neg]⟩⟩

/-- Neither `witnessOpA` nor `witnessOpB` is invertible. -/
theorem not_isUnit_witnessOpA_and_witnessOpB : ¬ IsUnit witnessOpA ∧ ¬ IsUnit witnessOpB := by
  constructor
  · rintro ⟨u, hu⟩
    have hv : witnessOpA ((1, (0, -1)), (0, 0)) = 0 := by simp
    have h0 := congrArg (fun T : WSpace →L[ℂ] WSpace ↦ (T ((1, (0, -1)), (0, 0))).1.1) u.inv_mul
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp, Function.comp_apply, hu, hv,
      map_zero] at h0
    norm_num at h0
  · rintro ⟨u, hu⟩
    have hv : witnessOpB ((0, (0, 0)), (1, 0)) = 0 := by simp
    have h0 := congrArg (fun T : WSpace →L[ℂ] WSpace ↦ (T ((0, (0, 0)), (1, 0))).2.1) u.inv_mul
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp, Function.comp_apply, hu, hv,
      map_zero] at h0
    norm_num at h0

private lemma isGDrazinInverseOf_witnessOpA :
    IsGDrazinInverseOf witnessOpA ((2⁻¹ : ℂ) • witnessOpA) := by
  refine ⟨ContinuousLinearMap.ext fun p ↦ by simp [ContinuousLinearMap.mul_def],
    by ext <;> simp [ContinuousLinearMap.mul_def] <;> ring, ?_⟩
  have h0 : witnessOpA - witnessOpA ^ 2 * ((2⁻¹ : ℂ) • witnessOpA) = 0 := by
    ext <;> simp [ContinuousLinearMap.mul_def, sq] <;> ring
  rw [h0]; exact isQuasinilpotent_zero

private lemma isGDrazinInverseOf_witnessOpB :
    IsGDrazinInverseOf witnessOpB
      (witnessTripleOpB.prodMap (0 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))) :=
  ⟨ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by simp [ContinuousLinearMap.mul_def],
    ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by simp [ContinuousLinearMap.mul_def],
    IsNilpotent.isQuasinilpotent
      ⟨2, ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by simp [ContinuousLinearMap.mul_def, sq]⟩⟩

/-- `witnessOpA` is g-Drazin invertible with g-Drazin inverse $\frac{1}{2} a$. -/
theorem isGDrazinInvertible_witnessOpA : IsGDrazinInvertible witnessOpA :=
  ⟨_, isGDrazinInverseOf_witnessOpA⟩

/-- Exact formula for `gDrazinInverse witnessOpA`. -/
theorem gDrazinInverse_witnessOpA : gDrazinInverse witnessOpA = (2⁻¹ : ℂ) • witnessOpA :=
  isGDrazinInverseOf_witnessOpA.eq_gDrazinInverse.symm

/-- `witnessOpB` is g-Drazin invertible with g-Drazin inverse `witnessTripleOpB.prodMap 0`. -/
theorem isGDrazinInvertible_witnessOpB : IsGDrazinInvertible witnessOpB :=
  ⟨_, isGDrazinInverseOf_witnessOpB⟩

/-- Exact formula for `gDrazinInverse witnessOpB`. -/
theorem gDrazinInverse_witnessOpB :
    gDrazinInverse witnessOpB = witnessTripleOpB.prodMap (0 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) :=
  isGDrazinInverseOf_witnessOpB.eq_gDrazinInverse.symm

/-- Verification of the multiplicative g-Drazin formula on `witnessOpA`, `witnessOpB`. -/
theorem witnessOp_theorem_mul :
    IsGDrazinInvertible (witnessOpA * witnessOpB) ∧
      gDrazinInverse (witnessOpA * witnessOpB) =
        gDrazinInverse witnessOpB * gDrazinInverse witnessOpA :=
  ⟨isGDrazinInvertible_mul_of_isWeaklyCommutativePair
      isGDrazinInvertible_witnessOpA isGDrazinInvertible_witnessOpB
      witnessOpA_isWeaklyCommutativePair_witnessOpB,
    gDrazinInverse_mul_of_isWeaklyCommutativePair
      isGDrazinInvertible_witnessOpA isGDrazinInvertible_witnessOpB
      witnessOpA_isWeaklyCommutativePair_witnessOpB⟩

/-- Verification of the four-way additive g-Drazin equivalence on `witnessOpA`, `witnessOpB`,
where `witnessOpA + witnessOpB` is itself non-invertible yet g-Drazin invertible. -/
theorem witnessOp_theorem_add_tfae :
    ¬ IsUnit (witnessOpA + witnessOpB) ∧
      IsGDrazinInvertible (witnessOpA + witnessOpB) ∧
      [IsGDrazinInvertible (witnessOpA + witnessOpB),
        IsGDrazinInvertible
          (witnessOpA * gDrazinInverse witnessOpA * (witnessOpA + witnessOpB) *
            witnessOpB * gDrazinInverse witnessOpB),
        IsGDrazinInvertible (witnessOpA * gDrazinInverse witnessOpA * (witnessOpA + witnessOpB)),
        IsGDrazinInvertible
          ((witnessOpA + witnessOpB) * witnessOpB * gDrazinInverse witnessOpB)].TFAE := by
  refine ⟨?_, ?_, isGDrazinInvertible_add_tfae_of_isWeaklyCommutativePair
      isGDrazinInvertible_witnessOpA isGDrazinInvertible_witnessOpB
      witnessOpA_isWeaklyCommutativePair_witnessOpB⟩
  · rintro ⟨u, hu⟩
    have hv : (witnessOpA + witnessOpB) ((0, (0, 0)), (1, 0)) = 0 := by simp
    have h0 := congrArg (fun T : WSpace →L[ℂ] WSpace ↦ (T ((0, (0, 0)), (1, 0))).2.1) u.inv_mul
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp, Function.comp_apply, hu, hv,
      map_zero] at h0
    norm_num at h0
  · refine ⟨witnessTripleInvSum.prodMap (0 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)),
      by ext <;> simp [ContinuousLinearMap.mul_def] <;> ring,
      by ext <;> simp [ContinuousLinearMap.mul_def] <;> ring,
      IsNilpotent.isQuasinilpotent ⟨2, ?_⟩⟩
    have hdef : (witnessOpA + witnessOpB) - (witnessOpA + witnessOpB) ^ 2 *
        (witnessTripleInvSum.prodMap (0 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))) =
        (0 : WTriple →L[ℂ] WTriple).prodMap ContinuousLinearMap.complexShear := by
      ext <;> simp [ContinuousLinearMap.mul_def, sq] <;> ring
    rw [hdef]; exact ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by simp [ContinuousLinearMap.mul_def, sq]

end ConcreteWitness

end Papers.arxiv_2312_05002
