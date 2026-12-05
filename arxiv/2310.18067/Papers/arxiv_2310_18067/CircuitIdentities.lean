module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Eryganov, Jaroslav Hrdina, Aleš
   Návrat, "Quantization of Two- and Three-player Cooperative Games Based on QRA",
   arXiv:2310.18067, https://arxiv.org/abs/2310.18067. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18067.Defs
public import Papers.arxiv_2310_18067.QuantumRegisterAlgebra

import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# QRA Circuit Identities, General SWAP Gate, and Parallel Sign-Changing Rules

This module formalizes the Quantum Register Algebra circuit composition rules and $\mathrm{SWAP}$
gate representations from `arXiv:2310.18067v1` (`article.tex`, Section 4.1, Section 4.2, and
Section 5.2) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_18067.qraSwapAdj`, `Papers.arxiv_2310_18067.qraEndAlgEquiv_qraSwapAdj`,
  `Papers.arxiv_2310_18067.qraSwapAdj_mul_qraKet`,
  `Papers.arxiv_2310_18067.qraSwapAdj_mul_qraStateEmbed`: Adjacent two-wire $\mathrm{SWAP}(s,s+1)$
  element in $\mathrm{QRA}(n)$ and its action on computational basis kets and embedded states
  (Lemma 4.1).
* `Papers.arxiv_2310_18067.MidWire`, `Papers.arxiv_2310_18067.qraMidMonomial`,
  `Papers.arxiv_2310_18067.qraMidProjOdd`, `Papers.arxiv_2310_18067.qraMidProjEven`,
  `Papers.arxiv_2310_18067.qraSwap`, `Papers.arxiv_2310_18067.qraEndAlgEquiv_qraSwap`,
  `Papers.arxiv_2310_18067.qraSwap_mul_qraKet`,
  `Papers.arxiv_2310_18067.qraSwap_mul_qraStateEmbed`,
  `Papers.arxiv_2310_18067.qraSwap_eq_qraSwapAdj`: Repaired general non-adjacent
  $\mathrm{SWAP}(s,t)$ gate ($s < t$) in $\mathrm{QRA}(n)$ and consistency with Lemma 4.1.
* `Papers.arxiv_2310_18067.qraSwapPaperStrict`,
  `Papers.arxiv_2310_18067.qraSwapPaperStrict_three_mul_qraKet_110`,
  `Papers.arxiv_2310_18067.qraSwapPaperStrict_three_mul_qraKet_111`,
  `Papers.arxiv_2310_18067.qraSwapPaperLeOne3_02`,
  `Papers.arxiv_2310_18067.qraSwapPaperLeOne3_02_mul_qraKet_000`,
  `Papers.arxiv_2310_18067.qraSwapPaperLeOne3_02_mul_qraKet_111`: Genuine $\mathrm{QRA}(3)$
  counterexamples for the literal displayed formulas of Theorem 4.2.
* `Papers.arxiv_2310_18067.qraParallelTwo`, `Papers.arxiv_2310_18067.inner_ket_qraParallelTwo`,
  `Papers.arxiv_2310_18067.qraParallelWireZero`, `Papers.arxiv_2310_18067.qraId0Cnot12_3`,
  `Papers.arxiv_2310_18067.qraJ3True`, `Papers.arxiv_2310_18067.qraParallelThree`,
  `Papers.arxiv_2310_18067.inner_ket_qraParallelThree`,
  `Papers.arxiv_2310_18067.qraEndAlgEquiv_qraParallelThree_strategyMat`: Two-gate and three-gate
  parallel circuit sign-changing procedures and $\hat{J}_3(1)$ GHZ circuit representation.

## Source correspondence

* `arXiv:2310.18067v1`, `article.tex`, Section 4.1 (lines 324–332): two-gate parallel circuit
  sign-changing procedure.
* `arXiv:2310.18067v1`, `article.tex`, Section 4.2, Lemma 4.1 (`\label{l:sw12}`, lines 343–376) and
  Theorem 4.2 (`\label{swap}`, lines 470–527): QRA $\mathrm{SWAP}(s, s+1)$ and $\mathrm{SWAP}(s, t)$
  representations.
* `arXiv:2310.18067v1`, `article.tex`, Section 5.2 (lines 683–728): five-parameter three-gate
  parallel sign-changing rule and QRA decomposition of $\hat{J}_3(1)$.

## Formalization notes

* In `arXiv:2310.18067v1`, `article.tex`, Section 4.2, Theorem 4.2 (Eqs. `\eqref{swap}` and
  `\eqref{s1n}`, lines 474–482 and 499–508):
  1. The odd-parity prefactor writes
     $f_s f_s^\dagger f_t f_t^\dagger - f_s^\dagger f_t - f_s f_t^\dagger -
     f_s^\dagger f_s f_t^\dagger f_t$ instead of
     $f_s f_s^\dagger f_t f_t^\dagger - f_s^\dagger f_t + f_s f_t^\dagger +
     f_s^\dagger f_s f_t^\dagger f_t$;
     on $\mathrm{QRA}(3)$ ($s = 0, t = 2$), the literal prefactor sends $|110\rangle$ to
     $-|011\rangle$ and $|111\rangle$ to $-|111\rangle$
     (`qraSwapPaperStrict_three_mul_qraKet_110`, `qraSwapPaperStrict_three_mul_qraKet_111`).
  2. Line 510 states the middle-projector exponent condition as $a_i + b_i \in \{0, 1\}$ rather than
     the complementary occupation assignment $b_i = 1 - a_i$ ($a_i + b_i = 1$); including
     $(a_i, b_i) = (0, 0)$ in the even sum sends $|000\rangle$ to $2|000\rangle$ and $|111\rangle$
     to $0$ (`qraSwapPaperLeOne3_02_mul_qraKet_000`, `qraSwapPaperLeOne3_02_mul_qraKet_111`). Both
     issues are repaired for all $n$ and $s < t$ in `qraSwap`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2310_18067

private lemma qubitSpace_eq_sum_ket {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    ψ = ∑ c : Fin n → Bool, ψ.ofLp c • QuantumInformation.ket c := by
  ext x; simp [QuantumInformation.ket_apply]

private lemma qubitEnd_ext_ket {n : ℕ} {A B : Module.End ℂ (QuantumInformation.QubitSpace n)}
    (h : ∀ c : Fin n → Bool, A (QuantumInformation.ket c) = B (QuantumInformation.ket c)) :
    A = B := by
  ext ψ x; rw [qubitSpace_eq_sum_ket ψ, map_sum, map_sum]; simp only [map_smul, h]

private lemma mul_apply_end {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (f g : Module.End ℂ V) (v : V) : (f * g) v = f (g v) := rfl

/-! ### 1. Section 4.2 Lemma 4.1: Adjacent SWAP Gate $\mathrm{SWAP}(s, s+1)$ -/

/-- QRA representation of the adjacent two-qubit gate $\mathrm{SWAP}(s, s+1)$ in $\mathrm{QRA}(n)$
for $s + 1 < n$ (`article.tex`, Lemma 4.1, Eq. `\eqref{swap12}`). -/
noncomputable def qraSwapAdj (n : ℕ) (s : Fin n) (hs : s.val + 1 < n) : QRA n :=
  wittF n s * wittFDag n s * wittF n ⟨s.val + 1, hs⟩ * wittFDag n ⟨s.val + 1, hs⟩ -
    wittF n s * wittFDag n ⟨s.val + 1, hs⟩ +
    wittFDag n s * wittF n ⟨s.val + 1, hs⟩ +
    wittFDag n s * wittF n s * wittFDag n ⟨s.val + 1, hs⟩ * wittF n ⟨s.val + 1, hs⟩

/-- Definitional expansion of `qraSwapAdj n s hs`. -/
theorem qraSwapAdj_def (n : ℕ) (s : Fin n) (hs : s.val + 1 < n) :
    qraSwapAdj n s hs =
      wittF n s * wittFDag n s * wittF n ⟨s.val + 1, hs⟩ * wittFDag n ⟨s.val + 1, hs⟩ -
        wittF n s * wittFDag n ⟨s.val + 1, hs⟩ +
        wittFDag n s * wittF n ⟨s.val + 1, hs⟩ +
        wittFDag n s * wittF n s * wittFDag n ⟨s.val + 1, hs⟩ * wittF n ⟨s.val + 1, hs⟩ := by rfl

private noncomputable def swapEvenCore (n : ℕ) (s t : Fin n) : QRA n :=
  wittF n s * wittFDag n s * wittF n t * wittFDag n t +
    wittFDag n s * wittF n t - wittF n s * wittFDag n t +
    wittFDag n s * wittF n s * wittFDag n t * wittF n t

private noncomputable def swapOddCore (n : ℕ) (s t : Fin n) : QRA n :=
  wittF n s * wittFDag n s * wittF n t * wittFDag n t -
    wittFDag n s * wittF n t + wittF n s * wittFDag n t +
    wittFDag n s * wittF n s * wittFDag n t * wittF n t

private def midCount {n : ℕ} (s t : Fin n) (a : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ s < j ∧ j < t ∧ a j = true).card

private lemma prefix_card_eq_of_lt {n : ℕ} {s t : Fin n} (hst : s < t) (a : Fin n → Bool) :
    (Finset.univ.filter fun j : Fin n ↦ j < t ∧ a j = true).card =
      (Finset.univ.filter fun j : Fin n ↦ j < s ∧ a j = true).card +
        midCount s t a + (if a s then 1 else 0) := by
  let preS := Finset.univ.filter fun j : Fin n ↦ j < s ∧ a j = true
  let midS := Finset.univ.filter fun j : Fin n ↦ s < j ∧ j < t ∧ a j = true
  have hdisj : Disjoint preS midS := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
    simp only [preS, midS, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    exact absurd (lt_trans hj1.1 hj2.1) (lt_irrefl j)
  cases has : a s
  · have hunion : (Finset.univ.filter fun j : Fin n ↦ j < t ∧ a j = true) = preS ∪ midS := by
      ext j
      simp only [preS, midS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hjt, haj⟩
        rcases lt_trichotomy j s with hjs | rfl | hsj
        · exact Or.inl ⟨hjs, haj⟩
        · simp [has] at haj
        · exact Or.inr ⟨hsj, hjt, haj⟩
      · rintro (⟨hjs, haj⟩ | ⟨_, hjt, haj⟩)
        · exact ⟨lt_trans hjs hst, haj⟩
        · exact ⟨hjt, haj⟩
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, midCount]
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  · have hs_not : s ∉ preS ∪ midS := by
      simp [preS, midS]
    have hunion : (Finset.univ.filter fun j : Fin n ↦ j < t ∧ a j = true) =
        insert s (preS ∪ midS) := by
      ext j
      simp only [preS, midS, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hjt, haj⟩
        rcases lt_trichotomy j s with hjs | rfl | hsj
        · exact Or.inr (Or.inl ⟨hjs, haj⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hsj, hjt, haj⟩)
      · rintro (rfl | ⟨hjs, haj⟩ | ⟨_, hjt, haj⟩)
        · exact ⟨hst, has⟩
        · exact ⟨lt_trans hjs hst, haj⟩
        · exact ⟨hjt, haj⟩
    simp only [↓reduceIte, midCount]
    rw [hunion, Finset.card_insert_of_notMem hs_not, Finset.card_union_of_disjoint hdisj]

private lemma prefix_filter_update_right {n : ℕ} {s t : Fin n} (hst : s < t)
    (a : Fin n → Bool) (b : Bool) :
    (Finset.univ.filter fun j : Fin n ↦ j < s ∧ Function.update a t b j = true) =
      (Finset.univ.filter fun j : Fin n ↦ j < s ∧ a j = true) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun hjs ↦ by rw [Function.update_of_ne (lt_trans hjs hst).ne]

private lemma swap_eq_self_of_eq {n : ℕ} {s t : Fin n} (a : Fin n → Bool) (h : a s = a t) :
    a ∘ Equiv.swap s t = a := by
  ext k; simp only [Function.comp_apply]
  by_cases hks : k = s
  · subst hks; simp [h]
  · by_cases hkt : k = t
    · subst hkt; simp [h]
    · rw [Equiv.swap_apply_of_ne_of_ne hks hkt]

private lemma update_update_eq_comp_swap {n : ℕ} {s t : Fin n} (hne : s ≠ t) (a : Fin n → Bool) :
    Function.update (Function.update a t (a s)) s (a t) = a ∘ Equiv.swap s t := by
  ext k; simp only [Function.comp_apply]
  by_cases hks : k = s
  · subst hks; simp
  · by_cases hkt : k = t
    · subst hkt; rw [Function.update_of_ne hne.symm, Function.update_self, Equiv.swap_apply_right]
    · rw [Function.update_of_ne hks, Function.update_of_ne hkt,
        Equiv.swap_apply_of_ne_of_ne hks hkt]

private lemma qraEndAlgEquiv_wittFDag_mul_wittF_ket {n : ℕ} {s t : Fin n} (hst : s < t)
    (a : Fin n → Bool) :
    qraEndAlgEquiv n (wittFDag n s * wittF n t) (QuantumInformation.ket a) =
      if a s = false ∧ a t = true then
        ((-1 : ℂ) ^ midCount s t a) • QuantumInformation.ket (a ∘ Equiv.swap s t)
      else 0 := by
  rw [map_mul, mul_apply_end, qraEndAlgEquiv_wittF, qraEndAlgEquiv_wittFDag, fermionAnnihilate_ket]
  cases hat : a t
  · simp
  · simp only [↓reduceIte, map_smul, fermionCreate_ket, Function.update_of_ne hst.ne]
    cases has : a s
    · simp only [Bool.false_eq_true, ↓reduceIte, and_self, smul_smul,
        prefix_filter_update_right hst, prefix_card_eq_of_lt hst a, has, add_zero]
      have hsign : ((-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ j < s ∧ a j = true).card) *
          ((-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin n ↦ j < s ∧ a j = true).card +
            midCount s t a)) = (-1 : ℂ) ^ midCount s t a := by
        rw [pow_add, ← mul_assoc, ← sq]
        have hsq : ((-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ j < s ∧ a j = true).card) ^ 2 =
            1 := by rw [pow_right_comm, neg_one_sq, one_pow]
        rw [hsq, one_mul]
      have hupd : Function.update (Function.update a t false) s true = a ∘ Equiv.swap s t := by
        simpa [has, hat] using update_update_eq_comp_swap hst.ne a
      rw [mul_comm ((-1 : ℂ) ^ _), hsign, hupd]
    · simp

private lemma qraEndAlgEquiv_wittF_mul_wittFDag_ket {n : ℕ} {s t : Fin n} (hst : s < t)
    (a : Fin n → Bool) :
    qraEndAlgEquiv n (wittF n s * wittFDag n t) (QuantumInformation.ket a) =
      if a s = true ∧ a t = false then
        (-((-1 : ℂ) ^ midCount s t a)) • QuantumInformation.ket (a ∘ Equiv.swap s t)
      else 0 := by
  rw [map_mul, mul_apply_end, qraEndAlgEquiv_wittFDag, qraEndAlgEquiv_wittF, fermionCreate_ket]
  cases hat : a t
  · simp only [Bool.false_eq_true, ↓reduceIte, map_smul, fermionAnnihilate_ket,
      Function.update_of_ne hst.ne]
    cases has : a s
    · simp
    · simp only [↓reduceIte, and_self, smul_smul, prefix_filter_update_right hst,
        prefix_card_eq_of_lt hst a, has]
      have hsign : ((-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ j < s ∧ a j = true).card) *
          ((-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin n ↦ j < s ∧ a j = true).card +
            midCount s t a + 1)) = -((-1 : ℂ) ^ midCount s t a) := by
        rw [pow_succ, pow_add]
        have hsq : ((-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ j < s ∧ a j = true).card) ^ 2 =
            1 := by rw [pow_right_comm, neg_one_sq, one_pow]
        calc ((-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ j < s ∧ a j = true).card) *
              (((-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ j < s ∧ a j = true).card *
                (-1 : ℂ) ^ midCount s t a) * -1)
            = -(((-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ j < s ∧ a j = true).card) ^ 2 *
                (-1 : ℂ) ^ midCount s t a) := by ring
          _ = -((-1 : ℂ) ^ midCount s t a) := by rw [hsq, one_mul]
      have hupd : Function.update (Function.update a t true) s false = a ∘ Equiv.swap s t := by
        simpa [has, hat] using update_update_eq_comp_swap hst.ne a
      rw [mul_comm ((-1 : ℂ) ^ _), hsign, hupd]
  · simp

private lemma qraEndAlgEquiv_occZero_same_ket (n : ℕ) (i : Fin n) (a : Fin n → Bool) :
    qraEndAlgEquiv n (wittF n i * wittFDag n i) (QuantumInformation.ket a) =
      if a i = false then QuantumInformation.ket a else 0 := by
  rw [map_mul, mul_apply_end, qraEndAlgEquiv_wittF, qraEndAlgEquiv_wittFDag, fermionCreate_ket]
  cases hai : a i
  · have hfilt : (Finset.univ.filter fun j : Fin n ↦ j < i ∧ Function.update a i true j = true) =
        (Finset.univ.filter fun j : Fin n ↦ j < i ∧ a j = true) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hji ↦ by rw [Function.update_of_ne hji.ne]
    simp only [Bool.false_eq_true, ↓reduceIte, map_smul, fermionAnnihilate_ket,
      Function.update_self, hfilt, smul_smul]
    have hsign : ((-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ j < i ∧ a j = true).card) *
        ((-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n ↦ j < i ∧ a j = true).card) = 1 := by
      rw [← sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hupd : Function.update (Function.update a i true) i false = a := by
      ext j; by_cases hji : j = i
      · subst hji; simp [hai]
      · simp [hji]
    rw [hsign, one_smul, hupd]
  · simp

private lemma qraEndAlgEquiv_occOne_same_ket (n : ℕ) (i : Fin n) (a : Fin n → Bool) :
    qraEndAlgEquiv n (wittFDag n i * wittF n i) (QuantumInformation.ket a) =
      if a i = true then QuantumInformation.ket a else 0 := by
  have hsum := congrArg (fun g : QRA n ↦ qraEndAlgEquiv n g (QuantumInformation.ket a))
    (wittF_mul_wittFDag_add_comm n i)
  have hone : (1 : Module.End ℂ (QuantumInformation.QubitSpace n)) (QuantumInformation.ket a) =
      QuantumInformation.ket a := rfl
  rw [map_add, map_one, LinearMap.add_apply, hone, qraEndAlgEquiv_occZero_same_ket] at hsum
  cases hai : a i <;> simpa [hai] using eq_sub_of_add_eq' hsum

private lemma fermionAnnihilate_create_same_ket (n : ℕ) (i : Fin n) (a : Fin n → Bool) :
    fermionAnnihilate n i (fermionCreate n i (QuantumInformation.ket a)) =
      if a i = false then QuantumInformation.ket a else 0 := by
  simpa [map_mul, mul_apply_end] using qraEndAlgEquiv_occZero_same_ket n i a

private lemma fermionCreate_annihilate_same_ket (n : ℕ) (i : Fin n) (a : Fin n → Bool) :
    fermionCreate n i (fermionAnnihilate n i (QuantumInformation.ket a)) =
      if a i = true then QuantumInformation.ket a else 0 := by
  simpa [map_mul, mul_apply_end] using qraEndAlgEquiv_occOne_same_ket n i a

private lemma qraEndAlgEquiv_occZero_pair_ket {n : ℕ} (s t : Fin n) (a : Fin n → Bool) :
    qraEndAlgEquiv n (wittF n s * wittFDag n s * wittF n t * wittFDag n t)
        (QuantumInformation.ket a) =
      if a s = false ∧ a t = false then QuantumInformation.ket a else 0 := by
  rw [mul_assoc (wittF n s * wittFDag n s) (wittF n t) (wittFDag n t),
    map_mul, mul_apply_end, qraEndAlgEquiv_occZero_same_ket]
  by_cases hat : a t = false
  · rw [ite_eq_left hat]
    by_cases has : a s = false
    · rw [qraEndAlgEquiv_occZero_same_ket, ite_eq_left has, ite_eq_left ⟨has, hat⟩]
    · rw [qraEndAlgEquiv_occZero_same_ket, ite_eq_right has, ite_eq_right fun h ↦ has h.1]
  · rw [ite_eq_right hat, map_zero, ite_eq_right fun h ↦ hat h.2]

private lemma qraEndAlgEquiv_occOne_pair_ket {n : ℕ} (s t : Fin n) (a : Fin n → Bool) :
    qraEndAlgEquiv n (wittFDag n s * wittF n s * wittFDag n t * wittF n t)
        (QuantumInformation.ket a) =
      if a s = true ∧ a t = true then QuantumInformation.ket a else 0 := by
  rw [mul_assoc (wittFDag n s * wittF n s) (wittFDag n t) (wittF n t),
    map_mul, mul_apply_end, qraEndAlgEquiv_occOne_same_ket]
  by_cases hat : a t = true
  · rw [ite_eq_left hat]
    by_cases has : a s = true
    · rw [qraEndAlgEquiv_occOne_same_ket, ite_eq_left has, ite_eq_left ⟨has, hat⟩]
    · rw [qraEndAlgEquiv_occOne_same_ket, ite_eq_right has, ite_eq_right fun h ↦ has h.1]
  · rw [ite_eq_right hat, map_zero, ite_eq_right fun h ↦ hat h.2]

private lemma swapEvenCore_ket_of_even {n : ℕ} {s t : Fin n} (hst : s < t) {a : Fin n → Bool}
    (heven : Even (midCount s t a)) :
    qraEndAlgEquiv n (swapEvenCore n s t) (QuantumInformation.ket a) =
      QuantumInformation.ket (a ∘ Equiv.swap s t) := by
  simp only [swapEvenCore, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    qraEndAlgEquiv_occZero_pair_ket, qraEndAlgEquiv_wittFDag_mul_wittF_ket hst,
    qraEndAlgEquiv_wittF_mul_wittFDag_ket hst, qraEndAlgEquiv_occOne_pair_ket, heven.neg_one_pow]
  cases has : a s <;> cases hat : a t
  · simp [swap_eq_self_of_eq a (has.trans hat.symm)]
  · simp
  · simp
  · simp [swap_eq_self_of_eq a (has.trans hat.symm)]

private lemma swapOddCore_ket_of_odd {n : ℕ} {s t : Fin n} (hst : s < t) {a : Fin n → Bool}
    (hodd : Odd (midCount s t a)) :
    qraEndAlgEquiv n (swapOddCore n s t) (QuantumInformation.ket a) =
      QuantumInformation.ket (a ∘ Equiv.swap s t) := by
  simp only [swapOddCore, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    qraEndAlgEquiv_occZero_pair_ket, qraEndAlgEquiv_wittFDag_mul_wittF_ket hst,
    qraEndAlgEquiv_wittF_mul_wittFDag_ket hst, qraEndAlgEquiv_occOne_pair_ket, hodd.neg_one_pow]
  cases has : a s <;> cases hat : a t
  · simp [swap_eq_self_of_eq a (has.trans hat.symm)]
  · simp
  · simp
  · simp [swap_eq_self_of_eq a (has.trans hat.symm)]

/-- Lemma 4.1 (`\label{l:sw12}`, `article.tex:343-376`): under the Jordan–Wigner spinor isomorphism
`qraEndAlgEquiv n`, `qraSwapAdj n s hs` equals the adjacent wire-swap operator
`swapWireOp s ⟨s.val + 1, hs⟩`. -/
@[simp] theorem qraEndAlgEquiv_qraSwapAdj (n : ℕ) (s : Fin n) (hs : s.val + 1 < n) :
    qraEndAlgEquiv n (qraSwapAdj n s hs) = swapWireOp s ⟨s.val + 1, hs⟩ := by
  have heq : qraSwapAdj n s hs = swapEvenCore n s ⟨s.val + 1, hs⟩ := by
    dsimp [qraSwapAdj, swapEvenCore]; abel
  have hlt : s < ⟨s.val + 1, hs⟩ := Nat.lt_succ_self s.val
  rw [heq]
  refine qubitEnd_ext_ket fun a ↦ ?_
  have hmc : midCount s ⟨s.val + 1, hs⟩ a = 0 := by
    rw [midCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ ⟨hsj, hjt, _⟩
    exact absurd hjt (by change ¬ j.1 < s.1 + 1; have : s.1 < j.1 := hsj; omega)
  rw [swapEvenCore_ket_of_even hlt (by rw [hmc]; exact Even.zero), swapWireOp_ket]

/-- Left Clifford multiplication by `qraSwapAdj n s hs` swaps adjacent wires `s` and `s + 1` on
every computational basis ket `qraKet n a` (`article.tex:358-375`). -/
@[simp] theorem qraSwapAdj_mul_qraKet (n : ℕ) (s : Fin n) (hs : s.val + 1 < n)
    (a : Fin n → Bool) :
    qraSwapAdj n s hs * qraKet n a = qraKet n (a ∘ Equiv.swap s ⟨s.val + 1, hs⟩) := by
  rw [← qraStateEmbed_ket, mul_qraStateEmbed, qraEndAlgEquiv_qraSwapAdj, swapWireOp_ket,
    qraStateEmbed_ket]

/-- Left Clifford multiplication by `qraSwapAdj n s hs` on any embedded state `qraStateEmbed n ψ`
realizes `swapWireOp s ⟨s.val + 1, hs⟩ ψ` (`article.tex:343-350`). -/
theorem qraSwapAdj_mul_qraStateEmbed (n : ℕ) (s : Fin n) (hs : s.val + 1 < n)
    (ψ : QuantumInformation.QubitSpace n) :
    qraSwapAdj n s hs * qraStateEmbed n ψ =
      qraStateEmbed n (swapWireOp s ⟨s.val + 1, hs⟩ ψ) := by
  rw [mul_qraStateEmbed, qraEndAlgEquiv_qraSwapAdj]

/-! ### 2. Section 4.2 Theorem 4.2: General $\mathrm{SWAP}(s, t)$ and Discrepancy Counterexamples -/

/-- Subtype of intermediate wire indices strictly between `s` and `t` (`s < i < t`). -/
abbrev MidWire {n : ℕ} (s t : Fin n) : Type := {i : Fin n // s < i ∧ i < t}

/-- Ordered list of intermediate wires `s < i < t` in increasing index order. -/
def midWires {n : ℕ} (s t : Fin n) : List (MidWire s t) :=
  (List.finRange n).filterMap fun i ↦ if h : s < i ∧ i < t then some ⟨i, h⟩ else none

private lemma mem_midWires {n : ℕ} (s t : Fin n) (m : MidWire s t) : m ∈ midWires s t :=
  List.mem_filterMap.mpr ⟨m.1, List.mem_finRange m.1, by simp [m.2]⟩

/-- Ordered middle-wire occupation projector monomial
$\prod_{s < i < t} (f_i^\dagger f_i)^{a_i} (f_i f_i^\dagger)^{1 - a_i} \in \mathrm{QRA}(n)$ for an
occupation assignment `a : MidWire s t → Bool` (`article.tex:476, 480, 511`). -/
noncomputable def qraMidMonomial (n : ℕ) (s t : Fin n) (a : MidWire s t → Bool) : QRA n :=
  ((midWires s t).map fun m ↦
    if a m then wittFDag n m.1 * wittF n m.1 else wittF n m.1 * wittFDag n m.1).prod

/-- Sum of middle-wire occupation projector monomials over assignments `a : MidWire s t → Bool`
with an odd number of occupied intermediate qubits (`article.tex:476`). -/
noncomputable def qraMidProjOdd (n : ℕ) (s t : Fin n) : QRA n :=
  ∑ a ∈ Finset.univ.filter
    (fun a : MidWire s t → Bool ↦ Odd (Finset.univ.filter fun m ↦ a m = true).card),
    qraMidMonomial n s t a

/-- Sum of middle-wire occupation projector monomials over assignments `a : MidWire s t → Bool`
with an even number of occupied intermediate qubits (`article.tex:480`). -/
noncomputable def qraMidProjEven (n : ℕ) (s t : Fin n) : QRA n :=
  ∑ a ∈ Finset.univ.filter
    (fun a : MidWire s t → Bool ↦ Even (Finset.univ.filter fun m ↦ a m = true).card),
    qraMidMonomial n s t a

/-- Repaired general two-wire swap gate $\mathrm{SWAP}(s, t) \in \mathrm{QRA}(n)$ for $s < t$,
repairing the odd-parity prefactor sign and enforcing $b_i = 1 - a_i$ in Theorem 4.2
(`article.tex:470-527`). -/
noncomputable def qraSwap (n : ℕ) (s t : Fin n) : QRA n :=
  (wittF n s * wittFDag n s * wittF n t * wittFDag n t -
      wittFDag n s * wittF n t + wittF n s * wittFDag n t +
      wittFDag n s * wittF n s * wittFDag n t * wittF n t) *
    qraMidProjOdd n s t +
  (wittF n s * wittFDag n s * wittF n t * wittFDag n t +
      wittFDag n s * wittF n t - wittF n s * wittFDag n t +
      wittFDag n s * wittF n s * wittFDag n t * wittF n t) *
    qraMidProjEven n s t

private lemma qraEndAlgEquiv_qraMidMonomial_ket (n : ℕ) (s t : Fin n) (a : MidWire s t → Bool)
    (x : Fin n → Bool) :
    qraEndAlgEquiv n (qraMidMonomial n s t a) (QuantumInformation.ket x) =
      if a = (fun m : MidWire s t ↦ x m.1) then QuantumInformation.ket x else 0 := by
  have hlist : ∀ l : List (MidWire s t),
      qraEndAlgEquiv n ((l.map fun m ↦
        if a m then wittFDag n m.1 * wittF n m.1 else wittF n m.1 * wittFDag n m.1).prod)
        (QuantumInformation.ket x) =
        if ∀ m ∈ l, a m = x m.1 then QuantumInformation.ket x else 0 := fun l ↦ by
    induction l with
    | nil => simp
    | cons m l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, mul_apply_end, ih]
      by_cases hl : ∀ u ∈ l, a u = x u.1
      · rw [ite_eq_left hl]
        have hstep : qraEndAlgEquiv n
            (if a m then wittFDag n m.1 * wittF n m.1 else wittF n m.1 * wittFDag n m.1)
            (QuantumInformation.ket x) =
            if a m = x m.1 then QuantumInformation.ket x else 0 := by
          cases ham : a m
          · rw [ite_eq_right (by simp), qraEndAlgEquiv_occZero_same_ket]
            cases x m.1 <;> simp
          · rw [ite_eq_left rfl, qraEndAlgEquiv_occOne_same_ket]
            cases x m.1 <;> simp
        rw [hstep]
        by_cases hm : a m = x m.1
        · have hall : ∀ u ∈ m :: l, a u = x u.1 := fun u hu ↦
            (List.mem_cons.mp hu).elim (fun h ↦ h ▸ hm) (hl u)
          rw [ite_eq_left hm, ite_eq_left hall]
        · rw [ite_eq_right hm, ite_eq_right fun hall ↦ hm (hall m List.mem_cons_self)]
      · rw [ite_eq_right hl, map_zero,
          ite_eq_right fun hall ↦ hl fun u hu ↦ hall u (List.mem_cons_of_mem m hu)]
  rw [qraMidMonomial, hlist]
  by_cases ha : a = fun m : MidWire s t ↦ x m.1
  · subst ha; simp
  · rw [ite_eq_right fun hall ↦ ha (funext fun m ↦ hall m (mem_midWires s t m)), ite_eq_right ha]

private lemma card_midWire_true_eq_midCount {n : ℕ} (s t : Fin n) (x : Fin n → Bool) :
    (Finset.univ.filter fun m : MidWire s t ↦ x m.1 = true).card = midCount s t x := by
  rw [midCount]
  refine Finset.card_bij (fun (m : MidWire s t) _ ↦ m.1)
    (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ Subtype.ext h) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    exact ⟨m.2.1, m.2.2, hm⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j, hj.1, hj.2.1⟩, by simp [hj.2.2], rfl⟩

private lemma qraEndAlgEquiv_qraMidProjOdd_ket (n : ℕ) (s t : Fin n) (x : Fin n → Bool) :
    qraEndAlgEquiv n (qraMidProjOdd n s t) (QuantumInformation.ket x) =
      if Odd (midCount s t x) then QuantumInformation.ket x else 0 := by
  rw [qraMidProjOdd, map_sum, LinearMap.sum_apply]
  let ax : MidWire s t → Bool := fun m ↦ x m.1
  by_cases hodd : Odd (midCount s t x)
  · rw [ite_eq_left hodd, Finset.sum_eq_single ax]
    · rw [qraEndAlgEquiv_qraMidMonomial_ket, ite_eq_left rfl]
    · intro a _ hne; rw [qraEndAlgEquiv_qraMidMonomial_ket, ite_eq_right hne]
    · intro hnot
      exfalso; apply hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ax, card_midWire_true_eq_midCount]
      exact hodd
  · rw [ite_eq_right hodd]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [qraEndAlgEquiv_qraMidMonomial_ket, ite_eq_right]
    rintro rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, card_midWire_true_eq_midCount] at ha
    exact hodd ha

private lemma qraEndAlgEquiv_qraMidProjEven_ket (n : ℕ) (s t : Fin n) (x : Fin n → Bool) :
    qraEndAlgEquiv n (qraMidProjEven n s t) (QuantumInformation.ket x) =
      if Even (midCount s t x) then QuantumInformation.ket x else 0 := by
  rw [qraMidProjEven, map_sum, LinearMap.sum_apply]
  let ax : MidWire s t → Bool := fun m ↦ x m.1
  by_cases heven : Even (midCount s t x)
  · rw [ite_eq_left heven, Finset.sum_eq_single ax]
    · rw [qraEndAlgEquiv_qraMidMonomial_ket, ite_eq_left rfl]
    · intro a _ hne; rw [qraEndAlgEquiv_qraMidMonomial_ket, ite_eq_right hne]
    · intro hnot
      exfalso; apply hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ax, card_midWire_true_eq_midCount]
      exact heven
  · rw [ite_eq_right heven]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [qraEndAlgEquiv_qraMidMonomial_ket, ite_eq_right]
    rintro rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, card_midWire_true_eq_midCount] at ha
    exact heven ha

/-- Theorem 4.2 (repaired, `article.tex:470-527`): for all $n$ and all wire indices
$s < t$ in $\mathrm{Fin}\,n$, `qraSwap n s t` maps under `qraEndAlgEquiv n` to `swapWireOp s t`. -/
@[simp] theorem qraEndAlgEquiv_qraSwap {n : ℕ} {s t : Fin n} (hst : s < t) :
    qraEndAlgEquiv n (qraSwap n s t) = swapWireOp s t := by
  refine qubitEnd_ext_ket fun a ↦ ?_
  change (qraEndAlgEquiv n (swapOddCore n s t * qraMidProjOdd n s t +
      swapEvenCore n s t * qraMidProjEven n s t)) (QuantumInformation.ket a) =
    swapWireOp s t (QuantumInformation.ket a)
  rw [map_add, map_mul, map_mul, LinearMap.add_apply, mul_apply_end, mul_apply_end,
    qraEndAlgEquiv_qraMidProjOdd_ket, qraEndAlgEquiv_qraMidProjEven_ket, swapWireOp_ket]
  rcases Nat.even_or_odd (midCount s t a) with heven | hodd
  · have hno : ¬ Odd (midCount s t a) := Nat.not_odd_iff_even.mpr heven
    rw [ite_eq_right hno, ite_eq_left heven, map_zero, zero_add, swapEvenCore_ket_of_even hst heven]
  · have hne : ¬ Even (midCount s t a) := Nat.not_even_iff_odd.mpr hodd
    rw [ite_eq_left hodd, ite_eq_right hne, map_zero, add_zero, swapOddCore_ket_of_odd hst hodd]

/-- Left Clifford multiplication by `qraSwap n s t` ($s < t$) interchanges qubits $s$ and $t$ on
every computational basis ket `qraKet n a`. -/
@[simp] theorem qraSwap_mul_qraKet {n : ℕ} {s t : Fin n} (hst : s < t) (a : Fin n → Bool) :
    qraSwap n s t * qraKet n a = qraKet n (a ∘ Equiv.swap s t) := by
  rw [← qraStateEmbed_ket, mul_qraStateEmbed, qraEndAlgEquiv_qraSwap hst, swapWireOp_ket,
    qraStateEmbed_ket]

/-- Left Clifford multiplication by `qraSwap n s t` ($s < t$) on `qraStateEmbed n ψ` realizes
`swapWireOp s t ψ`. -/
theorem qraSwap_mul_qraStateEmbed {n : ℕ} {s t : Fin n} (hst : s < t)
    (ψ : QuantumInformation.QubitSpace n) :
    qraSwap n s t * qraStateEmbed n ψ = qraStateEmbed n (swapWireOp s t ψ) := by
  rw [mul_qraStateEmbed, qraEndAlgEquiv_qraSwap hst]

/-- Adjacent specialization: when $t = s + 1$, `qraSwap n s ⟨s.val + 1, hs⟩` coincides identically
with Lemma 4.1's `qraSwapAdj n s hs` in $\mathrm{QRA}(n)$. -/
theorem qraSwap_eq_qraSwapAdj (n : ℕ) (s : Fin n) (hs : s.val + 1 < n) :
    qraSwap n s ⟨s.val + 1, hs⟩ = qraSwapAdj n s hs := by
  apply (qraEndAlgEquiv n).injective
  rw [qraEndAlgEquiv_qraSwap (Nat.lt_succ_self s.val), qraEndAlgEquiv_qraSwapAdj]

/-- Literal displayed formula of Eq. `\eqref{swap}` (`article.tex:474-482`) with complementary
exponents $b_i = 1 - a_i$ and the paper's unedited odd-parity prefactor
$f_s f_s^\dagger f_t f_t^\dagger - f_s^\dagger f_t - f_s f_t^\dagger -
f_s^\dagger f_s f_t^\dagger f_t$. -/
noncomputable def qraSwapPaperStrict (n : ℕ) (s t : Fin n) : QRA n :=
  (wittF n s * wittFDag n s * wittF n t * wittFDag n t -
      wittFDag n s * wittF n t - wittF n s * wittFDag n t -
      wittFDag n s * wittF n s * wittFDag n t * wittF n t) *
    qraMidProjOdd n s t +
  (wittF n s * wittFDag n s * wittF n t * wittFDag n t +
      wittFDag n s * wittF n t - wittF n s * wittFDag n t +
      wittFDag n s * wittF n s * wittFDag n t * wittF n t) *
    qraMidProjEven n s t

private lemma midCount_three_02 (a : Fin 3 → Bool) :
    midCount 0 2 a = if a 1 then 1 else 0 := by
  have hset : (Finset.univ.filter fun j : Fin 3 ↦ (0 : Fin 3) < j ∧ j < 2 ∧ a j = true) =
      if a 1 then {1} else ∅ := by
    ext j; fin_cases j <;> cases h1 : a 1 <;> simp [h1]
  rw [midCount, hset]; split_ifs <;> simp

private lemma qraKet_ne_of_ne {n : ℕ} {a b : Fin n → Bool} (h : a ≠ b) :
    qraKet n a ≠ qraKet n b := fun heq ↦ by
  rw [← qraStateEmbed_ket, ← qraStateEmbed_ket] at heq
  have hk := qraStateEmbed_injective n heq
  have h1 := congrArg (fun ψ : QuantumInformation.QubitSpace n ↦ ψ.ofLp a) hk
  simp [QuantumInformation.ket_apply, h] at h1

private lemma qraKet_ne_zero (n : ℕ) (a : Fin n → Bool) : qraKet n a ≠ 0 := fun heq ↦ by
  rw [← qraStateEmbed_ket] at heq
  have hk := qraStateEmbed_injective n (heq.trans (map_zero _).symm)
  have h1 := congrArg (fun ψ : QuantumInformation.QubitSpace n ↦ ψ.ofLp a) hk
  simp [QuantumInformation.ket_apply] at h1

/-- Genuine $\mathrm{QRA}(3)$ counterexample for literal Eq. `\eqref{swap}` (`s = 0, t = 2`) on
$|110\rangle$: `qraSwapPaperStrict 3 0 2` sends $|110\rangle$ to $-|011\rangle$ rather than
$|011\rangle$. -/
theorem qraSwapPaperStrict_three_mul_qraKet_110 :
    qraSwapPaperStrict 3 0 2 * qraKet 3 ![true, true, false] = -qraKet 3 ![false, true, true] ∧
      qraSwapPaperStrict 3 0 2 * qraKet 3 ![true, true, false] ≠
        qraKet 3 (![true, true, false] ∘ Equiv.swap 0 2) := by
  have hval : qraSwapPaperStrict 3 0 2 * qraKet 3 ![true, true, false] =
      -qraKet 3 ![false, true, true] := by
    rw [← qraStateEmbed_ket, ← qraStateEmbed_ket, mul_qraStateEmbed, ← map_neg]
    congr 1
    have hlt : (0 : Fin 3) < 2 := by decide
    have hmc : midCount 0 2 ![true, true, false] = 1 := by simp [midCount_three_02]
    have hswap : (![true, true, false] ∘ Equiv.swap (0 : Fin 3) 2) = ![false, true, true] := by
      ext k; fin_cases k <;> decide
    have h00 : qraEndAlgEquiv 3 (wittF 3 0 * wittFDag 3 0 * wittF 3 2 * wittFDag 3 2)
        (QuantumInformation.ket ![true, true, false]) = 0 := by
      rw [qraEndAlgEquiv_occZero_pair_ket]; simp
    have h01 : qraEndAlgEquiv 3 (wittFDag 3 0 * wittF 3 2)
        (QuantumInformation.ket ![true, true, false]) = 0 := by
      rw [qraEndAlgEquiv_wittFDag_mul_wittF_ket hlt]; simp
    have h10 : qraEndAlgEquiv 3 (wittF 3 0 * wittFDag 3 2)
        (QuantumInformation.ket ![true, true, false]) =
        QuantumInformation.ket ![false, true, true] := by
      rw [qraEndAlgEquiv_wittF_mul_wittFDag_ket hlt, hmc, hswap]; simp
    have h11 : qraEndAlgEquiv 3 (wittFDag 3 0 * wittF 3 0 * wittFDag 3 2 * wittF 3 2)
        (QuantumInformation.ket ![true, true, false]) = 0 := by
      rw [qraEndAlgEquiv_occOne_pair_ket]; simp
    rw [qraSwapPaperStrict, map_add, map_mul, map_mul, LinearMap.add_apply, mul_apply_end,
      mul_apply_end, qraEndAlgEquiv_qraMidProjOdd_ket, qraEndAlgEquiv_qraMidProjEven_ket, hmc,
      ite_eq_left odd_one, ite_eq_right (Nat.not_even_iff_odd.mpr odd_one), map_zero, add_zero,
      map_sub, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply,
      h00, h01, h10, h11, sub_zero, zero_sub, neg_zero, zero_sub]
  refine ⟨hval, ?_⟩
  have hswap : (![true, true, false] ∘ Equiv.swap (0 : Fin 3) 2) = ![false, true, true] := by
    ext k; fin_cases k <;> decide
  rw [hval, hswap]
  intro hc
  have h2 : (2 : ℂ) • qraKet 3 ![false, true, true] = 0 := by
    calc (2 : ℂ) • qraKet 3 ![false, true, true]
        = qraKet 3 ![false, true, true] + qraKet 3 ![false, true, true] := two_smul _ _
      _ = qraKet 3 ![false, true, true] + -qraKet 3 ![false, true, true] := by rw [hc]
      _ = 0 := add_neg_cancel _
  exact qraKet_ne_zero 3 ![false, true, true]
    ((smul_eq_zero.mp h2).resolve_left (by norm_num : (2 : ℂ) ≠ 0))

/-- Genuine $\mathrm{QRA}(3)$ counterexample for literal Eq. `\eqref{swap}` (`s = 0, t = 2`) on
$|111\rangle$: `qraSwapPaperStrict 3 0 2` sends $|111\rangle$ to $-|111\rangle$ rather than
$|111\rangle$. -/
theorem qraSwapPaperStrict_three_mul_qraKet_111 :
    qraSwapPaperStrict 3 0 2 * qraKet 3 ![true, true, true] = -qraKet 3 ![true, true, true] ∧
      qraSwapPaperStrict 3 0 2 * qraKet 3 ![true, true, true] ≠
        qraKet 3 (![true, true, true] ∘ Equiv.swap 0 2) := by
  have hval : qraSwapPaperStrict 3 0 2 * qraKet 3 ![true, true, true] =
      -qraKet 3 ![true, true, true] := by
    rw [← qraStateEmbed_ket, mul_qraStateEmbed, ← map_neg]
    congr 1
    have hlt : (0 : Fin 3) < 2 := by decide
    have hmc : midCount 0 2 ![true, true, true] = 1 := by simp [midCount_three_02]
    have h00 : qraEndAlgEquiv 3 (wittF 3 0 * wittFDag 3 0 * wittF 3 2 * wittFDag 3 2)
        (QuantumInformation.ket ![true, true, true]) = 0 := by
      rw [qraEndAlgEquiv_occZero_pair_ket]; simp
    have h01 : qraEndAlgEquiv 3 (wittFDag 3 0 * wittF 3 2)
        (QuantumInformation.ket ![true, true, true]) = 0 := by
      rw [qraEndAlgEquiv_wittFDag_mul_wittF_ket hlt]; simp
    have h10 : qraEndAlgEquiv 3 (wittF 3 0 * wittFDag 3 2)
        (QuantumInformation.ket ![true, true, true]) = 0 := by
      rw [qraEndAlgEquiv_wittF_mul_wittFDag_ket hlt]; simp
    have h11 : qraEndAlgEquiv 3 (wittFDag 3 0 * wittF 3 0 * wittFDag 3 2 * wittF 3 2)
        (QuantumInformation.ket ![true, true, true]) =
        QuantumInformation.ket ![true, true, true] := by
      rw [qraEndAlgEquiv_occOne_pair_ket]; simp
    rw [qraSwapPaperStrict, map_add, map_mul, map_mul, LinearMap.add_apply, mul_apply_end,
      mul_apply_end, qraEndAlgEquiv_qraMidProjOdd_ket, qraEndAlgEquiv_qraMidProjEven_ket, hmc,
      ite_eq_left odd_one, ite_eq_right (Nat.not_even_iff_odd.mpr odd_one), map_zero, add_zero,
      map_sub, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply,
      h00, h01, h10, h11, sub_zero, zero_sub, neg_zero, zero_sub]
  refine ⟨hval, ?_⟩
  have hswap : (![true, true, true] ∘ Equiv.swap (0 : Fin 3) 2) = ![true, true, true] := by
    ext k; fin_cases k <;> decide
  rw [hval, hswap]
  intro hc
  have h2 : (2 : ℂ) • qraKet 3 ![true, true, true] = 0 := by
    calc (2 : ℂ) • qraKet 3 ![true, true, true]
        = qraKet 3 ![true, true, true] + qraKet 3 ![true, true, true] := two_smul _ _
      _ = qraKet 3 ![true, true, true] + -qraKet 3 ![true, true, true] := by rw [hc]
      _ = 0 := add_neg_cancel _
  exact qraKet_ne_zero 3 ![true, true, true]
    ((smul_eq_zero.mp h2).resolve_left (by norm_num : (2 : ℂ) ≠ 0))

/-- Literal Eq. `\eqref{swap}` / `\eqref{s1n}` at $n = 3, s = 0, t = 2$ summing over all middle
exponent pairs $(a_2, b_2) \in \{0, 1\}^2$ satisfying $a_2 + b_2 \in \{0, 1\}$ (`article.tex:510`),
so $(a_2, b_2) = (1, 0)$ contributes $f_2^\dagger f_2$ to the odd sum while $(0, 0)$ and $(0, 1)$
contribute $1 + f_2 f_2^\dagger$ to the even sum. -/
noncomputable def qraSwapPaperLeOne3_02 : QRA 3 :=
  (wittF 3 0 * wittFDag 3 0 * wittF 3 2 * wittFDag 3 2 -
      wittFDag 3 0 * wittF 3 2 - wittF 3 0 * wittFDag 3 2 -
      wittFDag 3 0 * wittF 3 0 * wittFDag 3 2 * wittF 3 2) *
    (wittFDag 3 1 * wittF 3 1) +
  (wittF 3 0 * wittFDag 3 0 * wittF 3 2 * wittFDag 3 2 +
      wittFDag 3 0 * wittF 3 2 - wittF 3 0 * wittFDag 3 2 +
      wittFDag 3 0 * wittF 3 0 * wittFDag 3 2 * wittF 3 2) *
    (1 + wittF 3 1 * wittFDag 3 1)

/-- Genuine $\mathrm{QRA}(3)$ counterexample for $a_2 + b_2 \in \{0, 1\}$ (`article.tex:510`) on
$|000\rangle$: `qraSwapPaperLeOne3_02` scales $|000\rangle$ by $2$ rather than fixing
$|000\rangle$. -/
theorem qraSwapPaperLeOne3_02_mul_qraKet_000 :
    qraSwapPaperLeOne3_02 * qraKet 3 ![false, false, false] =
        (2 : ℂ) • qraKet 3 ![false, false, false] ∧
      qraSwapPaperLeOne3_02 * qraKet 3 ![false, false, false] ≠
        qraKet 3 (![false, false, false] ∘ Equiv.swap 0 2) := by
  have hval : qraSwapPaperLeOne3_02 * qraKet 3 ![false, false, false] =
      (2 : ℂ) • qraKet 3 ![false, false, false] := by
    rw [← qraStateEmbed_ket, mul_qraStateEmbed, ← map_smul]
    congr 1
    have hlt : (0 : Fin 3) < 2 := by decide
    have hone : (1 : Module.End ℂ (QuantumInformation.QubitSpace 3))
        (QuantumInformation.ket ![false, false, false]) =
        QuantumInformation.ket ![false, false, false] := rfl
    have hocc1 : qraEndAlgEquiv 3 (wittFDag 3 1 * wittF 3 1)
        (QuantumInformation.ket ![false, false, false]) = 0 := by
      rw [qraEndAlgEquiv_occOne_same_ket]; simp
    have hocc0 : qraEndAlgEquiv 3 (wittF 3 1 * wittFDag 3 1)
        (QuantumInformation.ket ![false, false, false]) =
        QuantumInformation.ket ![false, false, false] := by
      rw [qraEndAlgEquiv_occZero_same_ket]; simp
    have h00 : qraEndAlgEquiv 3 (wittF 3 0 * wittFDag 3 0 * wittF 3 2 * wittFDag 3 2)
        (QuantumInformation.ket ![false, false, false]) =
        QuantumInformation.ket ![false, false, false] := by
      rw [qraEndAlgEquiv_occZero_pair_ket]; simp
    have h01 : qraEndAlgEquiv 3 (wittFDag 3 0 * wittF 3 2)
        (QuantumInformation.ket ![false, false, false]) = 0 := by
      rw [qraEndAlgEquiv_wittFDag_mul_wittF_ket hlt]; simp
    have h10 : qraEndAlgEquiv 3 (wittF 3 0 * wittFDag 3 2)
        (QuantumInformation.ket ![false, false, false]) = 0 := by
      rw [qraEndAlgEquiv_wittF_mul_wittFDag_ket hlt]; simp
    have h11 : qraEndAlgEquiv 3 (wittFDag 3 0 * wittF 3 0 * wittFDag 3 2 * wittF 3 2)
        (QuantumInformation.ket ![false, false, false]) = 0 := by
      rw [qraEndAlgEquiv_occOne_pair_ket]; simp
    have heven : qraEndAlgEquiv 3
        (wittF 3 0 * wittFDag 3 0 * wittF 3 2 * wittFDag 3 2 + wittFDag 3 0 * wittF 3 2 -
          wittF 3 0 * wittFDag 3 2 + wittFDag 3 0 * wittF 3 0 * wittFDag 3 2 * wittF 3 2)
        (QuantumInformation.ket ![false, false, false]) =
        QuantumInformation.ket ![false, false, false] := by
      rw [map_add, map_sub, map_add, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.add_apply, h00, h01, h10, h11, add_zero, sub_zero, add_zero]
    have hoddTerm : qraEndAlgEquiv 3
        ((wittF 3 0 * wittFDag 3 0 * wittF 3 2 * wittFDag 3 2 - wittFDag 3 0 * wittF 3 2 -
            wittF 3 0 * wittFDag 3 2 - wittFDag 3 0 * wittF 3 0 * wittFDag 3 2 * wittF 3 2) *
          (wittFDag 3 1 * wittF 3 1)) (QuantumInformation.ket ![false, false, false]) = 0 := by
      rw [map_mul, mul_apply_end, hocc1, map_zero]
    have honeocc0 : qraEndAlgEquiv 3 (1 + wittF 3 1 * wittFDag 3 1)
        (QuantumInformation.ket ![false, false, false]) =
        (2 : ℂ) • QuantumInformation.ket ![false, false, false] := by
      rw [map_add, map_one, LinearMap.add_apply, hone, hocc0, two_smul]
    have hevenTerm : qraEndAlgEquiv 3
        ((wittF 3 0 * wittFDag 3 0 * wittF 3 2 * wittFDag 3 2 + wittFDag 3 0 * wittF 3 2 -
            wittF 3 0 * wittFDag 3 2 + wittFDag 3 0 * wittF 3 0 * wittFDag 3 2 * wittF 3 2) *
          (1 + wittF 3 1 * wittFDag 3 1)) (QuantumInformation.ket ![false, false, false]) =
        (2 : ℂ) • QuantumInformation.ket ![false, false, false] := by
      rw [map_mul, mul_apply_end, honeocc0, map_smul, heven]
    rw [qraSwapPaperLeOne3_02, map_add, LinearMap.add_apply, hoddTerm, hevenTerm, zero_add]
  refine ⟨hval, ?_⟩
  have hswap : (![false, false, false] ∘ Equiv.swap (0 : Fin 3) 2) = ![false, false, false] := by
    ext k; fin_cases k <;> decide
  rw [hval, hswap]
  intro hc
  have h1 : qraKet 3 ![false, false, false] = 0 := by
    have hsub := sub_eq_zero.mpr hc
    rwa [two_smul, add_sub_cancel_right] at hsub
  exact qraKet_ne_zero 3 ![false, false, false] h1

/-- Genuine $\mathrm{QRA}(3)$ counterexample for $a_2 + b_2 \in \{0, 1\}$ (`article.tex:510`) on
$|111\rangle$: `qraSwapPaperLeOne3_02` annihilates $|111\rangle$ rather than fixing
$|111\rangle$. -/
theorem qraSwapPaperLeOne3_02_mul_qraKet_111 :
    qraSwapPaperLeOne3_02 * qraKet 3 ![true, true, true] = 0 ∧
      qraSwapPaperLeOne3_02 * qraKet 3 ![true, true, true] ≠
        qraKet 3 (![true, true, true] ∘ Equiv.swap 0 2) := by
  have hval : qraSwapPaperLeOne3_02 * qraKet 3 ![true, true, true] = 0 := by
    rw [← qraStateEmbed_ket, mul_qraStateEmbed, ← map_zero (qraStateEmbed 3)]
    congr 1
    have hlt : (0 : Fin 3) < 2 := by decide
    have hone : (1 : Module.End ℂ (QuantumInformation.QubitSpace 3))
        (QuantumInformation.ket ![true, true, true]) =
        QuantumInformation.ket ![true, true, true] := rfl
    have hocc1 : qraEndAlgEquiv 3 (wittFDag 3 1 * wittF 3 1)
        (QuantumInformation.ket ![true, true, true]) =
        QuantumInformation.ket ![true, true, true] := by
      rw [qraEndAlgEquiv_occOne_same_ket]; simp
    have hocc0 : qraEndAlgEquiv 3 (wittF 3 1 * wittFDag 3 1)
        (QuantumInformation.ket ![true, true, true]) = 0 := by
      rw [qraEndAlgEquiv_occZero_same_ket]; simp
    have h00 : qraEndAlgEquiv 3 (wittF 3 0 * wittFDag 3 0 * wittF 3 2 * wittFDag 3 2)
        (QuantumInformation.ket ![true, true, true]) = 0 := by
      rw [qraEndAlgEquiv_occZero_pair_ket]; simp
    have h01 : qraEndAlgEquiv 3 (wittFDag 3 0 * wittF 3 2)
        (QuantumInformation.ket ![true, true, true]) = 0 := by
      rw [qraEndAlgEquiv_wittFDag_mul_wittF_ket hlt]; simp
    have h10 : qraEndAlgEquiv 3 (wittF 3 0 * wittFDag 3 2)
        (QuantumInformation.ket ![true, true, true]) = 0 := by
      rw [qraEndAlgEquiv_wittF_mul_wittFDag_ket hlt]; simp
    have h11 : qraEndAlgEquiv 3 (wittFDag 3 0 * wittF 3 0 * wittFDag 3 2 * wittF 3 2)
        (QuantumInformation.ket ![true, true, true]) =
        QuantumInformation.ket ![true, true, true] := by
      rw [qraEndAlgEquiv_occOne_pair_ket]; simp
    have hodd : qraEndAlgEquiv 3
        (wittF 3 0 * wittFDag 3 0 * wittF 3 2 * wittFDag 3 2 - wittFDag 3 0 * wittF 3 2 -
          wittF 3 0 * wittFDag 3 2 - wittFDag 3 0 * wittF 3 0 * wittFDag 3 2 * wittF 3 2)
        (QuantumInformation.ket ![true, true, true]) =
        -QuantumInformation.ket ![true, true, true] := by
      rw [map_sub, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply,
        h00, h01, h10, h11, sub_zero, sub_zero, zero_sub]
    have heven : qraEndAlgEquiv 3
        (wittF 3 0 * wittFDag 3 0 * wittF 3 2 * wittFDag 3 2 + wittFDag 3 0 * wittF 3 2 -
          wittF 3 0 * wittFDag 3 2 + wittFDag 3 0 * wittF 3 0 * wittFDag 3 2 * wittF 3 2)
        (QuantumInformation.ket ![true, true, true]) =
        QuantumInformation.ket ![true, true, true] := by
      rw [map_add, map_sub, map_add, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.add_apply, h00, h01, h10, h11, zero_add, sub_zero, zero_add]
    have hoddTerm : qraEndAlgEquiv 3
        ((wittF 3 0 * wittFDag 3 0 * wittF 3 2 * wittFDag 3 2 - wittFDag 3 0 * wittF 3 2 -
            wittF 3 0 * wittFDag 3 2 - wittFDag 3 0 * wittF 3 0 * wittFDag 3 2 * wittF 3 2) *
          (wittFDag 3 1 * wittF 3 1)) (QuantumInformation.ket ![true, true, true]) =
        -QuantumInformation.ket ![true, true, true] := by
      rw [map_mul, mul_apply_end, hocc1, hodd]
    have honeocc0 : qraEndAlgEquiv 3 (1 + wittF 3 1 * wittFDag 3 1)
        (QuantumInformation.ket ![true, true, true]) =
        QuantumInformation.ket ![true, true, true] := by
      rw [map_add, map_one, LinearMap.add_apply, hone, hocc0, add_zero]
    have hevenTerm : qraEndAlgEquiv 3
        ((wittF 3 0 * wittFDag 3 0 * wittF 3 2 * wittFDag 3 2 + wittFDag 3 0 * wittF 3 2 -
            wittF 3 0 * wittFDag 3 2 + wittFDag 3 0 * wittF 3 0 * wittFDag 3 2 * wittF 3 2) *
          (1 + wittF 3 1 * wittFDag 3 1)) (QuantumInformation.ket ![true, true, true]) =
        QuantumInformation.ket ![true, true, true] := by
      rw [map_mul, mul_apply_end, honeocc0, heven]
    rw [qraSwapPaperLeOne3_02, map_add, LinearMap.add_apply, hoddTerm, hevenTerm, neg_add_cancel]
  have hswap : (![true, true, true] ∘ Equiv.swap (0 : Fin 3) 2) = ![true, true, true] := by
    ext k; fin_cases k <;> decide
  exact ⟨hval, by rw [hval, hswap]; exact (qraKet_ne_zero 3 ![true, true, true]).symm⟩

/-! ### 3. Section 4.1 & Section 5.2: Parallel Circuit Sign-Changing Rules -/

/-- Untapped (`1`-tagged) part of a single-qubit `2 × 2` gate `A` on wire `0` of
$\mathrm{QRA}(m + 1)$ (`article.tex:328, 691`). -/
noncomputable def qraWireZeroPos (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) : QRA (m + 1) :=
  A 0 0 • (wittF (m + 1) 0 * wittFDag (m + 1) 0) + A 1 0 • wittFDag (m + 1) 0

/-- `a`-tagged part of a single-qubit `2 × 2` gate `A` on wire `0` of $\mathrm{QRA}(m + 1)$,
collecting terms with an odd count of $\{f_0^\dagger f_0, f_0\}$ (`article.tex:328, 691`). -/
noncomputable def qraWireZeroTagA (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) : QRA (m + 1) :=
  A 0 1 • wittF (m + 1) 0 + A 1 1 • (wittFDag (m + 1) 0 * wittF (m + 1) 0)

/-- General two-gate parallel sign-changing combination on $\mathrm{QRA}(m + 1)$ pairing a
single-qubit gate `A` on wire `0` with even/odd Witt-parity components `rEven, rOdd` on wires
$\ge 1$ via $ab \mapsto -1, a \mapsto 1, b \mapsto 1$ (`article.tex:326-330, 720-727`). -/
noncomputable def qraParallelWireZero (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (rEven rOdd : QRA (m + 1)) : QRA (m + 1) :=
  qraWireZeroPos m A * rEven + qraWireZeroPos m A * rOdd +
    qraWireZeroTagA m A * rEven - qraWireZeroTagA m A * rOdd

/-- Even-length (`1`-tagged) Witt part of a single-qubit gate `B` on wire `1` of $\mathrm{QRA}(2)$
(`article.tex:326-327`). -/
noncomputable def qraRightEven2 (B : Matrix (Fin 2) (Fin 2) ℂ) : QRA 2 :=
  B 0 0 • (wittF 2 1 * wittFDag 2 1) + B 1 1 • (wittFDag 2 1 * wittF 2 1)

/-- Odd-length (`b`-tagged) Witt part of a single-qubit gate `B` on wire `1` of $\mathrm{QRA}(2)$
(`article.tex:326-327`). -/
noncomputable def qraRightOdd2 (B : Matrix (Fin 2) (Fin 2) ℂ) : QRA 2 :=
  B 0 1 • wittF 2 1 + B 1 0 • wittFDag 2 1

/-- Two-gate parallel circuit representation $A \otimes B \in \mathrm{QRA}(2)$ obtained from
Rules 1–3 (`article.tex:326-330`). -/
noncomputable def qraParallelTwo (A B : Matrix (Fin 2) (Fin 2) ℂ) : QRA 2 :=
  qraParallelWireZero 1 A (qraRightEven2 B) (qraRightOdd2 B)

private lemma wireZeroPos_ket (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin (m + 1) → Bool) :
    qraEndAlgEquiv (m + 1) (qraWireZeroPos m A) (QuantumInformation.ket x) =
      if x 0 = false then
        A 0 0 • QuantumInformation.ket (Function.update x 0 false) +
          A 1 0 • QuantumInformation.ket (Function.update x 0 true)
      else 0 := by
  have hcard : (Finset.univ.filter fun j : Fin (m + 1) ↦ j < 0 ∧ x j = true) = ∅ := by
    ext j; simp
  rw [qraWireZeroPos, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, qraEndAlgEquiv_occZero_same_ket, qraEndAlgEquiv_wittFDag,
    fermionCreate_ket, hcard]
  cases hx0 : x 0
  · have hself : Function.update x 0 false = x := by
      ext j; by_cases hj : j = 0
      · subst hj; simp [hx0]
      · simp [hj]
    simp [hself]
  · simp

private lemma wireZeroTagA_ket (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin (m + 1) → Bool) :
    qraEndAlgEquiv (m + 1) (qraWireZeroTagA m A) (QuantumInformation.ket x) =
      if x 0 = true then
        A 0 1 • QuantumInformation.ket (Function.update x 0 false) +
          A 1 1 • QuantumInformation.ket (Function.update x 0 true)
      else 0 := by
  have hcard : (Finset.univ.filter fun j : Fin (m + 1) ↦ j < 0 ∧ x j = true) = ∅ := by
    ext j; simp
  rw [qraWireZeroTagA, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, qraEndAlgEquiv_occOne_same_ket, qraEndAlgEquiv_wittF,
    fermionAnnihilate_ket, hcard]
  cases hx0 : x 0
  · simp
  · have hself : Function.update x 0 true = x := by
      ext j; by_cases hj : j = 0
      · subst hj; simp [hx0]
      · simp [hj]
    simp [hself]

/-- General correctness of `qraParallelWireZero`: if `rEven` acts on wire `0` trivially and `rOdd`
picks up the Jordan–Wigner sign $(-1)^{x_0}$, then `qraParallelWireZero m A rEven rOdd` applies
`rEven + rOdd` (with wire `0` treated as unoccupied) tensored with `A` on wire `0`. -/
theorem qraEndAlgEquiv_qraParallelWireZero_ket (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (rEven rOdd : QRA (m + 1)) (E O : (Fin (m + 1) → Bool) → (Fin m → Bool) → ℂ)
    (hEven : ∀ x : Fin (m + 1) → Bool,
      qraEndAlgEquiv (m + 1) rEven (QuantumInformation.ket x) =
        ∑ y : Fin m → Bool, E x y • QuantumInformation.ket (Fin.cons (x 0) y))
    (hOdd : ∀ x : Fin (m + 1) → Bool,
      qraEndAlgEquiv (m + 1) rOdd (QuantumInformation.ket x) =
        (if x 0 then (-1 : ℂ) else 1) •
          ∑ y : Fin m → Bool, O x y • QuantumInformation.ket (Fin.cons (x 0) y))
    (x : Fin (m + 1) → Bool) :
    qraEndAlgEquiv (m + 1) (qraParallelWireZero m A rEven rOdd) (QuantumInformation.ket x) =
      ∑ y : Fin m → Bool, (E x y + O x y) •
        (A 0 (if x 0 then 1 else 0) • QuantumInformation.ket (Fin.cons false y) +
          A 1 (if x 0 then 1 else 0) • QuantumInformation.ket (Fin.cons true y)) := by
  have hupd (b c : Bool) (y : Fin m → Bool) :
      Function.update (Fin.cons b y : Fin (m + 1) → Bool) 0 c = Fin.cons c y := by
    ext j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp
    · simp
  simp only [qraParallelWireZero, map_sub, map_add, map_mul, LinearMap.sub_apply,
    LinearMap.add_apply, mul_apply_end, hEven, hOdd, map_smul, map_sum]
  cases hx0 : x 0
  · simp only [Bool.false_eq_true, ↓reduceIte, one_smul, wireZeroPos_ket, wireZeroTagA_ket,
      Fin.cons_zero, smul_zero, Finset.sum_const_zero, add_zero, sub_zero, hupd,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [add_smul]
  · simp only [↓reduceIte, neg_one_smul, wireZeroPos_ket, wireZeroTagA_ket, Fin.cons_zero,
      Bool.true_eq_false, smul_zero, Finset.sum_const_zero, zero_add, sub_neg_eq_add, hupd,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [add_smul]

private lemma fermion_two_1_ket (c₀ c₁ : Bool) :
    fermionAnnihilate 2 1 (QuantumInformation.ket ![c₀, c₁]) =
      (if c₁ then (if c₀ then (-1 : ℂ) else 1) • QuantumInformation.ket ![c₀, false] else 0) ∧
    fermionCreate 2 1 (QuantumInformation.ket ![c₀, c₁]) =
      (if c₁ then 0 else (if c₀ then (-1 : ℂ) else 1) • QuantumInformation.ket ![c₀, true]) := by
  have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ j < 1 ∧ ![c₀, c₁] j = true) =
      if c₀ then {0} else ∅ := by
    ext j; fin_cases j <;> cases c₀ <;> simp
  have hupd (b : Bool) : Function.update ![c₀, c₁] 1 b = ![c₀, b] := by
    ext j; fin_cases j <;> simp
  rw [fermionAnnihilate_ket, fermionCreate_ket, hfilt, hupd, hupd]
  cases c₀ <;> cases c₁ <;> simp

/-- Action of `qraParallelTwo A B` on a 2-qubit basis ket `ket ![c₀, c₁]`. -/
theorem qraEndAlgEquiv_qraParallelTwo_ket (A B : Matrix (Fin 2) (Fin 2) ℂ) (c₀ c₁ : Bool) :
    qraEndAlgEquiv 2 (qraParallelTwo A B) (QuantumInformation.ket ![c₀, c₁]) =
      ∑ r₀ : Bool, ∑ r₁ : Bool,
        (A (if r₀ then 1 else 0) (if c₀ then 1 else 0) *
          B (if r₁ then 1 else 0) (if c₁ then 1 else 0)) •
          QuantumInformation.ket ![r₀, r₁] := by
  let E : (Fin 2 → Bool) → (Fin 1 → Bool) → ℂ := fun x y ↦
    if y 0 = x 1 then B (if y 0 then 1 else 0) (if x 1 then 1 else 0) else 0
  let O : (Fin 2 → Bool) → (Fin 1 → Bool) → ℂ := fun x y ↦
    if y 0 = !x 1 then B (if y 0 then 1 else 0) (if x 1 then 1 else 0) else 0
  have hcons (b₀ : Bool) (y : Fin 1 → Bool) : Fin.cons b₀ y = ![b₀, y 0] := by
    ext j; fin_cases j <;> rfl
  have hEven (x : Fin 2 → Bool) :
      qraEndAlgEquiv 2 (qraRightEven2 B) (QuantumInformation.ket x) =
        ∑ y : Fin 1 → Bool, E x y • QuantumInformation.ket (Fin.cons (x 0) y) := by
    have hx : x = ![x 0, x 1] := by ext j; fin_cases j <;> rfl
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {![false], ![true]} := by decide
    rw [qraRightEven2, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, qraEndAlgEquiv_occZero_same_ket, qraEndAlgEquiv_occOne_same_ket,
      huniv, Finset.sum_pair (by decide)]
    simp only [E, hcons, Matrix.cons_val_zero]
    cases hx1 : x 1
    · have h0 : ![x 0, false] = x := by rw [← hx1]; exact hx.symm
      simp [h0]
    · have h1 : ![x 0, true] = x := by rw [← hx1]; exact hx.symm
      simp [h1]
  have hOdd (x : Fin 2 → Bool) :
      qraEndAlgEquiv 2 (qraRightOdd2 B) (QuantumInformation.ket x) =
        (if x 0 then (-1 : ℂ) else 1) •
          ∑ y : Fin 1 → Bool, O x y • QuantumInformation.ket (Fin.cons (x 0) y) := by
    have hx : x = ![x 0, x 1] := by ext j; fin_cases j <;> rfl
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {![false], ![true]} := by decide
    conv_lhs => rw [hx]
    rw [qraRightOdd2, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, qraEndAlgEquiv_wittF, qraEndAlgEquiv_wittFDag,
      (fermion_two_1_ket (x 0) (x 1)).1, (fermion_two_1_ket (x 0) (x 1)).2, huniv,
      Finset.sum_pair (by decide)]
    simp only [O, hcons, Matrix.cons_val_zero]
    cases x 0 <;> cases x 1 <;> simp [smul_smul]
  rw [qraParallelTwo, qraEndAlgEquiv_qraParallelWireZero_ket 1 A _ _ E O hEven hOdd ![c₀, c₁]]
  have huniv1 : (Finset.univ : Finset (Fin 1 → Bool)) = {![false], ![true]} := by decide
  have hunivB : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [huniv1, Finset.sum_pair (by decide), hunivB, Finset.sum_pair (by decide)]
  simp only [Finset.sum_pair (by decide : false ≠ true), E, O, hcons, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  cases c₀ <;> cases c₁ <;> simp [smul_add, smul_smul, mul_comm] <;> abel

/-- Matrix-element theorem for the two-gate parallel sign-changing rule (`article.tex:326-330`):
for all $2 \times 2$ complex matrices $A, B$, `qraParallelTwo A B` acts on $\mathrm{QubitSpace}(2)$
with Kronecker matrix entries $A_{r_0, c_0} B_{r_1, c_1}$. -/
theorem inner_ket_qraParallelTwo (A B : Matrix (Fin 2) (Fin 2) ℂ) (r₀ r₁ c₀ c₁ : Bool) :
    ⟪QuantumInformation.ket ![r₀, r₁],
      qraEndAlgEquiv 2 (qraParallelTwo A B) (QuantumInformation.ket ![c₀, c₁])⟫_ℂ =
      A (if r₀ then 1 else 0) (if c₀ then 1 else 0) *
        B (if r₁ then 1 else 0) (if c₁ then 1 else 0) := by
  rw [QuantumInformation.inner_ket_left, qraEndAlgEquiv_qraParallelTwo_ket]
  have hunivB : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [hunivB, Finset.sum_pair (by decide)]
  simp only [Finset.sum_pair (by decide : false ≠ true), PiLp.add_apply, PiLp.smul_apply,
    QuantumInformation.ket_apply, smul_eq_mul]
  cases r₀ <;> cases r₁ <;> simp [funext_iff, Fin.forall_fin_two]

/-- Two-player strategy operator specialization of `qraParallelTwo`: plugging in `strategyMat p₁`
and `strategyMat p₂` recovers `(strategyGateOp 0 p₁).comp (strategyGateOp 1 p₂)`. -/
theorem qraEndAlgEquiv_qraParallelTwo_strategyMat (p₁ p₂ : ℝ) :
    qraEndAlgEquiv 2 (qraParallelTwo (strategyMat p₁) (strategyMat p₂)) =
      (strategyGateOp 0 p₁).comp (strategyGateOp 1 p₂) := by
  refine qubitEnd_ext_ket fun c ↦ ?_
  have hc : c = ![c 0, c 1] := by ext j; fin_cases j <;> rfl
  rw [hc]; ext x
  have hx : x = ![x 0, x 1] := by ext j; fin_cases j <;> rfl
  rw [hx, ← QuantumInformation.inner_ket_left, inner_ket_qraParallelTwo, LinearMap.comp_apply,
    strategyGateOp_apply, strategyGateOp_apply]
  cases x 0 <;> cases x 1 <;> cases c 0 <;> cases c 1 <;>
    simp [QuantumInformation.ket_apply, QuantumInformation.bitFlip_apply, funext_iff,
      Fin.forall_fin_two]

/-- QRA representation of $\mathrm{H}(1) \otimes \mathrm{Id}(2) \otimes \mathrm{Id}(3)$ in
$\mathrm{QRA}(3)$ (`article.tex:711-714`). -/
noncomputable def qraHadamard0_3 : QRA 3 :=
  ((Real.sqrt 2)⁻¹ : ℂ) •
    (wittF 3 0 * wittFDag 3 0 + wittF 3 0 + wittFDag 3 0 - wittFDag 3 0 * wittF 3 0) *
    (wittF 3 1 * wittFDag 3 1 + wittFDag 3 1 * wittF 3 1) *
    (wittF 3 2 * wittFDag 3 2 + wittFDag 3 2 * wittF 3 2)

/-- Under `qraEndAlgEquiv 3`, `qraHadamard0_3` equals `hadamardWireOp 0`. -/
@[simp] theorem qraEndAlgEquiv_qraHadamard0_3 :
    qraEndAlgEquiv 3 qraHadamard0_3 = hadamardWireOp 0 := by
  have hid1 : wittF 3 1 * wittFDag 3 1 + wittFDag 3 1 * wittF 3 1 = 1 :=
    wittF_mul_wittFDag_add_comm 3 1
  have hid2 : wittF 3 2 * wittFDag 3 2 + wittFDag 3 2 * wittF 3 2 = 1 :=
    wittF_mul_wittFDag_add_comm 3 2
  have hcard (a : Fin 3 → Bool) :
      (Finset.univ.filter fun j : Fin 3 ↦ j < 0 ∧ a j = true) = ∅ := by ext j; simp
  refine qubitEnd_ext_ket fun a ↦ ?_
  rw [qraHadamard0_3, hid1, hid2, mul_one, mul_one, map_smul, LinearMap.smul_apply, map_sub,
    map_add, map_add, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.add_apply,
    qraEndAlgEquiv_occZero_same_ket, qraEndAlgEquiv_wittF, qraEndAlgEquiv_wittFDag,
    qraEndAlgEquiv_occOne_same_ket, fermionAnnihilate_ket, fermionCreate_ket, hcard,
    hadamardWireOp_ket, QuantumInformation.bitFlip_apply]
  cases ha0 : a 0
  · simp [add_comm]
  · simp [sub_eq_add_neg]

/-- QRA representation of $\mathrm{CNOT}(1, 2) \otimes \mathrm{Id}(3)$ in $\mathrm{QRA}(3)$
(`article.tex:716-719`). -/
noncomputable def qraCnot01_3 : QRA 3 :=
  (wittF 3 0 * wittFDag 3 0 * wittF 3 1 * wittFDag 3 1 +
      wittF 3 0 * wittFDag 3 0 * (wittFDag 3 1 * wittF 3 1) -
      wittFDag 3 0 * wittF 3 0 * wittF 3 1 -
      wittFDag 3 0 * wittF 3 0 * wittFDag 3 1) *
    (wittF 3 2 * wittFDag 3 2 + wittFDag 3 2 * wittF 3 2)

private lemma fermion_three_ket (x₀ x₁ x₂ : Bool) :
    (fermionAnnihilate 3 1 (QuantumInformation.ket ![x₀, x₁, x₂]) =
      if x₁ then (if x₀ then (-1 : ℂ) else 1) • QuantumInformation.ket ![x₀, false, x₂] else 0) ∧
    (fermionCreate 3 1 (QuantumInformation.ket ![x₀, x₁, x₂]) =
      if x₁ then 0 else (if x₀ then (-1 : ℂ) else 1) • QuantumInformation.ket ![x₀, true, x₂]) ∧
    (fermionAnnihilate 3 2 (QuantumInformation.ket ![x₀, x₁, x₂]) =
      if x₂ then (if x₀ != x₁ then (-1 : ℂ) else 1) • QuantumInformation.ket ![x₀, x₁, false]
      else 0) ∧
    (fermionCreate 3 2 (QuantumInformation.ket ![x₀, x₁, x₂]) =
      if x₂ then 0
      else (if x₀ != x₁ then (-1 : ℂ) else 1) • QuantumInformation.ket ![x₀, x₁, true]) := by
  have hf1 : (Finset.univ.filter fun j : Fin 3 ↦ j < 1 ∧ ![x₀, x₁, x₂] j = true) =
      if x₀ then {0} else ∅ := by ext j; fin_cases j <;> cases x₀ <;> simp
  have hf2 : (Finset.univ.filter fun j : Fin 3 ↦ j < 2 ∧ ![x₀, x₁, x₂] j = true) =
      match x₀, x₁ with
      | false, false => ∅
      | true, false => {0}
      | false, true => {1}
      | true, true => {0, 1} := by
    ext j; fin_cases j <;> cases x₀ <;> cases x₁ <;> simp
  have hu1 (b : Bool) : Function.update ![x₀, x₁, x₂] 1 b = ![x₀, b, x₂] := by
    ext j; fin_cases j <;> simp
  have hu2 (b : Bool) : Function.update ![x₀, x₁, x₂] 2 b = ![x₀, x₁, b] := by
    ext j; fin_cases j <;> simp
  rw [fermionAnnihilate_ket, fermionCreate_ket, fermionAnnihilate_ket, fermionCreate_ket,
    hf1, hf2, hu1, hu1, hu2, hu2]
  cases x₀ <;> cases x₁ <;> cases x₂ <;> simp

/-- Under `qraEndAlgEquiv 3`, `qraCnot01_3` equals `cnotWireOp 0 1`. -/
@[simp] theorem qraEndAlgEquiv_qraCnot01_3 :
    qraEndAlgEquiv 3 qraCnot01_3 = cnotWireOp 0 1 := by
  have hid01 : wittF 3 1 * wittFDag 3 1 + wittFDag 3 1 * wittF 3 1 = 1 :=
    wittF_mul_wittFDag_add_comm 3 1
  have hid2 : wittF 3 2 * wittFDag 3 2 + wittFDag 3 2 * wittF 3 2 = 1 :=
    wittF_mul_wittFDag_add_comm 3 2
  have hre3 : qraCnot01_3 = wittF 3 0 * wittFDag 3 0 -
      (wittFDag 3 0 * wittF 3 0) * wittF 3 1 -
      (wittFDag 3 0 * wittF 3 0) * wittFDag 3 1 := by
    rw [qraCnot01_3, hid2, mul_one]
    calc wittF 3 0 * wittFDag 3 0 * wittF 3 1 * wittFDag 3 1 +
          wittF 3 0 * wittFDag 3 0 * (wittFDag 3 1 * wittF 3 1) -
          wittFDag 3 0 * wittF 3 0 * wittF 3 1 -
          wittFDag 3 0 * wittF 3 0 * wittFDag 3 1
        = (wittF 3 0 * wittFDag 3 0) * (wittF 3 1 * wittFDag 3 1 + wittFDag 3 1 * wittF 3 1) -
          (wittFDag 3 0 * wittF 3 0) * wittF 3 1 -
          (wittFDag 3 0 * wittF 3 0) * wittFDag 3 1 := by
          simp only [mul_add, mul_assoc]
      _ = wittF 3 0 * wittFDag 3 0 -
          (wittFDag 3 0 * wittF 3 0) * wittF 3 1 -
          (wittFDag 3 0 * wittF 3 0) * wittFDag 3 1 := by rw [hid01, mul_one]
  refine qubitEnd_ext_ket fun a ↦ ?_
  have ha : a = ![a 0, a 1, a 2] := by ext j; fin_cases j <;> rfl
  rw [ha, hre3, cnotWireOp_ket (by decide : (0 : Fin 3) ≠ 1)]
  simp only [map_sub, map_mul, LinearMap.sub_apply, mul_apply_end, qraEndAlgEquiv_wittF,
    qraEndAlgEquiv_wittFDag, (fermion_three_ket (a 0) (a 1) (a 2)).1,
    (fermion_three_ket (a 0) (a 1) (a 2)).2.1]
  have hflip (b₀ b₁ b₂ : Bool) : QuantumInformation.bitFlip 1 ![b₀, b₁, b₂] = ![b₀, !b₁, b₂] := by
    ext j; fin_cases j <;> simp [QuantumInformation.bitFlip_apply]
  cases a 0 <;> cases a 1 <;>
    simp [hflip, fermionAnnihilate_create_same_ket, fermionCreate_annihilate_same_ket]

/-- QRA representation of $\mathrm{Id}(1) \otimes \mathrm{CNOT}(2, 3)$ in $\mathrm{QRA}(3)$
obtained from the two-gate parallel sign-changing rule (`article.tex:720-727`). -/
noncomputable def qraId0Cnot12_3 : QRA 3 :=
  qraParallelWireZero 2 1
    (wittF 3 1 * wittFDag 3 1 * (wittF 3 2 * wittFDag 3 2) +
      wittF 3 1 * wittFDag 3 1 * (wittFDag 3 2 * wittF 3 2))
    (-(wittFDag 3 1 * wittF 3 1 * wittF 3 2) - wittFDag 3 1 * wittF 3 1 * wittFDag 3 2)

/-- Explicit 8-monomial expansion of `qraId0Cnot12_3` matching `article.tex:725-726`. -/
theorem qraId0Cnot12_3_eq_expanded :
    qraId0Cnot12_3 =
      (wittF 3 0 * wittFDag 3 0) * (wittF 3 1 * wittFDag 3 1) * (wittF 3 2 * wittFDag 3 2) +
        (wittF 3 0 * wittFDag 3 0) * (wittF 3 1 * wittFDag 3 1) * (wittFDag 3 2 * wittF 3 2) -
        (wittF 3 0 * wittFDag 3 0) * (wittFDag 3 1 * wittF 3 1) * wittF 3 2 -
        (wittF 3 0 * wittFDag 3 0) * (wittFDag 3 1 * wittF 3 1) * wittFDag 3 2 +
        (wittFDag 3 0 * wittF 3 0) * (wittF 3 1 * wittFDag 3 1) * (wittF 3 2 * wittFDag 3 2) +
        (wittFDag 3 0 * wittF 3 0) * (wittF 3 1 * wittFDag 3 1) * (wittFDag 3 2 * wittF 3 2) +
        (wittFDag 3 0 * wittF 3 0) * (wittFDag 3 1 * wittF 3 1) * wittF 3 2 +
        (wittFDag 3 0 * wittF 3 0) * (wittFDag 3 1 * wittF 3 1) * wittFDag 3 2 := by
  simp only [qraId0Cnot12_3, qraParallelWireZero, qraWireZeroPos, qraWireZeroTagA,
    Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), one_smul, zero_smul, add_zero, zero_add]
  simp only [mul_add, sub_eq_add_neg, mul_neg, neg_add_rev, neg_neg, mul_assoc]; abel

/-- Under `qraEndAlgEquiv 3`, `qraId0Cnot12_3` equals `cnotWireOp 1 2` (`article.tex:720-727`). -/
@[simp] theorem qraEndAlgEquiv_qraId0Cnot12_3 :
    qraEndAlgEquiv 3 qraId0Cnot12_3 = cnotWireOp 1 2 := by
  refine qubitEnd_ext_ket fun a ↦ ?_
  have ha : a = ![a 0, a 1, a 2] := by ext j; fin_cases j <;> rfl
  rw [ha, qraId0Cnot12_3_eq_expanded, cnotWireOp_ket (by decide : (1 : Fin 3) ≠ 2)]
  simp only [map_add, map_sub, map_mul, LinearMap.add_apply, LinearMap.sub_apply, mul_apply_end,
    qraEndAlgEquiv_wittF, qraEndAlgEquiv_wittFDag]
  have hflip (b₀ b₁ b₂ : Bool) : QuantumInformation.bitFlip 2 ![b₀, b₁, b₂] = ![b₀, b₁, !b₂] := by
    ext j; fin_cases j <;> simp [QuantumInformation.bitFlip_apply]
  have hf2a : ∀ x₀ x₁ x₂ : Bool,
      fermionAnnihilate 3 2 (QuantumInformation.ket ![x₀, x₁, x₂]) =
        if x₂ then (if x₀ != x₁ then (-1 : ℂ) else 1) •
          QuantumInformation.ket ![x₀, x₁, false] else 0 := fun x₀ x₁ x₂ ↦
    (fermion_three_ket x₀ x₁ x₂).2.2.1
  have hf2c : ∀ x₀ x₁ x₂ : Bool,
      fermionCreate 3 2 (QuantumInformation.ket ![x₀, x₁, x₂]) =
        if x₂ then 0 else (if x₀ != x₁ then (-1 : ℂ) else 1) •
          QuantumInformation.ket ![x₀, x₁, true] := fun x₀ x₁ x₂ ↦
    (fermion_three_ket x₀ x₁ x₂).2.2.2
  have h10 : ∀ x₀ x₁ x₂ : Bool,
      fermionAnnihilate 3 1 (fermionCreate 3 1 (QuantumInformation.ket ![x₀, x₁, x₂])) =
        if x₁ = false then QuantumInformation.ket ![x₀, x₁, x₂] else 0 := fun x₀ x₁ x₂ ↦
    fermionAnnihilate_create_same_ket 3 1 ![x₀, x₁, x₂]
  have h11 : ∀ x₀ x₁ x₂ : Bool,
      fermionCreate 3 1 (fermionAnnihilate 3 1 (QuantumInformation.ket ![x₀, x₁, x₂])) =
        if x₁ = true then QuantumInformation.ket ![x₀, x₁, x₂] else 0 := fun x₀ x₁ x₂ ↦
    fermionCreate_annihilate_same_ket 3 1 ![x₀, x₁, x₂]
  have h00 : ∀ x₀ x₁ x₂ : Bool,
      fermionAnnihilate 3 0 (fermionCreate 3 0 (QuantumInformation.ket ![x₀, x₁, x₂])) =
        if x₀ = false then QuantumInformation.ket ![x₀, x₁, x₂] else 0 := fun x₀ x₁ x₂ ↦
    fermionAnnihilate_create_same_ket 3 0 ![x₀, x₁, x₂]
  have h01 : ∀ x₀ x₁ x₂ : Bool,
      fermionCreate 3 0 (fermionAnnihilate 3 0 (QuantumInformation.ket ![x₀, x₁, x₂])) =
        if x₀ = true then QuantumInformation.ket ![x₀, x₁, x₂] else 0 := fun x₀ x₁ x₂ ↦
    fermionCreate_annihilate_same_ket 3 0 ![x₀, x₁, x₂]
  cases a 0 <;> cases a 1 <;> cases a 2 <;>
    simp [hf2a, hf2c, hflip, h10, h11, h00, h01]

/-- Complete QRA representation of the three-qubit GHZ entanglement gate
$\hat{J}_3(1) = (\mathrm{Id}(1) \otimes \mathrm{CNOT}(2,3))
(\mathrm{CNOT}(1,2) \otimes \mathrm{Id}(3)) (\mathrm{H}(1) \otimes \mathrm{Id}(2) \otimes
\mathrm{Id}(3))$ (`article.tex:709, 728`). -/
noncomputable def qraJ3True : QRA 3 := qraId0Cnot12_3 * qraCnot01_3 * qraHadamard0_3

/-- Under `qraEndAlgEquiv 3`, `qraJ3True` equals
`(cnotWireOp 1 2).comp ((cnotWireOp 0 1).comp (hadamardWireOp 0))`. -/
@[simp] theorem qraEndAlgEquiv_qraJ3True :
    qraEndAlgEquiv 3 qraJ3True =
      (cnotWireOp 1 2).comp ((cnotWireOp 0 1).comp (hadamardWireOp 0)) := by
  rw [qraJ3True, map_mul, map_mul, qraEndAlgEquiv_qraId0Cnot12_3, qraEndAlgEquiv_qraCnot01_3,
    qraEndAlgEquiv_qraHadamard0_3]; rfl

/-- Acting with `qraJ3True` on the vacuum $I \in \mathrm{QRA}(3)$ produces the 3-qubit GHZ state
$(|000\rangle + |111\rangle) / \sqrt{2}$ (`article.tex:258, 709-728`). -/
theorem qraJ3True_mul_qraVac :
    qraJ3True * qraVac 3 =
      ((Real.sqrt 2)⁻¹ : ℂ) •
        (qraKet 3 ![false, false, false] + qraKet 3 ![true, true, true]) := by
  rw [← qraKet_false, ← qraStateEmbed_ket, mul_qraStateEmbed, qraEndAlgEquiv_qraJ3True,
    LinearMap.comp_apply, LinearMap.comp_apply, ghz_three_ket, map_smul, map_add,
    qraStateEmbed_ket, qraStateEmbed_ket]
  have hf : (fun _ : Fin 3 ↦ false) = ![false, false, false] := by ext j; fin_cases j <;> rfl
  have ht : (fun _ : Fin 3 ↦ true) = ![true, true, true] := by ext j; fin_cases j <;> rfl
  rw [hf, ht]

/-- `1`-tagged (`f₁ f₁†`) middle component of a single-qubit gate `B` on wire `1` of
$\mathrm{QRA}(3)$ (`article.tex:692, 701`). -/
noncomputable def qraMidTag1 (B : Matrix (Fin 2) (Fin 2) ℂ) : QRA 3 :=
  B 0 0 • (wittF 3 1 * wittFDag 3 1)

/-- `b`-tagged (`f₁†`) middle component of a single-qubit gate `B` on wire `1` of $\mathrm{QRA}(3)$
(`article.tex:692, 701`). -/
noncomputable def qraMidTagB (B : Matrix (Fin 2) (Fin 2) ℂ) : QRA 3 :=
  B 1 0 • wittFDag 3 1

/-- `c`-tagged (`f₁`) middle component of a single-qubit gate `B` on wire `1` of $\mathrm{QRA}(3)$
(`article.tex:692, 701`). -/
noncomputable def qraMidTagC (B : Matrix (Fin 2) (Fin 2) ℂ) : QRA 3 :=
  B 0 1 • wittF 3 1

/-- `d`-tagged (`f₁† f₁`) middle component of a single-qubit gate `B` on wire `1` of
$\mathrm{QRA}(3)$ (`article.tex:692, 701`). -/
noncomputable def qraMidTagD (B : Matrix (Fin 2) (Fin 2) ℂ) : QRA 3 :=
  B 1 1 • (wittFDag 3 1 * wittF 3 1)

/-- `1`-tagged even component of a single-qubit gate `C` on wire `2` of $\mathrm{QRA}(3)$
(`article.tex:693, 702`). -/
noncomputable def qraRightTag1_3 (C : Matrix (Fin 2) (Fin 2) ℂ) : QRA 3 :=
  C 0 0 • (wittF 3 2 * wittFDag 3 2) + C 1 1 • (wittFDag 3 2 * wittF 3 2)

/-- `e`-tagged odd component of a single-qubit gate `C` on wire `2` of $\mathrm{QRA}(3)$
(`article.tex:693, 702`). -/
noncomputable def qraRightTagE_3 (C : Matrix (Fin 2) (Fin 2) ℂ) : QRA 3 :=
  C 0 1 • wittF 3 2 + C 1 0 • wittFDag 3 2

/-- Five-parameter three-gate parallel circuit representation $A \otimes B \otimes C \in
\mathrm{QRA}(3)$ defined by the 16-term sign reassignment (`+1` on `1, a, b, c, d, e, ad, be, abe,
ade` and `-1` on `ab, ac, ae, ce, de, ace`) from `article.tex:690-696`. -/
noncomputable def qraParallelThree (A B C : Matrix (Fin 2) (Fin 2) ℂ) : QRA 3 :=
  let A1 := qraWireZeroPos 2 A
  let Aa := qraWireZeroTagA 2 A
  let B1 := qraMidTag1 B
  let Bb := qraMidTagB B
  let Bc := qraMidTagC B
  let Bd := qraMidTagD B
  let C1 := qraRightTag1_3 C
  let Ce := qraRightTagE_3 C
  A1 * B1 * C1 + A1 * Bb * C1 + A1 * Bc * C1 + A1 * Bd * C1 +
    A1 * B1 * Ce + A1 * Bb * Ce - A1 * Bc * Ce - A1 * Bd * Ce +
    Aa * B1 * C1 - Aa * Bb * C1 - Aa * Bc * C1 + Aa * Bd * C1 -
    Aa * B1 * Ce + Aa * Bb * Ce - Aa * Bc * Ce + Aa * Bd * Ce

/-- Algebraic equivalence between the 5-parameter 16-term sign-changing rule `qraParallelThree` and
iterated application of the 2-gate sign-changing rule (`article.tex:705`). -/
theorem qraParallelThree_eq_iterated (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    qraParallelThree A B C =
      qraParallelWireZero 2 A
        (qraMidTag1 B * qraRightTag1_3 C + qraMidTagD B * qraRightTag1_3 C +
          qraMidTagB B * qraRightTagE_3 C - qraMidTagC B * qraRightTagE_3 C)
        (qraMidTagB B * qraRightTag1_3 C + qraMidTagC B * qraRightTag1_3 C +
          qraMidTag1 B * qraRightTagE_3 C - qraMidTagD B * qraRightTagE_3 C) := by
  dsimp only [qraParallelThree, qraParallelWireZero]
  simp only [mul_add, mul_sub, mul_assoc]
  abel

/-- Action of `qraParallelThree A B C` on a 3-qubit computational basis ket `ket ![c₀, c₁, c₂]`. -/
theorem qraEndAlgEquiv_qraParallelThree_ket (A B C : Matrix (Fin 2) (Fin 2) ℂ)
    (c₀ c₁ c₂ : Bool) :
    qraEndAlgEquiv 3 (qraParallelThree A B C) (QuantumInformation.ket ![c₀, c₁, c₂]) =
      ∑ r₀ : Bool, ∑ r₁ : Bool, ∑ r₂ : Bool,
        (A (if r₀ then 1 else 0) (if c₀ then 1 else 0) *
          B (if r₁ then 1 else 0) (if c₁ then 1 else 0) *
          C (if r₂ then 1 else 0) (if c₂ then 1 else 0)) •
          QuantumInformation.ket ![r₀, r₁, r₂] := by
  let rEven := qraMidTag1 B * qraRightTag1_3 C + qraMidTagD B * qraRightTag1_3 C +
    qraMidTagB B * qraRightTagE_3 C - qraMidTagC B * qraRightTagE_3 C
  let rOdd := qraMidTagB B * qraRightTag1_3 C + qraMidTagC B * qraRightTag1_3 C +
    qraMidTag1 B * qraRightTagE_3 C - qraMidTagD B * qraRightTagE_3 C
  let E : (Fin 3 → Bool) → (Fin 2 → Bool) → ℂ := fun x y ↦
    if (y 0 == x 1) == (y 1 == x 2) then
      B (if y 0 then 1 else 0) (if x 1 then 1 else 0) *
        C (if y 1 then 1 else 0) (if x 2 then 1 else 0)
    else 0
  let O : (Fin 3 → Bool) → (Fin 2 → Bool) → ℂ := fun x y ↦
    if (y 0 == x 1) != (y 1 == x 2) then
      B (if y 0 then 1 else 0) (if x 1 then 1 else 0) *
        C (if y 1 then 1 else 0) (if x 2 then 1 else 0)
    else 0
  have hcons (b₀ : Bool) (y : Fin 2 → Bool) : Fin.cons b₀ y = ![b₀, y 0, y 1] := by
    ext j; fin_cases j <;> rfl
  have huniv2 : (Finset.univ : Finset (Fin 2 → Bool)) =
      {![false, false], ![false, true], ![true, false], ![true, true]} := by decide
  have hEven (x : Fin 3 → Bool) :
      qraEndAlgEquiv 3 rEven (QuantumInformation.ket x) =
        ∑ y : Fin 2 → Bool, E x y • QuantumInformation.ket (Fin.cons (x 0) y) := by
    have hx : x = ![x 0, x 1, x 2] := by ext j; fin_cases j <;> rfl
    rw [hx]
    simp only [rEven, qraMidTag1, qraMidTagB, qraMidTagC, qraMidTagD, qraRightTag1_3,
      qraRightTagE_3, map_sub, map_add, map_mul, map_smul, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, mul_apply_end, qraEndAlgEquiv_wittF,
      qraEndAlgEquiv_wittFDag, huniv2]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [E, hcons, Matrix.cons_val_zero, Matrix.cons_val_one]
    cases x 0 <;> cases x 1 <;> cases x 2 <;>
      simp [(fermion_three_ket _ _ _).1, (fermion_three_ket _ _ _).2.1,
        (fermion_three_ket _ _ _).2.2.1, (fermion_three_ket _ _ _).2.2.2,
        smul_smul, mul_comm] <;>
      abel
  have hOdd (x : Fin 3 → Bool) :
      qraEndAlgEquiv 3 rOdd (QuantumInformation.ket x) =
        (if x 0 then (-1 : ℂ) else 1) •
          ∑ y : Fin 2 → Bool, O x y • QuantumInformation.ket (Fin.cons (x 0) y) := by
    have hx : x = ![x 0, x 1, x 2] := by ext j; fin_cases j <;> rfl
    rw [hx]
    simp only [rOdd, qraMidTag1, qraMidTagB, qraMidTagC, qraMidTagD, qraRightTag1_3,
      qraRightTagE_3, map_sub, map_add, map_mul, map_smul, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, mul_apply_end, qraEndAlgEquiv_wittF,
      qraEndAlgEquiv_wittFDag, huniv2]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [O, hcons, Matrix.cons_val_zero, Matrix.cons_val_one]
    cases x 0 <;> cases x 1 <;> cases x 2 <;>
      simp [(fermion_three_ket _ _ _).1, (fermion_three_ket _ _ _).2.1,
        (fermion_three_ket _ _ _).2.2.1, (fermion_three_ket _ _ _).2.2.2,
        smul_add, smul_smul, mul_comm] <;> abel
  rw [qraParallelThree_eq_iterated,
    qraEndAlgEquiv_qraParallelWireZero_ket 2 A rEven rOdd E O hEven hOdd ![c₀, c₁, c₂], huniv2]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have hunivB : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [hunivB]
  simp only [Finset.sum_pair (by decide : false ≠ true), E, O, hcons, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  cases c₀ <;> cases c₁ <;> cases c₂ <;>
    simp [smul_add, smul_smul, mul_assoc, mul_comm, mul_left_comm] <;> abel

/-- Matrix-element theorem for the 5-parameter three-gate parallel sign-changing rule
(`article.tex:690-696`): for all $2 \times 2$ complex matrices $A, B, C$, `qraParallelThree A B C`
acts on $\mathrm{QubitSpace}(3)$ with triple tensor-product entries
$A_{r_0, c_0} B_{r_1, c_1} C_{r_2, c_2}$. -/
theorem inner_ket_qraParallelThree (A B C : Matrix (Fin 2) (Fin 2) ℂ)
    (r₀ r₁ r₂ c₀ c₁ c₂ : Bool) :
    ⟪QuantumInformation.ket ![r₀, r₁, r₂],
      qraEndAlgEquiv 3 (qraParallelThree A B C) (QuantumInformation.ket ![c₀, c₁, c₂])⟫_ℂ =
      A (if r₀ then 1 else 0) (if c₀ then 1 else 0) *
        B (if r₁ then 1 else 0) (if c₁ then 1 else 0) *
        C (if r₂ then 1 else 0) (if c₂ then 1 else 0) := by
  rw [QuantumInformation.inner_ket_left, qraEndAlgEquiv_qraParallelThree_ket]
  have hunivB : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [hunivB]
  simp only [Finset.sum_pair (by decide : false ≠ true), PiLp.add_apply, PiLp.smul_apply,
    QuantumInformation.ket_apply, smul_eq_mul]
  have hfin3 : ∀ x₀ x₁ x₂ y₀ y₁ y₂ : Bool,
      (![x₀, x₁, x₂] = ![y₀, y₁, y₂]) ↔ (x₀ = y₀ ∧ x₁ = y₁ ∧ x₂ = y₂) := by decide
  cases r₀ <;> cases r₁ <;> cases r₂ <;> simp [hfin3]

/-- Three-player strategy operator specialization of `qraParallelThree` (`article.tex:699-703`):
evaluating `qraParallelThree` at `strategyMat p₁`, `strategyMat p₂`, `strategyMat p₃` yields the
three-qubit parallel strategy operator
`(strategyGateOp 0 p₁).comp ((strategyGateOp 1 p₂).comp (strategyGateOp 2 p₃))`. -/
theorem qraEndAlgEquiv_qraParallelThree_strategyMat (p₁ p₂ p₃ : ℝ) :
    qraEndAlgEquiv 3 (qraParallelThree (strategyMat p₁) (strategyMat p₂) (strategyMat p₃)) =
      (strategyGateOp 0 p₁).comp ((strategyGateOp 1 p₂).comp (strategyGateOp 2 p₃)) := by
  refine qubitEnd_ext_ket fun c ↦ ?_
  have hc : c = ![c 0, c 1, c 2] := by ext j; fin_cases j <;> rfl
  rw [hc]; ext x
  have hx : x = ![x 0, x 1, x 2] := by ext j; fin_cases j <;> rfl
  rw [hx, ← QuantumInformation.inner_ket_left, inner_ket_qraParallelThree, LinearMap.comp_apply,
    LinearMap.comp_apply, strategyGateOp_apply, strategyGateOp_apply, strategyGateOp_apply]
  have hfin3 : ∀ x₀ x₁ x₂ y₀ y₁ y₂ : Bool,
      (![x₀, x₁, x₂] = ![y₀, y₁, y₂]) ↔ (x₀ = y₀ ∧ x₁ = y₁ ∧ x₂ = y₂) := by decide
  have hbf0 : ∀ b₀ b₁ b₂ : Bool, QuantumInformation.bitFlip 0 ![b₀, b₁, b₂] = ![!b₀, b₁, b₂] := by
    intro b₀ b₁ b₂; ext k; fin_cases k <;> simp [QuantumInformation.bitFlip_eval]
  have hbf1 : ∀ b₀ b₁ b₂ : Bool, QuantumInformation.bitFlip 1 ![b₀, b₁, b₂] = ![b₀, !b₁, b₂] := by
    intro b₀ b₁ b₂; ext k; fin_cases k <;> simp [QuantumInformation.bitFlip_eval]
  have hbf2 : ∀ b₀ b₁ b₂ : Bool, QuantumInformation.bitFlip 2 ![b₀, b₁, b₂] = ![b₀, b₁, !b₂] := by
    intro b₀ b₁ b₂; ext k; fin_cases k <;> simp [QuantumInformation.bitFlip_eval]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases c 0 <;> cases c 1 <;> cases c 2 <;>
    simp [QuantumInformation.ket_apply, hbf0, hbf1, hbf2, hfin3] <;> ring

end Papers.arxiv_2310_18067
