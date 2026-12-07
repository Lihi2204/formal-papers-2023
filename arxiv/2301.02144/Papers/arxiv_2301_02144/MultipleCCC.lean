module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nishant Kumar, Sudhan Majhi, and
Ashish K. Upadhyay, "A Direct and New Construction of Near-Optimal Multiple ZCZ Sequence Sets",
arXiv:2301.02144 (v2), https://arxiv.org/abs/2301.02144v2. Original paper copyright (c) 2023 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_02144.Correlation
public import Papers.arxiv_2301_02144.GeneralizedBoolean
public import Papers.arxiv_2301_02144.Partition
public import PaperLib.InformationTheory.Coding.ComplementaryCode.CodeSets
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiple Complete Complementary Codes with Inter-Set Zero Cross-Correlation Zone

This module formalizes Section II-D (`The Existing Construction of Multiple CCCs`, Lemma 2) of
Nishant Kumar, Sudhan Majhi, and Ashish K. Upadhyay, *"A Direct and New Construction of
Near-Optimal Multiple ZCZ Sequence Sets"* (`arXiv:2301.02144v2`), stated directly on the canonical
upstream carriers `InformationTheory.GolayComplementary.IsGolayComplementaryFamily`,
`Matrix.aperiodicCrossCorrSum`, `InformationTheory.IsCCC`, and `InformationTheory.IsMultipleCCC`.

## Main declarations

* `Papers.arxiv_2301_02144.multipleCCCGBF`, `multipleCCCRowSeq`, `multipleCCCCode`,
  `multipleCCCSet`: the generalised Boolean functions and $2^{k+1} \times 2^m$ code matrices
  $S^{(t_1, t_2)}$ forming the $2^s$ code sets $\mathbf{S}^{t_1}$.
* `Papers.arxiv_2301_02144.aperiodicCrossCorrSum_multipleCCCCode_zero_self`,
  `aperiodicCrossCorrSum_multipleCCCCode_zero_of_ne`,
  `aperiodicCrossCorrSum_multipleCCCCode_eq_zero_of_ne_zero`,
  `aperiodicCrossCorrSum_multipleCCCCode_eq_zero_of_same_cluster`,
  `isGolayComplementaryFamily_multipleCCCCode`, `isCCC_multipleCCCSet`,
  `isCompleteComplementaryCode_multipleCCCSet`,
  `aperiodicCrossCorrSum_multipleCCCCode_eq_zero_of_ne_cluster`,
  `isMultipleCCC_multipleCCCSet`: complete proof of Lemma 2 showing that
  $\{\mathbf{S}^{t_1}\}_{t_1 < 2^s}$ is a multiple $(2^{k+1}, 2^{k+1}, 2^m)$-CCC with inter-set
  zero cross-correlation zone $2^{m-s}$.

## Source correspondence

* Section II-D, Lemma 2 `\label{l2}`, Equations `\label{eq:10}` and `\label{eq:11}`
  (`lines 225–240`): `multipleCCCGBF`, `multipleCCCRowSeq`, `multipleCCCCode`, `multipleCCCSet`.
* Section II-D, Lemma 2 `\label{l2}` conclusion (`lines 230–232`):
  `aperiodicCrossCorrSum_multipleCCCCode_zero_self`,
  `aperiodicCrossCorrSum_multipleCCCCode_eq_zero_of_same_cluster`,
  `isGolayComplementaryFamily_multipleCCCCode`, `isCCC_multipleCCCSet`,
  `aperiodicCrossCorrSum_multipleCCCCode_eq_zero_of_ne_cluster`, `isMultipleCCC_multipleCCCSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_02144

open scoped BigOperators
open PaperLib
open InformationTheory.GolayComplementary
  (phaseRoot pAryDigits ofPAryDigits ebfComplexSeq IsGolayComplementaryFamily)

/-! ### Multiple CCC Construction $S^{(t_1, t_2)}$ and $\mathbf{S}^{t_1}$ -/

/-- The generalised Boolean function generating the $\nu$-th row sequence $s_\nu^{(t_1, t_2)}$ of
the Golay complementary set $S^{(t_1, t_2)}$ for cluster index $t_1 \in \mathrm{Fin}(2^s)$, code
index $t_2 \in \mathrm{Fin}(2^{k+1})$, and row index $\nu \in \mathrm{Fin}(2^{k+1})$:
$$f(x) + \frac{q}{2}\left(\sum_{\beta=0}^{k-1} d_\beta x_{j_\beta} + d x_{\gamma_1}
  + \sum_{\beta=0}^{k-1} b_\beta x_{j_\beta}
  + \sum_{\alpha=0}^{s-1} d_{k-s+\alpha} b_{k+1+\alpha} + b_k x_{\gamma_2}\right),$$
where $(d_0, \dots, d_{k-1}, d) = \mathrm{pAryDigits}\ 2\ (k + 1)\ \nu$,
$(b_0, \dots, b_k) = \mathrm{pAryDigits}\ 2\ (k + 1)\ t_2$, and
$(b_{k+1}, \dots, b_{k+s}) = \mathrm{pAryDigits}\ 2\ s\ t_1$. -/
def multipleCCCGBF {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) (ν : Fin (2 ^ (k + 1))) : GBF m q :=
  fun x ↦
    f x + halfScale q
      ((∑ β : Fin k, pAryDigits 2 (k + 1) ν.val ⟨β.val, by omega⟩ * x (P.jVar β)) +
        pAryDigits 2 (k + 1) ν.val ⟨k, by omega⟩ * x P.γ₁ +
        (∑ β : Fin k, pAryDigits 2 (k + 1) t₂.val ⟨β.val, by omega⟩ * x (P.jVar β)) +
        (∑ α : Fin s, pAryDigits 2 (k + 1) ν.val ⟨k - s + α.val, by have := P.hs; omega⟩ *
          pAryDigits 2 s t₁.val α) +
        pAryDigits 2 (k + 1) t₂.val ⟨k, by omega⟩ * x P.γ₂)

theorem multipleCCCGBF_def {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) (ν : Fin (2 ^ (k + 1))) :
    multipleCCCGBF P f t₁ t₂ ν =
      fun x ↦
        f x + halfScale q
          ((∑ β : Fin k, pAryDigits 2 (k + 1) ν.val ⟨β.val, by omega⟩ * x (P.jVar β)) +
            pAryDigits 2 (k + 1) ν.val ⟨k, by omega⟩ * x P.γ₁ +
            (∑ β : Fin k, pAryDigits 2 (k + 1) t₂.val ⟨β.val, by omega⟩ * x (P.jVar β)) +
            (∑ α : Fin s, pAryDigits 2 (k + 1) ν.val ⟨k - s + α.val, by have := P.hs; omega⟩ *
              pAryDigits 2 s t₁.val α) +
            pAryDigits 2 (k + 1) t₂.val ⟨k, by omega⟩ * x P.γ₂) := by
  rfl

@[simp, grind =]
theorem multipleCCCGBF_apply {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) (ν : Fin (2 ^ (k + 1))) (x : Fin m → ZMod 2) :
    multipleCCCGBF P f t₁ t₂ ν x =
      f x + halfScale q
        ((∑ β : Fin k, pAryDigits 2 (k + 1) ν.val ⟨β.val, by omega⟩ * x (P.jVar β)) +
          pAryDigits 2 (k + 1) ν.val ⟨k, by omega⟩ * x P.γ₁ +
          (∑ β : Fin k, pAryDigits 2 (k + 1) t₂.val ⟨β.val, by omega⟩ * x (P.jVar β)) +
          (∑ α : Fin s, pAryDigits 2 (k + 1) ν.val ⟨k - s + α.val, by have := P.hs; omega⟩ *
            pAryDigits 2 s t₁.val α) +
          pAryDigits 2 (k + 1) t₂.val ⟨k, by omega⟩ * x P.γ₂) := by
  rfl

/-- The $\nu$-th complex row sequence $s_\nu^{(t_1, t_2)} = \Psi(\mathrm{multipleCCCGBF}_\nu)$ of
length $2^m$ in the code $S^{(t_1, t_2)}$. -/
noncomputable def multipleCCCRowSeq {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) (ν : Fin (2 ^ (k + 1))) : Fin (2 ^ m) → ℂ :=
  ebfComplexSeq 2 q m (2 ^ m) (multipleCCCGBF P f t₁ t₂ ν)

theorem multipleCCCRowSeq_def {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) (ν : Fin (2 ^ (k + 1))) :
    multipleCCCRowSeq P f t₁ t₂ ν = ebfComplexSeq 2 q m (2 ^ m) (multipleCCCGBF P f t₁ t₂ ν) := by
  rfl

@[simp, grind =]
theorem multipleCCCRowSeq_apply {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) (ν : Fin (2 ^ (k + 1))) (i : Fin (2 ^ m)) :
    multipleCCCRowSeq P f t₁ t₂ ν i =
      phaseRoot q (multipleCCCGBF P f t₁ t₂ ν (pAryDigits 2 m i.val)) := by
  rw [multipleCCCRowSeq_def, InformationTheory.GolayComplementary.ebfComplexSeq_apply,
    InformationTheory.GolayComplementary.ebfZModSeq_apply]

/-- The $2^{k+1} \times 2^m$ code matrix $S^{(t_1, t_2)}$ whose $\nu$-th row is
$s_\nu^{(t_1, t_2)}$. -/
noncomputable def multipleCCCCode {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ m)) ℂ :=
  Matrix.of fun ν i ↦ multipleCCCRowSeq P f t₁ t₂ ν i

theorem multipleCCCCode_def {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) :
    multipleCCCCode P f t₁ t₂ = Matrix.of fun ν i ↦ multipleCCCRowSeq P f t₁ t₂ ν i := by
  rfl

@[simp, grind =]
theorem multipleCCCCode_apply {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) (ν : Fin (2 ^ (k + 1))) (i : Fin (2 ^ m)) :
    multipleCCCCode P f t₁ t₂ ν i = multipleCCCRowSeq P f t₁ t₂ ν i := by
  rfl

/-- The $t_1$-th complete complementary code set
$\mathbf{S}^{t_1} = \{S^{(t_1, t_2)} : 0 \le t_2 < 2^{k+1}\}$, consisting of $2^{k+1}$ codes of
size $2^{k+1} \times 2^m$. -/
noncomputable def multipleCCCSet {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (t₁ : Fin (2 ^ s)) : Fin (2 ^ (k + 1)) → Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ m)) ℂ :=
  fun t₂ ↦ multipleCCCCode P f t₁ t₂

theorem multipleCCCSet_def {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (t₁ : Fin (2 ^ s)) :
    multipleCCCSet P f t₁ = fun t₂ ↦ multipleCCCCode P f t₁ t₂ := by
  rfl

@[simp, grind =]
theorem multipleCCCSet_apply {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) :
    multipleCCCSet P f t₁ t₂ = multipleCCCCode P f t₁ t₂ := by
  rfl

/-! ### Aperiodic Auto-Correlation, Cross-Correlation, and ZCCZ Proofs -/

private lemma zmod_two_neg (a : ZMod 2) : -a = a := by
  fin_cases a <;> rfl

private lemma zmod_two_sub (a b : ZMod 2) : a - b = a + b := by
  rw [sub_eq_add_neg, zmod_two_neg]

private lemma zmod_two_sub_eq_one_of_ne {a b : ZMod 2} (h : a ≠ b) : a - b = 1 := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl

private lemma halfScale_sub {q : ℕ} (hq : Even q) (a b : ZMod 2) :
    halfScale q (a - b) = halfScale q a - halfScale q b := by
  rw [zmod_two_sub, sub_eq_add_neg, halfScale_add hq, halfScale_neg hq]

private lemma phaseRoot_halfScale_one {q : ℕ} (hq : Even q) (hq2 : 2 ≤ q) :
    phaseRoot q (halfScale q 1) = -1 := by
  rw [phaseRoot_halfScale hq hq2 1, ZMod.val_one, pow_one]

private lemma neg_one_pow_add_zmod_two (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rw [← phaseRoot_two, ← phaseRoot_two, ← phaseRoot_two,
    InformationTheory.GolayComplementary.phaseRoot_add]

private lemma neg_one_pow_sum_zmod_two {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℂ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : ℂ) ^ (f i).val := by
  refine Finset.cons_induction (by simp) ?_ s
  intro a s _ ih
  rw [Finset.sum_cons, Finset.prod_cons, neg_one_pow_add_zmod_two, ih]

private lemma sum_neg_one_pow_mul_zmod_two (δ : ZMod 2) :
    (∑ b : ZMod 2, (-1 : ℂ) ^ (b * δ).val) = if δ = 0 then 2 else 0 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  fin_cases δ
  · change (∑ b : ZMod 2, (-1 : ℂ) ^ (b * 0).val) = if (0 : ZMod 2) = 0 then 2 else 0
    rw [huniv, Finset.sum_pair (by decide)]
    simp only [mul_zero, ZMod.val_zero, pow_zero, ↓reduceIte]
    norm_num
  · change (∑ b : ZMod 2, (-1 : ℂ) ^ (b * 1).val) = if (1 : ZMod 2) = 0 then 2 else 0
    rw [huniv, Finset.sum_pair (by decide)]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rw [ite_eq_right h10]
    simp [ZMod.val_one]

private lemma sum_neg_one_pow_dotProduct {n : ℕ} (Δ : Fin n → ZMod 2) :
    (∑ d : Fin n → ZMod 2, (-1 : ℂ) ^ (∑ γ : Fin n, d γ * Δ γ).val) =
      if Δ = 0 then (2 ^ n : ℂ) else 0 := by
  simp only [neg_one_pow_sum_zmod_two]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : ZMod 2) ↦ (-1 : ℂ) ^ (b * Δ i).val)]
  simp only [sum_neg_one_pow_mul_zmod_two]
  split_ifs with hΔ
  · subst hΔ; simp
  · obtain ⟨γ, hγ⟩ : ∃ γ : Fin n, Δ γ ≠ 0 := by
      by_contra hall; push Not at hall; exact hΔ (funext hall)
    refine Finset.prod_eq_zero (Finset.mem_univ γ) ?_
    exact ite_eq_right hγ

private lemma ofPAryDigits_eq_iff {m : ℕ} (y x : Fin m → ZMod 2) :
    ofPAryDigits 2 y = ofPAryDigits 2 x ↔ y = x := by
  constructor
  · intro h
    have hfin : (bitVecEquiv m).symm y = (bitVecEquiv m).symm x := Fin.ext h
    exact (bitVecEquiv m).symm.injective hfin
  · intro h; rw [h]

private def bPart {m k s : ℕ} (P : PathVariablePartition m k s) (t₂ t₂' : Fin (2 ^ (k + 1)))
    (x y : Fin m → ZMod 2) : ZMod 2 :=
  (∑ β : Fin k,
    (pAryDigits 2 (k + 1) t₂.val ⟨β.val, by omega⟩ * x (P.jVar β) -
      pAryDigits 2 (k + 1) t₂'.val ⟨β.val, by omega⟩ * y (P.jVar β))) +
    (pAryDigits 2 (k + 1) t₂.val ⟨k, by omega⟩ * x P.γ₂ -
      pAryDigits 2 (k + 1) t₂'.val ⟨k, by omega⟩ * y P.γ₂)

private def deltaVec {m k s : ℕ} (P : PathVariablePartition m k s) (t₁ t₁' : Fin (2 ^ s))
    (x y : Fin m → ZMod 2) (γ : Fin (k + 1)) : ZMod 2 :=
  if h : γ.val < k then
    (x (P.jVar ⟨γ.val, h⟩) - y (P.jVar ⟨γ.val, h⟩)) +
      if h2 : k - s ≤ γ.val then
        pAryDigits 2 s t₁.val ⟨γ.val - (k - s), by omega⟩ -
          pAryDigits 2 s t₁'.val ⟨γ.val - (k - s), by omega⟩
      else 0
  else
    x P.γ₁ - y P.γ₁

private lemma sum_pAryDigits_mul_deltaVec {m k s : ℕ} (P : PathVariablePartition m k s)
    (t₁ t₁' : Fin (2 ^ s)) (ν : Fin (2 ^ (k + 1))) (x y : Fin m → ZMod 2) :
    (∑ γ : Fin (k + 1), pAryDigits 2 (k + 1) ν.val γ * deltaVec P t₁ t₁' x y γ) =
      ((∑ β : Fin k, pAryDigits 2 (k + 1) ν.val ⟨β.val, by omega⟩ * x (P.jVar β)) +
        pAryDigits 2 (k + 1) ν.val ⟨k, by omega⟩ * x P.γ₁ +
        (∑ α : Fin s, pAryDigits 2 (k + 1) ν.val ⟨k - s + α.val, by have := P.hs; omega⟩ *
          pAryDigits 2 s t₁.val α)) -
      ((∑ β : Fin k, pAryDigits 2 (k + 1) ν.val ⟨β.val, by omega⟩ * y (P.jVar β)) +
        pAryDigits 2 (k + 1) ν.val ⟨k, by omega⟩ * y P.γ₁ +
        (∑ α : Fin s, pAryDigits 2 (k + 1) ν.val ⟨k - s + α.val, by have := P.hs; omega⟩ *
          pAryDigits 2 s t₁'.val α)) := by
  rw [Fin.sum_univ_castSucc]
  have hlast : deltaVec P t₁ t₁' x y (Fin.last k) = x P.γ₁ - y P.γ₁ := by simp [deltaVec]
  have hinit :
      (∑ β : Fin k, pAryDigits 2 (k + 1) ν.val β.castSucc * deltaVec P t₁ t₁' x y β.castSucc) =
        (∑ β : Fin k,
          pAryDigits 2 (k + 1) ν.val ⟨β.val, by omega⟩ * (x (P.jVar β) - y (P.jVar β))) +
          ∑ β : Fin k,
            if h2 : k - s ≤ β.val then
              pAryDigits 2 (k + 1) ν.val ⟨β.val, by omega⟩ *
                (pAryDigits 2 s t₁.val ⟨β.val - (k - s), by omega⟩ -
                  pAryDigits 2 s t₁'.val ⟨β.val - (k - s), by omega⟩)
            else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    change pAryDigits 2 (k + 1) ν.val ⟨β.val, by omega⟩ *
        (if h : β.val < k then
          (x (P.jVar ⟨β.val, h⟩) - y (P.jVar ⟨β.val, h⟩)) +
            if h2 : k - s ≤ β.val then
              pAryDigits 2 s t₁.val ⟨β.val - (k - s), by omega⟩ -
                pAryDigits 2 s t₁'.val ⟨β.val - (k - s), by omega⟩
            else 0
        else x P.γ₁ - y P.γ₁) = _
    rw [dite_eq_left β.isLt, mul_add]
    congr 1; split_ifs <;> ring
  have htail :
      (∑ β : Fin k,
        if h2 : k - s ≤ β.val then
          pAryDigits 2 (k + 1) ν.val ⟨β.val, by omega⟩ *
            (pAryDigits 2 s t₁.val ⟨β.val - (k - s), by omega⟩ -
              pAryDigits 2 s t₁'.val ⟨β.val - (k - s), by omega⟩)
        else 0) =
      ∑ α : Fin s,
        pAryDigits 2 (k + 1) ν.val ⟨k - s + α.val, by have := P.hs; omega⟩ *
          (pAryDigits 2 s t₁.val α - pAryDigits 2 s t₁'.val α) := by
    let g : Fin k → ZMod 2 := fun β ↦
      if h2 : k - s ≤ β.val then
        pAryDigits 2 (k + 1) ν.val ⟨β.val, by omega⟩ *
          (pAryDigits 2 s t₁.val ⟨β.val - (k - s), by omega⟩ -
            pAryDigits 2 s t₁'.val ⟨β.val - (k - s), by omega⟩)
      else 0
    change (∑ β : Fin k, g β) = _
    have hfilter : (∑ β : Fin k, g β) =
        ∑ β ∈ Finset.univ.filter (fun β : Fin k ↦ k - s ≤ β.val), g β := by
      symm
      refine Finset.sum_filter_of_ne fun β _ hne ↦ ?_
      dsimp only [g] at hne
      split_ifs at hne with h2 <;> [exact h2; exact absurd rfl hne]
    rw [hfilter]
    symm
    refine Finset.sum_bij
      (fun (α : Fin s) _ ↦ (⟨k - s + α.val, by have := P.hs; omega⟩ : Fin k))
      (fun α _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun α₁ _ α₂ _ h ↦ by
        have hval : k - s + α₁.val = k - s + α₂.val := congrArg Fin.val h
        exact Fin.ext (by omega))
      (fun β hβ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
        exact ⟨⟨β.val - (k - s), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      fun α _ ↦ ?_
    dsimp only [g]
    have hle : k - s ≤ k - s + α.val := by omega
    rw [dite_eq_left hle]
    have hidx : (⟨k - s + α.val - (k - s), by omega⟩ : Fin s) = α := by ext; dsimp; omega
    rw [hidx]
  rw [hlast, hinit, htail]
  have hlast_idx : (Fin.last k : Fin (k + 1)) = ⟨k, by omega⟩ := rfl
  rw [hlast_idx]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

private lemma multipleCCCGBF_sub_multipleCCCGBF {m k s q : ℕ} (P : PathVariablePartition m k s)
    (f : GBF m q) (hq : Even q) (t₁ t₁' : Fin (2 ^ s)) (t₂ t₂' : Fin (2 ^ (k + 1)))
    (ν : Fin (2 ^ (k + 1))) (x y : Fin m → ZMod 2) :
    multipleCCCGBF P f t₁ t₂ ν x - multipleCCCGBF P f t₁' t₂' ν y =
      ((f x - f y) + halfScale q (bPart P t₂ t₂' x y)) +
        halfScale q
          (∑ γ : Fin (k + 1), pAryDigits 2 (k + 1) ν.val γ * deltaVec P t₁ t₁' x y γ) := by
  simp only [multipleCCCGBF_apply]
  have hring : ∀ a b c d : ZMod q, (a + b) - (c + d) = (a - c) + (b - d) :=
    fun _ _ _ _ ↦ by ring
  rw [hring, ← halfScale_sub hq, add_assoc (f x - f y), ← halfScale_add hq]
  congr 2
  rw [sum_pAryDigits_mul_deltaVec, bPart, Finset.sum_sub_distrib]
  ring

private noncomputable def pairTerm {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (t₁ t₁' : Fin (2 ^ s)) (t₂ t₂' : Fin (2 ^ (k + 1))) (x y : Fin m → ZMod 2) : ℂ :=
  ∑ ν : Fin (2 ^ (k + 1)),
    phaseRoot q (multipleCCCGBF P f t₁ t₂ ν x - multipleCCCGBF P f t₁' t₂' ν y)

private lemma pairTerm_eq {m k s q : ℕ} (P : PathVariablePartition m k s) (f : GBF m q)
    (hq : Even q) (hq2 : 2 ≤ q) (t₁ t₁' : Fin (2 ^ s)) (t₂ t₂' : Fin (2 ^ (k + 1)))
    (x y : Fin m → ZMod 2) :
    pairTerm P f t₁ t₁' t₂ t₂' x y =
      if deltaVec P t₁ t₁' x y = 0 then
        (2 ^ (k + 1) : ℂ) *
          phaseRoot q ((f x - f y) + halfScale q (bPart P t₂ t₂' x y))
      else 0 := by
  have : NeZero q := ⟨by omega⟩
  rw [pairTerm]
  simp only [multipleCCCGBF_sub_multipleCCCGBF P f hq,
    InformationTheory.GolayComplementary.phaseRoot_add,
    phaseRoot_halfScale hq hq2, ← Finset.mul_sum]
  rw [← Equiv.sum_comp (bitVecEquiv (k + 1)).symm]
  have hdig : ∀ d : Fin (k + 1) → ZMod 2,
      pAryDigits 2 (k + 1) ((bitVecEquiv (k + 1)).symm d).val = d := fun d ↦ by
    rw [bitVecEquiv_symm_val]
    exact InformationTheory.GolayComplementary.pAryDigits_ofPAryDigits (by decide) d
  simp only [hdig, sum_neg_one_pow_dotProduct]
  split_ifs <;> ring

private lemma aperiodicCrossCorrSum_multipleCCCCode_eq_sum_pairTerm
    {m k s q : ℕ} [NeZero q] (P : PathVariablePartition m k s) (f : GBF m q)
    (t₁ t₁' : Fin (2 ^ s)) (t₂ t₂' : Fin (2 ^ (k + 1))) (u : ℤ) :
    Matrix.aperiodicCrossCorrSum (multipleCCCCode P f t₁ t₂) (multipleCCCCode P f t₁' t₂') u =
      ∑ p : (Fin m → ZMod 2) × (Fin m → ZMod 2),
        if (ofPAryDigits 2 p.2 : ℤ) - (ofPAryDigits 2 p.1 : ℤ) = u then
          pairTerm P f t₁ t₁' t₂ t₂' p.1 p.2
        else 0 := by
  rw [aperiodicCrossCorrSum_eq_sum]
  simp only [InformationTheory.GolayComplementary.aperiodicCrossCorr_eq_sum_ite,
    multipleCCCCode_apply, multipleCCCRowSeq_apply,
    InformationTheory.GolayComplementary.phaseRoot_mul_star]
  rw [Finset.sum_comm]
  have h1 :
      (∑ i : Fin (2 ^ m), ∑ ν : Fin (2 ^ (k + 1)), ∑ j : Fin (2 ^ m),
        if (j.val : ℤ) - (i.val : ℤ) = u then
          phaseRoot q
            (multipleCCCGBF P f t₁ t₂ ν (pAryDigits 2 m i.val) -
              multipleCCCGBF P f t₁' t₂' ν (pAryDigits 2 m j.val))
        else 0) =
      ∑ i : Fin (2 ^ m), ∑ j : Fin (2 ^ m),
        if (j.val : ℤ) - (i.val : ℤ) = u then
          pairTerm P f t₁ t₁' t₂ t₂' (pAryDigits 2 m i.val) (pAryDigits 2 m j.val)
        else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> [rfl; simp]
  rw [h1, ← Equiv.sum_comp (bitVecEquiv m).symm]
  have hdig : ∀ x : Fin m → ZMod 2,
      pAryDigits 2 m ((bitVecEquiv m).symm x).val = x := fun x ↦ by
    rw [bitVecEquiv_symm_val]
    exact InformationTheory.GolayComplementary.pAryDigits_ofPAryDigits (by decide) x
  have h2 : ∀ x : Fin m → ZMod 2,
      (∑ j : Fin (2 ^ m),
        if (j.val : ℤ) - (((bitVecEquiv m).symm x).val : ℤ) = u then
          pairTerm P f t₁ t₁' t₂ t₂'
            (pAryDigits 2 m ((bitVecEquiv m).symm x).val) (pAryDigits 2 m j.val)
        else 0) =
      ∑ y : Fin m → ZMod 2,
        if (ofPAryDigits 2 y : ℤ) - (ofPAryDigits 2 x : ℤ) = u then
          pairTerm P f t₁ t₁' t₂ t₂' x y
        else 0 := fun x ↦ by
    rw [← Equiv.sum_comp (bitVecEquiv m).symm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hdig, hdig, bitVecEquiv_symm_val, bitVecEquiv_symm_val]
  simp only [h2]
  symm
  exact Fintype.sum_prod_type _

/-! ### Consequences of `deltaVec = 0` -/

private lemma eq_on_restrictJ_of_deltaVec_eq_zero {m k s : ℕ} (P : PathVariablePartition m k s)
    {t₁ t₁' : Fin (2 ^ s)} {x y : Fin m → ZMod 2} (hΔ : deltaVec P t₁ t₁' x y = 0)
    (β : Fin (k - s)) :
    x (P.restrictJ β) = y (P.restrictJ β) := by
  have h := congrFun hΔ ⟨β.val, by have := P.hs; omega⟩
  change deltaVec P t₁ t₁' x y ⟨β.val, by have := P.hs; omega⟩ = 0 at h
  simp only [deltaVec] at h
  have hlt : β.val < k := by have := P.hs; omega
  have hnot : ¬ (k - s ≤ β.val) := by omega
  rw [dite_eq_left hlt, dite_eq_right hnot, add_zero, sub_eq_zero] at h
  rw [P.restrictJ_apply]
  exact h

private lemma restrictJs_sub_eq_of_deltaVec_eq_zero {m k s : ℕ} (P : PathVariablePartition m k s)
    {t₁ t₁' : Fin (2 ^ s)} {x y : Fin m → ZMod 2} (hΔ : deltaVec P t₁ t₁' x y = 0)
    (α : Fin s) :
    (x (P.restrictJs α) - y (P.restrictJs α)) +
      (pAryDigits 2 s t₁.val α - pAryDigits 2 s t₁'.val α) = 0 := by
  have h := congrFun hΔ ⟨k - s + α.val, by have := P.hs; omega⟩
  change deltaVec P t₁ t₁' x y ⟨k - s + α.val, by have := P.hs; omega⟩ = 0 at h
  simp only [deltaVec] at h
  have hlt : k - s + α.val < k := by have := P.hs; omega
  have hle : k - s ≤ k - s + α.val := by omega
  rw [dite_eq_left hlt, dite_eq_left hle] at h
  have hidx : (⟨k - s + α.val - (k - s), by omega⟩ : Fin s) = α := by ext; dsimp; omega
  rw [hidx] at h
  rw [P.restrictJs_apply]
  exact h

private lemma eq_on_restrictJs_of_deltaVec_eq_zero_same {m k s : ℕ}
    (P : PathVariablePartition m k s) {t₁ : Fin (2 ^ s)} {x y : Fin m → ZMod 2}
    (hΔ : deltaVec P t₁ t₁ x y = 0) (α : Fin s) :
    x (P.restrictJs α) = y (P.restrictJs α) := by
  have h := restrictJs_sub_eq_of_deltaVec_eq_zero P hΔ α
  rw [sub_self, add_zero, sub_eq_zero] at h
  exact h

private lemma eq_at_γ₁_of_deltaVec_eq_zero {m k s : ℕ} (P : PathVariablePartition m k s)
    {t₁ t₁' : Fin (2 ^ s)} {x y : Fin m → ZMod 2} (hΔ : deltaVec P t₁ t₁' x y = 0) :
    x P.γ₁ = y P.γ₁ := by
  have h := congrFun hΔ ⟨k, by omega⟩
  change deltaVec P t₁ t₁' x y ⟨k, by omega⟩ = 0 at h
  simp only [deltaVec, lt_irrefl, ↓reduceDIte, sub_eq_zero] at h
  exact h

private lemma t₁_eq_of_deltaVec_self_eq_zero {m k s : ℕ} (P : PathVariablePartition m k s)
    {t₁ t₁' : Fin (2 ^ s)} {x : Fin m → ZMod 2} (hΔ : deltaVec P t₁ t₁' x x = 0) :
    t₁ = t₁' := by
  apply (bitVecEquiv s).injective
  ext α
  have h := restrictJs_sub_eq_of_deltaVec_eq_zero P hΔ α
  rw [sub_self, zero_add, sub_eq_zero] at h
  exact h

private lemma two_pow_sub_dvd_ofPAryDigits_sub_of_eq_lt {m s : ℕ} {x y : Fin m → ZMod 2}
    (hxy : ∀ v : Fin m, v.val < m - s → x v = y v) :
    ((2 ^ (m - s) : ℕ) : ℤ) ∣ ((ofPAryDigits 2 y : ℤ) - (ofPAryDigits 2 x : ℤ)) := by
  simp only [InformationTheory.GolayComplementary.ofPAryDigits_apply, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun v _ ↦ ?_
  by_cases hv : v.val < m - s
  · rw [hxy v hv, sub_self]; exact dvd_zero _
  · push Not at hv
    have hsplit : v.val = (m - s) + (v.val - (m - s)) := by omega
    have hterm :
        ((y v).val : ℤ) * (2 : ℤ) ^ v.val - ((x v).val : ℤ) * (2 : ℤ) ^ v.val =
          (2 : ℤ) ^ (m - s) *
            ((((y v).val : ℤ) - ((x v).val : ℤ)) * (2 : ℤ) ^ (v.val - (m - s))) := by
      conv_lhs => rw [hsplit, pow_add]
      ring
    rw [hterm]
    exact dvd_mul_right _ _

/-! ### Case B Path-Neighbor Involution -/

@[simp]
private lemma flipBit_sub_flipBit {m : ℕ} (r : Fin m) (x y : Fin m → ZMod 2) (v : Fin m) :
    flipBit r x v - flipBit r y v = x v - y v := by
  by_cases h : v = r
  · subst h; simp only [flipBit_apply_self]; ring
  · simp only [flipBit_apply_ne r _ h]

private lemma flipBit_eq_flipBit_iff {m : ℕ} (r : Fin m) (x y : Fin m → ZMod 2) (v : Fin m) :
    flipBit r x v = flipBit r y v ↔ x v = y v := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := x v), flipBit_sub_flipBit]

private lemma flipBit_ne_flipBit_iff {m : ℕ} (r : Fin m) (x y : Fin m → ZMod 2) (v : Fin m) :
    flipBit r x v ≠ flipBit r y v ↔ x v ≠ y v :=
  not_congr (flipBit_eq_flipBit_iff r x y v)

private lemma flipBit_val_sub_flipBit_val {m q : ℕ} (r : Fin m) {x y : Fin m → ZMod 2}
    (hxy : x r = y r) (v : Fin m) :
    ((flipBit r x v).val : ZMod q) - ((flipBit r y v).val : ZMod q) =
      ((x v).val : ZMod q) - ((y v).val : ZMod q) := by
  by_cases h : v = r
  · subst h; simp only [flipBit_apply_self, hxy, sub_self]
  · simp only [flipBit_apply_ne r _ h]

@[simp]
private lemma deltaVec_flipBit {m k s : ℕ} (P : PathVariablePartition m k s)
    (t₁ t₁' : Fin (2 ^ s)) (r : Fin m) (x y : Fin m → ZMod 2) :
    deltaVec P t₁ t₁' (flipBit r x) (flipBit r y) = deltaVec P t₁ t₁' x y := by
  ext γ; simp only [deltaVec, flipBit_sub_flipBit]

private def diffFinset {m k s : ℕ} (P : PathVariablePartition m k s)
    (x y : Fin m → ZMod 2) : Finset (Fin (m - k)) :=
  Finset.univ.filter
    (fun α : Fin (m - k) ↦ x (P.iVar (P.activePathPerm α)) ≠ y (P.iVar (P.activePathPerm α)))

@[simp]
private lemma diffFinset_flipBit {m k s : ℕ} (P : PathVariablePartition m k s)
    (r : Fin m) (x y : Fin m → ZMod 2) :
    diffFinset P (flipBit r x) (flipBit r y) = diffFinset P x y := by
  ext α
  simp only [diffFinset, Finset.mem_filter, Finset.mem_univ, true_and, flipBit_ne_flipBit_iff]

private def caseBFlip {m k s : ℕ} (P : PathVariablePartition m k s)
    (p : (Fin m → ZMod 2) × (Fin m → ZMod 2)) :
    (Fin m → ZMod 2) × (Fin m → ZMod 2) :=
  if h : p.1 P.γ₁ = p.2 P.γ₁ ∧ (diffFinset P p.1 p.2).Nonempty then
    let αStar := (diffFinset P p.1 p.2).min' h.2
    let r := P.iVar (P.activePathPerm ⟨αStar.val - 1, by have := αStar.isLt; omega⟩)
    (flipBit r p.1, flipBit r p.2)
  else
    p

private lemma caseBFlip_involutive {m k s : ℕ} (P : PathVariablePartition m k s) :
    Function.Involutive (caseBFlip P) := by
  rintro ⟨x, y⟩
  dsimp [caseBFlip]
  split_ifs with h h2
  · simp only [diffFinset_flipBit, flipBit_self]
  · exfalso
    apply h2
    rw [flipBit_eq_flipBit_iff, diffFinset_flipBit]
    exact h
  · rfl

private lemma min'_diffFinset_pos {m k s : ℕ} (P : PathVariablePartition m k s)
    {x y : Fin m → ZMod 2} (hγ₁ : x P.γ₁ = y P.γ₁) (hne : (diffFinset P x y).Nonempty) :
    0 < ((diffFinset P x y).min' hne).val := by
  set αStar := (diffFinset P x y).min' hne
  have hmem : αStar ∈ diffFinset P x y := Finset.min'_mem _ hne
  simp only [diffFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  by_contra h0
  have hzero : αStar = ⟨0, by have := P.hk; omega⟩ := Fin.ext (by dsimp; omega)
  rw [hzero, P.iVar_activePathPerm_zero] at hmem
  exact hmem hγ₁

private lemma eq_at_pred_min'_diffFinset {m k s : ℕ} (P : PathVariablePartition m k s)
    {x y : Fin m → ZMod 2} (hγ₁ : x P.γ₁ = y P.γ₁) (hne : (diffFinset P x y).Nonempty) :
    let αStar := (diffFinset P x y).min' hne
    x (P.iVar (P.activePathPerm ⟨αStar.val - 1, by have := αStar.isLt; omega⟩)) =
      y (P.iVar (P.activePathPerm ⟨αStar.val - 1, by have := αStar.isLt; omega⟩)) := by
  set αStar := (diffFinset P x y).min' hne
  have hpos : 0 < αStar.val := min'_diffFinset_pos P hγ₁ hne
  let αPrev : Fin (m - k) := ⟨αStar.val - 1, by have := αStar.isLt; omega⟩
  have hlt : αPrev < αStar := by change αStar.val - 1 < αStar.val; omega
  have hnotMem : αPrev ∉ diffFinset P x y := fun hmem ↦
    not_lt_of_ge (Finset.min'_le _ _ hmem) hlt
  simp only [diffFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotMem
  exact hnotMem

private lemma ofPAryDigits_caseBFlip_sub {m k s : ℕ} (P : PathVariablePartition m k s)
    (p : (Fin m → ZMod 2) × (Fin m → ZMod 2)) :
    (ofPAryDigits 2 (caseBFlip P p).2 : ℤ) - (ofPAryDigits 2 (caseBFlip P p).1 : ℤ) =
      (ofPAryDigits 2 p.2 : ℤ) - (ofPAryDigits 2 p.1 : ℤ) := by
  rcases p with ⟨x, y⟩
  dsimp [caseBFlip]
  split_ifs with h
  · exact ofPAryDigits_flipBit_sub_ofPAryDigits_flipBit _ (eq_at_pred_min'_diffFinset P h.1 h.2)
  · rfl

private lemma bPart_flipBit_pred_min' {m k s : ℕ} (P : PathVariablePartition m k s)
    (t₂ t₂' : Fin (2 ^ (k + 1))) {x y : Fin m → ZMod 2}
    (hγ₁ : x P.γ₁ = y P.γ₁) (hne : (diffFinset P x y).Nonempty) :
    let αStar := (diffFinset P x y).min' hne
    let r := P.iVar (P.activePathPerm ⟨αStar.val - 1, by have := αStar.isLt; omega⟩)
    bPart P t₂ t₂' (flipBit r x) (flipBit r y) = bPart P t₂ t₂' x y := by
  dsimp only
  set αStar := (diffFinset P x y).min' hne
  have hpos : 0 < αStar.val := min'_diffFinset_pos P hγ₁ hne
  set r := P.iVar (P.activePathPerm ⟨αStar.val - 1, by have := αStar.isLt; omega⟩)
  dsimp [bPart]
  have hj : ∀ β : Fin k, P.jVar β ≠ r := fun β ↦ (P.disjoint_ij _ β).symm
  have hγ₂ : P.γ₂ ≠ r := by
    rw [← P.iVar_activePathPerm_last]
    intro heq
    have h2 : m - k - 1 = αStar.val - 1 :=
      congrArg Fin.val (P.activePathPerm.injective (P.iVar.injective heq))
    have := αStar.isLt; omega
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun β _ ↦ ?_) ?_
  · rw [flipBit_apply_ne r _ (hj β), flipBit_apply_ne r _ (hj β)]
  · rw [flipBit_apply_ne r _ hγ₂, flipBit_apply_ne r _ hγ₂]

private lemma pathQuadraticTerm_flipBit_pred_min'_sub {m k s q : ℕ}
    (P : PathVariablePartition m k s) (hq : Even q) {x y : Fin m → ZMod 2}
    (hγ₁ : x P.γ₁ = y P.γ₁) (hne : (diffFinset P x y).Nonempty) :
    let αStar := (diffFinset P x y).min' hne
    let r := P.iVar (P.activePathPerm ⟨αStar.val - 1, by have := αStar.isLt; omega⟩)
    pathQuadraticTerm P q (flipBit r x) - pathQuadraticTerm P q (flipBit r y) =
      (pathQuadraticTerm P q x - pathQuadraticTerm P q y) + halfScale q 1 := by
  dsimp only
  set αStar := (diffFinset P x y).min' hne
  have hpos : 0 < αStar.val := min'_diffFinset_pos P hγ₁ hne
  let w : Fin (m - k) → Fin m := fun α ↦ P.iVar (P.activePathPerm α)
  have hw_inj : Function.Injective w := P.iVar.injective.comp P.activePathPerm.injective
  let αPrev : Fin (m - k) := ⟨αStar.val - 1, by have := αStar.isLt; omega⟩
  set r := w αPrev
  simp only [pathQuadraticTerm_eq_sum_activePathPerm, ← Finset.sum_sub_distrib, ← halfScale_sub hq]
  change (∑ β : Fin (m - k - 1),
      halfScale q
        (flipBit r x (w ⟨β.val, by have := P.hk; omega⟩) *
          flipBit r x (w ⟨β.val + 1, by have := P.hk; omega⟩) -
        flipBit r y (w ⟨β.val, by have := P.hk; omega⟩) *
          flipBit r y (w ⟨β.val + 1, by have := P.hk; omega⟩))) =
    (∑ β : Fin (m - k - 1),
      halfScale q
        (x (w ⟨β.val, by have := P.hk; omega⟩) * x (w ⟨β.val + 1, by have := P.hk; omega⟩) -
          y (w ⟨β.val, by have := P.hk; omega⟩) * y (w ⟨β.val + 1, by have := P.hk; omega⟩))) +
      halfScale q 1
  let β₀ : Fin (m - k - 1) := ⟨αStar.val - 1, by have := αStar.isLt; omega⟩
  have hβ₀_lt : β₀.val < m - k - 1 := β₀.isLt
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ β₀),
    ← Finset.add_sum_erase _
      (fun β : Fin (m - k - 1) ↦
        halfScale q
          (x (w ⟨β.val, by have := P.hk; omega⟩) * x (w ⟨β.val + 1, by have := P.hk; omega⟩) -
            y (w ⟨β.val, by have := P.hk; omega⟩) * y (w ⟨β.val + 1, by have := P.hk; omega⟩)))
      (Finset.mem_univ β₀)]
  have hβ₀ :
      halfScale q
        (flipBit r x (w ⟨β₀.val, by omega⟩) *
          flipBit r x (w ⟨β₀.val + 1, by omega⟩) -
        flipBit r y (w ⟨β₀.val, by omega⟩) *
          flipBit r y (w ⟨β₀.val + 1, by omega⟩)) =
      halfScale q
        (x (w ⟨β₀.val, by omega⟩) * x (w ⟨β₀.val + 1, by omega⟩) -
          y (w ⟨β₀.val, by omega⟩) * y (w ⟨β₀.val + 1, by omega⟩)) +
        halfScale q 1 := by
    have hleft : (⟨β₀.val, by omega⟩ : Fin (m - k)) = αPrev := rfl
    have hright : (⟨β₀.val + 1, by omega⟩ : Fin (m - k)) = αStar := by
      ext; dsimp [β₀]; omega
    have hne_right : w αStar ≠ r := fun heq ↦ by
      have h1 : αStar.val = αStar.val - 1 := congrArg Fin.val (hw_inj heq)
      omega
    rw [hleft, hright]
    change halfScale q
        (flipBit r x r * flipBit r x (w αStar) - flipBit r y r * flipBit r y (w αStar)) =
      halfScale q (x r * x (w αStar) - y r * y (w αStar)) + halfScale q 1
    rw [flipBit_apply_self, flipBit_apply_self, flipBit_apply_ne r _ hne_right,
      flipBit_apply_ne r _ hne_right]
    have hring :
        (x r + 1) * x (w αStar) - (y r + 1) * y (w αStar) =
          (x r * x (w αStar) - y r * y (w αStar)) + (x (w αStar) - y (w αStar)) := by
      ring
    have hmem : αStar ∈ diffFinset P x y := Finset.min'_mem _ hne
    simp only [diffFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [hring, zmod_two_sub_eq_one_of_ne hmem, halfScale_add hq]
  have hrest :
      (∑ β ∈ Finset.univ.erase β₀,
        halfScale q
          (flipBit r x (w ⟨β.val, by have := P.hk; omega⟩) *
            flipBit r x (w ⟨β.val + 1, by have := P.hk; omega⟩) -
          flipBit r y (w ⟨β.val, by have := P.hk; omega⟩) *
            flipBit r y (w ⟨β.val + 1, by have := P.hk; omega⟩))) =
      ∑ β ∈ Finset.univ.erase β₀,
        halfScale q
          (x (w ⟨β.val, by have := P.hk; omega⟩) * x (w ⟨β.val + 1, by have := P.hk; omega⟩) -
            y (w ⟨β.val, by have := P.hk; omega⟩) * y (w ⟨β.val + 1, by have := P.hk; omega⟩)) := by
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hne₀ : β ≠ β₀ := Finset.ne_of_mem_erase hβ
    have hne_val : β.val ≠ αStar.val - 1 := fun hval ↦ hne₀ (Fin.ext hval)
    have hne_left : w ⟨β.val, by have := P.hk; omega⟩ ≠ r := fun heq ↦
      hne_val (congrArg Fin.val (hw_inj heq))
    rw [flipBit_apply_ne r _ hne_left, flipBit_apply_ne r _ hne_left]
    by_cases hright_eq : β.val + 1 = αStar.val - 1
    · have hright_idx : (⟨β.val + 1, by have := P.hk; omega⟩ : Fin (m - k)) = αPrev :=
        Fin.ext hright_eq
      rw [hright_idx]
      change halfScale q
          (x (w ⟨β.val, _⟩) * flipBit r x r - y (w ⟨β.val, _⟩) * flipBit r y r) =
        halfScale q (x (w ⟨β.val, _⟩) * x r - y (w ⟨β.val, _⟩) * y r)
      rw [flipBit_apply_self, flipBit_apply_self]
      have hlt : (⟨β.val, by have := P.hk; omega⟩ : Fin (m - k)) < αStar := by
        change β.val < αStar.val; omega
      have hnotMem : (⟨β.val, by have := P.hk; omega⟩ : Fin (m - k)) ∉ diffFinset P x y :=
        fun hmem ↦ not_lt_of_ge (Finset.min'_le _ _ hmem) hlt
      simp only [diffFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotMem
      have hEq : x (w ⟨β.val, by have := P.hk; omega⟩) = y (w ⟨β.val, by have := P.hk; omega⟩) :=
        hnotMem
      congr 1; rw [hEq]; ring
    · have hne_right : w ⟨β.val + 1, by have := P.hk; omega⟩ ≠ r := fun heq ↦
        hright_eq (congrArg Fin.val (hw_inj heq))
      rw [flipBit_apply_ne r _ hne_right, flipBit_apply_ne r _ hne_right]
  rw [hβ₀, hrest]
  ring

private lemma gbf_flipBit_pred_min'_sub {m k s q : ℕ} (P : PathVariablePartition m k s)
    {f : GBF m q} (hf : IsRestrictedPathGBF P f) (hq : Even q) {x y : Fin m → ZMod 2}
    (hJ : ∀ β : Fin (k - s), x (P.restrictJ β) = y (P.restrictJ β))
    (hγ₁ : x P.γ₁ = y P.γ₁) (hne : (diffFinset P x y).Nonempty) :
    let αStar := (diffFinset P x y).min' hne
    let r := P.iVar (P.activePathPerm ⟨αStar.val - 1, by have := αStar.isLt; omega⟩)
    f (flipBit r x) - f (flipBit r y) = (f x - f y) + halfScale q 1 := by
  dsimp only
  rw [isRestrictedPathGBF_def] at hf
  rcases hf with ⟨u, v, v₀, hf_eq⟩
  set αStar := (diffFinset P x y).min' hne
  set r := P.iVar (P.activePathPerm ⟨αStar.val - 1, by have := αStar.isLt; omega⟩)
  have hxr : x r = y r := eq_at_pred_min'_diffFinset P hγ₁ hne
  let e : Fin (k - s) → ZMod 2 := fun β ↦ x (P.restrictJ β)
  have hey : (fun β ↦ y (P.restrictJ β)) = e := funext fun β ↦ (hJ β).symm
  have hex' : (fun β ↦ flipBit r x (P.restrictJ β)) = e := funext fun β ↦
    flipBit_apply_ne r x (by rw [P.restrictJ_apply]; exact (P.disjoint_ij _ _).symm)
  have hey' : (fun β ↦ flipBit r y (P.restrictJ β)) = e := funext fun β ↦
    (flipBit_apply_ne r y (by rw [P.restrictJ_apply]; exact (P.disjoint_ij _ _).symm)).trans
      (hJ β).symm
  have hfx := hf_eq x
  have hfy := hf_eq y
  have hfx' := hf_eq (flipBit r x)
  have hfy' := hf_eq (flipBit r y)
  dsimp only at hfx hfy hfx' hfy'
  rw [hey] at hfy; rw [hex'] at hfx'; rw [hey'] at hfy'
  have hlinI :
      (∑ β : Fin (m - k), u e β * ((flipBit r x (P.iVar β)).val : ZMod q)) -
        (∑ β : Fin (m - k), u e β * ((flipBit r y (P.iVar β)).val : ZMod q)) =
      (∑ β : Fin (m - k), u e β * ((x (P.iVar β)).val : ZMod q)) -
        (∑ β : Fin (m - k), u e β * ((y (P.iVar β)).val : ZMod q)) := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub, flipBit_val_sub_flipBit_val r hxr]
  have hlinJs :
      (∑ β : Fin s, v e β * ((flipBit r x (P.restrictJs β)).val : ZMod q)) -
        (∑ β : Fin s, v e β * ((flipBit r y (P.restrictJs β)).val : ZMod q)) =
      (∑ β : Fin s, v e β * ((x (P.restrictJs β)).val : ZMod q)) -
        (∑ β : Fin s, v e β * ((y (P.restrictJs β)).val : ZMod q)) := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub, flipBit_val_sub_flipBit_val r hxr]
  have hQ := pathQuadraticTerm_flipBit_pred_min'_sub (q := q) P hq hγ₁ hne
  dsimp only at hQ
  rw [hfx', hfy', hfx, hfy]
  linear_combination hQ + hlinI + hlinJs

private lemma pairTerm_caseBFlip_eq_neg_of_nonempty {m k s q : ℕ} (P : PathVariablePartition m k s)
    {f : GBF m q} (hf : IsRestrictedPathGBF P f) (hq : Even q) (hq2 : 2 ≤ q)
    (t₁ t₁' : Fin (2 ^ s)) (t₂ t₂' : Fin (2 ^ (k + 1))) {x y : Fin m → ZMod 2}
    (hΔ : deltaVec P t₁ t₁' x y = 0) (hne : (diffFinset P x y).Nonempty) :
    pairTerm P f t₁ t₁' t₂ t₂' (caseBFlip P (x, y)).1 (caseBFlip P (x, y)).2 =
      -pairTerm P f t₁ t₁' t₂ t₂' x y := by
  have : NeZero q := ⟨by omega⟩
  have hγ₁ : x P.γ₁ = y P.γ₁ := eq_at_γ₁_of_deltaVec_eq_zero P hΔ
  have hJ : ∀ β : Fin (k - s), x (P.restrictJ β) = y (P.restrictJ β) :=
    eq_on_restrictJ_of_deltaVec_eq_zero P hΔ
  have hcond : x P.γ₁ = y P.γ₁ ∧ (diffFinset P x y).Nonempty := ⟨hγ₁, hne⟩
  have hflip :
      caseBFlip P (x, y) =
        let αStar := (diffFinset P x y).min' hne
        let r := P.iVar (P.activePathPerm ⟨αStar.val - 1, by have := αStar.isLt; omega⟩)
        (flipBit r x, flipBit r y) := by
    dsimp [caseBFlip]; rw [dite_eq_left hcond]
  rw [hflip]
  dsimp only
  rw [pairTerm_eq P f hq hq2, pairTerm_eq P f hq hq2, deltaVec_flipBit, ite_eq_left hΔ,
    ite_eq_left hΔ]
  have hb := bPart_flipBit_pred_min' P t₂ t₂' hγ₁ hne
  have hf_sub := gbf_flipBit_pred_min'_sub P hf hq hJ hγ₁ hne
  dsimp only at hb hf_sub
  rw [hb, hf_sub]
  have hadd :
      (f x - f y + halfScale q 1) + halfScale q (bPart P t₂ t₂' x y) =
        (f x - f y + halfScale q (bPart P t₂ t₂' x y)) + halfScale q 1 := by
    ring
  rw [hadd, InformationTheory.GolayComplementary.phaseRoot_add, phaseRoot_halfScale_one hq hq2]
  ring

private lemma sum_eq_zero_of_involutive_neg {α : Type*} [Fintype α] (σ : α → α)
    (hσ : Function.Involutive σ) (F : α → ℂ) (hF : ∀ p, F (σ p) = -F p) :
    ∑ p : α, F p = 0 := by
  have hsum : ∑ p : α, F p = -(∑ p : α, F p) := by
    conv_lhs => rw [← Equiv.sum_comp hσ.toPerm]
    simp only [Function.Involutive.coe_toPerm, hF, Finset.sum_neg_distrib]
  linear_combination hsum / 2

private lemma eq_on_iVar_of_diffFinset_not_nonempty {m k s : ℕ} (P : PathVariablePartition m k s)
    {x y : Fin m → ZMod 2} (h : ¬ (diffFinset P x y).Nonempty) (α : Fin (m - k)) :
    x (P.iVar α) = y (P.iVar α) := by
  rw [Finset.not_nonempty_iff_eq_empty] at h
  let α' : Fin (m - k) := P.activePathPerm.symm α
  have hnotMem : α' ∉ diffFinset P x y := by rw [h]; exact Finset.notMem_empty α'
  simp only [diffFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_not, α',
    Equiv.apply_symm_apply] at hnotMem
  exact hnotMem

/-! ### Main Correlation Theorems for $S^{(t_1, t_2)}$ and $\mathbf{S}^{t_1}$ (Lemma 2) -/

/-- At shift $u = 0$, the aperiodic auto-correlation sum of any code $S^{(t_1, t_2)}$ equals
$2^m \cdot 2^{k+1}$. -/
theorem aperiodicCrossCorrSum_multipleCCCCode_zero_self {m k s q : ℕ}
    (P : PathVariablePartition m k s) (f : GBF m q) (hq : Even q) (hq2 : 2 ≤ q)
    (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) :
    Matrix.aperiodicCrossCorrSum (multipleCCCCode P f t₁ t₂) (multipleCCCCode P f t₁ t₂) 0 =
      (2 ^ m : ℂ) * (2 ^ (k + 1) : ℂ) := by
  have : NeZero q := ⟨by omega⟩
  rw [aperiodicCrossCorrSum_multipleCCCCode_eq_sum_pairTerm, Fintype.sum_prod_type]
  have hinner : ∀ x : Fin m → ZMod 2,
      (∑ y : Fin m → ZMod 2,
        if (ofPAryDigits 2 y : ℤ) - (ofPAryDigits 2 x : ℤ) = 0 then
          pairTerm P f t₁ t₁ t₂ t₂ x y
        else 0) = (2 ^ (k + 1) : ℂ) := fun x ↦ by
    have hcond : ∀ y : Fin m → ZMod 2,
        ((ofPAryDigits 2 y : ℤ) - (ofPAryDigits 2 x : ℤ) = 0) ↔ y = x := fun y ↦ by
      rw [sub_eq_zero, Int.ofNat_inj, ofPAryDigits_eq_iff]
    simp only [hcond, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [pairTerm_eq P f hq hq2]
    have hΔ0 : deltaVec P t₁ t₁ x x = 0 := by ext γ; dsimp [deltaVec]; split_ifs <;> ring
    have hb0 : bPart P t₂ t₂ x x = 0 := by dsimp [bPart]; simp [sub_self]
    rw [ite_eq_left hΔ0, sub_self, hb0, halfScale_zero, add_zero, phaseRoot_zero, mul_one]
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

private def bDeltaVec {m k s : ℕ} (P : PathVariablePartition m k s)
    (t₂ t₂' : Fin (2 ^ (k + 1))) (v : Fin m) : ZMod 2 :=
  (∑ β : Fin k,
    if P.jVar β = v then
      pAryDigits 2 (k + 1) t₂.val ⟨β.val, by omega⟩ -
        pAryDigits 2 (k + 1) t₂'.val ⟨β.val, by omega⟩
    else 0) +
  (if P.γ₂ = v then
    pAryDigits 2 (k + 1) t₂.val ⟨k, by omega⟩ - pAryDigits 2 (k + 1) t₂'.val ⟨k, by omega⟩
  else 0)

private lemma bPart_self_eq_sum_bDeltaVec {m k s : ℕ} (P : PathVariablePartition m k s)
    (t₂ t₂' : Fin (2 ^ (k + 1))) (x : Fin m → ZMod 2) :
    bPart P t₂ t₂' x x = ∑ v : Fin m, x v * bDeltaVec P t₂ t₂' v := by
  dsimp only [bPart, bDeltaVec]
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hite : ∀ v : Fin m,
        x v * (if P.jVar β = v then
          pAryDigits 2 (k + 1) t₂.val ⟨β.val, by omega⟩ -
            pAryDigits 2 (k + 1) t₂'.val ⟨β.val, by omega⟩
        else 0) =
        if v = P.jVar β then
          x (P.jVar β) *
            (pAryDigits 2 (k + 1) t₂.val ⟨β.val, by omega⟩ -
              pAryDigits 2 (k + 1) t₂'.val ⟨β.val, by omega⟩)
        else 0 := fun v ↦ by
      by_cases h : P.jVar β = v
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
      · have h' : v ≠ P.jVar β := Ne.symm h
        rw [ite_eq_right h, ite_eq_right h', mul_zero]
    simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · have hite : ∀ v : Fin m,
        x v * (if P.γ₂ = v then
          pAryDigits 2 (k + 1) t₂.val ⟨k, by omega⟩ -
            pAryDigits 2 (k + 1) t₂'.val ⟨k, by omega⟩
        else 0) =
        if v = P.γ₂ then
          x P.γ₂ * (pAryDigits 2 (k + 1) t₂.val ⟨k, by omega⟩ -
            pAryDigits 2 (k + 1) t₂'.val ⟨k, by omega⟩)
        else 0 := fun v ↦ by
      by_cases h : P.γ₂ = v
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
      · have h' : v ≠ P.γ₂ := Ne.symm h
        rw [ite_eq_right h, ite_eq_right h', mul_zero]
    simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

private lemma bDeltaVec_ne_zero_of_ne {m k s : ℕ} (P : PathVariablePartition m k s)
    {t₂ t₂' : Fin (2 ^ (k + 1))} (hne : t₂ ≠ t₂') :
    bDeltaVec P t₂ t₂' ≠ 0 := by
  have hbv : pAryDigits 2 (k + 1) t₂.val ≠ pAryDigits 2 (k + 1) t₂'.val :=
    fun h ↦ hne ((bitVecEquiv (k + 1)).injective h)
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin (k + 1),
      pAryDigits 2 (k + 1) t₂.val γ ≠ pAryDigits 2 (k + 1) t₂'.val γ := by
    by_contra hall; push Not at hall; exact hbv (funext hall)
  intro hzero
  by_cases hlt : γ.val < k
  · let β₀ : Fin k := ⟨γ.val, hlt⟩
    have hval := congrFun hzero (P.jVar β₀)
    change bDeltaVec P t₂ t₂' (P.jVar β₀) = 0 at hval
    dsimp [bDeltaVec] at hval
    have hj : ∀ β : Fin k, (P.jVar β = P.jVar β₀) ↔ β = β₀ :=
      fun β ↦ P.jVar.injective.eq_iff
    have hγ₂ : P.γ₂ ≠ P.jVar β₀ := P.γ₂_ne_jVar β₀
    simp only [hj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ite_eq_right hγ₂, add_zero, sub_eq_zero] at hval
    exact hγ hval
  · have hγk : γ = ⟨k, by omega⟩ := Fin.ext (by have := γ.isLt; dsimp; omega)
    have hval := congrFun hzero P.γ₂
    change bDeltaVec P t₂ t₂' P.γ₂ = 0 at hval
    dsimp [bDeltaVec] at hval
    have hj : ∀ β : Fin k, P.jVar β ≠ P.γ₂ := fun β ↦ (P.γ₂_ne_jVar β).symm
    simp only [ite_eq_right (hj _), Finset.sum_const_zero, zero_add, ↓reduceIte,
      sub_eq_zero] at hval
    rw [hγk] at hγ
    exact hγ hval

/-- Within the same cluster $t_1$, the code aperiodic cross-correlation between $S^{(t_1, t_2)}$ and
$S^{(t_1, t_2')}$ vanishes at shift $u = 0$ whenever $t_2 \ne t_2'$. -/
theorem aperiodicCrossCorrSum_multipleCCCCode_zero_of_ne {m k s q : ℕ}
    (P : PathVariablePartition m k s) (f : GBF m q) (hq : Even q) (hq2 : 2 ≤ q)
    (t₁ : Fin (2 ^ s)) {t₂ t₂' : Fin (2 ^ (k + 1))} (ht₂ : t₂ ≠ t₂') :
    Matrix.aperiodicCrossCorrSum
      (multipleCCCCode P f t₁ t₂) (multipleCCCCode P f t₁ t₂') 0 = 0 := by
  have : NeZero q := ⟨by omega⟩
  rw [aperiodicCrossCorrSum_multipleCCCCode_eq_sum_pairTerm, Fintype.sum_prod_type]
  have hinner : ∀ x : Fin m → ZMod 2,
      (∑ y : Fin m → ZMod 2,
        if (ofPAryDigits 2 y : ℤ) - (ofPAryDigits 2 x : ℤ) = 0 then
          pairTerm P f t₁ t₁ t₂ t₂' x y
        else 0) =
      (2 ^ (k + 1) : ℂ) * (-1 : ℂ) ^ (∑ v : Fin m, x v * bDeltaVec P t₂ t₂' v).val := fun x ↦ by
    have hcond : ∀ y : Fin m → ZMod 2,
        ((ofPAryDigits 2 y : ℤ) - (ofPAryDigits 2 x : ℤ) = 0) ↔ y = x := fun y ↦ by
      rw [sub_eq_zero, Int.ofNat_inj, ofPAryDigits_eq_iff]
    simp only [hcond, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [pairTerm_eq P f hq hq2]
    have hΔ0 : deltaVec P t₁ t₁ x x = 0 := by ext γ; dsimp [deltaVec]; split_ifs <;> ring
    rw [ite_eq_left hΔ0, sub_self, zero_add, bPart_self_eq_sum_bDeltaVec,
      phaseRoot_halfScale hq hq2]
  simp only [hinner, ← Finset.mul_sum]
  rw [sum_neg_one_pow_dotProduct, ite_eq_right (bDeltaVec_ne_zero_of_ne P ht₂), mul_zero]

/-- Within the same cluster $t_1$, the code aperiodic cross-correlation between $S^{(t_1, t_2)}$ and
$S^{(t_1, t_2')}$ vanishes for all shifts $u \ne 0$. -/
theorem aperiodicCrossCorrSum_multipleCCCCode_eq_zero_of_ne_zero {m k s q : ℕ}
    (P : PathVariablePartition m k s) {f : GBF m q} (hf : IsRestrictedPathGBF P f)
    (hq : Even q) (hq2 : 2 ≤ q) (t₁ : Fin (2 ^ s)) (t₂ t₂' : Fin (2 ^ (k + 1)))
    {u : ℤ} (hu : u ≠ 0) :
    Matrix.aperiodicCrossCorrSum
      (multipleCCCCode P f t₁ t₂) (multipleCCCCode P f t₁ t₂') u = 0 := by
  have : NeZero q := ⟨by omega⟩
  rw [aperiodicCrossCorrSum_multipleCCCCode_eq_sum_pairTerm]
  refine sum_eq_zero_of_involutive_neg (caseBFlip P) (caseBFlip_involutive P) _ fun p ↦ ?_
  rw [ofPAryDigits_caseBFlip_sub]
  rcases p with ⟨x, y⟩
  dsimp only
  split_ifs with hshift
  · by_cases hΔ : deltaVec P t₁ t₁ x y = 0
    · by_cases hne : (diffFinset P x y).Nonempty
      · exact pairTerm_caseBFlip_eq_neg_of_nonempty P hf hq hq2 t₁ t₁ t₂ t₂' hΔ hne
      · have hI := eq_on_iVar_of_diffFinset_not_nonempty P hne
        have hJ := eq_on_restrictJ_of_deltaVec_eq_zero P hΔ
        have hJs := eq_on_restrictJs_of_deltaVec_eq_zero_same P hΔ
        have hxy : x = y := P.eq_of_eq_on_partition hI hJ hJs
        rw [hxy, sub_self] at hshift
        exact absurd hshift.symm hu
    · have hΔ' : deltaVec P t₁ t₁ (caseBFlip P (x, y)).1 (caseBFlip P (x, y)).2 ≠ 0 := by
        dsimp [caseBFlip]; split_ifs <;> [simpa using hΔ; exact hΔ]
      rw [pairTerm_eq P f hq hq2, pairTerm_eq P f hq hq2, ite_eq_right hΔ', ite_eq_right hΔ,
        neg_zero]
  · exact neg_zero.symm

/-- Within the same cluster $t_1$, the code aperiodic cross-correlation between $S^{(t_1, t_2)}$ and
$S^{(t_1, t_2')}$ vanishes whenever $t_2 \ne t_2'$ or $u \ne 0$. -/
theorem aperiodicCrossCorrSum_multipleCCCCode_eq_zero_of_same_cluster {m k s q : ℕ}
    (P : PathVariablePartition m k s) {f : GBF m q} (hf : IsRestrictedPathGBF P f)
    (hq : Even q) (hq2 : 2 ≤ q) (t₁ : Fin (2 ^ s)) (t₂ t₂' : Fin (2 ^ (k + 1)))
    (u : ℤ) (h : t₂ ≠ t₂' ∨ u ≠ 0) :
    Matrix.aperiodicCrossCorrSum
      (multipleCCCCode P f t₁ t₂) (multipleCCCCode P f t₁ t₂') u = 0 := by
  by_cases hu : u = 0
  · subst hu
    rcases h with ht₂ | hu0
    · exact aperiodicCrossCorrSum_multipleCCCCode_zero_of_ne P f hq hq2 t₁ ht₂
    · exact absurd rfl hu0
  · exact aperiodicCrossCorrSum_multipleCCCCode_eq_zero_of_ne_zero P hf hq hq2 t₁ t₂ t₂' hu

/-- Every constituent code $S^{(t_1, t_2)}$ is a Golay complementary family
(`InformationTheory.GolayComplementary.IsGolayComplementaryFamily`) of $2^{k+1}$ sequences of
length $2^m$. -/
theorem isGolayComplementaryFamily_multipleCCCCode {m k s q : ℕ}
    (P : PathVariablePartition m k s) {f : GBF m q} (hf : IsRestrictedPathGBF P f)
    (hq : Even q) (hq2 : 2 ≤ q) (t₁ : Fin (2 ^ s)) (t₂ : Fin (2 ^ (k + 1))) :
    IsGolayComplementaryFamily (fun ν ↦ multipleCCCCode P f t₁ t₂ ν) := by
  rw [InformationTheory.GolayComplementary.isGolayComplementaryFamily_iff]
  intro u hu0
  have hcorr := aperiodicCrossCorrSum_multipleCCCCode_eq_zero_of_ne_zero P hf hq hq2 t₁ t₂ t₂ hu0
  rw [aperiodicCrossCorrSum_eq_sum] at hcorr
  simpa only [InformationTheory.GolayComplementary.aperiodicAutoCorr_apply] using hcorr

/-- For each cluster index $t_1 \in \mathrm{Fin}(2^s)$, the code set $\mathbf{S}^{t_1}$ is a
$(2^{k+1}, 2^{k+1}, 2^m)$-complete complementary code (`InformationTheory.IsCCC`). -/
theorem isCCC_multipleCCCSet {m k s q : ℕ}
    (P : PathVariablePartition m k s) {f : GBF m q} (hf : IsRestrictedPathGBF P f)
    (hq : Even q) (hq2 : 2 ≤ q) (t₁ : Fin (2 ^ s)) :
    InformationTheory.IsCCC (multipleCCCSet P f t₁) := by
  rw [InformationTheory.isCCC_iff]
  intro t₂ t₂' u
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    have h0 := aperiodicCrossCorrSum_multipleCCCCode_zero_self P f hq hq2 t₁ t₂
    simpa [mul_comm] using h0
  · have hor : t₂ ≠ t₂' ∨ u ≠ 0 := by
      by_cases ht : t₂ = t₂'
      · exact Or.inr fun hu ↦ h ⟨ht, hu⟩
      · exact Or.inl ht
    exact aperiodicCrossCorrSum_multipleCCCCode_eq_zero_of_same_cluster P hf hq hq2 t₁ t₂ t₂' u hor

/-- For each cluster index $t_1 \in \mathrm{Fin}(2^s)$, the code set $\mathbf{S}^{t_1}$ satisfies
`IsCompleteComplementaryCode`. -/
theorem isCompleteComplementaryCode_multipleCCCSet {m k s q : ℕ}
    (P : PathVariablePartition m k s) {f : GBF m q} (hf : IsRestrictedPathGBF P f)
    (hq : Even q) (hq2 : 2 ≤ q) (t₁ : Fin (2 ^ s)) :
    IsCompleteComplementaryCode (multipleCCCSet P f t₁) :=
  (isCompleteComplementaryCode_iff_isCCC (multipleCCCSet P f t₁)).mpr
    (isCCC_multipleCCCSet P hf hq hq2 t₁)

private lemma aperiodicCrossCorrSum_multipleCCCCode_eq_zero_of_ne_cluster_nonneg {m k s q : ℕ}
    (P : PathVariablePartition m k s) {f : GBF m q} (hf : IsRestrictedPathGBF P f)
    (hq : Even q) (hq2 : 2 ≤ q) {t₁ t₁' : Fin (2 ^ s)} (ht₁ : t₁ ≠ t₁')
    (t₂ t₂' : Fin (2 ^ (k + 1))) {u : ℕ} (hu : u < 2 ^ (m - s)) :
    Matrix.aperiodicCrossCorrSum
      (multipleCCCCode P f t₁ t₂) (multipleCCCCode P f t₁' t₂') (u : ℤ) = 0 := by
  have : NeZero q := ⟨by omega⟩
  rw [aperiodicCrossCorrSum_multipleCCCCode_eq_sum_pairTerm]
  refine sum_eq_zero_of_involutive_neg (caseBFlip P) (caseBFlip_involutive P) _ fun p ↦ ?_
  rw [ofPAryDigits_caseBFlip_sub]
  rcases p with ⟨x, y⟩
  dsimp only
  split_ifs with hshift
  · by_cases hΔ : deltaVec P t₁ t₁' x y = 0
    · by_cases hne : (diffFinset P x y).Nonempty
      · exact pairTerm_caseBFlip_eq_neg_of_nonempty P hf hq hq2 t₁ t₁' t₂ t₂' hΔ hne
      · have hI := eq_on_iVar_of_diffFinset_not_nonempty P hne
        have hJ := eq_on_restrictJ_of_deltaVec_eq_zero P hΔ
        have hlt_eq : ∀ v : Fin m, v.val < m - s → x v = y v :=
          fun v hv ↦ P.eq_of_lt_of_eq_on_iVar_restrictJ hI hJ hv
        have hdvd_int : ((2 ^ (m - s) : ℕ) : ℤ) ∣ (u : ℤ) := by
          rw [← hshift]
          exact two_pow_sub_dvd_ofPAryDigits_sub_of_eq_lt hlt_eq
        have hu0 : u = 0 := Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp hdvd_int) hu
        rw [hu0, Nat.cast_zero, sub_eq_zero, Int.ofNat_inj, ofPAryDigits_eq_iff] at hshift
        subst hshift
        exact absurd (t₁_eq_of_deltaVec_self_eq_zero P hΔ) ht₁
    · have hΔ' : deltaVec P t₁ t₁' (caseBFlip P (x, y)).1 (caseBFlip P (x, y)).2 ≠ 0 := by
        dsimp [caseBFlip]; split_ifs <;> [simpa using hΔ; exact hΔ]
      rw [pairTerm_eq P f hq hq2, pairTerm_eq P f hq hq2, ite_eq_right hΔ', ite_eq_right hΔ,
        neg_zero]
  · exact neg_zero.symm

/-- For any two codes $S^{(t_1, t_2)}$ and $S^{(t_1', t_2')}$ from distinct clusters
$t_1 \ne t_1'$, their code aperiodic cross-correlation vanishes for all shifts $|u| < 2^{m-s}$. -/
theorem aperiodicCrossCorrSum_multipleCCCCode_eq_zero_of_ne_cluster {m k s q : ℕ}
    (P : PathVariablePartition m k s) {f : GBF m q} (hf : IsRestrictedPathGBF P f)
    (hq : Even q) (hq2 : 2 ≤ q) {t₁ t₁' : Fin (2 ^ s)} (ht₁ : t₁ ≠ t₁')
    (t₂ t₂' : Fin (2 ^ (k + 1))) {u : ℤ} (hu : |u| < (2 ^ (m - s) : ℤ)) :
    Matrix.aperiodicCrossCorrSum
      (multipleCCCCode P f t₁ t₂) (multipleCCCCode P f t₁' t₂') u = 0 := by
  rcases le_total 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hu
    obtain ⟨v, hv⟩ : ∃ v : ℕ, u = (v : ℤ) := Int.eq_ofNat_of_zero_le hu0
    subst hv
    have hv_nat : v < 2 ^ (m - s) := by exact_mod_cast hu
    exact aperiodicCrossCorrSum_multipleCCCCode_eq_zero_of_ne_cluster_nonneg
      P hf hq hq2 ht₁ t₂ t₂' hv_nat
  · rw [abs_of_nonpos hu0] at hu
    obtain ⟨v, hv⟩ : ∃ v : ℕ, -u = (v : ℤ) := Int.eq_ofNat_of_zero_le (by omega)
    have huv : u = -(v : ℤ) := by omega
    rw [hv] at hu
    have hv_nat : v < 2 ^ (m - s) := by exact_mod_cast hu
    rw [huv, Matrix.aperiodicCrossCorrSum_neg,
      aperiodicCrossCorrSum_multipleCCCCode_eq_zero_of_ne_cluster_nonneg
        P hf hq hq2 ht₁.symm t₂' t₂ hv_nat,
      star_zero]

/-- Lemma 2: the family $\{\mathbf{S}^{t_1} : 0 \le t_1 < 2^s\}$ forms a multiple
$(2^{k+1}, 2^{k+1}, 2^m)$-complete complementary code (`InformationTheory.IsMultipleCCC`) with
inter-set zero cross-correlation zone of width $2^{m-s}$. -/
theorem isMultipleCCC_multipleCCCSet {m k s q : ℕ}
    (P : PathVariablePartition m k s) {f : GBF m q} (hf : IsRestrictedPathGBF P f)
    (hq : Even q) (hq2 : 2 ≤ q) :
    InformationTheory.IsMultipleCCC (multipleCCCSet P f) (2 ^ (m - s)) := by
  rw [InformationTheory.isMultipleCCC_iff]
  refine ⟨fun t₁ ↦ isCCC_multipleCCCSet P hf hq hq2 t₁, ?_⟩
  intro t₁ t₁' ht₁ t₂ t₂' u hu
  have hu_abs : |u| < (2 ^ (m - s) : ℤ) := by
    have hnat : (u.natAbs : ℤ) < (2 ^ (m - s) : ℤ) := by exact_mod_cast hu
    simpa [Int.natCast_natAbs] using hnat
  exact aperiodicCrossCorrSum_multipleCCCCode_eq_zero_of_ne_cluster P hf hq hq2 ht₁ t₂ t₂' hu_abs

end Papers.arxiv_2301_02144
