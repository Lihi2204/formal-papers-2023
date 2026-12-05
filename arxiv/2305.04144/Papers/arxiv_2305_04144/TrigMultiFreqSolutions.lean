module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos Djinja, Sergei Silvestrov, Alex
   Behakanira Tumwesigye, "Representations of polynomial covariance type commutation relations
   by linear integral operators with separable kernels in $L_p$", arXiv:2305.04144,
   https://arxiv.org/abs/2305.04144. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04144.TrigPairingFormulas

/-!
# Case 1 Nine Solution Families and Example 2 Three-Index Trigonometric Operators

This module completes Example 1, Case 1 (off-diagonal orthogonality, reduction to a 2-equation
quadratic system, classification into 9 solution families, operator composition identities for
items 1–9, and counterexamples for the two Case 1 orthogonality/item-3 discrepancies) and
formalizes Example 2 (3-index multi-parameter trigonometric separable integral operators and their
$A B = \delta B A^2$ kernel criterion) from Section 4 (`\label{SecRepreBothLIExample}`) of Djinja,
Silvestrov, and Tumwesigye (`arXiv:2305.04144v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.04144».ex1Pairing_offDiag_eq_zero`,
  `Papers.«arxiv-2305.04144».ex1Orthogonality_counterexample_neg_freq`: repaired Case 1
  off-diagonal orthogonality and counterexample when negative-frequency collisions
  $m_i/\lambda_t = -k_j/\lambda_s$ are not excluded.
* `Papers.«arxiv-2305.04144».ex1Case1System_iff_twoEqSystem`,
  `Papers.«arxiv-2305.04144».ex1Case1NineSolutions`,
  `Papers.«arxiv-2305.04144».ex1Case1NineSolutions_def`,
  `Papers.«arxiv-2305.04144».ex1Case1TwoEqSystem_iff_nineSolutions`: reduction of
  `ex1Case1System` to the 2-equation system
  `\eqref{SystemEqsWaveletExample4TermsFourierSerieArgDiff}` and equivalence with the 9 solution
  families.
* `Papers.«arxiv-2305.04144».ex1Case1_item1_ops` .. `Papers.«arxiv-2305.04144».ex1Case1_item9_ops`,
  `Papers.«arxiv-2305.04144».ex1Case1Item3_counterexample_nonzero`: operator identities for items
  1–9 and $L^2(\mathbb{R})$ counterexample showing item 3 need not vanish when
  $\theta_{B, 3} \neq 0$.
* `Papers.«arxiv-2305.04144».ex2TrigLeft`, `Papers.«arxiv-2305.04144».ex2TrigRight`,
  `Papers.«arxiv-2305.04144».ex2Gamma`, `Papers.«arxiv-2305.04144».ex2TrigOp3`,
  `Papers.«arxiv-2305.04144».coeFn_ex2TrigOp3`,
  `Papers.«arxiv-2305.04144».ex2TrigOp3_comp_eq_smul_comp_sq_iff`: Example 2 multi-parameter
  3-index trigonometric separable integral operators and their $A B = \delta B A^2$ kernel
  characterization.

## Source correspondence

* Section 4, Example 1, Case 1 (`main.tex` lines 1281–1465): `ex1Pairing_offDiag_eq_zero` through
  `ex1Case1Item3_counterexample_nonzero`.
* Section 4, Example 2 (`main.tex` lines 2494–2556): `ex2TrigLeft`, `ex2TrigRight`, `ex2Gamma`,
  `ex2TrigOp3`, `coeFn_ex2TrigOp3`, `ex2TrigOp3_comp_eq_smul_comp_sq_iff`.

## Formalization notes

* Case 1 off-diagonal orthogonality (`main.tex` lines 1282–1289): requires $m_i/\lambda_t \neq
  -k_j/\lambda_s$ in addition to $m_i/\lambda_t \neq k_j/\lambda_s$ for $(i, j) \notin \{(2, 2),
  (3, 3)\}$ (`ex1Orthogonality_counterexample_neg_freq`).
* Case 1 item 3 operator conclusion (`main.tex` line 1361): item 3 satisfies
  $A B = \delta B A^2 = B A$, which need not equal $0$ when $\theta_{B, 3} \neq 0$
  (`ex1Case1Item3_counterexample_nonzero`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Polynomial

namespace Papers.arxiv_2305_04144

/-! ### Section 1: Case 1 orthogonality, 9 solution families, and operator identities -/

section ExampleOneCaseOneSolutions

/-- Repaired Case 1 off-diagonal orthogonality: when `m i / lamT ≠ ± k j / lamS` and
`(m i / lamT ± k j / lamS) * (β₁ - α₁) ∈ ℤ`, the pairing `Q_{[α₁, β₁]}(\tilde{a}_i, c_j)`
vanishes. -/
theorem ex1Pairing_offDiag_eq_zero {α β α₁ β₁ lamT lamS : ℝ}
    (hαβ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (hlamT : lamT ≠ 0) (hlamS : lamS ≠ 0)
    (m k : Fin 4 → ℝ) {i j : Fin 4}
    (hne1 : m i / lamT ≠ k j / lamS) (hne2 : m i / lamT ≠ -(k j / lamS))
    (hsub : ∃ z : ℤ, (m i / lamT - k j / lamS) * (β₁ - α₁) = z)
    (hadd : ∃ z : ℤ, (m i / lamT + k j / lamS) * (β₁ - α₁) = z) :
    pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j) = 0 := by
  rcases hsub with ⟨z₁, hz₁⟩; rcases hadd with ⟨z₂, hz₂⟩
  have hs₁ : Real.sin (Real.pi * (m i / lamT - k j / lamS) * (β₁ - α₁)) = 0 := by
    rw [show Real.pi * (m i / lamT - k j / lamS) * (β₁ - α₁) =
      (m i / lamT - k j / lamS) * (β₁ - α₁) * Real.pi by ring, hz₁, Real.sin_int_mul_pi]
  have hs₂ : Real.sin (Real.pi * (m i / lamT + k j / lamS) * (β₁ - α₁)) = 0 := by
    rw [show Real.pi * (m i / lamT + k j / lamS) * (β₁ - α₁) =
      (m i / lamT + k j / lamS) * (β₁ - α₁) * Real.pi by ring, hz₂, Real.sin_int_mul_pi]
  by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 < 2
  · rw [ex1Pairing_sin_cos_ne hαβ hα hβ hlamT hlamS m k hi hj hne1 hne2, hs₁, hs₂]; ring
  · rw [ex1Pairing_sin_sin_ne hαβ hα hβ hlamT hlamS m k hi hj hne1 hne2, hs₁, hs₂]; ring
  · rw [ex1Pairing_cos_cos_ne hαβ hα hβ hlamT hlamS m k hi hj hne1 hne2, hs₁, hs₂]; ring
  · rw [ex1Pairing_cos_sin_ne hαβ hα hβ hlamT hlamS m k hi hj hne1 hne2, hs₁, hs₂]; ring

/-- Counterexample showing Case 1 off-diagonal orthogonality fails without the negative-frequency
exclusion `m i / lamT ≠ -k j / lamS`: on `[0, 1]` with `lamT = lamS = 1`, `m = ![2, 1, 3, 4]`,
`k = ![-1, 1, 3, 6]`, all positive-frequency and integer-periodicity conditions hold yet
`Q_{[0, 1]}(\tilde{a}_1, c_0) = 1 / 2 ≠ 0`. -/
theorem ex1Orthogonality_counterexample_neg_freq :
    let m : Fin 4 → ℝ := ![2, 1, 3, 4]
    let k : Fin 4 → ℝ := ![-1, 1, 3, 6]
    (∀ i j : Fin 4, (i, j) ≠ (1, 1) → (i, j) ≠ (2, 2) → m i / 1 ≠ k j / 1) ∧
    (∀ i j : Fin 4, (∃ z : ℤ, (m i / 1 - k j / 1) * (1 - 0) = z) ∧
      (∃ z : ℤ, (m i / 1 + k j / 1) * (1 - 0) = z)) ∧
    pairingQ volume (Set.Icc (0 : ℝ) 1) (ex1TrigBaseLeft 0 1 1 m 1) (ex1TrigRight 1 k 0) =
      1 / 2 := by
  dsimp only
  set m : Fin 4 → ℝ := ![2, 1, 3, 4]
  set k : Fin 4 → ℝ := ![-1, 1, 3, 6]
  let mZ : Fin 4 → ℤ := ![2, 1, 3, 4]; let kZ : Fin 4 → ℤ := ![-1, 1, 3, 6]
  have hmZ : ∀ i : Fin 4, m i = mZ i := fun i ↦ by fin_cases i <;> norm_num [m, mZ]
  have hkZ : ∀ j : Fin 4, k j = kZ j := fun j ↦ by fin_cases j <;> norm_num [k, kZ]
  refine ⟨?_, ?_, ?_⟩
  · intro i j h11 h22 h
    rw [div_one, div_one, hmZ i, hkZ j] at h
    have hz : mZ i = kZ j := Int.cast_injective h
    revert hz h11 h22
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    refine ⟨⟨mZ i - kZ j, by rw [hmZ i, hkZ j]; push_cast; ring⟩,
      ⟨mZ i + kZ j, by rw [hmZ i, hkZ j]; push_cast; ring⟩⟩
  · have hm1 : m 1 = 1 := rfl
    have hk0 : k 0 = -1 := rfl
    rw [pairingQ_ex1BaseLeft_eq (α := 0) (β := 1) le_rfl le_rfl]
    simp only [show ¬ (1 : Fin 4).1 % 2 = 0 by decide, show (0 : Fin 4).1 < 2 by decide,
      ↓reduceIte, hm1, hk0]
    have hω : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    rw [show (fun s ↦ Real.cos (2 * Real.pi * 1 * s / 1)) = fun s ↦ Real.cos (2 * Real.pi * s)
        from funext fun s ↦ by congr 1; ring,
      show (fun s ↦ Real.cos (2 * Real.pi * -1 * s / 1)) = fun s ↦ Real.cos (2 * Real.pi * s)
        from funext fun s ↦ by
          rw [show 2 * Real.pi * -1 * s / 1 = -(2 * Real.pi * s) by ring, Real.cos_neg],
      pairingQ_trig_cos_sq (by norm_num : (0 : ℝ) ≤ 1), trigSigma2_def]
    simp only [hω, ↓reduceIte]
    rw [show 2 * Real.pi * (0 + 1) = 2 * Real.pi by ring,
      show 2 * Real.pi * (1 - 0) = 2 * Real.pi by ring, Real.sin_two_pi]
    norm_num

private theorem pairingQ_ex1Diag1 {α β α₁ β₁ lamT lamS : ℝ}
    (hαβ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    {m k : Fin 4 → ℝ} (h1 : m 1 / lamT = k 1 / lamS) :
    pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m 1) (ex1TrigRight lamS k 1) =
      trigSigma2 α₁ β₁ (2 * Real.pi * m 1 / lamT) := by
  rw [pairingQ_ex1BaseLeft_eq hα hβ]
  simp only [show ¬ (1 : Fin 4).1 % 2 = 0 by decide, show (1 : Fin 4).1 < 2 by decide, ↓reduceIte]
  rw [show (fun s ↦ Real.cos (2 * Real.pi * m 1 * s / lamT)) =
      fun s ↦ Real.cos ((2 * Real.pi * m 1 / lamT) * s) from funext fun s ↦ by congr 1; ring,
    show (fun s ↦ Real.cos (2 * Real.pi * k 1 * s / lamS)) =
      fun s ↦ Real.cos ((2 * Real.pi * m 1 / lamT) * s) from funext fun s ↦ by
        congr 1; rw [show 2 * Real.pi * k 1 * s / lamS = 2 * Real.pi * (k 1 / lamS) * s by ring,
          ← h1]; ring,
    pairingQ_trig_cos_sq hαβ]

private theorem pairingQ_ex1Diag2 {α β α₁ β₁ lamT lamS : ℝ}
    (hαβ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    {m k : Fin 4 → ℝ} (h2 : m 2 / lamT = k 2 / lamS) :
    pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m 2) (ex1TrigRight lamS k 2) =
      trigSigma1 α₁ β₁ (2 * Real.pi * m 2 / lamT) := by
  rw [pairingQ_ex1BaseLeft_eq hα hβ]
  simp only [show (2 : Fin 4).1 % 2 = 0 by decide, show ¬ (2 : Fin 4).1 < 2 by decide, ↓reduceIte]
  rw [show (fun s ↦ Real.sin (2 * Real.pi * m 2 * s / lamT)) =
      fun s ↦ Real.sin ((2 * Real.pi * m 2 / lamT) * s) from funext fun s ↦ by congr 1; ring,
    show (fun s ↦ Real.sin (2 * Real.pi * k 2 * s / lamS)) =
      fun s ↦ Real.sin ((2 * Real.pi * m 2 / lamT) * s) from funext fun s ↦ by
        congr 1; rw [show 2 * Real.pi * k 2 * s / lamS = 2 * Real.pi * (k 2 / lamS) * s by ring,
          ← h2]; ring,
    pairingQ_trig_sin_sq hαβ]

/-- Under off-diagonal orthogonality and `m 1 / lamT = k 1 / lamS`, `m 2 / lamT = k 2 / lamS`,
`ex1Case1System` reduces to a 2-equation quadratic system in `(θA 1, θB 1)` and `(θA 2, θB 2)`. -/
theorem ex1Case1System_iff_twoEqSystem {α β α₁ β₁ lamT lamS : ℝ}
    (hαβ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    {m k : Fin 4 → ℝ} (h1 : m 1 / lamT = k 1 / lamS) (h2 : m 2 / lamT = k 2 / lamS)
    (horth : ∀ i j : Fin 4, (i, j) ≠ (1, 1) → (i, j) ≠ (2, 2) →
      pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j) = 0)
    (δ : ℝ) (θA θB : Fin 4 → ℝ) :
    ex1Case1System α β α₁ β₁ lamT lamS m k δ θA θB ↔
      (let σ₁ := trigSigma1 α₁ β₁ (2 * Real.pi * m 2 / lamT)
       let σ₂ := trigSigma2 α₁ β₁ (2 * Real.pi * m 1 / lamT)
       σ₂ * θA 1 * θB 1 = δ * θB 1 * θA 1 ^ 2 * σ₂ ^ 2 ∧
       σ₁ * θA 2 * θB 2 = δ * θB 2 * θA 2 ^ 2 * σ₁ ^ 2) := by
  dsimp only
  rw [ex1Case1System_def]
  set σ₁ := trigSigma1 α₁ β₁ (2 * Real.pi * m 2 / lamT)
  set σ₂ := trigSigma2 α₁ β₁ (2 * Real.pi * m 1 / lamT)
  have hp : ∀ u w : Fin 4,
      pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m u) (ex1TrigRight lamS k w) =
        if u.1 = 1 ∧ w.1 = 1 then σ₂ else if u.1 = 2 ∧ w.1 = 2 then σ₁ else 0 := fun u w ↦ by
    by_cases h11 : u.1 = 1 ∧ w.1 = 1
    · have hu : u = 1 := Fin.ext h11.1; have hw : w = 1 := Fin.ext h11.2
      subst hu hw; simp only [and_self]; exact pairingQ_ex1Diag1 hαβ hα hβ h1
    · by_cases h22 : u.1 = 2 ∧ w.1 = 2
      · have hu : u = 2 := Fin.ext h22.1; have hw : w = 2 := Fin.ext h22.2
        subst hu hw; simp only [h11, and_self, ↓reduceIte]; exact pairingQ_ex1Diag2 hαβ hα hβ h2
      · simp only [h11, h22, ↓reduceIte]
        exact horth u w
          (fun h ↦ h11 ⟨congrArg Fin.val (Prod.mk.inj h).1, congrArg Fin.val (Prod.mk.inj h).2⟩)
          (fun h ↦ h22 ⟨congrArg Fin.val (Prod.mk.inj h).1, congrArg Fin.val (Prod.mk.inj h).2⟩)
  have hrc : ∀ i r : Fin 4,
      pairingQ volume (Set.Icc α₁ β₁) (ex1TrigRight lamS k i) (ex1TrigLeft α β lamT m θA r) =
        θA r * pairingQ volume (Set.Icc α₁ β₁)
          (ex1TrigBaseLeft α β lamT m r) (ex1TrigRight lamS k i) := fun i r ↦ by
    rw [ex1TrigLeft_eq_smul, pairingQ_smul_right, pairingQ_comm]
  have hv3 : (3 : Fin 4).1 = 3 := rfl
  constructor
  · intro hsys
    have eq1 := hsys 1 1
    have eq2 := hsys 2 2
    simp_rw [Fin.sum_univ_four, hrc, hp, Fin.val_zero, Fin.val_one, Fin.val_two, hv3] at eq1 eq2
    norm_num only [and_self, and_false, false_and, ↓reduceIte] at eq1 eq2
    exact ⟨by linear_combination eq1, by linear_combination eq2⟩
  · rintro ⟨eq1, eq2⟩ i j
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with
      rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with
      rfl | rfl | rfl | rfl <;>
    simp_rw [Fin.sum_univ_four, hrc, hp, Fin.val_zero, Fin.val_one, Fin.val_two, hv3] <;>
    norm_num only [and_self, and_false, false_and, ↓reduceIte] <;>
    solve | ring | linear_combination eq1 | linear_combination eq2

/-- The 9 solution families of the Case 1 2-equation quadratic system (0-indexed `1` for paper
index `2` and `2` for paper index `3`). -/
def ex1Case1NineSolutions (σ₁ σ₂ δ : ℝ) (θA θB : Fin 4 → ℝ) : Prop :=
  (θA 1 = 0 ∧ θA 2 = 0) ∨
  (θA 1 = 0 ∧ θB 2 = 0) ∨
  (θA 1 = 0 ∧ θA 2 = 1 / (δ * σ₁) ∧ δ ≠ 0) ∨
  (θB 1 = 0 ∧ θA 2 = 0) ∨
  (θB 1 = 0 ∧ θB 2 = 0) ∨
  (θB 1 = 0 ∧ θA 2 = 1 / (δ * σ₁) ∧ δ ≠ 0) ∨
  (θA 1 = 1 / (δ * σ₂) ∧ θA 2 = 0 ∧ δ ≠ 0) ∨
  (θA 1 = 1 / (δ * σ₂) ∧ θB 2 = 0 ∧ δ ≠ 0) ∨
  (θA 1 = 1 / (δ * σ₂) ∧ θA 2 = 1 / (δ * σ₁) ∧ δ ≠ 0)

/-- Definitional equivalence for `ex1Case1NineSolutions`. -/
theorem ex1Case1NineSolutions_def (σ₁ σ₂ δ : ℝ) (θA θB : Fin 4 → ℝ) :
    ex1Case1NineSolutions σ₁ σ₂ δ θA θB ↔
      (θA 1 = 0 ∧ θA 2 = 0) ∨
      (θA 1 = 0 ∧ θB 2 = 0) ∨
      (θA 1 = 0 ∧ θA 2 = 1 / (δ * σ₁) ∧ δ ≠ 0) ∨
      (θB 1 = 0 ∧ θA 2 = 0) ∨
      (θB 1 = 0 ∧ θB 2 = 0) ∨
      (θB 1 = 0 ∧ θA 2 = 1 / (δ * σ₁) ∧ δ ≠ 0) ∨
      (θA 1 = 1 / (δ * σ₂) ∧ θA 2 = 0 ∧ δ ≠ 0) ∨
      (θA 1 = 1 / (δ * σ₂) ∧ θB 2 = 0 ∧ δ ≠ 0) ∨
      (θA 1 = 1 / (δ * σ₂) ∧ θA 2 = 1 / (δ * σ₁) ∧ δ ≠ 0) := by rfl

private theorem single_quad_eq_iff {σ δ a b : ℝ} (hσ : σ ≠ 0) :
    σ * a * b = δ * b * a ^ 2 * σ ^ 2 ↔ a = 0 ∨ b = 0 ∨ (a = 1 / (δ * σ) ∧ δ ≠ 0) := by
  constructor
  · intro h
    rcases mul_eq_zero.mp (show σ * a * b * (1 - δ * σ * a) = 0 by linear_combination h) with
      hab | hlin
    · rcases mul_eq_zero.mp hab with hsa | hb
      · exact Or.inl ((mul_eq_zero.mp hsa).resolve_left hσ)
      · exact Or.inr (Or.inl hb)
    · have h1 : δ * σ * a = 1 := by linarith
      have hδ : δ ≠ 0 := fun h0 ↦ by simp [h0] at h1
      exact Or.inr (Or.inr ⟨by field_simp; linarith, hδ⟩)
  · rintro (rfl | rfl | ⟨rfl, hδ⟩)
    · ring
    · ring
    · field_simp

/-- Equivalence between the Case 1 2-equation system and `ex1Case1NineSolutions` when `σ₁ ≠ 0` and
`σ₂ ≠ 0`. -/
theorem ex1Case1TwoEqSystem_iff_nineSolutions {σ₁ σ₂ δ : ℝ} (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0)
    (θA θB : Fin 4 → ℝ) :
    (σ₂ * θA 1 * θB 1 = δ * θB 1 * θA 1 ^ 2 * σ₂ ^ 2 ∧
     σ₁ * θA 2 * θB 2 = δ * θB 2 * θA 2 ^ 2 * σ₁ ^ 2) ↔
      ex1Case1NineSolutions σ₁ σ₂ δ θA θB := by
  rw [single_quad_eq_iff hσ₂, single_quad_eq_iff hσ₁, ex1Case1NineSolutions_def]; tauto

private theorem ex1TrigOp_comp_eq_zero_of_orth {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {α β α₁ β₁ lamT lamS : ℝ} {m k : Fin 4 → ℝ}
    (horth : ∀ i j : Fin 4, (i, j) ≠ (1, 1) → (i, j) ≠ (2, 2) →
      pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j) = 0)
    {θ₁ θ₂ : Fin 4 → ℝ} (h1 : θ₁ 1 * θ₂ 1 = 0) (h2 : θ₁ 2 * θ₂ 2 = 0) :
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θ₁ ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θ₂ = 0 := by
  ext x; rw [ex1TrigOp_def, ex1TrigOp_def]
  filter_upwards [coeFn_sepIntOp_comp_sum (ex1TrigLeft_memLp p α β lamT m θ₁)
    (ex1TrigRight_memLp q α₁ β₁ lamS k) (ex1TrigLeft_memLp p α β lamT m θ₂)
    (ex1TrigRight_memLp q α₁ β₁ lamS k) x, Lp.coeFn_zero ℝ p volume] with t ht hz
  rw [ht, zero_apply, hz]
  refine Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ ?_
  have hp0 : θ₁ i₁ * pairingQ volume (Set.Icc α₁ β₁)
      (ex1TrigRight lamS k i₁) (ex1TrigLeft α β lamT m θ₂ i₂) = 0 := by
    rw [ex1TrigLeft_eq_smul, pairingQ_smul_right, pairingQ_comm, ← mul_assoc]
    by_cases heq1 : (i₂, i₁) = (1, 1)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1; rw [h1, zero_mul]
    · by_cases heq2 : (i₂, i₁) = (2, 2)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2; rw [h2, zero_mul]
      · rw [horth i₂ i₁ heq1 heq2, mul_zero]
  rw [ex1TrigLeft_apply, show θ₁ i₁ * ex1TrigBaseLeft α β lamT m i₁ t *
    pairingQ volume (Set.Icc α₁ β₁) (ex1TrigRight lamS k i₁) (ex1TrigLeft α β lamT m θ₂ i₂) *
    pairingQ volume (Set.Icc α₁ β₁) (ex1TrigRight lamS k i₂) x =
    (θ₁ i₁ * pairingQ volume (Set.Icc α₁ β₁)
      (ex1TrigRight lamS k i₁) (ex1TrigLeft α β lamT m θ₂ i₂)) *
    ex1TrigBaseLeft α β lamT m i₁ t *
    pairingQ volume (Set.Icc α₁ β₁) (ex1TrigRight lamS k i₂) x by ring, hp0, zero_mul, zero_mul]

private theorem ex1TrigOp_zero_pair {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ lamT lamS : ℝ} {m k : Fin 4 → ℝ}
    (horth : ∀ i j : Fin 4, (i, j) ≠ (1, 1) → (i, j) ≠ (2, 2) →
      pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j) = 0)
    (δ : ℝ) {θA θB : Fin 4 → ℝ}
    (h1 : θA 1 = 0 ∨ θB 1 = 0) (h2 : θA 2 = 0 ∨ θB 2 = 0) :
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB = 0 ∧
    δ • (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L
      (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L
        ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA)) = 0 ∧
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA = 0 := by
  have hAB : ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L
      ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB = 0 :=
    ex1TrigOp_comp_eq_zero_of_orth horth
      (h1.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h]))
      (h2.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h]))
  have hBA : ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L
      ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA = 0 :=
    ex1TrigOp_comp_eq_zero_of_orth horth
      (h1.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h]))
      (h2.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h]))
  refine ⟨hAB, ?_, hBA⟩
  rw [← ContinuousLinearMap.comp_assoc, hBA, ContinuousLinearMap.zero_comp, smul_zero]

private theorem ex1TrigOp_comm_of_orth {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ lamT lamS : ℝ} {m k : Fin 4 → ℝ}
    (horth : ∀ i j : Fin 4, (i, j) ≠ (1, 1) → (i, j) ≠ (2, 2) →
      pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j) = 0)
    (θA θB : Fin 4 → ℝ) :
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB =
      ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA := by
  rw [ex1TrigOp_def, ex1TrigOp_def,
    corthmBothIntOpGensepKernellsCommutativityOnly_sameDomain measurableSet_Icc]
  refine Filter.Eventually.of_forall fun r ↦ ?_
  have h00 := horth 0 0 (by decide) (by decide); have h01 := horth 0 1 (by decide) (by decide)
  have h02 := horth 0 2 (by decide) (by decide); have h03 := horth 0 3 (by decide) (by decide)
  have h10 := horth 1 0 (by decide) (by decide); have h12 := horth 1 2 (by decide) (by decide)
  have h13 := horth 1 3 (by decide) (by decide); have h20 := horth 2 0 (by decide) (by decide)
  have h21 := horth 2 1 (by decide) (by decide); have h23 := horth 2 3 (by decide) (by decide)
  have h30 := horth 3 0 (by decide) (by decide); have h31 := horth 3 1 (by decide) (by decide)
  have h32 := horth 3 2 (by decide) (by decide); have h33 := horth 3 3 (by decide) (by decide)
  have hL : ∀ u w : Fin 4,
      pairingQ volume (Set.Icc α₁ β₁) (ex1TrigLeft α β lamT m θB u) (ex1TrigRight lamS k w) =
        θB u * pairingQ volume (Set.Icc α₁ β₁)
          (ex1TrigBaseLeft α β lamT m u) (ex1TrigRight lamS k w) :=
    fun u w ↦ by rw [ex1TrigLeft_eq_smul, pairingQ_smul_left]
  have hR : ∀ u w : Fin 4,
      pairingQ volume (Set.Icc α₁ β₁) (ex1TrigRight lamS k u) (ex1TrigLeft α β lamT m θA w) =
        θA w * pairingQ volume (Set.Icc α₁ β₁)
          (ex1TrigBaseLeft α β lamT m w) (ex1TrigRight lamS k u) :=
    fun u w ↦ by rw [ex1TrigLeft_eq_smul, pairingQ_smul_right, pairingQ_comm]
  simp only [Fin.sum_univ_four, hL, hR, ex1TrigLeft_apply, h00, h01, h02, h03, h10, h12, h13,
    h20, h21, h23, h30, h31, h32, h33, mul_zero, zero_mul, add_zero, zero_add]
  ring

private theorem ex1TrigOp_active_pair {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ lamT lamS : ℝ} (hαβ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    {m k : Fin 4 → ℝ} (hm1 : m 1 / lamT = k 1 / lamS) (hm2 : m 2 / lamT = k 2 / lamS)
    (horth : ∀ i j : Fin 4, (i, j) ≠ (1, 1) → (i, j) ≠ (2, 2) →
      pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j) = 0)
    {δ : ℝ} {θA θB : Fin 4 → ℝ}
    (h1 : θA 1 = 0 ∨ θB 1 = 0 ∨
      (θA 1 = 1 / (δ * trigSigma2 α₁ β₁ (2 * Real.pi * m 1 / lamT)) ∧ δ ≠ 0 ∧
        trigSigma2 α₁ β₁ (2 * Real.pi * m 1 / lamT) ≠ 0))
    (h2 : θA 2 = 0 ∨ θB 2 = 0 ∨
      (θA 2 = 1 / (δ * trigSigma1 α₁ β₁ (2 * Real.pi * m 2 / lamT)) ∧ δ ≠ 0 ∧
        trigSigma1 α₁ β₁ (2 * Real.pi * m 2 / lamT) ≠ 0)) :
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB =
      δ • (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L
        (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L
          ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA)) ∧
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB =
      ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA := by
  refine ⟨ex1TrigOp_comp_eq_of_case1System
    ((ex1Case1System_iff_twoEqSystem hαβ hα hβ hm1 hm2 horth δ θA θB).mpr ⟨?_, ?_⟩),
    ex1TrigOp_comm_of_orth horth θA θB⟩
  · rcases h1 with h | h | ⟨h, hδ, hσ₂⟩
    · simp [h]
    · simp [h]
    · rw [h]; field_simp
  · rcases h2 with h | h | ⟨h, hδ, hσ₁⟩
    · simp [h]
    · simp [h]
    · rw [h]; field_simp

/-- Operator identities for Case 1 item 1: `θA 1 = 0`, `θA 2 = 0` implies `A ∘L B = 0`,
`δ • (B ∘L (A ∘L A)) = 0`, and `B ∘L A = 0`. -/
theorem ex1Case1_item1_ops {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ lamT lamS : ℝ} {m k : Fin 4 → ℝ}
    (horth : ∀ i j : Fin 4, (i, j) ≠ (1, 1) → (i, j) ≠ (2, 2) →
      pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j) = 0)
    (δ : ℝ) {θA θB : Fin 4 → ℝ} (hA1 : θA 1 = 0) (hA2 : θA 2 = 0) :
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB = 0 ∧
    δ • (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L
      (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L
        ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA)) = 0 ∧
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA = 0 :=
  ex1TrigOp_zero_pair horth δ (Or.inl hA1) (Or.inl hA2)

/-- Operator identities for Case 1 item 2: `θA 1 = 0`, `θB 2 = 0` implies `A ∘L B = 0`,
`δ • (B ∘L (A ∘L A)) = 0`, and `B ∘L A = 0`. -/
theorem ex1Case1_item2_ops {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ lamT lamS : ℝ} {m k : Fin 4 → ℝ}
    (horth : ∀ i j : Fin 4, (i, j) ≠ (1, 1) → (i, j) ≠ (2, 2) →
      pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j) = 0)
    (δ : ℝ) {θA θB : Fin 4 → ℝ} (hA1 : θA 1 = 0) (hB2 : θB 2 = 0) :
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB = 0 ∧
    δ • (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L
      (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L
        ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA)) = 0 ∧
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA = 0 :=
  ex1TrigOp_zero_pair horth δ (Or.inl hA1) (Or.inr hB2)

/-- Repaired operator identities for Case 1 item 3: `θA 1 = 0`, `θA 2 = 1 / (δ * σ₁)`, `δ ≠ 0`,
`σ₁ ≠ 0` implies `A ∘L B = δ • (B ∘L (A ∘L A))` and `A ∘L B = B ∘L A`. -/
theorem ex1Case1_item3_ops {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ lamT lamS : ℝ} (hαβ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    {m k : Fin 4 → ℝ} (hm1 : m 1 / lamT = k 1 / lamS) (hm2 : m 2 / lamT = k 2 / lamS)
    (horth : ∀ i j : Fin 4, (i, j) ≠ (1, 1) → (i, j) ≠ (2, 2) →
      pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j) = 0)
    {δ : ℝ} (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ (2 * Real.pi * m 2 / lamT) ≠ 0)
    {θA θB : Fin 4 → ℝ} (hA1 : θA 1 = 0)
    (hA2 : θA 2 = 1 / (δ * trigSigma1 α₁ β₁ (2 * Real.pi * m 2 / lamT))) :
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB =
      δ • (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L
        (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L
          ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA)) ∧
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB =
      ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA :=
  ex1TrigOp_active_pair hαβ hα hβ hm1 hm2 horth (Or.inl hA1) (Or.inr (Or.inr ⟨hA2, hδ, hσ₁⟩))

/-- Operator identities for Case 1 item 4: `θB 1 = 0`, `θA 2 = 0` implies `A ∘L B = 0`,
`δ • (B ∘L (A ∘L A)) = 0`, and `B ∘L A = 0`. -/
theorem ex1Case1_item4_ops {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ lamT lamS : ℝ} {m k : Fin 4 → ℝ}
    (horth : ∀ i j : Fin 4, (i, j) ≠ (1, 1) → (i, j) ≠ (2, 2) →
      pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j) = 0)
    (δ : ℝ) {θA θB : Fin 4 → ℝ} (hB1 : θB 1 = 0) (hA2 : θA 2 = 0) :
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB = 0 ∧
    δ • (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L
      (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L
        ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA)) = 0 ∧
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA = 0 :=
  ex1TrigOp_zero_pair horth δ (Or.inr hB1) (Or.inl hA2)

/-- Operator identities for Case 1 item 5: `θB 1 = 0`, `θB 2 = 0` implies `A ∘L B = 0`,
`δ • (B ∘L (A ∘L A)) = 0`, and `B ∘L A = 0`. -/
theorem ex1Case1_item5_ops {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ lamT lamS : ℝ} {m k : Fin 4 → ℝ}
    (horth : ∀ i j : Fin 4, (i, j) ≠ (1, 1) → (i, j) ≠ (2, 2) →
      pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j) = 0)
    (δ : ℝ) {θA θB : Fin 4 → ℝ} (hB1 : θB 1 = 0) (hB2 : θB 2 = 0) :
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB = 0 ∧
    δ • (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L
      (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L
        ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA)) = 0 ∧
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA = 0 :=
  ex1TrigOp_zero_pair horth δ (Or.inr hB1) (Or.inr hB2)

/-- Operator identities for Case 1 item 6: `θB 1 = 0`, `θA 2 = 1 / (δ * σ₁)`, `δ ≠ 0`, `σ₁ ≠ 0`
implies `A ∘L B = δ • (B ∘L (A ∘L A))` and `A ∘L B = B ∘L A`. -/
theorem ex1Case1_item6_ops {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ lamT lamS : ℝ} (hαβ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    {m k : Fin 4 → ℝ} (hm1 : m 1 / lamT = k 1 / lamS) (hm2 : m 2 / lamT = k 2 / lamS)
    (horth : ∀ i j : Fin 4, (i, j) ≠ (1, 1) → (i, j) ≠ (2, 2) →
      pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j) = 0)
    {δ : ℝ} (hδ : δ ≠ 0) (hσ₁ : trigSigma1 α₁ β₁ (2 * Real.pi * m 2 / lamT) ≠ 0)
    {θA θB : Fin 4 → ℝ} (hB1 : θB 1 = 0)
    (hA2 : θA 2 = 1 / (δ * trigSigma1 α₁ β₁ (2 * Real.pi * m 2 / lamT))) :
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB =
      δ • (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L
        (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L
          ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA)) ∧
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB =
      ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA :=
  ex1TrigOp_active_pair hαβ hα hβ hm1 hm2 horth
    (Or.inr (Or.inl hB1)) (Or.inr (Or.inr ⟨hA2, hδ, hσ₁⟩))

/-- Operator identities for Case 1 item 7: `θA 1 = 1 / (δ * σ₂)`, `θA 2 = 0`, `δ ≠ 0`, `σ₂ ≠ 0`
implies `A ∘L B = δ • (B ∘L (A ∘L A))` and `A ∘L B = B ∘L A`. -/
theorem ex1Case1_item7_ops {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ lamT lamS : ℝ} (hαβ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    {m k : Fin 4 → ℝ} (hm1 : m 1 / lamT = k 1 / lamS) (hm2 : m 2 / lamT = k 2 / lamS)
    (horth : ∀ i j : Fin 4, (i, j) ≠ (1, 1) → (i, j) ≠ (2, 2) →
      pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j) = 0)
    {δ : ℝ} (hδ : δ ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ (2 * Real.pi * m 1 / lamT) ≠ 0)
    {θA θB : Fin 4 → ℝ}
    (hA1 : θA 1 = 1 / (δ * trigSigma2 α₁ β₁ (2 * Real.pi * m 1 / lamT))) (hA2 : θA 2 = 0) :
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB =
      δ • (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L
        (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L
          ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA)) ∧
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB =
      ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA :=
  ex1TrigOp_active_pair hαβ hα hβ hm1 hm2 horth (Or.inr (Or.inr ⟨hA1, hδ, hσ₂⟩)) (Or.inl hA2)

/-- Operator identities for Case 1 item 8: `θA 1 = 1 / (δ * σ₂)`, `θB 2 = 0`, `δ ≠ 0`, `σ₂ ≠ 0`
implies `A ∘L B = δ • (B ∘L (A ∘L A))` and `A ∘L B = B ∘L A`. -/
theorem ex1Case1_item8_ops {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ lamT lamS : ℝ} (hαβ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    {m k : Fin 4 → ℝ} (hm1 : m 1 / lamT = k 1 / lamS) (hm2 : m 2 / lamT = k 2 / lamS)
    (horth : ∀ i j : Fin 4, (i, j) ≠ (1, 1) → (i, j) ≠ (2, 2) →
      pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j) = 0)
    {δ : ℝ} (hδ : δ ≠ 0) (hσ₂ : trigSigma2 α₁ β₁ (2 * Real.pi * m 1 / lamT) ≠ 0)
    {θA θB : Fin 4 → ℝ}
    (hA1 : θA 1 = 1 / (δ * trigSigma2 α₁ β₁ (2 * Real.pi * m 1 / lamT))) (hB2 : θB 2 = 0) :
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB =
      δ • (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L
        (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L
          ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA)) ∧
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB =
      ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA :=
  ex1TrigOp_active_pair hαβ hα hβ hm1 hm2 horth
    (Or.inr (Or.inr ⟨hA1, hδ, hσ₂⟩)) (Or.inr (Or.inl hB2))

/-- Operator identities for Case 1 item 9: `θA 1 = 1 / (δ * σ₂)`, `θA 2 = 1 / (δ * σ₁)`,
`δ ≠ 0`, `σ₁ ≠ 0`, `σ₂ ≠ 0` implies `A ∘L B = δ • (B ∘L (A ∘L A))` and `A ∘L B = B ∘L A`. -/
theorem ex1Case1_item9_ops {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ lamT lamS : ℝ} (hαβ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    {m k : Fin 4 → ℝ} (hm1 : m 1 / lamT = k 1 / lamS) (hm2 : m 2 / lamT = k 2 / lamS)
    (horth : ∀ i j : Fin 4, (i, j) ≠ (1, 1) → (i, j) ≠ (2, 2) →
      pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m i) (ex1TrigRight lamS k j) = 0)
    {δ : ℝ} (hδ : δ ≠ 0)
    (hσ₁ : trigSigma1 α₁ β₁ (2 * Real.pi * m 2 / lamT) ≠ 0)
    (hσ₂ : trigSigma2 α₁ β₁ (2 * Real.pi * m 1 / lamT) ≠ 0)
    {θA θB : Fin 4 → ℝ}
    (hA1 : θA 1 = 1 / (δ * trigSigma2 α₁ β₁ (2 * Real.pi * m 1 / lamT)))
    (hA2 : θA 2 = 1 / (δ * trigSigma1 α₁ β₁ (2 * Real.pi * m 2 / lamT))) :
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB =
      δ • (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L
        (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L
          ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA)) ∧
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB =
      ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA :=
  ex1TrigOp_active_pair hαβ hα hβ hm1 hm2 horth
    (Or.inr (Or.inr ⟨hA1, hδ, hσ₂⟩)) (Or.inr (Or.inr ⟨hA2, hδ, hσ₁⟩))

/-- Counterexample on `Lp ℝ 2 volume` showing Case 1 item 3 need not satisfy `A ∘L B = 0`: with
`[α, β] = [α₁, β₁] = [0, 1]`, `lamT = lamS = 1`, `m = ![1, 2, 3, 4]`, `k = ![5, 2, 3, 6]`,
`δ = 1`, `θA = ![0, 0, 1 / σ₁, 0]`, `θB = ![0, 0, 1, 0]`, all orthogonality and item 3 hypotheses
hold, yet `A ∘L B ≠ 0`, `B ∘L A ≠ 0`, and `δ • (B ∘L (A ∘L A)) ≠ 0`. -/
theorem ex1Case1Item3_counterexample_nonzero :
    let m : Fin 4 → ℝ := ![1, 2, 3, 4]
    let k : Fin 4 → ℝ := ![5, 2, 3, 6]
    let σ₁ := trigSigma1 0 1 (2 * Real.pi * m 2 / 1)
    let σ₂ := trigSigma2 0 1 (2 * Real.pi * m 1 / 1)
    let θA : Fin 4 → ℝ := ![0, 0, 1 / (1 * σ₁), 0]
    let θB : Fin 4 → ℝ := ![0, 0, 1, 0]
    let A := ex1TrigOp 2 2 0 1 0 1 1 1 m k θA
    let B := ex1TrigOp 2 2 0 1 0 1 1 1 m k θB
    (∀ i j : Fin 4, (i, j) ≠ (1, 1) → (i, j) ≠ (2, 2) →
      pairingQ volume (Set.Icc (0 : ℝ) 1) (ex1TrigBaseLeft 0 1 1 m i) (ex1TrigRight 1 k j) = 0) ∧
    σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θA 1 = 0 ∧ θA 2 = 1 / (1 * σ₁) ∧
    A ∘L B = (1 : ℝ) • (B ∘L (A ∘L A)) ∧ A ∘L B = B ∘L A ∧ A ∘L B ≠ 0 := by
  dsimp only
  let m : Fin 4 → ℝ := ![1, 2, 3, 4]; let k : Fin 4 → ℝ := ![5, 2, 3, 6]
  let mZ : Fin 4 → ℤ := ![1, 2, 3, 4]; let kZ : Fin 4 → ℤ := ![5, 2, 3, 6]
  have hmZ : ∀ i : Fin 4, m i = mZ i := fun i ↦ by fin_cases i <;> norm_num [m, mZ]
  have hkZ : ∀ j : Fin 4, k j = kZ j := fun j ↦ by fin_cases j <;> norm_num [k, kZ]
  set σ₁ := trigSigma1 0 1 (2 * Real.pi * m 2 / 1)
  set σ₂ := trigSigma2 0 1 (2 * Real.pi * m 1 / 1)
  set θA : Fin 4 → ℝ := ![0, 0, 1 / (1 * σ₁), 0]
  set θB : Fin 4 → ℝ := ![0, 0, 1, 0]
  have hm2_val : m 2 = 3 := rfl
  have hk2_val : k 2 = 3 := rfl
  have hm2 : 2 * Real.pi * m 2 / 1 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by norm_num [hm2_val]))
      one_ne_zero
  have hσ₁_pos : 0 < σ₁ := trigSigma1_pos (by norm_num : (0 : ℝ) < 1) hm2
  have hσ₂_pos : 0 < σ₂ := trigSigma2_pos (by norm_num : (0 : ℝ) < 1) _
  have horth : ∀ i j : Fin 4, (i, j) ≠ (1, 1) → (i, j) ≠ (2, 2) →
      pairingQ volume (Set.Icc (0 : ℝ) 1) (ex1TrigBaseLeft 0 1 1 m i) (ex1TrigRight 1 k j) = 0 := by
    intro i j h11 h22
    refine ex1Pairing_offDiag_eq_zero (by norm_num) le_rfl le_rfl one_ne_zero one_ne_zero m k
      ?_ ?_ ⟨mZ i - kZ j, by rw [hmZ i, hkZ j]; push_cast; ring⟩
      ⟨mZ i + kZ j, by rw [hmZ i, hkZ j]; push_cast; ring⟩
    · intro h; rw [div_one, div_one, hmZ i, hkZ j] at h
      have hz : mZ i = kZ j := Int.cast_injective h
      revert hz h11 h22
      fin_cases i <;> fin_cases j <;> decide
    · intro h; rw [div_one, div_one, hmZ i, hkZ j, ← Int.cast_neg] at h
      have hz : mZ i = -kZ j := Int.cast_injective h
      revert hz h11 h22
      fin_cases i <;> fin_cases j <;> decide
  have hops := ex1Case1_item3_ops (p := 2) (q := 2) (α := 0) (β := 1) (α₁ := 0) (β₁ := 1)
    (lamT := 1) (lamS := 1) (m := m) (k := k) (δ := 1) (θA := θA) (θB := θB)
    (by norm_num) le_rfl le_rfl (by simp [m, k]) (by simp [m, k]) horth one_ne_zero hσ₁_pos.ne'
    rfl rfl
  refine ⟨horth, hσ₁_pos.ne', hσ₂_pos.ne', rfl, rfl, hops.1, hops.2, ?_⟩
  intro hAB0
  have hmem_x : MemLp ((Set.Icc (0 : ℝ) 1).indicator (ex1TrigRight 1 k 2)) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
      (ex1TrigRight_memLp 2 0 1 1 k 2)
  let x : Lp ℝ 2 volume := hmem_x.toLp _
  have hx_ae : (x : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] ex1TrigRight 1 k 2 := by
    filter_upwards [ae_restrict_of_ae (MemLp.coeFn_toLp hmem_x),
      ae_restrict_mem measurableSet_Icc] with s hs hsIcc
    rw [hs, Set.indicator_of_mem hsIcc]
  have hc2 : ex1TrigRight 1 k 2 = fun s ↦ Real.sin ((2 * Real.pi * m 2 / 1) * s) := by
    ext s; simp only [ex1TrigRight_apply, show ¬ (2 : Fin 4).1 < 2 by decide, ↓reduceIte,
      hm2_val, hk2_val]; congr 1; ring
  have hqx : pairingQ volume (Set.Icc (0 : ℝ) 1) (ex1TrigRight 1 k 2) x = σ₁ := by
    rw [pairingQ_congr_ae_right _ _ _ hx_ae, hc2, pairingQ_trig_sin_sq (by norm_num : (0 : ℝ) ≤ 1)]
  have hd2 : pairingQ volume (Set.Icc (0 : ℝ) 1) (ex1TrigRight 1 k 2)
      (ex1TrigLeft 0 1 1 m θB 2) = σ₁ := by
    rw [ex1TrigLeft_eq_smul, pairingQ_smul_right, pairingQ_comm,
      pairingQ_ex1Diag2 (by norm_num) le_rfl le_rfl (by simp [m, k])]
    simp [θB, σ₁]
  have hB0 : ∀ r, pairingQ volume (Set.Icc (0 : ℝ) 1) (ex1TrigRight 1 k r)
      (ex1TrigLeft 0 1 1 m θB 0) = 0 := fun r ↦ by
    rw [ex1TrigLeft_eq_smul, pairingQ_smul_right]; simp [θB]
  have hB1 : ∀ r, pairingQ volume (Set.Icc (0 : ℝ) 1) (ex1TrigRight 1 k r)
      (ex1TrigLeft 0 1 1 m θB 1) = 0 := fun r ↦ by
    rw [ex1TrigLeft_eq_smul, pairingQ_smul_right]; simp [θB]
  have hB3 : ∀ r, pairingQ volume (Set.Icc (0 : ℝ) 1) (ex1TrigRight 1 k r)
      (ex1TrigLeft 0 1 1 m θB 3) = 0 := fun r ↦ by
    rw [ex1TrigLeft_eq_smul, pairingQ_smul_right]; simp [θB]
  have hzero_ae : (((ex1TrigOp 2 2 0 1 0 1 1 1 m k θA ∘L
      ex1TrigOp 2 2 0 1 0 1 1 1 m k θB) x : Lp ℝ 2 volume) : ℝ → ℝ) =ᵐ[volume] 0 := by
    rw [hAB0, zero_apply]; exact Lp.coeFn_zero ℝ 2 volume
  have hae_sin : (fun t ↦ σ₁ * Real.sin ((2 * Real.pi * m 2 / 1) * t) +
      0 * Real.cos ((2 * Real.pi * m 2 / 1) * t)) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] 0 := by
    filter_upwards [ae_restrict_of_ae (coeFn_sepIntOp_comp_sum (ex1TrigLeft_memLp 2 0 1 1 m θA)
        (ex1TrigRight_memLp 2 0 1 1 k) (ex1TrigLeft_memLp 2 0 1 1 m θB)
        (ex1TrigRight_memLp 2 0 1 1 k) x),
      ae_restrict_of_ae hzero_ae, ae_restrict_mem measurableSet_Icc] with t ht hz htIcc
    change ((ex1TrigOp 2 2 0 1 0 1 1 1 m k θA ∘L ex1TrigOp 2 2 0 1 0 1 1 1 m k θB) x : ℝ → ℝ) t =
      0 at hz
    rw [ex1TrigOp_def, ex1TrigOp_def, ht] at hz
    have hA0 : θA 0 = 0 := rfl; have hA1 : θA 1 = 0 := rfl; have hA3 : θA 3 = 0 := rfl
    have hA2 : θA 2 = 1 / (1 * σ₁) := rfl
    simp only [Fin.sum_univ_four, ex1TrigLeft_apply, hA0, hA1, hA2, hA3, hB0, hB1, hB3, hd2, hqx,
      ex1TrigBaseLeft_apply, Set.indicator_of_mem htIcc, one_mul,
      show (2 : Fin 4).1 % 2 = 0 by decide, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add]
      at hz
    simp only [Pi.zero_apply, zero_mul, add_zero]
    have hne : σ₁ ≠ 0 := hσ₁_pos.ne'
    have h1 : 1 / σ₁ * Real.sin (2 * Real.pi * m 2 * t / 1) * σ₁ * σ₁ =
        σ₁ * Real.sin ((2 * Real.pi * m 2 / 1) * t) := by
      rw [show 2 * Real.pi * m 2 * t / 1 = (2 * Real.pi * m 2 / 1) * t by ring]
      field_simp
    rw [← h1, hz]
  exact hσ₁_pos.ne' (eq_zero_of_ae_sin_cos_eq_zero_on_Icc (by norm_num : (0 : ℝ) < 1) hm2 hae_sin).1

end ExampleOneCaseOneSolutions

/-! ### Section 2: Example 2 multi-parameter 3-index trigonometric operators -/

section ExampleTwoOperators

private def finTwoArrowEquiv (ι : Type*) : (Fin 2 → ι) ≃ ι × ι where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private theorem ae_prod_restrict_sdiff_self {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (G : Set X) (P : X × X → Prop) :
    ∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G \ G))), P p := by
  simp [Filter.Eventually]

/-- Left basis factors $a_{i, l}(t) = b_{i, l}(t)$ in Example 2 (0-indexed `l : Fin 4` for
1-based $l = 1, 2, 3, 4$): `I_{[α, β]}(t) * sin(2π m_i t / lamT)` for `l ∈ {0, 2}` and
`I_{[α, β]}(t) * cos(2π m_i t / lamT)` for `l ∈ {1, 3}`. -/
def ex2TrigLeft {l₁ : ℕ} (α β lamT : ℝ) (m : Fin l₁ → ℝ) (i : Fin l₁) (l : Fin 4) (t : ℝ) : ℝ :=
  (Set.Icc α β).indicator (fun _ ↦ 1) t *
    if l.1 % 2 = 0 then Real.sin (2 * Real.pi * m i * t / lamT)
    else Real.cos (2 * Real.pi * m i * t / lamT)

/-- Unapplied definitional equality for `ex2TrigLeft`. -/
theorem ex2TrigLeft_def {l₁ : ℕ} (α β lamT : ℝ) (m : Fin l₁ → ℝ) (i : Fin l₁) (l : Fin 4) :
    ex2TrigLeft α β lamT m i l = fun t ↦
      (Set.Icc α β).indicator (fun _ ↦ 1) t *
        if l.1 % 2 = 0 then Real.sin (2 * Real.pi * m i * t / lamT)
        else Real.cos (2 * Real.pi * m i * t / lamT) := by rfl

/-- Pointwise evaluation formula for `ex2TrigLeft`. -/
@[simp]
theorem ex2TrigLeft_apply {l₁ : ℕ} (α β lamT : ℝ) (m : Fin l₁ → ℝ) (i : Fin l₁) (l : Fin 4)
    (t : ℝ) :
    ex2TrigLeft α β lamT m i l t =
      (Set.Icc α β).indicator (fun _ ↦ 1) t *
        if l.1 % 2 = 0 then Real.sin (2 * Real.pi * m i * t / lamT)
        else Real.cos (2 * Real.pi * m i * t / lamT) := by rfl

/-- Right basis factors $c_{j, l}(s) = e_{j, l}(s)$ in Example 2 (0-indexed `l : Fin 4` for
1-based $l = 1, 2, 3, 4$): `cos(2π k_j s / lamS)` for `l ∈ {0, 1}` and `sin(2π k_j s / lamS)` for
`l ∈ {2, 3}`. -/
def ex2TrigRight {l₂ : ℕ} (lamS : ℝ) (k : Fin l₂ → ℝ) (j : Fin l₂) (l : Fin 4) (s : ℝ) : ℝ :=
  if l.1 < 2 then Real.cos (2 * Real.pi * k j * s / lamS)
  else Real.sin (2 * Real.pi * k j * s / lamS)

/-- Unapplied definitional equality for `ex2TrigRight`. -/
theorem ex2TrigRight_def {l₂ : ℕ} (lamS : ℝ) (k : Fin l₂ → ℝ) (j : Fin l₂) (l : Fin 4) :
    ex2TrigRight lamS k j l = fun s ↦
      if l.1 < 2 then Real.cos (2 * Real.pi * k j * s / lamS)
      else Real.sin (2 * Real.pi * k j * s / lamS) := by rfl

/-- Pointwise evaluation formula for `ex2TrigRight`. -/
@[simp]
theorem ex2TrigRight_apply {l₂ : ℕ} (lamS : ℝ) (k : Fin l₂ → ℝ) (j : Fin l₂) (l : Fin 4) (s : ℝ) :
    ex2TrigRight lamS k j l s =
      if l.1 < 2 then Real.cos (2 * Real.pi * k j * s / lamS)
      else Real.sin (2 * Real.pi * k j * s / lamS) := by rfl

/-- Three-index coefficient tensor $\gamma^{i, j, l}$ in Example 2, dispatching `l = 0, 1, 2, 3`
to `θ i j`, `πCoeff i j`, `ν i j`, `ς i j`. -/
def ex2Gamma {l₁ l₂ : ℕ} (θ πCoeff ν ς : Fin l₁ → Fin l₂ → ℝ)
    (i : Fin l₁) (j : Fin l₂) (l : Fin 4) : ℝ :=
  match l with
  | ⟨0, _⟩ => θ i j
  | ⟨1, _⟩ => πCoeff i j
  | ⟨2, _⟩ => ν i j
  | ⟨3, _⟩ => ς i j

/-- Definitional unfolding lemma for `ex2Gamma`. -/
theorem ex2Gamma_def {l₁ l₂ : ℕ} (θ πCoeff ν ς : Fin l₁ → Fin l₂ → ℝ)
    (i : Fin l₁) (j : Fin l₂) (l : Fin 4) :
    ex2Gamma θ πCoeff ν ς i j l =
      match l with
      | ⟨0, _⟩ => θ i j
      | ⟨1, _⟩ => πCoeff i j
      | ⟨2, _⟩ => ν i j
      | ⟨3, _⟩ => ς i j := by rfl

/-- `ex2TrigLeft α β lamT m i l` belongs to `L^p(ℝ, volume)` for every `p : ℝ≥0∞`. -/
theorem ex2TrigLeft_memLp {l₁ : ℕ} (p : ℝ≥0∞) (α β lamT : ℝ) (m : Fin l₁ → ℝ)
    (i : Fin l₁) (l : Fin 4) :
    MemLp (ex2TrigLeft α β lamT m i l) p volume := by
  rw [ex2TrigLeft_def]
  refine memLp_indicator_mul_of_continuousOn_Icc (Continuous.continuousOn ?_) p
  by_cases h : l.1 % 2 = 0 <;> simp only [h, ↓reduceIte]
  · exact Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const lamT)
  · exact Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const lamT)

/-- `ex2TrigRight lamS k j l` belongs to `L^q(volume.restrict [α₁, β₁])` for every `q : ℝ≥0∞`. -/
theorem ex2TrigRight_memLp {l₂ : ℕ} (q : ℝ≥0∞) (α₁ β₁ lamS : ℝ) (k : Fin l₂ → ℝ)
    (j : Fin l₂) (l : Fin 4) :
    MemLp (ex2TrigRight lamS k j l) q (volume.restrict (Set.Icc α₁ β₁)) := by
  rw [ex2TrigRight_def]
  refine memLp_of_continuousOn_Icc (Continuous.continuousOn ?_) q
  by_cases h : l.1 < 2 <;> simp only [h, ↓reduceIte]
  · exact Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const lamS)
  · exact Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const lamS)

/-- Multi-parameter 3-index trigonometric separable integral operator in Example 2 defined via
`sepIntOp3` on `Fin l₁ × Fin l₂ × Fin 4`. -/
def ex2TrigOp3 {l₁ l₂ : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (α β α₁ β₁ lamT lamS : ℝ) (m : Fin l₁ → ℝ) (k : Fin l₂ → ℝ)
    (θ πCoeff ν ς : Fin l₁ → Fin l₂ → ℝ) :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  sepIntOp3 (Set.Icc α₁ β₁) (ex2Gamma θ πCoeff ν ς)
    (ex2TrigLeft_memLp p α β lamT m) (ex2TrigRight_memLp q α₁ β₁ lamS k)

/-- Definitional unfolding lemma for `ex2TrigOp3`. -/
theorem ex2TrigOp3_def {l₁ l₂ : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (α β α₁ β₁ lamT lamS : ℝ) (m : Fin l₁ → ℝ) (k : Fin l₂ → ℝ)
    (θ πCoeff ν ς : Fin l₁ → Fin l₂ → ℝ) :
    ex2TrigOp3 p q α β α₁ β₁ lamT lamS m k θ πCoeff ν ς =
      sepIntOp3 (Set.Icc α₁ β₁) (ex2Gamma θ πCoeff ν ς)
        (ex2TrigLeft_memLp p α β lamT m) (ex2TrigRight_memLp q α₁ β₁ lamS k) := by rfl

/-- Evaluation of `ex2TrigOp3` on `x : Lp ℝ p volume`. -/
@[simp]
theorem ex2TrigOp3_apply {l₁ l₂ : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (α β α₁ β₁ lamT lamS : ℝ) (m : Fin l₁ → ℝ) (k : Fin l₂ → ℝ)
    (θ πCoeff ν ς : Fin l₁ → Fin l₂ → ℝ) (x : Lp ℝ p volume) :
    ex2TrigOp3 p q α β α₁ β₁ lamT lamS m k θ πCoeff ν ς x =
      sepIntOp3 (Set.Icc α₁ β₁) (ex2Gamma θ πCoeff ν ς)
        (ex2TrigLeft_memLp p α β lamT m) (ex2TrigRight_memLp q α₁ β₁ lamS k) x := by rfl

/-- Almost-everywhere integral action of `ex2TrigOp3` matching the four-double-sum display in
Example 2. -/
theorem coeFn_ex2TrigOp3 {l₁ l₂ : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (α β α₁ β₁ lamT lamS : ℝ) (m : Fin l₁ → ℝ) (k : Fin l₂ → ℝ)
    (θ πCoeff ν ς : Fin l₁ → Fin l₂ → ℝ) (x : Lp ℝ p volume) :
    ((ex2TrigOp3 p q α β α₁ β₁ lamT lamS m k θ πCoeff ν ς x : Lp ℝ p volume) : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ ∫ s in Set.Icc α₁ β₁,
        ((∑ i : Fin l₁, ∑ j : Fin l₂,
            θ i j * (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
              Real.sin (2 * Real.pi * m i * t / lamT) *
              Real.cos (2 * Real.pi * k j * s / lamS)) +
         (∑ i : Fin l₁, ∑ j : Fin l₂,
            πCoeff i j * (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
              Real.cos (2 * Real.pi * m i * t / lamT) *
              Real.cos (2 * Real.pi * k j * s / lamS)) +
         (∑ i : Fin l₁, ∑ j : Fin l₂,
            ν i j * (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
              Real.sin (2 * Real.pi * m i * t / lamT) *
              Real.sin (2 * Real.pi * k j * s / lamS)) +
         (∑ i : Fin l₁, ∑ j : Fin l₂,
            ς i j * (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
              Real.cos (2 * Real.pi * m i * t / lamT) *
              Real.sin (2 * Real.pi * k j * s / lamS))) * x s ∂volume := by
  rw [ex2TrigOp3_apply]
  filter_upwards [coeFn_sepIntOp3 (Set.Icc α₁ β₁) (ex2Gamma θ πCoeff ν ς)
    (ex2TrigLeft_memLp p α β lamT m) (ex2TrigRight_memLp q α₁ β₁ lamS k) x] with t ht
  rw [ht]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only; congr 1
  simp_rw [Fin.sum_univ_four]
  simp only [Finset.sum_add_distrib, ex2Gamma_def, ex2TrigLeft_apply, ex2TrigRight_apply,
    show (0 : Fin 4).1 = 0 from rfl, show (1 : Fin 4).1 = 1 from rfl,
    show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl]
  norm_num only [↓reduceIte]
  simp_rw [← mul_assoc]

/-- Example 2 $A B = \delta B A^2$ 3-index kernel characterization on `G_A = G_B = Set.Icc α₁ β₁`,
derived from `thmBothIntOPSupGenSeptedKernels`. -/
theorem ex2TrigOp3_comp_eq_smul_comp_sq_iff {d₁ d₂ : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] (α β α₁ β₁ lamT lamS : ℝ)
    (m : Fin d₁ → ℝ) (k : Fin d₂ → ℝ) (δ : ℝ)
    (θA πA νA ςA θB πB νB ςB : Fin d₁ → Fin d₂ → ℝ) :
    let A := ex2TrigOp3 p q α β α₁ β₁ lamT lamS m k θA πA νA ςA
    let B := ex2TrigOp3 p q α β α₁ β₁ lamT lamS m k θB πB νB ςB
    let γA := ex2Gamma θA πA νA ςA
    let γB := ex2Gamma θB πB νB ςB
    let a := ex2TrigLeft α β lamT m
    let c := ex2TrigRight lamS k
    (A ∘L B = δ • (B ∘L (A ∘L A))) ↔
      ∀ᵐ r : ℝ × ℝ ∂(volume.prod (volume.restrict (Set.Icc α₁ β₁))),
        (∑ i : Fin d₁, ∑ j : Fin d₂, ∑ l : Fin 4,
          ∑ u : Fin d₁, ∑ w : Fin d₂, ∑ r₀ : Fin 4,
            γA i j l * γB u w r₀ * a i l r.1 *
              pairingQ volume (Set.Icc α₁ β₁) (c j l) (a u r₀) * c w r₀ r.2) =
        (∑ u : Fin d₁, ∑ w : Fin d₂, ∑ r₀ : Fin 4,
          ∑ i₁ : Fin d₁, ∑ j₁ : Fin d₂, ∑ l₁ : Fin 4,
          ∑ i₂ : Fin d₁, ∑ j₂ : Fin d₂, ∑ l₂ : Fin 4,
            δ * pairingQ volume (Set.Icc α₁ β₁) (a i₂ l₂) (c j₁ l₁) *
              γB u w r₀ * γA i₁ j₁ l₁ * γA i₂ j₂ l₂ *
              pairingQ volume (Set.Icc α₁ β₁) (c w r₀) (a i₁ l₁) *
              a u r₀ r.1 * c j₂ l₂ r.2) := by
  dsimp only
  rw [ex2TrigOp3_def, ex2TrigOp3_def]
  set A := sepIntOp3 (Set.Icc α₁ β₁) (ex2Gamma θA πA νA ςA)
    (ex2TrigLeft_memLp p α β lamT m) (ex2TrigRight_memLp q α₁ β₁ lamS k)
  set B := sepIntOp3 (Set.Icc α₁ β₁) (ex2Gamma θB πB νB ςB)
    (ex2TrigLeft_memLp p α β lamT m) (ex2TrigRight_memLp q α₁ β₁ lamS k)
  let δseq : ℕ → ℝ := fun j ↦ if j = 2 then δ else 0
  have hpoly : ∑ j ∈ Finset.range 3, Polynomial.monomial j (δseq j) = Polynomial.monomial 2 δ := by
    simp [Finset.sum_range_succ, δseq]
  rw [← comp_aeval_monomial_two_eq A B δ, ← hpoly,
    thmBothIntOPSupGenSeptedKernels measurableSet_Icc measurableSet_Icc
      (ex2Gamma θA πA νA ςA) (ex2TrigLeft_memLp p α β lamT m) (ex2TrigRight_memLp q α₁ β₁ lamS k)
      (ex2Gamma θB πB νB ςB) (ex2TrigLeft_memLp p α β lamT m) (ex2TrigRight_memLp q α₁ β₁ lamS k)
      2 δseq,
    Set.inter_self]
  simp only [ae_prod_restrict_sdiff_self, and_true]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun r ↦ ?_)
  have hlhs : -(∑ u : Fin d₁, ∑ w : Fin d₂, ∑ r₀ : Fin 4,
      δseq 0 * ex2Gamma θB πB νB ςB u w r₀ * ex2TrigLeft α β lamT m u r₀ r.1 *
        ex2TrigRight lamS k w r₀ r.2) = 0 := by simp [δseq]
  rw [hlhs, zero_add]
  refine eq_iff_eq_cancel_left.mpr (Finset.sum_congr rfl fun u _ ↦
    Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun r₀ _ ↦ ?_)
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have hj0 : (∑ idx : Fin 1 → Fin d₁ × Fin d₂ × Fin 4,
      δseq 1 * iterGamma3 volume (Set.Icc α₁ β₁) (ex2TrigLeft α β lamT m) (ex2TrigRight lamS k)
        0 idx * ex2Gamma θB πB νB ςB u w r₀ *
        (∏ v : Fin 1, ex2Gamma θA πA νA ςA (idx v).1 (idx v).2.1 (idx v).2.2) *
        pairingQ volume (Set.Icc α₁ β₁) (ex2TrigRight lamS k w r₀)
          (ex2TrigLeft α β lamT m (idx 0).1 (idx 0).2.2) *
        ex2TrigLeft α β lamT m u r₀ r.1 *
        ex2TrigRight lamS k (idx (Fin.last 0)).2.1 (idx (Fin.last 0)).2.2 r.2) = 0 := by
    simp [δseq]
  rw [hj0, zero_add]
  trans (∑ p₁ : Fin d₁ × Fin d₂ × Fin 4, ∑ p₂ : Fin d₁ × Fin d₂ × Fin 4,
    δ * pairingQ volume (Set.Icc α₁ β₁) (ex2TrigLeft α β lamT m p₂.1 p₂.2.2)
          (ex2TrigRight lamS k p₁.2.1 p₁.2.2) *
        ex2Gamma θB πB νB ςB u w r₀ *
        ex2Gamma θA πA νA ςA p₁.1 p₁.2.1 p₁.2.2 *
        ex2Gamma θA πA νA ςA p₂.1 p₂.2.1 p₂.2.2 *
        pairingQ volume (Set.Icc α₁ β₁) (ex2TrigRight lamS k w r₀)
          (ex2TrigLeft α β lamT m p₁.1 p₁.2.2) *
        ex2TrigLeft α β lamT m u r₀ r.1 *
        ex2TrigRight lamS k p₂.2.1 p₂.2.2 r.2)
  · rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (finTwoArrowEquiv (Fin d₁ × Fin d₂ × Fin 4)) _ _ fun idx ↦ ?_
    simp only [finTwoArrowEquiv, Equiv.coe_fn_mk, δseq, ↓reduceIte, iterGamma3_succ,
      iterGamma3_zero, one_mul]
    rw [Fin.prod_univ_two]
    change δ * pairingQ volume (Set.Icc α₁ β₁)
        (ex2TrigLeft α β lamT m (idx 1).1 (idx 1).2.2)
        (ex2TrigRight lamS k (idx 0).2.1 (idx 0).2.2) *
      ex2Gamma θB πB νB ςB u w r₀ *
      (ex2Gamma θA πA νA ςA (idx 0).1 (idx 0).2.1 (idx 0).2.2 *
        ex2Gamma θA πA νA ςA (idx 1).1 (idx 1).2.1 (idx 1).2.2) *
      pairingQ volume (Set.Icc α₁ β₁) (ex2TrigRight lamS k w r₀)
        (ex2TrigLeft α β lamT m (idx 0).1 (idx 0).2.2) *
      ex2TrigLeft α β lamT m u r₀ r.1 *
      ex2TrigRight lamS k (idx 1).2.1 (idx 1).2.2 r.2 = _
    ring
  · simp_rw [Fintype.sum_prod_type]

end ExampleTwoOperators

end Papers.arxiv_2305_04144
