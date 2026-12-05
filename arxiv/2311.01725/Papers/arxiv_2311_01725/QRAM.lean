module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingsheng Ying, Zhicheng Zhang, "Quantum
   Recursive Programming with Quantum Case Statements", arXiv:2311.01725,
   https://arxiv.org/abs/2311.01725. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01725.QuantumArrays
public import Papers.arxiv_2311_01725.ControlledUnitary

import Mathlib.Tactic.FinCases

/-!
# Recursive Quantum Random-Access Memory (QRAM / QRAQM, Section 6.3.3, Example 6.3)

This module formalizes Section 6.3.3 (Example 6.3) of Ying and Zhang,
*Quantum Recursive Programming with Quantum Case Statements* (`arXiv:2311.01725`):

* **Disjoint address and data registers**: embeds address qubits `q_a[1:n]` at negative indices
  `addrQubit k = -k` and data qubits `q_D[0:2^n-1]` at nonnegative indices `dataQubit d = d`,
  forming the variable set `qramVars n = Finset.Icc (-n) (2^n - 1)`.
* **Permutation unitaries**: `permUnitary e` lifts any permutation of configurations cleanly to
  `Matrix.unitaryGroup`, with `permUnitary_mul` and `permUnitary_one`.
* **Literal Example 6.3 divide-and-conquer program `U(l, r, k)` (`main.tex:414–424`)**:
  formalizes the exact `RQC⁺⁺` program from Example 6.3 (`qramLiteralEnv n`) using floor
  midpoint `m := (l + r) / 2` and `SWAP[q_D[l], q_D[m + 1]]`.
  * Proves full operational termination and exact semantics for all `n : ℕ`
    (`example63_literal_qram_multiStep`): `U(0, 2^n - 1, 1)` applies the exact tree-swap
    permutation `qramTreePerm 0 n j`, ALWAYS moves the addressed datum `D[j]` into slot
    `q_D[0]` (`example63_literal_qram_slot0_readout`), and agrees with Equation (17) for `j ∈
    {0, 1}` (`example63_literal_qram_agrees_zero_one`).
* **Counterexample to literal Equation (17) (`main.tex:408,414–424`)**:
  `example63_literal_qram_ne_eq_qram` proves that at `n = 2`, address `j = 2`, literal
  `U(0, 3, 1)` maps `|2⟩|1, 0, 0, 0⟩` to `|2⟩|0, 0, 1, 0⟩` (swapping `q_D[0]` and `q_D[2]`),
  whereas Equation (17) specifies the cyclic prefix shift `|2⟩|0, 1, 0, 0⟩`.
* **Repaired recursive cyclic-shift QRAQM in `RQC⁺⁺` (`qramRepairedEnv n`)**:
  replaces `SWAP[q_D[l], q_D[m + 1]]` with a recursive cyclic right-shift `ShiftRight(l, m + 1)`,
  and proves `example63_repaired_qram_multiStep`: for all `n : ℕ`, `U_cyc(0, 2^n - 1, 1)`
  literally implements Equation (17) (`|j⟩|D[0:N]⟩ ↦ |j⟩|D[j]⟩|D[0:j-1]⟩|D[j+1:N]⟩`).

## Main definitions

* `Papers.arxiv_2311_01725.addrQubit`, `dataQubit`, `qramVars`: address and data registers.
* `Papers.arxiv_2311_01725.qramTreePerm`, `qramEqShiftPerm`: tree-swap permutation executed
  by literal Example 6.3 and cyclic prefix-shift permutation specified by Equation (17).
* `Papers.arxiv_2311_01725.qramLiteralEnv`, `qramRepairedEnv`: literal and repaired `RQC⁺⁺`
  procedure environments for Example 6.3.

## Main results

* `Papers.arxiv_2311_01725.example63_literal_qram_multiStep`,
  `example63_literal_qram_slot0_readout`, `example63_literal_qram_agrees_zero_one`: exact
  characterization of literal `U(0, 2^n - 1, 1)` for all `n`.
* `Papers.arxiv_2311_01725.example63_literal_qram_ne_eq_qram`: counterexample showing literal
  `U(0, 3, 1)` differs from Equation (17) at `n = 2, j = 2`.
* `Papers.arxiv_2311_01725.example63_repaired_qram_multiStep`: full operational proof that the
  repaired recursive `RQC⁺⁺` program literally realizes Equation (17) for all `n`.
-/

public section

namespace Papers.arxiv_2311_01725

open scoped BigOperators Matrix
open Cslib.Quantum

private lemma qram_ite_true_of {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)

private lemma qram_ite_false_of {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬P) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)

/-! ### Address/Data Registers and Configuration Permutation Unitaries -/

/-- Address qubit `q_a[k]` (`1 ≤ k ≤ n`) encoded at negative index `-k`. -/
public abbrev addrQubit (k : ℤ) : ℤ := -k

/-- Data qubit `q_D[d]` (`0 ≤ d < 2^n`) encoded at nonnegative index `d`. -/
public abbrev dataQubit (d : ℤ) : ℤ := d

/-- Combined variable set `q_a[1:n] ∪ q_D[0:2^n - 1]` for `n`-bit QRAM. -/
public abbrev qramVars (n : ℕ) : Finset ℤ :=
  Finset.Icc (-(n : ℤ)) (((2 ^ n : ℕ) : ℤ) - 1)

/-- Address qubit `q_a[1 + j]` belongs to `qramVars n` for every `j : Fin n`. -/
theorem addrQubit_mem_qramVars (n : ℕ) (j : Fin n) :
    addrQubit ((1 : ℤ) + (j.1 : ℤ)) ∈ qramVars n := by
  rw [Finset.mem_Icc]
  dsimp [addrQubit]
  have hj := j.2
  have h2 : (0 : ℤ) ≤ ((2 ^ n : ℕ) : ℤ) - 1 :=
    sub_nonneg.mpr (Int.ofNat_le.mpr (Nat.two_pow_pos n))
  exact ⟨by omega, le_trans (by omega) h2⟩

/-- Data slot `q_D[0]` belongs to `qramVars n` for every `n : ℕ`. -/
theorem zero_mem_qramVars (n : ℕ) : (0 : ℤ) ∈ qramVars n := by
  rw [Finset.mem_Icc]
  have h2 : (0 : ℤ) ≤ ((2 ^ n : ℕ) : ℤ) - 1 :=
    sub_nonneg.mpr (Int.ofNat_le.mpr (Nat.two_pow_pos n))
  exact ⟨by omega, h2⟩

/-- Two-qubit `SWAP` gate via `Cslib.Quantum.Gate.ofInvolutive`. -/
noncomputable def qramSwapGate : Gate 2 :=
  Gate.ofInvolutive (fun b i ↦ b (1 - i)) (by
    intro b; funext i; fin_cases i <;> rfl)

/-- Matrix entry evaluation of `qramSwapGate`. -/
theorem qramSwapGate_apply (y x : Fin 2 → Bool) :
    (qramSwapGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y 0 = x 1 ∧ y 1 = x 0 then 1 else 0 := by
  unfold qramSwapGate Gate.ofInvolutive
  rw [Gate.ofPerm_apply]
  change (if y = (fun i : Fin 2 ↦ x (1 - i)) then (1 : ℂ) else 0) = _
  have hiff : y = (fun i : Fin 2 ↦ x (1 - i)) ↔ y 0 = x 1 ∧ y 1 = x 0 := by
    constructor
    · intro h; subst h; simp
    · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simpa using ‹_›
  by_cases h : y 0 = x 1 ∧ y 1 = x 0
  · rw [qram_ite_true_of (hiff.mpr h), qram_ite_true_of h]
  · rw [qram_ite_false_of (fun hc ↦ h (hiff.mp hc)), qram_ite_false_of h]

private def permMatrix {ι : Type*} [DecidableEq ι] (e : Equiv.Perm ι) : Matrix ι ι ℂ :=
  fun y x ↦ if y = e x then 1 else 0

/-- Unitary permutation matrix associated with a bijection `e : Equiv.Perm ι`:
`(permUnitary e) y x = if y = e x then 1 else 0`. -/
noncomputable def permUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Equiv.Perm ι) :
    Matrix.unitaryGroup ι ℂ := by
  refine ⟨permMatrix e, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ z, permMatrix e y z * star (permMatrix e x z)) = _
  rw [Finset.sum_eq_single (e.symm y)]
  · simp only [permMatrix, Equiv.apply_symm_apply, ↓reduceIte, one_mul]
    by_cases hyx : y = x
    · subst hyx; simp
    · have hne : x ≠ y := Ne.symm hyx
      simp [hyx, hne]
  · intro z _ hz
    have hne : y ≠ e z := fun h ↦ hz (by rw [h, Equiv.symm_apply_apply])
    simp [permMatrix, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Matrix entry evaluation of `permUnitary`. -/
theorem permUnitary_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Equiv.Perm ι) (y x : ι) :
    (permUnitary e : Matrix ι ι ℂ) y x = if y = e x then 1 else 0 := by
  unfold permUnitary permMatrix
  rfl

/-- `permUnitary 1 = 1`. -/
theorem permUnitary_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    permUnitary (1 : Equiv.Perm ι) = 1 := by
  apply Subtype.ext; ext y x
  rw [permUnitary_apply, Submonoid.coe_one, Matrix.one_apply]
  rfl

/-- `permUnitary` is a monoid homomorphism:
`permUnitary (e₁ * e₂) = permUnitary e₁ * permUnitary e₂`. -/
theorem permUnitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (e₁ e₂ : Equiv.Perm ι) :
    permUnitary (e₁ * e₂) = permUnitary e₁ * permUnitary e₂ := by
  apply Subtype.ext; ext y x
  rw [permUnitary_apply, Submonoid.coe_mul, Matrix.mul_apply]
  simp_rw [permUnitary_apply]
  rw [Finset.sum_eq_single (e₂ x)]
  · by_cases h : y = e₁ (e₂ x) <;> simp [Equiv.Perm.coe_mul, h]
  · intro z _ hz; simp [hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Action of `permUnitary e` on a basis state `|x⟩` yields `|e x⟩`. -/
theorem unitaryEquiv_permUnitary_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Equiv.Perm ι) (x : ι) :
    unitaryEquiv (permUnitary e) (ket x) = ket (e x) := by
  ext y
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, permUnitary_apply]

/-- Lift an index permutation `π : Equiv.Perm ℤ` preserving `X` to a permutation of `QConfig X`
mapping `x ↦ (fun q ↦ x ⟨π.symm q.1, _⟩)` (moving datum at index `d` into slot `π d`). -/
def liftIndexPerm (X : Finset ℤ) (π : Equiv.Perm ℤ)
    (hpres : ∀ z, z ∈ X ↔ π z ∈ X) :
    Equiv.Perm (QConfig intQubitTyOf qubitBasisFam X) where
  toFun x q := x ⟨π.symm q.1, (hpres (π.symm q.1)).mpr (by rw [Equiv.apply_symm_apply]; exact q.2)⟩
  invFun y q := y ⟨π q.1, (hpres q.1).mp q.2⟩
  left_inv x := by
    funext ⟨q, hq⟩; dsimp; congr 1; apply Subtype.ext; simp
  right_inv y := by
    funext ⟨q, hq⟩; dsimp; congr 1; apply Subtype.ext; simp

private lemma liftIndexPerm_apply (X : Finset ℤ) (π : Equiv.Perm ℤ)
    (hpres : ∀ z, z ∈ X ↔ π z ∈ X) (x : QConfig intQubitTyOf qubitBasisFam X) (q : X) :
    liftIndexPerm X π hpres x q =
      x ⟨π.symm q.1, (hpres (π.symm q.1)).mpr (by rw [Equiv.apply_symm_apply]; exact q.2)⟩ :=
  rfl

/-- `liftIndexPerm` is a monoid homomorphism on index permutations preserving `X`. -/
theorem liftIndexPerm_mul (X : Finset ℤ) (π₁ π₂ : Equiv.Perm ℤ)
    (h₁ : ∀ z, z ∈ X ↔ π₁ z ∈ X) (h₂ : ∀ z, z ∈ X ↔ π₂ z ∈ X) :
    liftIndexPerm X (π₁ * π₂) (fun z ↦ (h₂ z).trans (h₁ (π₂ z))) =
      liftIndexPerm X π₁ h₁ * liftIndexPerm X π₂ h₂ := by
  ext x ⟨q, hq⟩
  rfl

/-- Swapping two elements of `X` preserves membership in `X`. -/
theorem swap_pres_of_mem (X : Finset ℤ) {z₁ z₂ : ℤ} (h₁ : z₁ ∈ X) (h₂ : z₂ ∈ X) :
    ∀ z, z ∈ X ↔ Equiv.swap z₁ z₂ z ∈ X := by
  intro z
  by_cases hz1 : z = z₁
  · subst hz1; simp [h₁, h₂]
  · by_cases hz2 : z = z₂
    · subst hz2; simp [h₁, h₂]
    · rw [Equiv.swap_apply_of_ne_of_ne hz1 hz2]

/-- `SWAP[q[z₁], q[z₂]]` equals `permUnitary (liftIndexPerm X (Equiv.swap z₁ z₂) _)`. -/
theorem liftUnitary_qramSwap_eq_permUnitary (X : Finset ℤ) {z₁ z₂ : ℤ} (hne : z₁ ≠ z₂)
    (h₁ : z₁ ∈ X) (h₂ : z₂ ∈ X) :
    liftUnitary intQubitTyOf qubitBasisFam X (intReg2 hne) (fun _ ↦ rfl)
        (regFinset_intReg2_subset hne h₁ h₂) qramSwapGate =
      permUnitary (liftIndexPerm X (Equiv.swap z₁ z₂) (swap_pres_of_mem X h₁ h₂)) := by
  let hpres := swap_pres_of_mem X h₁ h₂
  apply Subtype.ext; ext y x
  rw [liftUnitary_intReg2_apply, qramSwapGate_apply, permUnitary_apply]
  have hiff :
      ((∀ q : X, q.1 ≠ z₁ → q.1 ≠ z₂ → y q = x q) ∧
          y ⟨z₁, h₁⟩ = x ⟨z₂, h₂⟩ ∧ y ⟨z₂, h₂⟩ = x ⟨z₁, h₁⟩) ↔
        y = liftIndexPerm X (Equiv.swap z₁ z₂) hpres x := by
    constructor
    · rintro ⟨hrest, hy1, hy2⟩
      funext ⟨q, hq⟩
      dsimp only [liftIndexPerm, Equiv.coe_fn_mk]
      by_cases hq1 : q = z₁
      · have hq_eq : (⟨q, hq⟩ : X) = ⟨z₁, h₁⟩ := Subtype.ext hq1
        have hsw : (Equiv.swap z₁ z₂).symm q = z₂ := by rw [hq1]; simp
        have hmem := (hpres ((Equiv.swap z₁ z₂).symm q)).mpr
          (by rw [Equiv.apply_symm_apply]; exact hq)
        have hsub : (⟨(Equiv.swap z₁ z₂).symm q, hmem⟩ : X) = ⟨z₂, h₂⟩ := Subtype.ext hsw
        rw [hsub, hq_eq]; exact hy1
      · by_cases hq2 : q = z₂
        · have hq_eq : (⟨q, hq⟩ : X) = ⟨z₂, h₂⟩ := Subtype.ext hq2
          have hsw : (Equiv.swap z₁ z₂).symm q = z₁ := by rw [hq2]; simp
          have hmem := (hpres ((Equiv.swap z₁ z₂).symm q)).mpr
            (by rw [Equiv.apply_symm_apply]; exact hq)
          have hsub : (⟨(Equiv.swap z₁ z₂).symm q, hmem⟩ : X) = ⟨z₁, h₁⟩ := Subtype.ext hsw
          rw [hsub, hq_eq]; exact hy2
        · have hsw : (Equiv.swap z₁ z₂).symm q = q := by
            rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hq1 hq2]
          have hmem := (hpres ((Equiv.swap z₁ z₂).symm q)).mpr
            (by rw [Equiv.apply_symm_apply]; exact hq)
          have hsub : (⟨(Equiv.swap z₁ z₂).symm q, hmem⟩ : X) = ⟨q, hq⟩ := Subtype.ext hsw
          rw [hsub]; exact hrest ⟨q, hq⟩ hq1 hq2
    · intro hy
      subst hy
      refine ⟨fun ⟨q, hq⟩ hq1 hq2 ↦ ?_, ?_, ?_⟩
      · dsimp only [liftIndexPerm, Equiv.coe_fn_mk]
        congr 1; apply Subtype.ext; dsimp only
        rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hq1 hq2]
      · dsimp only [liftIndexPerm, Equiv.coe_fn_mk]
        congr 1; apply Subtype.ext; simp
      · dsimp only [liftIndexPerm, Equiv.coe_fn_mk]
        congr 1; apply Subtype.ext; simp
  by_cases hrest : ∀ q : X, q.1 ≠ z₁ → q.1 ≠ z₂ → y q = x q
  · rw [qram_ite_true_of hrest]
    simp only [↓reduceIte, one_ne_zero]
    by_cases hsw : y ⟨z₁, h₁⟩ = x ⟨z₂, h₂⟩ ∧ y ⟨z₂, h₂⟩ = x ⟨z₁, h₁⟩
    · rw [qram_ite_true_of hsw, qram_ite_true_of (hiff.mp ⟨hrest, hsw⟩)]
    · rw [qram_ite_false_of hsw, qram_ite_false_of (fun hp ↦ hsw (hiff.mpr hp).2)]
  · rw [qram_ite_false_of hrest, qram_ite_false_of (fun hp ↦ hrest (hiff.mpr hp).1)]

private lemma controlledDataPerm_pres (X : Finset ℤ) (l r : ℤ) (hsubD : Finset.Icc l r ⊆ X)
    (π : Equiv.Perm ℤ) (hsupp : ∀ z, z ∉ Finset.Icc l r → π z = z) :
    ∀ z, z ∈ X ↔ π z ∈ X := by
  intro z
  by_cases hz : z ∈ Finset.Icc l r
  · have hmem : π z ∈ Finset.Icc l r := by
      by_contra hnot
      have hfix := hsupp (π z) hnot
      exact hnot (by rw [π.injective hfix]; exact hz)
    exact ⟨fun _ ↦ hsubD hmem, fun _ ↦ hsubD hz⟩
  · rw [hsupp z hz]

private lemma controlledDataPerm_fixA (k : ℕ) (hk : 1 ≤ k) (h : ℕ) (l r : ℤ) (hl : 0 ≤ l)
    (π : Equiv.Perm ℤ) (hsupp : ∀ z, z ∉ Finset.Icc l r → π z = z) (j : Fin h) :
    π (addrQubit ((k : ℤ) + (j.1 : ℤ))) = addrQubit ((k : ℤ) + (j.1 : ℤ)) := by
  apply hsupp
  rw [Finset.mem_Icc]
  dsimp [addrQubit]; omega

/-- Controlled permutation on `QConfig X` indexed by `h` address qubits `q_a[k], …, q_a[k+h-1]`
acting via data permutation `π b` (supported on `Finset.Icc l r ⊆ X` with `0 ≤ l`). -/
def controlledDataPerm (X : Finset ℤ) (k : ℕ) (hk : 1 ≤ k) (h : ℕ) (l r : ℤ) (hl : 0 ≤ l)
    (hsubA : ∀ j : Fin h, addrQubit ((k : ℤ) + (j.1 : ℤ)) ∈ X)
    (hsubD : Finset.Icc l r ⊆ X)
    (π : (Fin h → Bool) → Equiv.Perm ℤ)
    (hsupp : ∀ b z, z ∉ Finset.Icc l r → π b z = z) :
    Equiv.Perm (QConfig intQubitTyOf qubitBasisFam X) where
  toFun x :=
    liftIndexPerm X (π (fun j ↦ x ⟨addrQubit ((k : ℤ) + (j.1 : ℤ)), hsubA j⟩))
      (controlledDataPerm_pres X l r hsubD _ (hsupp _)) x
  invFun y :=
    (liftIndexPerm X (π (fun j ↦ y ⟨addrQubit ((k : ℤ) + (j.1 : ℤ)), hsubA j⟩))
      (controlledDataPerm_pres X l r hsubD _ (hsupp _))).symm y
  left_inv x := by
    dsimp only
    have haddr :
        (fun j : Fin h ↦
          liftIndexPerm X (π (fun i ↦ x ⟨addrQubit ((k : ℤ) + (i.1 : ℤ)), hsubA i⟩))
            (controlledDataPerm_pres X l r hsubD _ (hsupp _)) x
            ⟨addrQubit ((k : ℤ) + (j.1 : ℤ)), hsubA j⟩) =
        fun j : Fin h ↦ x ⟨addrQubit ((k : ℤ) + (j.1 : ℤ)), hsubA j⟩ := by
      funext j
      dsimp [liftIndexPerm]
      congr 1
      exact Subtype.ext ((π _).symm_apply_eq.mpr
        (controlledDataPerm_fixA k hk h l r hl _ (hsupp _) j).symm)
    rw [haddr]
    exact (liftIndexPerm X _ _).symm_apply_apply x
  right_inv y := by
    dsimp only
    have haddr :
        (fun j : Fin h ↦
          (liftIndexPerm X (π (fun i ↦ y ⟨addrQubit ((k : ℤ) + (i.1 : ℤ)), hsubA i⟩))
            (controlledDataPerm_pres X l r hsubD _ (hsupp _))).symm y
            ⟨addrQubit ((k : ℤ) + (j.1 : ℤ)), hsubA j⟩) =
        fun j : Fin h ↦ y ⟨addrQubit ((k : ℤ) + (j.1 : ℤ)), hsubA j⟩ := by
      funext j
      dsimp [liftIndexPerm]
      congr 1
      exact Subtype.ext (controlledDataPerm_fixA k hk h l r hl _ (hsupp _) j)
    rw [haddr]
    exact (liftIndexPerm X _ _).apply_symm_apply y

private lemma controlledDataPerm_apply (X : Finset ℤ) (k : ℕ) (hk : 1 ≤ k) (h : ℕ)
    (l r : ℤ) (hl : 0 ≤ l)
    (hsubA : ∀ j : Fin h, addrQubit ((k : ℤ) + (j.1 : ℤ)) ∈ X)
    (hsubD : Finset.Icc l r ⊆ X)
    (π : (Fin h → Bool) → Equiv.Perm ℤ)
    (hsupp : ∀ b z, z ∉ Finset.Icc l r → π b z = z)
    (x : QConfig intQubitTyOf qubitBasisFam X) (q : X) :
    controlledDataPerm X k hk h l r hl hsubA hsubD π hsupp x q =
      x ⟨(π (fun j ↦ x ⟨addrQubit ((k : ℤ) + (j.1 : ℤ)), hsubA j⟩)).symm q.1,
        (controlledDataPerm_pres X l r hsubD _ (hsupp _) _).mpr
          (by rw [Equiv.apply_symm_apply]; exact q.2)⟩ :=
  rfl

/-- Branching lemma: a single-coin `qif` on `q_a[k]` running `controlledDataPerm` with `π₀` on
`|0⟩` and `π₁` on `|1⟩` produces `controlledDataPerm` for
`fun b ↦ if b 0 then π₁ (tail b) else π₀ (tail b)`. -/
theorem multiplexor_controlledDataPerm (X : Finset ℤ) (k : ℕ) (hk : 1 ≤ k) (h : ℕ)
    (l r : ℤ) (hl : 0 ≤ l)
    (hsubA : ∀ j : Fin (h + 1), addrQubit ((k : ℤ) + (j.1 : ℤ)) ∈ X)
    (hsubD : Finset.Icc l r ⊆ X)
    (π₀ π₁ : (Fin h → Bool) → Equiv.Perm ℤ)
    (hsupp₀ : ∀ b z, z ∉ Finset.Icc l r → π₀ b z = z)
    (hsupp₁ : ∀ b z, z ∉ Finset.Icc l r → π₁ b z = z) :
    have hkX : addrQubit (k : ℤ) ∈ X := by
      simpa using hsubA 0
    have hsubA' : ∀ j : Fin h, addrQubit (((k + 1 : ℕ) : ℤ) + (j.1 : ℤ)) ∈
        X \ regFinset (intReg1 (addrQubit (k : ℤ))) := by
      intro j
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · convert hsubA j.succ using 1
        dsimp [addrQubit]; simp; ring
      · rw [mem_regFinset_intReg1]; dsimp [addrQubit]; omega
    have hsubD' : Finset.Icc l r ⊆ X \ regFinset (intReg1 (addrQubit (k : ℤ))) := by
      intro z hz
      refine Finset.mem_sdiff.mpr ⟨hsubD hz, ?_⟩
      rw [mem_regFinset_intReg1]; have := (Finset.mem_Icc.mp hz).1; dsimp [addrQubit]; omega
    compMultiplexor1 X (addrQubit (k : ℤ)) hkX
        (permUnitary (controlledDataPerm (X \ regFinset (intReg1 (addrQubit (k : ℤ))))
          (k + 1) (by omega) h l r hl hsubA' hsubD' π₀ hsupp₀))
        (permUnitary (controlledDataPerm (X \ regFinset (intReg1 (addrQubit (k : ℤ))))
          (k + 1) (by omega) h l r hl hsubA' hsubD' π₁ hsupp₁)) =
      permUnitary (controlledDataPerm X k hk (h + 1) l r hl hsubA hsubD
        (fun b ↦ if b 0 then π₁ (fun j ↦ b j.succ) else π₀ (fun j ↦ b j.succ))
        (fun b z hz ↦ by cases b 0 <;> simp [hsupp₀, hsupp₁, hz])) := by
  intro hkX hsubA' hsubD'
  apply Subtype.ext; ext y x
  rw [compMultiplexor1_apply, permUnitary_apply]
  have hfix_k : ∀ b : Fin (h + 1) → Bool,
      (if b 0 then π₁ (fun j ↦ b j.succ) else π₀ (fun j ↦ b j.succ)).symm
        (addrQubit (k : ℤ)) = addrQubit (k : ℤ) := by
    intro b
    have hnot : addrQubit (k : ℤ) ∉ Finset.Icc l r := by
      rw [Finset.mem_Icc]; dsimp [addrQubit]; omega
    cases b 0
    · exact (π₀ _).symm_apply_eq.mpr (hsupp₀ _ _ hnot).symm
    · exact (π₁ _).symm_apply_eq.mpr (hsupp₁ _ _ hnot).symm
  by_cases hky : y ⟨addrQubit (k : ℤ), hkX⟩ = x ⟨addrQubit (k : ℤ), hkX⟩
  · simp only [hky, ↓reduceIte]
    have hx_bit : x ⟨addrQubit ((k : ℤ) + ((0 : Fin (h + 1)).1 : ℤ)), hsubA 0⟩ =
        x ⟨addrQubit (k : ℤ), hkX⟩ := rfl
    have htail_eq :
        (fun j : Fin h ↦ x ⟨addrQubit (((k + 1 : ℕ) : ℤ) + (j.1 : ℤ)),
            (Finset.mem_sdiff.mp (hsubA' j)).1⟩) =
          (fun j : Fin h ↦ x ⟨addrQubit ((k : ℤ) + (j.succ.1 : ℤ)), hsubA j.succ⟩) := by
      funext j; congr 1; apply Subtype.ext; simp [addrQubit]; omega
    cases hxk : x ⟨addrQubit (k : ℤ), hkX⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [permUnitary_apply]
      have hiff :
          ((fun q : ↑(X \ regFinset (intReg1 (addrQubit (k : ℤ)))) ↦
              y ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩) =
            controlledDataPerm (X \ regFinset (intReg1 (addrQubit (k : ℤ))))
              (k + 1) (by omega) h l r hl hsubA' hsubD' π₀ hsupp₀
              (fun q : ↑(X \ regFinset (intReg1 (addrQubit (k : ℤ)))) ↦
                x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩)) ↔
          (y = controlledDataPerm X k hk (h + 1) l r hl hsubA hsubD
            (fun b ↦ if b 0 then π₁ (fun j ↦ b j.succ) else π₀ (fun j ↦ b j.succ))
            (fun b z hz ↦ by cases b 0 <;> simp [hsupp₀, hsupp₁, hz]) x) := by
        constructor
        · intro heq
          funext ⟨q, hq⟩
          by_cases hqk : q = addrQubit (k : ℤ)
          · subst hqk
            rw [controlledDataPerm_apply]
            have hfk := hfix_k (fun j ↦ x ⟨addrQubit ((k : ℤ) + (j.1 : ℤ)), hsubA j⟩)
            exact hky.trans (congr_arg x (Subtype.ext hfk.symm))
          · have hmem : q ∈ X \ regFinset (intReg1 (addrQubit (k : ℤ))) :=
              Finset.mem_sdiff.mpr ⟨hq, by rw [mem_regFinset_intReg1]; exact hqk⟩
            have hq_eq := congr_fun heq ⟨q, hmem⟩
            rw [controlledDataPerm_apply] at hq_eq ⊢
            rw [hq_eq]
            congr 1; apply Subtype.ext; dsimp only
            simp only [hx_bit, hxk, Bool.false_eq_true, ↓reduceIte, htail_eq]
        · intro heq
          funext ⟨q, hq⟩
          have hq_eq := congr_fun heq ⟨q, (Finset.mem_sdiff.mp hq).1⟩
          rw [controlledDataPerm_apply] at hq_eq ⊢
          rw [hq_eq]
          congr 1; apply Subtype.ext; dsimp only
          simp only [hx_bit, hxk, Bool.false_eq_true, ↓reduceIte, htail_eq]
      by_cases hL : y = controlledDataPerm X k hk (h + 1) l r hl hsubA hsubD
          (fun b ↦ if b 0 then π₁ (fun j ↦ b j.succ) else π₀ (fun j ↦ b j.succ))
          (fun b z hz ↦ by cases b 0 <;> simp [hsupp₀, hsupp₁, hz]) x
      · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hiff.mpr hL)).elim),
          ite_eq_left_iff.mpr (fun hn ↦ (hn hL).elim)]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ (hL (hiff.mp hp)).elim),
          ite_eq_right_iff.mpr (fun hp ↦ (hL hp).elim)]
    · simp only [↓reduceIte]
      rw [permUnitary_apply]
      have hiff :
          ((fun q : ↑(X \ regFinset (intReg1 (addrQubit (k : ℤ)))) ↦
              y ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩) =
            controlledDataPerm (X \ regFinset (intReg1 (addrQubit (k : ℤ))))
              (k + 1) (by omega) h l r hl hsubA' hsubD' π₁ hsupp₁
              (fun q : ↑(X \ regFinset (intReg1 (addrQubit (k : ℤ)))) ↦
                x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩)) ↔
          (y = controlledDataPerm X k hk (h + 1) l r hl hsubA hsubD
            (fun b ↦ if b 0 then π₁ (fun j ↦ b j.succ) else π₀ (fun j ↦ b j.succ))
            (fun b z hz ↦ by cases b 0 <;> simp [hsupp₀, hsupp₁, hz]) x) := by
        constructor
        · intro heq
          funext ⟨q, hq⟩
          by_cases hqk : q = addrQubit (k : ℤ)
          · subst hqk
            rw [controlledDataPerm_apply]
            have hfk := hfix_k (fun j ↦ x ⟨addrQubit ((k : ℤ) + (j.1 : ℤ)), hsubA j⟩)
            exact hky.trans (congr_arg x (Subtype.ext hfk.symm))
          · have hmem : q ∈ X \ regFinset (intReg1 (addrQubit (k : ℤ))) :=
              Finset.mem_sdiff.mpr ⟨hq, by rw [mem_regFinset_intReg1]; exact hqk⟩
            have hq_eq := congr_fun heq ⟨q, hmem⟩
            rw [controlledDataPerm_apply] at hq_eq ⊢
            rw [hq_eq]
            congr 1; apply Subtype.ext; dsimp only
            simp only [hx_bit, hxk, ↓reduceIte, htail_eq]
        · intro heq
          funext ⟨q, hq⟩
          have hq_eq := congr_fun heq ⟨q, (Finset.mem_sdiff.mp hq).1⟩
          rw [controlledDataPerm_apply] at hq_eq ⊢
          rw [hq_eq]
          congr 1; apply Subtype.ext; dsimp only
          simp only [hx_bit, hxk, ↓reduceIte, htail_eq]
      by_cases hL : y = controlledDataPerm X k hk (h + 1) l r hl hsubA hsubD
          (fun b ↦ if b 0 then π₁ (fun j ↦ b j.succ) else π₀ (fun j ↦ b j.succ))
          (fun b z hz ↦ by cases b 0 <;> simp [hsupp₀, hsupp₁, hz]) x
      · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hiff.mpr hL)).elim),
          ite_eq_left_iff.mpr (fun hn ↦ (hn hL).elim)]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ (hL (hiff.mp hp)).elim),
          ite_eq_right_iff.mpr (fun hp ↦ (hL hp).elim)]
  · simp only [hky, ↓reduceIte]
    have hne : y ≠ controlledDataPerm X k hk (h + 1) l r hl hsubA hsubD
        (fun b ↦ if b 0 then π₁ (fun j ↦ b j.succ) else π₀ (fun j ↦ b j.succ))
        (fun b z hz ↦ by cases b 0 <;> simp [hsupp₀, hsupp₁, hz]) x := by
      intro hc
      apply hky
      have h1 := congr_fun hc ⟨addrQubit (k : ℤ), hkX⟩
      dsimp only [controlledDataPerm, liftIndexPerm, Equiv.coe_fn_mk] at h1
      have hfk := hfix_k (fun j ↦ x ⟨addrQubit ((k : ℤ) + (j.1 : ℤ)), hsubA j⟩)
      exact h1.trans (congr_arg x (Subtype.ext hfk))
    exact (ite_eq_right_iff.mpr (fun hp ↦ (hne hp).elim)).symm

/-! ### Exact Permutations: Tree-Swap (`qramTreePerm`) vs. Equation (17) (`qramEqShiftPerm`) -/

/-- Exact data-index permutation executed by the literal divide-and-conquer program `U(l, r, k)`
of Example 6.3 (`main.tex:414–424`) on interval `[l, l + 2^h - 1]`. -/
def qramTreePerm (l : ℤ) : (h : ℕ) → (Fin h → Bool) → Equiv.Perm ℤ
  | 0, _ => 1
  | h + 1, b =>
      if b 0 then
        Equiv.swap l (l + (2 ^ h : ℕ)) * qramTreePerm (l + (2 ^ h : ℕ)) h (fun j ↦ b j.succ)
      else
        qramTreePerm l h (fun j ↦ b j.succ)

/-- `qramTreePerm l h b` fixes every index outside `[l, l + 2^h - 1]`. -/
theorem qramTreePerm_apply_of_not_mem :
    ∀ (l : ℤ) (h : ℕ) (b : Fin h → Bool) (z : ℤ),
      z ∉ Finset.Icc l (l + ((2 ^ h : ℕ) : ℤ) - 1) → qramTreePerm l h b z = z
  | l, 0, _, z, _ => rfl
  | l, h + 1, b, z, hz => by
      have hnot_l : z ∉ Finset.Icc l (l + ((2 ^ h : ℕ) : ℤ) - 1) := by
        rw [Finset.mem_Icc] at hz ⊢; rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat] at hz; omega
      have hnot_r : z ∉ Finset.Icc (l + ((2 ^ h : ℕ) : ℤ))
          (l + ((2 ^ h : ℕ) : ℤ) + ((2 ^ h : ℕ) : ℤ) - 1) := by
        rw [Finset.mem_Icc] at hz ⊢; rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat] at hz; omega
      dsimp only [qramTreePerm]
      cases b 0
      · exact qramTreePerm_apply_of_not_mem l h _ z hnot_l
      · simp only [↓reduceIte, Equiv.Perm.coe_mul, Function.comp_apply]
        rw [qramTreePerm_apply_of_not_mem (l + (2 ^ h : ℕ)) h _ z hnot_r]
        have hne1 : z ≠ l := by
          rw [Finset.mem_Icc] at hz; have := Nat.two_pow_pos (h + 1); omega
        have hne2 : z ≠ l + ((2 ^ h : ℕ) : ℤ) := by
          rw [Finset.mem_Icc] at hz; rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat] at hz
          have := Nat.two_pow_pos h; omega
        exact Equiv.swap_apply_of_ne_of_ne hne1 hne2

/-- Slot-`l` readout property of `qramTreePerm`: `(qramTreePerm l h b).symm l = l + bitsToNat b`,
so the addressed data element `D[l + bitsToNat b]` ALWAYS lands in slot `q_D[l]`. -/
theorem qramTreePerm_symm_apply_left :
    ∀ (l : ℤ) (h : ℕ) (b : Fin h → Bool),
      (qramTreePerm l h b).symm l = l + (bitsToNat b : ℤ)
  | l, 0, b => by
      rw [bitsToNat_zero]; simp [qramTreePerm]; rfl
  | l, h + 1, b => by
      dsimp only [qramTreePerm]
      rw [bitsToNat_succ]
      cases hb0 : b 0
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        exact qramTreePerm_symm_apply_left l h (fun j ↦ b j.succ)
      · simp only [↓reduceIte]
        change (qramTreePerm (l + (2 ^ h : ℕ)) h (fun j ↦ b j.succ)).symm
            ((Equiv.swap l (l + (2 ^ h : ℕ))).symm l) = _
        rw [Equiv.symm_swap, Equiv.swap_apply_left, qramTreePerm_symm_apply_left]
        push_cast; omega

/-- Cyclic prefix-shift permutation specified by Equation (17) (`\label{eq:QRAM}`, `main.tex:408`):
moves `l + j ↦ l` and shifts `[l, l + j - 1]` right by `1` to `[l + 1, l + j]`. -/
def qramEqShiftPerm (l : ℤ) (j : ℕ) : Equiv.Perm ℤ where
  toFun z :=
    if z = l + (j : ℤ) then l
    else if l ≤ z ∧ z < l + (j : ℤ) then z + 1
    else z
  invFun z :=
    if z = l then l + (j : ℤ)
    else if l < z ∧ z ≤ l + (j : ℤ) then z - 1
    else z
  left_inv z := by
    by_cases h1 : z = l + (j : ℤ)
    · subst h1; simp
    · by_cases h2 : l ≤ z ∧ z < l + (j : ℤ)
      · have hne : z + 1 ≠ l := by omega
        have hin : l < z + 1 ∧ z + 1 ≤ l + (j : ℤ) := by omega
        simp [h1, h2, hne, hin]
      · have hne : z ≠ l := by omega
        have hout : ¬ (l < z ∧ z ≤ l + (j : ℤ)) := by omega
        simp [h1, h2, hne, hout]
  right_inv z := by
    by_cases h1 : z = l
    · subst h1; simp
    · by_cases h2 : l < z ∧ z ≤ l + (j : ℤ)
      · have hne : z - 1 ≠ l + (j : ℤ) := by omega
        have hin : l ≤ z - 1 ∧ z - 1 < l + (j : ℤ) := by omega
        simp [h1, h2, hne, hin]
      · have hne : z ≠ l + (j : ℤ) := by omega
        have hout : ¬ (l ≤ z ∧ z < l + (j : ℤ)) := by omega
        simp [h1, h2, hne, hout]

/-- `qramEqShiftPerm l 0 = 1`. -/
theorem qramEqShiftPerm_zero (l : ℤ) : qramEqShiftPerm l 0 = 1 := by
  ext z
  dsimp [qramEqShiftPerm]
  by_cases h : z = l
  · simp [h]
  · have h2 : ¬ (l ≤ z ∧ z < l) := by omega
    simp [h, h2]

/-- `qramEqShiftPerm l j` fixes every index outside `[l, l + j]`. -/
theorem qramEqShiftPerm_apply_of_not_mem (l : ℤ) (j : ℕ) (z : ℤ)
    (hz : z ∉ Finset.Icc l (l + (j : ℤ))) :
    qramEqShiftPerm l j z = z := by
  rw [Finset.mem_Icc] at hz
  dsimp [qramEqShiftPerm]
  have h1 : z ≠ l + (j : ℤ) := by omega
  have h2 : ¬ (l ≤ z ∧ z < l + (j : ℤ)) := by omega
  simp [h1, h2]

/-- Single-step decomposition of `qramEqShiftPerm` for `ShiftRight(a, b)`:
`qramEqShiftPerm a m * Equiv.swap (a + m) (a + m + 1) = qramEqShiftPerm a (m + 1)`. -/
theorem qramEqShiftPerm_succ_eq_mul_swap (a : ℤ) (m : ℕ) :
    qramEqShiftPerm a m * Equiv.swap (a + (m : ℤ)) (a + (m : ℤ) + 1) =
      qramEqShiftPerm a (m + 1) := by
  ext z
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hz1 : z = a + (m : ℤ) + 1
  · subst hz1
    rw [Equiv.swap_apply_right]
    dsimp [qramEqShiftPerm]
    simp only [← add_assoc, ↓reduceIte]
  · by_cases hz2 : z = a + (m : ℤ)
    · subst hz2
      rw [Equiv.swap_apply_left]
      dsimp [qramEqShiftPerm]
      simp only [← add_assoc]
      have hne1 : a + (m : ℤ) + 1 ≠ a + (m : ℤ) := by omega
      have hout1 : ¬ (a ≤ a + (m : ℤ) + 1 ∧ a + (m : ℤ) + 1 < a + (m : ℤ)) := by omega
      have hne2 : a + (m : ℤ) ≠ a + (m : ℤ) + 1 := by omega
      have hin2 : a ≤ a + (m : ℤ) ∧ a + (m : ℤ) < a + (m : ℤ) + 1 := by omega
      rw [qram_ite_false_of hne1, qram_ite_false_of hout1,
        qram_ite_false_of hne2, qram_ite_true_of hin2]
    · rw [Equiv.swap_apply_of_ne_of_ne hz2 hz1]
      dsimp [qramEqShiftPerm]
      simp only [← add_assoc]
      by_cases hin : a ≤ z ∧ z < a + (m : ℤ)
      · have hin2 : a ≤ z ∧ z < a + (m : ℤ) + 1 := by omega
        rw [qram_ite_false_of hz2, qram_ite_true_of hin,
          qram_ite_false_of hz1, qram_ite_true_of hin2]
      · have hout2 : ¬ (a ≤ z ∧ z < a + (m : ℤ) + 1) := by omega
        rw [qram_ite_false_of hz2, qram_ite_false_of hin,
          qram_ite_false_of hz1, qram_ite_false_of hout2]

/-- Divide-and-conquer composition for cyclic prefix shifts:
`qramEqShiftPerm l d * qramEqShiftPerm (l + d) j = qramEqShiftPerm l (d + j)`. -/
theorem qramEqShiftPerm_add (l : ℤ) (d j : ℕ) :
    qramEqShiftPerm l d * qramEqShiftPerm (l + (d : ℤ)) j = qramEqShiftPerm l (d + j) := by
  ext z
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  dsimp only [qramEqShiftPerm, Equiv.coe_fn_mk]
  simp only [Nat.cast_add, ← add_assoc]
  by_cases hz1 : z = l + (d : ℤ) + (j : ℤ)
  · subst hz1
    simp only [↓reduceIte]
  · by_cases hz2 : l + (d : ℤ) ≤ z ∧ z < l + (d : ℤ) + (j : ℤ)
    · have hne1 : z + 1 ≠ l + (d : ℤ) := by omega
      have hout1 : ¬ (l ≤ z + 1 ∧ z + 1 < l + (d : ℤ)) := by omega
      have hin2 : l ≤ z ∧ z < l + (d : ℤ) + (j : ℤ) := by omega
      rw [qram_ite_false_of hz1, qram_ite_false_of hz1, qram_ite_true_of hz2,
        qram_ite_false_of hne1, qram_ite_false_of hout1,
        qram_ite_true_of hin2]
    · by_cases hz3 : l ≤ z ∧ z < l + (d : ℤ)
      · have hne1 : z ≠ l + (d : ℤ) := by omega
        have hin2 : l ≤ z ∧ z < l + (d : ℤ) + (j : ℤ) := by omega
        rw [qram_ite_false_of hz1, qram_ite_false_of hz1, qram_ite_false_of hz2,
          qram_ite_false_of hne1, qram_ite_true_of hz3,
          qram_ite_true_of hin2]
      · have hne1 : z ≠ l + (d : ℤ) := by omega
        have hout2 : ¬ (l ≤ z ∧ z < l + (d : ℤ) + (j : ℤ)) := by omega
        rw [qram_ite_false_of hz1, qram_ite_false_of hz1, qram_ite_false_of hz2,
          qram_ite_false_of hne1, qram_ite_false_of hz3,
          qram_ite_false_of hout2]

/-- Agreement of literal Example 6.3 (`qramTreePerm`) with Equation (17) (`qramEqShiftPerm`)
whenever `bitsToNat b ≤ 1`. -/
theorem example63_literal_qram_agrees_zero_one :
    ∀ (l : ℤ) (h : ℕ) (b : Fin h → Bool),
      bitsToNat b ≤ 1 → qramTreePerm l h b = qramEqShiftPerm l (bitsToNat b)
  | l, 0, b, _ => by
      simp [qramTreePerm, bitsToNat_zero, qramEqShiftPerm_zero]
  | l, h + 1, b, hle => by
      rw [bitsToNat_succ] at hle ⊢
      cases hb0 : b 0
      · simp only [qramTreePerm, hb0, Bool.false_eq_true, ↓reduceIte, zero_add] at hle ⊢
        exact example63_literal_qram_agrees_zero_one l h (fun j ↦ b j.succ) hle
      · simp only [hb0, ↓reduceIte] at hle ⊢
        have hh0 : h = 0 := by
          by_contra hne
          have h2 : 2 ≤ 2 ^ h := by
            cases h with
            | zero => exact (hne rfl).elim
            | succ m =>
                have := Nat.two_pow_pos m
                rw [pow_succ]; omega
          omega
        subst hh0
        simp only [qramTreePerm, hb0, ↓reduceIte, pow_zero, Nat.cast_one, mul_one, bitsToNat_zero,
          add_zero]
        ext z
        dsimp [qramEqShiftPerm]
        by_cases h1 : z = l + 1
        · subst h1; simp
        · by_cases h2 : z = l
          · subst h2; simp
          · have hout : ¬ (l ≤ z ∧ z < l + 1) := by omega
            rw [Equiv.swap_apply_of_ne_of_ne h2 h1, qram_ite_false_of h1, qram_ite_false_of hout]

/-! ### Literal Example 6.3 (`\label{exam-qram}`, `main.tex:414–424`) in `RQC⁺⁺` -/

/-- Classical variables `(l, r, k, m)` for Example 6.3 (`main.tex:414–424`). -/
inductive QRAMCVar : Type where
  | l
  | r
  | k
  | m
  deriving DecidableEq

/-- Procedure identifier `U` of arity 3 for literal Example 6.3. -/
inductive QRAMLitProc : Type where
  | u
  deriving DecidableEq

/-- Embedding of formal parameter tuple `(l, r, k)` for `U(l, r, k)`. -/
@[expose] public def qramParamsEmb : Fin 3 ↪ QRAMCVar :=
  ⟨fun i ↦ match i with | ⟨0, _⟩ => .l | ⟨1, _⟩ => .r | ⟨2, _⟩ => .k, by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Embedding of local variable `m` in `begin local m := ⌊(l + r) / 2⌋; … end`. -/
@[expose] public def qramLocalMEmb : Fin 1 ↪ QRAMCVar :=
  ⟨fun _ ↦ .m, fun i j _ ↦ Subsingleton.elim i j⟩

/-- Literal Example 6.3 (`\label{exam-qram}`, `main.tex:414–424`) in `RQC⁺⁺`:
```
U(l, r, k) ⇐
  if k ≤ n then
    begin local m := ⌊(l + r) / 2⌋;
      qif[q_a[k]] |0⟩ → U(l, m, k + 1)
                □ |1⟩ → U(m + 1, r, k + 1); SWAP[q_D[l], q_D[m + 1]]
      fiq
    end
  fi
``` -/
noncomputable def qramLiteralEnv (n : ℕ) :
    ProcEnv (CVar := QRAMCVar) (CVal := ℤ) intQubitTyOf qubitBasisFam
      (fun _ : QRAMLitProc ↦ 3) :=
  fun _ ↦
    { params := qramParamsEmb
      body :=
        RQCProg.iteSkip intQubitTyOf qubitBasisFam (fun _ : QRAMLitProc ↦ 3)
          (fun σ ↦ decide (σ .k ≤ (n : ℤ)))
          (.block qramLocalMEmb (fun _ σ ↦ (σ .l + σ .r) / 2)
            (compQif1 (fun σ ↦ addrQubit (σ .k))
              (.call .u (fun i σ ↦ match i with
                | ⟨0, _⟩ => σ .l | ⟨1, _⟩ => σ .m | ⟨2, _⟩ => σ .k + 1))
              (.seq
                (.call .u (fun i σ ↦ match i with
                  | ⟨0, _⟩ => σ .m + 1 | ⟨1, _⟩ => σ .r | ⟨2, _⟩ => σ .k + 1))
                (intGate2 (fun σ ↦ dataQubit (σ .l)) (fun σ ↦ dataQubit (σ .m + 1))
                  (fun _ ↦ qramSwapGate))))) }

private theorem compMultiplexor1_controlledDataPerm_eq (X : Finset ℤ) {z₁ z₂ : ℤ} (hz : z₁ = z₂)
    (h₁ : z₁ ∈ X) (h₂ : z₂ ∈ X) (k : ℕ) (hk : 1 ≤ k) (h : ℕ) (l r : ℤ) (hl : 0 ≤ l)
    (hsubA₁ : ∀ j : Fin h, addrQubit ((k : ℤ) + (j.1 : ℤ)) ∈ X \ regFinset (intReg1 z₁))
    (hsubA₂ : ∀ j : Fin h, addrQubit ((k : ℤ) + (j.1 : ℤ)) ∈ X \ regFinset (intReg1 z₂))
    (hsubD₁ : Finset.Icc l r ⊆ X \ regFinset (intReg1 z₁))
    (hsubD₂ : Finset.Icc l r ⊆ X \ regFinset (intReg1 z₂))
    (π₀ π₁ : (Fin h → Bool) → Equiv.Perm ℤ)
    (hsupp₀ : ∀ b z, z ∉ Finset.Icc l r → π₀ b z = z)
    (hsupp₁ : ∀ b z, z ∉ Finset.Icc l r → π₁ b z = z) :
    compMultiplexor1 X z₁ h₁
      (permUnitary (controlledDataPerm (X \ regFinset (intReg1 z₁))
        k hk h l r hl hsubA₁ hsubD₁ π₀ hsupp₀))
      (permUnitary (controlledDataPerm (X \ regFinset (intReg1 z₁))
        k hk h l r hl hsubA₁ hsubD₁ π₁ hsupp₁)) =
    compMultiplexor1 X z₂ h₂
      (permUnitary (controlledDataPerm (X \ regFinset (intReg1 z₂))
        k hk h l r hl hsubA₂ hsubD₂ π₀ hsupp₀))
      (permUnitary (controlledDataPerm (X \ regFinset (intReg1 z₂))
        k hk h l r hl hsubA₂ hsubD₂ π₁ hsupp₁)) := by
  subst hz; rfl

/-- The exact unitary executed by literal `U(0, 2^n - 1, 1)` on `qramVars n`. -/
noncomputable def qramTreeUnitary (n : ℕ) :
    Matrix.unitaryGroup (QConfig intQubitTyOf qubitBasisFam (qramVars n)) ℂ :=
  permUnitary (controlledDataPerm (qramVars n) 1 le_rfl n 0 (((2 ^ n : ℕ) : ℤ) - 1) le_rfl
    (addrQubit_mem_qramVars n)
    (Finset.Icc_subset_Icc_left (by omega))
    (qramTreePerm 0 n)
    (fun b z hz ↦ qramTreePerm_apply_of_not_mem 0 n b z (by simpa using hz)))

/-- The ideal QRAQM unitary specified by Equation (17) (`\label{eq:QRAM}`, `main.tex:408`) on
`qramVars n`. -/
noncomputable def qramEqShiftUnitary (n : ℕ) :
    Matrix.unitaryGroup (QConfig intQubitTyOf qubitBasisFam (qramVars n)) ℂ :=
  permUnitary (controlledDataPerm (qramVars n) 1 le_rfl n 0 (((2 ^ n : ℕ) : ℤ) - 1) le_rfl
    (addrQubit_mem_qramVars n)
    (Finset.Icc_subset_Icc_left (by omega))
    (fun b ↦ qramEqShiftPerm 0 (bitsToNat b))
    (fun b z hz ↦ qramEqShiftPerm_apply_of_not_mem 0 (bitsToNat b) z (by
      rw [Finset.mem_Icc] at hz ⊢; have := bitsToNat_lt b; omega)))

private lemma qramSwap_unitEval {P : Type} (arity : P → ℕ)
    (env : ProcEnv (CVar := QRAMCVar) (CVal := ℤ) intQubitTyOf qubitBasisFam arity)
    (X : Finset ℤ) (σ : Store QRAMCVar ℤ) (e₁ e₂ : Store QRAMCVar ℤ → ℤ)
    {z₁ z₂ : ℤ} (h1 : e₁ σ = z₁) (h2 : e₂ σ = z₂) (hne : z₁ ≠ z₂)
    (h1X : z₁ ∈ X) (h2X : z₂ ∈ X)
    (hpres : ∀ z, z ∈ X ↔ Equiv.swap z₁ z₂ z ∈ X) :
    RQCUnitEval intQubitTyOf qubitBasisFam arity .param env X
      (intGate2 (fun s ↦ dataQubit (e₁ s)) (fun s ↦ dataQubit (e₂ s))
        (fun _ ↦ qramSwapGate)) σ σ
      (permUnitary (liftIndexPerm X (Equiv.swap z₁ z₂) hpres)) := by
  have hne' : e₁ σ ≠ e₂ σ := by rw [h1, h2]; exact hne
  have hg := RQCUnitEval.intGate2 (arity := arity) (mode := .param) (env := env)
    (fun s : Store QRAMCVar ℤ ↦ dataQubit (e₁ s))
    (fun s : Store QRAMCVar ℤ ↦ dataQubit (e₂ s))
    (fun _ ↦ qramSwapGate) σ hne' (by rwa [h1]) (by rwa [h2])
  have hEq :
      liftUnitary intQubitTyOf qubitBasisFam X (intReg2 hne') (fun _ ↦ rfl)
        (regFinset_intReg2_subset hne' (by rwa [h1]) (by rwa [h2])) qramSwapGate =
      permUnitary (liftIndexPerm X (Equiv.swap z₁ z₂) hpres) := by
    rw [← liftUnitary_qramSwap_eq_permUnitary X hne h1X h2X]
    apply Subtype.ext; ext y x
    rw [liftUnitary_intReg2_apply, liftUnitary_intReg2_apply]
    have hiff_r :
        (∀ q : X, q.1 ≠ e₁ σ → q.1 ≠ e₂ σ → y q = x q) ↔
          (∀ q : X, q.1 ≠ z₁ → q.1 ≠ z₂ → y q = x q) := by
      rw [h1, h2]
    by_cases hr : ∀ q : X, q.1 ≠ z₁ → q.1 ≠ z₂ → y q = x q
    · rw [qram_ite_true_of (hiff_r.mpr hr), qram_ite_true_of hr]
      have hyf :
          (fun i : Fin 2 ↦ if i = 0 then y ⟨e₁ σ, by rwa [h1]⟩
              else y ⟨e₂ σ, by rwa [h2]⟩) =
            (fun i : Fin 2 ↦ if i = 0 then y ⟨z₁, h1X⟩ else y ⟨z₂, h2X⟩) := by
        funext i; fin_cases i
        · exact congr_arg y (Subtype.ext h1)
        · exact congr_arg y (Subtype.ext h2)
      have hxf :
          (fun i : Fin 2 ↦ if i = 0 then x ⟨e₁ σ, by rwa [h1]⟩
              else x ⟨e₂ σ, by rwa [h2]⟩) =
            (fun i : Fin 2 ↦ if i = 0 then x ⟨z₁, h1X⟩ else x ⟨z₂, h2X⟩) := by
        funext i; fin_cases i
        · exact congr_arg x (Subtype.ext h1)
        · exact congr_arg x (Subtype.ext h2)
      rw [hyf, hxf]
    · rw [qram_ite_false_of (fun hc ↦ hr (hiff_r.mp hc)), qram_ite_false_of hr]
  rwa [hEq] at hg

private theorem qramLiteral_unitEval_aux (n : ℕ) :
    ∀ (h : ℕ) (k : ℕ) (hk : 1 ≤ k) (_hkn : k + h = n + 1) (l : ℤ) (hl : 0 ≤ l)
      (X : Finset ℤ)
      (hsubA : ∀ j : Fin h, addrQubit ((k : ℤ) + (j.1 : ℤ)) ∈ X)
      (hsubD : Finset.Icc l (l + ((2 ^ h : ℕ) : ℤ) - 1) ⊆ X)
      (σ : Store QRAMCVar ℤ) (args : Fin 3 → Store QRAMCVar ℤ → ℤ),
      args 0 σ = l → args 1 σ = l + ((2 ^ h : ℕ) : ℤ) - 1 → args 2 σ = (k : ℤ) →
      RQCUnitEval intQubitTyOf qubitBasisFam (fun _ : QRAMLitProc ↦ 3) .param
        (qramLiteralEnv n) X (.call .u args) σ σ
        (permUnitary (controlledDataPerm X k hk h l (l + ((2 ^ h : ℕ) : ℤ) - 1) hl
          hsubA hsubD (qramTreePerm l h) (qramTreePerm_apply_of_not_mem l h)))
  | 0, k, hk, hkn, l, hl, X, hsubA, hsubD, σ, args, _ha0, _ha1, ha2 => by
      let σ₁ := updateSimul σ qramParamsEmb (fun i ↦ args i σ)
      have hk1 : σ₁ .k = (k : ℤ) := by
        have h := updateSimul_apply_eq σ qramParamsEmb (fun i ↦ args i σ) 2
        change σ₁ .k = args 2 σ at h
        exact h.trans ha2
      have hb : decide (σ₁ .k ≤ (n : ℤ)) = false := by
        simp only [hk1, decide_eq_false_iff_not]; omega
      have h1 : permUnitary (controlledDataPerm X k hk 0 l (l + ((2 ^ 0 : ℕ) : ℤ) - 1) hl
          hsubA hsubD (qramTreePerm l 0) (qramTreePerm_apply_of_not_mem l 0)) = 1 := by
        rw [← permUnitary_one]
        congr 1
      rw [h1]
      exact .call_param_preserve intQubitTyOf qubitBasisFam (fun _ : QRAMLitProc ↦ 3)
        (.iteSkip_false intQubitTyOf qubitBasisFam (fun _ : QRAMLitProc ↦ 3) hb)
  | h + 1, k, hk, hkn, l, hl, X, hsubA, hsubD, σ, args, ha0, ha1, ha2 => by
      let σ₁ := updateSimul σ qramParamsEmb (fun i ↦ args i σ)
      have hl1 : σ₁ .l = l := by
        have h' := updateSimul_apply_eq σ qramParamsEmb (fun i ↦ args i σ) 0
        change σ₁ .l = args 0 σ at h'
        exact h'.trans ha0
      have hr1 : σ₁ .r = l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1 := by
        have h' := updateSimul_apply_eq σ qramParamsEmb (fun i ↦ args i σ) 1
        change σ₁ .r = args 1 σ at h'
        exact h'.trans ha1
      have hk1 : σ₁ .k = (k : ℤ) := by
        have h' := updateSimul_apply_eq σ qramParamsEmb (fun i ↦ args i σ) 2
        change σ₁ .k = args 2 σ at h'
        exact h'.trans ha2
      have hb : decide (σ₁ .k ≤ (n : ℤ)) = true := by
        simp only [hk1, decide_eq_true_eq]; omega
      let σ₂ := updateSimul σ₁ qramLocalMEmb (fun _ ↦ (σ₁ .l + σ₁ .r) / 2)
      have hl2 : σ₂ .l = l := by
        dsimp only [σ₂]
        rw [updateSimul_apply_ne σ₁ qramLocalMEmb _
          (fun _ ↦ by change QRAMCVar.m ≠ .l; decide), hl1]
      have hr2 : σ₂ .r = l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1 := by
        dsimp only [σ₂]
        rw [updateSimul_apply_ne σ₁ qramLocalMEmb _
          (fun _ ↦ by change QRAMCVar.m ≠ .r; decide), hr1]
      have hk2 : σ₂ .k = (k : ℤ) := by
        dsimp only [σ₂]
        rw [updateSimul_apply_ne σ₁ qramLocalMEmb _
          (fun _ ↦ by change QRAMCVar.m ≠ .k; decide), hk1]
      have hm2 : σ₂ .m = l + ((2 ^ h : ℕ) : ℤ) - 1 := by
        have h' := updateSimul_apply_eq σ₁ qramLocalMEmb (fun _ ↦ (σ₁ .l + σ₁ .r) / 2) 0
        change σ₂ .m = (σ₁ .l + σ₁ .r) / 2 at h'
        rw [h', hl1, hr1, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
        omega
      have hkX : addrQubit (k : ℤ) ∈ X := by simpa using hsubA 0
      have hkX₂ : addrQubit (σ₂ .k) ∈ X := by rwa [hk2]
      let X' := X \ regFinset (intReg1 (addrQubit (σ₂ .k)))
      have hsubA' : ∀ j : Fin h, addrQubit (((k + 1 : ℕ) : ℤ) + (j.1 : ℤ)) ∈ X' := by
        intro j
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · convert hsubA j.succ using 1
          dsimp [addrQubit]; simp; ring
        · rw [mem_regFinset_intReg1, hk2]; dsimp [addrQubit]; omega
      have hsubD' : Finset.Icc l (l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1) ⊆ X' := by
        intro z hz
        refine Finset.mem_sdiff.mpr ⟨hsubD hz, ?_⟩
        rw [mem_regFinset_intReg1, hk2]
        have := (Finset.mem_Icc.mp hz).1; dsimp [addrQubit]; omega
      have h2posZ : (1 : ℤ) ≤ ((2 ^ h : ℕ) : ℤ) := Int.ofNat_le.mpr (Nat.two_pow_pos h)
      have h2succZ : ((2 ^ (h + 1) : ℕ) : ℤ) = 2 * ((2 ^ h : ℕ) : ℤ) := by
        rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]; ring
      have hsubD_left : Finset.Icc l (l + ((2 ^ h : ℕ) : ℤ) - 1) ⊆ X' :=
        Finset.Subset.trans (Finset.Icc_subset_Icc_right (by omega)) hsubD'
      have hsubD_right : Finset.Icc (l + ((2 ^ h : ℕ) : ℤ))
          (l + ((2 ^ h : ℕ) : ℤ) + ((2 ^ h : ℕ) : ℤ) - 1) ⊆ X' :=
        Finset.Subset.trans (Finset.Icc_subset_Icc (by omega) (by omega)) hsubD'
      have hrec0 := qramLiteral_unitEval_aux n h (k + 1) (by omega) (by omega) l hl X'
        hsubA' hsubD_left σ₂
        (fun i s ↦ match i with | ⟨0, _⟩ => s .l | ⟨1, _⟩ => s .m | ⟨2, _⟩ => s .k + 1)
        (by simpa using hl2) (by simpa using hm2) (by simp [hk2, Nat.cast_add])
      have hrec1 := qramLiteral_unitEval_aux n h (k + 1) (by omega) (by omega)
        (l + ((2 ^ h : ℕ) : ℤ)) (by omega) X' hsubA' hsubD_right σ₂
        (fun i s ↦ match i with | ⟨0, _⟩ => s .m + 1 | ⟨1, _⟩ => s .r | ⟨2, _⟩ => s .k + 1)
        (by change σ₂ .m + 1 = _; rw [hm2]; omega)
        (by change σ₂ .r = _; rw [hr2, h2succZ]; omega)
        (by simp [hk2, Nat.cast_add])
      have hne_sw : l ≠ l + ((2 ^ h : ℕ) : ℤ) := by omega
      have hlX' : l ∈ X' := hsubD' (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      have hm1X' : l + ((2 ^ h : ℕ) : ℤ) ∈ X' := hsubD' (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hpres_sw := swap_pres_of_mem X' hlX' hm1X'
      have hswap := qramSwap_unitEval (fun _ : QRAMLitProc ↦ 3) (qramLiteralEnv n) X' σ₂
        (fun s ↦ s .l) (fun s ↦ s .m + 1) hl2 (by rw [hm2]; omega) hne_sw hlX' hm1X' hpres_sw
      have hbr1_eq :
          permUnitary (liftIndexPerm X' (Equiv.swap l (l + ((2 ^ h : ℕ) : ℤ))) hpres_sw) *
            permUnitary (controlledDataPerm X' (k + 1) (by omega) h (l + ((2 ^ h : ℕ) : ℤ))
              (l + ((2 ^ h : ℕ) : ℤ) + ((2 ^ h : ℕ) : ℤ) - 1) (by omega) hsubA' hsubD_right
              (qramTreePerm (l + ((2 ^ h : ℕ) : ℤ)) h)
              (qramTreePerm_apply_of_not_mem (l + ((2 ^ h : ℕ) : ℤ)) h)) =
          permUnitary (controlledDataPerm X' (k + 1) (by omega) h l
            (l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1) hl hsubA' hsubD'
            (fun b ↦ Equiv.swap l (l + ((2 ^ h : ℕ) : ℤ)) *
              qramTreePerm (l + ((2 ^ h : ℕ) : ℤ)) h b)
            (fun b z hz ↦ by
              simp only [Equiv.Perm.coe_mul, Function.comp_apply]
              have hnot_r : z ∉ Finset.Icc (l + ((2 ^ h : ℕ) : ℤ))
                  (l + ((2 ^ h : ℕ) : ℤ) + ((2 ^ h : ℕ) : ℤ) - 1) := by
                rw [Finset.mem_Icc] at hz ⊢; omega
              rw [qramTreePerm_apply_of_not_mem _ h b z hnot_r]
              rw [Finset.mem_Icc] at hz
              have hne1 : z ≠ l := by omega
              have hne2 : z ≠ l + ((2 ^ h : ℕ) : ℤ) := by omega
              exact Equiv.swap_apply_of_ne_of_ne hne1 hne2)) := by
        rw [← permUnitary_mul]
        congr 1; ext x ⟨q, hq⟩
        rw [Equiv.Perm.mul_apply, liftIndexPerm_apply, controlledDataPerm_apply,
          controlledDataPerm_apply]
        congr 1
      have hbr0_eq :
          permUnitary (controlledDataPerm X' (k + 1) (by omega) h l
            (l + ((2 ^ h : ℕ) : ℤ) - 1) hl hsubA' hsubD_left (qramTreePerm l h)
            (qramTreePerm_apply_of_not_mem l h)) =
          permUnitary (controlledDataPerm X' (k + 1) (by omega) h l
            (l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1) hl hsubA' hsubD' (qramTreePerm l h)
            (fun b z hz ↦ qramTreePerm_apply_of_not_mem l h b z (by
              rw [Finset.mem_Icc] at hz ⊢; omega))) := by
        congr 1
      have hbr1 := RQCUnitEval.seq hrec1 hswap
      rw [hbr1_eq] at hbr1
      rw [hbr0_eq] at hrec0
      have hqif := RQCUnitEval.compQif1 (fun s : Store QRAMCVar ℤ ↦ addrQubit (s .k)) hkX₂
        hrec0 hbr1
      have hsupp_l : ∀ b z, z ∉ Finset.Icc l (l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1) →
          qramTreePerm l h b z = z :=
        fun b z hz ↦ qramTreePerm_apply_of_not_mem l h b z (by
          rw [Finset.mem_Icc] at hz ⊢; omega)
      have hsupp_r : ∀ b z, z ∉ Finset.Icc l (l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1) →
          (Equiv.swap l (l + ((2 ^ h : ℕ) : ℤ)) *
            qramTreePerm (l + ((2 ^ h : ℕ) : ℤ)) h b) z = z := fun b z hz ↦ by
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        have hnot_r : z ∉ Finset.Icc (l + ((2 ^ h : ℕ) : ℤ))
            (l + ((2 ^ h : ℕ) : ℤ) + ((2 ^ h : ℕ) : ℤ) - 1) := by
          rw [Finset.mem_Icc] at hz ⊢; omega
        rw [qramTreePerm_apply_of_not_mem _ h b z hnot_r]
        rw [Finset.mem_Icc] at hz
        have hne1 : z ≠ l := by omega
        have hne2 : z ≠ l + ((2 ^ h : ℕ) : ℤ) := by omega
        exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
      have hmux :
          compMultiplexor1 X (addrQubit (σ₂ .k)) hkX₂
            (permUnitary (controlledDataPerm X' (k + 1) (by omega) h l
              (l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1) hl hsubA' hsubD' (qramTreePerm l h) hsupp_l))
            (permUnitary (controlledDataPerm X' (k + 1) (by omega) h l
              (l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1) hl hsubA' hsubD'
              (fun b ↦ Equiv.swap l (l + ((2 ^ h : ℕ) : ℤ)) *
                qramTreePerm (l + ((2 ^ h : ℕ) : ℤ)) h b) hsupp_r)) =
          permUnitary (controlledDataPerm X k hk (h + 1) l (l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1) hl
            hsubA hsubD (qramTreePerm l (h + 1)) (qramTreePerm_apply_of_not_mem l (h + 1))) := by
        have hstep := multiplexor_controlledDataPerm X k hk h l (l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1)
          hl hsubA hsubD (qramTreePerm l h)
          (fun b ↦ Equiv.swap l (l + ((2 ^ h : ℕ) : ℤ)) *
            qramTreePerm (l + ((2 ^ h : ℕ) : ℤ)) h b)
          hsupp_l hsupp_r
        have hsubA'' : ∀ j : Fin h, addrQubit (((k + 1 : ℕ) : ℤ) + (j.1 : ℤ)) ∈
            X \ regFinset (intReg1 (addrQubit (k : ℤ))) := by
          intro j; have h' := hsubA' j; dsimp only [X'] at h'; rwa [hk2] at h'
        have hsubD'' : Finset.Icc l (l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1) ⊆
            X \ regFinset (intReg1 (addrQubit (k : ℤ))) := by
          intro z hz; have h' := hsubD' hz; dsimp only [X'] at h'; rwa [hk2] at h'
        have heq_mux := compMultiplexor1_controlledDataPerm_eq X (congr_arg addrQubit hk2)
          hkX₂ hkX (k + 1) (by omega) h l (l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1) hl
          hsubA' hsubA'' hsubD' hsubD''
          (qramTreePerm l h)
          (fun b ↦ Equiv.swap l (l + ((2 ^ h : ℕ) : ℤ)) *
            qramTreePerm (l + ((2 ^ h : ℕ) : ℤ)) h b)
          hsupp_l hsupp_r
        rw [heq_mux, hstep]
        rfl
      rw [hmux] at hqif
      exact .call_param_preserve intQubitTyOf qubitBasisFam (fun _ : QRAMLitProc ↦ 3)
        (.iteSkip_true intQubitTyOf qubitBasisFam (fun _ : QRAMLitProc ↦ 3) hb
          (.block_preserve intQubitTyOf qubitBasisFam (fun _ : QRAMLitProc ↦ 3)
            qramLocalMEmb (fun _ s ↦ (s .l + s .r) / 2) hqif))

/-- Literal Example 6.3 (`main.tex:414–424`): for all `n : ℕ`, classical stores `σ`, and states
`|ψ⟩`, calling `U(0, 2^n - 1, 1)` terminates, preserves `σ`, and applies `qramTreeUnitary n`. -/
theorem example63_literal_qram_multiStep (n : ℕ) (σ : Store QRAMCVar ℤ)
    (ψ : QState intQubitTyOf qubitBasisFam (qramVars n)) :
    RQCMultiStep intQubitTyOf qubitBasisFam (fun _ : QRAMLitProc ↦ 3) .param
      (qramLiteralEnv n) (qramVars n)
      (some (.call .u (fun i _ ↦ match i with
        | ⟨0, _⟩ => 0 | ⟨1, _⟩ => ((2 ^ n : ℕ) : ℤ) - 1 | ⟨2, _⟩ => 1)), σ, ψ)
      (none, σ, unitaryEquiv (qramTreeUnitary n) ψ) := by
  have hsubD0 : Finset.Icc (0 : ℤ) (0 + ((2 ^ n : ℕ) : ℤ) - 1) ⊆ qramVars n := by
    rw [zero_add]; exact Finset.Icc_subset_Icc_left (by omega)
  have heval := qramLiteral_unitEval_aux n n 1 le_rfl (by omega) 0 le_rfl (qramVars n)
    (addrQubit_mem_qramVars n) hsubD0
    σ (fun i _ ↦ match i with
      | ⟨0, _⟩ => 0 | ⟨1, _⟩ => ((2 ^ n : ℕ) : ℤ) - 1 | ⟨2, _⟩ => 1)
    rfl (by simp) rfl
  have hEq :
      permUnitary (controlledDataPerm (qramVars n) 1 le_rfl n 0 (0 + ((2 ^ n : ℕ) : ℤ) - 1)
        le_rfl (addrQubit_mem_qramVars n) hsubD0 (qramTreePerm 0 n)
        (qramTreePerm_apply_of_not_mem 0 n)) =
      qramTreeUnitary n := by
    apply Subtype.ext; ext y x
    rw [permUnitary_apply, qramTreeUnitary, permUnitary_apply]
    congr 1
  rw [hEq] at heval
  exact rqcMultiStep_of_unitEval intQubitTyOf qubitBasisFam (fun _ : QRAMLitProc ↦ 3) heval ψ

/-- Slot-0 readout theorem for literal Example 6.3: on every basis configuration `x`, the output
configuration produced by `U(0, 2^n - 1, 1)` places `D[j]` into slot `q_D[0]`, where
`j = bitsToNat (address bits of x)`. -/
theorem example63_literal_qram_slot0_readout (n : ℕ)
    (x : QConfig intQubitTyOf qubitBasisFam (qramVars n)) :
    let addrBits : Fin n → Bool := fun i ↦
      x ⟨addrQubit ((1 : ℤ) + (i.1 : ℤ)), addrQubit_mem_qramVars n i⟩
    let j := bitsToNat addrBits
    (controlledDataPerm (qramVars n) 1 le_rfl n 0 (((2 ^ n : ℕ) : ℤ) - 1) le_rfl
        (addrQubit_mem_qramVars n)
        (Finset.Icc_subset_Icc_left (by omega))
        (qramTreePerm 0 n)
        (fun b z hz ↦ qramTreePerm_apply_of_not_mem 0 n b z (by simpa using hz)) x)
      ⟨0, zero_mem_qramVars n⟩ =
    x ⟨(j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by have := bitsToNat_lt addrBits; omega⟩⟩ := by
  rw [controlledDataPerm_apply]
  congr 1
  apply Subtype.ext
  simpa using qramTreePerm_symm_apply_left 0 n _

/-- Counterexample to Equation (17) (`\label{eq:QRAM}`, `main.tex:408`) for literal Example 6.3
(`main.tex:414–424`): at `n = 2`, address `j = 2` (`|10⟩`), and data `|1, 0, 0, 0⟩`, literal
`U(0, 3, 1)` terminates in `|2⟩|0, 0, 1, 0⟩`, which differs from the cyclic prefix shift
`|2⟩|0, 1, 0, 0⟩` specified by Equation (17). -/
theorem example63_literal_qram_ne_eq_qram (σ : Store QRAMCVar ℤ) :
    let x : QConfig intQubitTyOf qubitBasisFam (qramVars 2) :=
      fun q ↦ decide (q.1 = -1 ∨ q.1 = 0)
    unitaryEquiv (qramTreeUnitary 2) (ket x) ≠ unitaryEquiv (qramEqShiftUnitary 2) (ket x) ∧
      RQCMultiStep intQubitTyOf qubitBasisFam (fun _ : QRAMLitProc ↦ 3) .param
        (qramLiteralEnv 2) (qramVars 2)
        (some (.call .u (fun i _ ↦ match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 1)),
          σ, ket x)
        (none, σ, unitaryEquiv (qramTreeUnitary 2) (ket x)) := by
  intro x
  refine ⟨?_, example63_literal_qram_multiStep 2 σ (ket x)⟩
  intro h
  have hsubA2 : ∀ j : Fin 2, addrQubit ((1 : ℤ) + (j.1 : ℤ)) ∈ qramVars 2 :=
    addrQubit_mem_qramVars 2
  have hsubD2 : Finset.Icc (0 : ℤ) (((2 ^ 2 : ℕ) : ℤ) - 1) ⊆ qramVars 2 :=
    Finset.Icc_subset_Icc_left (by omega)
  have hsuppT : ∀ b : Fin 2 → Bool, ∀ z, z ∉ Finset.Icc (0 : ℤ) (((2 ^ 2 : ℕ) : ℤ) - 1) →
      qramTreePerm 0 2 b z = z :=
    fun b z hz ↦ qramTreePerm_apply_of_not_mem 0 2 b z (by simpa using hz)
  have hsuppS : ∀ b : Fin 2 → Bool, ∀ z, z ∉ Finset.Icc (0 : ℤ) (((2 ^ 2 : ℕ) : ℤ) - 1) →
      qramEqShiftPerm 0 (bitsToNat b) z = z :=
    fun b z hz ↦ qramEqShiftPerm_apply_of_not_mem 0 (bitsToNat b) z (by
      rw [Finset.mem_Icc] at hz ⊢; have := bitsToNat_lt b; omega)
  let cT := controlledDataPerm (qramVars 2) 1 le_rfl 2 0 (((2 ^ 2 : ℕ) : ℤ) - 1) le_rfl
    hsubA2 hsubD2 (qramTreePerm 0 2) hsuppT x
  let cS := controlledDataPerm (qramVars 2) 1 le_rfl 2 0 (((2 ^ 2 : ℕ) : ℤ) - 1) le_rfl
    hsubA2 hsubD2 (fun b ↦ qramEqShiftPerm 0 (bitsToNat b)) hsuppS x
  have hket : ket cT = ket cS := by
    unfold qramTreeUnitary qramEqShiftUnitary at h
    rwa [unitaryEquiv_permUnitary_ket, unitaryEquiv_permUnitary_ket] at h
  have hcfg : cT = cS := by
    by_contra hne
    have h1 := congr_arg (fun φ : QState intQubitTyOf qubitBasisFam (qramVars 2) ↦
      φ.ofLp cT) hket
    simp [ket_apply, hne] at h1
  have hbx : (fun j : Fin 2 ↦ x ⟨addrQubit (((1 : ℕ) : ℤ) + (j.1 : ℤ)), hsubA2 j⟩) =
      fun j : Fin 2 ↦ decide (j.1 = 0) := by
    funext j; fin_cases j <;> simp [x, addrQubit]
  have htree1 : (qramTreePerm 0 2 (fun j : Fin 2 ↦ decide (j.1 = 0))).symm 1 = 1 := by
    simp [qramTreePerm, Equiv.swap_apply_of_ne_of_ne]
  have hshift1 : (qramEqShiftPerm 0 (bitsToNat (fun j : Fin 2 ↦ decide (j.1 = 0)))).symm 1 = 0 := by
    have hbn : bitsToNat (fun j : Fin 2 ↦ decide (j.1 = 0)) = 2 := by
      rw [bitsToNat_succ, bitsToNat_succ, bitsToNat_zero]; decide
    rw [hbn]
    rfl
  have h1mem : (1 : ℤ) ∈ qramVars 2 := Finset.mem_Icc.mpr ⟨by omega, by norm_num⟩
  have hL : cT ⟨1, h1mem⟩ = false := by
    dsimp only [cT]
    rw [controlledDataPerm_apply]
    have hsub : (⟨(qramTreePerm 0 2
          (fun j : Fin 2 ↦ x ⟨addrQubit (((1 : ℕ) : ℤ) + (j.1 : ℤ)), hsubA2 j⟩)).symm 1,
        (controlledDataPerm_pres (qramVars 2) 0 (((2 ^ 2 : ℕ) : ℤ) - 1) hsubD2 _ (hsuppT _) _).mpr
          (by rw [Equiv.apply_symm_apply]; exact h1mem)⟩ : qramVars 2) = ⟨1, h1mem⟩ :=
      Subtype.ext (by rw [hbx]; exact htree1)
    rw [hsub]; rfl
  have hR : cS ⟨1, h1mem⟩ = true := by
    dsimp only [cS]
    rw [controlledDataPerm_apply]
    have hsub : (⟨(qramEqShiftPerm 0 (bitsToNat
          (fun j : Fin 2 ↦ x ⟨addrQubit (((1 : ℕ) : ℤ) + (j.1 : ℤ)), hsubA2 j⟩))).symm 1,
        (controlledDataPerm_pres (qramVars 2) 0 (((2 ^ 2 : ℕ) : ℤ) - 1) hsubD2 _ (hsuppS _) _).mpr
          (by rw [Equiv.apply_symm_apply]; exact h1mem)⟩ : qramVars 2) = ⟨0, zero_mem_qramVars 2⟩ :=
      Subtype.ext (by rw [hbx]; exact hshift1)
    rw [hsub]; rfl
  have hfalse : false = true := hL.symm.trans ((congr_fun hcfg ⟨1, h1mem⟩).trans hR)
  cases hfalse

/-! ### Repaired Recursive Cyclic-Shift QRAQM in `RQC⁺⁺` Literally Achieving Equation (17) -/

/-- Procedure identifiers for repaired recursive cyclic-shift QRAQM in `RQC⁺⁺`:
`uCyc` (arity 3: `(l, r, k)`) and `shiftRight` (arity 2: `(a, b)`). -/
inductive QRAMRepProc : Type where
  | uCyc
  | shiftRight
  deriving DecidableEq

/-- Procedure arities for `QRAMRepProc`. -/
public abbrev qramRepArity : QRAMRepProc → ℕ
  | .uCyc => 3
  | .shiftRight => 2

/-- Embedding of formal parameter tuple `(l, r)` for `ShiftRight(l, r)`. -/
@[expose] public def qramShiftParamsEmb : Fin 2 ↪ QRAMCVar :=
  ⟨fun i ↦ if i = 0 then .l else .r, by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Repaired recursive QRAQM in `RQC⁺⁺` literally realizing Equation (17):
* `ShiftRight(l, r) ⇐ if l < r then SWAP[q_D[r - 1], q_D[r]]; ShiftRight(l, r - 1) fi`
* `U_cyc(l, r, k) ⇐ if k ≤ n then begin local m := ⌊(l + r) / 2⌋;`
  `qif[q_a[k]] (|0⟩ → U_cyc(l, m, k + 1) □ |1⟩ → U_cyc(m + 1, r, k + 1); ShiftRight(l, m + 1))`
  `fiq end fi` -/
noncomputable def qramRepairedEnv (n : ℕ) :
    ProcEnv (CVar := QRAMCVar) (CVal := ℤ) intQubitTyOf qubitBasisFam qramRepArity
  | .shiftRight =>
      { params := qramShiftParamsEmb
        body :=
          RQCProg.iteSkip intQubitTyOf qubitBasisFam qramRepArity
            (fun σ ↦ decide (σ .l < σ .r))
            (.seq
              (intGate2 (fun σ ↦ dataQubit (σ .r - 1)) (fun σ ↦ dataQubit (σ .r))
                (fun _ ↦ qramSwapGate))
              (.call .shiftRight (fun i σ ↦ if i = 0 then σ .l else σ .r - 1))) }
  | .uCyc =>
      { params := qramParamsEmb
        body :=
          RQCProg.iteSkip intQubitTyOf qubitBasisFam qramRepArity
            (fun σ ↦ decide (σ .k ≤ (n : ℤ)))
            (.block qramLocalMEmb (fun _ σ ↦ (σ .l + σ .r) / 2)
              (compQif1 (fun σ ↦ addrQubit (σ .k))
                (.call .uCyc (fun i σ ↦ match i with
                  | ⟨0, _⟩ => σ .l | ⟨1, _⟩ => σ .m | ⟨2, _⟩ => σ .k + 1))
                (.seq
                  (.call .uCyc (fun i σ ↦ match i with
                    | ⟨0, _⟩ => σ .m + 1 | ⟨1, _⟩ => σ .r | ⟨2, _⟩ => σ .k + 1))
                  (.call .shiftRight (fun i σ ↦ if i = 0 then σ .l else σ .m + 1))))) }

private theorem qramShiftRight_unitEval (n : ℕ) :
    ∀ (d : ℕ) (a : ℤ) (X : Finset ℤ) (hsub : Finset.Icc a (a + (d : ℤ)) ⊆ X)
      (σ : Store QRAMCVar ℤ) (args : Fin 2 → Store QRAMCVar ℤ → ℤ),
      args 0 σ = a → args 1 σ = a + (d : ℤ) →
      have hpres : ∀ z, z ∈ X ↔ qramEqShiftPerm a d z ∈ X := by
        intro z
        by_cases hz : z ∈ Finset.Icc a (a + (d : ℤ))
        · have hmem : qramEqShiftPerm a d z ∈ Finset.Icc a (a + (d : ℤ)) := by
            by_contra hnot
            have hfix := qramEqShiftPerm_apply_of_not_mem a d (qramEqShiftPerm a d z) hnot
            exact hnot (by rw [(qramEqShiftPerm a d).injective hfix]; exact hz)
          exact ⟨fun _ ↦ hsub hmem, fun _ ↦ hsub hz⟩
        · rw [qramEqShiftPerm_apply_of_not_mem a d z hz]
      RQCUnitEval intQubitTyOf qubitBasisFam qramRepArity .param (qramRepairedEnv n) X
        (.call .shiftRight args) σ σ (permUnitary (liftIndexPerm X (qramEqShiftPerm a d) hpres))
  | 0, a, X, hsub, σ, args, ha0, ha1 => by
      intro hpres
      let σ₁ := updateSimul σ qramShiftParamsEmb (fun i ↦ args i σ)
      have hl1 : σ₁ .l = a := by
        have h := updateSimul_apply_eq σ qramShiftParamsEmb (fun i ↦ args i σ) 0
        change σ₁ .l = args 0 σ at h; exact h.trans ha0
      have hr1 : σ₁ .r = a := by
        have h := updateSimul_apply_eq σ qramShiftParamsEmb (fun i ↦ args i σ) 1
        change σ₁ .r = args 1 σ at h; rw [h, ha1]; simp
      have hb : decide (σ₁ .l < σ₁ .r) = false := by simp [hl1, hr1]
      have h1 : permUnitary (liftIndexPerm X (qramEqShiftPerm a 0) hpres) = 1 := by
        rw [← permUnitary_one]
        congr 1; ext x ⟨q, hq⟩
        dsimp [liftIndexPerm]
        congr 1; apply Subtype.ext; dsimp only; rw [qramEqShiftPerm_zero]; rfl
      rw [h1]
      exact .call_param_preserve intQubitTyOf qubitBasisFam qramRepArity
        (.iteSkip_false intQubitTyOf qubitBasisFam qramRepArity hb)
  | d + 1, a, X, hsub, σ, args, ha0, ha1 => by
      intro hpres
      let σ₁ := updateSimul σ qramShiftParamsEmb (fun i ↦ args i σ)
      have hl1 : σ₁ .l = a := by
        have h := updateSimul_apply_eq σ qramShiftParamsEmb (fun i ↦ args i σ) 0
        change σ₁ .l = args 0 σ at h; exact h.trans ha0
      have hr1 : σ₁ .r = a + (d : ℤ) + 1 := by
        have h := updateSimul_apply_eq σ qramShiftParamsEmb (fun i ↦ args i σ) 1
        change σ₁ .r = args 1 σ at h; rw [h, ha1]; push_cast; omega
      have hb : decide (σ₁ .l < σ₁ .r) = true := by
        simp only [hl1, hr1, decide_eq_true_eq]; omega
      have hne_sw : a + (d : ℤ) ≠ a + (d : ℤ) + 1 := by omega
      have h1X : a + (d : ℤ) ∈ X := hsub (Finset.mem_Icc.mpr ⟨by omega, by push_cast; omega⟩)
      have h2X : a + (d : ℤ) + 1 ∈ X := hsub (Finset.mem_Icc.mpr ⟨by omega, by push_cast; omega⟩)
      have hpres_sw := swap_pres_of_mem X h1X h2X
      have hswap := qramSwap_unitEval qramRepArity (qramRepairedEnv n) X σ₁
        (fun s ↦ s .r - 1) (fun s ↦ s .r) (by rw [hr1]; omega) hr1 hne_sw h1X h2X hpres_sw
      have hsub_prev : Finset.Icc a (a + (d : ℤ)) ⊆ X :=
        Finset.Subset.trans (Finset.Icc_subset_Icc_right (by push_cast; omega)) hsub
      have hrec := qramShiftRight_unitEval n d a X hsub_prev σ₁
        (fun i s ↦ if i = 0 then s .l else s .r - 1)
        (by simpa using hl1) (by dsimp; rw [hr1]; omega)
      have hpres_prev : ∀ z, z ∈ X ↔ qramEqShiftPerm a d z ∈ X :=
        controlledDataPerm_pres X a (a + (d : ℤ)) hsub_prev (qramEqShiftPerm a d)
          (qramEqShiftPerm_apply_of_not_mem a d)
      have hmul :
          permUnitary (liftIndexPerm X (qramEqShiftPerm a d) hpres_prev) *
            permUnitary (liftIndexPerm X (Equiv.swap (a + (d : ℤ)) (a + (d : ℤ) + 1)) hpres_sw) =
          permUnitary (liftIndexPerm X (qramEqShiftPerm a (d + 1)) hpres) := by
        rw [← permUnitary_mul, ← liftIndexPerm_mul]
        congr 1; ext x ⟨q, hq⟩
        rw [liftIndexPerm_apply, liftIndexPerm_apply]
        congr 1; apply Subtype.ext; dsimp only
        rw [qramEqShiftPerm_succ_eq_mul_swap]
      have hseq := RQCUnitEval.seq hswap hrec
      rw [hmul] at hseq
      exact .call_param_preserve intQubitTyOf qubitBasisFam qramRepArity
        (.iteSkip_true intQubitTyOf qubitBasisFam qramRepArity hb hseq)

private theorem qramRepaired_unitEval_aux (n : ℕ) :
    ∀ (h : ℕ) (k : ℕ) (hk : 1 ≤ k) (_hkn : k + h = n + 1) (l : ℤ) (hl : 0 ≤ l)
      (X : Finset ℤ)
      (hsubA : ∀ j : Fin h, addrQubit ((k : ℤ) + (j.1 : ℤ)) ∈ X)
      (hsubD : Finset.Icc l (l + ((2 ^ h : ℕ) : ℤ) - 1) ⊆ X)
      (σ : Store QRAMCVar ℤ) (args : Fin 3 → Store QRAMCVar ℤ → ℤ),
      args 0 σ = l → args 1 σ = l + ((2 ^ h : ℕ) : ℤ) - 1 → args 2 σ = (k : ℤ) →
      RQCUnitEval intQubitTyOf qubitBasisFam qramRepArity .param (qramRepairedEnv n) X
        (.call .uCyc args) σ σ
        (permUnitary (controlledDataPerm X k hk h l (l + ((2 ^ h : ℕ) : ℤ) - 1) hl
          hsubA hsubD (fun b ↦ qramEqShiftPerm l (bitsToNat b))
          (fun b z hz ↦ qramEqShiftPerm_apply_of_not_mem l (bitsToNat b) z (by
            rw [Finset.mem_Icc] at hz ⊢; have := bitsToNat_lt b; omega))))
  | 0, k, hk, hkn, l, hl, X, hsubA, hsubD, σ, args, _ha0, _ha1, ha2 => by
      let σ₁ := updateSimul σ qramParamsEmb (fun i ↦ args i σ)
      have hk1 : σ₁ .k = (k : ℤ) := by
        have h := updateSimul_apply_eq σ qramParamsEmb (fun i ↦ args i σ) 2
        change σ₁ .k = args 2 σ at h; exact h.trans ha2
      have hb : decide (σ₁ .k ≤ (n : ℤ)) = false := by
        simp only [hk1, decide_eq_false_iff_not]; omega
      have hsupp0 : ∀ b : Fin 0 → Bool, ∀ z, z ∉ Finset.Icc l (l + ((2 ^ 0 : ℕ) : ℤ) - 1) →
          qramEqShiftPerm l (bitsToNat b) z = z :=
        fun b z hz ↦ qramEqShiftPerm_apply_of_not_mem l (bitsToNat b) z (by
          rw [Finset.mem_Icc] at hz ⊢; have := bitsToNat_lt b; omega)
      have h1 : permUnitary (controlledDataPerm X k hk 0 l (l + ((2 ^ 0 : ℕ) : ℤ) - 1) hl
          hsubA hsubD (fun b ↦ qramEqShiftPerm l (bitsToNat b)) hsupp0) = 1 := by
        rw [← permUnitary_one]
        congr 1; ext x ⟨q, hq⟩
        rw [controlledDataPerm_apply, Equiv.Perm.one_apply]
        congr 1; apply Subtype.ext; dsimp only; rw [bitsToNat_zero, qramEqShiftPerm_zero]; rfl
      rw [h1]
      exact .call_param_preserve intQubitTyOf qubitBasisFam qramRepArity
        (.iteSkip_false intQubitTyOf qubitBasisFam qramRepArity hb)
  | h + 1, k, hk, hkn, l, hl, X, hsubA, hsubD, σ, args, ha0, ha1, ha2 => by
      let σ₁ := updateSimul σ qramParamsEmb (fun i ↦ args i σ)
      have hl1 : σ₁ .l = l := by
        have h' := updateSimul_apply_eq σ qramParamsEmb (fun i ↦ args i σ) 0
        change σ₁ .l = args 0 σ at h'; exact h'.trans ha0
      have hr1 : σ₁ .r = l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1 := by
        have h' := updateSimul_apply_eq σ qramParamsEmb (fun i ↦ args i σ) 1
        change σ₁ .r = args 1 σ at h'; exact h'.trans ha1
      have hk1 : σ₁ .k = (k : ℤ) := by
        have h' := updateSimul_apply_eq σ qramParamsEmb (fun i ↦ args i σ) 2
        change σ₁ .k = args 2 σ at h'; exact h'.trans ha2
      have hb : decide (σ₁ .k ≤ (n : ℤ)) = true := by
        simp only [hk1, decide_eq_true_eq]; omega
      let σ₂ := updateSimul σ₁ qramLocalMEmb (fun _ ↦ (σ₁ .l + σ₁ .r) / 2)
      have hl2 : σ₂ .l = l := by
        dsimp only [σ₂]
        rw [updateSimul_apply_ne σ₁ qramLocalMEmb _
          (fun _ ↦ by change QRAMCVar.m ≠ .l; decide), hl1]
      have hr2 : σ₂ .r = l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1 := by
        dsimp only [σ₂]
        rw [updateSimul_apply_ne σ₁ qramLocalMEmb _
          (fun _ ↦ by change QRAMCVar.m ≠ .r; decide), hr1]
      have hk2 : σ₂ .k = (k : ℤ) := by
        dsimp only [σ₂]
        rw [updateSimul_apply_ne σ₁ qramLocalMEmb _
          (fun _ ↦ by change QRAMCVar.m ≠ .k; decide), hk1]
      have hm2 : σ₂ .m = l + ((2 ^ h : ℕ) : ℤ) - 1 := by
        have h' := updateSimul_apply_eq σ₁ qramLocalMEmb (fun _ ↦ (σ₁ .l + σ₁ .r) / 2) 0
        change σ₂ .m = (σ₁ .l + σ₁ .r) / 2 at h'
        rw [h', hl1, hr1, pow_succ, Nat.cast_mul, Nat.cast_ofNat]; omega
      have hkX : addrQubit (k : ℤ) ∈ X := by simpa using hsubA 0
      have hkX₂ : addrQubit (σ₂ .k) ∈ X := by rwa [hk2]
      let X' := X \ regFinset (intReg1 (addrQubit (σ₂ .k)))
      have hsubA' : ∀ j : Fin h, addrQubit (((k + 1 : ℕ) : ℤ) + (j.1 : ℤ)) ∈ X' := by
        intro j
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · convert hsubA j.succ using 1
          dsimp [addrQubit]; simp; ring
        · rw [mem_regFinset_intReg1, hk2]; dsimp [addrQubit]; omega
      have hsubD' : Finset.Icc l (l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1) ⊆ X' := by
        intro z hz
        refine Finset.mem_sdiff.mpr ⟨hsubD hz, ?_⟩
        rw [mem_regFinset_intReg1, hk2]
        have := (Finset.mem_Icc.mp hz).1; dsimp [addrQubit]; omega
      have h2posZ : (1 : ℤ) ≤ ((2 ^ h : ℕ) : ℤ) := Int.ofNat_le.mpr (Nat.two_pow_pos h)
      have h2succZ : ((2 ^ (h + 1) : ℕ) : ℤ) = 2 * ((2 ^ h : ℕ) : ℤ) := by
        rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]; ring
      have hsubD_left : Finset.Icc l (l + ((2 ^ h : ℕ) : ℤ) - 1) ⊆ X' :=
        Finset.Subset.trans (Finset.Icc_subset_Icc_right (by omega)) hsubD'
      have hsubD_right : Finset.Icc (l + ((2 ^ h : ℕ) : ℤ))
          (l + ((2 ^ h : ℕ) : ℤ) + ((2 ^ h : ℕ) : ℤ) - 1) ⊆ X' :=
        Finset.Subset.trans (Finset.Icc_subset_Icc (by omega) (by omega)) hsubD'
      have hsubD_shift : Finset.Icc l (l + ((2 ^ h : ℕ) : ℤ)) ⊆ X' :=
        Finset.Subset.trans (Finset.Icc_subset_Icc_right (by omega)) hsubD'
      have hrec0 := qramRepaired_unitEval_aux n h (k + 1) (by omega) (by omega) l hl X'
        hsubA' hsubD_left σ₂
        (fun i s ↦ match i with | ⟨0, _⟩ => s .l | ⟨1, _⟩ => s .m | ⟨2, _⟩ => s .k + 1)
        (by simpa using hl2) (by simpa using hm2) (by simp [hk2, Nat.cast_add])
      have hrec1 := qramRepaired_unitEval_aux n h (k + 1) (by omega) (by omega)
        (l + ((2 ^ h : ℕ) : ℤ)) (by omega) X' hsubA' hsubD_right σ₂
        (fun i s ↦ match i with | ⟨0, _⟩ => s .m + 1 | ⟨1, _⟩ => s .r | ⟨2, _⟩ => s .k + 1)
        (by change σ₂ .m + 1 = _; rw [hm2]; omega)
        (by change σ₂ .r = _; rw [hr2, h2succZ]; omega)
        (by simp [hk2, Nat.cast_add])
      have hsh := qramShiftRight_unitEval n (2 ^ h) l X' hsubD_shift σ₂
        (fun i s ↦ if i = 0 then s .l else s .m + 1)
        (by simpa using hl2) (by change σ₂ .m + 1 = _; rw [hm2]; omega)
      have hsupp_l : ∀ b : Fin h → Bool, ∀ z,
          z ∉ Finset.Icc l (l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1) →
          qramEqShiftPerm l (bitsToNat b) z = z :=
        fun b z hz ↦ qramEqShiftPerm_apply_of_not_mem l (bitsToNat b) z (by
          rw [Finset.mem_Icc] at hz ⊢; have := bitsToNat_lt b; omega)
      have hsupp_r : ∀ b : Fin h → Bool, ∀ z,
          z ∉ Finset.Icc l (l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1) →
          qramEqShiftPerm l (2 ^ h + bitsToNat b) z = z :=
        fun b z hz ↦ qramEqShiftPerm_apply_of_not_mem l (2 ^ h + bitsToNat b) z (by
          rw [Finset.mem_Icc] at hz ⊢; have := bitsToNat_lt b; rw [Nat.cast_add]; omega)
      have hsupp_l0 : ∀ b : Fin h → Bool, ∀ z,
          z ∉ Finset.Icc l (l + ((2 ^ h : ℕ) : ℤ) - 1) →
          qramEqShiftPerm l (bitsToNat b) z = z :=
        fun b z hz ↦ qramEqShiftPerm_apply_of_not_mem l (bitsToNat b) z (by
          rw [Finset.mem_Icc] at hz ⊢; have := bitsToNat_lt b; omega)
      have hsupp_r0 : ∀ b : Fin h → Bool, ∀ z,
          z ∉ Finset.Icc (l + ((2 ^ h : ℕ) : ℤ))
            (l + ((2 ^ h : ℕ) : ℤ) + ((2 ^ h : ℕ) : ℤ) - 1) →
          qramEqShiftPerm (l + ((2 ^ h : ℕ) : ℤ)) (bitsToNat b) z = z :=
        fun b z hz ↦ qramEqShiftPerm_apply_of_not_mem _ (bitsToNat b) z (by
          rw [Finset.mem_Icc] at hz ⊢; have := bitsToNat_lt b; omega)
      have hpres_sh : ∀ z, z ∈ X' ↔ qramEqShiftPerm l (2 ^ h) z ∈ X' :=
        controlledDataPerm_pres X' l (l + ((2 ^ h : ℕ) : ℤ)) hsubD_shift (qramEqShiftPerm l (2 ^ h))
          (qramEqShiftPerm_apply_of_not_mem l (2 ^ h))
      have hbr0_eq :
          permUnitary (controlledDataPerm X' (k + 1) (by omega) h l (l + ((2 ^ h : ℕ) : ℤ) - 1)
            hl hsubA' hsubD_left (fun b ↦ qramEqShiftPerm l (bitsToNat b)) hsupp_l0) =
          permUnitary (controlledDataPerm X' (k + 1) (by omega) h l
            (l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1) hl hsubA' hsubD'
            (fun b ↦ qramEqShiftPerm l (bitsToNat b)) hsupp_l) := by
        congr 1
      have hbr1_eq :
          permUnitary (liftIndexPerm X' (qramEqShiftPerm l (2 ^ h)) hpres_sh) *
            permUnitary (controlledDataPerm X' (k + 1) (by omega) h (l + ((2 ^ h : ℕ) : ℤ))
              (l + ((2 ^ h : ℕ) : ℤ) + ((2 ^ h : ℕ) : ℤ) - 1) (by omega) hsubA' hsubD_right
              (fun b ↦ qramEqShiftPerm (l + ((2 ^ h : ℕ) : ℤ)) (bitsToNat b)) hsupp_r0) =
          permUnitary (controlledDataPerm X' (k + 1) (by omega) h l
            (l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1) hl hsubA' hsubD'
            (fun b ↦ qramEqShiftPerm l (2 ^ h + bitsToNat b)) hsupp_r) := by
        rw [← permUnitary_mul]
        congr 1; ext x ⟨q, hq⟩
        rw [Equiv.Perm.mul_apply, liftIndexPerm_apply, controlledDataPerm_apply,
          controlledDataPerm_apply]
        congr 1; apply Subtype.ext; dsimp only
        rw [← qramEqShiftPerm_add l (2 ^ h)]
        rfl
      have hbr1 := RQCUnitEval.seq hrec1 hsh
      rw [hbr1_eq] at hbr1
      rw [hbr0_eq] at hrec0
      have hqif := RQCUnitEval.compQif1 (fun s : Store QRAMCVar ℤ ↦ addrQubit (s .k)) hkX₂
        hrec0 hbr1
      have hmux :
          compMultiplexor1 X (addrQubit (σ₂ .k)) hkX₂
            (permUnitary (controlledDataPerm X' (k + 1) (by omega) h l
              (l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1) hl hsubA' hsubD'
              (fun b ↦ qramEqShiftPerm l (bitsToNat b)) hsupp_l))
            (permUnitary (controlledDataPerm X' (k + 1) (by omega) h l
              (l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1) hl hsubA' hsubD'
              (fun b ↦ qramEqShiftPerm l (2 ^ h + bitsToNat b)) hsupp_r)) =
          permUnitary (controlledDataPerm X k hk (h + 1) l (l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1) hl
            hsubA hsubD (fun b ↦ qramEqShiftPerm l (bitsToNat b))
            (fun b z hz ↦ qramEqShiftPerm_apply_of_not_mem l (bitsToNat b) z (by
              rw [Finset.mem_Icc] at hz ⊢; have := bitsToNat_lt b; omega))) := by
        have hstep := multiplexor_controlledDataPerm X k hk h l (l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1)
          hl hsubA hsubD
          (fun b ↦ qramEqShiftPerm l (bitsToNat b))
          (fun b ↦ qramEqShiftPerm l (2 ^ h + bitsToNat b))
          hsupp_l hsupp_r
        have hsubA'' : ∀ j : Fin h, addrQubit (((k + 1 : ℕ) : ℤ) + (j.1 : ℤ)) ∈
            X \ regFinset (intReg1 (addrQubit (k : ℤ))) := by
          intro j; have h' := hsubA' j; dsimp only [X'] at h'; rwa [hk2] at h'
        have hsubD'' : Finset.Icc l (l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1) ⊆
            X \ regFinset (intReg1 (addrQubit (k : ℤ))) := by
          intro z hz; have h' := hsubD' hz; dsimp only [X'] at h'; rwa [hk2] at h'
        have heq_mux := compMultiplexor1_controlledDataPerm_eq X (congr_arg addrQubit hk2)
          hkX₂ hkX (k + 1) (by omega) h l (l + ((2 ^ (h + 1) : ℕ) : ℤ) - 1) hl
          hsubA' hsubA'' hsubD' hsubD''
          (fun b ↦ qramEqShiftPerm l (bitsToNat b))
          (fun b ↦ qramEqShiftPerm l (2 ^ h + bitsToNat b))
          hsupp_l hsupp_r
        rw [heq_mux, hstep]
        congr 1; ext x ⟨q, hq⟩
        rw [controlledDataPerm_apply, controlledDataPerm_apply]
        congr 1; apply Subtype.ext; dsimp only
        rw [bitsToNat_succ]
        by_cases hb0 : x ⟨addrQubit ((k : ℤ) + ((0 : Fin (h + 1)).1 : ℤ)), hsubA 0⟩ = true
        · simp only [hb0, ↓reduceIte]
        · simp only [hb0, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [hmux] at hqif
      exact .call_param_preserve intQubitTyOf qubitBasisFam qramRepArity
        (.iteSkip_true intQubitTyOf qubitBasisFam qramRepArity hb
          (.block_preserve intQubitTyOf qubitBasisFam qramRepArity
            qramLocalMEmb (fun _ s ↦ (s .l + s .r) / 2) hqif))

/-- Repaired Example 6.3: for all `n : ℕ`, classical stores `σ`, and quantum states `|ψ⟩`,
calling `U_cyc(0, 2^n - 1, 1)` terminates, preserves `σ`, and literally implements the QRAQM
transformation of Equation (17) (`\label{eq:QRAM}`, `main.tex:408`). -/
theorem example63_repaired_qram_multiStep (n : ℕ) (σ : Store QRAMCVar ℤ)
    (ψ : QState intQubitTyOf qubitBasisFam (qramVars n)) :
    RQCMultiStep intQubitTyOf qubitBasisFam qramRepArity .param (qramRepairedEnv n) (qramVars n)
      (some (.call .uCyc (fun i _ ↦ match i with
        | ⟨0, _⟩ => 0 | ⟨1, _⟩ => ((2 ^ n : ℕ) : ℤ) - 1 | ⟨2, _⟩ => 1)), σ, ψ)
      (none, σ, unitaryEquiv (qramEqShiftUnitary n) ψ) := by
  have hsubD0 : Finset.Icc (0 : ℤ) (0 + ((2 ^ n : ℕ) : ℤ) - 1) ⊆ qramVars n := by
    rw [zero_add]; exact Finset.Icc_subset_Icc_left (by omega)
  have hsupp0 : ∀ b : Fin n → Bool, ∀ z,
      z ∉ Finset.Icc (0 : ℤ) (0 + ((2 ^ n : ℕ) : ℤ) - 1) →
      qramEqShiftPerm 0 (bitsToNat b) z = z :=
    fun b z hz ↦ qramEqShiftPerm_apply_of_not_mem 0 (bitsToNat b) z (by
      rw [Finset.mem_Icc] at hz ⊢; have := bitsToNat_lt b; omega)
  have heval := qramRepaired_unitEval_aux n n 1 le_rfl (by omega) 0 le_rfl (qramVars n)
    (addrQubit_mem_qramVars n) hsubD0
    σ (fun i _ ↦ match i with
      | ⟨0, _⟩ => 0 | ⟨1, _⟩ => ((2 ^ n : ℕ) : ℤ) - 1 | ⟨2, _⟩ => 1)
    rfl (by simp) rfl
  have hEq :
      permUnitary (controlledDataPerm (qramVars n) 1 le_rfl n 0 (0 + ((2 ^ n : ℕ) : ℤ) - 1)
        le_rfl (addrQubit_mem_qramVars n) hsubD0 (fun b ↦ qramEqShiftPerm 0 (bitsToNat b)) hsupp0) =
      qramEqShiftUnitary n := by
    apply Subtype.ext; ext y x
    rw [permUnitary_apply, qramEqShiftUnitary, permUnitary_apply]
    congr 1
  rw [hEq] at heval
  exact rqcMultiStep_of_unitEval intQubitTyOf qubitBasisFam qramRepArity heval ψ

end Papers.arxiv_2311_01725
