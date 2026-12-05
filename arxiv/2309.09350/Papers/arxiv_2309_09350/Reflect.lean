module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Bagherimehrab, Alan Aspuru-Guzik,
   "Efficient Quantum Algorithm for All Quantum Wavelet Transforms", arXiv:2309.09350,
   https://arxiv.org/abs/2309.09350, DOI: https://doi.org/10.1088/2058-9565/ad3d7f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09350.MultiToffoli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Zero-State Reflection Operator (`arXiv:2309.09350`, Section 4.1 Lemma 3)

This module formalizes Section 4.1 Lemma 3 of Bagherimehrab and Aspuru-Guzik,
*Efficient Quantum Algorithm for All Quantum Wavelet Transforms* (`arXiv:2309.09350`),
together with a general phase-kickback helper `eval_phaseKickback_ket`:

* **Case-1 counterexample** (`reflect_typo_not_unitary`): the literal formula
  `|0^m⟩⟨0^m| - I_m` printed at line 889 (missing the factor of `2`) annihilates `|0^m⟩` and is
  therefore not unitary.
* **Repaired Lemma 3** (`lemma_reflect`): exact implementation of the true reflection operator
  `R_m = 2|0^m⟩⟨0^m| - I_m` (Section 2.3, Eq. (27)) up to global phase `-1` using `1` ancilla,
  `m - 2` borrowed qubits (`m ≥ 3`), exact `2` Hadamards, `2m + 2` NOT gates, and `4m - 8`
  Toffoli gates.
* **1-borrowed-qubit variant** (`lemma_reflect_one_borr`): implements `R_m` (`m ≥ 3`) up to
  global phase `-1` using `1` ancilla, `1` borrowed qubit, `2` Hadamards, `2m + 2` NOTs, and
  `≤ 8m` Toffolis.

## Main definitions

* `reflectCodes`, `reflectOneBorrCodes`: explicit `GateCode` reflection circuits.

## Main results

* `eval_phaseKickback_ket`: phase kickback `|x⟩|0⟩ ↦ (-1)^{P x}|x⟩|0⟩` via `[X, H] ++ gs ++ [H, X]`.
* `reflect_typo_not_unitary`: disproof of unitarity for line 889's typo `|0^m⟩⟨0^m| - I_m`.
* `lemma_reflect`, `lemma_reflect_one_borr`: repaired Lemma 3 with exact gate counts.
-/

public section

namespace Papers.arxiv_2309_09350

open Cslib.Quantum Cslib.Quantum.GateCode Matrix Finset

/-- **Counterexample to Lemma 3's literal formula `|0^m⟩⟨0^m| - I_m` (line 889)**:
missing the factor of `2`, the matrix annihilates `|0^m⟩` and is not unitary for any `m`. -/
theorem reflect_typo_not_unitary (m : ℕ) :
    literalReflectTypoMatrix m ∉ unitaryGroup (Fin (2 ^ m)) ℂ := by
  intro hU
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose] at hU
  have h00 := congrFun (congrFun hU ⟨0, Nat.two_pow_pos m⟩) ⟨0, Nat.two_pow_pos m⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at h00
  have hzero : ∑ k : Fin (2 ^ m),
      literalReflectTypoMatrix m ⟨0, Nat.two_pow_pos m⟩ k *
        (literalReflectTypoMatrix m)ᴴ k ⟨0, Nat.two_pow_pos m⟩ = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [literalReflectTypoMatrix_apply]
    by_cases hk : (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m)) = k
    · subst hk; simp
    · simp
  rw [hzero] at h00
  simp at h00

/-- Unitarity of the true reflection `R_m = 2|0^m⟩⟨0^m| - I_m` (Section 2.3, Eq. (27)). -/
theorem zeroReflectionMatrix_mem_unitaryGroup (m : ℕ) :
    zeroReflectionMatrix m ∈ unitaryGroup (Fin (2 ^ m)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single i]
  · rw [zeroReflectionMatrix_apply, conjTranspose_apply, zeroReflectionMatrix_apply]
    by_cases h : i = j
    · subst h; split_ifs <;> simp
    · simp [h, Ne.symm h]
  · intro k _ hk
    rw [zeroReflectionMatrix_apply]; simp [Ne.symm hk]
  · simp

/-- Action of a single Hadamard gate code `(true, a, [])` on a basis state `|x⟩`. -/
theorem eval_hadamardCode_ket {N a : ℕ} (ha : a < N) (x : Fin N → Bool) :
    Circuit.eval (Circuit.ofCodes N [(true, a, [])]) (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (Function.update x ⟨a, ha⟩ false) +
        (if x ⟨a, ha⟩ then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
          ket (Function.update x ⟨a, ha⟩ true) := by
  simp only [Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil, toPlacedGate?, ha,
    ↓reduceDIte, Circuit.eval_cons, Circuit.eval_nil]
  let A : Fin 1 ↪ Fin N := ⟨![⟨a, ha⟩], fun i j _ => Subsingleton.elim i j⟩
  change PlacedGate.eval ⟨1, Gate.hadamard, A⟩ (ket x) = _
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  have hagree_iff : (∀ j, ¬ (A 0 = j) → y j = x j) ↔
      y = Function.update x ⟨a, ha⟩ false ∨ y = Function.update x ⟨a, ha⟩ true := by
    constructor
    · intro h
      cases hy : y ⟨a, ha⟩
      · left
        funext j
        by_cases hj : j = ⟨a, ha⟩
        · subst hj; simp [hy]
        · rw [Function.update_of_ne hj]
          exact h j (Ne.symm hj)
      · right
        funext j
        by_cases hj : j = ⟨a, ha⟩
        · subst hj; simp [hy]
        · rw [Function.update_of_ne hj]
          exact h j (Ne.symm hj)
    · rintro (rfl | rfl) j hj
      · exact Function.update_of_ne (Ne.symm hj) _ x
      · exact Function.update_of_ne (Ne.symm hj) _ x
  have hcond_eq : (∀ j : Fin N, (¬ ∃ i, A i = j) → y j = x j) ↔
      (∀ j, ¬ (A 0 = j) → y j = x j) := by
    constructor
    · intro h j hj
      exact h j fun ⟨i, hi⟩ => hj (by rw [Subsingleton.elim i 0] at hi; exact hi)
    · intro h j hj
      exact h j fun hi => hj ⟨0, hi⟩
  rw [if_congr hcond_eq rfl rfl]
  by_cases hag : ∀ j, ¬ (A 0 = j) → y j = x j
  · conv_lhs => rw [ite_eq_left_iff.mpr fun h => absurd hag h]
    have hA0 : A 0 = ⟨a, ha⟩ := rfl
    rcases hagree_iff.mp hag with rfl | rfl
    · have hne : Function.update x ⟨a, ha⟩ false ≠ Function.update x ⟨a, ha⟩ true := by
        intro h; have := congrFun h ⟨a, ha⟩; simp at this
      simp only [↓reduceIte, mul_one, hne, mul_zero, add_zero]
      rw [Gate.hadamard_apply]
      simp [Function.comp_apply, hA0]
    · have hne : Function.update x ⟨a, ha⟩ true ≠ Function.update x ⟨a, ha⟩ false := by
        intro h; have := congrFun h ⟨a, ha⟩; simp at this
      simp only [hne, ↓reduceIte, mul_zero, mul_one, zero_add]
      rw [Gate.hadamard_apply]
      cases hxa : x ⟨a, ha⟩ <;> simp [Function.comp_apply, hA0, hxa]
  · conv_lhs => rw [ite_eq_right_iff.mpr fun h => absurd h hag]
    have hnot := mt hagree_iff.mpr hag
    push Not at hnot
    simp [hnot.1, hnot.2]

/-- General phase-kickback lemma: wrapping a classical circuit `gs` that flips ancilla `a` iff
predicate `P x` holds with `[X(a), H(a)]` before and `[H(a), X(a)]` after applies the exact
phase `(-1)^{P x}` on any basis state `|x⟩` with `x a = false`. -/
theorem eval_phaseKickback_ket {N a : ℕ} (ha : a < N) (gs : List GateCode)
    (hcls : IsClassical N gs) (P : (Fin N → Bool) → Bool)
    (x : Fin N → Bool) (hxa : x ⟨a, ha⟩ = false)
    (hrun : ∀ b : Bool,
      classicalRun gs (Function.update x ⟨a, ha⟩ b) =
        Function.update x ⟨a, ha⟩ (b ^^ P x)) :
    let full : List GateCode :=
      [(false, a, []), (true, a, [])] ++ gs ++ [(true, a, []), (false, a, [])]
    Circuit.eval (Circuit.ofCodes N full) (ket x) =
      (if P x then (-1 : ℂ) else 1) • ket x := by
  intro full
  have hX : ∀ y : Fin N → Bool,
      Circuit.eval (Circuit.ofCodes N [(false, a, [])]) (ket y) =
        ket (Function.update y ⟨a, ha⟩ (!y ⟨a, ha⟩)) := fun y => by
    have hcls1 : IsClassical N [(false, a, [])] := by
      intro g hg; simp only [List.mem_singleton] at hg; subst hg
      exact ⟨rfl, by simp, by simp, fun q hq => by
        simp only [List.mem_singleton] at hq; rw [hq]; exact ha⟩
    rw [Circuit.eval_ofCodes_ket hcls1]
    simp [classicalStep, ha]
  have hsplit : Circuit.ofCodes N full =
      Circuit.ofCodes N [(false, a, [])] ++ Circuit.ofCodes N [(true, a, [])] ++
      Circuit.ofCodes N gs ++ Circuit.ofCodes N [(true, a, [])] ++
      Circuit.ofCodes N [(false, a, [])] := by
    have hfa : full = [(false, a, [])] ++ [(true, a, [])] ++ gs ++
        [(true, a, [])] ++ [(false, a, [])] := by simp [full]
    rw [hfa]
    simp only [Circuit.ofCodes, List.filterMap_append]
  rw [hsplit]
  simp only [Circuit.eval_append]
  have h1 : Function.update x ⟨a, ha⟩ (!x ⟨a, ha⟩) = Function.update x ⟨a, ha⟩ true := by
    rw [hxa]; rfl
  rw [hX x, h1, eval_hadamardCode_ket ha]
  simp only [Function.update_idem, Function.update_self, ↓reduceIte, map_add, map_smul,
    Circuit.eval_ofCodes_ket hcls, hrun]
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hfx : Function.update x ⟨a, ha⟩ false = x := by
    rw [← hxa]; exact Function.update_eq_self _ _
  cases hPx : P x
  · simp only [Bool.false_xor, Bool.true_xor, Bool.false_eq_true, ↓reduceIte, one_smul]
    rw [eval_hadamardCode_ket ha, eval_hadamardCode_ket ha]
    simp only [Function.update_idem, Function.update_self, Bool.false_eq_true, ↓reduceIte,
      map_add, map_smul, hX, Bool.not_false, Bool.not_true, smul_add, smul_smul, hsq, hfx]
    ext y
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, neg_mul, mul_neg,
      neg_neg, hsq]
    ring
  · simp only [Bool.false_xor, Bool.true_xor, ↓reduceIte]
    rw [eval_hadamardCode_ket ha, eval_hadamardCode_ket ha]
    simp only [Function.update_idem, Function.update_self, Bool.false_eq_true, ↓reduceIte,
      map_add, map_smul, hX, Bool.not_true, smul_add, smul_smul, hsq, hfx]
    ext y
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, neg_mul, mul_neg, hsq]
    ring

/-- **Lemma 3 circuit** (Eq. (27)): implements `R_m = 2|0^m⟩⟨0^m| - I_m` (up to global `-1`
phase) on `m` system qubits, `1` ancilla (`m`), and `m - 2` borrowed qubits (`m + 1 .. 2m - 2`),
using exact `2` Hadamards, `2m + 2` NOTs, and `4m - 8` Toffolis. -/
def reflectCodes (m : ℕ) : List GateCode :=
  let sys := List.range m
  let borr := (List.range (m - 2)).map (· + (m + 1))
  [(false, m, []), (true, m, [])] ++
    (notLayerCodes sys ++ mctDirtyCodes sys borr m ++ notLayerCodes sys) ++
    [(true, m, []), (false, m, [])]

/-- Shared semantic correctness helper for any reflection circuit of the form
`[X(m), H(m)] ++ (notLayer [0..m-1] ++ mct ++ notLayer [0..m-1]) ++ [H(m), X(m)]`. -/
private theorem reflect_implements_of_mct {m b : ℕ} {mct : List GateCode}
    (hmct_cls : IsClassical (m + 1 + b) mct)
    (hmct_run : ∀ z : Fin (m + 1 + b) → Bool,
      classicalRun mct z = Function.update z ⟨m, by omega⟩
        (z ⟨m, by omega⟩ ^^ (List.range m).all (readBit z))) :
    let N := m + 1 + b
    let sys := List.range m
    let full := [(false, m, []), (true, m, [])] ++
      (notLayerCodes sys ++ mct ++ notLayerCodes sys) ++ [(true, m, []), (false, m, [])]
    ImplementsUpToPhase m 1 b (-1)
      (gateOfUnitary (zeroReflectionMatrix m) (zeroReflectionMatrix_mem_unitaryGroup m))
      (Circuit.ofCodes N full) := by
  intro N sys full
  rw [implementsUpToPhase_iff]
  intro x g
  have hm_lt : m < N := by dsimp [N]; omega
  have hsys_lt : ∀ q ∈ sys, q < N := fun q hq => by
    simp only [sys, N, List.mem_range] at hq ⊢; omega
  let body := notLayerCodes sys ++ mct ++ notLayerCodes sys
  have hbody_cls : IsClassical N body := by
    simp only [body, IsClassical.append]
    exact ⟨⟨notLayerCodes_isClassical hsys_lt, hmct_cls⟩, notLayerCodes_isClassical hsys_lt⟩
  let st := combineRegs x (fun _ : Fin 1 => false) g
  have hst_m : st ⟨m, hm_lt⟩ = false := combineRegs_anc x (fun _ : Fin 1 => false) g 0
  let P : (Fin N → Bool) → Bool := fun z => decide (∀ i : Fin m, z ⟨i.val, by omega⟩ = false)
  have hrun_body : ∀ bit : Bool,
      classicalRun body (Function.update st ⟨m, hm_lt⟩ bit) =
        Function.update st ⟨m, hm_lt⟩ (bit ^^ P st) := by
    intro bit
    set z₀ := Function.update st ⟨m, hm_lt⟩ bit
    have h1 : ∀ p : Fin N, classicalRun (notLayerCodes sys) z₀ p =
        if p.val < m then !z₀ p else z₀ p := fun p => by
      simpa [sys, List.mem_range] using classicalRun_notLayerCodes List.nodup_range hsys_lt z₀ p
    have hm_not : ¬ (m < m) := by omega
    have hall : sys.all (readBit (classicalRun (notLayerCodes sys) z₀)) = P st := by
      have hiff : sys.all (readBit (classicalRun (notLayerCodes sys) z₀)) = true ↔
          P st = true := by
        simp only [List.all_eq_true, sys, List.mem_range, P, decide_eq_true_eq]
        constructor
        · intro h i
          have hi := h i.val i.isLt
          rw [readBit_of_lt _ (by omega), h1 ⟨i.val, by omega⟩] at hi
          simp only [i.isLt, ↓reduceIte, Bool.not_eq_true'] at hi
          have hne : (⟨i.val, by omega⟩ : Fin N) ≠ ⟨m, hm_lt⟩ := fun heq => by
            have := congrArg Fin.val heq; dsimp at this; omega
          simpa [z₀, hne] using hi
        · intro h k hk
          rw [readBit_of_lt _ (by omega), h1 ⟨k, by omega⟩]
          simp only [hk, ↓reduceIte, Bool.not_eq_true']
          have hne : (⟨k, by omega⟩ : Fin N) ≠ ⟨m, hm_lt⟩ := fun heq => by
            have := congrArg Fin.val heq; dsimp at this; omega
          simpa [z₀, hne] using h ⟨k, hk⟩
      cases ha : sys.all (readBit (classicalRun (notLayerCodes sys) z₀)) <;>
        cases hb : P st <;> simp_all
    funext p
    simp only [body, classicalRun_append]
    rw [hmct_run, classicalRun_notLayerCodes List.nodup_range hsys_lt]
    simp only [sys, List.mem_range]
    by_cases hp : p.val < m
    · have hne : p ≠ ⟨m, hm_lt⟩ := fun heq => by
        have := congrArg Fin.val heq; dsimp at this; omega
      simp only [hp, ↓reduceIte, Function.update_of_ne hne]
      rw [show classicalRun (notLayerCodes (List.range m)) z₀ p = !z₀ p by
        simpa [sys, hp] using h1 p]
      simp [z₀, hne]
    · simp only [hp, ↓reduceIte]
      by_cases hpm : p = ⟨m, hm_lt⟩
      · subst hpm
        rw [Function.update_self, Function.update_self]
        rw [show classicalRun (notLayerCodes (List.range m)) z₀ ⟨m, hm_lt⟩ = z₀ ⟨m, hm_lt⟩ by
          simpa [sys, hm_not] using h1 ⟨m, hm_lt⟩]
        simpa [sys, z₀] using congrArg (bit ^^ ·) hall
      · rw [Function.update_of_ne hpm, Function.update_of_ne hpm]
        simpa [sys, hp, z₀, hpm] using h1 p
  have hpk := eval_phaseKickback_ket hm_lt body hbody_cls P st hst_m hrun_body
  change Circuit.eval (Circuit.ofCodes N full) (ket st) = _
  rw [show full = [(false, m, []), (true, m, [])] ++ body ++
      [(true, m, []), (false, m, [])] from rfl, hpk]
  have hP_iff : P st = true ↔ bitsToNat x = 0 := by
    simp only [P, decide_eq_true_eq, bitsToNat_eq_zero_iff, funext_iff]
    constructor
    · intro h i; simpa [st, combineRegs_sys] using h i
    · intro h i; simpa [st, combineRegs_sys] using h i
  symm
  rw [Finset.sum_eq_single x]
  · rw [gateOfUnitary_coe, ofFinMatrix_apply, zeroReflectionMatrix_apply]
    simp only [↓reduceIte, bitsEquivFin_apply_val, smul_smul]
    by_cases h0 : bitsToNat x = 0
    · have hPt : P st = true := hP_iff.mpr h0
      simp [st, h0, hPt]
    · have hPf : P st = false := by
        cases h : P st
        · rfl
        · exact absurd (hP_iff.mp h) h0
      simp [st, h0, hPf]
  · intro y _ hy
    rw [gateOfUnitary_coe, ofFinMatrix_apply, zeroReflectionMatrix_apply]
    have hne : bitsEquivFin m y ≠ bitsEquivFin m x := fun h => hy ((bitsEquivFin m).injective h)
    simp [hne]
  · simp

/-- **Lemma 3 of `arXiv:2309.09350`** (repaired from line 889's missing factor of `2` to match
Eq. (27) and Section 2.3): for every `m ≥ 3`, `R_m = 2|0^m⟩⟨0^m| - I_m` is implemented up to
global phase `-1` using `1` ancilla, `m - 2` borrowed qubits, exact `2` Hadamards, `2m + 2`
NOT gates, and `4m - 8` Toffoli gates (total `6m - 4` gates, zero CNOTs). -/
theorem lemma_reflect (m : ℕ) (hm : 3 ≤ m) :
    ∃ C : Circuit (m + 1 + (m - 2)),
      Circuit.IsOver CliffordToffoliGates C ∧
      countGate Gate.hadamard C = 2 ∧
      countGate Gate.not C = 2 * m + 2 ∧
      countGate Gate.toffoli C = 4 * m - 8 ∧
      C.length = 6 * m - 4 ∧
      ImplementsUpToPhase m 1 (m - 2) (-1)
        (gateOfUnitary (zeroReflectionMatrix m) (zeroReflectionMatrix_mem_unitaryGroup m)) C := by
  let N := m + 1 + (m - 2)
  let sys := List.range m
  let borr := (List.range (m - 2)).map (· + (m + 1))
  have hnd : (m :: (sys ++ borr)).Nodup := by
    rw [List.nodup_cons]
    refine ⟨fun h => ?_, ?_⟩
    · simp only [sys, borr, List.mem_append, List.mem_range, List.mem_map] at h
      rcases h with h | ⟨k, _, hk⟩ <;> omega
    · rw [List.nodup_append]
      refine ⟨List.nodup_range, List.nodup_range.map (fun _ _ h => by omega), fun a ha b hb _ => ?_⟩
      simp only [sys, borr, List.mem_range, List.mem_map] at ha hb
      obtain ⟨k, _, rfl⟩ := hb; omega
  have hlt : ∀ q ∈ m :: (sys ++ borr), q < N := by
    intro q hq
    simp only [sys, borr, List.mem_cons, List.mem_append, List.mem_range, List.mem_map] at hq
    rcases hq with rfl | h | ⟨k, hk, rfl⟩ <;> dsimp [N] <;> omega
  have hsys_lt : ∀ q ∈ sys, q < N := fun q hq => by
    simp only [sys, List.mem_range] at hq; dsimp [N]; omega
  have hmct_cls : IsClassical N (mctDirtyCodes sys borr m) := mctDirtyCodes_isClassical hnd hlt
  have hfull_wf : ∀ g ∈ reflectCodes m, WellFormed N g := by
    intro g hg
    simp only [reflectCodes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      or_assoc] at hg
    have hm_lt : m < N := by dsimp [N]; omega
    rcases hg with rfl | rfl | h | h | h | rfl | rfl
    · exact ⟨by simp, by simp, fun q hq => by
        simp only [List.mem_singleton] at hq; rw [hq]; exact hm_lt⟩
    · exact ⟨hm_lt, rfl⟩
    · exact (notLayerCodes_isClassical hsys_lt g h).2
    · exact (hmct_cls g h).2
    · exact (notLayerCodes_isClassical hsys_lt g h).2
    · exact ⟨hm_lt, rfl⟩
    · exact ⟨by simp, by simp, fun q hq => by
        simp only [List.mem_singleton] at hq; rw [hq]; exact hm_lt⟩
  have hmct_len : (mctDirtyCodes sys borr m).length = 4 * m - 8 := by
    simpa [sys] using mctDirtyCodes_length (ctrls := sys) (borr := borr) (tgt := m)
      (by simp [sys]; omega) (by simp [sys, borr]; omega)
  have hcount_H : countGate Gate.hadamard (Circuit.ofCodes N (reflectCodes m)) = 2 := by
    rw [countGate_ofCodes_hadamard hfull_wf]
    simp only [reflectCodes, List.countP_append, List.countP_cons, List.countP_nil,
      Bool.false_eq_true, ↓reduceIte, notLayerCodes_countP_hadamard]
    have h0_mct : (mctDirtyCodes sys borr m).countP (fun g => g.1) = 0 := by
      rw [List.countP_eq_zero]; intro g hg; simp [(mctDirtyCodes_all_toffoli g hg).1]
    dsimp only [sys, borr] at h0_mct
    rw [h0_mct]
  have hcount_X : countGate Gate.not (Circuit.ofCodes N (reflectCodes m)) = 2 * m + 2 := by
    rw [countGate_ofCodes_not hfull_wf]
    simp only [reflectCodes, List.countP_append, List.countP_cons, List.countP_nil,
      notLayerCodes_countP_not, List.length_range, Bool.not_false, Bool.not_true,
      List.isEmpty_nil, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have h_mct : (mctDirtyCodes sys borr m).countP (fun g => !g.1 && g.2.2.isEmpty) = 0 := by
      rw [List.countP_eq_zero]
      intro g hg
      have h2 := (mctDirtyCodes_all_toffoli g hg).2
      rcases g with ⟨b, t, cs⟩
      rcases cs with _ | _ <;> simp at h2 ⊢
    dsimp only [sys, borr] at h_mct
    rw [h_mct]; omega
  have hcount_T : countGate Gate.toffoli (Circuit.ofCodes N (reflectCodes m)) = 4 * m - 8 := by
    rw [countGate_ofCodes_toffoli hfull_wf]
    simp only [reflectCodes, List.countP_append, List.countP_cons, List.countP_nil,
      notLayerCodes_countP_toffoli, Bool.not_false, Bool.not_true, List.length_nil,
      Bool.true_and, Bool.false_and, OfNat.zero_ne_ofNat, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    have h_mct : (mctDirtyCodes sys borr m).countP (fun g => !g.1 && decide (g.2.2.length = 2)) =
        4 * m - 8 := by
      rw [← hmct_len, List.countP_eq_length]
      intro g hg
      obtain ⟨h1, h2⟩ := mctDirtyCodes_all_toffoli g hg
      simp [h1, h2]
    dsimp only [sys, borr] at h_mct
    rw [h_mct]; omega
  have hlen_full : (Circuit.ofCodes N (reflectCodes m)).length = 6 * m - 4 := by
    rw [length_ofCodes_of_wf hfull_wf]
    simp only [reflectCodes, List.length_append, List.length_cons, List.length_nil,
      notLayerCodes_length, List.length_range]
    dsimp only [sys, borr] at hmct_len
    rw [hmct_len]; omega
  refine ⟨Circuit.ofCodes N (reflectCodes m), isOver_ofCodes_cliffordToffoli _,
    hcount_H, hcount_X, hcount_T, hlen_full, ?_⟩
  exact reflect_implements_of_mct hmct_cls fun z =>
    classicalRun_mctDirtyCodes (by simp [sys]; omega) (by simp [sys, borr]; omega) hnd hlt z

/-- One-borrowed-qubit variant of Lemma 3 (`m ≥ 3`): `1` ancilla, `1` borrowed qubit,
`2` Hadamards, `2m + 2` NOTs, and `≤ 8m` Toffoli gates. -/
def reflectOneBorrCodes (m : ℕ) : List GateCode :=
  let sys := List.range m
  [(false, m, []), (true, m, [])] ++
    (notLayerCodes sys ++ mctOneBorrCodes sys (m + 1) m ++ notLayerCodes sys) ++
    [(true, m, []), (false, m, [])]

theorem lemma_reflect_one_borr (m : ℕ) (hm : 3 ≤ m) :
    ∃ C : Circuit (m + 1 + 1),
      Circuit.IsOver CliffordToffoliGates C ∧
      countGate Gate.hadamard C = 2 ∧
      countGate Gate.not C = 2 * m + 2 ∧
      countGate Gate.toffoli C ≤ 8 * m ∧
      C.length ≤ 10 * m + 4 ∧
      ImplementsUpToPhase m 1 1 (-1)
        (gateOfUnitary (zeroReflectionMatrix m) (zeroReflectionMatrix_mem_unitaryGroup m)) C := by
  let N := m + 1 + 1
  let sys := List.range m
  have hnd : (m :: (m + 1) :: sys).Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨fun h => ?_, fun h => ?_, List.nodup_range⟩
    · simp only [sys, List.mem_cons, List.mem_range] at h; omega
    · simp only [sys, List.mem_range] at h; omega
  have hlt : ∀ q ∈ m :: (m + 1) :: sys, q < N := by
    intro q hq
    simp only [sys, List.mem_cons, List.mem_range] at hq
    rcases hq with rfl | rfl | h <;> dsimp [N] <;> omega
  have hsys_lt : ∀ q ∈ sys, q < N := fun q hq => by
    simp only [sys, List.mem_range] at hq; dsimp [N]; omega
  have hmct_cls : IsClassical N (mctOneBorrCodes sys (m + 1) m) :=
    mctOneBorrCodes_isClassical hnd hlt
  have hfull_wf : ∀ g ∈ reflectOneBorrCodes m, WellFormed N g := by
    intro g hg
    simp only [reflectOneBorrCodes, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, or_assoc] at hg
    have hm_lt : m < N := by dsimp [N]; omega
    rcases hg with rfl | rfl | h | h | h | rfl | rfl
    · exact ⟨by simp, by simp, fun q hq => by
        simp only [List.mem_singleton] at hq; rw [hq]; exact hm_lt⟩
    · exact ⟨hm_lt, rfl⟩
    · exact (notLayerCodes_isClassical hsys_lt g h).2
    · exact (hmct_cls g h).2
    · exact (notLayerCodes_isClassical hsys_lt g h).2
    · exact ⟨hm_lt, rfl⟩
    · exact ⟨by simp, by simp, fun q hq => by
        simp only [List.mem_singleton] at hq; rw [hq]; exact hm_lt⟩
  have hmct_len : (mctOneBorrCodes sys (m + 1) m).length ≤ 8 * m := by
    simpa [sys] using mctOneBorrCodes_length (ctrls := sys) (b := m + 1) (tgt := m)
      (by simp [sys]; omega)
  have hcount_H : countGate Gate.hadamard (Circuit.ofCodes N (reflectOneBorrCodes m)) = 2 := by
    rw [countGate_ofCodes_hadamard hfull_wf]
    simp only [reflectOneBorrCodes, List.countP_append, List.countP_cons, List.countP_nil,
      Bool.false_eq_true, ↓reduceIte, notLayerCodes_countP_hadamard]
    have h0_mct : (mctOneBorrCodes sys (m + 1) m).countP (fun g => g.1) = 0 := by
      rw [List.countP_eq_zero]; intro g hg; simp [(mctOneBorrCodes_all_toffoli g hg).1]
    dsimp only [sys] at h0_mct
    rw [h0_mct]
  have hcount_X : countGate Gate.not (Circuit.ofCodes N (reflectOneBorrCodes m)) = 2 * m + 2 := by
    rw [countGate_ofCodes_not hfull_wf]
    simp only [reflectOneBorrCodes, List.countP_append, List.countP_cons, List.countP_nil,
      notLayerCodes_countP_not, List.length_range, Bool.not_false, Bool.not_true,
      List.isEmpty_nil, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have h_mct : (mctOneBorrCodes sys (m + 1) m).countP (fun g => !g.1 && g.2.2.isEmpty) = 0 := by
      rw [List.countP_eq_zero]
      intro g hg
      have h2 := (mctOneBorrCodes_all_toffoli g hg).2
      rcases g with ⟨b, t, cs⟩
      rcases cs with _ | _ <;> simp at h2 ⊢
    dsimp only [sys] at h_mct
    rw [h_mct]; omega
  have hcount_T : countGate Gate.toffoli (Circuit.ofCodes N (reflectOneBorrCodes m)) ≤ 8 * m := by
    rw [countGate_ofCodes_toffoli hfull_wf]
    simp only [reflectOneBorrCodes, List.countP_append, List.countP_cons, List.countP_nil,
      notLayerCodes_countP_toffoli, Bool.not_false, Bool.not_true, List.length_nil,
      Bool.true_and, Bool.false_and, OfNat.zero_ne_ofNat, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    have h_mct : (mctOneBorrCodes sys (m + 1) m).countP
        (fun g => !g.1 && decide (g.2.2.length = 2)) ≤ 8 * m :=
      List.countP_le_length.trans hmct_len
    dsimp only [sys] at h_mct
    omega
  have hlen_full : (Circuit.ofCodes N (reflectOneBorrCodes m)).length ≤ 10 * m + 4 := by
    rw [length_ofCodes_of_wf hfull_wf]
    simp only [reflectOneBorrCodes, List.length_append, List.length_cons, List.length_nil,
      notLayerCodes_length, List.length_range]
    dsimp only [sys] at hmct_len
    omega
  refine ⟨Circuit.ofCodes N (reflectOneBorrCodes m), isOver_ofCodes_cliffordToffoli _,
    hcount_H, hcount_X, hcount_T, hlen_full, ?_⟩
  exact reflect_implements_of_mct hmct_cls fun z =>
    classicalRun_mctOneBorrCodes (by simp [sys]; omega) hnd hlt z

end Papers.arxiv_2309_09350
