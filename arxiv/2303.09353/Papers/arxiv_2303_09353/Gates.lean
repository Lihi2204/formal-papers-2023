module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shang-Wei Lin, Si-Han Chen, Tzu-Fan Wang,
   Yean-Ru Chen, "A Quantum SMT Solver for Bit-Vector Theory", arXiv:2303.09353,
   https://arxiv.org/abs/2303.09353. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
import CslibFrontier.Computability.Circuit.Quantum.Code
import Mathlib.Tactic.FinCases

/-!
# Primitive Quantum Gates and Reverse-Circuit Uncomputation

This module defines placed quantum gates (`X`, `CNOT`, `CCNOT`, `Z`, `CZ`, and multi-controlled
`CNOT`) on top of `Cslib.Quantum.Circuit`, proves their exact computational-basis action on
`Cslib.Quantum.ket`, establishes self-inverse reverse-circuit cancellation (Section 3.5,
`arXiv:2303.09353`), proves the compute-`Z`-uncompute phase-kickback identity, and provides a
clean-ancilla `CCNOT`-cascade decomposition of `k`-controlled `NOT`.

## Main definitions

* `Papers.arxiv_2303_09353.multiCNOT`: `k`-controlled `NOT` unitary gate on `k + 1` qubits.
* `Papers.arxiv_2303_09353.xGate`, `cnotGate`, `ccnotGate`, `zGate`, `czGate`, `mcnotGate`:
  placed gates on an `N`-qubit register.
* `Papers.arxiv_2303_09353.IsSelfInverse`: predicate stating every gate in a circuit is an
  involution (`g.gate * g.gate = 1`).
* `Papers.arxiv_2303_09353.mcnotCascade`: `CCNOT`-cascade implementation of `(m + 3)`-controlled
  `NOT` using `m + 1` clean ancillas.

## Main results

* `Papers.arxiv_2303_09353.eval_xGate_ket`, `eval_cnotGate_ket`, `eval_ccnotGate_ket`,
  `eval_zGate_ket`, `eval_czGate_ket`, `eval_mcnotGate_ket`: exact computational-basis actions.
* `Papers.arxiv_2303_09353.eval_reverse_cancel`: `C.reverse` cancels any self-inverse circuit `C`.
* `Papers.arxiv_2303_09353.eval_compute_z_uncompute_ket`: compute-`Z`-uncompute phase kickback.
* `Papers.arxiv_2303_09353.eval_mcnotCascade_ket`: exactness of the `CCNOT` cascade for
  `(m + 3)`-controlled `NOT` with ancilla restoration.
-/

public section

namespace Papers.arxiv_2303_09353

open Cslib.Quantum

/-- The `k`-controlled `NOT` gate on `k + 1` qubits: controls on indices `0, ..., k - 1`,
target on `Fin.last k`. -/
noncomputable def multiCNOT (k : ℕ) : Gate (k + 1) :=
  Gate.ofInvolutive
    (fun x => Function.update x (Fin.last k)
      (x (Fin.last k) ^^ decide (∀ i : Fin k, x i.castSucc = true)))
    (fun x => by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp
      · simp)

/-- Wire embedding for a single qubit `t`. -/
private def wire1 {N : ℕ} (t : Fin N) : Fin 1 ↪ Fin N :=
  ⟨![t], fun i j _ => Subsingleton.elim i j⟩

/-- Wire embedding for two distinct qubits `(c, t)`. -/
private def wire2 {N : ℕ} (c t : Fin N) (h : c ≠ t) : Fin 2 ↪ Fin N :=
  ⟨![c, t], by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij h
    · exact absurd hij.symm h
    · rfl⟩

/-- Wire embedding for three pairwise distinct qubits `(c₁, c₂, t)`. -/
private def wire3 {N : ℕ} (c₁ c₂ t : Fin N)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) : Fin 3 ↪ Fin N :=
  ⟨![c₁, c₂, t], by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij h₁₂
    · exact absurd hij h₁t
    · exact absurd hij.symm h₁₂
    · rfl
    · exact absurd hij h₂t
    · exact absurd hij.symm h₁t
    · exact absurd hij.symm h₂t
    · rfl⟩

/-- Wire embedding appending a fresh target wire `t` after `k` control wires `ctrls`. -/
private def wireSnoc {N k : ℕ} (ctrls : Fin k ↪ Fin N) (t : Fin N)
    (ht : ∀ i, ctrls i ≠ t) : Fin (k + 1) ↪ Fin N :=
  ⟨Fin.lastCases t ctrls, by
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases (fun _ => rfl) (fun j' hij => ?_) j
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hij
      exact absurd hij.symm (ht j')
    · refine Fin.lastCases (fun hij => ?_) (fun j' hij => ?_) j
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hij
        exact absurd hij (ht i')
      · simp only [Fin.lastCases_castSucc] at hij
        exact congrArg Fin.castSucc (ctrls.injective hij)⟩

/-- Placed Pauli-`X` (`NOT`) gate on qubit `t`. -/
noncomputable def xGate {N : ℕ} (t : Fin N) : PlacedGate N :=
  ⟨1, Gate.not, wire1 t⟩

/-- Placed `CNOT` gate with control `c` and target `t`. -/
noncomputable def cnotGate {N : ℕ} (c t : Fin N) (h : c ≠ t) : PlacedGate N :=
  ⟨2, Gate.cnot, wire2 c t h⟩

/-- Placed `CCNOT` (Toffoli) gate with controls `c₁, c₂` and target `t`. -/
noncomputable def ccnotGate {N : ℕ} (c₁ c₂ t : Fin N)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) : PlacedGate N :=
  ⟨3, Gate.toffoli, wire3 c₁ c₂ t h₁₂ h₁t h₂t⟩

/-- Placed Pauli-`Z` gate on qubit `t`. -/
noncomputable def zGate {N : ℕ} (t : Fin N) : PlacedGate N :=
  ⟨1, Gate.pauliZ, wire1 t⟩

/-- Placed controlled-`Z` (`CZ`) gate with control `c` and target `t`. -/
noncomputable def czGate {N : ℕ} (c t : Fin N) (h : c ≠ t) : PlacedGate N :=
  ⟨2, Gate.controlled Gate.pauliZ, wire2 c t h⟩

/-- Placed `k`-controlled `NOT` gate with controls `ctrls` and target `t`. -/
noncomputable def mcnotGate {N k : ℕ} (ctrls : Fin k ↪ Fin N) (t : Fin N)
    (ht : ∀ i, ctrls i ≠ t) : PlacedGate N :=
  ⟨k + 1, multiCNOT k, wireSnoc ctrls t ht⟩

/-- Action of `xGate t` on a computational basis state `|x⟩`. -/
theorem eval_xGate_ket {N : ℕ} (t : Fin N) (x : Fin N → Bool) :
    (xGate t).eval (ket x) = ket (Function.update x t (!x t)) := by
  have hinv : Function.Involutive (fun (z : Fin 1 → Bool) (_ : Fin 1) => !z 0) := by
    intro z; funext i; fin_cases i; simp
  exact PlacedGate.eval_ofPerm_ket_of_update
    (hinv.toPerm _) (wire1 t) (0 : Fin 1) (fun z => !z 0)
    (fun z => by
      funext i
      rw [Subsingleton.elim i 0, Function.update_self]
      rfl)
    x

/-- Action of `cnotGate c t` on a computational basis state `|x⟩`. -/
theorem eval_cnotGate_ket {N : ℕ} (c t : Fin N) (h : c ≠ t) (x : Fin N → Bool) :
    (cnotGate c t h).eval (ket x) = ket (Function.update x t (x t ^^ x c)) := by
  have hinv : Function.Involutive
      (fun z : Fin 2 → Bool => Function.update z 1 (z 1 ^^ z 0)) := by
    intro z; funext i; fin_cases i <;> simp [Function.update]
  exact PlacedGate.eval_ofPerm_ket_of_update
    (hinv.toPerm _) (wire2 c t h) (1 : Fin 2) (fun z => z 1 ^^ z 0) (fun _ => rfl) x

/-- Action of `ccnotGate c₁ c₂ t` on a computational basis state `|x⟩`. -/
theorem eval_ccnotGate_ket {N : ℕ} (c₁ c₂ t : Fin N)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) (x : Fin N → Bool) :
    (ccnotGate c₁ c₂ t h₁₂ h₁t h₂t).eval (ket x) =
      ket (Function.update x t (x t ^^ (x c₁ && x c₂))) := by
  have hinv : Function.Involutive
      (fun z : Fin 3 → Bool => Function.update z 2 (z 2 ^^ (z 0 && z 1))) := by
    intro z; funext i; fin_cases i <;> simp [Function.update]
  exact PlacedGate.eval_ofPerm_ket_of_update
    (hinv.toPerm _) (wire3 c₁ c₂ t h₁₂ h₁t h₂t) (2 : Fin 3)
    (fun z => z 2 ^^ (z 0 && z 1)) (fun _ => rfl) x

/-- Action of `mcnotGate ctrls t` on a computational basis state `|x⟩`. -/
theorem eval_mcnotGate_ket {N k : ℕ} (ctrls : Fin k ↪ Fin N) (t : Fin N)
    (ht : ∀ i, ctrls i ≠ t) (x : Fin N → Bool) :
    (mcnotGate ctrls t ht).eval (ket x) =
      ket (Function.update x t (x t ^^ decide (∀ i : Fin k, x (ctrls i) = true))) := by
  have hinv : Function.Involutive
      (fun z : Fin (k + 1) → Bool => Function.update z (Fin.last k)
        (z (Fin.last k) ^^ decide (∀ i : Fin k, z i.castSucc = true))) := by
    intro z
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp
  have hev := PlacedGate.eval_ofPerm_ket_of_update
    (hinv.toPerm _) (wireSnoc ctrls t ht) (Fin.last k)
    (fun z => z (Fin.last k) ^^ decide (∀ i : Fin k, z i.castSucc = true))
    (fun _ => rfl) x
  have hlast : wireSnoc ctrls t ht (Fin.last k) = t := by
    change Fin.lastCases t ctrls (Fin.last k) = t
    exact Fin.lastCases_last
  have hcs (i : Fin k) : wireSnoc ctrls t ht i.castSucc = ctrls i := by
    change Fin.lastCases t ctrls i.castSucc = ctrls i
    exact Fin.lastCases_castSucc i
  simp only [Function.comp_apply, hlast, hcs] at hev
  exact hev

/-- Action of `zGate t` on a computational basis state `|x⟩`: applies `-1` phase iff
`x t = true`. -/
theorem eval_zGate_ket {N : ℕ} (t : Fin N) (x : Fin N → Bool) :
    (zGate t).eval (ket x) = (if x t then (-1 : ℂ) else 1) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  have hw0 : wire1 t 0 = t := rfl
  have hoff : (∀ j : Fin N, (¬∃ i : Fin 1, wire1 t i = j) → y j = x j) ↔
      (∀ j : Fin N, j ≠ t → y j = x j) := by
    refine forall_congr' fun j => ⟨fun h hj => h ?_, fun h hj => h ?_⟩
    · rintro ⟨i, rfl⟩
      rw [Subsingleton.elim i 0, hw0] at hj
      exact hj rfl
    · rintro rfl
      exact hj ⟨0, hw0⟩
  simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul]
  change (if ∀ j : Fin N, (¬∃ i : Fin 1, wire1 t i = j) → y j = x j then
      (Gate.pauliZ : Matrix _ _ ℂ) (y ∘ wire1 t) (x ∘ wire1 t) else 0) = _
  rw [Gate.pauliZ_apply, Function.comp_apply, Function.comp_apply, hw0, if_congr hoff rfl rfl]
  by_cases hyx : y = x
  · subst hyx
    simp
  · have hnot : ¬((∀ j : Fin N, j ≠ t → y j = x j) ∧ y t = x t) := by
      rintro ⟨hagree, hyt⟩
      apply hyx
      funext j
      by_cases hjt : j = t
      · subst hjt; exact hyt
      · exact hagree j hjt
    by_cases hagree : ∀ j : Fin N, j ≠ t → y j = x j
    · have hyt : y t ≠ x t := fun h => hnot ⟨hagree, h⟩
      simp [hyt, hyx]
    · simp [hagree, hyx]

/-- Action of `czGate c t` on a computational basis state `|x⟩`: applies `-1` phase iff
`x c = true` and `x t = true`. -/
theorem eval_czGate_ket {N : ℕ} (c t : Fin N) (h : c ≠ t) (x : Fin N → Bool) :
    (czGate c t h).eval (ket x) = (if x c && x t then (-1 : ℂ) else 1) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  have hw0 : wire2 c t h 0 = c := rfl
  have hw1 : wire2 c t h 1 = t := rfl
  have hoff : (∀ j : Fin N, (¬∃ i : Fin 2, wire2 c t h i = j) → y j = x j) ↔
      (∀ j : Fin N, j ≠ c → j ≠ t → y j = x j) := by
    refine forall_congr' fun j => ⟨fun h' hjc hjt => h' ?_, fun h' hj => h' ?_ ?_⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact hjc hw0
      · exact hjt hw1
    · rintro rfl; exact hj ⟨0, hw0⟩
    · rintro rfl; exact hj ⟨1, hw1⟩
  simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul]
  change (if ∀ j : Fin N, (¬∃ i : Fin 2, wire2 c t h i = j) → y j = x j then
      (Gate.controlled Gate.pauliZ : Matrix _ _ ℂ)
        (y ∘ wire2 c t h) (x ∘ wire2 c t h) else 0) = _
  rw [Gate.controlled_apply, Gate.pauliZ_apply, Function.comp_apply, Function.comp_apply,
    Function.comp_apply, Function.comp_apply, hw0, hw1, if_congr hoff rfl rfl]
  by_cases hyx : y = x
  · subst hyx
    cases y c <;> cases y t <;> simp
  · have hnot : ¬((∀ j : Fin N, j ≠ c → j ≠ t → y j = x j) ∧ y c = x c ∧ y t = x t) := by
      rintro ⟨hagree, hyc, hyt⟩
      apply hyx
      funext j
      by_cases hjc : j = c
      · subst hjc; exact hyc
      · by_cases hjt : j = t
        · subst hjt; exact hyt
        · exact hagree j hjc hjt
    by_cases hagree : ∀ j : Fin N, j ≠ c → j ≠ t → y j = x j
    · by_cases hyc : y c = x c
      · have hyt : y t ≠ x t := fun h' => hnot ⟨hagree, hyc, h'⟩
        cases hx : x c <;> simp [hyc, hyt, hx, hyx]
      · simp [hyc, hyx]
    · simp [hagree, hyx]

/-! ### Self-Inverse Gates and Reverse-Circuit Uncomputation (Section 3.5) -/

/-- Every classical involutive gate is self-inverse (`U * U = 1`). -/
theorem gate_ofInvolutive_mul_self {k : ℕ} (f : (Fin k → Bool) → Fin k → Bool)
    (hf : Function.Involutive f) :
    Gate.ofInvolutive f hf * Gate.ofInvolutive f hf = 1 := by
  apply Subtype.ext
  change ((hf.toPerm f)⁻¹.permMatrix ℂ) * ((hf.toPerm f)⁻¹.permMatrix ℂ) = 1
  rw [← Matrix.permMatrix_mul]
  have hsq : (hf.toPerm f)⁻¹ * (hf.toPerm f)⁻¹ = 1 := by
    ext x
    simp [Function.Involutive.toPerm, hf x]
  rw [hsq, Matrix.permMatrix_one]

/-- `Gate.not` is self-inverse. -/
theorem gate_not_mul_self : Gate.not * Gate.not = 1 :=
  gate_ofInvolutive_mul_self _ _

/-- `Gate.cnot` is self-inverse. -/
theorem gate_cnot_mul_self : Gate.cnot * Gate.cnot = 1 :=
  gate_ofInvolutive_mul_self _ _

/-- `Gate.toffoli` is self-inverse. -/
theorem gate_toffoli_mul_self : Gate.toffoli * Gate.toffoli = 1 :=
  gate_ofInvolutive_mul_self _ _

/-- `multiCNOT k` is self-inverse. -/
theorem multiCNOT_mul_self (k : ℕ) : multiCNOT k * multiCNOT k = 1 :=
  gate_ofInvolutive_mul_self _ _

/-- `Gate.pauliZ` is self-inverse. -/
theorem gate_pauliZ_mul_self : Gate.pauliZ * Gate.pauliZ = 1 := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, Submonoid.coe_one, Matrix.one_apply]
  let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  have hsum : (∑ z : Fin 1 → Bool,
      (Gate.pauliZ : Matrix _ _ ℂ) y z * (Gate.pauliZ : Matrix _ _ ℂ) z x) =
      ∑ b : Bool, (if y 0 = b then (if y 0 then (-1 : ℂ) else 1) else 0) *
        (if b = x 0 then (if b then (-1 : ℂ) else 1) else 0) :=
    Fintype.sum_equiv eqv1 _ _ fun z => by
      simp only [Gate.pauliZ_apply]
      rfl
  rw [hsum, Fintype.sum_bool]
  have heq : (y = x) ↔ y 0 = x 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Subsingleton.elim i 0, h]⟩
  rw [if_congr heq rfl rfl]
  cases y 0 <;> cases x 0 <;> simp

/-- A circuit is **self-inverse** if every placed gate in it satisfies `g.gate * g.gate = 1`. -/
def IsSelfInverse {N : ℕ} (C : Circuit N) : Prop :=
  ∀ g ∈ C, g.gate * g.gate = 1

/-- The empty circuit is self-inverse. -/
theorem isSelfInverse_nil {N : ℕ} : IsSelfInverse ([] : Circuit N) :=
  fun _ h => absurd h (List.not_mem_nil)

/-- Cons of a self-inverse gate onto a self-inverse circuit is self-inverse. -/
theorem isSelfInverse_cons {N : ℕ} {g : PlacedGate N} {C : Circuit N}
    (hg : g.gate * g.gate = 1) (hC : IsSelfInverse C) : IsSelfInverse (g :: C) := by
  intro g' hg'
  rcases List.mem_cons.mp hg' with rfl | hg'
  · exact hg
  · exact hC g' hg'

/-- Concatenation of two self-inverse circuits is self-inverse. -/
theorem isSelfInverse_append {N : ℕ} {C D : Circuit N}
    (hC : IsSelfInverse C) (hD : IsSelfInverse D) : IsSelfInverse (C ++ D) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact hC g hg
  · exact hD g hg

/-- Reversal of a self-inverse circuit is self-inverse. -/
theorem isSelfInverse_reverse {N : ℕ} {C : Circuit N}
    (hC : IsSelfInverse C) : IsSelfInverse C.reverse :=
  fun g hg => hC g (List.mem_reverse.mp hg)

/-- `flatMap` of self-inverse subcircuits is self-inverse. -/
theorem isSelfInverse_flatMap {α : Type*} {N : ℕ} {l : List α} {f : α → Circuit N}
    (h : ∀ a ∈ l, IsSelfInverse (f a)) : IsSelfInverse (l.flatMap f) := by
  intro g hg
  obtain ⟨a, ha, hga⟩ := List.mem_flatMap.mp hg
  exact h a ha g hga

/-- `(xGate t).gate` is self-inverse. -/
theorem xGate_mul_self {N : ℕ} (t : Fin N) : (xGate t).gate * (xGate t).gate = 1 :=
  gate_not_mul_self

/-- `(cnotGate c t h).gate` is self-inverse. -/
theorem cnotGate_mul_self {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    (cnotGate c t h).gate * (cnotGate c t h).gate = 1 :=
  gate_cnot_mul_self

/-- `(ccnotGate c₁ c₂ t ...).gate` is self-inverse. -/
theorem ccnotGate_mul_self {N : ℕ} (c₁ c₂ t : Fin N)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    (ccnotGate c₁ c₂ t h₁₂ h₁t h₂t).gate * (ccnotGate c₁ c₂ t h₁₂ h₁t h₂t).gate = 1 :=
  gate_toffoli_mul_self

/-- `(mcnotGate ctrls t ht).gate` is self-inverse. -/
theorem mcnotGate_mul_self {N k : ℕ} (ctrls : Fin k ↪ Fin N) (t : Fin N)
    (ht : ∀ i, ctrls i ≠ t) :
    (mcnotGate ctrls t ht).gate * (mcnotGate ctrls t ht).gate = 1 :=
  multiCNOT_mul_self k

/-- `(zGate t).gate` is self-inverse. -/
theorem zGate_mul_self {N : ℕ} (t : Fin N) : (zGate t).gate * (zGate t).gate = 1 :=
  gate_pauliZ_mul_self

/-- `[xGate t]` is self-inverse. -/
theorem isSelfInverse_xGate {N : ℕ} (t : Fin N) : IsSelfInverse [xGate t] :=
  isSelfInverse_cons gate_not_mul_self isSelfInverse_nil

/-- `[cnotGate c t h]` is self-inverse. -/
theorem isSelfInverse_cnotGate {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    IsSelfInverse [cnotGate c t h] :=
  isSelfInverse_cons gate_cnot_mul_self isSelfInverse_nil

/-- `[ccnotGate c₁ c₂ t ...]` is self-inverse. -/
theorem isSelfInverse_ccnotGate {N : ℕ} (c₁ c₂ t : Fin N)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    IsSelfInverse [ccnotGate c₁ c₂ t h₁₂ h₁t h₂t] :=
  isSelfInverse_cons gate_toffoli_mul_self isSelfInverse_nil

/-- `[mcnotGate ctrls t ht]` is self-inverse. -/
theorem isSelfInverse_mcnotGate {N k : ℕ} (ctrls : Fin k ↪ Fin N) (t : Fin N)
    (ht : ∀ i, ctrls i ≠ t) : IsSelfInverse [mcnotGate ctrls t ht] :=
  isSelfInverse_cons (multiCNOT_mul_self k) isSelfInverse_nil

/-- `[zGate t]` is self-inverse. -/
theorem isSelfInverse_zGate {N : ℕ} (t : Fin N) : IsSelfInverse [zGate t] :=
  isSelfInverse_cons gate_pauliZ_mul_self isSelfInverse_nil

/-- A placed self-inverse gate squares to the identity unitary on the register. -/
private theorem placedGate_matrix_mul_self {N : ℕ} {g : PlacedGate N} (hg : g.gate * g.gate = 1) :
    g.matrix * g.matrix = 1 := by
  rw [PlacedGate.matrix, ← map_mul, hg, map_one]

/-- The matrix of `C ++ C.reverse` is the identity unitary whenever `C` is self-inverse. -/
theorem circuit_matrix_append_reverse {N : ℕ} {C : Circuit N} (hC : IsSelfInverse C) :
    Circuit.matrix (C ++ C.reverse) = 1 := by
  induction C with
  | nil => simp
  | cons g C ih =>
    have hg : g.gate * g.gate = 1 := hC g (List.mem_cons_self ..)
    have hC' : IsSelfInverse C := fun g' hg' => hC g' (List.mem_cons_of_mem _ hg')
    have hstep : Circuit.matrix ((g :: C) ++ (g :: C).reverse) =
        g.matrix * Circuit.matrix (C ++ C.reverse) * g.matrix := by
      simp [List.reverse_cons, mul_assoc]
    rw [hstep, ih hC', mul_one, placedGate_matrix_mul_self hg]

/-- **Reverse-circuit uncomputation (Section 3.5)**: for any self-inverse circuit `C`,
running `C` followed by `C.reverse` restores every quantum state `ψ` exactly. -/
theorem eval_reverse_cancel {N : ℕ} {C : Circuit N} (hC : IsSelfInverse C) (ψ : Qubits N) :
    Circuit.eval C.reverse (Circuit.eval C ψ) = ψ := by
  rw [← Circuit.eval_append, Circuit.eval, circuit_matrix_append_reverse hC, unitaryEquiv_one]

/-- Evaluating `C ++ C.reverse` acts as the identity on every state `ψ`. -/
theorem eval_append_reverse {N : ℕ} {C : Circuit N} (hC : IsSelfInverse C) (ψ : Qubits N) :
    Circuit.eval (C ++ C.reverse) ψ = ψ := by
  rw [Circuit.eval_append, eval_reverse_cancel hC]

/-- **Compute–`Z`–uncompute phase kickback**: if a self-inverse circuit `C` maps `|x⟩ ↦ |y⟩`,
then `C ++ [zGate q] ++ C.reverse` applies phase `-1` iff `y q = true` and restores `|x⟩`. -/
theorem eval_compute_z_uncompute_ket {N : ℕ} {C : Circuit N} (hC : IsSelfInverse C)
    (q : Fin N) {x y : Fin N → Bool} (heval : Circuit.eval C (ket x) = ket y) :
    Circuit.eval (C ++ [zGate q] ++ C.reverse) (ket x) =
      (if y q then (-1 : ℂ) else 1) • ket x := by
  rw [Circuit.eval_append, Circuit.eval_append, heval, Circuit.eval_cons, Circuit.eval_nil,
    eval_zGate_ket, map_smul, ← heval, eval_reverse_cancel hC]

/-- **Compute–`CZ`–uncompute phase kickback**: if a self-inverse circuit `C` maps `|x⟩ ↦ |y⟩`,
then `C ++ [czGate qAdd q hne] ++ C.reverse` applies phase `-1` iff `y qAdd = true ∧ y q = true`
and restores `|x⟩`. -/
theorem eval_compute_cz_uncompute_ket {N : ℕ} {C : Circuit N} (hC : IsSelfInverse C)
    (qAdd q : Fin N) (hne : qAdd ≠ q) {x y : Fin N → Bool}
    (heval : Circuit.eval C (ket x) = ket y) :
    Circuit.eval (C ++ [czGate qAdd q hne] ++ C.reverse) (ket x) =
      (if y qAdd && y q then (-1 : ℂ) else 1) • ket x := by
  rw [Circuit.eval_append, Circuit.eval_append, heval, Circuit.eval_cons, Circuit.eval_nil,
    eval_czGate_ket, map_smul, ← heval, eval_reverse_cancel hC]

/-! ### `CCNOT`-Cascade Decomposition of Multi-Controlled `NOT` -/

/-- Forward pass of a `CCNOT` cascade accumulating the conjunction of `m + 2` controls
`ctrls 0, ..., ctrls (m + 1)` into `m + 1` clean ancillas `anc 0, ..., anc m`
(with `anc j` storing `ctrls 0 ∧ ... ∧ ctrls (j + 1)`). -/
private noncomputable def mcnotForward {N : ℕ} :
    (m : ℕ) → (ctrls : Fin (m + 2) ↪ Fin N) → (anc : Fin (m + 1) ↪ Fin N) →
    (∀ i j, ctrls i ≠ anc j) → Circuit N
  | 0, ctrls, anc, hdisj =>
    [ccnotGate (ctrls 0) (ctrls 1) (anc 0)
      (fun h => by have := ctrls.injective h; exact absurd this (by decide))
      (hdisj 0 0) (hdisj 1 0)]
  | m + 1, ctrls, anc, hdisj =>
    let ctrls' : Fin (m + 2) ↪ Fin N :=
      ⟨fun i => ctrls i.castSucc, fun _ _ h => Fin.castSucc_injective _ (ctrls.injective h)⟩
    let anc' : Fin (m + 1) ↪ Fin N :=
      ⟨fun i => anc i.castSucc, fun _ _ h => Fin.castSucc_injective _ (anc.injective h)⟩
    mcnotForward m ctrls' anc' (fun i j => hdisj i.castSucc j.castSucc) ++
      [ccnotGate (anc (Fin.last m).castSucc) (ctrls (Fin.last (m + 2))) (anc (Fin.last (m + 1)))
        (Ne.symm (hdisj (Fin.last (m + 2)) (Fin.last m).castSucc))
        (fun h => by
          have := anc.injective h
          exact Fin.castSucc_ne_last (Fin.last m) this)
        (hdisj (Fin.last (m + 2)) (Fin.last (m + 1)))]

private theorem isSelfInverse_mcnotForward {N : ℕ} (m : ℕ)
    (ctrls : Fin (m + 2) ↪ Fin N) (anc : Fin (m + 1) ↪ Fin N)
    (hdisj : ∀ i j, ctrls i ≠ anc j) :
    IsSelfInverse (mcnotForward m ctrls anc hdisj) := by
  induction m with
  | zero => exact isSelfInverse_ccnotGate _ _ _ _ _ _
  | succ m ih =>
    unfold mcnotForward
    exact isSelfInverse_append (ih _ _ _) (isSelfInverse_ccnotGate _ _ _ _ _ _)

/-- Exact state after the forward `CCNOT` cascade: ancilla `j` holds the prefix conjunction
`∀ i : Fin (m + 2), i.val ≤ j.val + 1 → x (ctrls i) = true`, and every non-ancilla wire is
unchanged. -/
private theorem eval_mcnotForward_ket {N : ℕ} (m : ℕ)
    (ctrls : Fin (m + 2) ↪ Fin N) (anc : Fin (m + 1) ↪ Fin N)
    (hdisj : ∀ i j, ctrls i ≠ anc j) (x : Fin N → Bool)
    (hanc : ∀ j : Fin (m + 1), x (anc j) = false) :
    ∃ y : Fin N → Bool,
      Circuit.eval (mcnotForward m ctrls anc hdisj) (ket x) = ket y ∧
      (∀ w, (∀ j, w ≠ anc j) → y w = x w) ∧
      (∀ j : Fin (m + 1),
        y (anc j) = decide (∀ i : Fin (m + 2), i.val ≤ j.val + 1 → x (ctrls i) = true)) := by
  induction m with
  | zero =>
    refine ⟨Function.update x (anc 0) (x (anc 0) ^^ (x (ctrls 0) && x (ctrls 1))), ?_, ?_, ?_⟩
    · simp [mcnotForward, eval_ccnotGate_ket]
    · intro w hw
      exact Function.update_of_ne (hw 0) _ _
    · intro j
      have hj0 : j = 0 := Fin.eq_zero j
      subst hj0
      rw [Function.update_self, hanc 0, Bool.false_xor]
      have hiff : (x (ctrls 0) = true ∧ x (ctrls 1) = true) ↔
          (∀ i : Fin 2, i.val ≤ 1 → x (ctrls i) = true) := by
        constructor
        · rintro ⟨h0, h1⟩ i _
          fin_cases i
          · exact h0
          · exact h1
        · intro h
          exact ⟨h 0 (by omega), h 1 (by omega)⟩
      cases h0 : x (ctrls 0) <;> cases h1 : x (ctrls 1) <;> simp [← hiff, h0, h1]
  | succ m ih =>
    let ctrls' : Fin (m + 2) ↪ Fin N :=
      ⟨fun i => ctrls i.castSucc, fun _ _ h => Fin.castSucc_injective _ (ctrls.injective h)⟩
    let anc' : Fin (m + 1) ↪ Fin N :=
      ⟨fun i => anc i.castSucc, fun _ _ h => Fin.castSucc_injective _ (anc.injective h)⟩
    obtain ⟨y₁, hy₁_eval, hy₁_out, hy₁_anc⟩ :=
      ih ctrls' anc' (fun i j => hdisj i.castSucc j.castSucc) (fun j => hanc j.castSucc)
    set cLast := ctrls (Fin.last (m + 2))
    set aPrev := anc (Fin.last m).castSucc
    set aLast := anc (Fin.last (m + 1))
    let y₂ := Function.update y₁ aLast (y₁ aLast ^^ (y₁ aPrev && y₁ cLast))
    refine ⟨y₂, ?_, ?_, ?_⟩
    · unfold mcnotForward
      rw [Circuit.eval_append, hy₁_eval, Circuit.eval_cons, Circuit.eval_nil, eval_ccnotGate_ket]
    · intro w hw
      have hneLast : w ≠ aLast := hw (Fin.last (m + 1))
      change Function.update y₁ aLast (y₁ aLast ^^ (y₁ aPrev && y₁ cLast)) w = x w
      rw [Function.update_of_ne hneLast]
      exact hy₁_out w (fun j => hw j.castSucc)
    · intro j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · have hy₁_aLast : y₁ aLast = false := by
          have := hy₁_out aLast (fun i => by
            intro h
            have := anc.injective h
            exact Fin.castSucc_ne_last i this.symm)
          rw [this, hanc (Fin.last (m + 1))]
        have hy₁_cLast : y₁ cLast = x cLast :=
          hy₁_out cLast (fun i => hdisj (Fin.last (m + 2)) i.castSucc)
        have hy₁_aPrev : y₁ aPrev =
            decide (∀ i : Fin (m + 2), i.val ≤ m + 1 → x (ctrls i.castSucc) = true) :=
          hy₁_anc (Fin.last m)
        have hy₂_self : y₂ aLast = (y₁ aLast ^^ (y₁ aPrev && y₁ cLast)) :=
          Function.update_self aLast _ y₁
        rw [show anc (Fin.last (m + 1)) = aLast from rfl, hy₂_self,
          hy₁_aLast, Bool.false_xor, hy₁_aPrev, hy₁_cLast]
        have hiff :
            ((∀ i : Fin (m + 2), i.val ≤ m + 1 → x (ctrls i.castSucc) = true) ∧
              x cLast = true) ↔
            (∀ i : Fin (m + 3), i.val ≤ m + 2 → x (ctrls i) = true) := by
          constructor
          · rintro ⟨hprev, hlast⟩ i _
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · exact hlast
            · exact hprev i' (by omega)
          · intro hall
            exact ⟨fun i _ => hall i.castSucc (by omega), hall (Fin.last (m + 2)) (by omega)⟩
        by_cases hp : ∀ i : Fin (m + 2), i.val ≤ m + 1 → x (ctrls i.castSucc) = true
        · cases hc : x cLast
          · simp [← hiff, hc]
          · simp [← hiff, hc]
        · simp [← hiff, hp]
      · have hne : anc j'.castSucc ≠ aLast := fun h =>
          Fin.castSucc_ne_last j' (anc.injective h)
        have hy₂_eq : y₂ (anc j'.castSucc) = y₁ (anc j'.castSucc) :=
          Function.update_of_ne hne _ y₁
        rw [hy₂_eq]
        have hprev : y₁ (anc j'.castSucc) =
            decide (∀ i : Fin (m + 2), i.val ≤ j'.val + 1 → x (ctrls i.castSucc) = true) :=
          hy₁_anc j'
        have hiff :
            (∀ i : Fin (m + 2), i.val ≤ j'.val + 1 → x (ctrls i.castSucc) = true) ↔
            (∀ i : Fin (m + 3), i.val ≤ j'.val + 1 → x (ctrls i) = true) := by
          constructor
          · intro h i
            refine Fin.lastCases (fun hi => ?_) (fun i' hi => h i' hi) i
            exfalso
            have : (Fin.last (m + 2)).val = m + 2 := Fin.val_last _
            omega
          · intro h i hi
            exact h i.castSucc hi
        simpa [hiff] using hprev

/-- **`CCNOT`-cascade decomposition of `(m + 3)`-controlled `NOT`**: implements `(m + 3)`-CNOT
using only `CCNOT` gates and `m + 1` clean ancillas (which are completely restored to `false`). -/
noncomputable def mcnotCascade {N : ℕ} (m : ℕ)
    (ctrls : Fin (m + 3) ↪ Fin N) (anc : Fin (m + 1) ↪ Fin N) (t : Fin N)
    (hca : ∀ i j, ctrls i ≠ anc j)
    (hct : ∀ i, ctrls i ≠ t)
    (hat : ∀ j, anc j ≠ t) : Circuit N :=
  let ctrlsInit : Fin (m + 2) ↪ Fin N :=
    ⟨fun i => ctrls i.castSucc, fun _ _ h => Fin.castSucc_injective _ (ctrls.injective h)⟩
  let fwd := mcnotForward m ctrlsInit anc (fun i j => hca i.castSucc j)
  let mid := ccnotGate (anc (Fin.last m)) (ctrls (Fin.last (m + 2))) t
    (Ne.symm (hca (Fin.last (m + 2)) (Fin.last m)))
    (hat (Fin.last m))
    (hct (Fin.last (m + 2)))
  fwd ++ [mid] ++ fwd.reverse

/-- `mcnotCascade` is self-inverse (every gate is a `CCNOT`). -/
theorem isSelfInverse_mcnotCascade {N : ℕ} (m : ℕ)
    (ctrls : Fin (m + 3) ↪ Fin N) (anc : Fin (m + 1) ↪ Fin N) (t : Fin N)
    (hca : ∀ i j, ctrls i ≠ anc j) (hct : ∀ i, ctrls i ≠ t) (hat : ∀ j, anc j ≠ t) :
    IsSelfInverse (mcnotCascade m ctrls anc t hca hct hat) := by
  unfold mcnotCascade
  exact isSelfInverse_append
    (isSelfInverse_append (isSelfInverse_mcnotForward _ _ _ _)
      (isSelfInverse_ccnotGate _ _ _ _ _ _))
    (isSelfInverse_reverse (isSelfInverse_mcnotForward _ _ _ _))

/-- **Exactness of the `CCNOT` cascade**: on any computational basis state `|x⟩` whose `m + 1`
ancillas start at `false`, `mcnotCascade` has the exact same effect as `mcnotGate` and restores
every ancilla back to `false`. -/
theorem eval_mcnotCascade_ket {N : ℕ} (m : ℕ)
    (ctrls : Fin (m + 3) ↪ Fin N) (anc : Fin (m + 1) ↪ Fin N) (t : Fin N)
    (hca : ∀ i j, ctrls i ≠ anc j) (hct : ∀ i, ctrls i ≠ t) (hat : ∀ j, anc j ≠ t)
    (x : Fin N → Bool) (hanc : ∀ j : Fin (m + 1), x (anc j) = false) :
    Circuit.eval (mcnotCascade m ctrls anc t hca hct hat) (ket x) =
      ket (Function.update x t (x t ^^ decide (∀ i : Fin (m + 3), x (ctrls i) = true))) := by
  let ctrlsInit : Fin (m + 2) ↪ Fin N :=
    ⟨fun i => ctrls i.castSucc, fun _ _ h => Fin.castSucc_injective _ (ctrls.injective h)⟩
  let fwd := mcnotForward m ctrlsInit anc (fun i j => hca i.castSucc j)
  have hfwd_self : IsSelfInverse fwd := isSelfInverse_mcnotForward m ctrlsInit anc _
  let x' := Function.update x t (x t ^^ decide (∀ i : Fin (m + 3), x (ctrls i) = true))
  have hx'_anc : ∀ j : Fin (m + 1), x' (anc j) = false := fun j => by
    change Function.update x t _ (anc j) = false
    rw [Function.update_of_ne (hat j), hanc j]
  obtain ⟨y, hy_eval, hy_out, hy_anc⟩ :=
    eval_mcnotForward_ket m ctrlsInit anc (fun i j => hca i.castSucc j) x hanc
  obtain ⟨y', hy'_eval, hy'_out, hy'_anc⟩ :=
    eval_mcnotForward_ket m ctrlsInit anc (fun i j => hca i.castSucc j) x' hx'_anc
  have hy_t : y t = x t := hy_out t (fun j => (hat j).symm)
  have hy_cLast : y (ctrls (Fin.last (m + 2))) = x (ctrls (Fin.last (m + 2))) :=
    hy_out _ (fun j => hca (Fin.last (m + 2)) j)
  have hmid_eq :
      Function.update y t (y t ^^ (y (anc (Fin.last m)) && y (ctrls (Fin.last (m + 2))))) = y' := by
    funext w
    rcases eq_or_ne w t with rfl | hwt
    · rw [Function.update_self, hy_t, hy_cLast, hy_anc (Fin.last m)]
      have hy'_t : y' w = x' w := hy'_out w (fun j => (hat j).symm)
      rw [hy'_t]
      simp only [x', Function.update_self]
      have hiff :
          ((∀ i : Fin (m + 2), i.val ≤ m + 1 → x (ctrlsInit i) = true) ∧
            x (ctrls (Fin.last (m + 2))) = true) ↔
          (∀ i : Fin (m + 3), x (ctrls i) = true) := by
        constructor
        · rintro ⟨hinit, hlast⟩ i
          refine Fin.lastCases hlast (fun i' => hinit i' (by omega)) i
        · intro hall
          exact ⟨fun i _ => hall i.castSucc, hall (Fin.last (m + 2))⟩
      by_cases h1 : ∀ i : Fin (m + 2), i.val ≤ m + 1 → x (ctrlsInit i) = true
      · cases h2 : x (ctrls (Fin.last (m + 2)))
        · simp [← hiff, h2]
        · simp [← hiff, h2]
      · simp [← hiff, h1]
    · rw [Function.update_of_ne hwt]
      by_cases hancw : ∃ j, w = anc j
      · obtain ⟨j, rfl⟩ := hancw
        rw [hy_anc j, hy'_anc j]
        congr 1
        refine propext (forall_congr' fun i => imp_congr_right fun _ => ?_)
        have hupd : x' (ctrlsInit i) = x (ctrlsInit i) :=
          Function.update_of_ne (hct i.castSucc) _ x
        rw [hupd]
      · push Not at hancw
        rw [hy_out w hancw, hy'_out w hancw]
        exact (Function.update_of_ne hwt _ x).symm
  unfold mcnotCascade
  rw [Circuit.eval_append, Circuit.eval_append, hy_eval, Circuit.eval_cons, Circuit.eval_nil,
    eval_ccnotGate_ket, hmid_eq, ← hy'_eval, eval_reverse_cancel hfwd_self]

end Papers.arxiv_2303_09353
