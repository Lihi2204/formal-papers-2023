module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luogen Xu, James K. Freericks, "Efficient
   application of the factorized form of the unitary coupled-cluster ansatz for the variational
   quantum eigensolver algorithm by using linear combination of unitaries", arXiv:2302.08679,
   https://arxiv.org/abs/2302.08679, DOI: https://doi.org/10.3390/sym15071429. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import PaperLib.LinearAlgebra.QuantumInformation.LinearCombinationUnitaries
public import Papers.arxiv_2302_08679.ArbitraryOrbitals
public import Papers.arxiv_2302_08679.PauliGroups

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2302_08679.LCU
import Papers.arxiv_2302_08679.PrepareGates

/-!
# `Select(U)` Circuits for Factorized UCC (Section 3.2)

This module formalizes Section 3.2 of Luogen Xu and James K. Freericks,
*Efficient application of the factorized form of the unitary coupled-cluster ansatz for the
variational quantum eigensolver algorithm by using linear combination of unitaries*
(`arXiv:2302.08679`, `main.tex`, lines 280–362): the paper's literal
rank-2 `Select(U)` circuit (Tables 4, 6, 7) and the exact signed general rank-`n` `Select(U)`
circuit on `2n + N` qubits, both for Hartree–Fock ordered orbitals and for arbitrary disjoint
occupied/virtual orbital tuples.

## Main definitions

* `Papers.arxiv_2302_08679.gatePauliY`: single-qubit Pauli-`Y` gate in `Cslib.Quantum.Gate 1`.
* `Papers.arxiv_2302_08679.splitAncSys`: canonical register splitting
  `(Fin (M + N) → Bool) ≃ (Fin M → Bool) × (Fin N → Bool)`.
* `Papers.arxiv_2302_08679.paperSelectDoubleCircuit`: the paper's literal rank-2 `Select(U)`
  circuit of Tables 4 and 6.
* `Papers.arxiv_2302_08679.selectRankNCircuit`, `rankNSelectUnitary`: exact signed general
  rank-`n` `Select(U)` circuit on `2n + N` qubits for Hartree–Fock ordered orbitals (`n`
  occupied below `n` virtual) using `2n - 1` adjacent-pair CZ steps and a single-qubit `Z` gate
  on bridge ancilla wire `n` (zero extra CNOTs).
* `Papers.arxiv_2302_08679.selectRankNCircuitGen`, `rankNSelectUnitaryGen`: exact signed general
  rank-`n` `Select(U)` circuit on `2n + N` qubits for **arbitrary** disjoint occupied/virtual
  orbital tuples (replacing the single bridge `Z` with `≤ 2n` single-qubit ancilla `Z` gates
  and zero extra CNOTs).

## Main results

* `Papers.arxiv_2302_08679.paperSelectDouble_table7_eval` &
  `paperSelectDouble_mismatch_eq17`: proves Tables 4 & 6 produce all 16 unsigned Pauli strings of
  Table 7, and exhibits the concrete index/sign mismatches
  (`|0000⟩ ↦ IZZI` instead of `IIII`, and sign discrepancies vs Eq. (21)).
* `Papers.arxiv_2302_08679.selectRankNCircuit_matrix_eq_lcuSelect`: proves `selectRankNCircuit`
  realizes `lcuSelect (rankNSelectUnitary hn active)` exactly for all `n ≥ 1` and strictly
  ordered active orbitals `active`.
* `Papers.arxiv_2302_08679.selectRankNCircuitGen_matrix_eq_lcuSelect`: proves
  `selectRankNCircuitGen` realizes `lcuSelect (rankNSelectUnitaryGen hn active isOcc
  phaseNeg)` exactly for all `n ≥ 1`, arbitrary strictly increasing active sites `active`,
  arbitrary occupied mask `isOcc`, and arbitrary fermionic phase bit `phaseNeg`.
-/

public section

namespace Papers.arxiv_2302_08679

open Matrix Cslib.Quantum
open PaperLib.QuantumInformation
  (piKronecker piKronecker_apply piKronecker_one piKronecker_mul
   qubitEmbedMat lcuSelect lcuSelect_apply lcuSelect_mul)

/-! ### 1. Single-qubit Pauli gates and block-diagonal `Select` matrix calculus -/

/-- Single-qubit Pauli-`Y` gate in `Cslib.Quantum.Gate 1`. -/
noncomputable def gatePauliY : Gate 1 :=
  ⟨Matrix.of fun y x ↦ pauliY (y 0) (x 0), by
    rw [Matrix.mem_unitaryGroup_iff]
    have hY : pauliY * star pauliY = 1 := Matrix.mem_unitaryGroup_iff.mp pauliY_mem_unitaryGroup
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ z : Fin 1 → Bool, pauliY (y 0) (z 0) * star (pauliY (x 0) (z 0))) =
        ∑ b : Bool, pauliY (y 0) b * star (pauliY (x 0) b) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun _ => rfl
    change (∑ z : Fin 1 → Bool, pauliY (y 0) (z 0) * star (pauliY (x 0) (z 0))) = _
    rw [hsum]
    have h1 := congrFun (congrFun hY (y 0)) (x 0)
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simp only [Matrix.star_apply] at h1
    have hyx : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    exact h1.trans (if_congr hyx.symm rfl rfl)⟩

/-- Entry formula for `gatePauliY`. -/
theorem gatePauliY_apply (y x : Fin 1 → Bool) :
    (gatePauliY : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = pauliY (y 0) (x 0) := by rfl

/-- Canonical equivalence splitting an `(M + N)`-qubit basis state into ancilla (`Fin M → Bool`)
and system (`Fin N → Bool`) registers. -/
def splitAncSys (M N : ℕ) : (Fin (M + N) → Bool) ≃ (Fin M → Bool) × (Fin N → Bool) where
  toFun z := (fun a ↦ z ⟨a.val, by omega⟩, fun s ↦ z ⟨M + s.val, by omega⟩)
  invFun p i := if h : i.val < M then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - M, by omega⟩
  left_inv z := by
    funext i
    by_cases h : i.val < M
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact congrArg z (Fin.ext (by simp; omega))
  right_inv p := by
    ext i
    · simp [i.isLt]
    · simp only [show ¬(M + i.val < M) by omega, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by simp))

/-- Reindexing an `(M + N)`-qubit matrix onto `(Fin M → Bool) × (Fin N → Bool)`. -/
def reindexAncSys {M N : ℕ}
    (U : Matrix (Fin (M + N) → Bool) (Fin (M + N) → Bool) ℂ) :
    Matrix ((Fin M → Bool) × (Fin N → Bool)) ((Fin M → Bool) × (Fin N → Bool)) ℂ :=
  U.submatrix (splitAncSys M N).symm (splitAncSys M N).symm

/-- `reindexAncSys` maps the identity matrix to `lcuSelect (fun _ ↦ 1)`. -/
theorem reindexAncSys_one (M N : ℕ) :
    reindexAncSys (1 : Matrix (Fin (M + N) → Bool) (Fin (M + N) → Bool) ℂ) =
      lcuSelect (fun _ : Fin M → Bool ↦ (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) := by
  ext ⟨a', y⟩ ⟨a, x⟩
  simp only [reindexAncSys, Matrix.submatrix_apply, Matrix.one_apply, lcuSelect_apply]
  have hiff : ((splitAncSys M N).symm (a', y) = (splitAncSys M N).symm (a, x)) ↔
      (a' = a ∧ y = x) := by
    rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases ha : a' = a
  · subst ha; simp [hiff]
  · simp [ha, hiff]

/-- `reindexAncSys` is multiplicative. -/
theorem reindexAncSys_mul {M N : ℕ}
    (A B : Matrix (Fin (M + N) → Bool) (Fin (M + N) → Bool) ℂ) :
    reindexAncSys (A * B) = reindexAncSys A * reindexAncSys B := by
  ext p q
  simp only [reindexAncSys, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv (splitAncSys M N) _ _ fun z => by
    simp [Equiv.symm_apply_apply])

/-- Wire embedding for a single ancilla wire `a₀ : Fin M` inside `Fin (M + N)`. -/
def ancWireEmb {M N : ℕ} (a₀ : Fin M) : Fin 1 ↪ Fin (M + N) where
  toFun _ := ⟨a₀.val, by omega⟩
  inj' a b _ := Fin.ext (by omega)

/-- Wire embedding for a 2-qubit controlled gate from ancilla `a₀` to system wire `s₀`. -/
def ctrlAncSysEmb {M N : ℕ} (a₀ : Fin M) (s₀ : Fin N) : Fin 2 ↪ Fin (M + N) where
  toFun i := if i.val = 0 then ⟨a₀.val, by omega⟩ else ⟨M + s₀.val, by omega⟩
  inj' a b h := by
    fin_cases a <;> fin_cases b
    · rfl
    · simp only [↓reduceIte, one_ne_zero, Fin.mk.injEq] at h; omega
    · simp only [↓reduceIte, one_ne_zero, Fin.mk.injEq] at h; omega
    · rfl

/-- Single-qubit `Z` gate placed on ancilla wire `a₀` of `Fin (M + N)`. -/
noncomputable def placeAncZ {M N : ℕ} (a₀ : Fin M) : PlacedGate (M + N) :=
  PlacedGate.mk 1 Gate.pauliZ (ancWireEmb a₀)

/-- `placeAncZ` has gate arity `1`. -/
theorem placeAncZ_arity {M N : ℕ} (a₀ : Fin M) : (placeAncZ (N := N) a₀).arity = 1 := by rfl

/-- 1-controlled single-qubit gate `U` from ancilla `a₀` (matching `ctrlBit`) to system `s₀`. -/
noncomputable def placeCtrlAncSys {M N : ℕ} (a₀ : Fin M) (ctrlBit : Bool) (s₀ : Fin N)
    (U : Gate 1) : PlacedGate (M + N) :=
  PlacedGate.mk 2 (multiCtrlGate 1 (fun _ ↦ ctrlBit) U) (ctrlAncSysEmb a₀ s₀)

/-- `placeCtrlAncSys` has gate arity `2`. -/
theorem placeCtrlAncSys_arity {M N : ℕ} (a₀ : Fin M) (ctrlBit : Bool) (s₀ : Fin N) (U : Gate 1) :
    (placeCtrlAncSys a₀ ctrlBit s₀ U).arity = 2 := by rfl

/-- `placeAncZ a₀` induces the ancilla-controlled phase `(-1)^(a a₀) • 1`. -/
theorem reindexAncSys_placeAncZ {M N : ℕ} (a₀ : Fin M) :
    reindexAncSys (placeAncZ (N := N) a₀).matrix =
      lcuSelect (fun a : Fin M → Bool ↦
        (if a a₀ then (-1 : ℂ) else 1) • (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) := by
  ext ⟨a', y⟩ ⟨a, x⟩
  simp only [reindexAncSys, Matrix.submatrix_apply, placeAncZ, PlacedGate.matrix_apply,
    lcuSelect_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Gate.pauliZ_apply,
    Function.comp_apply]
  have hanc_eq (j : Fin M) : (splitAncSys M N).symm (a', y) ⟨j.val, by omega⟩ = a' j := by
    simp [splitAncSys, j.isLt]
  have hanc_eq' (j : Fin M) : (splitAncSys M N).symm (a, x) ⟨j.val, by omega⟩ = a j := by
    simp [splitAncSys, j.isLt]
  have hsys_eq (s : Fin N) : (splitAncSys M N).symm (a', y) ⟨M + s.val, by omega⟩ = y s := by
    simp only [splitAncSys, Equiv.coe_fn_symm_mk, show ¬(M + s.val < M) by omega, ↓reduceDIte]
    exact congrArg y (Fin.ext (by simp))
  have hsys_eq' (s : Fin N) : (splitAncSys M N).symm (a, x) ⟨M + s.val, by omega⟩ = x s := by
    simp only [splitAncSys, Equiv.coe_fn_symm_mk, show ¬(M + s.val < M) by omega, ↓reduceDIte]
    exact congrArg x (Fin.ext (by simp))
  have hemb0 : ancWireEmb (N := N) a₀ 0 = ⟨a₀.val, by omega⟩ := rfl
  simp only [hemb0, hanc_eq, hanc_eq']
  have hoff_iff : (∀ j : Fin (M + N), (¬∃ r : Fin 1, ancWireEmb a₀ r = j) →
      (splitAncSys M N).symm (a', y) j = (splitAncSys M N).symm (a, x) j) ↔
      ((∀ j : Fin M, j ≠ a₀ → a' j = a j) ∧ y = x) := by
    constructor
    · intro h
      refine ⟨fun j hj => ?_, funext fun s => ?_⟩
      · have hnot : ¬∃ r : Fin 1, ancWireEmb (N := N) a₀ r = ⟨j.val, by omega⟩ := by
          rintro ⟨_, hr⟩; exact hj (Fin.ext (Fin.mk.inj hr).symm)
        have := h ⟨j.val, by omega⟩ hnot
        rwa [hanc_eq, hanc_eq'] at this
      · have hnot : ¬∃ r : Fin 1, ancWireEmb (N := N) a₀ r = ⟨M + s.val, by omega⟩ := by
          rintro ⟨_, hr⟩; have := Fin.mk.inj hr; omega
        have := h ⟨M + s.val, by omega⟩ hnot
        rwa [hsys_eq, hsys_eq'] at this
    · rintro ⟨ha, rfl⟩ j hj
      by_cases hlt : j.val < M
      · have hjne : (⟨j.val, hlt⟩ : Fin M) ≠ a₀ := fun heq =>
          hj ⟨0, Fin.ext (by change a₀.val = j.val; exact (Fin.ext_iff.mp heq).symm)⟩
        have h1 : (splitAncSys M N).symm (a', y) j = a' ⟨j.val, hlt⟩ := by
          simp [splitAncSys, hlt]
        have h2 : (splitAncSys M N).symm (a, y) j = a ⟨j.val, hlt⟩ := by
          simp [splitAncSys, hlt]
        rw [h1, h2, ha ⟨j.val, hlt⟩ hjne]
      · simp [splitAncSys, hlt]
  by_cases ha : a' = a
  · subst ha
    by_cases hyx : y = x
    · subst hyx; simp
    · have hnot : ¬∀ j : Fin (M + N), (¬∃ r : Fin 1, ancWireEmb a₀ r = j) →
          (splitAncSys M N).symm (a', y) j = (splitAncSys M N).symm (a', x) j := fun h =>
        hyx (hoff_iff.mp h).2
      rw [ite_eq_right hnot, ite_eq_left rfl, ite_eq_right hyx, mul_zero]
  · rw [ite_eq_right ha]
    by_cases ha0 : a' a₀ = a a₀
    · have hnot : ¬∀ j : Fin (M + N), (¬∃ r : Fin 1, ancWireEmb a₀ r = j) →
          (splitAncSys M N).symm (a', y) j = (splitAncSys M N).symm (a, x) j := by
        intro h
        apply ha; funext j
        by_cases hj : j = a₀
        · subst hj; exact ha0
        · exact (hoff_iff.mp h).1 j hj
      rw [ite_eq_right hnot]
    · split_ifs <;> simp_all

/-- `placeCtrlAncSys a₀ ctrlBit s₀ U` induces `qubitEmbedMat s₀ U` when `a a₀ = ctrlBit` and `1`
otherwise. -/
theorem reindexAncSys_placeCtrlAncSys {M N : ℕ} (a₀ : Fin M) (ctrlBit : Bool) (s₀ : Fin N)
    (U : Gate 1) (Umat : Matrix Bool Bool ℂ)
    (hU : ∀ b c : Bool, (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ c) =
      Umat b c) :
    reindexAncSys (placeCtrlAncSys a₀ ctrlBit s₀ U).matrix =
      lcuSelect (fun a : Fin M → Bool ↦
        if a a₀ = ctrlBit then qubitEmbedMat s₀ Umat else 1) := by
  ext ⟨a', y⟩ ⟨a, x⟩
  simp only [reindexAncSys, Matrix.submatrix_apply, placeCtrlAncSys, PlacedGate.matrix_apply,
    multiCtrlGate_apply, lcuSelect_apply, Function.comp_apply]
  have hanc_eq (j : Fin M) : (splitAncSys M N).symm (a', y) ⟨j.val, by omega⟩ = a' j := by
    simp [splitAncSys, j.isLt]
  have hanc_eq' (j : Fin M) : (splitAncSys M N).symm (a, x) ⟨j.val, by omega⟩ = a j := by
    simp [splitAncSys, j.isLt]
  have hsys_eq (s : Fin N) : (splitAncSys M N).symm (a', y) ⟨M + s.val, by omega⟩ = y s := by
    simp only [splitAncSys, Equiv.coe_fn_symm_mk, show ¬(M + s.val < M) by omega, ↓reduceDIte]
    exact congrArg y (Fin.ext (by simp))
  have hsys_eq' (s : Fin N) : (splitAncSys M N).symm (a, x) ⟨M + s.val, by omega⟩ = x s := by
    simp only [splitAncSys, Equiv.coe_fn_symm_mk, show ¬(M + s.val < M) by omega, ↓reduceDIte]
    exact congrArg x (Fin.ext (by simp))
  have hemb0 : ctrlAncSysEmb a₀ s₀ (0 : Fin 1).castSucc = ⟨a₀.val, by omega⟩ := rfl
  have hemb1 : ctrlAncSysEmb a₀ s₀ (Fin.last 1) = ⟨M + s₀.val, by omega⟩ := rfl
  have hsingle_entry : qubitEmbedMat s₀ Umat y x =
      if ∀ s : Fin N, s ≠ s₀ → y s = x s then Umat (y s₀) (x s₀) else 0 := by
    rw [qubitEmbedMat_eq_piKronecker, piKronecker_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀), Function.update_self]
    by_cases hoff : ∀ s : Fin N, s ≠ s₀ → y s = x s
    · rw [ite_eq_left hoff]
      have hprod : (∏ s ∈ Finset.univ.erase s₀,
          Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) s₀ Umat s (y s) (x s)) = 1 := by
        refine Finset.prod_eq_one fun s hs => ?_
        have hne := Finset.ne_of_mem_erase hs
        rw [Function.update_of_ne hne, Matrix.one_apply, ite_eq_left (hoff s hne)]
      rw [hprod, mul_one]
    · rw [ite_eq_right hoff]
      push Not at hoff
      obtain ⟨s, hsne, hne⟩ := hoff
      have hzero : (∏ t ∈ Finset.univ.erase s₀,
          Function.update (fun _ ↦ (1 : Matrix Bool Bool ℂ)) s₀ Umat t (y t) (x t)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hsne, Finset.mem_univ s⟩) ?_
        rw [Function.update_of_ne hsne, Matrix.one_apply, ite_eq_right hne]
      rw [hzero, mul_zero]
  have hcond_iff : ((∀ j : Fin (M + N), (¬∃ r : Fin 2, ctrlAncSysEmb a₀ s₀ r = j) →
      (splitAncSys M N).symm (a', y) j = (splitAncSys M N).symm (a, x) j) ∧
      (∀ i : Fin 1, (splitAncSys M N).symm (a', y) (ctrlAncSysEmb a₀ s₀ i.castSucc) =
        (splitAncSys M N).symm (a, x) (ctrlAncSysEmb a₀ s₀ i.castSucc))) ↔
      (a' = a ∧ ∀ s : Fin N, s ≠ s₀ → y s = x s) := by
    constructor
    · rintro ⟨hoff, h0⟩
      have ha0 : a' a₀ = a a₀ := by
        have := h0 0; rwa [hemb0, hanc_eq, hanc_eq'] at this
      refine ⟨funext fun j => ?_, fun s hs => ?_⟩
      · by_cases hj : j = a₀
        · subst hj; exact ha0
        · have hnot : ¬∃ r : Fin 2, ctrlAncSysEmb a₀ s₀ r = ⟨j.val, by omega⟩ := by
            rintro ⟨r, hr⟩
            fin_cases r
            · change (⟨a₀.val, _⟩ : Fin (M + N)) = ⟨j.val, by omega⟩ at hr
              exact hj (Fin.ext (Fin.mk.inj hr).symm)
            · change (⟨M + s₀.val, _⟩ : Fin (M + N)) = ⟨j.val, by omega⟩ at hr
              have := Fin.mk.inj hr; omega
          have := hoff ⟨j.val, by omega⟩ hnot
          rwa [hanc_eq, hanc_eq'] at this
      · have hnot : ¬∃ r : Fin 2, ctrlAncSysEmb a₀ s₀ r = ⟨M + s.val, by omega⟩ := by
          rintro ⟨r, hr⟩
          fin_cases r
          · change (⟨a₀.val, _⟩ : Fin (M + N)) = ⟨M + s.val, by omega⟩ at hr
            have := Fin.mk.inj hr; omega
          · change (⟨M + s₀.val, _⟩ : Fin (M + N)) = ⟨M + s.val, by omega⟩ at hr
            have := Fin.mk.inj hr; exact hs (Fin.ext (by omega))
        have := hoff ⟨M + s.val, by omega⟩ hnot
        rwa [hsys_eq, hsys_eq'] at this
    · rintro ⟨rfl, hsys⟩
      refine ⟨fun j hj => ?_, fun i => by rw [Fin.eq_zero i, hemb0, hanc_eq, hanc_eq']⟩
      by_cases hlt : j.val < M
      · simp [splitAncSys, hlt]
      · have hne : (⟨j.val - M, by omega⟩ : Fin N) ≠ s₀ := fun heq =>
          hj ⟨1, Fin.ext (by
            have hval : j.val - M = s₀.val := Fin.ext_iff.mp heq
            change M + s₀.val = j.val; omega)⟩
        have h1 : (splitAncSys M N).symm (a', y) j = y ⟨j.val - M, by omega⟩ := by
          simp [splitAncSys, hlt]
        have h2 : (splitAncSys M N).symm (a', x) j = x ⟨j.val - M, by omega⟩ := by
          simp [splitAncSys, hlt]
        rw [h1, h2, hsys _ hne]
  by_cases ha : a' = a
  · subst ha
    rw [ite_eq_left rfl]
    by_cases hsys : ∀ s : Fin N, s ≠ s₀ → y s = x s
    · have hpair := hcond_iff.mpr ⟨rfl, hsys⟩
      simp only [ite_eq_left hpair.1, ite_eq_left hpair.2, hemb1, hsys_eq, hsys_eq', hU]
      have hctrl_eq : (∀ i : Fin 1, (splitAncSys M N).symm (a', x)
          (ctrlAncSysEmb a₀ s₀ i.castSucc) = ctrlBit) ↔ a' a₀ = ctrlBit := by
        constructor
        · intro h; have := h 0; rwa [hemb0, hanc_eq'] at this
        · intro h i; rw [Fin.eq_zero i, hemb0, hanc_eq']; exact h
      by_cases hcb : a' a₀ = ctrlBit
      · rw [ite_eq_left (hctrl_eq.mpr hcb), ite_eq_left hcb, hsingle_entry, ite_eq_left hsys]
      · rw [ite_eq_right (fun h => hcb (hctrl_eq.mp h)), ite_eq_right hcb, Matrix.one_apply]
        have hyx : (y = x) ↔ y s₀ = x s₀ :=
          ⟨fun h => congrFun h s₀, fun h => funext fun s =>
            if hs : s = s₀ then hs ▸ h else hsys s hs⟩
        exact if_congr hyx.symm rfl rfl
    · have hnot : ¬((∀ j : Fin (M + N), (¬∃ r : Fin 2, ctrlAncSysEmb a₀ s₀ r = j) →
          (splitAncSys M N).symm (a', y) j = (splitAncSys M N).symm (a', x) j) ∧
          (∀ i : Fin 1, (splitAncSys M N).symm (a', y) (ctrlAncSysEmb a₀ s₀ i.castSucc) =
            (splitAncSys M N).symm (a', x) (ctrlAncSysEmb a₀ s₀ i.castSucc))) := fun h =>
        hsys (hcond_iff.mp h).2
      have hzero_lhs : (if ∀ j : Fin (M + N), (¬∃ r : Fin 2, ctrlAncSysEmb a₀ s₀ r = j) →
            (splitAncSys M N).symm (a', y) j = (splitAncSys M N).symm (a', x) j then
          if ∀ i : Fin 1, (splitAncSys M N).symm (a', y) (ctrlAncSysEmb a₀ s₀ i.castSucc) =
            (splitAncSys M N).symm (a', x) (ctrlAncSysEmb a₀ s₀ i.castSucc) then
            if ∀ i : Fin 1, (splitAncSys M N).symm (a', x) (ctrlAncSysEmb a₀ s₀ i.castSucc) =
              ctrlBit then
              (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
                (fun _ ↦ (splitAncSys M N).symm (a', y) (ctrlAncSysEmb a₀ s₀ (Fin.last 1)))
                (fun _ ↦ (splitAncSys M N).symm (a', x) (ctrlAncSysEmb a₀ s₀ (Fin.last 1)))
            else if (splitAncSys M N).symm (a', y) (ctrlAncSysEmb a₀ s₀ (Fin.last 1)) =
              (splitAncSys M N).symm (a', x) (ctrlAncSysEmb a₀ s₀ (Fin.last 1)) then 1 else 0
          else 0 else 0) = 0 := by
        by_cases h1 : ∀ j : Fin (M + N), (¬∃ r : Fin 2, ctrlAncSysEmb a₀ s₀ r = j) →
            (splitAncSys M N).symm (a', y) j = (splitAncSys M N).symm (a', x) j
        · rw [ite_eq_left h1, ite_eq_right (fun h2 => hnot ⟨h1, h2⟩)]
        · rw [ite_eq_right h1]
      rw [hzero_lhs]
      by_cases hcb : a' a₀ = ctrlBit
      · rw [ite_eq_left hcb, hsingle_entry, ite_eq_right hsys]
      · rw [ite_eq_right hcb, Matrix.one_apply, ite_eq_right]
        rintro rfl; exact hsys (fun _ _ => rfl)
  · rw [ite_eq_right ha]
    have hnot : ¬((∀ j : Fin (M + N), (¬∃ r : Fin 2, ctrlAncSysEmb a₀ s₀ r = j) →
        (splitAncSys M N).symm (a', y) j = (splitAncSys M N).symm (a, x) j) ∧
        (∀ i : Fin 1, (splitAncSys M N).symm (a', y) (ctrlAncSysEmb a₀ s₀ i.castSucc) =
          (splitAncSys M N).symm (a, x) (ctrlAncSysEmb a₀ s₀ i.castSucc))) := fun h =>
      ha (hcond_iff.mp h).1
    by_cases h1 : ∀ j : Fin (M + N), (¬∃ r : Fin 2, ctrlAncSysEmb a₀ s₀ r = j) →
        (splitAncSys M N).symm (a', y) j = (splitAncSys M N).symm (a, x) j
    · rw [ite_eq_left h1, ite_eq_right (fun h2 => hnot ⟨h1, h2⟩)]
    · rw [ite_eq_right h1]

private theorem reindexAncSys_circuit_nil (M N : ℕ) :
    reindexAncSys (Circuit.matrix ([] : Circuit (M + N)) :
      Matrix (Fin (M + N) → Bool) (Fin (M + N) → Bool) ℂ) = lcuSelect (fun _ ↦ 1) := by
  rw [Circuit.matrix_nil, OneMemClass.coe_one]
  exact reindexAncSys_one M N

private theorem reindexAncSys_circuit_cons {M N : ℕ} (g : PlacedGate (M + N))
    (gs : Circuit (M + N)) (Vg Vgs : (Fin M → Bool) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (hg : reindexAncSys g.matrix = lcuSelect Vg)
    (hgs : reindexAncSys gs.matrix = lcuSelect Vgs) :
    reindexAncSys (Circuit.matrix (g :: gs)) = lcuSelect (fun a ↦ Vgs a * Vg a) := by
  rw [Circuit.matrix_cons, MulMemClass.coe_mul, reindexAncSys_mul, hgs, hg, lcuSelect_mul]

private theorem reindexAncSys_circuit_append {M N : ℕ} (c₁ c₂ : Circuit (M + N))
    (V₁ V₂ : (Fin M → Bool) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (h₁ : reindexAncSys c₁.matrix = lcuSelect V₁)
    (h₂ : reindexAncSys c₂.matrix = lcuSelect V₂) :
    reindexAncSys (Circuit.matrix (c₁ ++ c₂)) = lcuSelect (fun a ↦ V₂ a * V₁ a) := by
  rw [Circuit.matrix_append, MulMemClass.coe_mul, reindexAncSys_mul, h₂, h₁, lcuSelect_mul]

private theorem reindexAncSys_ctrlList {M N : ℕ} (a₀ : Fin M) (ctrlBit : Bool) (U : Gate 1)
    (Umat : Matrix Bool Bool ℂ)
    (hU : ∀ b c : Bool, (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ c) =
      Umat b c)
    (sites : List (Fin N)) :
    reindexAncSys (Circuit.matrix (sites.map fun s ↦ placeCtrlAncSys a₀ ctrlBit s U)) =
      lcuSelect (fun a : Fin M → Bool ↦
        if a a₀ = ctrlBit then (sites.reverse.map fun s ↦ qubitEmbedMat s Umat).prod else 1) := by
  induction sites with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.prod_nil, ite_self]
    exact reindexAncSys_circuit_nil M N
  | cons s ss ih =>
    simp only [List.map_cons]
    rw [reindexAncSys_circuit_cons _ _ _ _ (reindexAncSys_placeCtrlAncSys a₀ ctrlBit s U Umat hU)
      ih]
    congr 1; funext a
    by_cases hcb : a a₀ = ctrlBit
    · simp only [hcb, ↓reduceIte, List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    · simp only [hcb, ↓reduceIte, mul_one]

/-! ### 2. Literal rank-2 `Select(U)` circuit (Tables 4, 6, 7) and mismatch proof -/

/-- Literal rank-2 `Select(U)` circuit of Tables 4 and 6
(`main.tex:286–343`) on `4 + N` qubits for ordered active orbitals
`l < k < j < i`:
* Table 4: controlled JW `Z`-strings between `(l, k)` and `(j, i)`, controlled `Y_l X_k X_j X_i`
  on `q₁ = 1`, and anti-controlled `Z_k Z_j` on `q₁ = 0`.
* Table 6: `q₄`-controlled `Z_l Z_k`, `q₃`-controlled `Z_j Z_i`, and `q₂`-controlled `Z_k Z_j`. -/
noncomputable def paperSelectDoubleCircuit {N : ℕ} (l k j i : Fin N) : Circuit (4 + N) :=
  let midSites : List (Fin N) :=
    (List.finRange N).filter fun m ↦ (l < m && m < k) || (j < m && m < i)
  -- Table 4 (step 1)
  (midSites.map fun m ↦ placeCtrlAncSys (M := 4) 0 true m Gate.pauliZ) ++
  [placeCtrlAncSys (M := 4) 0 true l gatePauliY,
   placeCtrlAncSys (M := 4) 0 true k Gate.not,
   placeCtrlAncSys (M := 4) 0 true j Gate.not,
   placeCtrlAncSys (M := 4) 0 true i Gate.not,
   placeCtrlAncSys (M := 4) 0 false k Gate.pauliZ,
   placeCtrlAncSys (M := 4) 0 false j Gate.pauliZ,
   -- Table 6 (step 2): q₄ controls Z_l Z_k, q₃ controls Z_j Z_i, q₂ controls Z_k Z_j
   placeCtrlAncSys (M := 4) 3 true l Gate.pauliZ,
   placeCtrlAncSys (M := 4) 3 true k Gate.pauliZ,
   placeCtrlAncSys (M := 4) 2 true j Gate.pauliZ,
   placeCtrlAncSys (M := 4) 2 true i Gate.pauliZ,
   placeCtrlAncSys (M := 4) 1 true k Gate.pauliZ,
   placeCtrlAncSys (M := 4) 1 true j Gate.pauliZ]

/-- Exact Pauli string entry in Table 7 (`main.tex:345–361`)
for ancilla state `a : Fin 4 → Bool`. -/
def table7PauliString {N : ℕ} (l k j i : Fin N) (a : Fin 4 → Bool) : Fin N → PauliLetter :=
  let cl := a 3
  let ck := a 3 ^^ a 1
  let cj := a 2 ^^ a 1
  let ci := a 2
  if a 0 then
    doubleFourSite l k j i
      (if cl then .X else .Y) (if ck then .Y else .X)
      (if cj then .Y else .X) (if ci then .Y else .X) true
  else
    doubleFourSite l k j i
      (if cl then .Z else .I) (if !ck then .Z else .I)
      (if !cj then .Z else .I) (if ci then .Z else .I) false

private theorem gateNot_apply_bool (b c : Bool) :
    (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ c) =
      Cslib.Quantum.pauliX b c := by
  simp only [Gate.not, Gate.ofInvolutive, Gate.ofPerm_apply]
  cases b <;> cases c <;> (simp [Cslib.Quantum.pauliX_apply, funext_iff]; rfl)

private theorem gatePauliZ_apply_bool (b c : Bool) :
    (Gate.pauliZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ c) =
      Cslib.Quantum.pauliZ b c := by
  simp [Gate.pauliZ_apply]

private theorem gatePauliY_apply_bool (b c : Bool) :
    (gatePauliY : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ c) =
      pauliY b c :=
  gatePauliY_apply (fun _ ↦ b) (fun _ ↦ c)

private theorem prod_map_qubitEmbedMat_nodup {N : ℕ} (ls : List (Fin N)) (M : Matrix Bool Bool ℂ)
    (hnd : ls.Nodup) :
    (ls.map fun s ↦ qubitEmbedMat s M).prod = piKronecker (fun m ↦ if m ∈ ls then M else 1) := by
  induction ls with
  | nil => simp [piKronecker_one]
  | cons s ss ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons, ih hnd.2, qubitEmbedMat_eq_piKronecker, piKronecker_mul]
    congr 1; funext m
    by_cases hm : m = s
    · subst hm; simp [hnd.1]
    · simp [hm]

/-- **Exact evaluation of the paper's literal Table 4 + Table 6 `Select` circuit**:
for every `l < k < j < i` and every ancilla basis state `a : Fin 4 → Bool`,
`paperSelectDoubleCircuit l k j i` maps `|a⟩ ⊗ |ψ⟩` to `|a⟩ ⊗ (phase(a) • P_{Tab7}(a) |ψ⟩)`,
producing all 16 unsigned Pauli strings of Table 7 with exact scalar phases. -/
theorem paperSelectDouble_table7_eval {N : ℕ} {l k j i : Fin N}
    (hlk : l < k) (hkj : k < j) (hji : j < i) :
    let phase (a : Fin 4 → Bool) : ℂ :=
      if a 0 then
        (if a 3 then -Complex.I else 1) *
        (if a 3 ^^ a 1 then Complex.I else 1) *
        (if a 2 ^^ a 1 then Complex.I else 1) *
        (if a 2 then Complex.I else 1)
      else 1
    reindexAncSys (paperSelectDoubleCircuit l k j i).matrix =
      lcuSelect (fun a : Fin 4 → Bool ↦
        phase a • pauliStringMat (table7PauliString l k j i a)) := by
  intro phase
  unfold paperSelectDoubleCircuit
  set midSites : List (Fin N) :=
    (List.finRange N).filter fun m ↦ (l < m && m < k) || (j < m && m < i)
  have hmid := reindexAncSys_ctrlList (M := 4) 0 true Gate.pauliZ Cslib.Quantum.pauliZ
    gatePauliZ_apply_bool midSites
  have hmid_mat : ∀ a : Fin 4 → Bool,
      (if a 0 = true then (midSites.reverse.map fun s ↦ qubitEmbedMat s Cslib.Quantum.pauliZ).prod
       else 1) =
      piKronecker (fun m ↦ if a 0 && ((l < m && m < k) || (j < m && m < i)) then
        Cslib.Quantum.pauliZ else 1) := by
    intro a
    by_cases ha0 : a 0 = true
    · rw [ite_eq_left ha0]
      have hnodup : midSites.reverse.Nodup :=
        List.nodup_reverse.mpr ((List.nodup_finRange N).filter _)
      rw [prod_map_qubitEmbedMat_nodup midSites.reverse Cslib.Quantum.pauliZ hnodup]
      congr 1; funext m
      have hmem : m ∈ midSites.reverse ↔ ((l < m && m < k) || (j < m && m < i)) = true := by
        simp [midSites, List.mem_finRange]
      by_cases hcond : ((l < m && m < k) || (j < m && m < i)) = true
      · simp [ha0, hmem.mpr hcond, hcond]
      · simp [ha0, mt hmem.mp hcond, hcond]
    · rw [ite_eq_right ha0, ← piKronecker_one]
      congr 1; funext m
      have ha0f : a 0 = false := by cases h : a 0 <;> simp_all
      simp [ha0f]
  have hmid' : reindexAncSys (Circuit.matrix (midSites.map fun m ↦
      placeCtrlAncSys (M := 4) 0 true m Gate.pauliZ)) =
      lcuSelect (fun a : Fin 4 → Bool ↦
        piKronecker (fun m ↦ if a 0 && ((l < m && m < k) || (j < m && m < i)) then
          Cslib.Quantum.pauliZ else 1)) := by
    rw [hmid]; congr 1; funext a; exact hmid_mat a
  -- Compute the reindexed matrix of the 12-gate tail list explicitly first.
  have htail : reindexAncSys (Circuit.matrix
      [placeCtrlAncSys (M := 4) 0 true l gatePauliY,
       placeCtrlAncSys (M := 4) 0 true k Gate.not,
       placeCtrlAncSys (M := 4) 0 true j Gate.not,
       placeCtrlAncSys (M := 4) 0 true i Gate.not,
       placeCtrlAncSys (M := 4) 0 false k Gate.pauliZ,
       placeCtrlAncSys (M := 4) 0 false j Gate.pauliZ,
       placeCtrlAncSys (M := 4) 3 true l Gate.pauliZ,
       placeCtrlAncSys (M := 4) 3 true k Gate.pauliZ,
       placeCtrlAncSys (M := 4) 2 true j Gate.pauliZ,
       placeCtrlAncSys (M := 4) 2 true i Gate.pauliZ,
       placeCtrlAncSys (M := 4) 1 true k Gate.pauliZ,
       placeCtrlAncSys (M := 4) 1 true j Gate.pauliZ]) =
      lcuSelect (fun a : Fin 4 → Bool ↦
        (1 *
         (if a 1 = true then qubitEmbedMat j Cslib.Quantum.pauliZ else 1) *
         (if a 1 = true then qubitEmbedMat k Cslib.Quantum.pauliZ else 1) *
         (if a 2 = true then qubitEmbedMat i Cslib.Quantum.pauliZ else 1) *
         (if a 2 = true then qubitEmbedMat j Cslib.Quantum.pauliZ else 1) *
         (if a 3 = true then qubitEmbedMat k Cslib.Quantum.pauliZ else 1) *
         (if a 3 = true then qubitEmbedMat l Cslib.Quantum.pauliZ else 1) *
         (if a 0 = false then qubitEmbedMat j Cslib.Quantum.pauliZ else 1) *
         (if a 0 = false then qubitEmbedMat k Cslib.Quantum.pauliZ else 1) *
         (if a 0 = true then qubitEmbedMat i Cslib.Quantum.pauliX else 1) *
         (if a 0 = true then qubitEmbedMat j Cslib.Quantum.pauliX else 1) *
         (if a 0 = true then qubitEmbedMat k Cslib.Quantum.pauliX else 1) *
         (if a 0 = true then qubitEmbedMat l pauliY else 1))) := by
    refine reindexAncSys_circuit_cons _ _ _ _
      (reindexAncSys_placeCtrlAncSys 0 true l gatePauliY pauliY gatePauliY_apply_bool) ?_
    refine reindexAncSys_circuit_cons _ _ _ _
      (reindexAncSys_placeCtrlAncSys 0 true k Gate.not Cslib.Quantum.pauliX gateNot_apply_bool) ?_
    refine reindexAncSys_circuit_cons _ _ _ _
      (reindexAncSys_placeCtrlAncSys 0 true j Gate.not Cslib.Quantum.pauliX gateNot_apply_bool) ?_
    refine reindexAncSys_circuit_cons _ _ _ _
      (reindexAncSys_placeCtrlAncSys 0 true i Gate.not Cslib.Quantum.pauliX gateNot_apply_bool) ?_
    refine reindexAncSys_circuit_cons _ _ _ _
      (reindexAncSys_placeCtrlAncSys 0 false k Gate.pauliZ Cslib.Quantum.pauliZ
        gatePauliZ_apply_bool) ?_
    refine reindexAncSys_circuit_cons _ _ _ _
      (reindexAncSys_placeCtrlAncSys 0 false j Gate.pauliZ Cslib.Quantum.pauliZ
        gatePauliZ_apply_bool) ?_
    refine reindexAncSys_circuit_cons _ _ _ _
      (reindexAncSys_placeCtrlAncSys 3 true l Gate.pauliZ Cslib.Quantum.pauliZ
        gatePauliZ_apply_bool) ?_
    refine reindexAncSys_circuit_cons _ _ _ _
      (reindexAncSys_placeCtrlAncSys 3 true k Gate.pauliZ Cslib.Quantum.pauliZ
        gatePauliZ_apply_bool) ?_
    refine reindexAncSys_circuit_cons _ _ _ _
      (reindexAncSys_placeCtrlAncSys 2 true j Gate.pauliZ Cslib.Quantum.pauliZ
        gatePauliZ_apply_bool) ?_
    refine reindexAncSys_circuit_cons _ _ _ _
      (reindexAncSys_placeCtrlAncSys 2 true i Gate.pauliZ Cslib.Quantum.pauliZ
        gatePauliZ_apply_bool) ?_
    refine reindexAncSys_circuit_cons _ _ _ _
      (reindexAncSys_placeCtrlAncSys 1 true k Gate.pauliZ Cslib.Quantum.pauliZ
        gatePauliZ_apply_bool) ?_
    refine reindexAncSys_circuit_cons _ _ _ _
      (reindexAncSys_placeCtrlAncSys 1 true j Gate.pauliZ Cslib.Quantum.pauliZ
        gatePauliZ_apply_bool) ?_
    exact reindexAncSys_circuit_nil 4 N
  rw [reindexAncSys_circuit_append _ _ _ _ hmid' htail]
  congr 1; funext a
  have hne_lk : l ≠ k := ne_of_lt hlk
  have hne_lj : l ≠ j := ne_of_lt (lt_trans hlk hkj)
  have hne_li : l ≠ i := ne_of_lt (lt_trans (lt_trans hlk hkj) hji)
  have hne_kj : k ≠ j := ne_of_lt hkj
  have hne_ki : k ≠ i := ne_of_lt (lt_trans hkj hji)
  have hne_ji : j ≠ i := ne_of_lt hji
  have hsite_cond (b : Bool) (s : Fin N) (M : Matrix Bool Bool ℂ) :
      (if b = true then qubitEmbedMat s M else 1) =
        piKronecker (fun m ↦ if m = s then (if b = true then M else 1) else 1) := by
    cases b
    · simp [piKronecker_one]
    · simp only [↓reduceIte, qubitEmbedMat_eq_piKronecker]
      congr 1; funext m; by_cases h : m = s <;> simp [h]
  have hsite_cond_f (b : Bool) (s : Fin N) (M : Matrix Bool Bool ℂ) :
      (if b = false then qubitEmbedMat s M else 1) =
        piKronecker (fun m ↦ if m = s then (if b = false then M else 1) else 1) := by
    cases b
    · simp only [↓reduceIte, qubitEmbedMat_eq_piKronecker]
      congr 1; funext m; by_cases h : m = s <;> simp [h]
    · simp [piKronecker_one]
  simp only [one_mul, hsite_cond, hsite_cond_f, piKronecker_mul, pauliStringMat_eq_piKronecker]
  ext y x
  simp only [piKronecker_apply, Matrix.smul_apply, smul_eq_mul]
  let S : Finset (Fin N) := {l, k, j, i}
  rw [← Finset.prod_mul_prod_compl S, ← Finset.prod_mul_prod_compl S, ← mul_assoc]
  congr 1
  · have hl_nm : l ∉ ({k, j, i} : Finset (Fin N)) := by simp [hne_lk, hne_lj, hne_li]
    have hk_nm : k ∉ ({j, i} : Finset (Fin N)) := by simp [hne_kj, hne_ki]
    have hj_nm : j ∉ ({i} : Finset (Fin N)) := by simp [hne_ji]
    simp only [S, Finset.prod_insert hl_nm, Finset.prod_insert hk_nm, Finset.prod_insert hj_nm,
      Finset.prod_singleton, table7PauliString, phase]
    have hmid_l : ((l < l && l < k) || (j < l && l < i)) = false := by
      simp [lt_asymm (lt_trans hlk hkj)]
    have hmid_k : ((l < k && k < k) || (j < k && k < i)) = false := by
      simp [lt_asymm hkj]
    have hmid_j : ((l < j && j < k) || (j < j && j < i)) = false := by
      simp [lt_asymm hkj]
    have hmid_i : ((l < i && i < k) || (j < i && i < i)) = false := by
      simp [lt_asymm (lt_trans hkj hji)]
    simp only [hne_lk, hne_lj, hne_li, hne_kj, hne_ki, hne_ji, hne_lk.symm, hne_lj.symm,
      hne_li.symm, hne_kj.symm, hne_ki.symm, hne_ji.symm, ↓reduceIte, hmid_l, hmid_k, hmid_j,
      hmid_i, Bool.and_false, Bool.false_eq_true]
    cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> cases h3 : a 3 <;>
      simp only [doubleFourSite_apply, hne_lk.symm, hne_lj.symm, hne_li.symm, hne_kj.symm,
        hne_ki.symm, hne_ji.symm, Bool.false_eq_true, Bool.true_eq_false, Bool.xor_false,
        Bool.xor_true, Bool.not_false, Bool.not_true, ↓reduceIte, one_mul, mul_one,
        Cslib.Quantum.pauliZ_mul_self, pauliZ_mul_pauliX_eq, pauliZ_mul_pauliY_eq,
        pauliLetterMat_I, pauliLetterMat_X, pauliLetterMat_Y, pauliLetterMat_Z,
        Matrix.smul_apply, smul_eq_mul, mul_assoc] <;> ring
  · refine Finset.prod_congr rfl fun m hm => ?_
    have hml : m ≠ l := fun h => Finset.mem_compl.mp hm (by simp [S, h])
    have hmk : m ≠ k := fun h => Finset.mem_compl.mp hm (by simp [S, h])
    have hmj : m ≠ j := fun h => Finset.mem_compl.mp hm (by simp [S, h])
    have hmi : m ≠ i := fun h => Finset.mem_compl.mp hm (by simp [S, h])
    cases ha0 : a 0 <;>
      by_cases hmidm : ((l < m && m < k) || (j < m && m < i)) = true <;>
      simp [table7PauliString, doubleFourSite_apply, hml, hmk, hmj, hmi, ha0, hmidm]

/-- **Counterexample exhibiting the index and sign mismatches of literal Table 4 + 6 `Select`**
(`main.tex:286–361, 236`): on `N = 4` (`l = 0, k = 1, j = 2, i = 3`), the literal circuit maps
`|0000⟩` to `+IZZI ≠ IIII` (whereas `Prepare` places `1 + (cos θ - 1)/8` on `|0000⟩`) and maps
`|1000⟩` to `+YXXX` (whereas Eq. (21) has `-YXXX`). -/
theorem paperSelectDouble_mismatch_eq17 :
    let C := paperSelectDoubleCircuit (N := 4) 0 1 2 3
    let a0 : Fin 4 → Bool := ![false, false, false, false]
    let a1 : Fin 4 → Bool := ![true, false, false, false]
    let x0 : Fin 4 → Bool := ![false, true, false, false]
    reindexAncSys C.matrix (a0, x0) (a0, x0) = -1 ∧
    reindexAncSys C.matrix (a0, x0) (a0, x0) ≠ (1 : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ) x0 x0 ∧
    reindexAncSys C.matrix (a1, ![true, true, true, true]) (a1, ![false, false, false, false]) =
      Complex.I := by
  intro C a0 a1 x0
  have h := paperSelectDouble_table7_eval (N := 4) (l := 0) (k := 1) (j := 2) (i := 3)
    (by decide) (by decide) (by decide)
  have h1 : reindexAncSys C.matrix (a0, x0) (a0, x0) = -1 := by
    rw [h, lcuSelect_apply]
    simp [a0, x0, table7PauliString, doubleFourSite_apply, pauliStringMat_eq_piKronecker,
      piKronecker_apply, Fin.prod_univ_four]
  have h2 : (1 : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ) x0 x0 = 1 := by simp
  have h3 : reindexAncSys C.matrix (a1, ![true, true, true, true])
      (a1, ![false, false, false, false]) = Complex.I := by
    rw [h, lcuSelect_apply]
    simp [a1, table7PauliString, doubleFourSite_apply, pauliStringMat_eq_piKronecker,
      piKronecker_apply, Fin.prod_univ_four]
  refine ⟨h1, ?_, h3⟩
  rw [h1, h2]; norm_num

/-! ### 3. Exact general rank-`n` signed `Select` circuit (`selectRankNCircuit`) -/

/-- Transition bits `(a 1, …, a (2n - 1))` extracted from `a : Fin (2 * n) → Bool`. -/
def ancTransitionBits {n : ℕ} (a : Fin (2 * n) → Bool) : Fin (2 * n - 1) → Bool :=
  fun m ↦ a ⟨m.val + 1, by omega⟩

/-- `Y`-mask obtained from the even-weight `Z`-mask `adjacentZDiff b` by flipping site `0`
(yielding an odd-weight mask for the `XY` sector). -/
def xyMaskFromTransition {n : ℕ} (b : Fin (2 * n - 1) → Bool) : Fin (2 * n) → Bool :=
  fun k ↦ if k.val = 0 then !(adjacentZDiff b k) else adjacentZDiff b k

/-- Exact signed Pauli unitary selected by ancilla state `a : Fin (2 * n) → Bool`:
* `a 0 = false` (`IZ` sector): `rankNIZSign (adjacentZDiff b) • P_IZ(adjacentZDiff b)`,
* `a 0 = true` (`XY` sector): `rankNXYSign (xyMaskFromTransition b) • P_XY(...)`. -/
noncomputable def rankNSelectUnitary {N n : ℕ} (hn : 1 ≤ n) (active : Fin (2 * n) → Fin N)
    (a : Fin (2 * n) → Bool) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  let b := ancTransitionBits a
  if a ⟨0, by omega⟩ then
    rankNXYSign (xyMaskFromTransition b) •
      pauliStringMat (rankNXYString active (xyMaskFromTransition b))
  else
    rankNIZSign (adjacentZDiff b) •
      pauliStringMat (rankNIZString active (adjacentZDiff b))

/-- Pointwise evaluation of `ancTransitionBits`. -/
theorem ancTransitionBits_apply {n : ℕ} (a : Fin (2 * n) → Bool) (m : Fin (2 * n - 1)) :
    ancTransitionBits a m = a ⟨m.val + 1, by omega⟩ := by rfl

/-- Pointwise evaluation of `xyMaskFromTransition`. -/
theorem xyMaskFromTransition_apply {n : ℕ} (b : Fin (2 * n - 1) → Bool) (k : Fin (2 * n)) :
    xyMaskFromTransition b k =
      if k.val = 0 then !(adjacentZDiff b k) else adjacentZDiff b k := by rfl

/-- `rankNSelectUnitary` in the `XY` sector (`a 0 = true`). -/
theorem rankNSelectUnitary_of_head_true {N n : ℕ} (hn : 1 ≤ n) (active : Fin (2 * n) → Fin N)
    {a : Fin (2 * n) → Bool} (h0 : a ⟨0, by omega⟩ = true) :
    rankNSelectUnitary hn active a =
      rankNXYSign (xyMaskFromTransition (ancTransitionBits a)) •
        pauliStringMat (rankNXYString active (xyMaskFromTransition (ancTransitionBits a))) := by
  simp [rankNSelectUnitary, h0]

/-- `rankNSelectUnitary` in the `IZ` sector (`a 0 = false`). -/
theorem rankNSelectUnitary_of_head_false {N n : ℕ} (hn : 1 ≤ n) (active : Fin (2 * n) → Fin N)
    {a : Fin (2 * n) → Bool} (h0 : a ⟨0, by omega⟩ = false) :
    rankNSelectUnitary hn active a =
      rankNIZSign (adjacentZDiff (ancTransitionBits a)) •
        pauliStringMat (rankNIZString active (adjacentZDiff (ancTransitionBits a))) := by
  simp [rankNSelectUnitary, h0]

/-- Every `rankNSelectUnitary active a` is unitary. -/
theorem rankNSelectUnitary_mem_unitaryGroup {N n : ℕ} (hn : 1 ≤ n) (active : Fin (2 * n) → Fin N)
    (a : Fin (2 * n) → Bool) :
    rankNSelectUnitary hn active a ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ := by
  unfold rankNSelectUnitary
  split_ifs
  · rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, smul_mul_assoc,
      mul_smul_comm, smul_smul, ← star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp (pauliStringMat_mem_unitaryGroup _),
      rankNXYSign_mul_star, one_smul]
  · rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, smul_mul_assoc,
      mul_smul_comm, smul_smul, ← star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp (pauliStringMat_mem_unitaryGroup _),
      rankNIZSign_mul_star, one_smul]

/-- Generalized signed Pauli unitary selected by ancilla state `a : Fin (2 * n) → Bool`
for arbitrary occupied mask `isOcc` and fermionic reordering phase bit `phaseNeg`:
* `a 0 = false` (`IZ` sector): `rankNIZSignGen isOcc (adjacentZDiff b) • P_IZ(adjacentZDiff b)`,
* `a 0 = true` (`XY` sector):
  `(if phaseNeg then -1 else 1) • rankNXYSignGen isOcc (xyMaskFromTransition b) • P_XY(...)`. -/
noncomputable def rankNSelectUnitaryGen {N n : ℕ} (hn : 1 ≤ n) (active : Fin (2 * n) → Fin N)
    (isOcc : Fin (2 * n) → Bool) (phaseNeg : Bool) (a : Fin (2 * n) → Bool) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  let b := ancTransitionBits a
  if a ⟨0, by omega⟩ then
    ((if phaseNeg then (-1 : ℂ) else 1) * rankNXYSignGen isOcc (xyMaskFromTransition b)) •
      pauliStringMat (rankNXYString active (xyMaskFromTransition b))
  else
    rankNIZSignGen isOcc (adjacentZDiff b) •
      pauliStringMat (rankNIZString active (adjacentZDiff b))

/-- `rankNSelectUnitaryGen` in the `XY` sector (`a 0 = true`). -/
theorem rankNSelectUnitaryGen_of_head_true {N n : ℕ} (hn : 1 ≤ n) (active : Fin (2 * n) → Fin N)
    (isOcc : Fin (2 * n) → Bool) (phaseNeg : Bool) {a : Fin (2 * n) → Bool}
    (h0 : a ⟨0, by omega⟩ = true) :
    rankNSelectUnitaryGen hn active isOcc phaseNeg a =
      ((if phaseNeg then (-1 : ℂ) else 1) *
        rankNXYSignGen isOcc (xyMaskFromTransition (ancTransitionBits a))) •
        pauliStringMat (rankNXYString active (xyMaskFromTransition (ancTransitionBits a))) := by
  simp [rankNSelectUnitaryGen, h0]

/-- `rankNSelectUnitaryGen` in the `IZ` sector (`a 0 = false`). -/
theorem rankNSelectUnitaryGen_of_head_false {N n : ℕ} (hn : 1 ≤ n) (active : Fin (2 * n) → Fin N)
    (isOcc : Fin (2 * n) → Bool) (phaseNeg : Bool) {a : Fin (2 * n) → Bool}
    (h0 : a ⟨0, by omega⟩ = false) :
    rankNSelectUnitaryGen hn active isOcc phaseNeg a =
      rankNIZSignGen isOcc (adjacentZDiff (ancTransitionBits a)) •
        pauliStringMat (rankNIZString active (adjacentZDiff (ancTransitionBits a))) := by
  simp [rankNSelectUnitaryGen, h0]

/-- Every `rankNSelectUnitaryGen active isOcc phaseNeg a` is unitary. -/
theorem rankNSelectUnitaryGen_mem_unitaryGroup {N n : ℕ} (hn : 1 ≤ n)
    (active : Fin (2 * n) → Fin N) (isOcc : Fin (2 * n) → Bool) (phaseNeg : Bool)
    (a : Fin (2 * n) → Bool) :
    rankNSelectUnitaryGen hn active isOcc phaseNeg a ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ := by
  unfold rankNSelectUnitaryGen
  by_cases h0 : a ⟨0, by omega⟩ = true
  · rw [ite_eq_left h0]
    have hph :
        (if phaseNeg then (-1 : ℂ) else 1) * star (if phaseNeg then (-1 : ℂ) else 1) = 1 := by
      cases phaseNeg <;> simp
    have hmul : ((if phaseNeg then (-1 : ℂ) else 1) *
        rankNXYSignGen isOcc (xyMaskFromTransition (ancTransitionBits a))) *
        star ((if phaseNeg then (-1 : ℂ) else 1) *
          rankNXYSignGen isOcc (xyMaskFromTransition (ancTransitionBits a))) = 1 := by
      rw [star_mul']
      calc _ = ((if phaseNeg then (-1 : ℂ) else 1) * star (if phaseNeg then (-1 : ℂ) else 1)) *
              (rankNXYSignGen isOcc (xyMaskFromTransition (ancTransitionBits a)) *
                star (rankNXYSignGen isOcc (xyMaskFromTransition (ancTransitionBits a)))) := by ring
        _ = 1 * 1 := by rw [hph, rankNXYSignGen_mul_star]
        _ = 1 := one_mul 1
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, smul_mul_assoc,
      mul_smul_comm, smul_smul, ← star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp (pauliStringMat_mem_unitaryGroup _), hmul, one_smul]
  · rw [ite_eq_right h0, Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp (pauliStringMat_mem_unitaryGroup _),
      rankNIZSignGen_mul_star, one_smul]

/-- Stage 1 (sector-1 initialization) of `selectRankNCircuitGen`: controlled on ancilla `0 = true`,
applies `(if xyFlip then -1 else 1) • (JW Z-string) • Y_{active 0} X_1 ⋯ X_{2n-1}`. -/
noncomputable def selectRankNInitGen {N n : ℕ} (hn : 1 ≤ n) (active : Fin (2 * n) → Fin N)
    (xyFlip : Bool) : Circuit (2 * n + N) :=
  let phaseGate : Circuit (2 * n + N) :=
    if xyFlip then [placeAncZ (M := 2 * n) (N := N) ⟨0, by omega⟩] else []
  let jwSites : List (Fin N) :=
    (List.finRange N).filter fun m ↦
      decide (∀ t : Fin (2 * n), active t ≠ m) && jwZStringMask active m
  let xSites : List (Fin N) :=
    List.ofFn fun j : Fin (2 * n - 1) ↦ active ⟨j.val + 1, by omega⟩
  phaseGate ++
  (jwSites.map fun m ↦ placeCtrlAncSys (M := 2 * n) ⟨0, by omega⟩ true m Gate.pauliZ) ++
  [placeCtrlAncSys (M := 2 * n) ⟨0, by omega⟩ true (active ⟨0, by omega⟩) gatePauliY] ++
  (xSites.map fun s ↦ placeCtrlAncSys (M := 2 * n) ⟨0, by omega⟩ true s Gate.not)

/-- Stage 1 (sector-1 initialization) of `selectRankNCircuit`: controlled on ancilla `0 = true`,
applies `(-1)^(n(n-1)/2) • (JW Z-string) • Y_{active 0} X_{active 1} ⋯ X_{active (2n-1)}`. -/
noncomputable def selectRankNInit {N n : ℕ} (hn : 1 ≤ n) (active : Fin (2 * n) → Fin N) :
    Circuit (2 * n + N) :=
  selectRankNInitGen hn active (decide (Odd (n * (n - 1) / 2)))

/-- Stage 2 (`2n - 1` adjacent-pair CZ steps, `4n - 2` CZ gates total) of `selectRankNCircuit`. -/
noncomputable def selectRankNSteps {N n : ℕ} (active : Fin (2 * n) → Fin N) :
    Circuit (2 * n + N) :=
  (List.ofFn fun m : Fin (2 * n - 1) ↦
    [placeCtrlAncSys (M := 2 * n) ⟨m.val + 1, by omega⟩ true (active ⟨m.val, by omega⟩) Gate.pauliZ,
     placeCtrlAncSys (M := 2 * n) ⟨m.val + 1, by omega⟩ true
       (active ⟨m.val + 1, by omega⟩) Gate.pauliZ]).flatten

/-- Stage 3 (single-qubit ancilla `Z`-boundary parity layer) for arbitrary occupied mask `isOcc`:
places a single-qubit `Z` gate on ancilla transition wire `m + 1` whenever
`isOcc m ≠ isOcc (m + 1)` (`0` extra CNOTs; collapses to the single wire `n` for Hartree–Fock
ordering). -/
noncomputable def selectRankNParityZ {N n : ℕ} (hn : 1 ≤ n) (isOcc : Fin (2 * n) → Bool) :
    Circuit (2 * n + N) :=
  (List.ofFn fun m : Fin (2 * n - 1) ↦
    if isOcc ⟨m.val, by omega⟩ != isOcc ⟨m.val + 1, by omega⟩ then
      [placeAncZ (M := 2 * n) (N := N) ⟨m.val + 1, by omega⟩]
    else []).flatten

/-- **Exact general rank-`n` signed `Select` circuit** on `2n + N` qubits (`n ≥ 1`) for
**Hartree–Fock ordered** orbitals (`n` occupied below `n` virtual):
1. `selectRankNInit`: sector-1 initialization (`Y_0 X_1 ⋯ X_{2n-1}` + JW `Z`-strings + phase),
2. `selectRankNSteps`: `2n - 1` adjacent-pair CZ steps (`4n - 2` CZ gates),
3. One single-qubit `Z` gate on bridge ancilla wire `n` (`b_{n-1}`, 0 extra CNOTs!). -/
noncomputable def selectRankNCircuit {N n : ℕ} (hn : 1 ≤ n) (active : Fin (2 * n) → Fin N) :
    Circuit (2 * n + N) :=
  selectRankNInit hn active ++
  selectRankNSteps active ++
  [placeAncZ (M := 2 * n) (N := N) ⟨n, by omega⟩]

/-- **Exact general rank-`n` signed `Select` circuit** on `2n + N` qubits (`n ≥ 1`) for
**arbitrary disjoint occupied/virtual orbital tuples**:
1. `selectRankNInitGen`: sector-1 initialization with phase bit `phaseNeg ^^ !isOcc 0`,
2. `selectRankNSteps`: `2n - 1` adjacent-pair CZ steps (`4n - 2` CZ gates),
3. `selectRankNParityZ`: `≤ 2n - 1` single-qubit ancilla `Z` gates at `isOcc` boundaries (`0`
   extra CNOTs). -/
noncomputable def selectRankNCircuitGen {N n : ℕ} (hn : 1 ≤ n) (active : Fin (2 * n) → Fin N)
    (isOcc : Fin (2 * n) → Bool) (phaseNeg : Bool) : Circuit (2 * n + N) :=
  selectRankNInitGen hn active (phaseNeg ^^ !isOcc ⟨0, by omega⟩) ++
  selectRankNSteps active ++
  selectRankNParityZ hn isOcc

/-- Decomposition of `selectRankNInitGen` into its phase, JW-`Z`, `Y`, and `X` gate lists. -/
theorem selectRankNInitGen_eq_append {N n : ℕ} (hn : 1 ≤ n) (active : Fin (2 * n) → Fin N)
    (xyFlip : Bool) :
    selectRankNInitGen hn active xyFlip =
      (if xyFlip then [placeAncZ (M := 2 * n) (N := N) ⟨0, by omega⟩] else []) ++
      (((List.finRange N).filter fun m ↦
          decide (∀ t : Fin (2 * n), active t ≠ m) && jwZStringMask active m).map fun m ↦
        placeCtrlAncSys (M := 2 * n) ⟨0, by omega⟩ true m Gate.pauliZ) ++
      [placeCtrlAncSys (M := 2 * n) ⟨0, by omega⟩ true (active ⟨0, by omega⟩) gatePauliY] ++
      ((List.ofFn fun j : Fin (2 * n - 1) ↦ active ⟨j.val + 1, by omega⟩).map fun s ↦
        placeCtrlAncSys (M := 2 * n) ⟨0, by omega⟩ true s Gate.not) := by rfl

/-- Decomposition of `selectRankNInit` into its phase, JW-`Z`, `Y`, and `X` gate lists. -/
theorem selectRankNInit_eq_append {N n : ℕ} (hn : 1 ≤ n) (active : Fin (2 * n) → Fin N) :
    selectRankNInit hn active =
      (if Odd (n * (n - 1) / 2) then [placeAncZ (M := 2 * n) (N := N) ⟨0, by omega⟩] else []) ++
      (((List.finRange N).filter fun m ↦
          decide (∀ t : Fin (2 * n), active t ≠ m) && jwZStringMask active m).map fun m ↦
        placeCtrlAncSys (M := 2 * n) ⟨0, by omega⟩ true m Gate.pauliZ) ++
      [placeCtrlAncSys (M := 2 * n) ⟨0, by omega⟩ true (active ⟨0, by omega⟩) gatePauliY] ++
      ((List.ofFn fun j : Fin (2 * n - 1) ↦ active ⟨j.val + 1, by omega⟩).map fun s ↦
        placeCtrlAncSys (M := 2 * n) ⟨0, by omega⟩ true s Gate.not) := by
  simp [selectRankNInit, selectRankNInitGen_eq_append]

/-- Flattened list form of `selectRankNSteps`. -/
theorem selectRankNSteps_eq_flatten {N n : ℕ} (active : Fin (2 * n) → Fin N) :
    selectRankNSteps active =
      (List.ofFn fun m : Fin (2 * n - 1) ↦
        [placeCtrlAncSys (M := 2 * n) ⟨m.val + 1, by omega⟩ true (active ⟨m.val, by omega⟩)
           Gate.pauliZ,
         placeCtrlAncSys (M := 2 * n) ⟨m.val + 1, by omega⟩ true
           (active ⟨m.val + 1, by omega⟩) Gate.pauliZ]).flatten := by rfl

/-- Flattened list form of `selectRankNParityZ`. -/
theorem selectRankNParityZ_eq_flatten {N n : ℕ} (hn : 1 ≤ n) (isOcc : Fin (2 * n) → Bool) :
    selectRankNParityZ (N := N) hn isOcc =
      (List.ofFn fun m : Fin (2 * n - 1) ↦
        if isOcc ⟨m.val, by omega⟩ != isOcc ⟨m.val + 1, by omega⟩ then
          [placeAncZ (M := 2 * n) (N := N) ⟨m.val + 1, by omega⟩]
        else []).flatten := by rfl

/-- Three-stage decomposition of `selectRankNCircuit`. -/
theorem selectRankNCircuit_eq_append {N n : ℕ} (hn : 1 ≤ n) (active : Fin (2 * n) → Fin N) :
    selectRankNCircuit hn active =
      selectRankNInit hn active ++
      selectRankNSteps active ++
      [placeAncZ (M := 2 * n) (N := N) ⟨n, by omega⟩] := by rfl

/-- Three-stage decomposition of `selectRankNCircuitGen`. -/
theorem selectRankNCircuitGen_eq_append {N n : ℕ} (hn : 1 ≤ n) (active : Fin (2 * n) → Fin N)
    (isOcc : Fin (2 * n) → Bool) (phaseNeg : Bool) :
    selectRankNCircuitGen hn active isOcc phaseNeg =
      selectRankNInitGen hn active (phaseNeg ^^ !isOcc ⟨0, by omega⟩) ++
      selectRankNSteps active ++
      selectRankNParityZ hn isOcc := by rfl

private theorem reindexAncSys_selectRankNInitGen {N n : ℕ} (hn : 1 ≤ n)
    (active : Fin (2 * n) → Fin N) (hact : StrictMono active) (xyFlip : Bool) :
    reindexAncSys (selectRankNInitGen hn active xyFlip).matrix =
      lcuSelect (fun a : Fin (2 * n) → Bool ↦
        if a ⟨0, by omega⟩ then
          (if xyFlip then (-1 : ℂ) else 1) •
            pauliStringMat (rankNXYString active (fun k ↦ decide (k.val = 0)))
        else 1) := by
  unfold selectRankNInitGen
  set jwSites : List (Fin N) :=
    (List.finRange N).filter fun m ↦
      decide (∀ t : Fin (2 * n), active t ≠ m) && jwZStringMask active m
  set xSites : List (Fin N) :=
    List.ofFn fun j : Fin (2 * n - 1) ↦ active ⟨j.val + 1, by omega⟩
  have hphase : reindexAncSys (Circuit.matrix
      (if xyFlip then [placeAncZ (M := 2 * n) (N := N) ⟨0, by omega⟩] else [])) =
      lcuSelect (fun a : Fin (2 * n) → Bool ↦
        (if a ⟨0, by omega⟩ then (if xyFlip then (-1 : ℂ) else 1) else 1) •
          (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) := by
    cases xyFlip
    · simp only [Bool.false_eq_true, ↓reduceIte, ite_self, one_smul]
      rw [reindexAncSys_circuit_nil]
    · simp only [↓reduceIte]
      rw [reindexAncSys_circuit_cons _ _ _ _ (reindexAncSys_placeAncZ _)
        (reindexAncSys_circuit_nil _ _)]
      congr 1; funext a; rw [one_mul]
  have hjw := reindexAncSys_ctrlList (M := 2 * n) ⟨0, by omega⟩ true Gate.pauliZ
    Cslib.Quantum.pauliZ gatePauliZ_apply_bool jwSites
  have hy : reindexAncSys (Circuit.matrix
      [placeCtrlAncSys (M := 2 * n) ⟨0, by omega⟩ true (active ⟨0, by omega⟩) gatePauliY]) =
      lcuSelect (fun a : Fin (2 * n) → Bool ↦
        if a ⟨0, by omega⟩ = true then qubitEmbedMat (active ⟨0, by omega⟩) pauliY else 1) := by
    rw [reindexAncSys_circuit_cons _ _ _ _
      (reindexAncSys_placeCtrlAncSys _ _ _ _ _ gatePauliY_apply_bool)
      (reindexAncSys_circuit_nil _ _)]
    congr 1; funext a; rw [one_mul]
  have hx := reindexAncSys_ctrlList (M := 2 * n) ⟨0, by omega⟩ true Gate.not
    Cslib.Quantum.pauliX gateNot_apply_bool xSites
  rw [reindexAncSys_circuit_append _ _ _ _
    (reindexAncSys_circuit_append _ _ _ _
      (reindexAncSys_circuit_append _ _ _ _ hphase hjw) hy) hx]
  congr 1; funext a
  by_cases ha0 : a ⟨0, by omega⟩ = true
  · rw [ite_eq_left ha0, ite_eq_left ha0, ite_eq_left ha0, ite_eq_left ha0, ite_eq_left ha0]
    simp only [mul_smul_comm, mul_one]
    congr 1
    have hnd_jw : jwSites.reverse.Nodup :=
      List.nodup_reverse.mpr ((List.nodup_finRange N).filter _)
    have hnd_x : xSites.reverse.Nodup :=
      List.nodup_reverse.mpr (List.nodup_ofFn.mpr fun j₁ j₂ h => Fin.ext (by
        have := Fin.ext_iff.mp (hact.injective h); simp at this; omega))
    rw [prod_map_qubitEmbedMat_nodup _ _ hnd_jw, prod_map_qubitEmbedMat_nodup _ _ hnd_x,
      qubitEmbedMat_eq_piKronecker, piKronecker_mul, piKronecker_mul, pauliStringMat_eq_piKronecker]
    congr 1; funext m
    by_cases hex : ∃ t : Fin (2 * n), active t = m
    · obtain ⟨t₀, ht₀⟩ := hex
      rw [← ht₀, rankNXYString_apply_active hact]
      have hnot_jw : active t₀ ∉ jwSites.reverse := by
        simp only [jwSites, List.mem_reverse, List.mem_filter, List.mem_finRange, true_and,
          Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro hall; exact absurd rfl (hall t₀)
      by_cases ht0 : t₀.val = 0
      · have hmeq : active t₀ = active ⟨0, by omega⟩ := congrArg active (Fin.ext ht0)
        have hnot_x : active t₀ ∉ xSites.reverse := by
          simp only [xSites, List.mem_reverse, List.mem_ofFn, not_exists]
          intro j hj
          have := Fin.ext_iff.mp (hact.injective (hj.trans hmeq))
          simp at this
        rw [hmeq] at hnot_x hnot_jw
        simp [hnot_x, hmeq, hnot_jw, ht0]
      · have hmne : active t₀ ≠ active ⟨0, by omega⟩ := fun h =>
          ht0 (by have := Fin.ext_iff.mp (hact.injective h); simpa using this)
        have hmem_x : active t₀ ∈ xSites.reverse := by
          simp only [xSites, List.mem_reverse, List.mem_ofFn]
          exact ⟨⟨t₀.val - 1, by omega⟩, congrArg active (Fin.ext (by simp; omega))⟩
        simp [hmem_x, hmne, hnot_jw, ht0]
    · push Not at hex
      rw [rankNXYString_apply_inactive _ hex]
      have hmne : m ≠ active ⟨0, by omega⟩ := fun h => hex ⟨0, by omega⟩ h.symm
      have hnot_x : m ∉ xSites.reverse := by
        simp only [xSites, List.mem_reverse, List.mem_ofFn, not_exists]
        intro j hj; exact hex ⟨j.val + 1, by omega⟩ hj
      have hmem_jw : m ∈ jwSites.reverse ↔ jwZStringMask active m = true := by
        simp only [jwSites, List.mem_reverse, List.mem_filter, List.mem_finRange, true_and,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hex, h⟩⟩
      by_cases hmask : jwZStringMask active m = true
      · simp [hnot_x, hmne, hmem_jw.mpr hmask, hmask]
      · simp [hnot_x, hmne, mt hmem_jw.mp hmask, hmask]
  · simp [ha0]

private theorem reindexAncSys_selectRankNInit {N n : ℕ} (hn : 1 ≤ n)
    (active : Fin (2 * n) → Fin N) (hact : StrictMono active) :
    reindexAncSys (selectRankNInit hn active).matrix =
      lcuSelect (fun a : Fin (2 * n) → Bool ↦
        if a ⟨0, by omega⟩ then
          ((-1 : ℂ) ^ (n * (n - 1) / 2)) •
            pauliStringMat (rankNXYString active (fun k ↦ decide (k.val = 0)))
        else 1) := by
  rw [selectRankNInit, reindexAncSys_selectRankNInitGen hn active hact]
  congr 1; funext a
  by_cases ha0 : a ⟨0, by omega⟩ = true
  · rw [ite_eq_left ha0, ite_eq_left ha0]
    congr 1
    rcases Nat.even_or_odd (n * (n - 1) / 2) with hev | ho
    · simp [Nat.not_odd_iff_even.mpr hev, hev.neg_one_pow]
    · simp [ho, ho.neg_one_pow]
  · simp [ha0]

private theorem reindexAncSys_selectRankNSteps {N n : ℕ} (active : Fin (2 * n) → Fin N)
    (hact : StrictMono active) :
    reindexAncSys (selectRankNSteps active).matrix =
      lcuSelect (fun a : Fin (2 * n) → Bool ↦
        pauliStringMat (rankNIZString active (adjacentZDiff (ancTransitionBits a)))) := by
  have haux : ∀ (d : ℕ) (hd : d ≤ 2 * n - 1),
      reindexAncSys (Circuit.matrix ((List.ofFn fun m : Fin d ↦
        [placeCtrlAncSys (M := 2 * n) ⟨m.val + 1, by omega⟩ true (active ⟨m.val, by omega⟩)
           Gate.pauliZ,
         placeCtrlAncSys (M := 2 * n) ⟨m.val + 1, by omega⟩ true (active ⟨m.val + 1, by omega⟩)
           Gate.pauliZ]).flatten)) =
      lcuSelect (fun a : Fin (2 * n) → Bool ↦
        pauliStringMat (rankNIZString active (fun k : Fin (2 * n) ↦
          (if h1 : 0 < k.val ∧ k.val - 1 < d then a ⟨k.val, by omega⟩ else false) ^^
          (if h2 : k.val < d then a ⟨k.val + 1, by omega⟩ else false)))) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [List.ofFn_zero, List.flatten_nil]
      rw [reindexAncSys_circuit_nil]
      congr 1; funext a
      rw [pauliStringMat_eq_piKronecker, ← piKronecker_one]
      congr 1; funext m
      by_cases hex : ∃ t : Fin (2 * n), active t = m
      · obtain ⟨t₀, rfl⟩ := hex
        rw [rankNIZString_apply_active hact]
        simp
      · push Not at hex
        rw [rankNIZString_apply_inactive _ hex]
        simp
    | succ d ih =>
      intro hd
      have hsplit : (List.ofFn fun m : Fin (d + 1) ↦
          [placeCtrlAncSys (M := 2 * n) ⟨m.val + 1, by omega⟩ true (active ⟨m.val, by omega⟩)
             Gate.pauliZ,
           placeCtrlAncSys (M := 2 * n) ⟨m.val + 1, by omega⟩ true (active ⟨m.val + 1, by omega⟩)
             Gate.pauliZ]).flatten =
          (List.ofFn fun m : Fin d ↦
            [placeCtrlAncSys (M := 2 * n) ⟨m.val + 1, by omega⟩ true (active ⟨m.val, by omega⟩)
               Gate.pauliZ,
             placeCtrlAncSys (M := 2 * n) ⟨m.val + 1, by omega⟩ true (active ⟨m.val + 1, by omega⟩)
               Gate.pauliZ]).flatten ++
          [placeCtrlAncSys (M := 2 * n) ⟨d + 1, by omega⟩ true (active ⟨d, by omega⟩) Gate.pauliZ,
           placeCtrlAncSys (M := 2 * n) ⟨d + 1, by omega⟩ true (active ⟨d + 1, by omega⟩)
             Gate.pauliZ] := by
        rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_cons,
          List.flatten_nil, List.append_nil]
        rfl
      have hstep2 : reindexAncSys (Circuit.matrix
          [placeCtrlAncSys (M := 2 * n) ⟨d + 1, by omega⟩ true (active ⟨d + 1, by omega⟩)
             Gate.pauliZ]) =
          lcuSelect (fun a : Fin (2 * n) → Bool ↦
            if a ⟨d + 1, by omega⟩ = true then
              qubitEmbedMat (active ⟨d + 1, by omega⟩) Cslib.Quantum.pauliZ else 1) := by
        rw [reindexAncSys_circuit_cons _ _ _ _
          (reindexAncSys_placeCtrlAncSys _ _ _ _ _ gatePauliZ_apply_bool)
          (reindexAncSys_circuit_nil _ _)]
        congr 1; funext a; rw [one_mul]
      have hstep : reindexAncSys (Circuit.matrix
          [placeCtrlAncSys (M := 2 * n) ⟨d + 1, by omega⟩ true (active ⟨d, by omega⟩) Gate.pauliZ,
           placeCtrlAncSys (M := 2 * n) ⟨d + 1, by omega⟩ true (active ⟨d + 1, by omega⟩)
             Gate.pauliZ]) =
          lcuSelect (fun a : Fin (2 * n) → Bool ↦
            (if a ⟨d + 1, by omega⟩ = true then
              qubitEmbedMat (active ⟨d + 1, by omega⟩) Cslib.Quantum.pauliZ else 1) *
            (if a ⟨d + 1, by omega⟩ = true then
              qubitEmbedMat (active ⟨d, by omega⟩) Cslib.Quantum.pauliZ else 1)) :=
        reindexAncSys_circuit_cons _ _ _ _
          (reindexAncSys_placeCtrlAncSys _ _ _ _ _ gatePauliZ_apply_bool) hstep2
      rw [hsplit, reindexAncSys_circuit_append _ _ _ _ (ih (by omega)) hstep]
      congr 1; funext a
      have hcond_site (b : Bool) (s : Fin N) :
          (if b then qubitEmbedMat s Cslib.Quantum.pauliZ else 1) =
            piKronecker (fun m ↦ if m = s then (if b then Cslib.Quantum.pauliZ else 1) else 1) := by
        cases b
        · simp [piKronecker_one]
        · simp only [↓reduceIte, qubitEmbedMat_eq_piKronecker]
          congr 1; funext m; by_cases h : m = s <;> simp [h]
      rw [hcond_site, hcond_site, pauliStringMat_eq_piKronecker, pauliStringMat_eq_piKronecker,
        piKronecker_mul, piKronecker_mul]
      congr 1; funext m
      by_cases hex : ∃ t : Fin (2 * n), active t = m
      · obtain ⟨t₀, rfl⟩ := hex
        rw [rankNIZString_apply_active hact, rankNIZString_apply_active hact]
        have hmeq_d : active t₀ = active ⟨d, by omega⟩ ↔ t₀.val = d :=
          ⟨fun h => by have := Fin.ext_iff.mp (hact.injective h); simpa using this,
           fun h => congrArg active (Fin.ext h)⟩
        have hmeq_d1 : active t₀ = active ⟨d + 1, by omega⟩ ↔ t₀.val = d + 1 :=
          ⟨fun h => by have := Fin.ext_iff.mp (hact.injective h); simpa using this,
           fun h => congrArg active (Fin.ext h)⟩
        by_cases htd : t₀.val = d
        · have h1 : active t₀ = active ⟨d, by omega⟩ := hmeq_d.mpr htd
          have h2 : active t₀ ≠ active ⟨d + 1, by omega⟩ := fun h => by
            have := hmeq_d1.mp h; omega
          have hne_dd1 : active ⟨d, by omega⟩ ≠ active ⟨d + 1, by omega⟩ := h1 ▸ h2
          simp only [h1, hne_dd1, ↓reduceIte, htd]
          have hc1 : ¬(d < d) := lt_irrefl d
          have hc2 : d < d + 1 := Nat.lt_succ_self d
          have hc3 : (0 < d ∧ d - 1 < d + 1) ↔ (0 < d ∧ d - 1 < d) := by omega
          simp only [hc1, hc2, hc3, ↓reduceDIte, Bool.xor_false]
          cases hbit : a ⟨d + 1, by omega⟩ <;>
            cases hprev : (if h : 0 < d ∧ d - 1 < d then a ⟨d, by omega⟩ else false) <;>
            simp [Cslib.Quantum.pauliZ_mul_self]
        · by_cases htd1 : t₀.val = d + 1
          · have h1 : active t₀ ≠ active ⟨d, by omega⟩ := fun h => htd (hmeq_d.mp h)
            have h2 : active t₀ = active ⟨d + 1, by omega⟩ := hmeq_d1.mpr htd1
            have hne_d1d : active ⟨d + 1, by omega⟩ ≠ active ⟨d, by omega⟩ := h2 ▸ h1
            simp only [h2, hne_d1d, ↓reduceIte, htd1]
            have hc2 : 0 < d + 1 ∧ d + 1 - 1 < d + 1 := by omega
            have hc3 : ¬(d + 1 < d) := by omega
            have hc4 : ¬(d + 1 < d + 1) := by omega
            simp only [hc2, hc3, hc4, ↓reduceDIte, Bool.xor_false]
            cases hbit : a ⟨d + 1, by omega⟩ <;> simp
          · have h1 : active t₀ ≠ active ⟨d, by omega⟩ := fun h => htd (hmeq_d.mp h)
            have h2 : active t₀ ≠ active ⟨d + 1, by omega⟩ := fun h => htd1 (hmeq_d1.mp h)
            simp only [h1, h2, ↓reduceIte, one_mul]
            have hc1 : (0 < t₀.val ∧ t₀.val - 1 < d + 1) ↔ (0 < t₀.val ∧ t₀.val - 1 < d) := by
              omega
            have hc2 : (t₀.val < d + 1) ↔ (t₀.val < d) := by omega
            simp only [hc1, hc2]
      · push Not at hex
        rw [rankNIZString_apply_inactive _ hex, rankNIZString_apply_inactive _ hex]
        have h1 : m ≠ active ⟨d, by omega⟩ := fun h => hex ⟨d, by omega⟩ h.symm
        have h2 : m ≠ active ⟨d + 1, by omega⟩ := fun h => hex ⟨d + 1, by omega⟩ h.symm
        simp [h1, h2]
  rw [selectRankNSteps, haux (2 * n - 1) le_rfl]
  congr 1; funext a; congr 1; congr 1; funext k
  rw [adjacentZDiff_apply]
  simp only [ancTransitionBits_apply]
  by_cases h1 : 0 < k.val <;> by_cases h2 : k.val < 2 * n - 1
  · have h1' : 0 < k.val ∧ k.val - 1 < 2 * n - 1 := by omega
    rw [dite_eq_left h1', dite_eq_left h2, dite_eq_left h1]
    have hk : (⟨k.val - 1 + 1, by omega⟩ : Fin (2 * n)) = ⟨k.val, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hk]
  · have h1' : 0 < k.val ∧ k.val - 1 < 2 * n - 1 := by omega
    rw [dite_eq_left h1', dite_eq_right h2, dite_eq_left h1]
    have hk : (⟨k.val - 1 + 1, by omega⟩ : Fin (2 * n)) = ⟨k.val, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hk]
  · have h1' : ¬(0 < k.val ∧ k.val - 1 < 2 * n - 1) := by omega
    rw [dite_eq_right h1', dite_eq_left h2, dite_eq_right h1]
  · have h1' : ¬(0 < k.val ∧ k.val - 1 < 2 * n - 1) := by omega
    rw [dite_eq_right h1', dite_eq_right h2, dite_eq_right h1]

private theorem reindexAncSys_selectRankNParityZ {N n : ℕ} (hn : 1 ≤ n)
    (isOcc : Fin (2 * n) → Bool) :
    reindexAncSys (selectRankNParityZ (N := N) hn isOcc).matrix =
      lcuSelect (fun a : Fin (2 * n) → Bool ↦
        (∏ m : Fin (2 * n - 1),
          if (isOcc ⟨m.val, by omega⟩ != isOcc ⟨m.val + 1, by omega⟩) &&
              ancTransitionBits a m then (-1 : ℂ) else 1) •
          (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) := by
  have haux : ∀ (d : ℕ) (hd : d ≤ 2 * n - 1),
      reindexAncSys (Circuit.matrix ((List.ofFn fun m : Fin d ↦
        if isOcc ⟨m.val, by omega⟩ != isOcc ⟨m.val + 1, by omega⟩ then
          [placeAncZ (M := 2 * n) (N := N) ⟨m.val + 1, by omega⟩]
        else []).flatten)) =
      lcuSelect (fun a : Fin (2 * n) → Bool ↦
        (∏ m : Fin d,
          if (isOcc ⟨m.val, by omega⟩ != isOcc ⟨m.val + 1, by omega⟩) &&
              a ⟨m.val + 1, by omega⟩ then (-1 : ℂ) else 1) •
          (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [List.ofFn_zero, List.flatten_nil, Fin.prod_univ_zero, one_smul]
      exact reindexAncSys_circuit_nil _ _
    | succ d ih =>
      intro hd
      have hsplit : (List.ofFn fun m : Fin (d + 1) ↦
          if isOcc ⟨m.val, by omega⟩ != isOcc ⟨m.val + 1, by omega⟩ then
            [placeAncZ (M := 2 * n) (N := N) ⟨m.val + 1, by omega⟩]
          else []).flatten =
          (List.ofFn fun m : Fin d ↦
            if isOcc ⟨m.val, by omega⟩ != isOcc ⟨m.val + 1, by omega⟩ then
              [placeAncZ (M := 2 * n) (N := N) ⟨m.val + 1, by omega⟩]
            else []).flatten ++
          (if isOcc ⟨d, by omega⟩ != isOcc ⟨d + 1, by omega⟩ then
            [placeAncZ (M := 2 * n) (N := N) ⟨d + 1, by omega⟩]
          else []) := by
        rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_cons,
          List.flatten_nil, List.append_nil]
        rfl
      have hlast : reindexAncSys (Circuit.matrix
          (if isOcc ⟨d, by omega⟩ != isOcc ⟨d + 1, by omega⟩ then
            [placeAncZ (M := 2 * n) (N := N) ⟨d + 1, by omega⟩]
          else [])) =
          lcuSelect (fun a : Fin (2 * n) → Bool ↦
            (if (isOcc ⟨d, by omega⟩ != isOcc ⟨d + 1, by omega⟩) &&
                a ⟨d + 1, by omega⟩ then (-1 : ℂ) else 1) •
              (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) := by
        by_cases hdiff : (isOcc ⟨d, by omega⟩ != isOcc ⟨d + 1, by omega⟩) = true
        · rw [ite_eq_left hdiff]
          rw [reindexAncSys_circuit_cons _ _ _ _ (reindexAncSys_placeAncZ _)
            (reindexAncSys_circuit_nil _ _)]
          congr 1; funext a; simp [hdiff]
        · rw [ite_eq_right hdiff, reindexAncSys_circuit_nil]
          congr 1; funext a
          have hf : (isOcc ⟨d, by omega⟩ != isOcc ⟨d + 1, by omega⟩) = false :=
            Bool.eq_false_iff.mpr hdiff
          simp [hf]
      rw [hsplit, reindexAncSys_circuit_append _ _ _ _ (ih (by omega)) hlast]
      congr 1; funext a
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, Fin.prod_univ_castSucc, mul_comm]
      rfl
  rw [selectRankNParityZ_eq_flatten, haux (2 * n - 1) le_rfl]
  rfl

/-- **Exact signed rank-`n` `Select` circuit theorem** (Hartree–Fock ordered orbitals): for every
rank `n ≥ 1` and strictly increasing active orbitals `active : Fin (2 * n) → Fin N`,
`selectRankNCircuit hn active` realizes `lcuSelect (rankNSelectUnitary hn active)` with all
`2^(2n)` signs matching `jwRankN_uccFactor_eq_sum`. -/
theorem selectRankNCircuit_matrix_eq_lcuSelect {N n : ℕ} (hn : 1 ≤ n)
    (active : Fin (2 * n) → Fin N) (hact : StrictMono active) :
    reindexAncSys (selectRankNCircuit hn active).matrix =
      lcuSelect (rankNSelectUnitary hn active) := by
  unfold selectRankNCircuit
  have hbridge : reindexAncSys (Circuit.matrix
      [placeAncZ (M := 2 * n) (N := N) ⟨n, by omega⟩]) =
      lcuSelect (fun a : Fin (2 * n) → Bool ↦
        (if a ⟨n, by omega⟩ then (-1 : ℂ) else 1) •
          (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) := by
    rw [reindexAncSys_circuit_cons _ _ _ _ (reindexAncSys_placeAncZ _)
      (reindexAncSys_circuit_nil _ _)]
    congr 1; funext a; rw [one_mul]
  rw [reindexAncSys_circuit_append _ _ _ _
    (reindexAncSys_circuit_append _ _ _ _
      (reindexAncSys_selectRankNInit hn active hact)
      (reindexAncSys_selectRankNSteps active hact))
    hbridge]
  congr 1; funext a
  set b := ancTransitionBits a
  set c := adjacentZDiff b
  have hbridge_val : a ⟨n, by omega⟩ = b ⟨n - 1, by omega⟩ := by
    simp only [b, ancTransitionBits]
    exact congrArg a (Fin.ext (by simp; omega))
  unfold rankNSelectUnitary
  by_cases ha0 : a ⟨0, by omega⟩ = true
  · rw [ite_eq_left ha0, ite_eq_left ha0]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
    set y := xyMaskFromTransition b
    have hZ_mul_XY :
        pauliStringMat (rankNIZString active c) *
          pauliStringMat (rankNXYString active (fun k ↦ decide (k.val = 0))) =
        ((-1 : ℂ) ^ ((boolWeight y - 1) / 2)) • pauliStringMat (rankNXYString active y) :=
      pauliStringMat_iz_mul_xy_head0 hn active hact b
    rw [hZ_mul_XY, smul_smul, rankNXYSign_eq_pow]
    congr 1
    have hvir_eq : (fun r : Fin n ↦ y ⟨n + r.val, by omega⟩) =
        fun r : Fin n ↦ c ⟨n + r.val, by omega⟩ := by
      funext r
      have hne : n + r.val ≠ 0 := by omega
      simp only [y, xyMaskFromTransition, hne, ↓reduceIte]; rfl
    rw [hvir_eq, hbridge_val, pow_add]
    have hpar := adjacentZDiff_vir_parity hn b
    cases hb : b ⟨n - 1, by omega⟩
    · have hev : Even (boolWeight fun r : Fin n ↦ c ⟨n + r.val, by omega⟩) :=
        Nat.not_odd_iff_even.mp (by rw [hpar, hb]; decide)
      simp only [Bool.false_eq_true, ↓reduceIte, hev.neg_one_pow]; ring
    · have hodd : Odd (boolWeight fun r : Fin n ↦ c ⟨n + r.val, by omega⟩) :=
        hpar.mpr hb
      simp only [↓reduceIte, hodd.neg_one_pow]; ring
  · rw [ite_eq_right ha0, ite_eq_right ha0, mul_one, smul_mul_assoc, one_mul, rankNIZSign_eq_pow]
    congr 1
    rw [hbridge_val]
    have hpar := adjacentZDiff_occ_parity hn b
    cases hb : b ⟨n - 1, by omega⟩
    · have hev : Even (boolWeight fun r : Fin n ↦ c ⟨r.val, by omega⟩) :=
        Nat.not_odd_iff_even.mp (by rw [hpar, hb]; decide)
      change (if false = true then (-1 : ℂ) else 1) =
        (-1 : ℂ) ^ boolWeight (fun r : Fin n ↦ c ⟨r.val, by omega⟩)
      rw [hev.neg_one_pow]; simp
    · have hodd : Odd (boolWeight fun r : Fin n ↦ c ⟨r.val, by omega⟩) := hpar.mpr hb
      change (if true = true then (-1 : ℂ) else 1) =
        (-1 : ℂ) ^ boolWeight (fun r : Fin n ↦ c ⟨r.val, by omega⟩)
      rw [hodd.neg_one_pow]; simp

/-- **Exact signed rank-`n` `Select` circuit theorem for arbitrary disjoint orbitals**: for every
rank `n ≥ 1`, strictly increasing active orbitals `active : Fin (2 * n) → Fin N`, arbitrary
occupied indicator `isOcc : Fin (2 * n) → Bool`, and arbitrary fermionic phase bit `phaseNeg`,
`selectRankNCircuitGen hn active isOcc phaseNeg` realizes
`lcuSelect (rankNSelectUnitaryGen hn active isOcc phaseNeg)` with all `2^(2n)` signs
matching `jwRankN_uccFactor_eq_sum_of_disjoint`. -/
theorem selectRankNCircuitGen_matrix_eq_lcuSelect {N n : ℕ} (hn : 1 ≤ n)
    (active : Fin (2 * n) → Fin N) (hact : StrictMono active)
    (isOcc : Fin (2 * n) → Bool) (phaseNeg : Bool) :
    reindexAncSys (selectRankNCircuitGen hn active isOcc phaseNeg).matrix =
      lcuSelect (rankNSelectUnitaryGen hn active isOcc phaseNeg) := by
  unfold selectRankNCircuitGen
  rw [reindexAncSys_circuit_append _ _ _ _
    (reindexAncSys_circuit_append _ _ _ _
      (reindexAncSys_selectRankNInitGen hn active hact (phaseNeg ^^ !isOcc ⟨0, by omega⟩))
      (reindexAncSys_selectRankNSteps active hact))
    (reindexAncSys_selectRankNParityZ hn isOcc)]
  congr 1; funext a
  set b := ancTransitionBits a
  have hz : (∏ m : Fin (2 * n - 1),
      if (isOcc ⟨m.val, by omega⟩ != isOcc ⟨m.val + 1, by omega⟩) && b m then
        (-1 : ℂ) else 1) = rankNIZSignGen isOcc (adjacentZDiff b) :=
    (rankNIZSignGen_adjacentZDiff hn isOcc b).symm
  unfold rankNSelectUnitaryGen
  by_cases ha0 : a ⟨0, by omega⟩ = true
  · rw [ite_eq_left ha0, ite_eq_left ha0]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
    set y := xyMaskFromTransition b
    have hZ_mul_XY :
        pauliStringMat (rankNIZString active (adjacentZDiff b)) *
          pauliStringMat (rankNXYString active (fun k ↦ decide (k.val = 0))) =
        ((-1 : ℂ) ^ ((boolWeight y - 1) / 2)) • pauliStringMat (rankNXYString active y) :=
      pauliStringMat_iz_mul_xy_head0 hn active hact b
    have hxy_sign :
        rankNXYSignGen isOcc y =
          (if !isOcc ⟨0, by omega⟩ then (-1 : ℂ) else 1) *
          (-1 : ℂ) ^ ((boolWeight y - 1) / 2) *
          rankNIZSignGen isOcc (adjacentZDiff b) :=
      rankNXYSignGen_flip0 hn isOcc b
    rw [hZ_mul_XY, smul_smul, hz, hxy_sign]
    congr 1
    have hxor : (if (phaseNeg ^^ !isOcc ⟨0, by omega⟩) = true then (-1 : ℂ) else 1) =
        (if phaseNeg = true then (-1 : ℂ) else 1) *
        (if (!isOcc ⟨0, by omega⟩) = true then (-1 : ℂ) else 1) := by
      cases phaseNeg <;> cases isOcc ⟨0, by omega⟩ <;> simp
    rw [hxor]
    ring
  · rw [ite_eq_right ha0, ite_eq_right ha0, mul_one, smul_mul_assoc, one_mul, hz]

end Papers.arxiv_2302_08679
