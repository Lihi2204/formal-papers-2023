module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Bartusek, Dakshita Khurana, Giulio
   Malavolta, Alexander Poremba, Michael Walter, "Weakening Assumptions for Publicly-Verifiable
   Deletion", arXiv:2304.09846, https://arxiv.org/abs/2304.09846. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09846.CircuitComposition
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classical-Output Decoherence and Elementary Quantum Circuit Building Blocks

This module provides:
1. `QCircuit.decohClassical`: copies the measured classical output register of a circuit into
   fresh traced-out ancillas so downstream circuits can post-process the classical outcome as an
   exact computational-basis mixture.
2. `QCircuit.constPrep`: prepares any classical basis state `|s⟩⟨s|` in `≤ k` NOT gates.
3. `QCircuit.hadamardCircuit`: applies the Hadamard layer `H^{⊗ n}` in `n` gates.
4. `QCircuit.uniformMix`: prepares the exact uniform classical mixture `(2⁻¹)^k • 1` in `2k` gates
   (Hadamard layer followed by CNOT decoherence into fresh ancillas).

## Main definitions

* `Papers.arxiv_2304_09846.QCircuit.decohClassical`: classical-outcome decoherence circuit.
* `Papers.arxiv_2304_09846.QCircuit.constPrep`: constant basis-state preparation circuit.
* `Papers.arxiv_2304_09846.QCircuit.hadamardCircuit`: `n`-qubit Hadamard circuit `H^{⊗ n}`.
* `Papers.arxiv_2304_09846.QCircuit.uniformMix`: uniform classical-bitstring sampler circuit.

## Main results

* `Papers.arxiv_2304_09846.QCircuit.evalChannel_decohClassical`: exact decoherence identity
  `C.decohClassical.evalChannel ρ = ∑ x', (C.outcomeProb ρ x' : ℂ) • pureState (ket x')`.
* `Papers.arxiv_2304_09846.QCircuit.outcomeProb_decohClassical_comp`: exact classical
  post-processing composition law.
* `Papers.arxiv_2304_09846.QCircuit.evalChannel_constPrep`, `evalChannel_hadamardCircuit`,
  `evalChannel_uniformMix`: exact channel actions of the elementary building blocks.
-/

public section

namespace Papers.arxiv_2304_09846

open Cslib Cslib.Quantum Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

namespace QCircuit

/-! ### CNOT copy layer and `QCircuit.decohClassical` -/

/-- CNOT gate layer copying `outC` wires `w i` (`< m`) into fresh ancillas `m + i`. -/
@[expose] def cnotCopyLayer {m outC : ℕ} (w : Fin outC ↪ Fin m) : List GateCode :=
  (List.finRange outC).map fun i ↦ (false, m + i.val, [(w i).val])

theorem cnotCopyLayer_length {m outC : ℕ} (w : Fin outC ↪ Fin m) :
    (cnotCopyLayer w).length = outC := by
  simp [cnotCopyLayer]

theorem wellFormed_cnotCopyLayer {m outC : ℕ} (w : Fin outC ↪ Fin m) :
    ∀ g ∈ cnotCopyLayer w, g.WellFormed (m + outC) := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
  have hw := (w i).isLt
  have hi := i.isLt
  refine ⟨by simp, ?_, ?_⟩
  · simp
    omega
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> omega

/-- Exact unitary matrix of a single CNOT gate `(false, t, [c])` on `N` qubits. -/
theorem matrix_single_cnot {N : ℕ} (c t : Fin N) (hct : c ≠ t) (y u : Fin N → Bool) :
    (Circuit.matrix (Circuit.ofCodes N [(false, t.val, [c.val])])).1 y u =
      if u = (fun w ↦ if w = t then xor (y t) (y c) else y w) then 1 else 0 := by
  have hcond : c.val < N ∧ t.val < N ∧ c.val ≠ t.val :=
    ⟨c.isLt, t.isLt, fun h ↦ hct (Fin.ext h)⟩
  set flipY : Fin N → Bool := fun w ↦ if w = t then xor (y t) (y c) else y w
  have hplaced : GateCode.toPlacedGate? N (false, t.val, [c.val]) =
      some ⟨2, Gate.cnot, ⟨![c, t], by
        intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact (hct hij).elim
        · exact (hct hij.symm).elim
        · rfl⟩⟩ := by
    simp only [GateCode.toPlacedGate?]
    rw [dite_eq_left hcond]
  simp only [Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil, hplaced,
    Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix_apply, Gate.cnot,
    Gate.ofInvolutive, Gate.ofPerm_apply]
  have hiff : ((∀ j : Fin N, (∀ i : Fin 2, ¬![c, t] i = j) → y j = u j) ∧
      (y ∘ ![c, t] = Function.update (u ∘ ![c, t]) 1 ((u ∘ ![c, t]) 1 ^^ (u ∘ ![c, t]) 0))) ↔
      u = flipY := by
    constructor
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hjt : j = t
      · subst hjt
        have h0 := congrFun hon 0
        have h1 := congrFun hon 1
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Function.update_self, Function.update_of_ne Fin.zero_ne_one] at h0 h1
        simp only [flipY, ↓reduceIte, h0, h1, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · by_cases hjc : j = c
        · subst hjc
          have h0 := congrFun hon 0
          simp only [Function.comp_apply, Matrix.cons_val_zero,
            Function.update_of_ne Fin.zero_ne_one] at h0
          simp only [flipY, hct, ↓reduceIte, h0]
        · simp only [flipY, hjt, ↓reduceIte]
          symm
          apply hoff j
          intro i
          fin_cases i
          · exact Ne.symm hjc
          · exact Ne.symm hjt
    · rintro rfl
      refine ⟨fun j hj ↦ ?_, funext fun i ↦ ?_⟩
      · have hjt : j ≠ t := fun h ↦ hj 1 h.symm
        simp [flipY, hjt]
      · fin_cases i
        · simp [flipY, hct]
        · simp [flipY, hct]
  by_cases hu : u = flipY
  · have hpair := hiff.mpr hu
    rw [ite_eq_left hu]
    split_ifs with h_all h_on
    · rfl
    · exact (h_on hpair.2).elim
    · exact (h_all fun j hj ↦ hpair.1 j fun i hi ↦ hj ⟨i, hi⟩).elim
  · rw [ite_eq_right hu]
    split_ifs with h_all h_on
    · exact (hu (hiff.mp ⟨fun j hj ↦ h_all j fun ⟨i, hi⟩ ↦ hj i hi, h_on⟩)).elim
    · rfl
    · rfl

/-- Exact unitary matrix of the first `k` gates of `cnotCopyLayer w`. -/
theorem matrix_cnotCopyLayer_prefix {m outC : ℕ} (w : Fin outC ↪ Fin m) (k : ℕ)
    (hk : k ≤ outC) (y z : Fin (m + outC) → Bool) :
    (Circuit.matrix (Circuit.ofCodes (m + outC) ((cnotCopyLayer w).take k))).1 y z =
      if (∀ u : Fin (m + outC), ¬(m ≤ u.val ∧ u.val < m + k) → y u = z u) ∧
          (∀ (i : Fin outC), i.val < k →
            y ⟨m + i.val, by omega⟩ =
              xor (z ⟨m + i.val, by omega⟩) (z ⟨(w i).val, by omega⟩)) then
        1
      else 0 := by
  induction k generalizing y with
  | zero =>
    simp only [List.take_zero, Circuit.ofCodes, List.filterMap_nil, Circuit.matrix_nil,
      OneMemClass.coe_one, Matrix.one_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 ⟨fun u _ ↦ congrFun h1 u, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩).elim
    · exact (h1 (funext fun u ↦ h2.1 u (by omega))).elim
    · rfl
  | succ k ih =>
    have hlt : k < outC := by omega
    have hlen : k < (cnotCopyLayer w).length := by simp [cnotCopyLayer, hlt]
    have htake : (cnotCopyLayer w).take (k + 1) =
        (cnotCopyLayer w).take k ++ [(false, m + k, [(w ⟨k, hlt⟩).val])] := by
      rw [List.take_succ_eq_append_getElem hlen]
      simp [cnotCopyLayer]
    rw [htake, Circuit.ofCodes_append, Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
    let cIdx : Fin (m + outC) := ⟨(w ⟨k, hlt⟩).val, by have := (w ⟨k, hlt⟩).isLt; omega⟩
    let tIdx : Fin (m + outC) := ⟨m + k, by omega⟩
    have hct : cIdx ≠ tIdx := by
      intro h
      have hval := congrArg Fin.val h
      have := (w ⟨k, hlt⟩).isLt
      dsimp [cIdx, tIdx] at hval
      omega
    let flipY : Fin (m + outC) → Bool := fun u ↦
      if u = tIdx then xor (y tIdx) (y cIdx) else y u
    have hgate (u : Fin (m + outC) → Bool) :
        (Circuit.matrix (Circuit.ofCodes (m + outC) [(false, m + k, [(w ⟨k, hlt⟩).val])])).1 y u =
          if u = flipY then 1 else 0 :=
      matrix_single_cnot cIdx tIdx hct y u
    simp_rw [hgate]
    rw [Fintype.sum_eq_single flipY (fun u hu ↦ by simp [hu])]
    simp only [↓reduceIte, one_mul, ih (by omega)]
    have hiff :
        ((∀ u : Fin (m + outC), ¬(m ≤ u.val ∧ u.val < m + k) → flipY u = z u) ∧
          (∀ i : Fin outC, i.val < k →
            flipY ⟨m + i.val, by omega⟩ =
              xor (z ⟨m + i.val, by omega⟩) (z ⟨(w i).val, by omega⟩))) ↔
        ((∀ u : Fin (m + outC), ¬(m ≤ u.val ∧ u.val < m + (k + 1)) → y u = z u) ∧
          (∀ i : Fin outC, i.val < k + 1 →
            y ⟨m + i.val, by omega⟩ =
              xor (z ⟨m + i.val, by omega⟩) (z ⟨(w i).val, by omega⟩))) := by
      have hc_not : ¬(m ≤ cIdx.val ∧ cIdx.val < m + k) := by
        have := (w ⟨k, hlt⟩).isLt; dsimp [cIdx]; omega
      have ht_not : ¬(m ≤ tIdx.val ∧ tIdx.val < m + k) := by dsimp [tIdx]; omega
      constructor
      · rintro ⟨h1, h2⟩
        have hc_eq : y cIdx = z cIdx := by
          have := h1 cIdx hc_not
          simpa [flipY, hct] using this
        refine ⟨fun u hu ↦ ?_, fun i hi ↦ ?_⟩
        · have hu' : ¬(m ≤ u.val ∧ u.val < m + k) := by omega
          have hut : u ≠ tIdx := fun h ↦ hu (by rw [h]; dsimp [tIdx]; omega)
          have := h1 u hu'
          simpa [flipY, hut] using this
        · by_cases hik : i.val < k
          · have hit : (⟨m + i.val, by omega⟩ : Fin (m + outC)) ≠ tIdx := by
              intro h; have := congrArg Fin.val h; change m + i.val = m + k at this; omega
            have := h2 i hik
            simpa [flipY, hit] using this
          · have hieq : i = ⟨k, hlt⟩ := Fin.ext (by dsimp; omega)
            subst hieq
            have htk := h1 tIdx ht_not
            simp only [flipY, ↓reduceIte, hc_eq] at htk
            have hxor : y tIdx = xor (z tIdx) (z cIdx) := by
              rw [← htk, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
            exact hxor
      · rintro ⟨h1, h2⟩
        have hc_eq : y cIdx = z cIdx :=
          h1 cIdx (by have := (w ⟨k, hlt⟩).isLt; dsimp [cIdx]; omega)
        refine ⟨fun u hu ↦ ?_, fun i hi ↦ ?_⟩
        · by_cases hut : u = tIdx
          · subst hut
            have hk_eq := h2 ⟨k, hlt⟩ (by simp)
            simp only [flipY, ↓reduceIte, hc_eq]
            rw [hk_eq, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          · simp only [flipY, hut, ↓reduceIte]
            apply h1 u
            intro hlt'
            apply hut
            exact Fin.ext (by dsimp [tIdx]; omega)
        · have hit : (⟨m + i.val, by omega⟩ : Fin (m + outC)) ≠ tIdx := by
            intro h; have := congrArg Fin.val h; change m + i.val = m + k at this; omega
          simp only [flipY, hit, ↓reduceIte]
          exact h2 i (by omega)
    split_ifs with ha hb hb
    · rfl
    · exact (hb (hiff.mp ha)).elim
    · exact (ha (hiff.mpr hb)).elim
    · rfl

/-- Decohered classical-output version of `C : QCircuit inW outC outQ`: copies the `outC`
measured wires into fresh traced-out ancillas so the output register `outQ := outC` holds the exact
classical-outcome mixture `∑ x', outcomeProb ρ x' • |x'⟩⟨x'|`. -/
abbrev decohClassical {inW outC outQ : ℕ} (C : QCircuit inW outC outQ) :
    QCircuit inW 0 outC where
  width := C.width + outC
  gates := C.gates.map (mapGateCode (Fin.castAddEmb outC)) ++ cnotCopyLayer C.outCWires
  inWires := C.inWires.trans (Fin.castAddEmb outC)
  outCWires := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  outQWires := C.outCWires.trans (Fin.castAddEmb outC)
  out_disjoint i _ := Fin.elim0 i
  wellFormed g hg := by
    rcases List.mem_append.mp hg with hg₁ | hg₂
    · rcases List.mem_map.mp hg₁ with ⟨g₀, hg₀, rfl⟩
      exact wellFormed_mapGateCode (Fin.castAddEmb outC) (C.wellFormed g₀ hg₀)
    · exact wellFormed_cnotCopyLayer C.outCWires g hg₂

theorem decohClassical_width {inW outC outQ : ℕ} (C : QCircuit inW outC outQ) :
    C.decohClassical.width = C.width + outC := rfl

theorem decohClassical_gates_length {inW outC outQ : ℕ} (C : QCircuit inW outC outQ) :
    C.decohClassical.gates.length = C.gates.length + outC := by
  simp [cnotCopyLayer]

/-- Exact decoherence channel theorem: `C.decohClassical` outputs the exact computational-basis
classical mixture `∑ x', (C.evalBranch ρ x').trace • |x'⟩⟨x'|`. -/
theorem evalChannel_decohClassical_trace {inW outC outQ : ℕ} (C : QCircuit inW outC outQ)
    (ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) :
    C.decohClassical.evalChannel ρ =
      ∑ x' : Fin outC → Bool, (C.evalBranch ρ x').trace • pureState (ket x') := by
  classical
  let eG : C.decohClassical.Garbage ≃ (Fin outQ ⊕ C.Garbage) ⊕ Fin outC :=
    { toFun := fun w ↦
        if hlt : w.1.val < C.width then
          if hq : ∃ j, C.outQWires j = ⟨w.1.val, hlt⟩ then
            Sum.inl (Sum.inl hq.choose)
          else
            Sum.inl (Sum.inr ⟨⟨w.1.val, hlt⟩, fun ⟨s, hs⟩ ↦ by
              cases s with
              | inl i =>
                apply w.2
                refine ⟨Sum.inr i, Fin.ext ?_⟩
                have hval : (C.outCWires i).val = w.1.val := congrArg Fin.val hs
                exact hval
              | inr j => exact hq ⟨j, hs⟩⟩)
        else
          Sum.inr ⟨w.1.val - C.width, by have hw : w.1.val < C.width + outC := w.1.isLt; omega⟩
      invFun := fun
        | Sum.inl (Sum.inl j) =>
          ⟨Fin.castAddEmb outC (C.outQWires j), fun ⟨s, hs⟩ ↦ by
            cases s with
            | inl i => exact Fin.elim0 i
            | inr i => exact C.out_disjoint i j ((Fin.castAddEmb outC).injective hs)⟩
        | Sum.inl (Sum.inr g) =>
          ⟨Fin.castAddEmb outC g.1, fun ⟨s, hs⟩ ↦ by
            cases s with
            | inl i => exact Fin.elim0 i
            | inr i => exact g.2 ⟨Sum.inl i, (Fin.castAddEmb outC).injective hs⟩⟩
        | Sum.inr i =>
          ⟨Fin.natAddEmb C.width i, fun ⟨s, hs⟩ ↦ by
            cases s with
            | inl j => exact Fin.elim0 j
            | inr j => exact castAdd_ne_natAdd C.width outC (C.outCWires j) i hs⟩
      left_inv := fun w ↦ by
        apply Subtype.ext
        by_cases hlt : w.1.val < C.width
        · by_cases hq : ∃ j, C.outQWires j = ⟨w.1.val, hlt⟩
          · simp only [hlt, hq, ↓reduceDIte]
            exact Fin.ext (by simp [hq.choose_spec])
          · simp only [hlt, hq, ↓reduceDIte]
            exact Fin.ext rfl
        · simp only [hlt, ↓reduceDIte]
          exact Fin.ext (by simp; omega)
      right_inv := fun x ↦ by
        rcases x with (j | g) | i
        · have hlt : (Fin.castAddEmb outC (C.outQWires j)).val < C.width := (C.outQWires j).isLt
          have hq : ∃ k, C.outQWires k = ⟨(Fin.castAddEmb outC (C.outQWires j)).val, hlt⟩ :=
            ⟨j, Fin.ext rfl⟩
          simp only [hlt, hq, ↓reduceDIte]
          congr 2
          exact C.outQWires.injective (hq.choose_spec.trans (Fin.ext rfl))
        · have hlt : (Fin.castAddEmb outC g.1).val < C.width := g.1.isLt
          have hq : ¬∃ k, C.outQWires k = ⟨(Fin.castAddEmb outC g.1).val, hlt⟩ := by
            rintro ⟨k, hk⟩
            exact g.2 ⟨Sum.inr k, Fin.ext (congrArg Fin.val hk)⟩
          simp only [hlt, hq, ↓reduceDIte]
          congr 2
        · have hlt : ¬((Fin.natAddEmb C.width i).val < C.width) := by simp
          simp only [hlt, ↓reduceDIte]
          congr 1
          exact Fin.ext (by simp) }
  let eGfun : (C.decohClassical.Garbage → Bool) ≃
      ((Fin outQ → Bool) × (C.Garbage → Bool)) × (Fin outC → Bool) :=
    (Equiv.arrowCongr eG (Equiv.refl Bool)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow _ _ _) (Equiv.refl _)))
  have hK (q_old : Fin outQ → Bool) (g_old : C.Garbage → Bool) (g_anc : Fin outC → Bool)
      (q : Fin outC → Bool) (x : Fin inW → Bool) :
      C.decohClassical.krausOp Fin.elim0 (eGfun.symm ((q_old, g_old), g_anc)) q x =
        if q = g_anc then C.krausOp g_anc g_old q_old x else 0 := by
    have hU : C.decohClassical.unitary.1 =
        (Circuit.matrix (Circuit.ofCodes (C.width + outC) (cnotCopyLayer C.outCWires))).1 *
        (Circuit.matrix ((Circuit.ofCodes C.width C.gates).mapWires (Fin.castAddEmb outC))).1 := by
      rw [unitary_eq_matrix]
      simp only [decohClassical, Circuit.ofCodes_append, Circuit.matrix_append,
        ofCodes_map_mapGateCode _ C.wellFormed, Submonoid.coe_mul]
    rw [krausOp_apply, C.decohClassical.isometry_apply, hU, Matrix.mul_apply]
    set y : Fin (C.width + outC) → Bool :=
      C.decohClassical.outSplitEquiv.symm ((Fin.elim0, q), eGfun.symm ((q_old, g_old), g_anc))
    set w₀ : Fin (C.width + outC) → Bool := glue C.decohClassical.inWires x (bitZero _)
    set z₀ : Fin (C.width + outC) → Bool := fun u ↦ if u.val < C.width then y u else false
    have hw0_1 : w₀ ∘ Fin.castAddEmb outC = glue C.inWires x (bitZero C.width) := by
      funext w
      by_cases h : ∃ i, C.inWires i = w
      · rcases h with ⟨i, rfl⟩
        have hL := glue_apply_emb C.decohClassical.inWires x (bitZero _) i
        have hR := glue_apply_emb C.inWires x (bitZero C.width) i
        exact hL.trans hR.symm
      · have hL := glue_of_not C.decohClassical.inWires x (bitZero _) fun i hi ↦
          h ⟨i, (Fin.castAddEmb outC).injective hi⟩
        have hR := glue_of_not C.inWires x (bitZero C.width) fun i hi ↦ h ⟨i, hi⟩
        exact hL.trans hR.symm
    have hy_anc (i : Fin outC) : y ⟨C.width + i.val, by omega⟩ = g_anc i := by
      have h := C.decohClassical.outSplitEquiv_symm_garbage Fin.elim0 q
        (eGfun.symm ((q_old, g_old), g_anc)) (eG.symm (Sum.inr i))
      have hfin : (⟨C.width + i.val, by omega⟩ : Fin (C.width + outC)) = Fin.natAdd C.width i :=
        Fin.ext rfl
      rw [hfin]
      simpa [y, eGfun, Equiv.sumArrowEquivProdArrow, eG] using h
    have hy_c (i : Fin outC) : y ⟨(C.outCWires i).val, by have := (C.outCWires i).isLt; omega⟩ =
        q i := by
      have h := C.decohClassical.outSplitEquiv_symm_outQ Fin.elim0 q
        (eGfun.symm ((q_old, g_old), g_anc)) i
      exact h
    have hz0_1 : z₀ ∘ Fin.castAddEmb outC = C.outSplitEquiv.symm ((q, q_old), g_old) := by
      funext w
      have hlt : (Fin.castAddEmb outC w).val < C.width := w.isLt
      simp only [Function.comp_apply, z₀, hlt, ↓reduceIte]
      by_cases hc : ∃ i, C.outCWires i = w
      · rcases hc with ⟨i, rfl⟩
        have hL := hy_c i
        have hR := C.outSplitEquiv_symm_outC q q_old g_old i
        exact hL.trans hR.symm
      · by_cases hq : ∃ j, C.outQWires j = w
        · rcases hq with ⟨j, rfl⟩
          have hL := C.decohClassical.outSplitEquiv_symm_garbage Fin.elim0 q
            (eGfun.symm ((q_old, g_old), g_anc)) (eG.symm (Sum.inl (Sum.inl j)))
          have hR := C.outSplitEquiv_symm_outQ q q_old g_old j
          have hL' : y (Fin.castAddEmb outC (C.outQWires j)) = q_old j := by
            simpa [y, eGfun, Equiv.sumArrowEquivProdArrow, eG] using hL
          exact hL'.trans hR.symm
        · have hw : ¬∃ s, C.outWires s = w := by
            rintro ⟨s, hs⟩
            cases s with
            | inl i => exact hc ⟨i, hs⟩
            | inr j => exact hq ⟨j, hs⟩
          have hL := C.decohClassical.outSplitEquiv_symm_garbage Fin.elim0 q
            (eGfun.symm ((q_old, g_old), g_anc)) (eG.symm (Sum.inl (Sum.inr ⟨w, hw⟩)))
          have hR := C.outSplitEquiv_symm_garbage q q_old g_old ⟨w, hw⟩
          have hL' : y (Fin.castAddEmb outC w) = g_old ⟨w, hw⟩ := by
            simpa [y, eGfun, Equiv.sumArrowEquivProdArrow, eG, hq] using hL
          exact hL'.trans hR.symm
    have htake : (cnotCopyLayer C.outCWires).take outC = cnotCopyLayer C.outCWires := by
      rw [List.take_of_length_le]; simp [cnotCopyLayer]
    rw [Fintype.sum_eq_single z₀]
    · rw [← htake, matrix_cnotCopyLayer_prefix C.outCWires outC le_rfl y z₀,
        Circuit.matrix_mapWires]
      have h1 : AgreeOff (Fin.castAddEmb outC) z₀ w₀ := fun u hu ↦ by
        have hge : ¬(u.val < C.width) := fun hlt ↦ hu ⟨u.val, hlt⟩ (Fin.ext rfl)
        have hw' : w₀ u = false :=
          glue_of_not _ _ _ fun i hi ↦ hu (C.inWires i) hi
        simp [z₀, hge, hw']
      have hcnot_iff :
          ((∀ u : Fin (C.width + outC),
              ¬(C.width ≤ u.val ∧ u.val < C.width + outC) → y u = z₀ u) ∧
            (∀ i : Fin outC, i.val < outC →
              y ⟨C.width + i.val, by omega⟩ =
                xor (z₀ ⟨C.width + i.val, by omega⟩)
                  (z₀ ⟨(C.outCWires i).val, by have := (C.outCWires i).isLt; omega⟩))) ↔
          q = g_anc := by
        constructor
        · rintro ⟨_, h2⟩
          funext i
          have hi := h2 i i.isLt
          have hzi : z₀ ⟨C.width + i.val, by omega⟩ = false := by simp [z₀]
          have hzc : z₀ ⟨(C.outCWires i).val, by have := (C.outCWires i).isLt; omega⟩ = q i := by
            have : (C.outCWires i).val < C.width := (C.outCWires i).isLt
            simpa [z₀, this] using hy_c i
          rw [hy_anc i, hzi, hzc, Bool.false_xor] at hi
          exact hi.symm
        · rintro rfl
          refine ⟨fun u hu ↦ ?_, fun i _ ↦ ?_⟩
          · have hlt : u.val < C.width := by omega
            simp [z₀, hlt]
          · have hzi : z₀ ⟨C.width + i.val, by omega⟩ = false := by simp [z₀]
            have hzc : z₀ ⟨(C.outCWires i).val, by have := (C.outCWires i).isLt; omega⟩ = q i := by
              have : (C.outCWires i).val < C.width := (C.outCWires i).isLt
              simpa [z₀, this] using hy_c i
            rw [hy_anc i, hzi, hzc, Bool.false_xor]
      simp only [h1, ↓reduceIte, hz0_1, hw0_1]
      split_ifs with hcond hqg hqg
      · subst hqg
        simp [krausOp_apply, isometry_apply, unitary_eq_matrix]
      · exact (hqg (hcnot_iff.mp hcond)).elim
      · exact (hcond (hcnot_iff.mpr hqg)).elim
      · simp
    · intro z hz
      rw [← htake, matrix_cnotCopyLayer_prefix C.outCWires outC le_rfl y z,
        Circuit.matrix_mapWires]
      split_ifs with hcnot h1
      · exfalso
        apply hz
        funext u
        by_cases hlt : u.val < C.width
        · simp only [z₀, hlt, ↓reduceIte]
          exact (hcnot.1 u (by omega)).symm
        · simp only [z₀, hlt, ↓reduceIte]
          have hu : ∀ v, Fin.castAddEmb outC v ≠ u := by
            intro v hv
            have hval := congrArg Fin.val hv
            simp only [Fin.castAddEmb_apply, Fin.val_castAdd] at hval
            have := v.isLt; omega
          have hw' : w₀ u = false :=
            glue_of_not _ _ _ fun i hi ↦ hu (C.inWires i) hi
          exact (h1 u hu).trans hw'
      · simp
      · simp
      · simp
  ext q₁ q₂
  rw [evalChannel_eq_evalBranch, evalBranch_eq_sum, ← Equiv.sum_comp eGfun.symm,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply,
    smul_eq_mul, pureState_apply, ket_apply]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [Fintype.sum_prod_type]
  by_cases h1 : q₁ = x' <;> by_cases h2 : q₂ = x'
  · subst h1 h2
    simp only [↓reduceIte, star_one, mul_one, hK]
    rw [evalBranch_eq_sum, Matrix.trace_sum]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply]
    rw [Finset.sum_comm]
  · simp only [h1, h2, ↓reduceIte, star_zero, mul_zero, hK]
    apply Finset.sum_eq_zero
    intro q_old _
    apply Finset.sum_eq_zero
    intro g_old _
    simp
  · simp only [h1, h2, ↓reduceIte, zero_mul, mul_zero, hK]
    apply Finset.sum_eq_zero
    intro q_old _
    apply Finset.sum_eq_zero
    intro g_old _
    simp
  · simp only [h1, h2, ↓reduceIte, zero_mul, mul_zero, hK]
    apply Finset.sum_eq_zero
    intro q_old _
    apply Finset.sum_eq_zero
    intro g_old _
    simp

/-- Exact decoherence channel theorem on positive semidefinite inputs `ρ`:
`C.decohClassical.evalChannel ρ = ∑ x', (C.outcomeProb ρ x' : ℂ) • pureState (ket x')`. -/
theorem evalChannel_decohClassical {inW outC outQ : ℕ} (C : QCircuit inW outC outQ)
    {ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ} (hρ : ρ.PosSemidef) :
    C.decohClassical.evalChannel ρ =
      ∑ x' : Fin outC → Bool, (C.outcomeProb ρ x' : ℂ) • pureState (ket x') := by
  rw [C.evalChannel_decohClassical_trace ρ]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  have hnonneg := (C.evalBranch_posSemidef hρ x').trace_nonneg
  have him : (C.evalBranch ρ x').trace.im = 0 := (Complex.nonneg_iff.mp hnonneg).2.symm
  have hcast : (C.evalBranch ρ x').trace = (C.outcomeProb ρ x' : ℂ) := by
    rw [outcomeProb_eq_re_trace]
    exact Complex.ext rfl (by simp [him])
  rw [hcast]

/-- Classical post-processing law: running `C`, measuring its `outC` classical output `x'`, and
feeding `|x'⟩` into any quantum circuit `D` succeeds with probability
`∑ x', C.outcomeProb ρ x' * D.outcomeProb |x'⟩⟨x'| y`. -/
theorem outcomeProb_decohClassical_comp {inW outC outQ outC₂ outQ₂ : ℕ}
    (C : QCircuit inW outC outQ) (D : QCircuit outC outC₂ outQ₂)
    {ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ} (hρ : ρ.PosSemidef) (y : Fin outC₂ → Bool) :
    (C.decohClassical.comp D).outcomeProb ρ y =
      ∑ x' : Fin outC → Bool, C.outcomeProb ρ x' * D.outcomeProb (pureState (ket x')) y := by
  rw [outcomeProb_comp, C.evalChannel_decohClassical hρ, outcomeProb_sum]

/-- Acceptance probability version of `outcomeProb_decohClassical_comp`. -/
theorem acceptProb_decohClassical_comp {inW outC outQ : ℕ}
    (C : QCircuit inW outC outQ) (D : QCircuit outC 1 0)
    {ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ} (hρ : ρ.PosSemidef) :
    (C.decohClassical.comp D).acceptProb ρ =
      ∑ x' : Fin outC → Bool, C.outcomeProb ρ x' * D.acceptProb (pureState (ket x')) := by
  simp only [acceptProb_eq_outcomeProb]
  exact outcomeProb_decohClassical_comp C D hρ (fun _ ↦ true)

/-! ### Elementary building-block circuits: `constPrep`, `hadamardCircuit`, `uniformMix` -/

/-- Exact unitary matrix of a single NOT gate `(false, t, [])` on `N` qubits. -/
theorem matrix_single_not {N : ℕ} (t : Fin N) (y u : Fin N → Bool) :
    (Circuit.matrix (Circuit.ofCodes N [(false, t.val, [])])).1 y u =
      if u = (fun w ↦ if w = t then !(y t) else y w) then 1 else 0 := by
  set flipY : Fin N → Bool := fun w ↦ if w = t then !(y t) else y w
  have hplaced : GateCode.toPlacedGate? N (false, t.val, []) =
      some ⟨1, Gate.not, ⟨![t], fun i j _ ↦ Subsingleton.elim i j⟩⟩ := by
    simp only [GateCode.toPlacedGate?, t.isLt, ↓reduceDIte]
  simp only [Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil, hplaced,
    Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix_apply, Gate.not,
    Gate.ofInvolutive, Gate.ofPerm_apply]
  have hiff : ((∀ j : Fin N, (∀ i : Fin 1, ¬![t] i = j) → y j = u j) ∧
      (y ∘ ![t] = fun _ : Fin 1 ↦ !((u ∘ ![t]) 0))) ↔ u = flipY := by
    constructor
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hjt : j = t
      · subst hjt
        have h0 := congrFun hon 0
        simp only [Function.comp_apply, Matrix.cons_val_zero] at h0
        simp [flipY, h0]
      · simp only [flipY, hjt, ↓reduceIte]
        symm
        apply hoff j
        intro i
        fin_cases i
        exact Ne.symm hjt
    · rintro rfl
      refine ⟨fun j hj ↦ ?_, funext fun i ↦ ?_⟩
      · have hjt : j ≠ t := fun h ↦ hj 0 h.symm
        simp [flipY, hjt]
      · fin_cases i
        simp [flipY]
  by_cases hu : u = flipY
  · have hpair := hiff.mpr hu
    rw [ite_eq_left hu]
    split_ifs with h_all h_on
    · rfl
    · exact (h_on hpair.2).elim
    · exact (h_all fun j hj ↦ hpair.1 j fun i hi ↦ hj ⟨i, hi⟩).elim
  · rw [ite_eq_right hu]
    split_ifs with h_all h_on
    · exact (hu (hiff.mp ⟨fun j hj ↦ h_all j fun ⟨i, hi⟩ ↦ hj i hi, h_on⟩)).elim
    · rfl
    · rfl

/-- NOT-gate layer flipping every bit `i` where `s i = true`. -/
@[expose] def notLayer {k : ℕ} (s : Fin k → Bool) : List GateCode :=
  (List.finRange k).filterMap fun i ↦ if s i then some (false, i.val, []) else none

theorem notLayer_length_le {k : ℕ} (s : Fin k → Bool) : (notLayer s).length ≤ k := by
  calc
    (notLayer s).length ≤ (List.finRange k).length := List.length_filterMap_le ..
    _ = k := List.length_finRange

theorem wellFormed_notLayer {k : ℕ} (s : Fin k → Bool) :
    ∀ g ∈ notLayer s, g.WellFormed k := by
  intro g hg
  rcases List.mem_filterMap.mp hg with ⟨i, _, hi⟩
  by_cases hs : s i
  · simp only [hs, ↓reduceIte, Option.some.injEq] at hi
    subst hi
    refine ⟨by simp, by simp, ?_⟩
    intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    exact i.isLt
  · simp [hs] at hi

/-- Unitary matrix of the first `r` NOT gates in `notLayer s`: flips coordinates `i < r`
where `s i = true`. -/
theorem matrix_notLayer_prefix {k : ℕ} (s : Fin k → Bool) (r : ℕ) (hr : r ≤ k)
    (y z : Fin k → Bool) :
    (Circuit.matrix (Circuit.ofCodes k
      (((List.finRange k).take r).filterMap
        fun i ↦ if s i then some (false, i.val, []) else none))).1 y z =
      if ∀ i : Fin k, y i = if i.val < r then xor (z i) (s i) else z i then 1 else 0 := by
  induction r generalizing y with
  | zero =>
    simp only [List.take_zero, List.filterMap_nil, Circuit.ofCodes, Circuit.matrix_nil,
      OneMemClass.coe_one, Matrix.one_apply, Nat.not_lt_zero, ↓reduceIte]
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (congrFun h1)).elim
    · exact (h1 (funext h2)).elim
    · rfl
  | succ r ih =>
    have hlt : r < k := by omega
    have hlen : r < (List.finRange k).length := by simp [hlt]
    have htake : (List.finRange k).take (r + 1) = (List.finRange k).take r ++ [⟨r, hlt⟩] := by
      rw [List.take_succ_eq_append_getElem hlen]
      simp
    rw [htake, List.filterMap_append]
    let rIdx : Fin k := ⟨r, hlt⟩
    by_cases hs : s rIdx
    · have htail :
          List.filterMap
            (fun i : Fin k ↦ if s i then some ((false, i.val, []) : GateCode) else none)
            [rIdx] = [(false, rIdx.val, [])] := by simp [hs]
      rw [htail, Circuit.ofCodes_append, Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
      set flipY : Fin k → Bool := fun w ↦ if w = rIdx then !(y rIdx) else y w
      have hgate (u : Fin k → Bool) :
          (Circuit.matrix (Circuit.ofCodes k [(false, rIdx.val, [])])).1 y u =
            if u = flipY then 1 else 0 :=
        matrix_single_not rIdx y u
      simp_rw [hgate]
      rw [Fintype.sum_eq_single flipY (fun u hu ↦ by simp [hu])]
      simp only [↓reduceIte, one_mul, ih (by omega)]
      have hiff : (∀ i : Fin k, flipY i = if i.val < r then xor (z i) (s i) else z i) ↔
          (∀ i : Fin k, y i = if i.val < r + 1 then xor (z i) (s i) else z i) := by
        constructor <;> intro h i
        · by_cases hir : i = rIdx
          · subst hir
            have h0 := h rIdx
            have hnot : ¬(rIdx.val < r) := by dsimp [rIdx]; omega
            have hlt' : rIdx.val < r + 1 := by dsimp [rIdx]; omega
            simp only [flipY, ↓reduceIte, hnot, hlt', hs, Bool.xor_true] at h0 ⊢
            rw [← h0, Bool.not_not]
          · have h0 := h i
            have hne : i.val ≠ r := fun heq ↦ hir (Fin.ext heq)
            have hlt_iff : i.val < r + 1 ↔ i.val < r := by omega
            simp only [flipY, hir, ↓reduceIte, hlt_iff] at h0 ⊢
            exact h0
        · by_cases hir : i = rIdx
          · subst hir
            have h0 := h rIdx
            have hnot : ¬(rIdx.val < r) := by dsimp [rIdx]; omega
            have hlt' : rIdx.val < r + 1 := by dsimp [rIdx]; omega
            simp only [flipY, ↓reduceIte, hnot, hlt', hs, Bool.xor_true] at h0 ⊢
            rw [h0, Bool.not_not]
          · have h0 := h i
            have hne : i.val ≠ r := fun heq ↦ hir (Fin.ext heq)
            have hlt_iff : i.val < r + 1 ↔ i.val < r := by omega
            simp only [flipY, hir, ↓reduceIte, hlt_iff] at h0 ⊢
            exact h0
      split_ifs with ha hb hb
      · rfl
      · exact (hb (hiff.mp ha)).elim
      · exact (ha (hiff.mpr hb)).elim
      · rfl
    · have htail :
          List.filterMap
            (fun i : Fin k ↦ if s i then some ((false, i.val, []) : GateCode) else none)
            [rIdx] = [] := by simp [hs]
      rw [htail, List.append_nil, ih (by omega)]
      have hiff : (∀ i : Fin k, y i = if i.val < r then xor (z i) (s i) else z i) ↔
          (∀ i : Fin k, y i = if i.val < r + 1 then xor (z i) (s i) else z i) := by
        constructor <;> intro h i
        · by_cases hir : i = rIdx
          · subst hir
            have h0 := h rIdx
            have hnot : ¬(rIdx.val < r) := by dsimp [rIdx]; omega
            have hlt' : rIdx.val < r + 1 := by dsimp [rIdx]; omega
            simp only [hnot, hlt', ↓reduceIte] at h0 ⊢
            simpa [Bool.eq_false_iff.mpr hs] using h0
          · have hne : i.val ≠ r := fun heq ↦ hir (Fin.ext heq)
            have hlt_iff : i.val < r + 1 ↔ i.val < r := by omega
            simpa [hlt_iff] using h i
        · by_cases hir : i = rIdx
          · subst hir
            have h0 := h rIdx
            have hnot : ¬(rIdx.val < r) := by dsimp [rIdx]; omega
            have hlt' : rIdx.val < r + 1 := by dsimp [rIdx]; omega
            simp only [hnot, hlt', ↓reduceIte] at h0 ⊢
            simpa [Bool.eq_false_iff.mpr hs] using h0
          · have hne : i.val ≠ r := fun heq ↦ hir (Fin.ext heq)
            have hlt_iff : i.val < r + 1 ↔ i.val < r := by omega
            simpa [hlt_iff] using h i
      split_ifs with ha hb hb
      · rfl
      · exact (hb (hiff.mp ha)).elim
      · exact (ha (hiff.mpr hb)).elim
      · rfl

/-- Unitary matrix of the full `notLayer s` on `k` qubits: flips each coordinate where
`s i = true`. -/
theorem matrix_notLayer {k : ℕ} (s : Fin k → Bool) (y z : Fin k → Bool) :
    (Circuit.matrix (Circuit.ofCodes k (notLayer s))).1 y z =
      if ∀ i : Fin k, y i = xor (z i) (s i) then 1 else 0 := by
  have htake : (List.finRange k).take k = List.finRange k := by
    rw [List.take_of_length_le]; simp
  have h := matrix_notLayer_prefix s k le_rfl y z
  rw [htake] at h
  change (Circuit.matrix (Circuit.ofCodes k
    ((List.finRange k).filterMap fun i ↦ if s i then some (false, i.val, []) else none))).1 y z = _
  rw [h]
  simp only [Fin.is_lt, ↓reduceIte]

/-- Constant basis-state preparation circuit: prepares `|s⟩⟨s|` from `0` inputs in `≤ k` gates. -/
abbrev constPrep {k : ℕ} (s : Fin k → Bool) : QCircuit 0 0 k where
  width := k
  gates := notLayer s
  inWires := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  outCWires := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  outQWires := Function.Embedding.refl _
  out_disjoint i _ := Fin.elim0 i
  wellFormed := wellFormed_notLayer s

theorem constPrep_gates_length_le {k : ℕ} (s : Fin k → Bool) :
    (constPrep s).gates.length ≤ k :=
  notLayer_length_le s

/-- Exact output state of `constPrep s` on the 0-qubit input density matrix `1`. -/
theorem evalChannel_constPrep {k : ℕ} (s : Fin k → Bool) :
    (constPrep s).evalChannel (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) =
      pureState (ket s) := by
  classical
  have hG : IsEmpty (constPrep s).Garbage := ⟨fun ⟨j, hj⟩ ↦ hj ⟨Sum.inr j, rfl⟩⟩
  have huniq : ∀ g : (constPrep s).Garbage → Bool, g = isEmptyElim := fun g ↦
    funext fun j ↦ isEmptyElim j
  have hK : ∀ q x, (constPrep s).krausOp Fin.elim0 isEmptyElim q x = if q = s then 1 else 0 := by
    intro q x
    rw [krausOp_apply, isometry_apply, unitary_eq_matrix]
    have hq : (constPrep s).outSplitEquiv.symm ((Fin.elim0, q), isEmptyElim) = q := by
      funext i
      exact (constPrep s).outSplitEquiv_symm_outQ Fin.elim0 q isEmptyElim i
    have hx : glue (constPrep s).inWires x (bitZero k) = bitZero k := by
      funext i
      exact glue_of_not _ _ _ fun j ↦ Fin.elim0 j
    rw [hq, hx]
    have htake : (List.finRange k).take k = List.finRange k := by
      rw [List.take_of_length_le]; simp
    have hmat := matrix_notLayer_prefix s k le_rfl q (bitZero k)
    rw [htake] at hmat
    refine hmat.trans ?_
    have hiff : (∀ i : Fin k, q i = if i.val < k then xor (bitZero k i) (s i) else bitZero k i) ↔
        q = s := by
      constructor
      · intro h; funext i; simpa [i.isLt] using h i
      · rintro rfl i; simp [i.isLt]
    split_ifs with ha hb hb
    · rfl
    · exact (hb (hiff.mp ha)).elim
    · exact (ha (hiff.mpr hb)).elim
    · rfl
  ext q₁ q₂
  rw [evalChannel_eq_evalBranch, evalBranch_eq_sum,
    Fintype.sum_eq_single isEmptyElim (fun g hg ↦ (hg (huniq g)).elim)]
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, pureState_apply, ket_apply]
  have h0 : ∀ x : Fin 0 → Bool, x = Fin.elim0 := fun x ↦ funext fun i ↦ Fin.elim0 i
  rw [Fintype.sum_eq_single Fin.elim0 (fun x hx ↦ (hx (h0 x)).elim),
    Fintype.sum_eq_single Fin.elim0 (fun x hx ↦ (hx (h0 x)).elim)]
  simp [hK]

/-- `n`-qubit Hadamard circuit `H^{⊗ n}` (`n` gates). -/
abbrev hadamardCircuit (n : ℕ) : QCircuit n 0 n where
  width := n
  gates := hadamardCodes 0 n
  inWires := Function.Embedding.refl _
  outCWires := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  outQWires := Function.Embedding.refl _
  out_disjoint i _ := Fin.elim0 i
  wellFormed := wellFormed_hadamardCodes (by omega : 0 + n ≤ n)

theorem hadamardCircuit_gates_length (n : ℕ) : (hadamardCircuit n).gates.length = n := by
  simp [hadamardCodes]

/-- Exact channel action of `hadamardCircuit n`: conjugation by `hadamardAllMatrix n`. -/
theorem evalChannel_hadamardCircuit (n : ℕ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (hadamardCircuit n).evalChannel ρ =
      hadamardAllMatrix n * ρ * (hadamardAllMatrix n)ᴴ := by
  classical
  have hG : IsEmpty (hadamardCircuit n).Garbage := ⟨fun ⟨j, hj⟩ ↦ hj ⟨Sum.inr j, rfl⟩⟩
  have huniq : ∀ g : (hadamardCircuit n).Garbage → Bool, g = isEmptyElim := fun g ↦
    funext fun j ↦ isEmptyElim j
  have hK : (hadamardCircuit n).krausOp Fin.elim0 isEmptyElim = hadamardAllMatrix n := by
    ext q x
    rw [krausOp_apply, isometry_apply, unitary_eq_matrix]
    have hq : (hadamardCircuit n).outSplitEquiv.symm ((Fin.elim0, q), isEmptyElim) = q := by
      funext i
      exact (hadamardCircuit n).outSplitEquiv_symm_outQ Fin.elim0 q isEmptyElim i
    have hx : glue (hadamardCircuit n).inWires x (bitZero n) = x := by
      funext i
      exact glue_apply_emb (Function.Embedding.refl (Fin n)) x (bitZero n) i
    rw [hq, hx]
    exact (congrFun (congrFun (hadamardAllMatrix_eq_circuit_matrix n) q) x).symm
  rw [evalChannel_eq_evalBranch, evalBranch_eq_sum,
    Fintype.sum_eq_single isEmptyElim (fun g hg ↦ (hg (huniq g)).elim), hK]

/-- Uniform classical-bitstring sampling circuit on `k` bits (`2k` gates): applies `H^{⊗ k}`
to `|0^k⟩` and decoheres in the computational basis via `decohClassical`. -/
noncomputable abbrev uniformMix (k : ℕ) : QCircuit 0 0 k :=
  ((constPrep (bitZero k)).comp (hadamardCircuit k)).measureQuantum.decohClassical

theorem uniformMix_width (k : ℕ) : (uniformMix k).width = k + k + k := rfl

theorem uniformMix_gates_length_le (k : ℕ) : (uniformMix k).gates.length ≤ 3 * k := by
  change
    (((constPrep (bitZero k)).comp (hadamardCircuit k)).measureQuantum.decohClassical).gates.length
      ≤ 3 * k
  rw [decohClassical_gates_length]
  have h1 := constPrep_gates_length_le (bitZero k)
  have h2 := hadamardCircuit_gates_length k
  have h4 := comp_gates_length (constPrep (bitZero k)) (hadamardCircuit k)
  have hm : (((constPrep (bitZero k)).comp (hadamardCircuit k)).measureQuantum).gates.length =
      ((constPrep (bitZero k)).comp (hadamardCircuit k)).gates.length := rfl
  omega

/-- Exact channel output of `uniformMix k`: the exact uniform classical mixture
`∑ x : Fin k → Bool, ((2 : ℝ) ^ k)⁻¹ • |x⟩⟨x|`. -/
theorem evalChannel_uniformMix (k : ℕ) :
    (uniformMix k).evalChannel (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) =
      ∑ x : Fin k → Bool, (((2 : ℝ) ^ k)⁻¹ : ℂ) • pureState (ket x) := by
  have h1 : (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ).PosSemidef := Matrix.PosSemidef.one
  rw [evalChannel_decohClassical _ h1]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [outcomeProb_measureQuantum, evalChannel_comp, evalChannel_constPrep,
    evalChannel_hadamardCircuit]
  have hamp : hadamardAllMatrix k x (bitZero k) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k := by
    have hk : 0 + k ≤ k := by omega
    rw [hadamardAllMatrix_eq_circuit_matrix k, ← Circuit.eval_ket_apply,
      eval_hadamardCodes_ket hk (bitZero k) (fun _ ↦ rfl), WithLp.ofLp_sum, Finset.sum_apply]
    have hglue (r : Fin k → Bool) : glue (blockEmb 0 hk) r (bitZero k) = r := by
      funext i
      rw [glue_blockEmb_apply, dite_eq_left ⟨Nat.zero_le _, by omega⟩]
      simp
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hglue, ket_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hentry :
      (hadamardAllMatrix k * pureState (ket (bitZero k)) * (hadamardAllMatrix k)ᴴ) x x =
        (((2 : ℝ) ^ k)⁻¹ : ℂ) := by
    simp only [Matrix.mul_apply, conjTranspose_apply, pureState_apply, ket_apply]
    rw [Fintype.sum_eq_single (bitZero k) (fun b hb ↦ by simp [hb]),
      Fintype.sum_eq_single (bitZero k) (fun a ha ↦ by simp [ha])]
    simp only [↓reduceIte, star_one, mul_one, hamp, star_pow, Complex.star_def, Complex.conj_ofReal]
    rw [← mul_pow, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity),
      Complex.ofReal_inv, Complex.ofReal_ofNat, inv_pow]
  rw [hentry]
  have hcast : (((2 : ℝ) : ℂ) ^ k)⁻¹ = ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_re]

end QCircuit

/-! ### Polynomial-size lifts to `QPTFamily` -/

namespace QPTFamily

/-- Classical-output decoherence preserves polynomial size (requires `PolynomiallyBounded outC`). -/
def decohClassical {inW outC outQ : ℕ → ℕ} (F : QPTFamily inW outC outQ)
    (houtC : PolynomiallyBounded outC) : QPTFamily inW (fun _ ↦ 0) outC where
  circuit k := (F.circuit k).decohClassical
  poly_width := by
    simpa [QCircuit.decohClassical_width] using F.poly_width.add houtC
  poly_gates := by
    have heq : (fun n ↦ (F.circuit n).decohClassical.gates.length) =
        fun n ↦ (F.circuit n).gates.length + outC n :=
      funext fun n ↦ (F.circuit n).decohClassical_gates_length
    rw [heq]
    exact F.poly_gates.add houtC

theorem decohClassical_circuit {inW outC outQ : ℕ → ℕ} (F : QPTFamily inW outC outQ)
    (houtC : PolynomiallyBounded outC) (k : ℕ) :
    (F.decohClassical houtC).circuit k = (F.circuit k).decohClassical := by rfl

/-- Family of constant basis-state preparation circuits for any family of bitstrings `s λ`. -/
def constPrep {k : ℕ → ℕ} (hk : PolynomiallyBounded k) (s : ∀ n, Fin (k n) → Bool) :
    QPTFamily (fun _ ↦ 0) (fun _ ↦ 0) k where
  circuit n := QCircuit.constPrep (s n)
  poly_width := hk
  poly_gates := hk.mono_of_le fun n ↦ QCircuit.constPrep_gates_length_le (s n)

theorem constPrep_circuit {k : ℕ → ℕ} (hk : PolynomiallyBounded k) (s : ∀ n, Fin (k n) → Bool)
    (n : ℕ) : (constPrep hk s).circuit n = QCircuit.constPrep (s n) := by rfl

/-- Family of Hadamard layers `H^{⊗ k(λ)}`. -/
def hadamardCircuit {k : ℕ → ℕ} (hk : PolynomiallyBounded k) :
    QPTFamily k (fun _ ↦ 0) k where
  circuit n := QCircuit.hadamardCircuit (k n)
  poly_width := hk
  poly_gates := by
    have heq : (fun n ↦ (QCircuit.hadamardCircuit (k n)).gates.length) = k :=
      funext fun n ↦ QCircuit.hadamardCircuit_gates_length (k n)
    rw [heq]
    exact hk

theorem hadamardCircuit_circuit {k : ℕ → ℕ} (hk : PolynomiallyBounded k) (n : ℕ) :
    (hadamardCircuit hk).circuit n = QCircuit.hadamardCircuit (k n) := by rfl

/-- Family of uniform classical-bitstring samplers on `k(λ)` bits. -/
noncomputable def uniformMix {k : ℕ → ℕ} (hk : PolynomiallyBounded k) :
    QPTFamily (fun _ ↦ 0) (fun _ ↦ 0) k where
  circuit n := QCircuit.uniformMix (k n)
  poly_width := by
    have heq : (fun n ↦ (QCircuit.uniformMix (k n)).width) = fun n ↦ k n + k n + k n :=
      funext fun n ↦ QCircuit.uniformMix_width (k n)
    rw [heq]
    exact (hk.add hk).add hk
  poly_gates := ((PolynomiallyBounded.const 3).mul hk).mono_of_le
    fun n ↦ QCircuit.uniformMix_gates_length_le (k n)

theorem uniformMix_circuit {k : ℕ → ℕ} (hk : PolynomiallyBounded k) (n : ℕ) :
    (uniformMix hk).circuit n = QCircuit.uniformMix (k n) := by rfl

end QPTFamily

end Papers.arxiv_2304_09846
