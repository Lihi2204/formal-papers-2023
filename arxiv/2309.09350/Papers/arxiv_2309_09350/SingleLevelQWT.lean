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

public import Papers.arxiv_2309_09350.CircuitOps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Level Quantum Wavelet Transform (`1QWT`, Theorem 1 of `arXiv:2309.09350`)

This module assembles the complete deterministic single-level Quantum Wavelet Transform (`1QWT`)
circuit and proves **Theorem 1** of `arXiv:2309.09350`:

1. **Deterministic single-level QWT (`qwt1Circuit`)**: combines `prepCircuit`, `selectCodes`,
   `simpleCircuitInv (unprepCircuit)`, amplitude reduction on the parity ancilla `par` by
   `oaaReductionAngle w.l1Norm⁻¹`, `t = oaaRounds w.l1Norm⁻¹` iterations of exact oblivious
   amplitude amplification (`Amplification.oaa_exact_unitary`) using `reflectNoAncCircuit (m + 1)`,
   global phase correction `(-1)^t`, and `ctrlUshiftAnyCodes` (repaired Eq. (8)).
   Uses `m + 1` clean ancillas (`m = ⌈log₂(2K)⌉`), `0` borrowed qubits, and
   `≤ (2t + 1) * (125 n + 24 M + 1) + 114 n + 1` `SimpleGate`s (`⊆ ElementaryGates`).
2. **Theorem 1 (`theorem_1QWT_general`, `theorem_1QWT_bounded`, `theorem_1QWT`)**:
   - Unconditionally for every `WaveletFilter K` (`M = 2K ≤ 2^n`, `n ≥ 1`) with exact round count
     `t = oaaRounds w.l1Norm⁻¹ ≤ ⌈w.l1Norm⌉ ≤ ⌈√M⌉`;
   - In the paper's constant-round regime `1 / 4 < w.l1Norm⁻¹` (where `t ≤ 3`), yielding
     `≤ 989 n + 168 M + 8` (`≤ 997 n + 168 M^{3/2}`) elementary gates and `⌈log₂ M⌉ + 1` ancillas.

## Main definitions

* `qwt1Circuit`: explicit deterministic `1QWT` circuit on `(n' + 1) + (m + 1) + 0` qubits.

## Main results

* `qwt1Circuit_simple`, `qwt1Circuit_length_le`, `qwt1Circuit_implements`: exact correctness and
  gate complexity of `qwt1Circuit`.
* `theorem_1QWT_general`, `theorem_1QWT_bounded`, `theorem_1QWT`: Theorem 1 of `arXiv:2309.09350`.
-/

public section

namespace Papers.arxiv_2309_09350

open Cslib.Quantum Matrix Finset

/-! ### Helper lemmas for OAA circuit evaluation -/

private theorem clogTwo_le_of_le_pow {M n : ℕ} (hM : M ≤ 2 ^ n) : clogTwo M ≤ n := by
  rw [clogTwo_eq]
  exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr hM

private theorem eval_flatten_replicate {N : ℕ} (B : Circuit N) (t : ℕ) (ψ : Qubits N) :
    Circuit.eval ((List.replicate t B).flatten) ψ = ((Circuit.eval B).toLinearMap ^ t) ψ := by
  induction t generalizing ψ with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ, List.flatten_cons, Circuit.eval_append, ih, pow_succ]
    rfl

private theorem simple_flatten_replicate {N : ℕ} {B : Circuit N} (hB : ∀ pg ∈ B, SimpleGate pg)
    (t : ℕ) : ∀ pg ∈ (List.replicate t B).flatten, SimpleGate pg := by
  intro pg hpg
  rw [List.mem_flatten] at hpg
  obtain ⟨L, hL, hpgL⟩ := hpg
  rw [List.mem_replicate] at hL
  exact hB pg (hL.2 ▸ hpgL)

private theorem length_flatten_replicate {N : ℕ} (B : Circuit N) (t : ℕ) :
    ((List.replicate t B).flatten).length = t * B.length := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul]
    omega

private theorem eval_place1_negIdGate_ket {N : ℕ} (h0 : 0 < N) (x : Fin N → Bool) :
    PlacedGate.eval (place1 0 h0 negIdGate) (ket x) = -(ket x) := by
  rw [eval_place1_ket h0 negIdGate x]
  simp only [negIdGate_apply]
  have htf : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) := fun h => by
    have := congrFun h 0; simp at this
  cases hx : x ⟨0, h0⟩
  · have hupd : Function.update x ⟨0, h0⟩ false = x := by
      funext j; by_cases hj : j = ⟨0, h0⟩ <;> simp [hj, hx]
    simp [hupd, htf]
  · have hupd : Function.update x ⟨0, h0⟩ true = x := by
      funext j; by_cases hj : j = ⟨0, h0⟩ <;> simp [hj, hx]
    simp [hupd, htf.symm]

private theorem qubits_eq_sum_ket {N : ℕ} (ψ : Qubits N) :
    ψ = ∑ x : Fin N → Bool, ψ.ofLp x • ket x := by
  ext y
  have haux : ∀ (s : Finset (Fin N → Bool)) (f : (Fin N → Bool) → Qubits N),
      (∑ x ∈ s, f x).ofLp y = ∑ x ∈ s, (f x).ofLp y := by
    intro s f
    classical
    refine Finset.induction_on s (by simp) fun a s ha ih => ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
  rw [haux Finset.univ _, Finset.sum_eq_single y]
  · simp [ket_apply]
  · intro x _ hx; simp [ket_apply, Ne.symm hx]
  · simp

private theorem eval_phase_circ {N : ℕ} (h0 : 0 < N) (t : ℕ) (ψ : Qubits N) :
    Circuit.eval (if t % 2 = 1 then [place1 0 h0 negIdGate] else []) ψ =
      ((-1 : ℂ) ^ t) • ψ := by
  have hneg : ∀ φ : Qubits N, PlacedGate.eval (place1 0 h0 negIdGate) φ = -φ := by
    intro φ
    conv_lhs => rw [qubits_eq_sum_ket φ]
    rw [map_sum]
    simp_rw [map_smul, eval_place1_negIdGate_ket h0, smul_neg, Finset.sum_neg_distrib]
    rw [← qubits_eq_sum_ket φ]
  rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
  · have hmod : (2 * k) % 2 ≠ 1 := by omega
    simp only [hmod, ↓reduceIte, Circuit.eval_nil]
    rw [pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_smul]
  · have hmod : (2 * k + 1) % 2 = 1 := by omega
    simp only [hmod, ↓reduceIte, Circuit.eval_cons, Circuit.eval_nil, hneg]
    rw [pow_succ, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_mul, neg_one_smul]

private theorem ancZeroProj_liftSys {n m : ℕ} (A : Gate n) (z : Qubits (n + m)) :
    let U : Gate (n + m) := ⟨liftSysMatrix m A.1, liftSysMatrix_mem_unitaryGroup m A.2⟩
    ancZeroProj n m (unitaryEquiv U z) = unitaryEquiv U (ancZeroProj n m z) := by
  intro U
  ext y
  simp only [ancZeroProj_apply, unitaryEquiv_apply, mulVec, dotProduct]
  by_cases hy : ancBits y = fun _ => false
  · simp only [hy, ↓reduceIte]
    refine Finset.sum_congr rfl fun x _ => ?_
    change liftSysMatrix m A.1 y x * z.ofLp x =
      liftSysMatrix m A.1 y x * (if ancBits x = fun _ => false then z.ofLp x else 0)
    rw [liftSysMatrix_apply]
    by_cases hx : ancBits x = fun _ => false
    · simp [hx]
    · have hne : ancBits y ≠ ancBits x := by rw [hy]; exact Ne.symm hx
      simp [hx, hne]
  · simp only [hy, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    change liftSysMatrix m A.1 y x * (if ancBits x = fun _ => false then z.ofLp x else 0) = 0
    rw [liftSysMatrix_apply]
    by_cases hx : ancBits x = fun _ => false
    · simp [hx, hy]
    · simp [hx]

/-! ### Explicit deterministic `1QWT` circuit (`qwt1Circuit`) and Theorem 1 -/

/-- Explicit deterministic single-level QWT circuit implementing `kernelMatrix w (n' + 1)` on
`n' + 1` system qubits with `m + 1` clean ancillas (`m = ⌈log₂(2K)⌉`) and `0` borrowed qubits,
using exclusively `SimpleGate`s (`1`-qubit gates, `CNOT`, `Toffoli`). -/
noncomputable def qwt1Circuit {K : ℕ} (w : WaveletFilter K) (n' : ℕ) :
    Circuit ((n' + 1) + (clogTwo (2 * K) + 1) + 0) :=
  let n := n' + 1
  let m := clogTwo (2 * K)
  let N := n + (m + 1) + 0
  let hMm : 2 * K ≤ 2 ^ m := le_pow_clogTwo (2 * K)
  let s := w.l1Norm⁻¹
  let t := oaaRounds s
  let φ := oaaReductionAngle s
  let ancEmb : Fin m ↪ Fin N := sliceEmb n m N (by omega)
  let ancParEmb : Fin (m + 1) ↪ Fin N := sliceEmb n (m + 1) N (by omega)
  let castEmb : Fin ((n + m) + 1 + 0) ↪ Fin N :=
    { toFun := fun i => ⟨i.val, by dsimp [N]; omega⟩
      inj' := fun a b h => Fin.ext (by simpa using congrArg Fin.val h) }
  let prepN := circuitMapWires ancEmb (prepCircuit w m hMm)
  let selN := circuitMapWires castEmb (Circuit.ofCodes ((n + m) + 1 + 0) (selectCodes n m))
  let unprepInvN := circuitMapWires ancEmb (simpleCircuitInv (unprepCircuit w m hMm))
  let rotParN : Circuit N := [place1 (n + m) (by dsimp [N]; omega) (rotationGate (-φ))]
  let Vcirc := prepN ++ selN ++ unprepInvN ++ rotParN
  let Rcirc := circuitMapWires ancParEmb (reflectNoAncCircuit (m + 1) (by omega))
  let Bcirc := Rcirc ++ simpleCircuitInv Vcirc ++ Rcirc ++ Vcirc
  let phaseCirc : Circuit N :=
    if t % 2 = 1 then [place1 0 (by dsimp [N, n]; omega) negIdGate] else []
  let Ucirc := Vcirc ++ (List.replicate t Bcirc).flatten ++ phaseCirc
  let ushiftCirc := Circuit.ofCodes N (ctrlUshiftAnyCodes K m n')
  Ucirc ++ ushiftCirc

theorem qwt1Circuit_simple {K : ℕ} (w : WaveletFilter K) (n' : ℕ)
    (hMn : 2 * K ≤ 2 ^ (n' + 1)) :
    ∀ pg ∈ qwt1Circuit w n', SimpleGate pg := by
  have hK := w.pos_index
  set n := n' + 1
  set m := clogTwo (2 * K)
  set N := n + (m + 1) + 0
  have hMm : 2 * K ≤ 2 ^ m := le_pow_clogTwo (2 * K)
  have hm1 : 1 ≤ m := clogTwo_pos (by omega)
  have hmn : m ≤ n := clogTwo_le_of_le_pow hMn
  have hsel_over : Circuit.IsOver CliffordToffoliGates
      (Circuit.ofCodes ((n + m) + 1 + 0) (selectCodes n m)) :=
    (selectCodes_implements (b := 0) hm1 hmn).1
  have hsel_simp := simple_of_isOver_cliffordToffoli hsel_over
  have hushift_simp := (ctrlUshiftAnyCodes_implements (K := K) (m := m) (n' := n')
    (by omega) hMm hMn).2.1
  let ancEmb : Fin m ↪ Fin N := sliceEmb n m N (by omega)
  let ancParEmb : Fin (m + 1) ↪ Fin N := sliceEmb n (m + 1) N (by omega)
  let castEmb : Fin ((n + m) + 1 + 0) ↪ Fin N :=
    { toFun := fun i => ⟨i.val, by dsimp [N]; omega⟩
      inj' := fun a b h => Fin.ext (by simpa using congrArg Fin.val h) }
  let prepN := circuitMapWires ancEmb (prepCircuit w m hMm)
  let selN := circuitMapWires castEmb (Circuit.ofCodes ((n + m) + 1 + 0) (selectCodes n m))
  let unprepInvN := circuitMapWires ancEmb (simpleCircuitInv (unprepCircuit w m hMm))
  let rotParN : Circuit N :=
    [place1 (n + m) (by dsimp [N]; omega) (rotationGate (-oaaReductionAngle w.l1Norm⁻¹))]
  let Vcirc := prepN ++ selN ++ unprepInvN ++ rotParN
  let Rcirc := circuitMapWires ancParEmb (reflectNoAncCircuit (m + 1) (by omega))
  let Bcirc := Rcirc ++ simpleCircuitInv Vcirc ++ Rcirc ++ Vcirc
  let phaseCirc : Circuit N :=
    if oaaRounds w.l1Norm⁻¹ % 2 = 1 then [place1 0 (by dsimp [N, n]; omega) negIdGate] else []
  let ushiftCirc := Circuit.ofCodes N (ctrlUshiftAnyCodes K m n')
  change ∀ pg ∈ (Vcirc ++ (List.replicate (oaaRounds w.l1Norm⁻¹) Bcirc).flatten ++ phaseCirc) ++
      ushiftCirc, SimpleGate pg
  have hV : ∀ pg ∈ Vcirc, SimpleGate pg := by
    intro pg hpg
    simp only [Vcirc, rotParN, List.mem_append, List.mem_singleton] at hpg
    rcases hpg with ((h | h) | h) | rfl
    · exact circuitMapWires_simple ancEmb (prepCircuit_simple w hMm) pg h
    · exact circuitMapWires_simple castEmb hsel_simp pg h
    · exact circuitMapWires_simple ancEmb (simple_simpleCircuitInv (unprepCircuit_simple w hMm))
        pg h
    · exact simple_place1 _ _ _
  have hR : ∀ pg ∈ Rcirc, SimpleGate pg :=
    circuitMapWires_simple ancParEmb (reflectNoAncCircuit_simple (m + 1) (by omega))
  have hB : ∀ pg ∈ Bcirc, SimpleGate pg := by
    intro pg hpg
    simp only [Bcirc, List.mem_append] at hpg
    rcases hpg with ((h | h) | h) | h
    · exact hR pg h
    · exact simple_simpleCircuitInv hV pg h
    · exact hR pg h
    · exact hV pg h
  intro pg hpg
  simp only [List.mem_append] at hpg
  rcases hpg with ((h | h) | h) | h
  · exact hV pg h
  · exact simple_flatten_replicate hB _ pg h
  · dsimp only [phaseCirc] at h
    split_ifs at h
    · simp only [List.mem_singleton] at h; subst h; exact simple_place1 _ _ _
    · cases h
  · exact hushift_simp pg h

theorem qwt1Circuit_length_le {K : ℕ} (w : WaveletFilter K) (n' : ℕ)
    (hMn : 2 * K ≤ 2 ^ (n' + 1)) :
    let n := n' + 1
    let M := 2 * K
    let t := oaaRounds w.l1Norm⁻¹
    (qwt1Circuit w n').length ≤ (2 * t + 1) * (125 * n + 24 * M + 1) + 114 * n + 1 := by
  intro n M t
  have hK := w.pos_index
  have hMm : M ≤ 2 ^ clogTwo M := le_pow_clogTwo M
  have hm1 : 1 ≤ clogTwo M := clogTwo_pos (by omega)
  have hmn : clogTwo M ≤ n := clogTwo_le_of_le_pow hMn
  have hpow_lt : 2 ^ clogTwo M < 2 * M := pow_clogTwo_lt_two_mul (by omega)
  have hprep_len : (prepCircuit w (clogTwo M) hMm).length ≤ 3 * 2 ^ clogTwo M :=
    prepCircuit_length_le w hMm
  have hunprep_len : (unprepCircuit w (clogTwo M) hMm).length ≤ 3 * 2 ^ clogTwo M :=
    unprepCircuit_length_le w hMm
  have hsel_len : (Circuit.ofCodes ((n + clogTwo M) + 1 + 0) (selectCodes n (clogTwo M))).length ≤
      125 * n := (selectCodes_implements (b := 0) hm1 hmn).2.2.1
  have href_len : (reflectNoAncCircuit (clogTwo M + 1) (by omega)).length ≤
      3 * 2 ^ (clogTwo M + 1) := reflectNoAncCircuit_length_le _ (by omega)
  have hpow_succ : 2 ^ (clogTwo M + 1) = 2 * 2 ^ clogTwo M := pow_succ' 2 (clogTwo M)
  have hushift_len : (Circuit.ofCodes (n + (clogTwo M + 1) + 0)
      (ctrlUshiftAnyCodes K (clogTwo M) n')).length ≤ 114 * n :=
    (ctrlUshiftAnyCodes_implements (K := K) (m := clogTwo M) (n' := n')
      (by omega) hMm hMn).2.2.1
  unfold qwt1Circuit
  dsimp only
  simp only [List.length_append, List.length_singleton, circuitMapWires_length,
    simpleCircuitInv_length, length_flatten_replicate]
  have hph : (if t % 2 = 1 then [place1 (N := n + (clogTwo M + 1) + 0) 0 (by omega) negIdGate]
      else []).length ≤ 1 := by
    split_ifs <;> simp
  have hV_le : (prepCircuit w (clogTwo M) hMm).length +
      (Circuit.ofCodes ((n + clogTwo M) + 1 + 0) (selectCodes n (clogTwo M))).length +
      (unprepCircuit w (clogTwo M) hMm).length + 1 ≤ 125 * n + 12 * M + 1 := by omega
  have hR_le : (reflectNoAncCircuit (clogTwo M + 1) (by omega)).length ≤ 12 * M := by omega
  nlinarith

/-- Exact correctness of `qwt1Circuit`: implements `kernelMatrix w (n' + 1)` with `⌈log₂(2K)⌉ + 1`
clean ancillas and `0` borrowed qubits. -/
theorem qwt1Circuit_implements {K : ℕ} (w : WaveletFilter K) (n' : ℕ)
    (hMn : 2 * K ≤ 2 ^ (n' + 1)) :
    ImplementsWithAncillaBorrowed (n' + 1) (clogTwo (2 * K) + 1) 0
      (gateOfUnitary (kernelMatrix w (n' + 1))
        (kernelMatrix_mem_unitaryGroup w (by omega) hMn))
      (qwt1Circuit w n') := by
  have hK := w.pos_index
  set n := n' + 1
  set m := clogTwo (2 * K)
  set N := n + (m + 1) + 0
  have hn : 1 ≤ n := by omega
  have hMm : 2 * K ≤ 2 ^ m := le_pow_clogTwo (2 * K)
  have hm1 : 1 ≤ m := clogTwo_pos (by omega)
  have hmn : m ≤ n := clogTwo_le_of_le_pow hMn
  set s := w.l1Norm⁻¹
  set t := oaaRounds s
  set φ := oaaReductionAngle s
  have hs0 : 0 < s := inv_pos.mpr w.l1Norm_pos
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (le_of_lt w.one_lt_l1Norm)
  let ancEmb : Fin m ↪ Fin N := sliceEmb n m N (by omega)
  let ancParEmb : Fin (m + 1) ↪ Fin N := sliceEmb n (m + 1) N (by omega)
  let castEmb : Fin ((n + m) + 1 + 0) ↪ Fin N :=
    { toFun := fun i => ⟨i.val, by dsimp [N]; omega⟩
      inj' := fun a b h => Fin.ext (by simpa using congrArg Fin.val h) }
  let prepN := circuitMapWires ancEmb (prepCircuit w m hMm)
  let selN := circuitMapWires castEmb (Circuit.ofCodes ((n + m) + 1 + 0) (selectCodes n m))
  let unprepInvN := circuitMapWires ancEmb (simpleCircuitInv (unprepCircuit w m hMm))
  let rotParN : Circuit N := [place1 (n + m) (by dsimp [N]; omega) (rotationGate (-φ))]
  let Vcirc := prepN ++ selN ++ unprepInvN ++ rotParN
  let Rcirc := circuitMapWires ancParEmb (reflectNoAncCircuit (m + 1) (by omega))
  let Bcirc := Rcirc ++ simpleCircuitInv Vcirc ++ Rcirc ++ Vcirc
  let phaseCirc : Circuit N :=
    if t % 2 = 1 then [place1 0 (by dsimp [N, n]; omega) negIdGate] else []
  let Ucirc := Vcirc ++ (List.replicate t Bcirc).flatten ++ phaseCirc
  let ushiftCirc := Circuit.ofCodes N (ctrlUshiftAnyCodes K m n')
  have hdef : qwt1Circuit w n' = Ucirc ++ ushiftCirc := rfl
  rw [hdef]
  have hgate_eq :
      gateOfUnitary (kernelMatrix w (n' + 1)) (kernelMatrix_mem_unitaryGroup w hn hMn) =
        gateOfUnitary (ctrlOneBlock n' (ushiftMatrix K n'))
          (ctrlOneBlock_mem_unitaryGroup (ushiftMatrix_mem_unitaryGroup K n')) *
        gateOfUnitary (modifiedKernelMatrix w (n' + 1))
          (modifiedKernelMatrix_mem_unitaryGroup w hn hMn) := by
    apply Subtype.ext
    rw [gateOfUnitary_coe, Submonoid.coe_mul, gateOfUnitary_coe, gateOfUnitary_coe,
      ← ofFinMatrix_mul, ← kernelMatrix_eq_ctrlOne_ushift_mul_modified w n']
  rw [hgate_eq]
  refine implements_append ?_ (ctrlUshiftAnyCodes_implements (K := K) (m := m) (n' := n')
    (by omega) hMm hMn).2.2.2
  -- Prove `Ucirc` implements `modifiedKernelMatrix w n` via `oaa_exact_unitary`.
  let UmodGate : Gate n :=
    gateOfUnitary (modifiedKernelMatrix w n) (modifiedKernelMatrix_mem_unitaryGroup w hn hMn)
  let U_lift_gate : Gate (n + (m + 1)) :=
    ⟨liftSysMatrix (m + 1) UmodGate.1, liftSysMatrix_mem_unitaryGroup (m + 1) UmodGate.2⟩
  let U_op : Qubits (n + (m + 1)) ≃ₗᵢ[ℂ] Qubits (n + (m + 1)) := unitaryEquiv U_lift_gate
  let V_op : Qubits (n + (m + 1)) ≃ₗᵢ[ℂ] Qubits (n + (m + 1)) := Circuit.eval Vcirc
  let P_op : Qubits (n + (m + 1)) →ₗ[ℂ] Qubits (n + (m + 1)) := ancZeroProj n (m + 1)
  let R_lin : Qubits (n + (m + 1)) →ₗ[ℂ] Qubits (n + (m + 1)) := (2 : ℂ) • P_op - LinearMap.id
  have hR_eq : ∀ ψ : Qubits (n + (m + 1)), Circuit.eval Rcirc ψ = R_lin ψ := by
    have hket : ∀ z : Fin (n + (m + 1)) → Bool, Circuit.eval Rcirc (ket z) = R_lin (ket z) := by
      intro z
      rw [show Rcirc = circuitMapWires ancParEmb (reflectNoAncCircuit (m + 1) (by omega)) from rfl,
        eval_circuitMapWires_ket]
      have hmat : ∀ y a : Fin (m + 1) → Bool,
          (Circuit.matrix (reflectNoAncCircuit (m + 1) (by omega)) :
            Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) ℂ) y a =
            if y = a then (if bitsToNat a = 0 then (1 : ℂ) else -1) else 0 := fun y a => by
        have hev := congrFun (congrArg WithLp.ofLp (eval_reflectNoAncCircuit_ket (by omega) a)) y
        rw [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single a] at hev
        · simp only [ket_apply, ↓reduceIte, mul_one, PiLp.smul_apply, smul_eq_mul] at hev
          rw [hev]
          split_ifs <;> ring
        · intro b _ hb; simp [ket_apply, hb]
        · simp
      simp_rw [hmat]
      rw [Finset.sum_eq_single (z ∘ ancParEmb)]
      · simp only [↓reduceIte]
        have hback :
            (splitEquiv ancParEmb).symm (z ∘ ancParEmb, (splitEquiv ancParEmb z).2) = z := by
          rw [← splitEquiv_apply_fst ancParEmb z]
          exact (splitEquiv ancParEmb).symm_apply_apply z
        have hcomp : z ∘ ancParEmb = ancBits z := funext fun i => by
          dsimp only [Function.comp_apply, ancParEmb]
          rw [sliceEmb_apply]
          exact (ancBits_apply z i).symm
        rw [hback, hcomp]
        ext w'
        simp only [PiLp.smul_apply, smul_eq_mul, R_lin, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_apply, PiLp.sub_apply, P_op, ancZeroProj_apply, ket_apply]
        by_cases hwz : w' = z
        · subst hwz
          have hiff : bitsToNat (ancBits (n := n) (m := m + 1) w') = 0 ↔
              ancBits (n := n) (m := m + 1) w' = fun _ => false :=
            bitsToNat_eq_zero_iff _
          simp only [↓reduceIte, mul_one]
          split_ifs with h1 h2 h3
          · norm_num
          · exact absurd (hiff.mp h1) h2
          · exact absurd (hiff.mpr h3) h1
          · norm_num
        · simp [hwz]
      · intro y _ hy; simp [hy]
      · simp
    intro ψ
    conv_lhs => rw [qubits_eq_sum_ket ψ]
    conv_rhs => rw [qubits_eq_sum_ket ψ]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul, map_smul, hket z]
  -- Helper: matrix entries of `prepCircuit` and `unprepCircuit`.
  let Vp_gate : Gate m := Circuit.matrix (prepCircuit w m hMm)
  let Vu_gate : Gate m := Circuit.matrix (unprepCircuit w m hMm)
  let Vp_lift : Gate (n + m) :=
    ⟨liftAncMatrix n Vp_gate.1, liftAncMatrix_mem_unitaryGroup n Vp_gate.2⟩
  let Vu_lift : Gate (n + m) :=
    ⟨liftAncMatrix n Vu_gate.1, liftAncMatrix_mem_unitaryGroup n Vu_gate.2⟩
  have hVp_prep : unitaryEquiv Vp_gate (ket (fun _ => false)) = prepState w m :=
    prepCircuit_eval w hMm
  have hVu_unprep : unitaryEquiv Vu_gate (ket (fun _ => false)) = unprepState w m :=
    unprepCircuit_eval w hMm
  -- Action of `prepN ++ selN ++ unprepInvN` on `|x, 0^m, 0⟩`.
  let joinNM1 : (Fin (n + m) → Bool) → Bool → (Fin (n + (m + 1)) → Bool) :=
    fun u b p => if hp : p.val < n + m then u ⟨p.val, hp⟩ else b
  have hprep_action : ∀ x : Fin n → Bool,
      Circuit.eval prepN (ket (joinNM1 (combine2 x (fun _ => false)) false)) =
        ∑ a : Fin m → Bool,
          (prepState w m).ofLp a • ket (joinNM1 (combine2 x a) false) := fun x => by
    rw [show prepN = circuitMapWires ancEmb (prepCircuit w m hMm) from rfl,
      eval_circuitMapWires_ket]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hcomp : joinNM1 (combine2 x (fun _ => false)) false ∘ ancEmb = fun _ => false := by
      funext i
      dsimp only [Function.comp_apply, joinNM1, ancEmb]
      rw [sliceEmb_apply]
      have hlt : n + i.val < n + m := by omega
      simp only [hlt, ↓reduceDIte]
      have := ancBits_apply (combine2 x (fun _ : Fin m => false)) i
      rw [ancBits_combine2] at this
      exact this.symm
    have hcol : (Circuit.matrix (prepCircuit w m hMm) :
        Matrix (Fin m → Bool) (Fin m → Bool) ℂ) a (fun _ => false) = (prepState w m).ofLp a := by
      have := congrFun (congrArg WithLp.ofLp hVp_prep) a
      simpa [Vp_gate, unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using this
    have hvec : (splitEquiv ancEmb).symm
        (a, (splitEquiv ancEmb (joinNM1 (combine2 x (fun _ => false)) false)).2) =
        joinNM1 (combine2 x a) false := by
      funext p
      by_cases hex : ∃ i : Fin m, ancEmb i = p
      · obtain ⟨i, rfl⟩ := hex
        rw [splitEquiv_symm_apply_wire]
        dsimp only [joinNM1, ancEmb]
        rw [sliceEmb_apply]
        have hlt : n + i.val < n + m := by omega
        simp only [hlt, ↓reduceDIte]
        have := ancBits_apply (combine2 x a) i
        rw [ancBits_combine2] at this
        exact this
      · rw [splitEquiv_symm_apply_of_not _ _ _ p hex, splitEquiv_apply_snd]
        dsimp only [joinNM1]
        by_cases hp : p.val < n + m
        · simp only [hp, ↓reduceDIte]
          have hpn : p.val < n := by
            by_contra hge
            apply hex
            refine ⟨⟨p.val - n, by omega⟩, Fin.ext ?_⟩
            dsimp only [ancEmb]; rw [sliceEmb_apply]; dsimp; omega
          rw [← sysBits_apply (combine2 x _) ⟨p.val, hpn⟩, sysBits_combine2,
            ← sysBits_apply (combine2 x a) ⟨p.val, hpn⟩, sysBits_combine2]
        · simp [hp]
    rw [hcomp, hcol, hvec]
  have hsel_action : ∀ u : Fin (n + m) → Bool,
      Circuit.eval selN (ket (joinNM1 u false)) =
        ∑ u' : Fin (n + m) → Bool,
          (selectGate m hn).1 u' u • ket (joinNM1 u' false) := fun u => by
    have hsel_imp := (selectCodes_implements (b := 0) hm1 hmn).2.2.2
    rw [implementsWithAncillaBorrowed_iff] at hsel_imp
    have hsel_u := hsel_imp u (fun _ : Fin 0 => false)
    rw [show selN = circuitMapWires castEmb (Circuit.ofCodes ((n + m) + 1 + 0) (selectCodes n m))
      from rfl, eval_circuitMapWires_ket]
    have hcomp : joinNM1 u false ∘ castEmb =
        combineRegs u (fun _ : Fin 1 => false) (fun _ : Fin 0 => false) := by
      funext p
      change (if hp : p.val < n + m then u ⟨p.val, hp⟩ else false) =
        combineRegs u (fun _ : Fin 1 => false) (fun _ : Fin 0 => false) p
      by_cases hp : p.val < n + m
      · simp only [hp, ↓reduceDIte]
        exact (combineRegs_sys u (fun _ : Fin 1 => false) (fun _ : Fin 0 => false)
          ⟨p.val, hp⟩).symm
      · simp only [hp, ↓reduceDIte]
        have hp_eq : p = ⟨(n + m) + (⟨0, by omega⟩ : Fin 1).val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hp_eq, combineRegs_anc]
    rw [hcomp]
    have hmat_entry : ∀ y : Fin ((n + m) + 1 + 0) → Bool,
        (Circuit.matrix (Circuit.ofCodes ((n + m) + 1 + 0) (selectCodes n m))).1 y
          (combineRegs u (fun _ : Fin 1 => false) (fun _ : Fin 0 => false)) =
        if y ⟨n + m, by omega⟩ = false then
          (selectGate m hn).1 (fun i : Fin (n + m) => y ⟨i.val, by omega⟩) u
        else 0 := fun y => by
      have hev := congrFun (congrArg WithLp.ofLp hsel_u) y
      have hL : (Circuit.eval (Circuit.ofCodes ((n + m) + 1 + 0) (selectCodes n m))
          (ket (combineRegs u (fun _ : Fin 1 => false) (fun _ : Fin 0 => false)))).ofLp y =
          (Circuit.matrix (Circuit.ofCodes ((n + m) + 1 + 0) (selectCodes n m))).1 y
            (combineRegs u (fun _ : Fin 1 => false) (fun _ : Fin 0 => false)) := by
        rw [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single
          (combineRegs u (fun _ : Fin 1 => false) (fun _ : Fin 0 => false))]
        · simp [ket_apply]
        · intro b _ hb; simp [ket_apply, hb]
        · simp
      rw [hL] at hev; rw [hev]
      have haux : ∀ (s : Finset (Fin (n + m) → Bool)) (f : (Fin (n + m) → Bool) → Qubits _),
          (∑ z ∈ s, f z).ofLp y = ∑ z ∈ s, (f z).ofLp y := by
        intro s f; classical
        refine Finset.induction_on s (by simp) fun a s ha ih => ?_
        rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
      rw [haux Finset.univ _]
      by_cases hyb : y ⟨n + m, by omega⟩ = false
      · simp only [hyb, ↓reduceIte]
        rw [Finset.sum_eq_single (fun i : Fin (n + m) => y ⟨i.val, by omega⟩)]
        · have hy_eq : combineRegs (fun i : Fin (n + m) => y ⟨i.val, by omega⟩)
              (fun _ : Fin 1 => false) (fun _ : Fin 0 => false) = y := by
            funext q
            by_cases hq : q.val < n + m
            · exact combineRegs_sys _ _ _ ⟨q.val, hq⟩
            · have hq_eq : q = ⟨n + m, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hq_eq, hyb]
              exact combineRegs_anc _ (fun _ : Fin 1 => false) _ ⟨0, by omega⟩
          simp [hy_eq, ket_apply]
        · intro z _ hz
          have hne : y ≠ combineRegs z (fun _ : Fin 1 => false) (fun _ : Fin 0 => false) := by
            intro heq; apply hz; funext i
            rw [heq]; exact (combineRegs_sys z _ _ i).symm
          simp [ket_apply, hne]
        · simp
      · simp only [hyb]
        refine Finset.sum_eq_zero fun z _ => ?_
        have hne : y ≠ combineRegs z (fun _ : Fin 1 => false) (fun _ : Fin 0 => false) := by
          intro heq; apply hyb; rw [heq]
          exact combineRegs_anc z (fun _ : Fin 1 => false) _ ⟨0, by omega⟩
        simp [ket_apply, hne]
    simp_rw [hmat_entry]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y : Fin ((n + m) + 1 + 0) → Bool => y ⟨n + m, by omega⟩ = false)]
    have hzero : (∑ y ∈ Finset.univ.filter
        (fun y : Fin ((n + m) + 1 + 0) → Bool => ¬ y ⟨n + m, by omega⟩ = false),
        (if y ⟨n + m, by omega⟩ = false then
          (selectGate m hn).1 (fun i : Fin (n + m) => y ⟨i.val, by omega⟩) u else 0) •
          ket ((splitEquiv castEmb).symm
            (y, (splitEquiv castEmb (joinNM1 u false)).2))) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp [hy]
    rw [hzero, add_zero]
    refine Finset.sum_nbij (fun y => fun i : Fin (n + m) => y ⟨i.val, by omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb hab => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        funext q
        by_cases hq : q.val < n + m
        · exact congrFun hab ⟨q.val, hq⟩
        · have hq_eq : q = ⟨n + m, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hq_eq, ha, hb])
      (fun u' _ => by
        refine ⟨combineRegs u' (fun _ : Fin 1 => false) (fun _ : Fin 0 => false), ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact combineRegs_anc u' (fun _ : Fin 1 => false) _ ⟨0, by omega⟩
        · funext i; exact combineRegs_sys u' _ _ i)
      (fun y hy => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp only [hy, ↓reduceIte]
        congr 2
        funext p
        have hp_eq : p = castEmb ⟨p.val, by dsimp [N] at p; omega⟩ := Fin.ext rfl
        conv_lhs => rw [hp_eq]
        rw [splitEquiv_symm_apply_wire]
        dsimp only [joinNM1]
        by_cases hp : p.val < n + m
        · simp [hp]
        · have hpeq : (⟨p.val, by have := p.isLt; dsimp [N] at this; omega⟩ :
              Fin ((n + m) + 1 + 0)) = ⟨n + m, by omega⟩ :=
            Fin.ext (by have := p.isLt; dsimp [N] at this ⊢; omega)
          simp [hp, hpeq, hy])
  have hunprep_action : ∀ u : Fin (n + m) → Bool,
      Circuit.eval unprepInvN (ket (joinNM1 u false)) =
        ∑ a' : Fin m → Bool,
          (Vu_gate⁻¹).1 a' (ancBits u) •
            ket (joinNM1 (combine2 (sysBits u) a') false) := fun u => by
    rw [show unprepInvN =
        circuitMapWires ancEmb (simpleCircuitInv (unprepCircuit w m hMm)) from rfl,
      eval_circuitMapWires_ket]
    refine Finset.sum_congr rfl fun a' _ => ?_
    have hcomp : joinNM1 u false ∘ ancEmb = ancBits u := by
      funext i
      dsimp only [Function.comp_apply, joinNM1, ancEmb]
      rw [sliceEmb_apply]
      have hlt : n + i.val < n + m := by omega
      simp only [hlt, ↓reduceDIte]
      exact (ancBits_apply u i).symm
    have hvec : (splitEquiv ancEmb).symm (a', (splitEquiv ancEmb (joinNM1 u false)).2) =
        joinNM1 (combine2 (sysBits u) a') false := by
      funext p
      by_cases hex : ∃ i : Fin m, ancEmb i = p
      · obtain ⟨i, rfl⟩ := hex
        rw [splitEquiv_symm_apply_wire]
        dsimp only [joinNM1, ancEmb]
        rw [sliceEmb_apply]
        have hlt : n + i.val < n + m := by omega
        simp only [hlt, ↓reduceDIte]
        have := ancBits_apply (combine2 (sysBits u) a') i
        rw [ancBits_combine2] at this
        exact this
      · rw [splitEquiv_symm_apply_of_not _ _ _ p hex, splitEquiv_apply_snd]
        dsimp only [joinNM1]
        by_cases hp : p.val < n + m
        · simp only [hp, ↓reduceDIte]
          have hpn : p.val < n := by
            by_contra hge; apply hex
            refine ⟨⟨p.val - n, by omega⟩, Fin.ext ?_⟩
            dsimp only [ancEmb]; rw [sliceEmb_apply]; dsimp; omega
          rw [← sysBits_apply (combine2 (sysBits u) a') ⟨p.val, hpn⟩, sysBits_combine2,
            sysBits_apply]
        · simp [hp]
    rw [simpleCircuitInv_matrix, hcomp, hvec]
  -- Combine `prepN ++ selN ++ unprepInvN` and compare with `Vu_lift⁻¹ * selectGate * Vp_lift`.
  have hLCU_vec : ∀ x : Fin n → Bool,
      Circuit.eval (prepN ++ selN ++ unprepInvN)
          (ket (joinNM1 (combine2 x (fun _ => false)) false)) =
        ∑ w' : Fin (n + m) → Bool,
          (unitaryEquiv (Vu_lift⁻¹ * selectGate m hn * Vp_lift)
            (tensorQubits (ket x) (ket (fun _ => false)))).ofLp w' •
            ket (joinNM1 w' false) := fun x => by
    rw [Circuit.eval_append, Circuit.eval_append, hprep_action x, map_sum]
    simp_rw [map_smul, hsel_action]
    rw [map_sum]
    simp_rw [map_smul, map_sum, map_smul, hunprep_action]
    have hcoeff_match : ∀ w' : Fin (n + m) → Bool,
        (unitaryEquiv (Vu_lift⁻¹ * selectGate m hn * Vp_lift)
          (tensorQubits (ket x) (ket (fun _ => false)))).ofLp w' =
        ∑ a : Fin m → Bool, (prepState w m).ofLp a *
          ∑ u' : Fin (n + m) → Bool,
            if sysBits u' = sysBits w' then
              (selectGate m hn).1 u' (combine2 x a) *
                (Vu_gate⁻¹).1 (ancBits w') (ancBits u')
            else 0 := fun w' => by
      rw [unitaryEquiv_mul, unitaryEquiv_mul, unitaryEquiv_apply, mulVec, dotProduct]
      have hVp_x : unitaryEquiv Vp_lift (tensorQubits (ket x) (ket (fun _ => false))) =
          tensorQubits (ket x) (prepState w m) := by
        ext q
        rw [unitaryEquiv_apply, mulVec, dotProduct, tensorQubits_apply, ket_apply]
        rw [Finset.sum_eq_single (combine2 x (fun _ => false))]
        · change liftAncMatrix n Vp_gate.1 q (combine2 x (fun _ => false)) * _ = _
          rw [liftAncMatrix_apply]
          simp only [sysBits_combine2, ancBits_combine2, tensorQubits_apply, ket_apply, ↓reduceIte,
            mul_one]
          by_cases hs : sysBits q = x
          · simp only [hs, ↓reduceIte, one_mul]
            have := congrFun (congrArg WithLp.ofLp hVp_prep) (ancBits q)
            simpa [unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using this
          · simp [hs]
        · intro b _ hb
          have h0 : (tensorQubits (ket x) (ket (fun _ : Fin m => false))).ofLp b = 0 := by
            rw [tensorQubits_apply, ket_apply, ket_apply]
            by_cases hs : sysBits b = x
            · have ha : ancBits b ≠ fun _ => false := fun ha =>
                hb (by rw [← combine2_sysBits_ancBits b, hs, ha])
              simp [ha]
            · simp [hs]
          rw [h0, mul_zero]
        · simp
      rw [hVp_x]
      have hsel_q : ∀ u' : Fin (n + m) → Bool,
          (unitaryEquiv (selectGate m hn) (tensorQubits (ket x) (prepState w m))).ofLp u' =
            ∑ a : Fin m → Bool,
              (selectGate m hn).1 u' (combine2 x a) * (prepState w m).ofLp a := by
        intro u'
        rw [unitaryEquiv_apply, mulVec, dotProduct]
        let e2 : (Fin (n + m) → Bool) ≃ (Fin n → Bool) × (Fin m → Bool) :=
          { toFun := fun z => (sysBits z, ancBits z)
            invFun := fun p => combine2 p.1 p.2
            left_inv := combine2_sysBits_ancBits
            right_inv := fun p => Prod.ext (sysBits_combine2 _ _) (ancBits_combine2 _ _) }
        rw [← Fintype.sum_equiv e2.symm
          (fun p : (Fin n → Bool) × (Fin m → Bool) =>
            (selectGate m hn).1 u' (combine2 p.1 p.2) *
              (tensorQubits (ket x) (prepState w m)).ofLp (combine2 p.1 p.2))
          (fun q => (selectGate m hn).1 u' q *
            (tensorQubits (ket x) (prepState w m)).ofLp q)
          (fun _ => rfl), Fintype.sum_prod_type]
        rw [Finset.sum_eq_single x]
        · refine Finset.sum_congr rfl fun a _ => ?_
          simp [tensorQubits_apply, ket_apply]
        · intro s _ hs
          refine Finset.sum_eq_zero fun a _ => ?_
          simp [tensorQubits_apply, ket_apply, hs]
        · simp
      have hVu_inv_entry : ∀ u' : Fin (n + m) → Bool,
          (Vu_lift⁻¹).1 w' u' =
            if sysBits u' = sysBits w' then
              (Vu_gate⁻¹).1 (ancBits w') (ancBits u')
            else 0 := fun u' => by
        change (liftAncMatrix n Vu_gate.1)ᴴ w' u' = _
        rw [conjTranspose_apply, liftAncMatrix_apply]
        split_ifs with h
        · rfl
        · simp
      simp_rw [hVu_inv_entry, hsel_q, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun u' _ => ?_
      split_ifs <;> ring
    ext z
    have hsum_lp : ∀ {ι : Type} {k : ℕ} (z' : Fin k → Bool) (s : Finset ι) (f : ι → Qubits k),
        (∑ i ∈ s, f i).ofLp z' = ∑ i ∈ s, (f i).ofLp z' := by
      intro ι k z' s f; classical
      refine Finset.induction_on s (by simp) fun a s ha ih => ?_
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
    refine (hsum_lp (ι := Fin m → Bool) (k := n + (m + 1)) z Finset.univ _).trans ?_
    symm
    refine (hsum_lp (ι := Fin (n + m) → Bool) (k := n + (m + 1)) z Finset.univ _).trans ?_
    symm
    have hL_eval : (∑ a : Fin m → Bool,
          ((prepState w m).ofLp a • ∑ u' : Fin (n + m) → Bool,
            (selectGate m hn).1 u' (combine2 x a) • ∑ a' : Fin m → Bool,
              (Vu_gate⁻¹).1 a' (ancBits u') •
                ket (joinNM1 (combine2 (sysBits u') a') false)).ofLp z) =
        ∑ a : Fin m → Bool, (prepState w m).ofLp a *
          ∑ u' : Fin (n + m) → Bool, (selectGate m hn).1 u' (combine2 x a) *
            ∑ a' : Fin m → Bool, (Vu_gate⁻¹).1 a' (ancBits u') *
              (if z = joinNM1 (combine2 (sysBits u') a') false then 1 else 0) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [PiLp.smul_apply, smul_eq_mul]
      congr 1
      refine (hsum_lp (ι := Fin (n + m) → Bool) (k := n + (m + 1)) z Finset.univ _).trans ?_
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [PiLp.smul_apply, smul_eq_mul]
      congr 1
      refine (hsum_lp (ι := Fin m → Bool) (k := n + (m + 1)) z Finset.univ _).trans ?_
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [PiLp.smul_apply, smul_eq_mul, ket_apply]
    have hR_eval : (∑ w' : Fin (n + m) → Bool,
          ((unitaryEquiv (Vu_lift⁻¹ * selectGate m hn * Vp_lift)
            (tensorQubits (ket x) (ket (fun _ => false)))).ofLp w' •
              ket (joinNM1 w' false)).ofLp z) =
        ∑ w' : Fin (n + m) → Bool,
          (unitaryEquiv (Vu_lift⁻¹ * selectGate m hn * Vp_lift)
            (tensorQubits (ket x) (ket (fun _ => false)))).ofLp w' *
            (if z = joinNM1 w' false then 1 else 0) :=
      Finset.sum_congr rfl fun w' _ => by rw [PiLp.smul_apply, smul_eq_mul, ket_apply]
    rw [hL_eval, hR_eval]
    by_cases hzb : z ⟨n + m, by omega⟩ = false
    · let w' : Fin (n + m) → Bool := fun i => z ⟨i.val, by omega⟩
      have hz_eq : z = joinNM1 w' false := by
        funext p
        by_cases hp : p.val < n + m
        · simp [joinNM1, hp, w']
        · have hp_eq : p = ⟨n + m, by omega⟩ :=
            Fin.ext (by have := p.isLt; dsimp [N] at this ⊢; omega)
          simp [joinNM1, hp_eq, hzb]
      rw [Finset.sum_eq_single w']
      · simp only [hz_eq, ↓reduceIte, mul_one, hcoeff_match w']
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun u' _ => ?_
        by_cases hs : sysBits u' = sysBits w'
        · simp only [hs, ↓reduceIte]
          congr 1
          rw [Finset.sum_eq_single (ancBits w')]
          · rw [combine2_sysBits_ancBits]
            simp
          · intro a' _ ha'
            have hne : joinNM1 w' false ≠ joinNM1 (combine2 (sysBits w') a') false := by
              intro heq; apply ha'
              have h1 : w' = combine2 (sysBits w') a' := funext fun i => by
                have := congrFun heq ⟨i.val, by omega⟩
                simpa [joinNM1, i.isLt] using this
              have := congrArg ancBits h1
              simpa [ancBits_combine2] using this.symm
            simp [hne]
          · simp
        · simp only [hs, ↓reduceIte]
          have hsum0 : (∑ a' : Fin m → Bool, (Vu_gate⁻¹).1 a' (ancBits u') *
              if joinNM1 w' false = joinNM1 (combine2 (sysBits u') a') false
              then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun a' _ => ?_
            have hne : joinNM1 w' false ≠ joinNM1 (combine2 (sysBits u') a') false := by
              intro heq; apply hs
              have h1 : w' = combine2 (sysBits u') a' := funext fun i => by
                have := congrFun heq ⟨i.val, by omega⟩
                simpa [joinNM1, i.isLt] using this
              have := congrArg sysBits h1
              simpa [sysBits_combine2] using this.symm
            simp [hne]
          rw [hsum0, mul_zero]
      · intro v _ hv
        have hne : z ≠ joinNM1 v false := by
          intro heq; apply hv; funext i
          have := congrFun heq ⟨i.val, by omega⟩
          simpa [joinNM1, i.isLt, w'] using this.symm
        simp [hne]
      · simp
    · have hne_all : ∀ v : Fin (n + m) → Bool, z ≠ joinNM1 v false := fun v heq => by
        apply hzb; rw [heq]; simp [joinNM1]
      simp [hne_all]
  -- Check the exact OAA projection identity `P (V ψ) = (sin (π / (2 (2t + 1)))) • U ψ`.
  have hPV_ket : ∀ x : Fin n → Bool,
      P_op (V_op (ket (combine2 x (fun _ => false)))) =
        (Real.sin (Real.pi / (2 * (2 * (t : ℝ) + 1))) : ℂ) •
          U_op (ket (combine2 x (fun _ => false))) := fun x => by
    have hjoin0 : combine2 x (fun _ : Fin (m + 1) => false) =
        joinNM1 (combine2 x (fun _ : Fin m => false)) false := by
      funext p
      by_cases hp : p.val < n + m
      · dsimp only [joinNM1]; simp only [hp, ↓reduceDIte]
        by_cases h1 : p.val < n
        · rw [← sysBits_apply (combine2 x _) ⟨p.val, h1⟩, sysBits_combine2,
            ← sysBits_apply (combine2 x _) ⟨p.val, h1⟩, sysBits_combine2]
        · have h1' : p.val - n < m := by omega
          have hL : combine2 x (fun _ : Fin (m + 1) => false) p = false := by
            have hp1 : p = ⟨n + (⟨p.val - n, by omega⟩ : Fin (m + 1)).val, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hp1, ← ancBits_apply (combine2 x _), ancBits_combine2]
          have hR : combine2 x (fun _ : Fin m => false) ⟨p.val, hp⟩ = false := by
            have hp2 : (⟨p.val, hp⟩ : Fin (n + m)) =
                ⟨n + (⟨p.val - n, h1'⟩ : Fin m).val, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hp2, ← ancBits_apply (combine2 x _), ancBits_combine2]
          rw [hL, hR]
      · dsimp only [joinNM1]; simp only [hp, ↓reduceDIte]
        have hp1 : p = ⟨n + (⟨m, by omega⟩ : Fin (m + 1)).val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hp1, ← ancBits_apply (combine2 x _), ancBits_combine2]
    change P_op (Circuit.eval ((prepN ++ selN ++ unprepInvN) ++ rotParN)
      (ket (combine2 (n := n) (m := m + 1) x (fun _ => false)))) = _
    rw [hjoin0, Circuit.eval_append, hLCU_vec x]
    set ψlcu : Qubits (n + m) :=
      unitaryEquiv (Vu_lift⁻¹ * selectGate m hn * Vp_lift)
        (tensorQubits (ket x) (ket (fun _ => false)))
    have hrot_step : Circuit.eval rotParN
        (∑ w' : Fin (n + m) → Bool, ψlcu.ofLp w' • ket (joinNM1 w' false)) =
        ∑ w' : Fin (n + m) → Bool, ψlcu.ofLp w' •
          ((Real.cos φ : ℂ) • ket (joinNM1 w' false) +
            (Real.sin φ : ℂ) • ket (joinNM1 w' true)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun w' _ => ?_
      rw [map_smul]
      congr 1
      simp only [rotParN, Circuit.eval_cons, Circuit.eval_nil]
      rw [eval_place1_rotationGate_ket (by dsimp [N]; omega)]
      have hbit : joinNM1 w' false ⟨n + m, by omega⟩ = false := by simp [joinNM1]
      have hup0 : Function.update (joinNM1 w' false) ⟨n + m, by omega⟩ false =
          joinNM1 w' false := by
        funext p; by_cases hp : p = ⟨n + m, by omega⟩ <;> simp [hp, hbit]
      have hup1 : Function.update (joinNM1 w' false) ⟨n + m, by omega⟩ true =
          joinNM1 w' true := by
        funext p
        by_cases hp : p.val < n + m
        · have hne : p ≠ ⟨n + m, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [Function.update_of_ne hne]
          simp [joinNM1, hp]
        · have hpeq : p = ⟨n + m, by omega⟩ := Fin.ext (by dsimp; omega)
          simp [hpeq, joinNM1]
      rw [hbit, hup0, hup1]
      simp [Real.cos_neg, Real.sin_neg]
    rw [hrot_step]
    have hproj_lcu := prep_select_unprep_proj w hn hMn hMm Vp_gate Vu_gate hVp_prep hVu_unprep
      (ket x)
    have hamp : (Real.sin (Real.pi / (2 * (2 * (t : ℝ) + 1))) : ℂ) =
        (Real.cos φ : ℂ) * ((w.l1Norm⁻¹ : ℝ) : ℂ) := by
      have hm := mul_cos_oaaReductionAngle_eq_sin hs0 hs1
      rw [← Complex.ofReal_mul, mul_comm (Real.cos φ)]
      exact congrArg Complex.ofReal hm.symm
    ext z
    dsimp only [P_op]
    rw [ancZeroProj_apply]
    have hsum_lp : ∀ (f : (Fin (n + m) → Bool) → Qubits (n + (m + 1))),
        (∑ w' : Fin (n + m) → Bool, f w').ofLp z = ∑ w' : Fin (n + m) → Bool, (f w').ofLp z := by
      intro f
      have haux : ∀ (s : Finset (Fin (n + m) → Bool)),
          (∑ w' ∈ s, f w').ofLp z = ∑ w' ∈ s, (f w').ofLp z := by
        intro s; classical
        refine Finset.induction_on s (by simp) fun a s ha ih => ?_
        rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
      exact haux Finset.univ
    by_cases hz : ancBits z = fun _ => false
    · simp only [hz, ↓reduceIte, hsum_lp]
      have hz_par : z ⟨n + m, by omega⟩ = false := by
        have := congrFun hz ⟨m, by omega⟩
        rwa [ancBits_apply] at this
      let w0 : Fin (n + m) → Bool := combine2 (sysBits z) (fun _ : Fin m => false)
      have hz_eq : z = joinNM1 w0 false := by
        funext p
        by_cases hp : p.val < n + m
        · dsimp only [joinNM1, w0]; simp only [hp, ↓reduceDIte]
          by_cases h1 : p.val < n
          · rw [← sysBits_apply (combine2 (sysBits z) _) ⟨p.val, h1⟩, sysBits_combine2,
              sysBits_apply]
          · have h1' : p.val - n < m := by omega
            have hp1 : p = ⟨n + (⟨p.val - n, by omega⟩ : Fin (m + 1)).val, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hp2 : (⟨p.val, hp⟩ : Fin (n + m)) =
                ⟨n + (⟨p.val - n, h1'⟩ : Fin m).val, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hp2, ← ancBits_apply (combine2 (sysBits z) _), ancBits_combine2]
            have hzi := congrFun hz ⟨p.val - n, by omega⟩
            rw [ancBits_apply] at hzi
            rwa [hp1]
        · dsimp only [joinNM1]; simp only [hp, ↓reduceDIte]
          have hp_eq : p = ⟨n + m, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hp_eq, hz_par]
      rw [Finset.sum_eq_single w0]
      · have hne1 : z ≠ joinNM1 w0 true := fun heq => by
          have := congrFun heq ⟨n + m, by omega⟩
          simp [joinNM1, hz_par] at this
        have hket0 : (ket (joinNM1 w0 false)).ofLp z = 1 := by rw [ket_apply]; simp [hz_eq]
        have hket1 : (ket (joinNM1 w0 true)).ofLp z = 0 := by rw [ket_apply]; simp [hne1]
        rw [PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, hket0, hket1, mul_one, mul_zero, add_zero]
        have hlcu_w0 : ψlcu.ofLp w0 = (ancZeroProj n m ψlcu).ofLp w0 := by
          rw [ancZeroProj_apply, show ancBits w0 = fun _ => false from ancBits_combine2 _ _]
          simp
        rw [hlcu_w0, show ancZeroProj n m ψlcu = _ from hproj_lcu]
        simp only [PiLp.smul_apply, smul_eq_mul, tensorQubits_apply, w0, sysBits_combine2,
          ancBits_combine2, ket_apply, ↓reduceIte, mul_one, hamp]
        have hU_z : (U_op (ket (combine2 x (fun _ => false)))).ofLp z =
            (ofFinMatrix (modifiedKernelMatrix w n) *ᵥ (ket x).ofLp) (sysBits z) := by
          dsimp only [U_op]
          rw [unitaryEquiv_apply, mulVec, dotProduct,
            Finset.sum_eq_single (combine2 x (fun _ => false))]
          · change liftSysMatrix (m + 1) UmodGate.1 z (combine2 x (fun _ => false)) * _ = _
            rw [liftSysMatrix_apply]
            simp only [hz, ancBits_combine2, sysBits_combine2, ↓reduceIte, ket_apply, mul_one,
              UmodGate, gateOfUnitary_coe]
            rw [mulVec, dotProduct, Finset.sum_eq_single x]
            · simp [ket_apply]
            · intro b _ hb; simp [ket_apply, hb]
            · simp
          · intro b _ hb; simp [ket_apply, hb]
          · simp
        rw [← hjoin0, hU_z]; ring
      · intro w' _ hw'
        have hne0 : z ≠ joinNM1 w' false := fun heq => by
          apply hw'; funext i
          have h1 := congrFun (hz_eq.symm.trans heq) ⟨i.val, by omega⟩
          simpa [joinNM1, i.isLt] using h1.symm
        have hne1 : z ≠ joinNM1 w' true := fun heq => by
          have := congrFun heq ⟨n + m, by omega⟩
          simp [joinNM1, hz_par] at this
        simp [PiLp.smul_apply, PiLp.add_apply, ket_apply, hne0, hne1]
      · simp
    · simp only [hz, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]
      have hU0 : (U_op (ket (combine2 x (fun _ => false)))).ofLp z = 0 := by
        dsimp only [U_op]
        rw [unitaryEquiv_apply, mulVec, dotProduct,
          Finset.sum_eq_single (combine2 x (fun _ => false))]
        · change liftSysMatrix (m + 1) UmodGate.1 z (combine2 x (fun _ => false)) * _ = 0
          rw [liftSysMatrix_apply]
          simp [hz, ancBits_combine2]
        · intro b _ hb; simp [ket_apply, hb]
        · simp
      rw [← hjoin0, hU0, mul_zero]
  have hPV : ∀ ψ : Qubits (n + (m + 1)), P_op ψ = ψ →
      P_op (V_op ψ) = (Real.sin (Real.pi / (2 * (2 * (t : ℝ) + 1))) : ℂ) • U_op ψ := by
    intro ψ hψ
    have hdecomp : ψ = ∑ x : Fin n → Bool,
        ψ.ofLp (combine2 x (fun _ => false)) • ket (combine2 x (fun _ => false)) := by
      ext z
      have haux : ∀ (s : Finset (Fin n → Bool)) (f : (Fin n → Bool) → Qubits (n + (m + 1))),
          (∑ x ∈ s, f x).ofLp z = ∑ x ∈ s, (f x).ofLp z := by
        intro s f; classical
        refine Finset.induction_on s (by simp) fun a s ha ih => ?_
        rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
      rw [haux Finset.univ _]
      by_cases ha : ancBits z = fun _ => false
      · rw [Finset.sum_eq_single (sysBits z)]
        · have hz : combine2 (sysBits z) (fun _ : Fin (m + 1) => false) = z := by
            rw [← ha, combine2_sysBits_ancBits]
          simp [hz, ket_apply]
        · intro x _ hx
          have hne : z ≠ combine2 x (fun _ => false) := fun h => hx (by
            have := congrArg sysBits h; simpa [sysBits_combine2] using this.symm)
          simp [ket_apply, hne]
        · simp
      · have h0 : ψ.ofLp z = 0 := by
          have := congrFun (congrArg WithLp.ofLp hψ) z
          simpa [P_op, ancZeroProj_apply, ha] using this.symm
        rw [h0]; symm
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : z ≠ combine2 x (fun _ => false) := fun h => ha (by
          have := congrArg ancBits h; simpa [ancBits_combine2] using this)
        simp [ket_apply, hne]
    conv_lhs => rw [hdecomp]
    conv_rhs => rw [hdecomp]
    rw [map_sum, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, map_smul, map_smul, hPV_ket x, smul_comm]
  -- Finish via `oaa_exact_unitary`.
  rw [implementsWithAncillaBorrowed_iff]
  intro x g
  have hcomb : ∀ z : Fin n → Bool,
      combineRegs z (fun _ : Fin (m + 1) => false) g = combine2 z (fun _ => false) := fun z => by
    funext p
    by_cases hp : p.val < n
    · have hp1 : p = ⟨(⟨p.val, hp⟩ : Fin n).val, by omega⟩ := Fin.ext rfl
      rw [hp1, combineRegs_sys, ← sysBits_apply (combine2 z _) ⟨p.val, hp⟩, sysBits_combine2]
    · have hp1 : p = ⟨n + (⟨p.val - n, by omega⟩ : Fin (m + 1)).val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hp1, combineRegs_anc, ← ancBits_apply (combine2 z _), ancBits_combine2]
  rw [hcomb x]
  have hxP : P_op (ket (combine2 x (fun _ => false))) = ket (combine2 x (fun _ => false)) := by
    ext z; simp only [P_op, ancZeroProj_apply, ket_apply]
    by_cases hzx : z = combine2 x (fun _ : Fin (m + 1) => false)
    · subst hzx; simp [ancBits_combine2]
    · simp [hzx]
  have hOAA := oaa_exact_unitary V_op U_op P_op (ancZeroProj_idem n (m + 1))
    (ancZeroProj_selfAdjoint n (m + 1)) (ancZeroProj_liftSys UmodGate) t hPV
    (ket (combine2 x (fun _ => false))) hxP
  have hB_eq : (Circuit.eval Bcirc).toLinearMap =
      V_op.toLinearMap ∘ₗ R_lin ∘ₗ V_op.symm.toLinearMap ∘ₗ R_lin := by
    apply LinearMap.ext
    intro ψ
    change Circuit.eval (((Rcirc ++ simpleCircuitInv Vcirc) ++ Rcirc) ++ Vcirc) ψ =
      V_op (R_lin (V_op.symm (R_lin ψ)))
    rw [Circuit.eval_append (C := (Rcirc ++ simpleCircuitInv Vcirc) ++ Rcirc),
      Circuit.eval_append (C := Rcirc ++ simpleCircuitInv Vcirc),
      Circuit.eval_append (C := Rcirc), hR_eq, circuitEval_simpleCircuitInv, hR_eq]
  change Circuit.eval (Vcirc ++ (List.replicate t Bcirc).flatten ++ phaseCirc)
    (ket (combine2 (n := n) (m := m + 1) x (fun _ => false))) = _
  rw [Circuit.eval_append, Circuit.eval_append, eval_phase_circ (by dsimp [N, n]; omega) t,
    eval_flatten_replicate, hB_eq, hOAA]
  ext z
  dsimp only [U_op]
  rw [unitaryEquiv_apply, mulVec, dotProduct,
    Finset.sum_eq_single (combine2 x (fun _ => false))]
  · have haux : ∀ (s : Finset (Fin n → Bool)) (f : (Fin n → Bool) → Qubits N),
        (∑ y ∈ s, f y).ofLp z = ∑ y ∈ s, (f y).ofLp z := by
      intro s f; classical
      refine Finset.induction_on s (by simp) fun a s ha ih => ?_
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
    rw [haux Finset.univ _]
    have hR_sum : (∑ y : Fin n → Bool,
          (UmodGate.1 y x • ket (combineRegs y (fun _ : Fin (m + 1) => false) g)).ofLp z) =
        ∑ y : Fin n → Bool,
          UmodGate.1 y x * (if z = combine2 y (fun _ : Fin (m + 1) => false) then 1 else 0) :=
      Finset.sum_congr rfl fun y _ => by rw [PiLp.smul_apply, smul_eq_mul, hcomb, ket_apply]
    rw [hR_sum]
    change liftSysMatrix (m + 1) UmodGate.1 z (combine2 x (fun _ => false)) * _ = _
    rw [liftSysMatrix_apply]
    by_cases ha : ancBits z = fun _ => false
    · rw [Finset.sum_eq_single (sysBits z)]
      · have hz_eq : z = combine2 (sysBits z) (fun _ => false) := by
          rw [← ha, combine2_sysBits_ancBits]
        simp only [ha, ancBits_combine2, sysBits_combine2, ↓reduceIte, ket_apply, mul_one, UmodGate]
        rw [← hz_eq]
        simp
      · intro y _ hy
        have hne : z ≠ combine2 y (fun _ => false) := fun h => hy (by
          have := congrArg sysBits h; simpa [sysBits_combine2] using this.symm)
        simp [hne]
      · simp
    · simp only [ha, ancBits_combine2, ↓reduceIte, zero_mul]
      symm
      refine Finset.sum_eq_zero fun y _ => ?_
      have hne : z ≠ combine2 y (fun _ => false) := fun h => ha (by
        have := congrArg ancBits h; simpa [ancBits_combine2] using this)
      simp [hne]
  · intro b _ hb; simp [ket_apply, hb]
  · simp

/-- **Theorem 1 of `arXiv:2309.09350` (unconditional general form for every orthogonal wavelet)**:
for any `w : WaveletFilter K` (`M = 2K ≤ 2^n`, `n ≥ 1`), with `m = ⌈log₂ M⌉` and exact OAA round
count `t = oaaRounds w.l1Norm⁻¹ ≤ ⌈w.l1Norm⌉ ≤ ⌈√M⌉`, `W_n` is implemented exactly using `m + 1`
ancillas, `0` borrowed qubits, and `≤ (2t + 1) * (125 n + 24 M + 1) + 114 n + 1` simple gates. -/
theorem theorem_1QWT_general {K n : ℕ} (w : WaveletFilter K) (hn : 1 ≤ n)
    (hMn : 2 * K ≤ 2 ^ n) :
    let M := 2 * K
    let m := clogTwo M
    let t := oaaRounds w.l1Norm⁻¹
    t ≤ Nat.ceil (Real.sqrt (M : ℝ)) ∧
    ∃ C : Circuit (n + (m + 1) + 0),
      (∀ pg ∈ C, SimpleGate pg) ∧
      Circuit.IsOver ElementaryGates C ∧
      C.length ≤ (2 * t + 1) * (125 * n + 24 * M + 1) + 114 * n + 1 ∧
      ImplementsWithAncillaBorrowed n (m + 1) 0
        (gateOfUnitary (kernelMatrix w n) (kernelMatrix_mem_unitaryGroup w hn hMn)) C := by
  intro M m t
  have ht_le : t ≤ Nat.ceil (Real.sqrt (M : ℝ)) := by
    have h1 := oaaRounds_le_ceil_inv (inv_pos.mpr w.l1Norm_pos)
      (inv_le_one_of_one_le₀ (le_of_lt w.one_lt_l1Norm))
    rw [inv_inv] at h1
    exact le_trans h1 (Nat.ceil_mono (by simpa [M, Nat.cast_mul, Nat.cast_ofNat] using
      w.l1Norm_le_sqrt_order))
  refine ⟨ht_le, ?_⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  refine ⟨qwt1Circuit w n', qwt1Circuit_simple w n' hMn,
    isOver_elementary_of_simple (qwt1Circuit_simple w n' hMn),
    qwt1Circuit_length_le w n' hMn, qwt1Circuit_implements w n' hMn⟩

/-- **Theorem 1 of `arXiv:2309.09350` (constant-round regime `1 / 4 < 1 / h`, natural bound)**:
whenever `1 / 4 < w.l1Norm⁻¹` (hence `t ≤ 3` OAA rounds), the single-level QWT on `n` qubits uses
`⌈log₂ M⌉ + 1` ancillas, `0` borrowed qubits, and `≤ 989 n + 168 M + 8` elementary gates. -/
theorem theorem_1QWT_bounded {K n : ℕ} (w : WaveletFilter K) (hn : 1 ≤ n)
    (hMn : 2 * K ≤ 2 ^ n) (hamp : (1 : ℝ) / 4 < w.l1Norm⁻¹) :
    let M := 2 * K
    let m := clogTwo M
    ∃ C : Circuit (n + (m + 1) + 0),
      (∀ pg ∈ C, SimpleGate pg) ∧
      Circuit.IsOver ElementaryGates C ∧
      C.length ≤ 989 * n + 168 * M + 8 ∧
      ImplementsWithAncillaBorrowed n (m + 1) 0
        (gateOfUnitary (kernelMatrix w n) (kernelMatrix_mem_unitaryGroup w hn hMn)) C := by
  intro M m
  have ht3 : oaaRounds w.l1Norm⁻¹ ≤ 3 :=
    oaaRounds_le_three_of_gt_quarter hamp (inv_le_one_of_one_le₀ (le_of_lt w.one_lt_l1Norm))
  obtain ⟨_, C, hS, hE, hL, hI⟩ := theorem_1QWT_general w hn hMn
  refine ⟨C, hS, hE, ?_, hI⟩
  dsimp only [M] at hL ⊢
  have hmul : (2 * oaaRounds w.l1Norm⁻¹ + 1) * (125 * n + 24 * (2 * K) + 1) ≤
      7 * (125 * n + 24 * (2 * K) + 1) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **Theorem 1 of `arXiv:2309.09350` (`O(n) + O(M^{3/2})` form)**:
for any orthogonal wavelet filter of order `M = 2K ≤ 2^n` with `1 / 4 < 1 / h`, the single-level
QWT on `n` qubits can be implemented using `⌈log₂ M⌉ + 1` ancilla qubits and
`≤ 997 n + 168 M^{3/2}` Toffoli and elementary one- and two-qubit gates. -/
theorem theorem_1QWT {K n : ℕ} (w : WaveletFilter K) (hn : 1 ≤ n)
    (hMn : 2 * K ≤ 2 ^ n) (hamp : (1 : ℝ) / 4 < w.l1Norm⁻¹) :
    let M := 2 * K
    let m := clogTwo M
    ∃ C : Circuit (n + (m + 1) + 0),
      Circuit.IsOver ElementaryGates C ∧
      (C.length : ℝ) ≤ 997 * (n : ℝ) + 168 * ((M : ℝ) ^ ((3 : ℝ) / 2)) ∧
      ImplementsWithAncillaBorrowed n (m + 1) 0
        (gateOfUnitary (kernelMatrix w n) (kernelMatrix_mem_unitaryGroup w hn hMn)) C := by
  intro M m
  have hK := w.pos_index
  obtain ⟨C, _, hE, hL, hI⟩ := theorem_1QWT_bounded w hn hMn hamp
  refine ⟨C, hE, ?_, hI⟩
  have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by dsimp [M]; omega)
  have hM_le : (M : ℝ) ≤ (M : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (M : ℝ) = (M : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (M : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hMge1 (by norm_num)
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL_r : (C.length : ℝ) ≤ 989 * (n : ℝ) + 168 * (M : ℝ) + 8 := by exact_mod_cast hL
  linarith

end Papers.arxiv_2309_09350
