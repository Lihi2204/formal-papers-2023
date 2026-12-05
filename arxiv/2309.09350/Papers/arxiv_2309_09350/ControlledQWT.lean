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

public import Papers.arxiv_2309_09350.SingleLevelQWT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Controlled Single-Level QWT (`c1QWT`, Section 4.3 Lemma 6 of `arXiv:2309.09350`)

This module lifts the deterministic `SimpleGate` circuit `qwt1Circuit` via `ctrlSimpleCircuit` to
implement the single-qubit-controlled single-level QWT `Λ_1(W_n)`:
`ctrlOneBlock n (kernelMatrix w n)`.

* `lemma_c1QWT_general`: unconditional controlled `1QWT` on `n + 1` system qubits using
  `⌈log₂ M⌉ + 1` clean ancillas, `1` dirty borrowed qubit, and
  `≤ 4 * ((2t + 1) * (125 n + 24 M + 1) + 114 n + 1)` elementary gates (also directly usable
  inside the multi-level QWT in `MainTheorems.lean` by borrowing a top control wire).
* `lemma_c1QWT`: **Section 4.3 Lemma 6** (`⌈log₂ M⌉ + 2` ancillas, `0` external borrowed qubits,
  and `≤ 3988 n + 672 M^{3/2}` elementary gates under `1 / 4 < w.l1Norm⁻¹`).

## Main definitions

* `c1qwtWireEmb`: canonical wire-reordering embedding from `ctrlSimpleCircuit` to `(sys, ctrl, anc,
  borr)` layout.

## Main results

* `lemma_c1QWT_general`, `lemma_c1QWT`: Section 4.3 Lemma 6 of `arXiv:2309.09350`.
-/

public section

namespace Papers.arxiv_2309_09350

open Cslib.Quantum Matrix Finset

/-- Reorder wires of `ctrlSimpleCircuit (qwt1Circuit w n')` from
`(sys 0..n-1, anc n..n+m, ctrl n+m+1, borr n+m+2)` into canonical
`ImplementsWithAncillaBorrowed (n + 1) (m + 1) 1` layout
`(sys 0..n-1, ctrl n, anc n+1..n+m+1, borr n+m+2)`. -/
def c1qwtWireEmb (n m : ℕ) :
    Fin ((n + (m + 1) + 0) + 2) ↪ Fin ((n + 1) + (m + 1) + 1) where
  toFun i :=
    if h1 : i.val < n then ⟨i.val, by omega⟩
    else if h2 : i.val < n + (m + 1) then ⟨i.val + 1, by omega⟩
    else if h3 : i.val = n + (m + 1) then ⟨n, by omega⟩
    else ⟨(n + 1) + (m + 1), by omega⟩
  inj' a b h := by
    have ha := a.isLt
    have hb := b.isLt
    have hv := congrArg Fin.val h
    dsimp only at hv
    apply Fin.ext
    by_cases ha1 : a.val < n <;> by_cases hb1 : b.val < n
    · simp only [ha1, hb1, ↓reduceDIte] at hv; exact hv
    · simp only [ha1, hb1, ↓reduceDIte] at hv; split_ifs at hv <;> (dsimp only at hv; omega)
    · simp only [ha1, hb1, ↓reduceDIte] at hv; split_ifs at hv <;> (dsimp only at hv; omega)
    · simp only [ha1, hb1, ↓reduceDIte] at hv
      by_cases ha2 : a.val < n + (m + 1) <;> by_cases hb2 : b.val < n + (m + 1)
      · simp only [ha2, hb2, ↓reduceDIte] at hv; omega
      · simp only [ha2, hb2, ↓reduceDIte] at hv; split_ifs at hv <;> (dsimp only at hv; omega)
      · simp only [ha2, hb2, ↓reduceDIte] at hv; split_ifs at hv <;> (dsimp only at hv; omega)
      · simp only [ha2, hb2, ↓reduceDIte] at hv
        by_cases ha3 : a.val = n + (m + 1) <;> by_cases hb3 : b.val = n + (m + 1)
        · omega
        · simp only [ha3, hb3, ↓reduceDIte] at hv; omega
        · simp only [ha3, hb3, ↓reduceDIte] at hv; omega
        · omega

theorem c1qwtWireEmb_apply (n m : ℕ) (i : Fin ((n + (m + 1) + 0) + 2)) :
    c1qwtWireEmb n m i =
      if _ : i.val < n then ⟨i.val, by omega⟩
      else if _ : i.val < n + (m + 1) then ⟨i.val + 1, by omega⟩
      else if _ : i.val = n + (m + 1) then ⟨n, by omega⟩
      else ⟨(n + 1) + (m + 1), by omega⟩ := by
  rfl

private theorem c1qwtWireEmb_ctrl (n m : ℕ) :
    c1qwtWireEmb n m ⟨n + (m + 1) + 0, by omega⟩ = ⟨n, by omega⟩ := by
  rw [c1qwtWireEmb_apply]
  dsimp only [Nat.add_zero]
  have h1 : ¬ (n + (m + 1) < n) := by omega
  have h2 : ¬ (n + (m + 1) < n + (m + 1)) := by omega
  simp only [h1, h2, ↓reduceDIte]

private theorem c1qwtWireEmb_borr (n m : ℕ) :
    c1qwtWireEmb n m ⟨n + (m + 1) + 0 + 1, by omega⟩ =
      ⟨(n + 1) + (m + 1) + (⟨0, by omega⟩ : Fin 1).val, by omega⟩ := by
  rw [c1qwtWireEmb_apply]
  have h1 : ¬ (n + (m + 1) + 1 < n) := by omega
  have h2 : ¬ (n + (m + 1) + 1 < n + (m + 1)) := by omega
  have h3 : ¬ (n + (m + 1) + 1 = n + (m + 1)) := by omega
  simp only [h1, h2, h3, ↓reduceDIte]
  rfl

private theorem c1qwtWireEmb_anc (n m : ℕ) (j : Fin (m + 1)) :
    c1qwtWireEmb n m ⟨n + j.val, by omega⟩ = ⟨(n + 1) + j.val, by omega⟩ := by
  rw [c1qwtWireEmb_apply]
  have h1 : ¬ (n + j.val < n) := by omega
  have h2 : n + j.val < n + (m + 1) := by omega
  simp only [h1, h2, ↓reduceDIte]
  exact Fin.ext (by dsimp; omega)

/-- Controlled single-level QWT (`ctrlOneBlock n (kernelMatrix w n)`) using `⌈log₂ M⌉ + 1`
ancillas and `1` dirty borrowed qubit (`≤ 4` times the gate count of `qwt1Circuit`). -/
theorem lemma_c1QWT_general {K n : ℕ} (w : WaveletFilter K) (hn : 1 ≤ n)
    (hMn : 2 * K ≤ 2 ^ n) :
    let M := 2 * K
    let m := clogTwo M
    let t := oaaRounds w.l1Norm⁻¹
    ∃ C : Circuit ((n + 1) + (m + 1) + 1),
      Circuit.IsOver ElementaryGates C ∧
      C.length ≤ 4 * ((2 * t + 1) * (125 * n + 24 * M + 1) + 114 * n + 1) ∧
      ImplementsWithAncillaBorrowed (n + 1) (m + 1) 1
        (gateOfUnitary (ctrlOneBlock n (kernelMatrix w n))
          (ctrlOneBlock_mem_unitaryGroup (kernelMatrix_mem_unitaryGroup w hn hMn))) C := by
  intro M m t
  obtain ⟨_, C0, hS0, _, hL0, hI0⟩ := theorem_1QWT_general w hn hMn
  let N0 := n + (m + 1) + 0
  let Cctrl : Circuit (N0 + 2) := ctrlSimpleCircuit C0 hS0
  let emb := c1qwtWireEmb n m
  let C : Circuit ((n + 1) + (m + 1) + 1) := circuitMapWires emb Cctrl
  have hE : Circuit.IsOver ElementaryGates C :=
    circuitMapWires_isOver emb (ctrlSimpleCircuit_isOver C0 hS0)
  have hlen : C.length ≤ 4 * ((2 * t + 1) * (125 * n + 24 * M + 1) + 114 * n + 1) := by
    calc C.length = Cctrl.length := circuitMapWires_length emb Cctrl
      _ ≤ 4 * C0.length := ctrlSimpleCircuit_length_le C0 hS0
      _ ≤ 4 * ((2 * t + 1) * (125 * n + 24 * M + 1) + 114 * n + 1) := Nat.mul_le_mul_left 4 hL0
  refine ⟨C, hE, hlen, ?_⟩
  rw [implementsWithAncillaBorrowed_iff]
  intro x g
  -- Because `emb` is a bijection on the finite wire count, evaluate via `eval_circuitMapWires_ket`.
  have hbij : Function.Bijective emb :=
    (Fintype.bijective_iff_injective_and_card emb).mpr ⟨emb.injective, by simp; omega⟩
  let eqv := Equiv.ofBijective emb hbij
  set st := combineRegs x (fun _ : Fin (m + 1) => false) g
  have hmap_eval : Circuit.eval C (ket st) =
      ∑ y : Fin (N0 + 2) → Bool,
        (Circuit.matrix Cctrl).1 y (st ∘ emb) •
          ket (fun p => y (eqv.symm p)) := by
    rw [show C = circuitMapWires emb Cctrl from rfl, eval_circuitMapWires_ket]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 2
    funext p
    have hp : p = emb (eqv.symm p) := (eqv.apply_symm_apply p).symm
    conv_lhs => rw [hp]
    rw [splitEquiv_symm_apply_wire]
  rw [hmap_eval]
  have hctrl_bit : (st ∘ emb) ⟨N0, by omega⟩ = x ⟨n, by omega⟩ := by
    dsimp only [Function.comp_apply, emb, st, N0]
    rw [c1qwtWireEmb_ctrl]
    exact combineRegs_sys x (fun _ : Fin (m + 1) => false) g ⟨n, by omega⟩
  have hCctrl_eval := eval_ctrlSimpleCircuit_ket C0 hS0 (st ∘ emb)
  rw [hctrl_bit] at hCctrl_eval
  have hmat_Cctrl : ∀ y : Fin (N0 + 2) → Bool,
      (Circuit.matrix Cctrl).1 y (st ∘ emb) =
        (Circuit.eval Cctrl (ket (st ∘ emb))).ofLp y := fun y => by
    symm
    rw [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct]
    refine (Finset.sum_eq_single (st ∘ emb)
      (fun b _ hb => by rw [ket_apply, ite_eq_right_of_eq_false _ _ (eq_false hb), mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    rw [ket_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one]
  have hL_step : (∑ y : Fin (N0 + 2) → Bool,
        (Circuit.matrix Cctrl).1 y (st ∘ emb) • ket (fun p => y (eqv.symm p))) =
      ∑ y : Fin (N0 + 2) → Bool,
        (if x ⟨n, by omega⟩ = true then
          Circuit.eval (circuitMapWires (prefixEmb N0 2) C0) (ket (st ∘ emb))
        else ket (st ∘ emb)).ofLp y • ket (fun p => y (eqv.symm p)) :=
    Finset.sum_congr rfl fun y _ => by rw [hmat_Cctrl y, hCctrl_eval]
  rw [hL_step]
  cases hxn : x ⟨n, by omega⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, ket_apply]
    refine (Finset.sum_eq_single (st ∘ emb)
      (fun y _ hy => by simp [hy])
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    simp only [↓reduceIte, one_smul]
    have hback : (fun p => (st ∘ emb) (eqv.symm p)) = st := by
      funext p; exact congrArg st (eqv.apply_symm_apply p)
    rw [hback]
    symm
    refine (Finset.sum_eq_single x
      (fun y _ hy => by
        have hxlt : bitsToNat x < 2 ^ n := by
          rw [bitsToNat_succ_last (n := n)]
          have hlast : x (Fin.last n) = false := hxn
          rw [hlast]; simp [bitsToNat_lt]
        rw [gateOfUnitary_coe, ofFinMatrix_apply, ctrlOneBlock_apply]
        by_cases hylt : bitsToNat y < 2 ^ n
        · have hne : bitsEquivFin (n + 1) y ≠ bitsEquivFin (n + 1) x :=
            fun h => hy ((bitsEquivFin (n + 1)).injective h)
          simp [hylt, hne]
        · simp [hylt, hxlt])
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    have hxlt : bitsToNat x < 2 ^ n := by
      rw [bitsToNat_succ_last (n := n)]
      have hlast : x (Fin.last n) = false := hxn
      rw [hlast]; simp [bitsToNat_lt]
    rw [gateOfUnitary_coe, ofFinMatrix_apply, ctrlOneBlock_apply]
    simp [hxlt]
    rfl
  · simp only [↓reduceIte]
    let xlo : Fin n → Bool := fun i => x i.castSucc
    have hprefix_sub : (st ∘ emb) ∘ prefixEmb N0 2 =
        combineRegs xlo (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false) := by
      funext i
      dsimp only [Function.comp_apply, emb, st]
      rw [prefixEmb_apply, c1qwtWireEmb_apply]
      by_cases hi : i.val < n
      · simp only [hi, ↓reduceDIte]
        rw [combineRegs_sys x (fun _ : Fin (m + 1) => false) g ⟨i.val, by omega⟩]
        exact (combineRegs_sys xlo (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false)
          ⟨i.val, hi⟩).symm
      · have hi2 : i.val < n + (m + 1) := by dsimp [N0] at i; omega
        simp only [hi, hi2, ↓reduceDIte]
        have hi_eq1 : (⟨i.val + 1, by omega⟩ : Fin ((n + 1) + (m + 1) + 1)) =
            ⟨(n + 1) + (⟨i.val - n, by omega⟩ : Fin (m + 1)).val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hi_eq2 : i = ⟨n + (⟨i.val - n, by omega⟩ : Fin (m + 1)).val, by dsimp [N0]; omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hi_eq1, combineRegs_anc]
        conv_rhs => rw [hi_eq2]
        rw [combineRegs_anc]
    rw [implementsWithAncillaBorrowed_iff] at hI0
    have hC0_eval := hI0 xlo (fun _ : Fin 0 => false)
    have hC0_mat : ∀ z : Fin N0 → Bool,
        (Circuit.matrix C0).1 z
          (combineRegs xlo (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false)) =
        if ∀ j : Fin (m + 1), z ⟨n + j.val, by dsimp [N0]; omega⟩ = false then
          (gateOfUnitary (kernelMatrix w n) (kernelMatrix_mem_unitaryGroup w hn hMn)).1
            (fun i : Fin n => z ⟨i.val, by dsimp [N0]; omega⟩) xlo
        else 0 := fun z => by
      have hev := congrFun (congrArg WithLp.ofLp hC0_eval) z
      have hL :
          (Circuit.eval C0
            (ket (combineRegs xlo (fun _ : Fin (m + 1) => false)
              (fun _ : Fin 0 => false)))).ofLp z =
          (Circuit.matrix C0).1 z
            (combineRegs xlo (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false)) := by
        rw [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct]
        refine (Finset.sum_eq_single
          (combineRegs xlo (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false))
          (fun b _ hb => by rw [ket_apply, ite_eq_right_of_eq_false _ _ (eq_false hb), mul_zero])
          (fun h => absurd (Finset.mem_univ _) h)).trans ?_
        rw [ket_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one]
      rw [hL] at hev; rw [hev]
      have haux : ∀ (s : Finset (Fin n → Bool)) (f : (Fin n → Bool) → Qubits N0),
          (∑ y ∈ s, f y).ofLp z = ∑ y ∈ s, (f y).ofLp z := by
        intro s f; classical
        refine Finset.induction_on s (by simp) fun a s ha ih => ?_
        rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
      refine (haux Finset.univ _).trans ?_
      by_cases hanc : ∀ j : Fin (m + 1), z ⟨n + j.val, by dsimp [N0]; omega⟩ = false
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hanc)]
        refine (Finset.sum_eq_single (fun i : Fin n => z ⟨i.val, by dsimp [N0]; omega⟩)
          (fun y _ hy => by
            have hne : z ≠ combineRegs y (fun _ : Fin (m + 1) => false)
                (fun _ : Fin 0 => false) := by
              intro heq; apply hy; funext i
              rw [heq]; exact (combineRegs_sys y _ _ i).symm
            rw [PiLp.smul_apply, smul_eq_mul, ket_apply,
              ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero])
          (fun h => absurd (Finset.mem_univ _) h)).trans ?_
        have hz_eq : combineRegs (fun i : Fin n => z ⟨i.val, by dsimp [N0]; omega⟩)
            (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false) = z := by
          funext p
          by_cases hp : p.val < n
          · exact combineRegs_sys _ _ _ ⟨p.val, hp⟩
          · have hp_eq : p = ⟨n + (⟨p.val - n, by dsimp [N0] at p; omega⟩ : Fin (m + 1)).val,
                by dsimp [N0]; omega⟩ := Fin.ext (by dsimp; omega)
            rw [hp_eq, combineRegs_anc, hanc]
        rw [PiLp.smul_apply, smul_eq_mul, ket_apply,
          ite_eq_left_of_eq_true _ _ (eq_true hz_eq.symm), mul_one]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hanc)]
        refine Finset.sum_eq_zero fun y _ => ?_
        have hne : z ≠ combineRegs y (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false) := by
          intro heq; apply hanc; intro j; rw [heq]; exact combineRegs_anc y _ _ j
        rw [PiLp.smul_apply, smul_eq_mul, ket_apply,
          ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
    have hcoeff_y : ∀ y : Fin (N0 + 2) → Bool,
        (Circuit.eval (circuitMapWires (prefixEmb N0 2) C0) (ket (st ∘ emb))).ofLp y =
          if y ⟨N0, by omega⟩ = true ∧ y ⟨N0 + 1, by omega⟩ = g ⟨0, by omega⟩ ∧
              (∀ j : Fin (m + 1), y ⟨n + j.val, by omega⟩ = false) then
            (gateOfUnitary (kernelMatrix w n) (kernelMatrix_mem_unitaryGroup w hn hMn)).1
              (fun i : Fin n => y ⟨i.val, by omega⟩) xlo
          else 0 := fun y => by
      rw [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct]
      refine (Finset.sum_eq_single (st ∘ emb)
        (fun b _ hb => by rw [ket_apply, ite_eq_right_of_eq_false _ _ (eq_false hb), mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)).trans ?_
      rw [ket_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one,
        circuitMapWires_matrix, place_apply]
      have hborr_bit : (st ∘ emb) ⟨N0 + 1, by omega⟩ = g ⟨0, by omega⟩ := by
        dsimp only [Function.comp_apply, emb, st, N0]
        rw [c1qwtWireEmb_borr]
        exact combineRegs_borr x (fun _ : Fin (m + 1) => false) g ⟨0, by omega⟩
      have hrest_iff :
          (∀ j : Fin (N0 + 2), (¬ ∃ i : Fin N0, prefixEmb N0 2 i = j) → y j = (st ∘ emb) j) ↔
            y ⟨N0, by omega⟩ = true ∧ y ⟨N0 + 1, by omega⟩ = g ⟨0, by omega⟩ := by
        constructor
        · intro h
          refine ⟨?_, ?_⟩
          · have h1 := h ⟨N0, by omega⟩ (by
              rintro ⟨i, hi⟩
              rw [prefixEmb_apply] at hi
              have := i.isLt
              have hv := congrArg Fin.val hi; dsimp at hv; omega)
            rwa [hctrl_bit, hxn] at h1
          · have h2 := h ⟨N0 + 1, by omega⟩ (by
              rintro ⟨i, hi⟩
              rw [prefixEmb_apply] at hi
              have := i.isLt
              have hv := congrArg Fin.val hi; dsimp at hv; omega)
            rwa [hborr_bit] at h2
        · rintro ⟨hN0, hN1⟩ j hj
          have hj_ge : N0 ≤ j.val := by
            by_contra hlt; apply hj
            exact ⟨⟨j.val, by omega⟩, Fin.ext (by rw [prefixEmb_apply])⟩
          by_cases hj0 : j.val = N0
          · have hjeq : j = ⟨N0, by omega⟩ := Fin.ext hj0
            rw [hjeq, hN0, hctrl_bit, hxn]
          · have hjeq : j = ⟨N0 + 1, by omega⟩ := Fin.ext (by dsimp [N0]; omega)
            rw [hjeq, hN1, hborr_bit]
      by_cases hrest : ∀ j : Fin (N0 + 2),
          (¬ ∃ i : Fin N0, prefixEmb N0 2 i = j) → y j = (st ∘ emb) j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hrest), hprefix_sub, hC0_mat]
        obtain ⟨h1, h2⟩ := hrest_iff.mp hrest
        have hcond_iff :
            (∀ j : Fin (m + 1), (y ∘ prefixEmb N0 2) ⟨n + j.val, by dsimp [N0]; omega⟩ = false) ↔
              (y ⟨N0, by omega⟩ = true ∧ y ⟨N0 + 1, by omega⟩ = g ⟨0, by omega⟩ ∧
                ∀ j : Fin (m + 1), y ⟨n + j.val, by omega⟩ = false) := by
          simp only [h1, h2, true_and, Function.comp_apply, prefixEmb_apply]
        by_cases hc : ∀ j : Fin (m + 1),
            (y ∘ prefixEmb N0 2) ⟨n + j.val, by dsimp [N0]; omega⟩ = false
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc),
            ite_eq_left_of_eq_true _ _ (eq_true (hcond_iff.mp hc))]
          refine congrFun (congrArg
            (gateOfUnitary (kernelMatrix w n) (kernelMatrix_mem_unitaryGroup w hn hMn)).1 ?_) xlo
          funext i; rw [Function.comp_apply, prefixEmb_apply]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
            ite_eq_right_of_eq_false _ _ (eq_false (fun h' => hc (hcond_iff.mpr h')))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hrest)]
        have hnot : ¬ (y ⟨N0, by omega⟩ = true ∧ y ⟨N0 + 1, by omega⟩ = g ⟨0, by omega⟩ ∧
            ∀ j : Fin (m + 1), y ⟨n + j.val, by omega⟩ = false) := by
          rintro ⟨h1, h2, _⟩; exact hrest (hrest_iff.mpr ⟨h1, h2⟩)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    have hL_rew2 : (∑ y : Fin (N0 + 2) → Bool,
          (Circuit.eval (circuitMapWires (prefixEmb N0 2) C0) (ket (st ∘ emb))).ofLp y •
            ket (fun p => y (eqv.symm p))) =
        ∑ y : Fin (N0 + 2) → Bool,
          (if y ⟨N0, by omega⟩ = true ∧ y ⟨N0 + 1, by omega⟩ = g ⟨0, by omega⟩ ∧
              (∀ j : Fin (m + 1), y ⟨n + j.val, by omega⟩ = false) then
            (gateOfUnitary (kernelMatrix w n) (kernelMatrix_mem_unitaryGroup w hn hMn)).1
              (fun i : Fin n => y ⟨i.val, by omega⟩) xlo
          else 0) • ket (fun p => y (eqv.symm p)) :=
      Finset.sum_congr rfl fun y _ => by rw [hcoeff_y y]
    rw [hL_rew2]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y : Fin (N0 + 2) → Bool =>
        y ⟨N0, by omega⟩ = true ∧ y ⟨N0 + 1, by omega⟩ = g ⟨0, by omega⟩ ∧
        ∀ j : Fin (m + 1), y ⟨n + j.val, by omega⟩ = false)]
    have hzeroL : (∑ y ∈ Finset.univ.filter (fun y : Fin (N0 + 2) → Bool =>
        ¬ (y ⟨N0, by omega⟩ = true ∧ y ⟨N0 + 1, by omega⟩ = g ⟨0, by omega⟩ ∧
          ∀ j : Fin (m + 1), y ⟨n + j.val, by omega⟩ = false)),
        (if y ⟨N0, by omega⟩ = true ∧ y ⟨N0 + 1, by omega⟩ = g ⟨0, by omega⟩ ∧
            ∀ j : Fin (m + 1), y ⟨n + j.val, by omega⟩ = false then
          (gateOfUnitary (kernelMatrix w n) (kernelMatrix_mem_unitaryGroup w hn hMn) :
            Matrix _ _ ℂ) (fun i : Fin n => y ⟨i.val, by omega⟩) xlo
        else 0) • ket (fun p => y (eqv.symm p))) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [ite_eq_right_of_eq_false _ _ (eq_false hy), zero_smul]
    rw [hzeroL, add_zero]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun z : Fin (n + 1) → Bool => z ⟨n, by omega⟩ = true)]
    have hzeroR :
        (∑ z ∈ Finset.univ.filter (fun z : Fin (n + 1) → Bool => ¬ z ⟨n, by omega⟩ = true),
          (gateOfUnitary (ctrlOneBlock n (kernelMatrix w n))
            (ctrlOneBlock_mem_unitaryGroup (kernelMatrix_mem_unitaryGroup w hn hMn)) :
              Matrix _ _ ℂ) z x • ket (combineRegs z (fun _ : Fin (m + 1) => false) g)) = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hzf : z ⟨n, by omega⟩ = false := Bool.eq_false_iff.mpr hz
      have hzlt : bitsToNat z < 2 ^ n := by
        rw [bitsToNat_succ_last (n := n)]
        have : z (Fin.last n) = false := hzf
        rw [this]; simp [bitsToNat_lt]
      have hxge : ¬ (bitsToNat x < 2 ^ n) := by
        rw [bitsToNat_succ_last (n := n)]
        have : x (Fin.last n) = true := hxn
        rw [this]; simp
      have hne : bitsEquivFin (n + 1) z ≠ bitsEquivFin (n + 1) x := fun h => by
        have := congrArg Fin.val h; simp only [bitsEquivFin_apply_val] at this; omega
      rw [gateOfUnitary_coe, ofFinMatrix_apply, ctrlOneBlock_apply]
      simp [hzlt, hne]
    rw [hzeroR, add_zero]
    refine Finset.sum_nbij
      (fun z => (combineRegs z (fun _ : Fin (m + 1) => false) g) ∘ emb)
      (fun z hz => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        refine ⟨?_, ?_, fun j => ?_⟩
        · dsimp only [Function.comp_apply, emb, N0]; rw [c1qwtWireEmb_ctrl]
          rw [combineRegs_sys z _ g ⟨n, by omega⟩]; exact hz
        · dsimp only [Function.comp_apply, emb, N0]; rw [c1qwtWireEmb_borr]
          exact combineRegs_borr z _ g ⟨0, by omega⟩
        · dsimp only [Function.comp_apply, emb]; rw [c1qwtWireEmb_anc]
          exact combineRegs_anc z _ g j)
      (fun z₁ _ z₂ _ heq => by
        funext i
        have h1 := congrFun heq (eqv.symm ⟨i.val, by omega⟩)
        dsimp only [Function.comp_apply] at h1
        rw [show emb (eqv.symm ⟨i.val, by omega⟩) = ⟨i.val, by omega⟩ from
          eqv.apply_symm_apply _] at h1
        rwa [combineRegs_sys, combineRegs_sys] at h1)
      (fun y hy => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        obtain ⟨hy1, hy2, hy3⟩ := hy
        let z : Fin (n + 1) → Bool := fun i =>
          if hi : i.val < n then y ⟨i.val, by omega⟩ else true
        refine ⟨z, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, z]
          simp
        · funext i
          by_cases h1 : i.val < n
          · dsimp only [Function.comp_apply, emb]; rw [c1qwtWireEmb_apply]
            simp only [h1, ↓reduceDIte]
            rw [combineRegs_sys z _ g ⟨i.val, by omega⟩]
            simp [z, h1]
          · by_cases h2 : i.val < n + (m + 1)
            · have hi_eq : i = ⟨n + (⟨i.val - n, by omega⟩ : Fin (m + 1)).val, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              dsimp only [Function.comp_apply, emb]
              conv_lhs => rw [hi_eq, c1qwtWireEmb_anc]
              rw [combineRegs_anc]
              have := hy3 ⟨i.val - n, by omega⟩
              have hi_eq' : (⟨n + (i.val - n), by omega⟩ : Fin (N0 + 2)) = i :=
                Fin.ext (by dsimp; omega)
              rw [hi_eq'] at this; exact this.symm
            · by_cases h3 : i.val = n + (m + 1)
              · have hi_eq : i = ⟨N0, by omega⟩ := Fin.ext (by dsimp [N0]; omega)
                dsimp only [Function.comp_apply, emb]
                rw [hi_eq, hy1]; dsimp only [N0]; rw [c1qwtWireEmb_ctrl,
                  combineRegs_sys z _ g ⟨n, by omega⟩]
                simp [z]
              · have hi_eq : i = ⟨N0 + 1, by omega⟩ := Fin.ext (by dsimp [N0]; omega)
                dsimp only [Function.comp_apply, emb]
                rw [hi_eq, hy2]; dsimp only [N0]; rw [c1qwtWireEmb_borr,
                  combineRegs_borr z _ g ⟨0, by omega⟩])
      (fun z hz => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        have hcond : ((combineRegs z (fun _ : Fin (m + 1) => false) g ∘ emb) ⟨N0, by omega⟩ = true ∧
            (combineRegs z (fun _ : Fin (m + 1) => false) g ∘ emb) ⟨N0 + 1, by omega⟩ =
              g ⟨0, by omega⟩ ∧
            ∀ j : Fin (m + 1),
              (combineRegs z (fun _ : Fin (m + 1) => false) g ∘ emb) ⟨n + j.val, by omega⟩ =
                false) := by
          refine ⟨?_, ?_, fun j => ?_⟩
          · dsimp only [Function.comp_apply, emb, N0]; rw [c1qwtWireEmb_ctrl]
            rw [combineRegs_sys z _ g ⟨n, by omega⟩]; exact hz
          · dsimp only [Function.comp_apply, emb, N0]; rw [c1qwtWireEmb_borr]
            exact combineRegs_borr z _ g ⟨0, by omega⟩
          · dsimp only [Function.comp_apply, emb]; rw [c1qwtWireEmb_anc]
            exact combineRegs_anc z _ g j
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        congr 1
        · rw [gateOfUnitary_coe, gateOfUnitary_coe, ofFinMatrix_apply, ofFinMatrix_apply,
            ctrlOneBlock_apply]
          have hz_split : bitsToNat z = bitsToNat (fun i : Fin n => z i.castSucc) + 2 ^ n := by
            rw [bitsToNat_succ_last (n := n)]
            have : z (Fin.last n) = true := hz
            rw [this]; simp
          have hx_split : bitsToNat x = bitsToNat xlo + 2 ^ n := by
            rw [bitsToNat_succ_last (n := n)]
            have : x (Fin.last n) = true := hxn
            rw [this]; simp [xlo]
          have hzge : ¬ ((bitsEquivFin (n + 1) z).val < 2 ^ n) := by
            rw [bitsEquivFin_apply_val, hz_split]; omega
          have hxge : ¬ ((bitsEquivFin (n + 1) x).val < 2 ^ n) := by
            rw [bitsEquivFin_apply_val, hx_split]; omega
          simp only [hzge, hxge, ↓reduceDIte]
          congr 1
          · apply Fin.ext
            dsimp only
            rw [bitsEquivFin_apply_val, bitsEquivFin_apply_val, hz_split, Nat.add_sub_cancel]
            congr 1; funext i
            dsimp only [Function.comp_apply, emb]; rw [c1qwtWireEmb_apply]
            simp only [i.isLt, ↓reduceDIte]
            exact (combineRegs_sys z _ g ⟨i.val, by omega⟩).symm
          · apply Fin.ext
            dsimp only
            rw [bitsEquivFin_apply_val, bitsEquivFin_apply_val, hx_split, Nat.add_sub_cancel]
        · congr 1
          funext p
          exact (congrArg (combineRegs z (fun _ : Fin (m + 1) => false) g)
            (eqv.apply_symm_apply p)).symm)

/-- **Section 4.3 Lemma 6 of `arXiv:2309.09350`** (`⌈log₂ M⌉ + 2` ancillas, `0` borrowed qubits,
`O(n) + O(M^{3/2})` elementary gates under `1 / 4 < 1 / h`). -/
theorem lemma_c1QWT {K n : ℕ} (w : WaveletFilter K) (hn : 1 ≤ n)
    (hMn : 2 * K ≤ 2 ^ n) (hamp : (1 : ℝ) / 4 < w.l1Norm⁻¹) :
    let M := 2 * K
    let m := clogTwo M
    ∃ C : Circuit ((n + 1) + (m + 2) + 0),
      Circuit.IsOver ElementaryGates C ∧
      (C.length : ℝ) ≤ 3988 * (n : ℝ) + 672 * ((M : ℝ) ^ ((3 : ℝ) / 2)) ∧
      ImplementsWithAncillaBorrowed (n + 1) (m + 2) 0
        (gateOfUnitary (ctrlOneBlock n (kernelMatrix w n))
          (ctrlOneBlock_mem_unitaryGroup (kernelMatrix_mem_unitaryGroup w hn hMn))) C := by
  intro M m
  have hK := w.pos_index
  have ht3 : oaaRounds w.l1Norm⁻¹ ≤ 3 :=
    oaaRounds_le_three_of_gt_quarter hamp (inv_le_one_of_one_le₀ (le_of_lt w.one_lt_l1Norm))
  obtain ⟨C1, hE1, hL1, hI1⟩ := lemma_c1QWT_general w hn hMn
  let castC : Fin ((n + 1) + (m + 1) + 1) ↪ Fin ((n + 1) + (m + 2) + 0) :=
    { toFun := fun i => ⟨i.val, by omega⟩
      inj' := fun a b h => Fin.ext (by simpa using congrArg Fin.val h) }
  let C : Circuit ((n + 1) + (m + 2) + 0) := circuitMapWires castC C1
  have hlen_nat : C.length ≤ 3956 * n + 672 * M + 32 := by
    rw [circuitMapWires_length]
    dsimp only [M] at hL1 ⊢
    have hmul : (2 * oaaRounds w.l1Norm⁻¹ + 1) * (125 * n + 24 * (2 * K) + 1) ≤
        7 * (125 * n + 24 * (2 * K) + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hlen_real : (C.length : ℝ) ≤ 3988 * (n : ℝ) + 672 * ((M : ℝ) ^ ((3 : ℝ) / 2)) := by
    have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by dsimp [M]; omega)
    have hM_le : (M : ℝ) ≤ (M : ℝ) ^ ((3 : ℝ) / 2) := by
      calc (M : ℝ) = (M : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (M : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hMge1 (by norm_num)
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hL_r : (C.length : ℝ) ≤ 3956 * (n : ℝ) + 672 * (M : ℝ) + 32 := by exact_mod_cast hlen_nat
    linarith
  refine ⟨C, circuitMapWires_isOver castC hE1, hlen_real, ?_⟩
  rw [implementsWithAncillaBorrowed_iff] at hI1 ⊢
  intro x g
  have hbij : Function.Bijective castC :=
    (Fintype.bijective_iff_injective_and_card castC).mpr ⟨castC.injective, by simp; omega⟩
  let eqv := Equiv.ofBijective castC hbij
  have hcomb : ∀ z : Fin (n + 1) → Bool,
      combineRegs z (fun _ : Fin (m + 2) => false) g ∘ castC =
        combineRegs z (fun _ : Fin (m + 1) => false) (fun _ : Fin 1 => false) := fun z => by
    funext i
    change combineRegs z (fun _ : Fin (m + 2) => false) g ⟨i.val, by omega⟩ =
      combineRegs z (fun _ : Fin (m + 1) => false) (fun _ : Fin 1 => false) i
    by_cases h1 : i.val < n + 1
    · rw [combineRegs_sys z _ g ⟨i.val, h1⟩]
      exact (combineRegs_sys z (fun _ : Fin (m + 1) => false) (fun _ : Fin 1 => false)
        ⟨i.val, h1⟩).symm
    · have hi1 : (⟨i.val, by omega⟩ : Fin ((n + 1) + (m + 2) + 0)) =
          ⟨(n + 1) + (⟨i.val - (n + 1), by omega⟩ : Fin (m + 2)).val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hi1, combineRegs_anc]
      by_cases h2 : i.val < (n + 1) + (m + 1)
      · have hi2 : i = ⟨(n + 1) + (⟨i.val - (n + 1), by omega⟩ : Fin (m + 1)).val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hi2, combineRegs_anc]
      · have hi2 : i = ⟨(n + 1) + (m + 1) + (⟨0, by omega⟩ : Fin 1).val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hi2, combineRegs_borr]
  rw [show C = circuitMapWires castC C1 from rfl, eval_circuitMapWires_ket, hcomb x]
  have hmat1 : ∀ y : Fin ((n + 1) + (m + 1) + 1) → Bool,
      (Circuit.matrix C1).1 y
        (combineRegs x (fun _ : Fin (m + 1) => false) (fun _ : Fin 1 => false)) =
      (Circuit.eval C1
        (ket (combineRegs x (fun _ : Fin (m + 1) => false) (fun _ : Fin 1 => false)))).ofLp y := by
    intro y
    symm
    rw [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct]
    refine (Finset.sum_eq_single
      (combineRegs x (fun _ : Fin (m + 1) => false) (fun _ : Fin 1 => false))
      (fun b _ hb => by rw [ket_apply, ite_eq_right_of_eq_false _ _ (eq_false hb), mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    rw [ket_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one]
  have hsymm_eq : ∀ y : Fin ((n + 1) + (m + 1) + 1) → Bool,
      (splitEquiv castC).symm
        (y, (splitEquiv castC (combineRegs x (fun _ : Fin (m + 2) => false) g)).2) =
        fun p => y (eqv.symm p) := fun y => by
    funext p
    have hp : p = castC (eqv.symm p) := (eqv.apply_symm_apply p).symm
    conv_lhs => rw [hp]
    rw [splitEquiv_symm_apply_wire]
  have hL_rew : (∑ y : Fin ((n + 1) + (m + 1) + 1) → Bool,
        (Circuit.matrix C1).1 y
          (combineRegs x (fun _ : Fin (m + 1) => false) (fun _ : Fin 1 => false)) •
          ket ((splitEquiv castC).symm
            (y, (splitEquiv castC (combineRegs x (fun _ : Fin (m + 2) => false) g)).2))) =
      ∑ y : Fin ((n + 1) + (m + 1) + 1) → Bool,
        (∑ y' : Fin (n + 1) → Bool,
          (gateOfUnitary (ctrlOneBlock n (kernelMatrix w n))
            (ctrlOneBlock_mem_unitaryGroup (kernelMatrix_mem_unitaryGroup w hn hMn))).1 y' x •
            ket (combineRegs y' (fun _ : Fin (m + 1) => false) (fun _ : Fin 1 => false))).ofLp y •
          ket (fun p => y (eqv.symm p)) :=
    Finset.sum_congr rfl fun y _ => by rw [hmat1 y, hI1 x (fun _ : Fin 1 => false), hsymm_eq y]
  rw [hL_rew]
  ext z
  have haux : ∀ {ι : Type} (s : Finset ι) (f : ι → Qubits ((n + 1) + (m + 2) + 0)),
      (∑ i ∈ s, f i).ofLp z = ∑ i ∈ s, (f i).ofLp z := by
    intro ι s f; classical
    refine Finset.induction_on s (by simp) fun a s ha ih => ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
  refine (haux (ι := Fin ((n + 1) + (m + 1) + 1) → Bool) Finset.univ _).trans ?_
  symm
  refine (haux (ι := Fin (n + 1) → Bool) Finset.univ _).trans ?_
  symm
  have hL_lp : (∑ y : Fin ((n + 1) + (m + 1) + 1) → Bool,
        ((∑ y' : Fin (n + 1) → Bool,
          (gateOfUnitary (ctrlOneBlock n (kernelMatrix w n))
            (ctrlOneBlock_mem_unitaryGroup (kernelMatrix_mem_unitaryGroup w hn hMn))).1 y' x •
            ket (combineRegs y' (fun _ : Fin (m + 1) => false) (fun _ : Fin 1 => false))).ofLp y •
          ket (fun p => y (eqv.symm p))).ofLp z) =
      ∑ y : Fin ((n + 1) + (m + 1) + 1) → Bool,
        (∑ y' : Fin (n + 1) → Bool,
          (gateOfUnitary (ctrlOneBlock n (kernelMatrix w n))
            (ctrlOneBlock_mem_unitaryGroup (kernelMatrix_mem_unitaryGroup w hn hMn))).1 y' x •
            ket (combineRegs y' (fun _ : Fin (m + 1) => false) (fun _ : Fin 1 => false))).ofLp y *
          (if z = fun p => y (eqv.symm p) then 1 else 0) :=
    Finset.sum_congr rfl fun y _ => by rw [PiLp.smul_apply, smul_eq_mul, ket_apply]
  have hR_lp : (∑ y : Fin (n + 1) → Bool,
        ((gateOfUnitary (ctrlOneBlock n (kernelMatrix w n))
            (ctrlOneBlock_mem_unitaryGroup (kernelMatrix_mem_unitaryGroup w hn hMn))).1 y x •
          ket (combineRegs y (fun _ : Fin (m + 2) => false) g)).ofLp z) =
      ∑ y : Fin (n + 1) → Bool,
        (gateOfUnitary (ctrlOneBlock n (kernelMatrix w n))
          (ctrlOneBlock_mem_unitaryGroup (kernelMatrix_mem_unitaryGroup w hn hMn))).1 y x *
          (if z = combineRegs y (fun _ : Fin (m + 2) => false) g then 1 else 0) :=
    Finset.sum_congr rfl fun y _ => by rw [PiLp.smul_apply, smul_eq_mul, ket_apply]
  rw [hL_lp, hR_lp]
  rw [Finset.sum_eq_single (z ∘ castC)]
  · have hback : z = fun p => (z ∘ castC) (eqv.symm p) := by
      funext p; exact (congrArg z (eqv.apply_symm_apply p)).symm
    rw [ite_eq_left_of_eq_true _ _ (eq_true hback), mul_one]
    have haux2 : ∀ (s : Finset (Fin (n + 1) → Bool))
        (f : (Fin (n + 1) → Bool) → Qubits ((n + 1) + (m + 1) + 1)),
        (∑ y ∈ s, f y).ofLp (z ∘ castC) = ∑ y ∈ s, (f y).ofLp (z ∘ castC) := by
      intro s f; classical
      refine Finset.induction_on s (by simp) fun a s ha ih => ?_
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
    refine (haux2 Finset.univ _).trans ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [PiLp.smul_apply, smul_eq_mul, ket_apply]
    have hiff :
        (z ∘ castC = combineRegs y (fun _ : Fin (m + 1) => false) (fun _ : Fin 1 => false)) ↔
          z = combineRegs y (fun _ : Fin (m + 2) => false) g := by
      rw [← hcomb y]
      exact ⟨fun h => funext fun p => by
        have := congrFun h (eqv.symm p)
        dsimp only [Function.comp_apply] at this
        rwa [show castC (eqv.symm p) = p from eqv.apply_symm_apply p] at this,
        fun h => by rw [h]⟩
    congr 1
    by_cases h : z = combineRegs y (fun _ : Fin (m + 2) => false) g
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h)),
        ite_eq_left_of_eq_true _ _ (eq_true h)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (hiff.mp h'))),
        ite_eq_right_of_eq_false _ _ (eq_false h)]
  · intro y _ hy
    have hne : z ≠ fun p => y (eqv.symm p) := fun h => hy (funext fun i => by
      have := congrFun h (castC i)
      simpa [eqv] using this.symm)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
  · simp

end Papers.arxiv_2309_09350
