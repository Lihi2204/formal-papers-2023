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

public import Papers.arxiv_2309_09350.PacketQWT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-Level QWT (`dQWT`, Theorem 2) and Concrete Non-Degenerate Witnesses (`arXiv:2309.09350`)

This module proves **Theorem 2** (Section 3 of Bagherimehrab and Aspuru-Guzik, `arXiv:2309.09350`)
for the `d`-level multi-level quantum wavelet transform `W_n^(d)`, together with the quadratic
worst-case corollary (`cor_dQWT_quadratic`, L151–152) and unconditional non-degenerate concrete
witnesses instantiating Theorems 1–3 and Section 4.3 Lemma 6 on the Haar (`M = 2`) and
Daubechies D4 (`M = 4`) orthogonal wavelet filters:

* **Theorem 2 (Multi-level QWT `W_n^(d)`)**: `theorem_dQWT_general`, `theorem_dQWT_bounded`, and
  `theorem_dQWT` (`⌈log₂ M⌉ + 2` clean ancillas, `0` borrowed qubits,
  `≤ 3976 d n + 689 d M^{3/2}` elementary gates under `1 / 4 < 1 / h`).
* **Worst-case quadratic corollary (L151–152)**: `cor_dQWT_quadratic`.
* **Concrete non-degenerate witnesses**: `haarFilter_inv_l1Norm_gt_quarter`,
  `daubechies4Filter_inv_l1Norm_gt_quarter`, `witness_1QWT_daubechies4`,
  `witness_c1QWT_daubechies4`, `witness_dQWT_daubechies4`, `witness_pQWT_daubechies4`,
  `witness_dQWT_haar`.

## Main definitions

* `dLevelEmb`: wire embedding for level `s ≥ 1` of the multi-level QWT (`Λ_0^s(W_{n-s})`).

## Main results

* `theorem_dQWT_general`, `theorem_dQWT_bounded`, `theorem_dQWT`: Theorem 2 (`dQWT`).
* `cor_dQWT_quadratic`: worst-case `O(n²)` scaling when `d ≤ n`.
* `witness_1QWT_daubechies4`, `witness_c1QWT_daubechies4`, `witness_dQWT_daubechies4`,
  `witness_pQWT_daubechies4`, `witness_dQWT_haar`: joint non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2309_09350

open Cslib.Quantum Cslib.Quantum.GateCode Matrix Finset

/-! ### Multi-level QWT (`dQWT`, Section 3, Theorem 2 of `arXiv:2309.09350`) -/

/-- Wire embedding for level `s` (`1 ≤ s < n`) of the multi-level QWT: maps the `n - s` target
system qubits to `0 .. n - s - 1`, the `1` control qubit to the flag ancilla `n + m + 1`, the
`m + 1` clean ancillas to `n .. n + m`, and the `1` dirty borrowed qubit to the top system qubit
`n - 1` (disjoint from `0 .. n - s - 1` because `1 ≤ s`). -/
def dLevelEmb (n m s : ℕ) (hs1 : 1 ≤ s) (hsn : s < n) :
    Fin (((n - s) + 1) + (m + 1) + 1) ↪ Fin (n + (m + 2) + 0) where
  toFun i :=
    if _ : i.val < n - s then ⟨i.val, by omega⟩
    else if _ : i.val = n - s then ⟨n + (m + 1), by omega⟩
    else if _ : i.val < (n - s) + 1 + (m + 1) then ⟨n + (i.val - ((n - s) + 1)), by omega⟩
    else ⟨n - 1, by omega⟩
  inj' a b h := by
    have ha := a.isLt; have hb := b.isLt
    have hv := congrArg Fin.val h; dsimp only at hv
    apply Fin.ext
    by_cases ha1 : a.val < n - s <;> by_cases hb1 : b.val < n - s
    · simp only [ha1, hb1, ↓reduceDIte] at hv; exact hv
    · simp only [ha1, hb1, ↓reduceDIte] at hv; split_ifs at hv <;> (dsimp only at hv; omega)
    · simp only [ha1, hb1, ↓reduceDIte] at hv; split_ifs at hv <;> (dsimp only at hv; omega)
    · simp only [ha1, hb1, ↓reduceDIte] at hv
      by_cases ha2 : a.val = n - s <;> by_cases hb2 : b.val = n - s
      · omega
      · simp only [ha2, hb2, ↓reduceDIte] at hv; split_ifs at hv <;> (dsimp only at hv; omega)
      · simp only [ha2, hb2, ↓reduceDIte] at hv; split_ifs at hv <;> (dsimp only at hv; omega)
      · simp only [ha2, hb2, ↓reduceDIte] at hv
        by_cases ha3 : a.val < (n - s) + 1 + (m + 1) <;>
          by_cases hb3 : b.val < (n - s) + 1 + (m + 1)
        · simp only [ha3, hb3, ↓reduceDIte] at hv; omega
        · simp only [ha3, hb3, ↓reduceDIte] at hv; omega
        · simp only [ha3, hb3, ↓reduceDIte] at hv; omega
        · omega

theorem dLevelEmb_apply (n m s : ℕ) (hs1 : 1 ≤ s) (hsn : s < n)
    (i : Fin (((n - s) + 1) + (m + 1) + 1)) :
    dLevelEmb n m s hs1 hsn i =
      if _ : i.val < n - s then ⟨i.val, by omega⟩
      else if _ : i.val = n - s then ⟨n + (m + 1), by omega⟩
      else if _ : i.val < (n - s) + 1 + (m + 1) then ⟨n + (i.val - ((n - s) + 1)), by omega⟩
      else ⟨n - 1, by omega⟩ := by
  rfl

private theorem dLevelEmb_sys (n m s : ℕ) (hs1 : 1 ≤ s) (hsn : s < n) (i : Fin (n - s)) :
    dLevelEmb n m s hs1 hsn ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
  rw [dLevelEmb_apply]; simp [i.isLt]

private theorem dLevelEmb_ctrl (n m s : ℕ) (hs1 : 1 ≤ s) (hsn : s < n) :
    dLevelEmb n m s hs1 hsn ⟨n - s, by omega⟩ = ⟨n + (m + 1), by omega⟩ := by
  rw [dLevelEmb_apply]; simp

private theorem dLevelEmb_anc (n m s : ℕ) (hs1 : 1 ≤ s) (hsn : s < n) (j : Fin (m + 1)) :
    dLevelEmb n m s hs1 hsn ⟨((n - s) + 1) + j.val, by omega⟩ = ⟨n + j.val, by omega⟩ := by
  rw [dLevelEmb_apply]
  have h1 : ¬ (((n - s) + 1) + j.val < n - s) := by omega
  have h2 : ¬ (((n - s) + 1) + j.val = n - s) := by omega
  have h3 : ((n - s) + 1) + j.val < (n - s) + 1 + (m + 1) := by omega
  simp only [h1, h2, h3, ↓reduceDIte]
  exact Fin.ext (by dsimp; omega)

private theorem dLevelEmb_borr (n m s : ℕ) (hs1 : 1 ≤ s) (hsn : s < n) :
    dLevelEmb n m s hs1 hsn ⟨((n - s) + 1) + (m + 1) + (⟨0, by omega⟩ : Fin 1).val, by omega⟩ =
      ⟨n - 1, by omega⟩ := by
  rw [dLevelEmb_apply]
  have h1 : ¬ (((n - s) + 1) + (m + 1) < n - s) := by omega
  have h2 : ¬ (((n - s) + 1) + (m + 1) = n - s) := by omega
  have h3 : ¬ (((n - s) + 1) + (m + 1) < (n - s) + 1 + (m + 1)) := by omega
  simp only [Nat.add_zero, h1, h2, h3, ↓reduceDIte]

private theorem multilevelQWTProd_mem_unitaryGroup {K n : ℕ} (w : WaveletFilter K)
    (d : ℕ) (hdn : d ≤ n) (hMd : 2 * K ≤ 2 ^ (n - d + 1)) :
    ∀ (r : ℕ) (hrd : r ≤ d),
      multilevelQWTProd w n r (le_trans hrd hdn) ∈ unitaryGroup (Fin (2 ^ n)) ℂ
  | 0, _ => by rw [multilevelQWTProd_zero]; exact one_mem _
  | r + 1, hrd => by
    rw [multilevelQWTProd_succ]
    have hMr : 2 * K ≤ 2 ^ (n - r) :=
      le_trans hMd (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hstep := castPowMatrix_mem_unitaryGroup (show r + (n - r) = n by omega)
      (ctrlZeroBlock_mem_unitaryGroup (s := r)
        (kernelMatrix_mem_unitaryGroup w (by omega) hMr))
    exact Submonoid.mul_mem _ hstep (multilevelQWTProd_mem_unitaryGroup w d hdn hMd r (by omega))

private theorem dLevel_zero_implements {K n : ℕ} (w : WaveletFilter K)
    (hn : 1 ≤ n) (hMn : 2 * K ≤ 2 ^ n) :
    let M := 2 * K
    let m := clogTwo M
    let t := oaaRounds w.l1Norm⁻¹
    ∃ C : Circuit (n + (m + 2) + 0),
      Circuit.IsOver ElementaryGates C ∧
      C.length ≤ (2 * t + 1) * (125 * n + 24 * M + 1) + 114 * n + 1 ∧
      ImplementsWithAncillaBorrowed n (m + 2) 0
        (gateOfUnitary
          (castPowMatrix (show 0 + n = n by omega) (ctrlZeroBlock 0 n (kernelMatrix w n)))
          (castPowMatrix_mem_unitaryGroup _
            (ctrlZeroBlock_mem_unitaryGroup (kernelMatrix_mem_unitaryGroup w hn hMn)))) C := by
  intro M m t
  obtain ⟨_, C0, _, hE0, hL0, hI0⟩ := theorem_1QWT_general w hn hMn
  let emb : Fin (n + (m + 1) + 0) ↪ Fin (n + (m + 2) + 0) :=
    { toFun := fun i => ⟨i.val, by omega⟩
      inj' := fun a b h => Fin.ext (by simpa using congrArg Fin.val h) }
  let C : Circuit (n + (m + 2) + 0) := circuitMapWires emb C0
  refine ⟨C, circuitMapWires_isOver emb hE0, by rw [circuitMapWires_length]; exact hL0, ?_⟩
  rw [implementsWithAncillaBorrowed_iff] at hI0 ⊢
  intro x g
  set st := combineRegs x (fun _ : Fin (m + 2) => false) g
  have hcomp : st ∘ emb =
      combineRegs x (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false) := by
    funext i
    change st ⟨i.val, by omega⟩ =
      combineRegs x (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false) i
    by_cases hi : i.val < n
    · dsimp only [st]
      rw [combineRegs_sys x _ g ⟨i.val, hi⟩]
      exact (combineRegs_sys x _ _ ⟨i.val, hi⟩).symm
    · have h1 : (⟨i.val, by omega⟩ : Fin (n + (m + 2) + 0)) =
          ⟨n + (⟨i.val - n, by omega⟩ : Fin (m + 2)).val, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : i = ⟨n + (⟨i.val - n, by omega⟩ : Fin (m + 1)).val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      dsimp only [st]
      rw [h1, combineRegs_anc]
      conv_rhs => rw [h2]
      rw [combineRegs_anc]
  have hC0_eval := hI0 x (fun _ : Fin 0 => false)
  have hC0_mat : ∀ z : Fin (n + (m + 1) + 0) → Bool,
      (Circuit.matrix C0).1 z
        (combineRegs x (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false)) =
      if ∀ j : Fin (m + 1), z ⟨n + j.val, by omega⟩ = false then
        (gateOfUnitary (kernelMatrix w n) (kernelMatrix_mem_unitaryGroup w hn hMn)).1
          (fun i : Fin n => z ⟨i.val, by omega⟩) x
      else 0 := fun z => by
    have hev := congrFun (congrArg WithLp.ofLp hC0_eval) z
    have hL : (Circuit.eval C0
          (ket (combineRegs x (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false)))).ofLp z =
        (Circuit.matrix C0).1 z
          (combineRegs x (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false)) := by
      rw [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct]
      refine (Finset.sum_eq_single
        (combineRegs x (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false))
        (fun b _ hb => by rw [ket_apply, ite_eq_right_of_eq_false _ _ (eq_false hb), mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)).trans ?_
      rw [ket_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one]
    rw [hL] at hev; rw [hev]
    have haux : ∀ (S : Finset (Fin n → Bool))
        (f : (Fin n → Bool) → Qubits (n + (m + 1) + 0)),
        (∑ y ∈ S, f y).ofLp z = ∑ y ∈ S, (f y).ofLp z := by
      intro S f; classical
      refine Finset.induction_on S (by simp) fun a S ha ih => ?_
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
    refine (haux Finset.univ _).trans ?_
    by_cases hanc : ∀ j : Fin (m + 1), z ⟨n + j.val, by omega⟩ = false
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hanc)]
      refine (Finset.sum_eq_single (fun i : Fin n => z ⟨i.val, by omega⟩)
        (fun y _ hy => by
          have hne : z ≠ combineRegs y (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false) := by
            intro heq; apply hy; funext i; rw [heq]; exact (combineRegs_sys y _ _ i).symm
          rw [PiLp.smul_apply, smul_eq_mul, ket_apply,
            ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)).trans ?_
      have hz_eq : combineRegs (fun i : Fin n => z ⟨i.val, by omega⟩)
          (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false) = z := by
        funext p
        by_cases hp : p.val < n
        · exact combineRegs_sys _ _ _ ⟨p.val, hp⟩
        · have hp_eq : p = ⟨n + (⟨p.val - n, by omega⟩ : Fin (m + 1)).val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hp_eq, combineRegs_anc, hanc]
      rw [PiLp.smul_apply, smul_eq_mul, ket_apply,
        ite_eq_left_of_eq_true _ _ (eq_true hz_eq.symm), mul_one]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hanc)]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hne : z ≠ combineRegs y (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false) := by
        intro heq; apply hanc; intro j; rw [heq]; exact combineRegs_anc y _ _ j
      rw [PiLp.smul_apply, smul_eq_mul, ket_apply,
        ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
  rw [show C = circuitMapWires emb C0 from rfl, eval_circuitMapWires_ket, hcomp]
  have hL_rew : (∑ z : Fin (n + (m + 1) + 0) → Bool,
        (Circuit.matrix C0).1 z
          (combineRegs x (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false)) •
          ket ((splitEquiv emb).symm (z, (splitEquiv emb st).2))) =
      ∑ z : Fin (n + (m + 1) + 0) → Bool,
        (if ∀ j : Fin (m + 1), z ⟨n + j.val, by omega⟩ = false then
          (gateOfUnitary (kernelMatrix w n) (kernelMatrix_mem_unitaryGroup w hn hMn)).1
            (fun i : Fin n => z ⟨i.val, by omega⟩) x
        else 0) • ket ((splitEquiv emb).symm (z, (splitEquiv emb st).2)) :=
    Finset.sum_congr rfl fun z _ => by rw [hC0_mat z]
  rw [hL_rew]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun z : Fin (n + (m + 1) + 0) → Bool => ∀ j : Fin (m + 1), z ⟨n + j.val, by omega⟩ = false)]
  have hzeroL : (∑ z ∈ Finset.univ.filter (fun z : Fin (n + (m + 1) + 0) → Bool =>
      ¬ ∀ j : Fin (m + 1), z ⟨n + j.val, by omega⟩ = false),
      (if ∀ j : Fin (m + 1), z ⟨n + j.val, by omega⟩ = false then
        (gateOfUnitary (kernelMatrix w n) (kernelMatrix_mem_unitaryGroup w hn hMn)).1
          (fun i : Fin n => z ⟨i.val, by omega⟩) x
      else 0) • ket ((splitEquiv emb).symm (z, (splitEquiv emb st).2))) = 0 := by
    refine Finset.sum_eq_zero fun z hz => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [ite_eq_right_of_eq_false _ _ (eq_false hz), zero_smul]
  conv_lhs => rw [hzeroL, add_zero]
  symm
  refine Finset.sum_nbij
    (fun y => combineRegs y (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false))
    (fun y _ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro j; exact combineRegs_anc _ _ _ j)
    (fun y₁ _ y₂ _ heq => funext fun i => by
      have h1 := congrFun heq ⟨i.val, by omega⟩
      dsimp only at h1
      rwa [combineRegs_sys _ _ _ i, combineRegs_sys _ _ _ i] at h1)
    (fun z hz => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨fun i => z ⟨i.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      funext p
      dsimp only
      by_cases hp : p.val < n
      · exact combineRegs_sys _ _ _ ⟨p.val, hp⟩
      · have hp_eq : p = ⟨n + (⟨p.val - n, by omega⟩ : Fin (m + 1)).val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hp_eq, combineRegs_anc, hz])
    (fun y _ => by
      have hanc : ∀ j : Fin (m + 1),
          combineRegs y (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false)
            ⟨n + j.val, by omega⟩ = false := fun j => combineRegs_anc _ _ _ j
      rw [ite_eq_left_of_eq_true _ _ (eq_true hanc)]
      congr 1
      · rw [gateOfUnitary_coe, gateOfUnitary_coe, ofFinMatrix_apply, ofFinMatrix_apply,
          castPowMatrix_apply, ctrlZeroBlock_apply]
        have hy_lt : (Fin.cast (congrArg (2 ^ ·) (show 0 + n = n by omega).symm)
            (bitsEquivFin n y)).val < 2 ^ n := (bitsEquivFin n y).isLt
        have hx_lt : (Fin.cast (congrArg (2 ^ ·) (show 0 + n = n by omega).symm)
            (bitsEquivFin n x)).val < 2 ^ n := (bitsEquivFin n x).isLt
        simp only [hy_lt, hx_lt, ↓reduceDIte]
        congr 1
        apply Fin.ext; dsimp only
        rw [Fin.val_cast, bitsEquivFin_apply_val, bitsEquivFin_apply_val]
        congr 1; funext i; exact (combineRegs_sys y _ _ i).symm
      · congr 1
        funext p
        by_cases hp : p.val < n + (m + 1)
        · have hp_eq : p = emb ⟨p.val, hp⟩ := Fin.ext rfl
          conv_rhs => rw [hp_eq]
          rw [splitEquiv_symm_apply_wire]
          by_cases h1 : p.val < n
          · rw [combineRegs_sys y _ g ⟨p.val, h1⟩, combineRegs_sys y _ _ ⟨p.val, h1⟩]
          · have h2 : p = ⟨n + (⟨p.val - n, by omega⟩ : Fin (m + 2)).val, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have h3 : (⟨p.val, hp⟩ : Fin (n + (m + 1) + 0)) =
                ⟨n + (⟨p.val - n, by omega⟩ : Fin (m + 1)).val, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            conv_lhs => rw [h2]
            conv_rhs => rw [h3]
            rw [combineRegs_anc, combineRegs_anc]
        · have hnot : ¬ ∃ i : Fin (n + (m + 1) + 0), emb i = p := by
            rintro ⟨i, hi⟩
            have hval : i.val = p.val := congrArg Fin.val hi
            have := i.isLt; omega
          rw [splitEquiv_symm_apply_of_not _ _ _ p hnot, splitEquiv_apply_snd]
          have h2 : p = ⟨n + (⟨m + 1, by omega⟩ : Fin (m + 2)).val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          dsimp only [st]
          rw [h2, combineRegs_anc, combineRegs_anc])

private theorem dLevel_succ_implements {K n s : ℕ} (w : WaveletFilter K)
    (hs1 : 1 ≤ s) (hsn : s < n) (hMs : 2 * K ≤ 2 ^ (n - s)) :
    let M := 2 * K
    let m := clogTwo M
    let t := oaaRounds w.l1Norm⁻¹
    ∃ C : Circuit (n + (m + 2) + 0),
      Circuit.IsOver ElementaryGates C ∧
      C.length ≤ 20 * s + 2 + 4 * ((2 * t + 1) * (125 * (n - s) + 24 * M + 1) + 114 * (n - s) + 1) ∧
      ImplementsWithAncillaBorrowed n (m + 2) 0
        (gateOfUnitary
          (castPowMatrix (show s + (n - s) = n by omega)
            (ctrlZeroBlock s (n - s) (kernelMatrix w (n - s))))
          (castPowMatrix_mem_unitaryGroup _
            (ctrlZeroBlock_mem_unitaryGroup (kernelMatrix_mem_unitaryGroup w (by omega) hMs))))
        C := by
  intro M m t
  set N := n + (m + 2) + 0
  let k := n - s
  let flag := n + (m + 1)
  let top : List ℕ := (List.range s).map (fun j => k + j)
  have htop_len : top.length = s := by simp [top]
  have htop_mem : ∀ q, q ∈ top ↔ k ≤ q ∧ q < n := fun q => by
    simp only [top, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨q - k, by omega, by omega⟩
  have htop_nd : top.Nodup :=
    List.nodup_range.map fun a b h => by omega
  have htop_lt : ∀ q ∈ top, q < N := fun q hq => by
    have := (htop_mem q).mp hq; dsimp [N]; omega
  have hnd_mct : (flag :: 0 :: top).Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, htop_nd⟩
    · simp only [List.mem_cons, htop_mem, not_or]; dsimp [flag, k]; omega
    · rw [htop_mem]; dsimp [k]; omega
  have hlt_mct : ∀ q ∈ flag :: 0 :: top, q < N := by
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | hq
    · dsimp [flag, N]; omega
    · dsimp [N]; omega
    · exact htop_lt q hq
  let flagCodes : List GateCode :=
    notLayerCodes top ++ mctOneBorrAny top 0 flag ++ notLayerCodes top
  have hflag_cl : IsClassical N flagCodes := by
    intro g hg
    simp only [flagCodes, List.mem_append] at hg
    rcases hg with (h | h) | h
    · exact notLayerCodes_isClassical htop_lt g h
    · exact mctOneBorrAny_isClassical hnd_mct hlt_mct g h
    · exact notLayerCodes_isClassical htop_lt g h
  have hflag_len : flagCodes.length ≤ 10 * s + 1 := by
    dsimp only [flagCodes]
    simp only [List.length_append, notLayerCodes_length, htop_len]
    have hmct := mctOneBorrAny_length top 0 flag
    rw [htop_len] at hmct; omega
  have hflag_run : ∀ u : Fin N → Bool,
      classicalRun flagCodes u =
        Function.update u ⟨flag, by dsimp [flag, N]; omega⟩
          (u ⟨flag, by dsimp [flag, N]; omega⟩ ^^
            decide (∀ j : Fin s, u ⟨k + j.val, by dsimp [k, N]; omega⟩ = false)) := fun u => by
    have hnot_fn : ∀ v : Fin N → Bool,
        classicalRun (notLayerCodes top) v = fun i => if i.val ∈ top then !v i else v i :=
      fun v => funext fun p => classicalRun_notLayerCodes htop_nd htop_lt v p
    dsimp only [flagCodes]
    rw [classicalRun_append, classicalRun_append, hnot_fn,
      classicalRun_mctOneBorrAny hnd_mct hlt_mct, hnot_fn]
    have hflag_ntop : flag ∉ top := by rw [htop_mem]; dsimp [flag, k]; omega
    have hall_eq : top.all (readBit (fun i : Fin N => if i.val ∈ top then !u i else u i)) =
        decide (∀ j : Fin s, u ⟨k + j.val, by dsimp [k, N]; omega⟩ = false) := by
      rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
      constructor
      · intro h j
        have hmem : k + j.val ∈ top := (htop_mem _).mpr (by dsimp [k]; omega)
        have hj := h (k + j.val) hmem
        rw [readBit_of_lt _ (by dsimp [k, N]; omega)] at hj
        simp only [hmem, ↓reduceIte, Bool.not_eq_true'] at hj
        exact hj
      · intro h q hq
        obtain ⟨h1, h2⟩ := (htop_mem q).mp hq
        rw [readBit_of_lt _ (by dsimp [N]; omega)]
        simp only [hq, ↓reduceIte, Bool.not_eq_true']
        have hj := h ⟨q - k, by dsimp [k]; omega⟩
        have hqeq : (⟨k + (q - k), by dsimp [k, N]; omega⟩ : Fin N) = ⟨q, by dsimp [N]; omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [hqeq] at hj
    funext p
    by_cases hpf : p = ⟨flag, by dsimp [flag, N]; omega⟩
    · subst hpf
      simp only [hflag_ntop, ↓reduceIte, Function.update_self, hall_eq]
    · rw [Function.update_of_ne hpf, Function.update_of_ne hpf]
      by_cases hpt : p.val ∈ top
      · simp [hpt]
      · simp [hpt]
  obtain ⟨Cc, hEc, hLc, hIc⟩ := lemma_c1QWT_general w (by omega : 1 ≤ k) hMs
  let emb := dLevelEmb n m s hs1 hsn
  let Cflag : Circuit N := Circuit.ofCodes N flagCodes
  let Cmid : Circuit N := circuitMapWires emb Cc
  let C : Circuit N := Cflag ++ Cmid ++ Cflag
  have hEflag : Circuit.IsOver ElementaryGates Cflag := fun g hg =>
    cliffordToffoli_subset_elementary (classical_subset_cliffordToffoli
      (isOver_ofCodes_classical hflag_cl g hg))
  have hE : Circuit.IsOver ElementaryGates C := by
    intro g hg
    simp only [C, List.mem_append] at hg
    rcases hg with (h | h) | h
    · exact hEflag g h
    · exact circuitMapWires_isOver emb hEc g h
    · exact hEflag g h
  have hlen : C.length ≤
      20 * s + 2 + 4 * ((2 * t + 1) * (125 * k + 24 * M + 1) + 114 * k + 1) := by
    simp only [C, Cflag, Cmid, List.length_append, circuitMapWires_length]
    have hfl : (Circuit.ofCodes N flagCodes).length ≤ flagCodes.length :=
      List.length_filterMap_le _ _
    dsimp only [M, t, k] at hLc ⊢
    omega
  refine ⟨C, hE, hlen, ?_⟩
  rw [implementsWithAncillaBorrowed_iff] at hIc ⊢
  intro x g
  set st := combineRegs x (fun _ : Fin (m + 2) => false) g
  have hst_flag : st ⟨flag, by dsimp [flag, N]; omega⟩ = false := by
    dsimp only [st, flag]
    exact combineRegs_anc x (fun _ : Fin (m + 2) => false) g ⟨m + 1, by omega⟩
  have htop_st : (∀ j : Fin s, st ⟨k + j.val, by dsimp [k, N]; omega⟩ = false) ↔
      (∀ j : Fin s, x ⟨k + j.val, by dsimp [k]; omega⟩ = false) := by
    refine forall_congr' fun j => ?_
    dsimp only [st]
    rw [combineRegs_sys x _ g ⟨k + j.val, by dsimp [k]; omega⟩]
  let isAllZero : Bool := decide (∀ j : Fin s, x ⟨k + j.val, by dsimp [k]; omega⟩ = false)
  let st1 : Fin N → Bool := Function.update st ⟨flag, by dsimp [flag, N]; omega⟩ isAllZero
  have hstep1 : Circuit.eval Cflag (ket st) = ket st1 := by
    rw [show Cflag = Circuit.ofCodes N flagCodes from rfl, Circuit.eval_ofCodes_ket hflag_cl,
      hflag_run st, hst_flag, Bool.false_xor]
    congr 1; funext p
    by_cases hp : p = ⟨flag, by dsimp [flag, N]; omega⟩
    · subst hp; simp only [st1, Function.update_self, isAllZero, decide_eq_decide]; exact htop_st
    · simp [st1, Function.update_of_ne hp]
  rw [show C = Cflag ++ Cmid ++ Cflag from rfl, Circuit.eval_append, Circuit.eval_append, hstep1]
  let xctrl : Fin (k + 1) → Bool := fun i =>
    if hi : i.val < k then x ⟨i.val, by omega⟩ else isAllZero
  let gborr : Fin 1 → Bool := fun _ => x ⟨n - 1, by omega⟩
  have hcomp1 : st1 ∘ emb = combineRegs xctrl (fun _ : Fin (m + 1) => false) gborr := by
    funext i
    dsimp only [Function.comp_apply, emb]
    by_cases h1 : i.val < k
    · have hi_eq : i = ⟨(⟨i.val, h1⟩ : Fin k).val, by omega⟩ := Fin.ext rfl
      rw [hi_eq, dLevelEmb_sys, combineRegs_sys xctrl _ _ ⟨i.val, by omega⟩]
      have hne : (⟨i.val, by omega⟩ : Fin N) ≠ ⟨flag, by dsimp [flag, N]; omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp [flag, k] at this; omega
      simp only [st1, Function.update_of_ne hne, st, xctrl, h1, ↓reduceDIte]
      exact combineRegs_sys x _ g ⟨i.val, by omega⟩
    · by_cases h2 : i.val = k
      · have hi_eq : i = ⟨k, by omega⟩ := Fin.ext h2
        rw [hi_eq, dLevelEmb_ctrl]
        dsimp only [st1, flag]
        rw [Function.update_self, combineRegs_sys xctrl _ _ ⟨k, by omega⟩]
        simp [xctrl]
      · by_cases h3 : i.val < k + 1 + (m + 1)
        · have hi_eq : i = ⟨(k + 1) + (⟨i.val - (k + 1), by omega⟩ : Fin (m + 1)).val,
              by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi_eq, dLevelEmb_anc, combineRegs_anc]
          have hne : (⟨n + (i.val - (k + 1)), by omega⟩ : Fin N) ≠
              ⟨flag, by dsimp [flag, N]; omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp [flag] at this; omega
          simp only [st1, Function.update_of_ne hne, st]
          exact combineRegs_anc x (fun _ : Fin (m + 2) => false) g ⟨i.val - (k + 1), by omega⟩
        · have hi_eq : i = ⟨(k + 1) + (m + 1) + (⟨0, by omega⟩ : Fin 1).val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hi_eq, dLevelEmb_borr, combineRegs_borr]
          have hne : (⟨n - 1, by omega⟩ : Fin N) ≠ ⟨flag, by dsimp [flag, N]; omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp [flag] at this; omega
          simp only [st1, Function.update_of_ne hne, st, gborr]
          exact combineRegs_sys x _ g ⟨n - 1, by omega⟩
  have hCc_eval := hIc xctrl gborr
  have hCc_mat : ∀ z : Fin ((k + 1) + (m + 1) + 1) → Bool,
      (Circuit.matrix Cc).1 z (combineRegs xctrl (fun _ : Fin (m + 1) => false) gborr) =
      if (∀ j : Fin (m + 1), z ⟨(k + 1) + j.val, by omega⟩ = false) ∧
          z ⟨(k + 1) + (m + 1), by omega⟩ = gborr ⟨0, by omega⟩ then
        (gateOfUnitary (ctrlOneBlock k (kernelMatrix w k))
          (ctrlOneBlock_mem_unitaryGroup (kernelMatrix_mem_unitaryGroup w (by omega) hMs))).1
          (fun i : Fin (k + 1) => z ⟨i.val, by omega⟩) xctrl
      else 0 := fun z => by
    have hev := congrFun (congrArg WithLp.ofLp hCc_eval) z
    have hL : (Circuit.eval Cc
          (ket (combineRegs xctrl (fun _ : Fin (m + 1) => false) gborr))).ofLp z =
        (Circuit.matrix Cc).1 z (combineRegs xctrl (fun _ : Fin (m + 1) => false) gborr) := by
      rw [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct]
      refine (Finset.sum_eq_single (combineRegs xctrl (fun _ : Fin (m + 1) => false) gborr)
        (fun b _ hb => by rw [ket_apply, ite_eq_right_of_eq_false _ _ (eq_false hb), mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)).trans ?_
      rw [ket_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one]
    rw [hL] at hev; rw [hev]
    have haux : ∀ (S : Finset (Fin (k + 1) → Bool))
        (f : (Fin (k + 1) → Bool) → Qubits ((k + 1) + (m + 1) + 1)),
        (∑ y ∈ S, f y).ofLp z = ∑ y ∈ S, (f y).ofLp z := by
      intro S f; classical
      refine Finset.induction_on S (by simp) fun a S ha ih => ?_
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
    refine (haux Finset.univ _).trans ?_
    by_cases hcond : (∀ j : Fin (m + 1), z ⟨(k + 1) + j.val, by omega⟩ = false) ∧
        z ⟨(k + 1) + (m + 1), by omega⟩ = gborr ⟨0, by omega⟩
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      refine (Finset.sum_eq_single (fun i : Fin (k + 1) => z ⟨i.val, by omega⟩)
        (fun y _ hy => by
          have hne : z ≠ combineRegs y (fun _ : Fin (m + 1) => false) gborr := by
            intro heq; apply hy; funext i; rw [heq]; exact (combineRegs_sys y _ _ i).symm
          rw [PiLp.smul_apply, smul_eq_mul, ket_apply,
            ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)).trans ?_
      have hz_eq : combineRegs (fun i : Fin (k + 1) => z ⟨i.val, by omega⟩)
          (fun _ : Fin (m + 1) => false) gborr = z := by
        funext p
        by_cases hp : p.val < k + 1
        · exact combineRegs_sys _ _ _ ⟨p.val, hp⟩
        · by_cases hp2 : p.val < (k + 1) + (m + 1)
          · have hp_eq : p = ⟨(k + 1) + (⟨p.val - (k + 1), by omega⟩ : Fin (m + 1)).val,
                by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hp_eq, combineRegs_anc, hcond.1]
          · have hp_eq : p = ⟨(k + 1) + (m + 1) + (⟨0, by omega⟩ : Fin 1).val, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hp_eq, combineRegs_borr]; exact hcond.2.symm
      rw [PiLp.smul_apply, smul_eq_mul, ket_apply,
        ite_eq_left_of_eq_true _ _ (eq_true hz_eq.symm), mul_one]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hne : z ≠ combineRegs y (fun _ : Fin (m + 1) => false) gborr := by
        intro heq; apply hcond; refine ⟨fun j => ?_, ?_⟩
        · rw [heq]; exact combineRegs_anc y _ _ j
        · rw [heq]
          exact combineRegs_borr y (fun _ : Fin (m + 1) => false) gborr ⟨0, by omega⟩
      rw [PiLp.smul_apply, smul_eq_mul, ket_apply,
        ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
  rw [show Cmid = circuitMapWires emb Cc from rfl, eval_circuitMapWires_ket, hcomp1, map_sum]
  have hmid_rew : (∑ z : Fin ((k + 1) + (m + 1) + 1) → Bool,
        Circuit.eval Cflag
          ((Circuit.matrix Cc).1 z (combineRegs xctrl (fun _ : Fin (m + 1) => false) gborr) •
            ket ((splitEquiv emb).symm (z, (splitEquiv emb st1).2)))) =
      ∑ z : Fin ((k + 1) + (m + 1) + 1) → Bool,
        (if (∀ j : Fin (m + 1), z ⟨(k + 1) + j.val, by omega⟩ = false) ∧
            z ⟨(k + 1) + (m + 1), by omega⟩ = gborr ⟨0, by omega⟩ then
          (gateOfUnitary (ctrlOneBlock k (kernelMatrix w k))
            (ctrlOneBlock_mem_unitaryGroup (kernelMatrix_mem_unitaryGroup w (by omega) hMs))).1
            (fun i : Fin (k + 1) => z ⟨i.val, by omega⟩) xctrl
        else 0) •
          ket (classicalRun flagCodes ((splitEquiv emb).symm (z, (splitEquiv emb st1).2))) :=
    Finset.sum_congr rfl fun z _ => by
      rw [map_smul, hCc_mat z, show Cflag = Circuit.ofCodes N flagCodes from rfl,
        Circuit.eval_ofCodes_ket hflag_cl]
  rw [hmid_rew]
  cases hall : isAllZero
  · -- Top `s` bits NOT all zero: `xctrl ⟨k, _⟩ = false`, so `ctrlOneBlock` acts as identity.
    have hnot_all : ¬ ∀ j : Fin s, x ⟨k + j.val, by dsimp [k]; omega⟩ = false :=
      of_decide_eq_false hall
    have hx_ge : ¬ bitsToNat x < 2 ^ k := by
      rw [bitsToNat_lt_pow_iff (show s + k = n by dsimp [k]; omega)]; exact hnot_all
    have hxctrl_lt : bitsToNat xctrl < 2 ^ k := by
      rw [bitsToNat_succ_last (n := k)]
      have hlast : xctrl (Fin.last k) = false := by simp [xctrl, hall]
      rw [hlast]; simp [bitsToNat_lt]
    refine (Finset.sum_eq_single (combineRegs xctrl (fun _ : Fin (m + 1) => false) gborr)
      (fun z _ hz => by
        by_cases hcond : (∀ j : Fin (m + 1), z ⟨(k + 1) + j.val, by omega⟩ = false) ∧
            z ⟨(k + 1) + (m + 1), by omega⟩ = gborr ⟨0, by omega⟩
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), gateOfUnitary_coe, ofFinMatrix_apply,
            ctrlOneBlock_apply]
          have hne_sys : (fun i : Fin (k + 1) => z ⟨i.val, by omega⟩) ≠ xctrl := by
            intro hsys; apply hz; funext p
            by_cases hp : p.val < k + 1
            · rw [combineRegs_sys _ _ _ ⟨p.val, hp⟩]; exact congrFun hsys ⟨p.val, hp⟩
            · by_cases hp2 : p.val < (k + 1) + (m + 1)
              · have hp_eq : p = ⟨(k + 1) + (⟨p.val - (k + 1), by omega⟩ : Fin (m + 1)).val,
                    by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hp_eq, combineRegs_anc, hcond.1]
              · have hp_eq : p = ⟨(k + 1) + (m + 1) + (⟨0, by omega⟩ : Fin 1).val, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hp_eq, combineRegs_borr]; exact hcond.2
          by_cases hzlt : bitsToNat (fun i : Fin (k + 1) => z ⟨i.val, by omega⟩) < 2 ^ k
          · simp [hzlt, hne_sys]
          · simp [hzlt, hxctrl_lt]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), zero_smul])
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    have hcond0 : (∀ j : Fin (m + 1),
          combineRegs xctrl (fun _ : Fin (m + 1) => false) gborr ⟨(k + 1) + j.val, by omega⟩ =
            false) ∧
        combineRegs xctrl (fun _ : Fin (m + 1) => false) gborr ⟨(k + 1) + (m + 1), by omega⟩ =
          gborr ⟨0, by omega⟩ :=
      ⟨fun j => combineRegs_anc _ _ _ j,
        combineRegs_borr xctrl (fun _ : Fin (m + 1) => false) gborr ⟨0, by omega⟩⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond0)]
    have h1_val : (gateOfUnitary (ctrlOneBlock k (kernelMatrix w k))
        (ctrlOneBlock_mem_unitaryGroup (kernelMatrix_mem_unitaryGroup w (by omega) hMs))).1
        (fun i : Fin (k + 1) =>
          combineRegs xctrl (fun _ : Fin (m + 1) => false) gborr ⟨i.val, by omega⟩) xctrl = 1 := by
      have hsys : (fun i : Fin (k + 1) =>
            combineRegs xctrl (fun _ : Fin (m + 1) => false) gborr ⟨i.val, by omega⟩) = xctrl :=
        funext fun i => combineRegs_sys xctrl _ _ i
      rw [hsys, gateOfUnitary_coe, ofFinMatrix_apply, ctrlOneBlock_apply]
      simp [hxctrl_lt]
    rw [h1_val, one_smul]
    have hback : (splitEquiv emb).symm
        (combineRegs xctrl (fun _ : Fin (m + 1) => false) gborr, (splitEquiv emb st1).2) = st1 := by
      rw [← hcomp1, ← splitEquiv_apply_fst emb st1]
      exact (splitEquiv emb).symm_apply_apply st1
    rw [hback, hflag_run st1]
    have hst1_eq : Function.update st1 ⟨flag, by dsimp [flag, N]; omega⟩
        (st1 ⟨flag, by dsimp [flag, N]; omega⟩ ^^
          decide (∀ j : Fin s, st1 ⟨k + j.val, by dsimp [k, N]; omega⟩ = false)) = st := by
      funext p
      by_cases hp : p = ⟨flag, by dsimp [flag, N]; omega⟩
      · subst hp
        simp only [Function.update_self, st1, hall, Bool.false_xor, hst_flag]
        rw [decide_eq_false_iff_not]
        intro h; apply hnot_all; intro j
        have hne : (⟨k + j.val, by dsimp [k, N]; omega⟩ : Fin N) ≠
            ⟨flag, by dsimp [flag, N]; omega⟩ := fun heq => by
          have := congrArg Fin.val heq; dsimp [flag, k] at this; omega
        have hj := h j
        rw [Function.update_of_ne hne] at hj
        dsimp only [st] at hj
        rwa [combineRegs_sys x _ g ⟨k + j.val, by dsimp [k]; omega⟩] at hj
      · simp [st1, Function.update_of_ne hp]
    rw [hst1_eq]
    symm
    refine (Finset.sum_eq_single x
      (fun y _ hy => by
        rw [gateOfUnitary_coe, ofFinMatrix_apply, castPowMatrix_apply, ctrlZeroBlock_apply]
        by_cases hylt : bitsToNat y < 2 ^ k
        · dsimp only [k] at hylt hx_ge; simp [hylt, hx_ge]
        · dsimp only [k] at hylt; simp [hylt, hy])
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    rw [gateOfUnitary_coe, ofFinMatrix_apply, castPowMatrix_apply, ctrlZeroBlock_apply]
    dsimp only [k] at hx_ge
    simp [hx_ge, st]
  · -- Top `s` bits ALL zero: `xctrl ⟨k, _⟩ = true`, so `ctrlOneBlock` applies `kernelMatrix w k`.
    have hall_true : ∀ j : Fin s, x ⟨k + j.val, by dsimp [k]; omega⟩ = false :=
      of_decide_eq_true hall
    have hx_lt : bitsToNat x < 2 ^ k := by
      rw [bitsToNat_lt_pow_iff (show s + k = n by dsimp [k]; omega)]; exact hall_true
    have hxctrl_split : bitsToNat xctrl =
        bitsToNat (fun i : Fin k => x ⟨i.val, by omega⟩) + 2 ^ k := by
      rw [bitsToNat_succ_last (n := k)]
      have hlast : xctrl (Fin.last k) = true := by simp [xctrl, hall]
      rw [hlast]; simp [xctrl]
    have hxctrl_ge : ¬ bitsToNat xctrl < 2 ^ k := by rw [hxctrl_split]; omega
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun z : Fin ((k + 1) + (m + 1) + 1) → Bool =>
        z ⟨k, by omega⟩ = true ∧
        (∀ j : Fin (m + 1), z ⟨(k + 1) + j.val, by omega⟩ = false) ∧
        z ⟨(k + 1) + (m + 1), by omega⟩ = gborr ⟨0, by omega⟩)]
    have hzeroL : (∑ z ∈ Finset.univ.filter (fun z : Fin ((k + 1) + (m + 1) + 1) → Bool =>
        ¬ (z ⟨k, by omega⟩ = true ∧
          (∀ j : Fin (m + 1), z ⟨(k + 1) + j.val, by omega⟩ = false) ∧
          z ⟨(k + 1) + (m + 1), by omega⟩ = gborr ⟨0, by omega⟩)),
        (if (∀ j : Fin (m + 1), z ⟨(k + 1) + j.val, by omega⟩ = false) ∧
            z ⟨(k + 1) + (m + 1), by omega⟩ = gborr ⟨0, by omega⟩ then
          (gateOfUnitary (ctrlOneBlock k (kernelMatrix w k))
            (ctrlOneBlock_mem_unitaryGroup (kernelMatrix_mem_unitaryGroup w (by omega) hMs))).1
            (fun i : Fin (k + 1) => z ⟨i.val, by omega⟩) xctrl
        else 0) •
          ket (classicalRun flagCodes
            ((splitEquiv emb).symm (z, (splitEquiv emb st1).2)))) = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      by_cases hcond : (∀ j : Fin (m + 1), z ⟨(k + 1) + j.val, by omega⟩ = false) ∧
          z ⟨(k + 1) + (m + 1), by omega⟩ = gborr ⟨0, by omega⟩
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), gateOfUnitary_coe, ofFinMatrix_apply,
          ctrlOneBlock_apply]
        have hzf : z ⟨k, by omega⟩ = false := Bool.eq_false_iff.mpr fun ht => hz ⟨ht, hcond⟩
        have hzlt : bitsToNat (fun i : Fin (k + 1) => z ⟨i.val, by omega⟩) < 2 ^ k := by
          rw [bitsToNat_succ_last (n := k)]
          have hlast : z ⟨(Fin.last k).val, by omega⟩ = false := hzf
          rw [hlast]; simp [bitsToNat_lt]
        have hne : (fun i : Fin (k + 1) => z ⟨i.val, by omega⟩) ≠ xctrl := fun h => by
          have := congrArg bitsToNat h; omega
        simp [hzlt, hne]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), zero_smul]
    conv_lhs => rw [hzeroL, add_zero]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y : Fin n → Bool => ∀ j : Fin s, y ⟨k + j.val, by dsimp [k]; omega⟩ = false)]
    have hzeroR : (∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool =>
        ¬ ∀ j : Fin s, y ⟨k + j.val, by dsimp [k]; omega⟩ = false),
        (gateOfUnitary
          (castPowMatrix (show s + k = n by dsimp [k]; omega)
            (ctrlZeroBlock s k (kernelMatrix w k)))
          (castPowMatrix_mem_unitaryGroup _
            (ctrlZeroBlock_mem_unitaryGroup (kernelMatrix_mem_unitaryGroup w (by omega) hMs)))).1
          y x • ket (combineRegs y (fun _ : Fin (m + 2) => false) g)) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [gateOfUnitary_coe, ofFinMatrix_apply, castPowMatrix_apply, ctrlZeroBlock_apply]
      have hyge : ¬ bitsToNat y < 2 ^ k := by
        rw [bitsToNat_lt_pow_iff (show s + k = n by dsimp [k]; omega)]; exact hy
      have hne : y ≠ x := fun h => by subst h; exact hyge hx_lt
      simp [hyge, hne]
    conv_lhs => rw [hzeroR, add_zero]
    refine Finset.sum_nbij
      (fun y => combineRegs
        (fun i : Fin (k + 1) => if hi : i.val < k then y ⟨i.val, by omega⟩ else true)
        (fun _ : Fin (m + 1) => false) gborr)
      (fun y _ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, fun j => combineRegs_anc _ _ _ j, combineRegs_borr _ _ _ ⟨0, by omega⟩⟩
        rw [combineRegs_sys _ _ _ ⟨k, by omega⟩]; simp)
      (fun y₁ hy₁ y₂ hy₂ heq => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
        funext p
        by_cases hp : p.val < k
        · have h1 := congrFun heq ⟨p.val, by omega⟩
          dsimp only at h1
          rw [combineRegs_sys _ _ _ ⟨p.val, by omega⟩,
            combineRegs_sys _ _ _ ⟨p.val, by omega⟩] at h1
          simpa [hp] using h1
        · have hpeq : p = ⟨k + (⟨p.val - k, by dsimp [k]; omega⟩ : Fin s).val,
              by dsimp [k]; omega⟩ := Fin.ext (by dsimp; omega)
          rw [hpeq, hy₁, hy₂])
      (fun z hz => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        obtain ⟨hzt, hza, hzb⟩ := hz
        let y : Fin n → Bool := fun p => if hp : p.val < k then z ⟨p.val, by omega⟩ else false
        refine ⟨y, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, y]
          intro j; have hnot : ¬ (k + j.val < k) := by omega
          simp [hnot]
        · funext p
          dsimp only
          by_cases hp : p.val < k
          · rw [combineRegs_sys _ _ _ ⟨p.val, by omega⟩]; simp [y, hp]
          · by_cases hp2 : p.val = k
            · have hp_eq : p = ⟨k, by omega⟩ := Fin.ext hp2
              rw [hp_eq, combineRegs_sys _ _ _ ⟨k, by omega⟩, hzt]; simp
            · by_cases hp3 : p.val < (k + 1) + (m + 1)
              · have hp_eq : p = ⟨(k + 1) + (⟨p.val - (k + 1), by omega⟩ : Fin (m + 1)).val,
                    by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hp_eq, combineRegs_anc, hza]
              · have hp_eq : p = ⟨(k + 1) + (m + 1) + (⟨0, by omega⟩ : Fin 1).val, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hp_eq, combineRegs_borr]; exact hzb.symm)
      (fun y hy => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        let yctrl : Fin (k + 1) → Bool := fun i =>
          if hi : i.val < k then y ⟨i.val, by omega⟩ else true
        have hcond : (∀ j : Fin (m + 1),
              combineRegs yctrl (fun _ : Fin (m + 1) => false) gborr ⟨(k + 1) + j.val, by omega⟩ =
                false) ∧
            combineRegs yctrl (fun _ : Fin (m + 1) => false) gborr ⟨(k + 1) + (m + 1), by omega⟩ =
              gborr ⟨0, by omega⟩ :=
          ⟨fun j => combineRegs_anc _ _ _ j, combineRegs_borr _ _ _ ⟨0, by omega⟩⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        congr 1
        · have hsys : (fun i : Fin (k + 1) =>
              combineRegs yctrl (fun _ : Fin (m + 1) => false) gborr ⟨i.val, by omega⟩) = yctrl :=
            funext fun i => combineRegs_sys yctrl _ _ i
          rw [hsys, gateOfUnitary_coe, gateOfUnitary_coe, ofFinMatrix_apply, ofFinMatrix_apply,
            castPowMatrix_apply, ctrlZeroBlock_apply, ctrlOneBlock_apply]
          have hy_lt : bitsToNat y < 2 ^ k := by
            rw [bitsToNat_lt_pow_iff (show s + k = n by dsimp [k]; omega)]; exact hy
          have hyctrl_split : bitsToNat yctrl =
              bitsToNat (fun i : Fin k => y ⟨i.val, by omega⟩) + 2 ^ k := by
            rw [bitsToNat_succ_last (n := k)]
            have : yctrl (Fin.last k) = true := by simp [yctrl]
            rw [this]; simp [yctrl]
          have hyctrl_ge : ¬ bitsToNat yctrl < 2 ^ k := by rw [hyctrl_split]; omega
          dsimp only [k] at hy_lt hx_lt hyctrl_ge hxctrl_ge ⊢
          simp only [Fin.val_cast, bitsEquivFin_apply_val, hy_lt, hx_lt, hyctrl_ge, hxctrl_ge,
            ↓reduceDIte]
          congr 1
          · apply Fin.ext; dsimp only
            rw [hyctrl_split, Nat.add_sub_cancel,
              bitsToNat_split (show s + (n - s) = n by omega) y,
              show bitsToNat (fun j : Fin s => y ⟨(n - s) + j.val, by omega⟩) = 0 from
                (bitsToNat_eq_zero_iff _).mpr (funext hy), mul_zero, add_zero]
          · apply Fin.ext; dsimp only
            rw [hxctrl_split, Nat.add_sub_cancel,
              bitsToNat_split (show s + (n - s) = n by omega) x,
              show bitsToNat (fun j : Fin s => x ⟨(n - s) + j.val, by omega⟩) = 0 from
                (bitsToNat_eq_zero_iff _).mpr (funext hall_true), mul_zero, add_zero]
        · congr 1
          have hmid_vec : (splitEquiv emb).symm
              (combineRegs yctrl (fun _ : Fin (m + 1) => false) gborr, (splitEquiv emb st1).2) =
              Function.update (combineRegs y (fun _ : Fin (m + 2) => false) g)
                ⟨flag, by dsimp [flag, N]; omega⟩ true := by
            funext p
            by_cases h1 : p.val < k
            · have hp_eq : p = emb ⟨p.val, by omega⟩ :=
                (dLevelEmb_sys n m s hs1 hsn ⟨p.val, h1⟩).symm
              conv_lhs => rw [hp_eq]
              rw [splitEquiv_symm_apply_wire, combineRegs_sys yctrl _ _ ⟨p.val, by omega⟩]
              have hne : p ≠ ⟨flag, by dsimp [flag, N]; omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp [flag, k] at this; omega
              rw [Function.update_of_ne hne, combineRegs_sys y _ g ⟨p.val, by omega⟩]
              simp [yctrl, h1]
            · by_cases h2 : p.val < n - 1
              · have hnot : ¬ ∃ i : Fin ((k + 1) + (m + 1) + 1), emb i = p := by
                  rintro ⟨i, hi⟩
                  dsimp only [emb] at hi; rw [dLevelEmb_apply] at hi
                  have hv := congrArg Fin.val hi
                  split_ifs at hv <;> (dsimp only at hv; omega)
                rw [splitEquiv_symm_apply_of_not _ _ _ p hnot, splitEquiv_apply_snd]
                have hne : p ≠ ⟨flag, by dsimp [flag, N]; omega⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp [flag] at this; omega
                rw [Function.update_of_ne hne]
                simp only [st1, Function.update_of_ne hne, st]
                rw [combineRegs_sys x _ g ⟨p.val, by omega⟩,
                  combineRegs_sys y _ g ⟨p.val, by omega⟩]
                have hpeq : (⟨p.val, by omega⟩ : Fin n) =
                    ⟨k + (⟨p.val - k, by dsimp [k]; omega⟩ : Fin s).val, by dsimp [k]; omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hpeq, hall_true, hy]
              · by_cases h3 : p.val = n - 1
                · have hp_eq : p = emb ⟨(k + 1) + (m + 1) + (⟨0, by omega⟩ : Fin 1).val,
                      by omega⟩ := by
                    rw [show emb = dLevelEmb n m s hs1 hsn from rfl, dLevelEmb_borr]
                    exact Fin.ext h3
                  conv_lhs => rw [hp_eq]
                  rw [splitEquiv_symm_apply_wire, combineRegs_borr]
                  have hne : p ≠ ⟨flag, by dsimp [flag, N]; omega⟩ := fun h => by
                    have := congrArg Fin.val h; dsimp [flag] at this; omega
                  rw [Function.update_of_ne hne, combineRegs_sys y _ g ⟨p.val, by omega⟩]
                  dsimp only [gborr]
                  have hp1 : (⟨p.val, by omega⟩ : Fin n) =
                      ⟨k + (⟨s - 1, by omega⟩ : Fin s).val, by dsimp [k]; omega⟩ :=
                    Fin.ext (by dsimp [k]; omega)
                  have hp2 : (⟨n - 1, by omega⟩ : Fin n) =
                      ⟨k + (⟨s - 1, by omega⟩ : Fin s).val, by dsimp [k]; omega⟩ :=
                    Fin.ext (by dsimp [k]; omega)
                  rw [hp1, hp2, hall_true, hy]
                · by_cases h4 : p.val < n + (m + 1)
                  · have hp_eq : p = emb ⟨(k + 1) + (⟨p.val - n, by omega⟩ : Fin (m + 1)).val,
                        by omega⟩ := by
                      rw [show emb = dLevelEmb n m s hs1 hsn from rfl, dLevelEmb_anc]
                      exact Fin.ext (by dsimp; omega)
                    conv_lhs => rw [hp_eq]
                    rw [splitEquiv_symm_apply_wire, combineRegs_anc]
                    have hne : p ≠ ⟨flag, by dsimp [flag, N]; omega⟩ := fun h => by
                      have := congrArg Fin.val h; dsimp [flag] at this; omega
                    rw [Function.update_of_ne hne]
                    have hp_anc : p = ⟨n + (⟨p.val - n, by omega⟩ : Fin (m + 2)).val, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    rw [hp_anc, combineRegs_anc]
                  · have hp_eq : p = ⟨flag, by dsimp [flag, N]; omega⟩ :=
                      Fin.ext (by dsimp [flag, N] at p ⊢; omega)
                    have hp_emb : p = emb ⟨k, by omega⟩ := by
                      rw [show emb = dLevelEmb n m s hs1 hsn from rfl, dLevelEmb_ctrl]
                      exact hp_eq
                    conv_lhs => rw [hp_emb]
                    rw [splitEquiv_symm_apply_wire, combineRegs_sys yctrl _ _ ⟨k, by omega⟩,
                      hp_eq, Function.update_self]
                    simp [yctrl]
          rw [hmid_vec, hflag_run]
          funext p
          by_cases hpf : p = ⟨flag, by dsimp [flag, N]; omega⟩
          · subst hpf
            simp only [Function.update_self]
            have hdec : decide (∀ j : Fin s,
                Function.update (combineRegs y (fun _ : Fin (m + 2) => false) g)
                  ⟨flag, by dsimp [flag, N]; omega⟩ true
                  ⟨k + j.val, by dsimp [k, N]; omega⟩ = false) = true := by
              rw [decide_eq_true_iff]
              intro j
              have hne : (⟨k + j.val, by dsimp [k, N]; omega⟩ : Fin N) ≠
                  ⟨flag, by dsimp [flag, N]; omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp [flag, k] at this; omega
              rw [Function.update_of_ne hne, combineRegs_sys y _ g ⟨k + j.val, by dsimp [k]; omega⟩]
              exact hy j
            rw [hdec, Bool.xor_self]
            exact combineRegs_anc y (fun _ : Fin (m + 2) => false) g ⟨m + 1, by omega⟩
          · simp [Function.update_of_ne hpf])

private theorem multilevelQWTProd_implements {K n : ℕ} (w : WaveletFilter K)
    (d : ℕ) (hdn : d ≤ n) (hMd : 2 * K ≤ 2 ^ (n - d + 1)) :
    ∀ (r : ℕ) (hrd : r ≤ d),
      let M := 2 * K
      let m := clogTwo M
      let t := oaaRounds w.l1Norm⁻¹
      ∃ C : Circuit (n + (m + 2) + 0),
        Circuit.IsOver ElementaryGates C ∧
        C.length ≤
          r * (20 * n + 2 + 4 * ((2 * t + 1) * (125 * n + 24 * M + 1) + 114 * n + 1)) ∧
        ImplementsWithAncillaBorrowed n (m + 2) 0
          (gateOfUnitary (multilevelQWTProd w n r (le_trans hrd hdn))
            (multilevelQWTProd_mem_unitaryGroup w d hdn hMd r hrd)) C
  | 0, _ => by
    intro M m t
    refine ⟨[], (fun _ h => by cases h), by simp, ?_⟩
    have h1 : gateOfUnitary (multilevelQWTProd w n 0 (Nat.zero_le n))
        (multilevelQWTProd_mem_unitaryGroup w d hdn hMd 0 (Nat.zero_le d)) = 1 := by
      apply Subtype.ext
      rw [gateOfUnitary_coe, Submonoid.coe_one, multilevelQWTProd_zero]
      exact ofFinMatrix_one n
    rw [h1]; exact implements_nil
  | r + 1, hrd => by
    intro M m t
    obtain ⟨Cr, hEr, hLr, hIr⟩ := multilevelQWTProd_implements w d hdn hMd r (by omega)
    have hMr : 2 * K ≤ 2 ^ (n - r) :=
      le_trans hMd (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hstep : ∃ Cs : Circuit (n + (m + 2) + 0),
        Circuit.IsOver ElementaryGates Cs ∧
        Cs.length ≤ 20 * n + 2 + 4 * ((2 * t + 1) * (125 * n + 24 * M + 1) + 114 * n + 1) ∧
        ImplementsWithAncillaBorrowed n (m + 2) 0
          (gateOfUnitary
            (castPowMatrix (show r + (n - r) = n by omega)
              (ctrlZeroBlock r (n - r) (kernelMatrix w (n - r))))
            (castPowMatrix_mem_unitaryGroup _
              (ctrlZeroBlock_mem_unitaryGroup (kernelMatrix_mem_unitaryGroup w (by omega) hMr))))
          Cs := by
      rcases r with _ | r'
      · obtain ⟨Cs, hEs, hLs, hIs⟩ :=
          dLevel_zero_implements (n := n) w (by omega : 1 ≤ n) (by simpa using hMr)
        dsimp only [M, t] at hLs ⊢
        exact ⟨Cs, hEs, by omega, hIs⟩
      · obtain ⟨Cs, hEs, hLs, hIs⟩ :=
          dLevel_succ_implements (n := n) (s := r' + 1) w (by omega) (by omega) hMr
        refine ⟨Cs, hEs, ?_, hIs⟩
        dsimp only [M, t] at hLs ⊢
        have h1 : 125 * (n - (r' + 1)) + 24 * (2 * K) + 1 ≤ 125 * n + 24 * (2 * K) + 1 := by omega
        have h2 := Nat.mul_le_mul_left (2 * oaaRounds w.l1Norm⁻¹ + 1) h1
        omega
    obtain ⟨Cs, hEs, hLs, hIs⟩ := hstep
    refine ⟨Cr ++ Cs, (fun g hg => by
      rcases List.mem_append.mp hg with h | h
      · exact hEr g h
      · exact hEs g h), ?_, ?_⟩
    · rw [List.length_append]
      dsimp only [M, t] at hLr hLs ⊢
      have : (r + 1) * (20 * n + 2 + 4 * ((2 * oaaRounds w.l1Norm⁻¹ + 1) *
            (125 * n + 24 * (2 * K) + 1) + 114 * n + 1)) =
          r * (20 * n + 2 + 4 * ((2 * oaaRounds w.l1Norm⁻¹ + 1) *
            (125 * n + 24 * (2 * K) + 1) + 114 * n + 1)) +
          (20 * n + 2 + 4 * ((2 * oaaRounds w.l1Norm⁻¹ + 1) *
            (125 * n + 24 * (2 * K) + 1) + 114 * n + 1)) := by ring
      omega
    · have hgate :
          gateOfUnitary (multilevelQWTProd w n (r + 1) (le_trans hrd hdn))
            (multilevelQWTProd_mem_unitaryGroup w d hdn hMd (r + 1) hrd) =
          gateOfUnitary
            (castPowMatrix (show r + (n - r) = n by omega)
              (ctrlZeroBlock r (n - r) (kernelMatrix w (n - r))))
            (castPowMatrix_mem_unitaryGroup _
              (ctrlZeroBlock_mem_unitaryGroup (kernelMatrix_mem_unitaryGroup w (by omega) hMr))) *
          gateOfUnitary (multilevelQWTProd w n r (by omega))
            (multilevelQWTProd_mem_unitaryGroup w d hdn hMd r (by omega)) := by
        apply Subtype.ext
        rw [gateOfUnitary_coe, Submonoid.coe_mul, gateOfUnitary_coe, gateOfUnitary_coe,
          ← ofFinMatrix_mul, multilevelQWTProd_succ]
      rw [hgate]
      exact implements_append hIr hIs

/-- **Theorem 2 of `arXiv:2309.09350` (unconditional general form for every orthogonal wavelet)**:
for any `w : WaveletFilter K`, `1 ≤ d ≤ n`, and `M = 2K ≤ 2^{n - d + 1}`, the `d`-level
multi-level QWT `W_n^(d)` is implemented with `⌈log₂ M⌉ + 2` ancillas, `0` borrowed qubits,
exact OAA round count `t = oaaRounds w.l1Norm⁻¹ ≤ ⌈√M⌉`, and elementary gate count
`≤ d * (20 n + 2 + 4 ((2t + 1) (125 n + 24 M + 1) + 114 n + 1))`. -/
theorem theorem_dQWT_general {K n d : ℕ} (w : WaveletFilter K) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hMd : 2 * K ≤ 2 ^ (n - d + 1)) :
    let M := 2 * K
    let m := clogTwo M
    let t := oaaRounds w.l1Norm⁻¹
    t ≤ Nat.ceil (Real.sqrt (M : ℝ)) ∧
    ∃ C : Circuit (n + (m + 2) + 0),
      Circuit.IsOver ElementaryGates C ∧
      C.length ≤
        d * (20 * n + 2 + 4 * ((2 * t + 1) * (125 * n + 24 * M + 1) + 114 * n + 1)) ∧
      ImplementsWithAncillaBorrowed n (m + 2) 0
        (gateOfUnitary (multilevelQWT w n d)
          (multilevelQWT_mem_unitaryGroup w d n hd hdn hMd)) C := by
  intro M m t
  have ht_le : t ≤ Nat.ceil (Real.sqrt (M : ℝ)) := by
    have h1 := oaaRounds_le_ceil_inv (inv_pos.mpr w.l1Norm_pos)
      (inv_le_one_of_one_le₀ (le_of_lt w.one_lt_l1Norm))
    rw [inv_inv] at h1
    exact le_trans h1 (Nat.ceil_mono (by simpa [M, Nat.cast_mul, Nat.cast_ofNat] using
      w.l1Norm_le_sqrt_order))
  refine ⟨ht_le, ?_⟩
  obtain ⟨C, hE, hL, hI⟩ := multilevelQWTProd_implements w d hdn hMd d le_rfl
  refine ⟨C, hE, hL, ?_⟩
  have heq : gateOfUnitary (multilevelQWT w n d)
        (multilevelQWT_mem_unitaryGroup w d n hd hdn hMd) =
      gateOfUnitary (multilevelQWTProd w n d hdn)
        (multilevelQWTProd_mem_unitaryGroup w d hdn hMd d le_rfl) := by
    apply Subtype.ext
    rw [gateOfUnitary_coe, gateOfUnitary_coe, multilevelQWT_eq_prod w d n hdn]
  rwa [heq]

/-- **Theorem 2 of `arXiv:2309.09350` (constant-round natural bound under `1 / 4 < 1 / h`)**. -/
theorem theorem_dQWT_bounded {K n d : ℕ} (w : WaveletFilter K) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hMd : 2 * K ≤ 2 ^ (n - d + 1)) (hamp : (1 : ℝ) / 4 < w.l1Norm⁻¹) :
    let M := 2 * K
    let m := clogTwo M
    ∃ C : Circuit (n + (m + 2) + 0),
      Circuit.IsOver ElementaryGates C ∧
      C.length ≤ d * (3976 * n + 672 * M + 34) ∧
      ImplementsWithAncillaBorrowed n (m + 2) 0
        (gateOfUnitary (multilevelQWT w n d)
          (multilevelQWT_mem_unitaryGroup w d n hd hdn hMd)) C := by
  intro M m
  have ht3 : oaaRounds w.l1Norm⁻¹ ≤ 3 :=
    oaaRounds_le_three_of_gt_quarter hamp (inv_le_one_of_one_le₀ (le_of_lt w.one_lt_l1Norm))
  obtain ⟨_, C, hE, hL, hI⟩ := theorem_dQWT_general w hd hdn hMd
  refine ⟨C, hE, ?_, hI⟩
  have h1 : (2 * oaaRounds w.l1Norm⁻¹ + 1) * (125 * n + 24 * M + 1) ≤
      7 * (125 * n + 24 * M + 1) := Nat.mul_le_mul_right _ (by omega)
  have h2 : 20 * n + 2 + 4 * ((2 * oaaRounds w.l1Norm⁻¹ + 1) * (125 * n + 24 * M + 1) +
      114 * n + 1) ≤ 3976 * n + 672 * M + 34 := by omega
  exact le_trans hL (Nat.mul_le_mul_left d h2)

/-- **Theorem 2 of `arXiv:2309.09350` (`O(d n) + O(d M^{3/2})` form)**:
for any orthogonal wavelet filter of order `M = 2K ≤ 2^{n - d + 1}` (`1 ≤ d ≤ n`) with
`1 / 4 < 1 / h`, the `d`-level multi-level QWT `W_n^(d)` on `n` qubits is implemented using
`⌈log₂ M⌉ + 2` ancillas, `0` borrowed qubits, and
`≤ 3976 d n + 689 d M^{3/2}` elementary gates. -/
theorem theorem_dQWT {K n d : ℕ} (w : WaveletFilter K) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hMd : 2 * K ≤ 2 ^ (n - d + 1)) (hamp : (1 : ℝ) / 4 < w.l1Norm⁻¹) :
    let M := 2 * K
    let m := clogTwo M
    ∃ C : Circuit (n + (m + 2) + 0),
      Circuit.IsOver ElementaryGates C ∧
      (C.length : ℝ) ≤
        3976 * (d : ℝ) * (n : ℝ) + 689 * (d : ℝ) * ((M : ℝ) ^ ((3 : ℝ) / 2)) ∧
      ImplementsWithAncillaBorrowed n (m + 2) 0
        (gateOfUnitary (multilevelQWT w n d)
          (multilevelQWT_mem_unitaryGroup w d n hd hdn hMd)) C := by
  intro M m
  have hK := w.pos_index
  obtain ⟨C, hE, hL, hI⟩ := theorem_dQWT_bounded w hd hdn hMd hamp
  refine ⟨C, hE, ?_, hI⟩
  have hL_r : (C.length : ℝ) ≤ (d : ℝ) * (3976 * (n : ℝ) + 672 * (M : ℝ) + 34) := by
    exact_mod_cast hL
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 2 ≤ M by dsimp [M]; omega)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
  have hM_le : (M : ℝ) ≤ (M : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (M : ℝ) = (M : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (M : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have h1 : (d : ℝ) * (M : ℝ) ≤ (d : ℝ) * ((M : ℝ) ^ ((3 : ℝ) / 2)) :=
    mul_le_mul_of_nonneg_left hM_le hd0
  nlinarith

/-- Worst-case quadratic `O(n²)` gate bound for `d`-level multi-level QWT when `d ≤ n`
(Section 1, L151–152). -/
theorem cor_dQWT_quadratic {K n d : ℕ} (w : WaveletFilter K) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hMd : 2 * K ≤ 2 ^ (n - d + 1)) (hamp : (1 : ℝ) / 4 < w.l1Norm⁻¹) :
    let M := 2 * K
    let m := clogTwo M
    ∃ C : Circuit (n + (m + 2) + 0),
      Circuit.IsOver ElementaryGates C ∧
      (C.length : ℝ) ≤
        3976 * (n : ℝ) ^ 2 + 689 * (n : ℝ) * ((M : ℝ) ^ ((3 : ℝ) / 2)) ∧
      ImplementsWithAncillaBorrowed n (m + 2) 0
        (gateOfUnitary (multilevelQWT w n d)
          (multilevelQWT_mem_unitaryGroup w d n hd hdn hMd)) C := by
  intro M m
  obtain ⟨C, hE, hL, hI⟩ := theorem_dQWT w hd hdn hMd hamp
  refine ⟨C, hE, ?_, hI⟩
  have hdn_r : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hM0 : (0 : ℝ) ≤ (M : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg M) _
  have h1 : (d : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h2 : (d : ℝ) * ((M : ℝ) ^ ((3 : ℝ) / 2)) ≤ (n : ℝ) * ((M : ℝ) ^ ((3 : ℝ) / 2)) :=
    mul_le_mul_of_nonneg_right hdn_r hM0
  linarith

/-! ### Unconditional non-degenerate concrete witnesses (Haar and Daubechies D4) -/

/-- The Haar filter (`M = 2`) satisfies the constant-round condition `1 / 4 < 1 / h`. -/
theorem haarFilter_inv_l1Norm_gt_quarter : (1 : ℝ) / 4 < haarFilter.l1Norm⁻¹ := by
  rw [haarFilter_l1Norm, one_div, inv_lt_inv₀ (by norm_num) (by positivity)]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

/-- The Daubechies D4 filter (`M = 4`) satisfies the constant-round condition `1 / 4 < 1 / h`. -/
theorem daubechies4Filter_inv_l1Norm_gt_quarter : (1 : ℝ) / 4 < daubechies4Filter.l1Norm⁻¹ := by
  rw [one_div, inv_lt_inv₀ (by norm_num) daubechies4Filter.l1Norm_pos]
  exact daubechies4Filter_l1Norm_lt_four

/-- Non-degenerate concrete instantiation of Theorem 1 (`1QWT`) on Daubechies D4
(`M = 4, n = 4`). -/
theorem witness_1QWT_daubechies4 :
    ∃ C : Circuit (4 + (clogTwo 4 + 1) + 0),
      Circuit.IsOver ElementaryGates C ∧
      (C.length : ℝ) ≤ 997 * (4 : ℝ) + 168 * ((4 : ℝ) ^ ((3 : ℝ) / 2)) ∧
      ImplementsWithAncillaBorrowed 4 (clogTwo 4 + 1) 0
        (gateOfUnitary (kernelMatrix daubechies4Filter 4)
          (kernelMatrix_mem_unitaryGroup daubechies4Filter (by decide) (by decide))) C :=
  theorem_1QWT daubechies4Filter (by decide) (by decide) daubechies4Filter_inv_l1Norm_gt_quarter

/-- Non-degenerate concrete instantiation of Section 4.3 Lemma 6 (`c1QWT`) on Daubechies D4
(`M = 4, n = 4`). -/
theorem witness_c1QWT_daubechies4 :
    ∃ C : Circuit ((4 + 1) + (clogTwo 4 + 2) + 0),
      Circuit.IsOver ElementaryGates C ∧
      (C.length : ℝ) ≤ 3988 * (4 : ℝ) + 672 * ((4 : ℝ) ^ ((3 : ℝ) / 2)) ∧
      ImplementsWithAncillaBorrowed (4 + 1) (clogTwo 4 + 2) 0
        (gateOfUnitary (ctrlOneBlock 4 (kernelMatrix daubechies4Filter 4))
          (ctrlOneBlock_mem_unitaryGroup
            (kernelMatrix_mem_unitaryGroup daubechies4Filter (by decide) (by decide)))) C :=
  lemma_c1QWT daubechies4Filter (by decide) (by decide) daubechies4Filter_inv_l1Norm_gt_quarter

/-- Non-degenerate concrete instantiation of Theorem 2 (`dQWT`) on Daubechies D4
(`M = 4, n = 4, d = 2`). -/
theorem witness_dQWT_daubechies4 :
    ∃ C : Circuit (4 + (clogTwo 4 + 2) + 0),
      Circuit.IsOver ElementaryGates C ∧
      (C.length : ℝ) ≤
        3976 * (2 : ℝ) * (4 : ℝ) + 689 * (2 : ℝ) * ((4 : ℝ) ^ ((3 : ℝ) / 2)) ∧
      ImplementsWithAncillaBorrowed 4 (clogTwo 4 + 2) 0
        (gateOfUnitary (multilevelQWT daubechies4Filter 4 2)
          (multilevelQWT_mem_unitaryGroup daubechies4Filter 2 4 (by decide) (by decide)
            (by decide))) C :=
  theorem_dQWT daubechies4Filter (by decide) (by decide) (by decide)
    daubechies4Filter_inv_l1Norm_gt_quarter

/-- Non-degenerate concrete instantiation of Theorem 3 (`pQWT`) on Daubechies D4
(`M = 4, n = 4, d = 2`). -/
theorem witness_pQWT_daubechies4 :
    ∃ C : Circuit (4 + (clogTwo 4 + 1) + 0),
      Circuit.IsOver ElementaryGates C ∧
      (C.length : ℝ) ≤
        989 * ((2 : ℝ) * (4 : ℝ) - (2 : ℝ) ^ 2 / 2) +
          420 * (2 : ℝ) * ((4 : ℝ) ^ ((3 : ℝ) / 2)) ∧
      ImplementsWithAncillaBorrowed 4 (clogTwo 4 + 1) 0
        (gateOfUnitary (packetQWT daubechies4Filter 4 2)
          (packetQWT_mem_unitaryGroup daubechies4Filter 2 4 (by decide) (by decide)
            (by decide))) C :=
  theorem_pQWT daubechies4Filter (by decide) (by decide) (by decide)
    daubechies4Filter_inv_l1Norm_gt_quarter

/-- Non-degenerate concrete instantiation of Theorem 2 (`dQWT`) on Haar (`M = 2, n = 3, d = 2`). -/
theorem witness_dQWT_haar :
    ∃ C : Circuit (3 + (clogTwo 2 + 2) + 0),
      Circuit.IsOver ElementaryGates C ∧
      (C.length : ℝ) ≤
        3976 * (2 : ℝ) * (3 : ℝ) + 689 * (2 : ℝ) * ((2 : ℝ) ^ ((3 : ℝ) / 2)) ∧
      ImplementsWithAncillaBorrowed 3 (clogTwo 2 + 2) 0
        (gateOfUnitary (multilevelQWT haarFilter 3 2)
          (multilevelQWT_mem_unitaryGroup haarFilter 2 3 (by decide) (by decide) (by decide))) C :=
  theorem_dQWT haarFilter (by decide) (by decide) (by decide) haarFilter_inv_l1Norm_gt_quarter

end Papers.arxiv_2309_09350
