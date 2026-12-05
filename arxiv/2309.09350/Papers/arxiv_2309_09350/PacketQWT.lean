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

public import Papers.arxiv_2309_09350.ControlledQWT
public import Papers.arxiv_2309_09350.MultiLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Packet Quantum Wavelet Transform (`pQWT`, Theorem 3 of `arXiv:2309.09350`)

This module proves **Theorem 3** (Section 3 of Bagherimehrab and Aspuru-Guzik, `arXiv:2309.09350`)
for the `d`-level packet quantum wavelet transform `P_n^(d)`, together with shared binary-splitting
and block-unitarity helpers reused by `MainTheorems.lean` for Theorem 2 (`dQWT`):

* `theorem_pQWT_general`: unconditional packet QWT for every orthogonal wavelet `w`
  with exact OAA round count `t = oaaRounds w.l1Norm⁻¹ ≤ ⌈√M⌉`, `⌈log₂ M⌉ + 1` ancillas, and
  `0` borrowed qubits.
* `theorem_pQWT_bounded` & `theorem_pQWT`: constant-round regime (`1 / 4 < 1 / h`) with
  `≤ 989 (d n - d² / 2) + 420 d M^{3/2}` elementary gates.
* `cor_pQWT_quadratic`: worst-case `O(n²)` scaling when `d ≤ n` (Introduction, L151–152).

## Main definitions

* `pLevelEmb`: wire embedding for level `s` of the packet QWT (`I_s ⊗ W_{n-s}`).

## Main results

* `bitsToNat_split`, `bitsToNat_div_pow`, `bitsToNat_mod_pow`, `bitsToNat_lt_pow_iff`.
* `castPowMatrix_mem_unitaryGroup`, `idTensorBlock_mem_unitaryGroup`,
  `ctrlZeroBlock_mem_unitaryGroup`, `implements_nil`.
* `theorem_pQWT_general`, `theorem_pQWT_bounded`, `theorem_pQWT`, `cor_pQWT_quadratic`.
-/

public section

namespace Papers.arxiv_2309_09350

open Cslib.Quantum Matrix Finset

/-! ### Binary-register splitting and block-matrix unitarity helpers -/

/-- Little-endian binary split at position `k`:
`bitsToNat x = bitsToNat (x[0..k-1]) + 2^k * bitsToNat (x[k..k+s-1])`. -/
theorem bitsToNat_split {n s k : ℕ} (hsk : s + k = n) (x : Fin n → Bool) :
    bitsToNat x =
      bitsToNat (fun i : Fin k => x ⟨i.val, by omega⟩) +
        2 ^ k * bitsToNat (fun j : Fin s => x ⟨k + j.val, by omega⟩) := by
  induction s generalizing n with
  | zero =>
    have hkn : k = n := by omega
    subst hkn
    rw [bitsToNat_zero, mul_zero, add_zero]
  | succ s ih =>
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨s + k, by omega⟩
    rw [bitsToNat_succ_last (n := n'), bitsToNat_succ_last (n := s),
      ih (show s + k = n' by omega) (fun i : Fin n' => x i.castSucc)]
    have hlo : (fun i : Fin k => x (⟨i.val, by omega⟩ : Fin n').castSucc) =
        fun i : Fin k => x ⟨i.val, by omega⟩ := rfl
    have hhi : (fun j : Fin s => x (⟨k + j.val, by omega⟩ : Fin n').castSucc) =
        fun j : Fin s => x ⟨k + j.castSucc.val, by omega⟩ := rfl
    have hlast : (⟨k + (Fin.last s).val, by omega⟩ : Fin (n' + 1)) = Fin.last n' :=
      Fin.ext (by simp; omega)
    rw [hlo, hhi, hlast, mul_add]
    have hpow : 2 ^ n' = 2 ^ k * 2 ^ s := by
      rw [← pow_add]; congr 1; omega
    split_ifs <;> simp [hpow, add_assoc]

/-- Quotient of `bitsToNat x` by `2^k` equals the high `s` bits. -/
theorem bitsToNat_div_pow {n s k : ℕ} (hsk : s + k = n) (x : Fin n → Bool) :
    bitsToNat x / 2 ^ k = bitsToNat (fun j : Fin s => x ⟨k + j.val, by omega⟩) := by
  rw [bitsToNat_split hsk x, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
    Nat.div_eq_of_lt (bitsToNat_lt _), zero_add]

/-- Remainder of `bitsToNat x` modulo `2^k` equals the low `k` bits. -/
theorem bitsToNat_mod_pow {n s k : ℕ} (hsk : s + k = n) (x : Fin n → Bool) :
    bitsToNat x % 2 ^ k = bitsToNat (fun i : Fin k => x ⟨i.val, by omega⟩) := by
  rw [bitsToNat_split hsk x, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bitsToNat_lt _)]

/-- `bitsToNat x < 2^k` iff all top `s` bits `x[k..n-1]` are `false`. -/
theorem bitsToNat_lt_pow_iff {n s k : ℕ} (hsk : s + k = n) (x : Fin n → Bool) :
    bitsToNat x < 2 ^ k ↔ ∀ j : Fin s, x ⟨k + j.val, by omega⟩ = false := by
  rw [bitsToNat_split hsk x]
  have hlo := bitsToNat_lt (fun i : Fin k => x ⟨i.val, by omega⟩)
  have hiff : bitsToNat (fun j : Fin s => x ⟨k + j.val, by omega⟩) = 0 ↔
      ∀ j : Fin s, x ⟨k + j.val, by omega⟩ = false :=
    (bitsToNat_eq_zero_iff _).trans ⟨fun h j => congrFun h j, fun h => funext h⟩
  rw [← hiff]
  constructor
  · intro hlt
    by_contra hne
    have hge : 1 ≤ bitsToNat (fun j : Fin s => x ⟨k + j.val, by omega⟩) :=
      Nat.one_le_iff_ne_zero.mpr hne
    have hmul : 2 ^ k ≤ 2 ^ k * bitsToNat (fun j : Fin s => x ⟨k + j.val, by omega⟩) :=
      Nat.le_mul_of_pos_right _ hge
    omega
  · intro h0
    rw [h0, mul_zero, add_zero]
    exact hlo

/-- Reindexing along `m = n` preserves unitarity. -/
theorem castPowMatrix_mem_unitaryGroup {m n : ℕ} (h : m = n)
    {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} (hA : A ∈ unitaryGroup (Fin (2 ^ m)) ℂ) :
    castPowMatrix h A ∈ unitaryGroup (Fin (2 ^ n)) ℂ := by
  subst h
  have : castPowMatrix rfl A = A := by ext i j; rw [castPowMatrix_apply]; rfl
  rwa [this]

/-- Tensor block `I_s ⊗ V` preserves unitarity. -/
theorem idTensorBlock_mem_unitaryGroup {s k : ℕ}
    {V : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ} (hV : V ∈ unitaryGroup (Fin (2 ^ k)) ℂ) :
    idTensorBlock s k V ∈ unitaryGroup (Fin (2 ^ (s + k))) ℂ := by
  induction s with
  | zero =>
    have h0 : castPowMatrix (Nat.zero_add k) (idTensorBlock 0 k V) = V := by
      ext i j
      rw [castPowMatrix_apply, idTensorBlock_apply]
      have hi : i.val / 2 ^ k = 0 := Nat.div_eq_of_lt i.isLt
      have hj : j.val / 2 ^ k = 0 := Nat.div_eq_of_lt j.isLt
      have hmi : i.val % 2 ^ k = i.val := Nat.mod_eq_of_lt i.isLt
      have hmj : j.val % 2 ^ k = j.val := Nat.mod_eq_of_lt j.isLt
      simp [hi, hj, hmi, hmj]
    have heq : idTensorBlock 0 k V = castPowMatrix (Nat.zero_add k).symm V := by
      conv_rhs => rw [← h0]
      ext i j; simp [castPowMatrix_apply]
    rw [heq]
    exact castPowMatrix_mem_unitaryGroup (Nat.zero_add k).symm hV
  | succ s ih =>
    have hdup := blockDirectSum_idTensorBlock_dup (s := s) (k := k) V
    have hU := blockDirectSum_mem_unitaryGroup ih ih
    rw [hdup] at hU
    have heq : idTensorBlock (s + 1) k V =
        castPowMatrix (show s + k + 1 = s + 1 + k by omega)
          (castPowMatrix (show s + 1 + k = s + k + 1 by omega) (idTensorBlock (s + 1) k V)) := by
      ext i j; simp [castPowMatrix_apply]
    rw [heq]
    exact castPowMatrix_mem_unitaryGroup _ hU

/-- `|0^s⟩`-controlled block `Λ_0^s(V)` preserves unitarity. -/
theorem ctrlZeroBlock_mem_unitaryGroup {s k : ℕ}
    {V : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ} (hV : V ∈ unitaryGroup (Fin (2 ^ k)) ℂ) :
    ctrlZeroBlock s k V ∈ unitaryGroup (Fin (2 ^ (s + k))) ℂ := by
  induction s with
  | zero =>
    have h0 : castPowMatrix (Nat.zero_add k) (ctrlZeroBlock 0 k V) = V := by
      ext i j
      rw [castPowMatrix_apply, ctrlZeroBlock_apply]
      have hi : (Fin.cast (congrArg (2 ^ ·) (Nat.zero_add k).symm) i).val < 2 ^ k := i.isLt
      have hj : (Fin.cast (congrArg (2 ^ ·) (Nat.zero_add k).symm) j).val < 2 ^ k := j.isLt
      simp only [hi, hj, ↓reduceDIte]; rfl
    have heq : ctrlZeroBlock 0 k V = castPowMatrix (Nat.zero_add k).symm V := by
      conv_rhs => rw [← h0]
      ext i j; simp [castPowMatrix_apply]
    rw [heq]
    exact castPowMatrix_mem_unitaryGroup (Nat.zero_add k).symm hV
  | succ s ih =>
    have hdup := blockDirectSum_ctrlZeroBlock_one (s := s) (k := k) V
    have hU := blockDirectSum_mem_unitaryGroup ih (one_mem _)
    rw [hdup] at hU
    have heq : ctrlZeroBlock (s + 1) k V =
        castPowMatrix (show s + k + 1 = s + 1 + k by omega)
          (castPowMatrix (show s + 1 + k = s + k + 1 by omega) (ctrlZeroBlock (s + 1) k V)) := by
      ext i j; simp [castPowMatrix_apply]
    rw [heq]
    exact castPowMatrix_mem_unitaryGroup _ hU

/-- Empty circuit implements the identity gate `1` with arbitrary ancilla/borrowed registers. -/
theorem implements_nil {n a b : ℕ} :
    ImplementsWithAncillaBorrowed n a b (1 : Gate n) ([] : Circuit (n + a + b)) := by
  rw [implementsWithAncillaBorrowed_iff]
  intro x g
  rw [Circuit.eval_nil]
  symm
  refine (Finset.sum_eq_single x
    (fun y _ hy => by
      change (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x • _ = 0
      rw [Matrix.one_apply, ite_eq_right_of_eq_false _ _ (eq_false hy), zero_smul])
    (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  change (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x x • _ = _
  rw [Matrix.one_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), one_smul]

/-! ### Packet QWT (`pQWT`, Section 3, Theorem 3 of `arXiv:2309.09350`) -/

/-- Wire embedding for level `s` (`s < n`) of the packet QWT: embeds the `n - s` system qubits
onto `0 .. n - s - 1` and the `m + 1` ancillas onto `n .. n + m`, leaving the top `s` system
qubits `n - s .. n - 1` untouched. -/
def pLevelEmb (n m s : ℕ) (hs : s < n) :
    Fin ((n - s) + (m + 1) + 0) ↪ Fin (n + (m + 1) + 0) where
  toFun i :=
    if _ : i.val < n - s then ⟨i.val, by omega⟩
    else ⟨n + (i.val - (n - s)), by omega⟩
  inj' a b h := by
    have ha := a.isLt; have hb := b.isLt
    have hv := congrArg Fin.val h; dsimp only at hv
    apply Fin.ext
    by_cases ha1 : a.val < n - s <;> by_cases hb1 : b.val < n - s
    · simp only [ha1, hb1, ↓reduceDIte] at hv; exact hv
    · simp only [ha1, hb1, ↓reduceDIte] at hv; omega
    · simp only [ha1, hb1, ↓reduceDIte] at hv; omega
    · simp only [ha1, hb1, ↓reduceDIte] at hv; omega

theorem pLevelEmb_apply (n m s : ℕ) (hs : s < n) (i : Fin ((n - s) + (m + 1) + 0)) :
    pLevelEmb n m s hs i =
      if _ : i.val < n - s then ⟨i.val, by omega⟩
      else ⟨n + (i.val - (n - s)), by omega⟩ := by
  rfl

private theorem packetQWTProd_mem_unitaryGroup {K n : ℕ} (w : WaveletFilter K)
    (d : ℕ) (hdn : d ≤ n) (hMd : 2 * K ≤ 2 ^ (n - d + 1)) :
    ∀ (r : ℕ) (hrd : r ≤ d),
      packetQWTProd w n r (le_trans hrd hdn) ∈ unitaryGroup (Fin (2 ^ n)) ℂ
  | 0, _ => by rw [packetQWTProd_zero]; exact one_mem _
  | r + 1, hrd => by
    rw [packetQWTProd_succ]
    have hMr : 2 * K ≤ 2 ^ (n - r) :=
      le_trans hMd (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hstep := castPowMatrix_mem_unitaryGroup (show r + (n - r) = n by omega)
      (idTensorBlock_mem_unitaryGroup (s := r)
        (kernelMatrix_mem_unitaryGroup w (by omega) hMr))
    exact Submonoid.mul_mem _ hstep (packetQWTProd_mem_unitaryGroup w d hdn hMd r (by omega))

private theorem pLevel_implements {K n s : ℕ} (w : WaveletFilter K)
    (hs : s < n) (hMs : 2 * K ≤ 2 ^ (n - s)) :
    let M := 2 * K
    let m := clogTwo M
    let t := oaaRounds w.l1Norm⁻¹
    ∃ C : Circuit (n + (m + 1) + 0),
      Circuit.IsOver ElementaryGates C ∧
      C.length ≤ (2 * t + 1) * (125 * (n - s) + 24 * M + 1) + 114 * (n - s) + 1 ∧
      ImplementsWithAncillaBorrowed n (m + 1) 0
        (gateOfUnitary
          (castPowMatrix (show s + (n - s) = n by omega)
            (idTensorBlock s (n - s) (kernelMatrix w (n - s))))
          (castPowMatrix_mem_unitaryGroup _
            (idTensorBlock_mem_unitaryGroup (kernelMatrix_mem_unitaryGroup w (by omega) hMs))))
        C := by
  intro M m t
  obtain ⟨_, C0, _, hE0, hL0, hI0⟩ := theorem_1QWT_general w (by omega : 1 ≤ n - s) hMs
  let emb := pLevelEmb n m s hs
  let C : Circuit (n + (m + 1) + 0) := circuitMapWires emb C0
  refine ⟨C, circuitMapWires_isOver emb hE0, by rw [circuitMapWires_length]; exact hL0, ?_⟩
  rw [implementsWithAncillaBorrowed_iff] at hI0 ⊢
  intro x g
  set st := combineRegs x (fun _ : Fin (m + 1) => false) g
  let xlo : Fin (n - s) → Bool := fun i => x ⟨i.val, by omega⟩
  have hcomp : st ∘ emb =
      combineRegs xlo (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false) := by
    funext i
    dsimp only [Function.comp_apply, emb, st]
    rw [pLevelEmb_apply]
    by_cases hi : i.val < n - s
    · simp only [hi, ↓reduceDIte]
      rw [combineRegs_sys x _ g ⟨i.val, by omega⟩]
      exact (combineRegs_sys xlo _ _ ⟨i.val, hi⟩).symm
    · simp only [hi, ↓reduceDIte]
      have h1 : (⟨n + (i.val - (n - s)), by omega⟩ : Fin (n + (m + 1) + 0)) =
          ⟨n + (⟨i.val - (n - s), by omega⟩ : Fin (m + 1)).val, by omega⟩ :=
        Fin.ext rfl
      have h2 : i = ⟨(n - s) + (⟨i.val - (n - s), by omega⟩ : Fin (m + 1)).val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1, combineRegs_anc]
      conv_rhs => rw [h2]
      rw [combineRegs_anc]
  have hC0_eval := hI0 xlo (fun _ : Fin 0 => false)
  have hC0_mat : ∀ z : Fin ((n - s) + (m + 1) + 0) → Bool,
      (Circuit.matrix C0).1 z
        (combineRegs xlo (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false)) =
      if ∀ j : Fin (m + 1), z ⟨(n - s) + j.val, by omega⟩ = false then
        (gateOfUnitary (kernelMatrix w (n - s))
          (kernelMatrix_mem_unitaryGroup w (by omega) hMs)).1
          (fun i : Fin (n - s) => z ⟨i.val, by omega⟩) xlo
      else 0 := fun z => by
    have hev := congrFun (congrArg WithLp.ofLp hC0_eval) z
    have hL : (Circuit.eval C0
          (ket (combineRegs xlo (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false)))).ofLp z =
        (Circuit.matrix C0).1 z
          (combineRegs xlo (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false)) := by
      rw [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct]
      refine (Finset.sum_eq_single
        (combineRegs xlo (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false))
        (fun b _ hb => by rw [ket_apply, ite_eq_right_of_eq_false _ _ (eq_false hb), mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)).trans ?_
      rw [ket_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one]
    rw [hL] at hev; rw [hev]
    have haux : ∀ (S : Finset (Fin (n - s) → Bool))
        (f : (Fin (n - s) → Bool) → Qubits ((n - s) + (m + 1) + 0)),
        (∑ y ∈ S, f y).ofLp z = ∑ y ∈ S, (f y).ofLp z := by
      intro S f; classical
      refine Finset.induction_on S (by simp) fun a S ha ih => ?_
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
    refine (haux Finset.univ _).trans ?_
    by_cases hanc : ∀ j : Fin (m + 1), z ⟨(n - s) + j.val, by omega⟩ = false
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hanc)]
      refine (Finset.sum_eq_single (fun i : Fin (n - s) => z ⟨i.val, by omega⟩)
        (fun y _ hy => by
          have hne : z ≠ combineRegs y (fun _ : Fin (m + 1) => false)
              (fun _ : Fin 0 => false) := by
            intro heq; apply hy; funext i
            rw [heq]; exact (combineRegs_sys y _ _ i).symm
          rw [PiLp.smul_apply, smul_eq_mul, ket_apply,
            ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)).trans ?_
      have hz_eq : combineRegs (fun i : Fin (n - s) => z ⟨i.val, by omega⟩)
          (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false) = z := by
        funext p
        by_cases hp : p.val < n - s
        · exact combineRegs_sys _ _ _ ⟨p.val, hp⟩
        · have hp_eq : p = ⟨(n - s) + (⟨p.val - (n - s), by omega⟩ : Fin (m + 1)).val,
              by omega⟩ := Fin.ext (by dsimp; omega)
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
  have hL_rew : (∑ z : Fin ((n - s) + (m + 1) + 0) → Bool,
        (Circuit.matrix C0).1 z
          (combineRegs xlo (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false)) •
          ket ((splitEquiv emb).symm (z, (splitEquiv emb st).2))) =
      ∑ z : Fin ((n - s) + (m + 1) + 0) → Bool,
        (if ∀ j : Fin (m + 1), z ⟨(n - s) + j.val, by omega⟩ = false then
          (gateOfUnitary (kernelMatrix w (n - s))
            (kernelMatrix_mem_unitaryGroup w (by omega) hMs)).1
            (fun i : Fin (n - s) => z ⟨i.val, by omega⟩) xlo
        else 0) • ket ((splitEquiv emb).symm (z, (splitEquiv emb st).2)) :=
    Finset.sum_congr rfl fun z _ => by rw [hC0_mat z]
  rw [hL_rew]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun z : Fin ((n - s) + (m + 1) + 0) → Bool =>
      ∀ j : Fin (m + 1), z ⟨(n - s) + j.val, by omega⟩ = false)]
  have hzeroL : (∑ z ∈ Finset.univ.filter (fun z : Fin ((n - s) + (m + 1) + 0) → Bool =>
      ¬ ∀ j : Fin (m + 1), z ⟨(n - s) + j.val, by omega⟩ = false),
      (if ∀ j : Fin (m + 1), z ⟨(n - s) + j.val, by omega⟩ = false then
        (gateOfUnitary (kernelMatrix w (n - s))
          (kernelMatrix_mem_unitaryGroup w (by omega) hMs)).1
          (fun i : Fin (n - s) => z ⟨i.val, by omega⟩) xlo
      else 0) • ket ((splitEquiv emb).symm (z, (splitEquiv emb st).2))) = 0 := by
    refine Finset.sum_eq_zero fun z hz => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [ite_eq_right_of_eq_false _ _ (eq_false hz), zero_smul]
  conv_lhs => rw [hzeroL, add_zero]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun y : Fin n → Bool =>
      ∀ j : Fin s, y ⟨(n - s) + j.val, by omega⟩ = x ⟨(n - s) + j.val, by omega⟩)]
  have hzeroR : (∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool =>
      ¬ ∀ j : Fin s, y ⟨(n - s) + j.val, by omega⟩ = x ⟨(n - s) + j.val, by omega⟩),
      (gateOfUnitary
        (castPowMatrix (show s + (n - s) = n by omega)
          (idTensorBlock s (n - s) (kernelMatrix w (n - s))))
        (castPowMatrix_mem_unitaryGroup _
          (idTensorBlock_mem_unitaryGroup (kernelMatrix_mem_unitaryGroup w (by omega) hMs)))).1
        y x • ket (combineRegs y (fun _ : Fin (m + 1) => false) g)) = 0 := by
    refine Finset.sum_eq_zero fun y hy => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [gateOfUnitary_coe, ofFinMatrix_apply, castPowMatrix_apply, idTensorBlock_apply]
    have hdiv_ne : (bitsEquivFin n y).val / 2 ^ (n - s) ≠
        (bitsEquivFin n x).val / 2 ^ (n - s) := by
      rw [bitsEquivFin_apply_val, bitsEquivFin_apply_val,
        bitsToNat_div_pow (show s + (n - s) = n by omega),
        bitsToNat_div_pow (show s + (n - s) = n by omega)]
      intro heq
      have hfun : (fun j : Fin s => y ⟨(n - s) + j.val, by omega⟩) =
          (fun j : Fin s => x ⟨(n - s) + j.val, by omega⟩) := by
        rw [← natToBits_bitsToNat (fun j : Fin s => y ⟨(n - s) + j.val, by omega⟩),
          ← natToBits_bitsToNat (fun j : Fin s => x ⟨(n - s) + j.val, by omega⟩), heq]
      exact hy fun j => congrFun hfun j
    simp only [Fin.val_cast]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hdiv_ne), zero_smul]
  conv_lhs => rw [hzeroR, add_zero]
  refine Finset.sum_nbij
    (fun y => combineRegs (fun i : Fin (n - s) => y ⟨i.val, by omega⟩)
      (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false))
    (fun y _ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro j; exact combineRegs_anc _ _ _ j)
    (fun y₁ hy₁ y₂ hy₂ heq => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      funext p
      by_cases hp : p.val < n - s
      · have h1 := congrFun heq ⟨p.val, by omega⟩
        dsimp only at h1
        rwa [combineRegs_sys _ _ _ ⟨p.val, hp⟩, combineRegs_sys _ _ _ ⟨p.val, hp⟩] at h1
      · have hpeq : p = ⟨(n - s) + (⟨p.val - (n - s), by omega⟩ : Fin s).val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hpeq, hy₁, hy₂])
    (fun z hz => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      let y : Fin n → Bool := fun p =>
        if hp : p.val < n - s then z ⟨p.val, by omega⟩ else x p
      refine ⟨y, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, y]
        intro j
        have hnot : ¬ ((n - s) + j.val < n - s) := by omega
        simp [hnot]
      · funext p
        dsimp only
        by_cases hp : p.val < n - s
        · rw [combineRegs_sys _ _ _ ⟨p.val, hp⟩]; simp [y, hp]
        · have hp_eq : p = ⟨(n - s) + (⟨p.val - (n - s), by omega⟩ : Fin (m + 1)).val,
              by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hp_eq, combineRegs_anc, hz])
    (fun y hy => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hanc : ∀ j : Fin (m + 1),
          combineRegs (fun i : Fin (n - s) => y ⟨i.val, by omega⟩)
            (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false)
            ⟨(n - s) + j.val, by omega⟩ = false := fun j => combineRegs_anc _ _ _ j
      rw [ite_eq_left_of_eq_true _ _ (eq_true hanc)]
      congr 1
      · rw [gateOfUnitary_coe, gateOfUnitary_coe, ofFinMatrix_apply, ofFinMatrix_apply,
          castPowMatrix_apply, idTensorBlock_apply]
        simp only [Fin.val_cast]
        have hdiv : (bitsEquivFin n y).val / 2 ^ (n - s) =
            (bitsEquivFin n x).val / 2 ^ (n - s) := by
          rw [bitsEquivFin_apply_val, bitsEquivFin_apply_val,
            bitsToNat_div_pow (show s + (n - s) = n by omega),
            bitsToNat_div_pow (show s + (n - s) = n by omega)]
          congr 1; funext j; exact hy j
        rw [ite_eq_left_of_eq_true _ _ (eq_true hdiv)]
        congr 1
        · apply Fin.ext
          dsimp only
          rw [bitsEquivFin_apply_val, bitsEquivFin_apply_val,
            bitsToNat_mod_pow (show s + (n - s) = n by omega)]
          congr 1; funext i
          exact (combineRegs_sys (fun j : Fin (n - s) => y ⟨j.val, by omega⟩)
            (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false) i).symm
        · apply Fin.ext
          dsimp only
          rw [bitsEquivFin_apply_val, bitsEquivFin_apply_val,
            bitsToNat_mod_pow (show s + (n - s) = n by omega)]
      · congr 1
        funext p
        by_cases hex : ∃ i : Fin ((n - s) + (m + 1) + 0), emb i = p
        · obtain ⟨i, rfl⟩ := hex
          rw [splitEquiv_symm_apply_wire]
          dsimp only [emb]; rw [pLevelEmb_apply]
          by_cases hi : i.val < n - s
          · simp only [hi, ↓reduceDIte]
            rw [combineRegs_sys y _ g ⟨i.val, by omega⟩]
            exact (combineRegs_sys (fun j : Fin (n - s) => y ⟨j.val, by omega⟩)
              (fun _ : Fin (m + 1) => false) (fun _ : Fin 0 => false) ⟨i.val, hi⟩).symm
          · simp only [hi, ↓reduceDIte]
            have h1 : (⟨n + (i.val - (n - s)), by omega⟩ : Fin (n + (m + 1) + 0)) =
                ⟨n + (⟨i.val - (n - s), by omega⟩ : Fin (m + 1)).val, by omega⟩ :=
              Fin.ext rfl
            have h2 : i = ⟨(n - s) + (⟨i.val - (n - s), by omega⟩ : Fin (m + 1)).val,
                by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1, combineRegs_anc]
            conv_rhs => rw [h2]
            rw [combineRegs_anc]
        · rw [splitEquiv_symm_apply_of_not _ _ _ p hex, splitEquiv_apply_snd]
          have hp_lo : n - s ≤ p.val := by
            by_contra hlt; apply hex
            refine ⟨⟨p.val, by omega⟩, Fin.ext ?_⟩
            dsimp only [emb]; rw [pLevelEmb_apply]; simp [show p.val < n - s by omega]
          have hp_hi : p.val < n := by
            by_contra hge; apply hex
            refine ⟨⟨(n - s) + (p.val - n), by omega⟩, Fin.ext ?_⟩
            dsimp only [emb]; rw [pLevelEmb_apply]
            have hnot : ¬ ((n - s) + (p.val - n) < n - s) := by omega
            simp only [hnot, ↓reduceDIte]; dsimp; omega
          dsimp only [st]
          rw [combineRegs_sys y _ g ⟨p.val, hp_hi⟩, combineRegs_sys x _ g ⟨p.val, hp_hi⟩]
          have := hy ⟨p.val - (n - s), by omega⟩
          have hpeq : (⟨(n - s) + (p.val - (n - s)), by omega⟩ : Fin n) = ⟨p.val, hp_hi⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [hpeq] at this)

private theorem packetQWTProd_implements {K n : ℕ} (w : WaveletFilter K)
    (d : ℕ) (hdn : d ≤ n) (hMd : 2 * K ≤ 2 ^ (n - d + 1)) :
    ∀ (r : ℕ) (hrd : r ≤ d),
      let M := 2 * K
      let m := clogTwo M
      let t := oaaRounds w.l1Norm⁻¹
      ∃ C : Circuit (n + (m + 1) + 0),
        Circuit.IsOver ElementaryGates C ∧
        2 * C.length ≤
          ((2 * t + 1) * 125 + 114) * (2 * r * n - r * (r - 1)) +
            2 * r * ((2 * t + 1) * (24 * M + 1) + 1) ∧
        ImplementsWithAncillaBorrowed n (m + 1) 0
          (gateOfUnitary (packetQWTProd w n r (le_trans hrd hdn))
            (packetQWTProd_mem_unitaryGroup w d hdn hMd r hrd)) C
  | 0, _ => by
    intro M m t
    refine ⟨[], (fun _ h => by cases h), by simp, ?_⟩
    have h1 : gateOfUnitary (packetQWTProd w n 0 (Nat.zero_le n))
        (packetQWTProd_mem_unitaryGroup w d hdn hMd 0 (Nat.zero_le d)) = 1 := by
      apply Subtype.ext
      rw [gateOfUnitary_coe, Submonoid.coe_one, packetQWTProd_zero]
      exact ofFinMatrix_one n
    rw [h1]; exact implements_nil
  | r + 1, hrd => by
    intro M m t
    obtain ⟨Cr, hEr, hLr, hIr⟩ := packetQWTProd_implements w d hdn hMd r (by omega)
    have hMr : 2 * K ≤ 2 ^ (n - r) :=
      le_trans hMd (Nat.pow_le_pow_right (by norm_num) (by omega))
    obtain ⟨Cs, hEs, hLs, hIs⟩ := pLevel_implements w (hs := (by omega : r < n)) hMr
    refine ⟨Cr ++ Cs, (fun g hg => by
      rcases List.mem_append.mp hg with h | h
      · exact hEr g h
      · exact hEs g h), ?_, ?_⟩
    · rw [List.length_append]
      have hdiff : 2 * (r + 1) * n - (r + 1) * r =
          (2 * r * n - r * (r - 1)) + 2 * (n - r) := by
        have h1 : r * (r - 1) ≤ 2 * r * n := by
          have : r - 1 ≤ n := by omega
          nlinarith
        have h2 : (r + 1) * r ≤ 2 * (r + 1) * n := by
          have : r ≤ n := by omega
          nlinarith
        zify [h1, h2, (show r ≤ n by omega)]
        rcases r with _ | r'
        · simp
        · simp only [Nat.add_sub_cancel]; push_cast; ring
      dsimp only [M, t] at hLr hLs ⊢
      have hLs2 : 2 * Cs.length ≤
          ((2 * oaaRounds w.l1Norm⁻¹ + 1) * 125 + 114) * (2 * (n - r)) +
            2 * ((2 * oaaRounds w.l1Norm⁻¹ + 1) * (24 * (2 * K) + 1) + 1) := by
        have hmul : 2 * ((2 * oaaRounds w.l1Norm⁻¹ + 1) * (125 * (n - r) + 24 * (2 * K) + 1) +
              114 * (n - r) + 1) =
            ((2 * oaaRounds w.l1Norm⁻¹ + 1) * 125 + 114) * (2 * (n - r)) +
              2 * ((2 * oaaRounds w.l1Norm⁻¹ + 1) * (24 * (2 * K) + 1) + 1) := by ring
        omega
      rw [Nat.add_sub_cancel, hdiff]
      have hmul_rhs :
          ((2 * oaaRounds w.l1Norm⁻¹ + 1) * 125 + 114) *
              (2 * r * n - r * (r - 1) + 2 * (n - r)) =
            ((2 * oaaRounds w.l1Norm⁻¹ + 1) * 125 + 114) * (2 * r * n - r * (r - 1)) +
              ((2 * oaaRounds w.l1Norm⁻¹ + 1) * 125 + 114) * (2 * (n - r)) := Nat.mul_add _ _ _
      have hr2 : 2 * (r + 1) * ((2 * oaaRounds w.l1Norm⁻¹ + 1) * (24 * (2 * K) + 1) + 1) =
          2 * r * ((2 * oaaRounds w.l1Norm⁻¹ + 1) * (24 * (2 * K) + 1) + 1) +
            2 * ((2 * oaaRounds w.l1Norm⁻¹ + 1) * (24 * (2 * K) + 1) + 1) := by
        ring
      omega
    · have hgate :
          gateOfUnitary (packetQWTProd w n (r + 1) (le_trans hrd hdn))
            (packetQWTProd_mem_unitaryGroup w d hdn hMd (r + 1) hrd) =
          gateOfUnitary
            (castPowMatrix (show r + (n - r) = n by omega)
              (idTensorBlock r (n - r) (kernelMatrix w (n - r))))
            (castPowMatrix_mem_unitaryGroup _
              (idTensorBlock_mem_unitaryGroup (kernelMatrix_mem_unitaryGroup w (by omega) hMr))) *
          gateOfUnitary (packetQWTProd w n r (by omega))
            (packetQWTProd_mem_unitaryGroup w d hdn hMd r (by omega)) := by
        apply Subtype.ext
        rw [gateOfUnitary_coe, Submonoid.coe_mul, gateOfUnitary_coe, gateOfUnitary_coe,
          ← ofFinMatrix_mul, packetQWTProd_succ]
      rw [hgate]
      exact implements_append hIr hIs

/-- **Theorem 3 of `arXiv:2309.09350` (unconditional general form for every orthogonal wavelet)**:
for any `w : WaveletFilter K`, `1 ≤ d ≤ n`, and `M = 2K ≤ 2^{n - d + 1}`, the `d`-level packet
QWT `P_n^(d)` is implemented with `⌈log₂ M⌉ + 1` ancillas, `0` borrowed qubits, exact OAA round
count `t = oaaRounds w.l1Norm⁻¹ ≤ ⌈√M⌉`, and elementary gate count satisfying
`2 * C.length ≤ ((2t + 1) * 125 + 114) * (2 d n - d (d - 1)) + 2 d ((2t + 1) (24 M + 1) + 1)`. -/
theorem theorem_pQWT_general {K n d : ℕ} (w : WaveletFilter K) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hMd : 2 * K ≤ 2 ^ (n - d + 1)) :
    let M := 2 * K
    let m := clogTwo M
    let t := oaaRounds w.l1Norm⁻¹
    t ≤ Nat.ceil (Real.sqrt (M : ℝ)) ∧
    ∃ C : Circuit (n + (m + 1) + 0),
      Circuit.IsOver ElementaryGates C ∧
      2 * C.length ≤
        ((2 * t + 1) * 125 + 114) * (2 * d * n - d * (d - 1)) +
          2 * d * ((2 * t + 1) * (24 * M + 1) + 1) ∧
      ImplementsWithAncillaBorrowed n (m + 1) 0
        (gateOfUnitary (packetQWT w n d) (packetQWT_mem_unitaryGroup w d n hd hdn hMd)) C := by
  intro M m t
  have ht_le : t ≤ Nat.ceil (Real.sqrt (M : ℝ)) := by
    have h1 := oaaRounds_le_ceil_inv (inv_pos.mpr w.l1Norm_pos)
      (inv_le_one_of_one_le₀ (le_of_lt w.one_lt_l1Norm))
    rw [inv_inv] at h1
    exact le_trans h1 (Nat.ceil_mono (by simpa [M, Nat.cast_mul, Nat.cast_ofNat] using
      w.l1Norm_le_sqrt_order))
  refine ⟨ht_le, ?_⟩
  obtain ⟨C, hE, hL, hI⟩ := packetQWTProd_implements w d hdn hMd d le_rfl
  refine ⟨C, hE, hL, ?_⟩
  have heq : gateOfUnitary (packetQWT w n d) (packetQWT_mem_unitaryGroup w d n hd hdn hMd) =
      gateOfUnitary (packetQWTProd w n d hdn)
        (packetQWTProd_mem_unitaryGroup w d hdn hMd d le_rfl) := by
    apply Subtype.ext
    rw [gateOfUnitary_coe, gateOfUnitary_coe, packetQWT_eq_prod w d n hdn]
  rwa [heq]

/-- **Theorem 3 of `arXiv:2309.09350` (constant-round natural bound under `1 / 4 < 1 / h`)**. -/
theorem theorem_pQWT_bounded {K n d : ℕ} (w : WaveletFilter K) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hMd : 2 * K ≤ 2 ^ (n - d + 1)) (hamp : (1 : ℝ) / 4 < w.l1Norm⁻¹) :
    let M := 2 * K
    let m := clogTwo M
    ∃ C : Circuit (n + (m + 1) + 0),
      Circuit.IsOver ElementaryGates C ∧
      2 * C.length ≤ 989 * (2 * d * n - d * (d - 1)) + 2 * d * (168 * M + 8) ∧
      ImplementsWithAncillaBorrowed n (m + 1) 0
        (gateOfUnitary (packetQWT w n d) (packetQWT_mem_unitaryGroup w d n hd hdn hMd)) C := by
  intro M m
  have ht3 : oaaRounds w.l1Norm⁻¹ ≤ 3 :=
    oaaRounds_le_three_of_gt_quarter hamp (inv_le_one_of_one_le₀ (le_of_lt w.one_lt_l1Norm))
  obtain ⟨_, C, hE, hL, hI⟩ := theorem_pQWT_general w hd hdn hMd
  refine ⟨C, hE, ?_, hI⟩
  have h1 : (2 * oaaRounds w.l1Norm⁻¹ + 1) * 125 + 114 ≤ 989 := by omega
  have h2 : (2 * oaaRounds w.l1Norm⁻¹ + 1) * (24 * M + 1) + 1 ≤ 168 * M + 8 := by
    have : (2 * oaaRounds w.l1Norm⁻¹ + 1) * (24 * M + 1) ≤ 7 * (24 * M + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hm1 := Nat.mul_le_mul_right (2 * d * n - d * (d - 1)) h1
  have hm2 := Nat.mul_le_mul_left (2 * d) h2
  dsimp only [M] at hL hm2 ⊢
  omega

/-- **Theorem 3 of `arXiv:2309.09350` (`O(d n - d²/2) + O(d M^{3/2})` form)**:
for any orthogonal wavelet filter of order `M = 2K ≤ 2^{n - d + 1}` (`1 ≤ d ≤ n`) with
`1 / 4 < 1 / h`, the `d`-level packet QWT `P_n^(d)` on `n` qubits is implemented using
`⌈log₂ M⌉ + 1` ancillas, `0` borrowed qubits, and
`≤ 989 (d n - d² / 2) + 420 d M^{3/2}` elementary gates. -/
theorem theorem_pQWT {K n d : ℕ} (w : WaveletFilter K) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hMd : 2 * K ≤ 2 ^ (n - d + 1)) (hamp : (1 : ℝ) / 4 < w.l1Norm⁻¹) :
    let M := 2 * K
    let m := clogTwo M
    ∃ C : Circuit (n + (m + 1) + 0),
      Circuit.IsOver ElementaryGates C ∧
      (C.length : ℝ) ≤
        989 * ((d : ℝ) * (n : ℝ) - (d : ℝ) ^ 2 / 2) + 420 * (d : ℝ) * ((M : ℝ) ^ ((3 : ℝ) / 2)) ∧
      ImplementsWithAncillaBorrowed n (m + 1) 0
        (gateOfUnitary (packetQWT w n d) (packetQWT_mem_unitaryGroup w d n hd hdn hMd)) C := by
  intro M m
  have hK := w.pos_index
  obtain ⟨C, hE, hL, hI⟩ := theorem_pQWT_bounded w hd hdn hMd hamp
  refine ⟨C, hE, ?_, hI⟩
  have hsub1 : d * (d - 1) ≤ 2 * d * n := by
    have : d - 1 ≤ n := by omega
    nlinarith
  have hsub_cast : ((2 * d * n - d * (d - 1) : ℕ) : ℝ) =
      2 * (d : ℝ) * (n : ℝ) - (d : ℝ) ^ 2 + (d : ℝ) := by
    rw [Nat.cast_sub hsub1, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub hd, Nat.cast_one]
    ring
  have hL_r : 2 * (C.length : ℝ) ≤
      989 * (2 * (d : ℝ) * (n : ℝ) - (d : ℝ) ^ 2 + (d : ℝ)) +
        2 * (d : ℝ) * (168 * (M : ℝ) + 8) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hL
    dsimp only [M] at h ⊢
    push_cast at h ⊢
    rwa [hsub_cast] at h
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 2 ≤ M by dsimp [M]; omega)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
  have hM_le : (M : ℝ) ≤ (M : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (M : ℝ) = (M : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (M : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have h1 : (d : ℝ) * (M : ℝ) ≤ (d : ℝ) * ((M : ℝ) ^ ((3 : ℝ) / 2)) :=
    mul_le_mul_of_nonneg_left hM_le hd0
  nlinarith

/-- Worst-case quadratic `O(n²)` gate bound for `d`-level packet QWT when `d ≤ n`
(Section 1, L151–152). -/
theorem cor_pQWT_quadratic {K n d : ℕ} (w : WaveletFilter K) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hMd : 2 * K ≤ 2 ^ (n - d + 1)) (hamp : (1 : ℝ) / 4 < w.l1Norm⁻¹) :
    let M := 2 * K
    let m := clogTwo M
    ∃ C : Circuit (n + (m + 1) + 0),
      Circuit.IsOver ElementaryGates C ∧
      (C.length : ℝ) ≤
        989 * (n : ℝ) ^ 2 + 420 * (n : ℝ) * ((M : ℝ) ^ ((3 : ℝ) / 2)) ∧
      ImplementsWithAncillaBorrowed n (m + 1) 0
        (gateOfUnitary (packetQWT w n d) (packetQWT_mem_unitaryGroup w d n hd hdn hMd)) C := by
  intro M m
  obtain ⟨C, hE, hL, hI⟩ := theorem_pQWT w hd hdn hMd hamp
  refine ⟨C, hE, ?_, hI⟩
  have hdn_r : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hM0 : (0 : ℝ) ≤ (M : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg M) _
  have h1 : (d : ℝ) * (n : ℝ) - (d : ℝ) ^ 2 / 2 ≤ (n : ℝ) ^ 2 := by nlinarith
  have h2 : (d : ℝ) * ((M : ℝ) ^ ((3 : ℝ) / 2)) ≤ (n : ℝ) * ((M : ℝ) ^ ((3 : ℝ) / 2)) :=
    mul_le_mul_of_nonneg_right hdn_r hM0
  linarith

end Papers.arxiv_2309_09350
