module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niall F. Robertson, Albert Akhriev, Jiri
   Vala, Sergiy Zhuk, "Approximate Quantum Compiling for Quantum Simulation: A Tensor Network
   based approach", arXiv:2301.08609, https://arxiv.org/abs/2301.08609, DOI:
   https://doi.org/10.1145/3731251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08609.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Product States, tensor-network contraction, and gate updates (§2.2, §3)

This module formalizes Section 2.2 ("Matrix Product States", `main.tex:133–158`) and the MPS
overlap, fidelity, and gate-update identities of Section 3 (`main.tex:212–235`) of Robertson,
Akhriev, Vala, and Zhuk (`arXiv:2301.08609`).

## Main definitions

* `productMPS`, `basisStateMPS`, `neelMPS`, `zeroMPS`: bond-dimension-1 MPS representations of
  product states, computational basis states, the Néel state `|1010...10⟩`, and `|0⋯0⟩`.
* `mpsUnfolding`: bipartite matrix unfolding of an `n`-qubit MPS across cut `k ≤ n`.
* `mpsApplySingleQubit`, `mpsApplyBitFlip`: exact single-qubit and bit-flip (`X_j`) updates on an
  MPS preserving all bond dimensions.
* `mpsApplyTwoQubitDecomp`: exact adjacent two-qubit operator update on an MPS given a bond-rank
  `R` operator decomposition `U = ∑_{r < R} F_r ⊗ G_r`.

## Main results

* **MPS universality (Eq. (6), `main.tex:140–146`)**: `exists_mps_of_state` proves that every
  `n`-qubit state `ψ : Qubits n` admits an exact MPS representation with bond dimensions
  `χ_k = 2 ^ min k (n - k)` (hence `maxBondDim ≤ 2 ^ (n / 2)`).
* **Bipartite rank bound (`main.tex:146`)**: `rank_mpsUnfolding_le_bondDim` proves that the matrix
  unfolding of an MPS across cut `k` has rank at most `χ_k`.
* **Tensor-network inner product & fidelity (Eq. (9)–(11), Fig. 6, `main.tex:157, 214–235`)**:
  `inner_mpsState_eq_mpsContractInner`, `mpsTransferProd_eq_mpsEnv`, `stateFidelity_mpsState`,
  `stateFidelity_le_one`, and `stateFidelity_eq_one_iff` (unit states have fidelity 1 iff equal up
  to a global phase).
* **Gate updates (`main.tex:67, 212`)**: `mpsState_applySingleQubit`, `mpsState_applyBitFlip`,
  `mpsState_applyTwoQubitDecomp`, and `exists_mps_apply_adjacent_cnot` (CNOT increases the cut
  bond dimension by at most a factor of 2).
-/

public section

namespace Papers.arxiv_2301_08609

open Matrix Finset Cslib.Quantum
open scoped Kronecker

/-! ### Product states, Néel state, and zero state as bond-dimension-1 MPS -/

/-- Bond-dimension-1 MPS representing the product state `⨂_{k=0}^{n-1} (v k 0 |0⟩ + v k 1 |1⟩)`. -/
noncomputable def productMPS {n : ℕ} (v : Fin n → Bool → ℂ) : MatrixProductState n where
  bondDim := fun _ => 1
  leftBound := rfl
  rightBound := rfl
  tensor := fun k b _ _ => v k b

/-- A product-state MPS has maximum bond dimension `1`. -/
theorem maxBondDim_productMPS {n : ℕ} (v : Fin n → Bool → ℂ) :
    maxBondDim (productMPS v) = 1 := by
  rw [maxBondDim_eq]
  apply le_antisymm
  · refine Finset.sup_le fun _ _ => le_rfl
  · exact Finset.le_sup (f := fun _ => 1) (Finset.mem_range.mpr (Nat.zero_lt_succ n))

/-- The amplitude of `productMPS v` on bitstring `x` is the product `∏ k, v k (x k)`. -/
theorem mpsAmplitude_productMPS {n : ℕ} (v : Fin n → Bool → ℂ) (x : Fin n → Bool) :
    mpsAmplitude (productMPS v) x = ∏ k : Fin n, v k (x k) := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ n) (α : Fin ((productMPS v).bondDim k)),
      mpsPrefixVec (productMPS v) x k hk α =
        ∏ i : Fin k, v ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ (x ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) := by
    intro k
    induction k with
    | zero => intro hk α; simp [mpsPrefixVec_zero]
    | succ k ih =>
      intro hk α
      rw [mpsPrefixVec_succ]
      change ∑ α_1 : Fin 1, mpsPrefixVec (productMPS v) x k (Nat.le_of_succ_le hk) α_1 *
        v ⟨k, hk⟩ (x ⟨k, hk⟩) = _
      rw [Fin.sum_univ_one]
      have h0 : mpsPrefixVec (productMPS v) x k (Nat.le_of_succ_le hk) (0 : Fin 1) =
          ∏ i : Fin k, v ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩
            (x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩) :=
        ih (Nat.le_of_succ_le hk) (0 : Fin 1)
      rw [h0, Fin.prod_univ_castSucc]
      rfl
  rw [mpsAmplitude_eq]
  exact hpref n le_rfl _

/-- Bond-dimension-1 MPS representing any computational basis state `|x₀⟩`. -/
noncomputable def basisStateMPS {n : ℕ} (x₀ : Fin n → Bool) : MatrixProductState n :=
  productMPS fun k b => if b = x₀ k then 1 else 0

/-- `basisStateMPS x₀` represents the basis state `|x₀⟩` with bond dimension `1`. -/
theorem mpsState_basisStateMPS {n : ℕ} (x₀ : Fin n → Bool) :
    mpsState (basisStateMPS x₀) = ket x₀ := by
  ext x
  rw [mpsState_ofLp, basisStateMPS, mpsAmplitude_productMPS, ket_apply]
  by_cases h : x = x₀
  · subst h; simp
  · rw [ite_eq_right h]
    have hex : ∃ k : Fin n, x k ≠ x₀ k := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- Bond-dimension-1 MPS for the Néel state `|1010...10⟩` (`main.tex:98, 146`). -/
noncomputable def neelMPS (n : ℕ) : MatrixProductState n :=
  basisStateMPS (neelBitstring n)

/-- `neelMPS n` has maximum bond dimension `1` and evaluates to `neelState n`. -/
theorem mpsState_neelMPS (n : ℕ) : mpsState (neelMPS n) = neelState n := by
  rw [neelMPS, mpsState_basisStateMPS, neelState_eq]

/-- `maxBondDim (neelMPS n) = 1`. -/
theorem maxBondDim_neelMPS (n : ℕ) : maxBondDim (neelMPS n) = 1 :=
  maxBondDim_productMPS _

/-- Bond-dimension-1 MPS for the all-zero state `|0⋯0⟩`. -/
noncomputable def zeroMPS (n : ℕ) : MatrixProductState n :=
  basisStateMPS (fun _ => false)

/-- `zeroMPS n` evaluates to `zeroState n` with bond dimension `1`. -/
theorem mpsState_zeroMPS (n : ℕ) : mpsState (zeroMPS n) = zeroState n := by
  rw [zeroMPS, mpsState_basisStateMPS, zeroState_eq]

/-! ### MPS Universality: every `n`-qubit state is an exact MPS (Eq. (6), `main.tex:140–146`) -/

/-- Binary encoding of a `d`-bit vector `Fin d → Bool` as a natural number `< 2 ^ d`. -/
private def bitsToNat : ∀ {d : ℕ}, (Fin d → Bool) → ℕ
  | 0, _ => 0
  | d + 1, x => 2 * bitsToNat (fun i : Fin d => x i.castSucc) + (x (Fin.last d)).toNat

private theorem bitsToNat_lt : ∀ {d : ℕ} (x : Fin d → Bool), bitsToNat x < 2 ^ d
  | 0, _ => Nat.zero_lt_one
  | d + 1, x => by
    have ih := bitsToNat_lt (fun i : Fin d => x i.castSucc)
    have hb : (x (Fin.last d)).toNat ≤ 1 := by cases x (Fin.last d) <;> simp
    rw [bitsToNat, pow_succ']
    omega

/-- Binary decoding of `m : ℕ` into a `d`-bit vector `Fin d → Bool` (big-endian, matching
`bitsToNat`). -/
private def natToBits : ∀ (d : ℕ), ℕ → (Fin d → Bool)
  | 0, _ => Fin.elim0
  | d + 1, m =>
    Fin.snoc (natToBits d (m / 2)) (decide (m % 2 = 1))

private theorem natToBits_bitsToNat : ∀ {d : ℕ} (x : Fin d → Bool),
    natToBits d (bitsToNat x) = x
  | 0, x => by funext i; exact Fin.elim0 i
  | d + 1, x => by
    funext i
    rw [bitsToNat, natToBits]
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.snoc_last]
      cases x (Fin.last d) <;> simp
    · intro j
      rw [Fin.snoc_castSucc]
      have hdiv : (2 * bitsToNat (fun k : Fin d => x k.castSucc) + (x (Fin.last d)).toNat) / 2 =
          bitsToNat (fun k : Fin d => x k.castSucc) := by
        cases x (Fin.last d) <;> simp; omega
      rw [hdiv, natToBits_bitsToNat]

private theorem bitsToNat_natToBits : ∀ {d : ℕ} {m : ℕ} (_ : m < 2 ^ d),
    bitsToNat (natToBits d m) = m
  | 0, m, hm => by simp [bitsToNat]; omega
  | d + 1, m, hm => by
    rw [natToBits, bitsToNat]
    have h1 : (fun i : Fin d =>
        (Fin.snoc (α := fun _ => Bool) (natToBits d (m / 2)) (decide (m % 2 = 1))) i.castSucc) =
        natToBits d (m / 2) := by
      funext i; exact Fin.snoc_castSucc _ _ _
    rw [h1, Fin.snoc_last]
    have hlt : m / 2 < 2 ^ d := by rw [pow_succ'] at hm; omega
    rw [bitsToNat_natToBits hlt]
    have hmod : (decide (m % 2 = 1)).toNat = m % 2 := by
      by_cases h : m % 2 = 1 <;> simp [h]; omega
    rw [hmod]
    omega

/-- Big-endian prefix-suffix concatenation `(a : Fin k → Bool, b : Fin (n - k) → Bool)` into
`Fin n → Bool`. -/
private def joinBits {n k : ℕ} (hk : k ≤ n) (a : Fin k → Bool) (b : Fin (n - k) → Bool) :
    Fin n → Bool :=
  fun i => if h : i.1 < k then a ⟨i.1, h⟩ else b ⟨i.1 - k, by omega⟩

private theorem joinBits_lt {n k : ℕ} (hk : k ≤ n) (a : Fin k → Bool) (b : Fin (n - k) → Bool)
    (i : Fin n) (hi : i.1 < k) : joinBits hk a b i = a ⟨i.1, hi⟩ := by
  simp [joinBits, hi]

private theorem joinBits_ge {n k : ℕ} (hk : k ≤ n) (a : Fin k → Bool) (b : Fin (n - k) → Bool)
    (i : Fin n) (hi : ¬i.1 < k) : joinBits hk a b i = b ⟨i.1 - k, by omega⟩ := by
  simp [joinBits, hi]

/-- LSB-first bit decoding of a natural number `m` into `Fin d → Bool`. -/
private def natToBitsLSB : ∀ (d : ℕ), ℕ → (Fin d → Bool)
  | 0, _ => Fin.elim0
  | d + 1, m => Fin.cons (decide (m % 2 = 1)) (natToBitsLSB d (m / 2))

private theorem joinBits_lsb_step {n k : ℕ} (hk : k + 1 ≤ n)
    (x : Fin n → Bool) (β : ℕ) :
    joinBits (Nat.le_of_succ_le hk)
        (fun i : Fin k => x ⟨i.1, by omega⟩)
        (natToBitsLSB (n - k) (2 * β + (x ⟨k, hk⟩).toNat)) =
      joinBits hk
        (fun i : Fin (k + 1) => x ⟨i.1, by omega⟩)
        (natToBitsLSB (n - (k + 1)) β) := by
  funext i
  by_cases h1 : i.1 < k
  · have h2 : i.1 < k + 1 := by omega
    rw [joinBits_lt _ _ _ i h1, joinBits_lt _ _ _ i h2]
  · by_cases h2 : i.1 = k
    · have h3 : i.1 < k + 1 := by omega
      rw [joinBits_ge _ _ _ i h1, joinBits_lt _ _ _ i h3]
      have hnk : n - k = (n - (k + 1)) + 1 := by omega
      have hidx : (⟨i.1 - k, by omega⟩ : Fin (n - k)) = Fin.cast hnk.symm 0 := by
        ext; simp [h2]
      rw [hidx]
      have hcast : ∀ (a b : ℕ) (hab : a = b) (m : ℕ) (idx : Fin b),
          natToBitsLSB a m (Fin.cast hab.symm idx) = natToBitsLSB b m idx := by
        intro a b hab m idx; subst hab; rfl
      rw [hcast (n - k) ((n - (k + 1)) + 1) hnk, natToBitsLSB, Fin.cons_zero]
      have hx : x ⟨i.1, by omega⟩ = x ⟨k, hk⟩ := congr_arg x (Fin.ext h2)
      rw [hx]
      cases x ⟨k, hk⟩ <;> simp
    · have h3 : ¬i.1 < k + 1 := by omega
      rw [joinBits_ge _ _ _ i h1, joinBits_ge _ _ _ i h3]
      have hnk : n - k = (n - (k + 1)) + 1 := by omega
      have hidx : (⟨i.1 - k, by omega⟩ : Fin (n - k)) =
          Fin.cast hnk.symm (Fin.succ ⟨i.1 - (k + 1), by omega⟩) := by
        ext; simp; omega
      rw [hidx]
      have hcast : ∀ (a b : ℕ) (hab : a = b) (m : ℕ) (idx : Fin b),
          natToBitsLSB a m (Fin.cast hab.symm idx) = natToBitsLSB b m idx := by
        intro a b hab m idx; subst hab; rfl
      rw [hcast (n - k) ((n - (k + 1)) + 1) hnk, natToBitsLSB, Fin.cons_succ]
      have hdiv : (2 * β + (x ⟨k, hk⟩).toNat) / 2 = β := by
        cases x ⟨k, hk⟩ <;> simp; omega
      rw [hdiv]

/-- **Universality of Matrix Product States** (Eq. (6), `main.tex:140–146`):
every quantum state `ψ : Qubits n` on `n ≥ 1` qubits admits an exact MPS representation `A` with
bond dimensions `χ_k = 2 ^ min k (n - k)` (hence `maxBondDim A ≤ 2 ^ (n / 2)`). -/
theorem exists_mps_of_state {n : ℕ} (hn : 1 ≤ n) (ψ : Qubits n) :
    ∃ A : MatrixProductState n,
      mpsState A = ψ ∧
      (∀ k ≤ n, A.bondDim k = 2 ^ min k (n - k)) ∧
      maxBondDim A ≤ 2 ^ (n / 2) := by
  let m : ℕ := n / 2
  let χ : ℕ → ℕ := fun k => 2 ^ min k (n - k)
  let T : (k : Fin n) → Bool → Matrix (Fin (χ k.1)) (Fin (χ (k.1 + 1))) ℂ :=
    fun k b α β =>
      if hlt : k.1 < m then
        if β.1 = 2 * α.1 + b.toNat then 1 else 0
      else if heq : k.1 = m then
        ψ.ofLp (joinBits (show m + 1 ≤ n by omega)
          (Fin.snoc (natToBits m α.1) b) (natToBitsLSB (n - (m + 1)) β.1))
      else
        if α.1 = 2 * β.1 + b.toNat then 1 else 0
  let A : MatrixProductState n :=
    { bondDim := χ
      leftBound := by simp [χ]
      rightBound := by simp [χ]
      tensor := T }
  have hχ_left : ∀ k ≤ m, χ k = 2 ^ k := fun k hk => by
    simp only [χ]
    congr 1
    exact Nat.min_eq_left (by omega)
  have hχ_right : ∀ k, m < k → k ≤ n → χ k = 2 ^ (n - k) := fun k hk hkn => by
    simp only [χ]
    congr 1
    exact Nat.min_eq_right (by omega)
  have hleft : ∀ (k : ℕ) (hk : k ≤ m) (x : Fin n → Bool) (α : Fin (χ k)),
      mpsPrefixVec A x k (by omega) α =
        if α.1 = bitsToNat (fun i : Fin k => x ⟨i.1, by omega⟩) then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro _ x α
      have h0 : χ 0 = 1 := by simp [χ]
      have hα : α.1 = 0 := by have := Nat.lt_of_lt_of_eq α.2 h0; omega
      simp [bitsToNat, hα]
    | succ k ih =>
      intro hk x β
      rw [mpsPrefixVec_succ]
      have hkm : k < m := by omega
      have hbn_lt : bitsToNat (fun i : Fin k => x ⟨i.1, by omega⟩) < χ k := by
        rw [hχ_left k (by omega)]
        exact bitsToNat_lt _
      let α0 : Fin (χ k) := ⟨bitsToNat (fun i : Fin k => x ⟨i.1, by omega⟩), hbn_lt⟩
      rw [Finset.sum_eq_single α0]
      · rw [ih (by omega) x α0]
        simp only [α0, ↓reduceIte, one_mul]
        change T ⟨k, by omega⟩ (x ⟨k, by omega⟩) α0 β = _
        simp only [T, hkm, ↓reduceDIte]
        have hbits : bitsToNat (fun i : Fin (k + 1) => x ⟨i.1, by omega⟩) =
            2 * bitsToNat (fun i : Fin k => x ⟨i.1, by omega⟩) + (x ⟨k, by omega⟩).toNat := by
          rw [bitsToNat]
          rfl
        rw [hbits]
      · intro α _ hαne
        rw [ih (by omega) x α]
        have hne : α.1 ≠ bitsToNat (fun i : Fin k => x ⟨i.1, by omega⟩) := by
          intro heq
          exact hαne (Fin.ext heq)
        rw [ite_eq_right hne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ α0) h
  have hright : ∀ (k : ℕ) (hmk : m < k) (hkn : k ≤ n) (x : Fin n → Bool) (β : Fin (χ k)),
      mpsPrefixVec A x k hkn β =
        ψ.ofLp (joinBits hkn (fun i : Fin k => x ⟨i.1, by omega⟩)
          (natToBitsLSB (n - k) β.1)) := by
    intro k
    induction k with
    | zero => intro hmk; omega
    | succ k ih =>
      intro hmk hkn x β
      rw [mpsPrefixVec_succ]
      by_cases hkm : k = m
      · subst hkm
        have hbn_lt : bitsToNat (fun i : Fin m => x ⟨i.1, by omega⟩) < χ m := by
          rw [hχ_left m le_rfl]
          exact bitsToNat_lt _
        let α0 : Fin (χ m) := ⟨bitsToNat (fun i : Fin m => x ⟨i.1, by omega⟩), hbn_lt⟩
        rw [Finset.sum_eq_single α0]
        · rw [hleft m le_rfl x α0]
          simp only [α0, ↓reduceIte, one_mul]
          change T ⟨m, hkn⟩ (x ⟨m, hkn⟩) α0 β = _
          simp only [T, lt_irrefl, ↓reduceDIte]
          apply congr_arg ψ.ofLp
          rw [natToBits_bitsToNat]
          congr 1
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j; simp
        · intro α _ hαne
          rw [hleft m le_rfl x α]
          have hne : α.1 ≠ bitsToNat (fun i : Fin m => x ⟨i.1, by omega⟩) := fun heq =>
            hαne (Fin.ext heq)
          rw [ite_eq_right hne, zero_mul]
        · intro h; exact absurd (Finset.mem_univ α0) h
      · have hmk' : m < k := by omega
        have hβlt : β.1 < 2 ^ (n - (k + 1)) :=
          Nat.lt_of_lt_of_eq β.2 (hχ_right (k + 1) (by omega) hkn)
        have hα0_lt : 2 * β.1 + (x ⟨k, hkn⟩).toNat < χ k := by
          rw [hχ_right k hmk' (by omega)]
          have hnk : n - k = (n - (k + 1)) + 1 := by omega
          rw [hnk, pow_succ']
          cases x ⟨k, hkn⟩ <;> simp <;> omega
        let α0 : Fin (χ k) := ⟨2 * β.1 + (x ⟨k, hkn⟩).toNat, hα0_lt⟩
        rw [Finset.sum_eq_single α0]
        · rw [ih hmk' (by omega) x α0]
          change _ * T ⟨k, hkn⟩ (x ⟨k, hkn⟩) α0 β = _
          have hnotlt : ¬k < m := by omega
          simp only [T, hnotlt, hkm, ↓reduceDIte, α0, ↓reduceIte, mul_one]
          exact congr_arg ψ.ofLp (joinBits_lsb_step hkn x β.1)
        · intro α _ hαne
          change _ * T ⟨k, hkn⟩ (x ⟨k, hkn⟩) α β = 0
          have hnotlt : ¬k < m := by omega
          simp only [T, hnotlt, hkm, ↓reduceDIte]
          have hne : α.1 ≠ 2 * β.1 + (x ⟨k, hkn⟩).toNat := fun heq => hαne (Fin.ext heq)
          rw [ite_eq_right hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ α0) h
  refine ⟨A, ?_, fun k _ => rfl, ?_⟩
  · ext x
    rw [mpsState_ofLp, mpsAmplitude_eq]
    have hmn : m < n := by omega
    rw [hright n hmn le_rfl x]
    apply congr_arg ψ.ofLp
    funext i
    rw [joinBits_lt le_rfl _ _ i i.2]
  · rw [maxBondDim_eq]
    refine Finset.sup_le fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact Nat.pow_le_pow_right (by omega) (by omega)

/-! ### Bipartite matrix unfolding and rank bound (`main.tex:146`) -/

/-- Right-to-left suffix contraction vector `A^{(k)}_{x_k} ⋯ A^{(n-1)}_{x_{n-1}}` of an MPS. -/
noncomputable def mpsSuffixVec {n : ℕ} (mps : MatrixProductState n) (x : Fin n → Bool) :
    (r : ℕ) → (hr : r ≤ n) → (Fin (mps.bondDim (n - r)) → ℂ)
  | 0, _ => fun _ => 1
  | r + 1, hr =>
    fun α =>
      ∑ β : Fin (mps.bondDim (n - r)),
        mps.tensor ⟨n - (r + 1), by omega⟩ (x ⟨n - (r + 1), by omega⟩)
          α (β.cast (by rw [show n - r = (n - (r + 1)) + 1 by omega])) *
        mpsSuffixVec mps x r (Nat.le_of_succ_le hr) β

/-- Bipartite matrix unfolding of `mpsState A` across cut `k ≤ n`: rows index the left `k`
qubits and columns index the right `n - k` qubits (`main.tex:146`). -/
noncomputable def mpsUnfolding {n : ℕ} (A : MatrixProductState n) (k : ℕ) (hk : k ≤ n) :
    Matrix (Fin k → Bool) (Fin (n - k) → Bool) ℂ :=
  fun xL xR => mpsAmplitude A (joinBits hk xL xR)

private theorem mpsPrefixVec_eq_sum_mul_suffix {n : ℕ} (A : MatrixProductState n)
    (x : Fin n → Bool) :
    ∀ (r : ℕ) (hr : r ≤ n),
      mpsAmplitude A x =
        ∑ α : Fin (A.bondDim (n - r)),
          mpsPrefixVec A x (n - r) (Nat.sub_le n r) α * mpsSuffixVec A x r hr α := by
  intro r
  induction r with
  | zero =>
    intro _
    simp only [Nat.sub_zero, mpsSuffixVec, mul_one]
    have h1 : A.bondDim n = 1 := A.rightBound
    rw [mpsAmplitude_eq]
    rw [Finset.sum_eq_single ⟨0, by rw [h1]; exact Nat.zero_lt_one⟩]
    · intro α _ hα
      exfalso
      apply hα
      ext
      have := α.2
      omega
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ r ih =>
    intro hr
    rw [ih (Nat.le_of_succ_le hr)]
    have hstep : n - r = (n - (r + 1)) + 1 := by omega
    have hsum :
        ∑ β : Fin (A.bondDim (n - r)),
            mpsPrefixVec A x (n - r) (Nat.sub_le n r) β *
              mpsSuffixVec A x r (Nat.le_of_succ_le hr) β =
          ∑ β : Fin (A.bondDim ((n - (r + 1)) + 1)),
            mpsPrefixVec A x ((n - (r + 1)) + 1) (by omega) β *
              mpsSuffixVec A x r (Nat.le_of_succ_le hr) (β.cast (by rw [hstep])) := by
      refine Finset.sum_nbij (fun β => β.cast (by rw [hstep]))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ hab => by ext; simpa using congr_arg Fin.val hab)
        (fun β _ => ⟨β.cast (by rw [hstep]), Finset.mem_univ _, by ext; simp⟩)
        (fun β _ => ?_)
      have hcast : ∀ (k1 k2 : ℕ) (heq : k1 = k2) (h1 : k1 ≤ n) (h2 : k2 ≤ n)
          (idx : Fin (A.bondDim k1)),
          mpsPrefixVec A x k1 h1 idx = mpsPrefixVec A x k2 h2 (idx.cast (by rw [heq])) := by
        intro k1 k2 heq h1 h2 idx; subst heq; rfl
      rw [hcast (n - r) ((n - (r + 1)) + 1) hstep (Nat.sub_le n r) (by omega) β]
      have hback : (β.cast (by rw [hstep]) : Fin (A.bondDim ((n - (r + 1)) + 1))).cast
          (by rw [hstep]) = β := by ext; simp
      rw [hback]
    rw [hsum]
    simp only [mpsPrefixVec_succ, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [mpsSuffixVec, Finset.mul_sum]
    refine Finset.sum_nbij (fun β => β.cast (by rw [hstep]))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hab => by ext; simpa using congr_arg Fin.val hab)
      (fun β _ => ⟨β.cast (by rw [hstep]), Finset.mem_univ _, by ext; simp⟩)
      (fun β _ => ?_)
    have hcast_eq : (β.cast (by rw [hstep]) : Fin (A.bondDim (n - r))).cast
        (by rw [hstep]) = β := by ext; simp
    rw [hcast_eq, mul_assoc]

private theorem mpsPrefixVec_eq_of_agree_lt {n : ℕ} (A : MatrixProductState n)
    {x y : Fin n → Bool} :
    ∀ (k : ℕ) (hk : k ≤ n), (∀ i : Fin n, i.1 < k → x i = y i) →
      mpsPrefixVec A x k hk = mpsPrefixVec A y k hk := by
  intro k
  induction k with
  | zero => intro _ _; funext α; simp [mpsPrefixVec_zero]
  | succ k ih =>
    intro hk hagree
    funext β
    simp only [mpsPrefixVec_succ]
    rw [ih (Nat.le_of_succ_le hk) (fun i hi => hagree i (by omega)),
      hagree ⟨k, hk⟩ (Nat.lt_succ_self k)]

private theorem mpsSuffixVec_eq_of_agree_ge {n : ℕ} (A : MatrixProductState n)
    {x y : Fin n → Bool} :
    ∀ (r : ℕ) (hr : r ≤ n), (∀ i : Fin n, n - r ≤ i.1 → x i = y i) →
      mpsSuffixVec A x r hr = mpsSuffixVec A y r hr := by
  intro r
  induction r with
  | zero => intro _ _; funext α; rfl
  | succ r ih =>
    intro hr hagree
    funext α
    simp only [mpsSuffixVec]
    rw [ih (Nat.le_of_succ_le hr) (fun i hi => hagree i (by omega)),
      hagree ⟨n - (r + 1), by omega⟩ (le_rfl)]

/-- **Bipartite rank bound (`main.tex:146`)**: the matrix unfolding of an `n`-qubit MPS `A` across
any bipartition cut `k ≤ n` has rank at most the bond dimension `A.bondDim k`. -/
theorem rank_mpsUnfolding_le_bondDim {n : ℕ} (A : MatrixProductState n) (k : ℕ) (hk : k ≤ n) :
    (mpsUnfolding A k hk).rank ≤ A.bondDim k := by
  let L : Matrix (Fin k → Bool) (Fin (A.bondDim k)) ℂ :=
    fun xL α => mpsPrefixVec A (joinBits hk xL (fun _ => false)) k hk α
  let R : Matrix (Fin (A.bondDim k)) (Fin (n - k) → Bool) ℂ :=
    fun α xR =>
      mpsSuffixVec A (joinBits hk (fun _ => false) xR) (n - k) (Nat.sub_le n k)
        (α.cast (by rw [Nat.sub_sub_self hk]))
  have hfac : mpsUnfolding A k hk = L * R := by
    ext xL xR
    rw [mpsUnfolding, Matrix.mul_apply]
    have hsplit := mpsPrefixVec_eq_sum_mul_suffix A (joinBits hk xL xR) (n - k) (Nat.sub_le n k)
    rw [hsplit]
    have hsub : n - (n - k) = k := Nat.sub_sub_self hk
    refine Finset.sum_nbij (fun α => α.cast (by rw [hsub]))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hab => by ext; simpa using congr_arg Fin.val hab)
      (fun α _ => ⟨α.cast (by rw [hsub]), Finset.mem_univ _, by ext; simp⟩)
      (fun α _ => ?_)
    have hL : mpsPrefixVec A (joinBits hk xL xR) (n - (n - k)) (Nat.sub_le n (n - k)) α =
        L xL (α.cast (by rw [hsub])) := by
      have hcast : ∀ (k1 k2 : ℕ) (heq : k1 = k2) (h1 : k1 ≤ n) (h2 : k2 ≤ n)
          (idx : Fin (A.bondDim k1)),
          mpsPrefixVec A (joinBits hk xL xR) k1 h1 idx =
            mpsPrefixVec A (joinBits hk xL xR) k2 h2 (idx.cast (by rw [heq])) := by
        intro k1 k2 heq h1 h2 idx; subst heq; rfl
      rw [hcast (n - (n - k)) k hsub (Nat.sub_le n (n - k)) hk α]
      have hag : mpsPrefixVec A (joinBits hk xL xR) k hk =
          mpsPrefixVec A (joinBits hk xL (fun _ => false)) k hk :=
        mpsPrefixVec_eq_of_agree_lt A k hk fun i hi => by
          rw [joinBits_lt hk _ _ i hi, joinBits_lt hk _ _ i hi]
      exact congr_fun hag _
    have hR : mpsSuffixVec A (joinBits hk xL xR) (n - k) (Nat.sub_le n k) α =
        R (α.cast (by rw [hsub])) xR := by
      have hag : mpsSuffixVec A (joinBits hk xL xR) (n - k) (Nat.sub_le n k) =
          mpsSuffixVec A (joinBits hk (fun _ => false) xR) (n - k) (Nat.sub_le n k) :=
        mpsSuffixVec_eq_of_agree_ge A (n - k) (Nat.sub_le n k) fun i hi => by
          have hnot : ¬i.1 < k := by omega
          rw [joinBits_ge hk _ _ i hnot, joinBits_ge hk _ _ i hnot]
      rw [congr_fun hag α]
      dsimp only [R]
      have hback : ((α.cast (by rw [hsub]) : Fin (A.bondDim k)).cast
          (by rw [Nat.sub_sub_self hk])) = α := by ext; simp
      rw [hback]
    rw [hL, hR]
  rw [hfac]
  have hw : L.rank ≤ Fintype.card (Fin (A.bondDim k)) := Matrix.rank_le_card_width L
  rw [Fintype.card_fin] at hw
  exact le_trans (Matrix.rank_mul_le_left L R) hw

/-! ### Exact tensor-network inner product, transfer matrix, and fidelity (Eq. (9)–(11), Fig. 6) -/

private def prefixExtend {n k : ℕ} (hk : k ≤ n) (x : Fin k → Bool) : Fin n → Bool :=
  joinBits hk x (fun _ => false)

private theorem mpsEnv_eq_sum_prefix {n : ℕ} (A B : MatrixProductState n) :
    ∀ (k : ℕ) (hk : k ≤ n) (α : Fin (A.bondDim k)) (β : Fin (B.bondDim k)),
      mpsEnv A B k hk α β =
        ∑ x : Fin k → Bool,
          star (mpsPrefixVec A (prefixExtend hk x) k hk α) *
            mpsPrefixVec B (prefixExtend hk x) k hk β := by
  intro k
  induction k with
  | zero =>
    intro hk α β
    simp
  | succ k ih =>
    intro hk α' β'
    rw [mpsEnv_succ, Matrix.sum_apply]
    have hstep : ∀ b : Bool,
        ((A.tensor ⟨k, hk⟩ b)ᴴ * mpsEnv A B k (Nat.le_of_succ_le hk) * B.tensor ⟨k, hk⟩ b) α' β' =
          ∑ x : Fin k → Bool,
            star (mpsPrefixVec A (prefixExtend hk (Fin.snoc (α := fun _ => Bool) x b))
                (k + 1) hk α') *
              mpsPrefixVec B (prefixExtend hk (Fin.snoc (α := fun _ => Bool) x b))
                (k + 1) hk β' := by
      intro b
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, conjTranspose_apply, ih (Nat.le_of_succ_le hk)]
      have hlhs :
          ∑ β : Fin (B.bondDim k),
              (∑ α : Fin (A.bondDim k),
                star (A.tensor ⟨k, hk⟩ b α α') *
                  ∑ x : Fin k → Bool,
                    star (mpsPrefixVec A (prefixExtend (Nat.le_of_succ_le hk) x) k
                      (Nat.le_of_succ_le hk) α) *
                      mpsPrefixVec B (prefixExtend (Nat.le_of_succ_le hk) x) k
                        (Nat.le_of_succ_le hk) β) *
                B.tensor ⟨k, hk⟩ b β β' =
            ∑ x : Fin k → Bool,
              (∑ α : Fin (A.bondDim k),
                star (mpsPrefixVec A (prefixExtend (Nat.le_of_succ_le hk) x) k
                    (Nat.le_of_succ_le hk) α) *
                  star (A.tensor ⟨k, hk⟩ b α α')) *
              (∑ β : Fin (B.bondDim k),
                mpsPrefixVec B (prefixExtend (Nat.le_of_succ_le hk) x) k
                    (Nat.le_of_succ_le hk) β *
                  B.tensor ⟨k, hk⟩ b β β') := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin (A.bondDim k)))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
        ring
      rw [hlhs]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mpsPrefixVec_succ, mpsPrefixVec_succ, star_sum]
      have hagA : mpsPrefixVec A (prefixExtend hk (Fin.snoc (α := fun _ => Bool) x b)) k
            (Nat.le_of_succ_le hk) =
          mpsPrefixVec A (prefixExtend (Nat.le_of_succ_le hk) x) k (Nat.le_of_succ_le hk) :=
        mpsPrefixVec_eq_of_agree_lt A k (Nat.le_of_succ_le hk) fun i hi => by
          rw [prefixExtend, prefixExtend, joinBits_lt hk _ _ i (by omega),
            joinBits_lt (Nat.le_of_succ_le hk) _ _ i hi]
          exact Fin.snoc_castSucc (α := fun _ => Bool) b x ⟨i.1, hi⟩
      have hagB : mpsPrefixVec B (prefixExtend hk (Fin.snoc (α := fun _ => Bool) x b)) k
            (Nat.le_of_succ_le hk) =
          mpsPrefixVec B (prefixExtend (Nat.le_of_succ_le hk) x) k (Nat.le_of_succ_le hk) :=
        mpsPrefixVec_eq_of_agree_lt B k (Nat.le_of_succ_le hk) fun i hi => by
          rw [prefixExtend, prefixExtend, joinBits_lt hk _ _ i (by omega),
            joinBits_lt (Nat.le_of_succ_le hk) _ _ i hi]
          exact Fin.snoc_castSucc (α := fun _ => Bool) b x ⟨i.1, hi⟩
      have hxb : prefixExtend hk (Fin.snoc (α := fun _ => Bool) x b) ⟨k, hk⟩ = b := by
        rw [prefixExtend, joinBits_lt hk _ _ ⟨k, hk⟩ (Nat.lt_succ_self k)]
        exact Fin.snoc_last (α := fun _ => Bool) b x
      rw [hagA, hagB, hxb]
      simp only [star_mul']
    simp_rw [hstep]
    let e : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p => Fin.snoc (α := fun _ => Bool) p.1 p.2
        invFun := fun y => (fun i => y i.castSucc, y (Fin.last k))
        left_inv := fun ⟨x, b⟩ => by
          ext i
          · simp
          · simp
        right_inv := fun y => by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j; simp }
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- **MPS tensor-network inner product contraction** (Eq. (9)–(10), Fig. 6,
`main.tex:157, 214–235`): `⟨ψ_A | ψ_B⟩` equals `mpsContractInner A B`. -/
theorem inner_mpsState_eq_mpsContractInner {n : ℕ} (A B : MatrixProductState n) :
    @inner ℂ _ _ (mpsState A) (mpsState B) = mpsContractInner A B := by
  rw [PiLp.inner_apply, mpsContractInner_eq, mpsEnv_eq_sum_prefix A B n le_rfl]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hpe : prefixExtend le_rfl x = x := by
    funext i; exact joinBits_lt le_rfl x _ i i.2
  rw [hpe, mpsState_ofLp, mpsState_ofLp, mpsAmplitude_eq, mpsAmplitude_eq,
    RCLike.inner_apply, mul_comm, RCLike.star_def]

/-- **Transfer-matrix contraction identity** (Fig. 6, `main.tex:157, 235`):
the Kronecker transfer-matrix chain product `E^{(0)} ⋯ E^{(k-1)}` agrees entrywise with the
environment contraction `mpsEnv A B k`. -/
theorem mpsTransferProd_eq_mpsEnv {n : ℕ} (A B : MatrixProductState n) :
    ∀ (k : ℕ) (hk : k ≤ n) (α : Fin (A.bondDim k)) (β : Fin (B.bondDim k)),
      mpsTransferProd A B k hk
          (⟨0, by rw [A.leftBound]; exact Nat.zero_lt_one⟩,
           ⟨0, by rw [B.leftBound]; exact Nat.zero_lt_one⟩)
          (α, β) =
        mpsEnv A B k hk α β := by
  intro k
  induction k with
  | zero =>
    intro hk α β
    rw [mpsTransferProd_zero, mpsEnv_zero, Matrix.one_apply]
    have hα : α = ⟨0, by rw [A.leftBound]; exact Nat.zero_lt_one⟩ := by
      ext; have hA := A.leftBound; have hα := α.2; dsimp; omega
    have hβ : β = ⟨0, by rw [B.leftBound]; exact Nat.zero_lt_one⟩ := by
      ext; have hB := B.leftBound; have hβ := β.2; dsimp; omega
    subst hα; subst hβ; simp
  | succ k ih =>
    intro hk α' β'
    rw [mpsTransferProd_succ, mpsEnv_succ, Matrix.mul_apply, Matrix.sum_apply]
    simp_rw [mpsTransferMatrix_eq, Matrix.sum_apply, kroneckerMap_apply, Matrix.map_apply]
    simp_rw [ih (Nat.le_of_succ_le hk)]
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum, Finset.sum_comm (s := Finset.univ (α := Fin (B.bondDim k)))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    ring

/-- **MPS fidelity via tensor-network contraction** (Eq. (11), `main.tex:231–235`):
`f(|ψ_A⟩, |ψ_B⟩) = |mpsContractInner A B|²`. -/
theorem stateFidelity_mpsState {n : ℕ} (A B : MatrixProductState n) :
    stateFidelity (mpsState A) (mpsState B) = ‖mpsContractInner A B‖ ^ 2 := by
  rw [stateFidelity_eq, inner_mpsState_eq_mpsContractInner]

/-- Pure-state fidelity is nonnegative. -/
theorem stateFidelity_nonneg {n : ℕ} (ψ₁ ψ₂ : Qubits n) : 0 ≤ stateFidelity ψ₁ ψ₂ := by
  rw [stateFidelity_eq]; positivity

/-- Cauchy–Schwarz bound `f(|ψ₁⟩, |ψ₂⟩) ≤ ‖ψ₁‖² ‖ψ₂‖²`. -/
theorem stateFidelity_le_mul_norm_sq {n : ℕ} (ψ₁ ψ₂ : Qubits n) :
    stateFidelity ψ₁ ψ₂ ≤ ‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 := by
  rw [stateFidelity_eq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm ψ₁ ψ₂) 2

/-- For normalized quantum states, `f(|ψ₁⟩, |ψ₂⟩) ≤ 1`. -/
theorem stateFidelity_le_one {n : ℕ} {ψ₁ ψ₂ : Qubits n} (h₁ : ‖ψ₁‖ = 1) (h₂ : ‖ψ₂‖ = 1) :
    stateFidelity ψ₁ ψ₂ ≤ 1 := by
  have h := stateFidelity_le_mul_norm_sq ψ₁ ψ₂
  simpa [h₁, h₂] using h

/-- **Fidelity characterization up to global phase** (§3, `main.tex:200, 231–233`):
two normalized states `ψ₁, ψ₂ : Qubits n` satisfy `f(|ψ₁⟩, |ψ₂⟩) = 1` if and only if
`ψ₁ = e^{iφ} ψ₂` for some global phase `φ : ℝ`. -/
theorem stateFidelity_eq_one_iff {n : ℕ} {ψ₁ ψ₂ : Qubits n} (h₁ : ‖ψ₁‖ = 1) (h₂ : ‖ψ₂‖ = 1) :
    stateFidelity ψ₁ ψ₂ = 1 ↔ ∃ φ : ℝ, ψ₁ = Complex.exp (Complex.I * (φ : ℂ)) • ψ₂ := by
  constructor
  · intro hfid
    rw [stateFidelity_eq] at hfid
    have hnorm_in : ‖@inner ℂ _ _ ψ₁ ψ₂‖ = 1 := by
      nlinarith [norm_nonneg (@inner ℂ _ _ ψ₁ ψ₂)]
    let c : ℂ := @inner ℂ _ _ ψ₂ ψ₁
    have hc_norm : ‖c‖ = 1 := by
      simpa [c, norm_inner_symm] using hnorm_in
    have hdiff_sq : ‖ψ₁ - c • ψ₂‖ ^ 2 = 0 := by
      have h1 := norm_sub_sq (𝕜 := ℂ) ψ₁ (c • ψ₂)
      rw [h₁, norm_smul, hc_norm, h₂, inner_smul_right] at h1
      have hre : RCLike.re (c * @inner ℂ _ _ ψ₁ ψ₂) = 1 := by
        have : c * @inner ℂ _ _ ψ₁ ψ₂ = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
          simp only [c]
          rw [← inner_conj_symm ψ₁ ψ₂]
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_inner_symm]
        rw [this, hc_norm]; simp
      linarith
    have hdiff : ψ₁ = c • ψ₂ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
    let φ : ℝ := Complex.arg c
    have hc_eq : c = Complex.exp (Complex.I * (φ : ℂ)) := by
      have h := Complex.norm_mul_exp_arg_mul_I c
      rw [hc_norm, Complex.ofReal_one, one_mul, mul_comm] at h
      exact h.symm
    exact ⟨φ, by rw [hdiff, hc_eq]⟩
  · rintro ⟨φ, rfl⟩
    rw [stateFidelity_eq, inner_smul_left, norm_mul, RCLike.norm_conj,
      mul_comm Complex.I (φ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul,
      inner_self_eq_norm_sq_to_K, h₂]
    norm_num

/-! ### Single-qubit, bit-flip, and two-qubit gate updates on an MPS (§1, §2.2, §3) -/

/-- Apply a single-qubit matrix `M` at site `j` to an MPS `A` without increasing any bond
dimension (`main.tex:212`). -/
noncomputable def mpsApplySingleQubit {n : ℕ} (A : MatrixProductState n) (j : Fin n)
    (M : Matrix Bool Bool ℂ) : MatrixProductState n where
  bondDim := A.bondDim
  leftBound := A.leftBound
  rightBound := A.rightBound
  tensor := fun k b =>
    if k = j then ∑ b' : Bool, M b b' • A.tensor k b' else A.tensor k b

/-- Applying a single-qubit operator preserves every bond dimension identically. -/
@[simp] theorem mpsApplySingleQubit_bondDim {n : ℕ} (A : MatrixProductState n) (j : Fin n)
    (M : Matrix Bool Bool ℂ) :
    (mpsApplySingleQubit A j M).bondDim = A.bondDim := by
  rfl

/-- Applying a single-qubit operator `M` at site `j` preserves `maxBondDim`. -/
theorem maxBondDim_mpsApplySingleQubit {n : ℕ} (A : MatrixProductState n) (j : Fin n)
    (M : Matrix Bool Bool ℂ) :
    maxBondDim (mpsApplySingleQubit A j M) = maxBondDim A := by
  rw [maxBondDim_eq, maxBondDim_eq, mpsApplySingleQubit_bondDim]

/-- **Single-qubit MPS update correctness (`main.tex:212`)**:
`mpsState (mpsApplySingleQubit A j M) = siteOp n j M |ψ_A⟩`. -/
theorem mpsState_applySingleQubit {n : ℕ} (A : MatrixProductState n) (j : Fin n)
    (M : Matrix Bool Bool ℂ) :
    mpsState (mpsApplySingleQubit A j M) =
      Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (siteOp n j M) (mpsState A) := by
  let S := mpsApplySingleQubit A j M
  have hpref : ∀ (k : ℕ) (hk : k ≤ n) (x : Fin n → Bool) (β : Fin (A.bondDim k)),
      mpsPrefixVec S x k hk (β.cast (congr_fun (mpsApplySingleQubit_bondDim A j M) k).symm) =
        if k ≤ j.1 then mpsPrefixVec A x k hk β
        else ∑ b' : Bool, M (x j) b' * mpsPrefixVec A (Function.update x j b') k hk β := by
    intro k
    induction k with
    | zero =>
      intro hk x β
      simp only [Nat.zero_le, ↓reduceIte]
      rw [mpsPrefixVec_zero, mpsPrefixVec_zero]
    | succ k ih =>
      intro hk x β
      rw [mpsPrefixVec_succ]
      have hreind :
          ∑ α : Fin (S.bondDim k),
              mpsPrefixVec S x k (Nat.le_of_succ_le hk) α *
                S.tensor ⟨k, hk⟩ (x ⟨k, hk⟩) α
                  (β.cast (congr_fun (mpsApplySingleQubit_bondDim A j M) (k + 1)).symm) =
            ∑ α : Fin (A.bondDim k),
              mpsPrefixVec S x k (Nat.le_of_succ_le hk)
                (α.cast (congr_fun (mpsApplySingleQubit_bondDim A j M) k).symm) *
                (if (⟨k, hk⟩ : Fin n) = j then
                  ∑ b' : Bool, M (x ⟨k, hk⟩) b' • A.tensor ⟨k, hk⟩ b'
                 else A.tensor ⟨k, hk⟩ (x ⟨k, hk⟩)) α β := rfl
      rw [hreind]
      by_cases hkj : k + 1 ≤ j.1
      · rw [ite_eq_left hkj, mpsPrefixVec_succ]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [ih (Nat.le_of_succ_le hk) x α, ite_eq_left (by omega)]
        have hne : (⟨k, hk⟩ : Fin n) ≠ j := by simp [Fin.ext_iff]; omega
        rw [ite_eq_right hne]
      · rw [ite_eq_right hkj]
        by_cases heq : k = j.1
        · have hkj_eq : (⟨k, hk⟩ : Fin n) = j := Fin.ext heq
          have hkle : k ≤ j.1 := by omega
          simp_rw [ih (Nat.le_of_succ_le hk) x _, ite_eq_left hkle, ite_eq_left hkj_eq,
            congr_arg x hkj_eq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [mpsPrefixVec_succ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          have hag : mpsPrefixVec A (Function.update x j b') k (Nat.le_of_succ_le hk) =
              mpsPrefixVec A x k (Nat.le_of_succ_le hk) :=
            mpsPrefixVec_eq_of_agree_lt A k (Nat.le_of_succ_le hk) fun i hi =>
              Function.update_of_ne (by simp [Fin.ext_iff]; omega) _ _
          have hupd : Function.update x j b' ⟨k, hk⟩ = b' := by
            rw [hkj_eq, Function.update_self]
          rw [congr_fun hag α, hupd]
          ring
        · have hnotle : ¬k ≤ j.1 := by omega
          have hne : (⟨k, hk⟩ : Fin n) ≠ j := by simp [Fin.ext_iff]; omega
          simp_rw [ih (Nat.le_of_succ_le hk) x _, ite_eq_right hnotle, ite_eq_right hne,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [mpsPrefixVec_succ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Function.update_of_ne hne]
          ring
  ext x
  rw [mpsState_ofLp, Matrix.ofLp_toEuclideanCLM, mpsAmplitude_eq]
  have hamp := hpref n le_rfl x ⟨0, by rw [A.rightBound]; exact Nat.zero_lt_one⟩
  rw [ite_eq_right (by omega)] at hamp
  change mpsPrefixVec S x n le_rfl
    ((⟨0, by rw [A.rightBound]; exact Nat.zero_lt_one⟩ : Fin (A.bondDim n)).cast
      (congr_fun (mpsApplySingleQubit_bondDim A j M) n).symm) = _
  rw [hamp, mulVec, dotProduct]
  have hne : Function.update x j false ≠ Function.update x j true := by
    intro h; have := congr_fun h j; simp at this
  rw [Finset.sum_eq_add (Function.update x j false) (Function.update x j true) hne]
  · simp only [Fintype.sum_bool, siteOp_apply, mpsState_ofLp, mpsAmplitude_eq]
    have hf : ∀ i, i ≠ j → x i = Function.update x j false i := fun i hi =>
      (Function.update_of_ne hi _ _).symm
    have ht : ∀ i, i ≠ j → x i = Function.update x j true i := fun i hi =>
      (Function.update_of_ne hi _ _).symm
    rw [ite_eq_left hf, ite_eq_left ht, Function.update_self, Function.update_self, add_comm]
  · intro z _ ⟨h0, h1⟩
    have hnot : ¬(∀ i, i ≠ j → x i = z i) := by
      intro hxz
      cases hzj : z j
      · apply h0; funext i; by_cases hi : i = j <;> simp [hi, hzj, ← hxz]
      · apply h1; funext i; by_cases hi : i = j <;> simp [hi, hzj, ← hxz]
    rw [siteOp_apply, ite_eq_right hnot, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Apply a single-qubit bit flip `X_j` to an MPS by swapping `A^{(j)}_0 ↔ A^{(j)}_1`
(zero bond-dimension overhead, §3 `main.tex:206, 212`). -/
noncomputable def mpsApplyBitFlip {n : ℕ} (A : MatrixProductState n) (j : Fin n) :
    MatrixProductState n :=
  mpsApplySingleQubit A j pauliX

/-- Bit-flip MPS update matches `siteOp n j pauliX` with unchanged bond dimensions. -/
theorem mpsState_applyBitFlip {n : ℕ} (A : MatrixProductState n) (j : Fin n) :
    mpsState (mpsApplyBitFlip A j) =
      Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (siteOp n j pauliX) (mpsState A) :=
  mpsState_applySingleQubit A j pauliX

/-- Apply a two-qubit operator `U = ∑_{r < R} F_r ⊗ G_r` of operator Schmidt rank `R` on adjacent
sites `(j, j + 1)` to an MPS `A`, multiplying the bond dimension at cut `j + 1` by `R` and leaving
all other cuts unchanged (TEBD / circuit-on-MPS update, `main.tex:67, 146`). -/
noncomputable def mpsApplyTwoQubitDecomp {n R : ℕ} (A : MatrixProductState n)
    (j : ℕ) (hj : j + 1 < n) (F G : Fin R → Matrix Bool Bool ℂ) : MatrixProductState n where
  bondDim := fun k => if k = j + 1 then R * A.bondDim (j + 1) else A.bondDim k
  leftBound := by simp [A.leftBound]
  rightBound := by
    have hne : n ≠ j + 1 := by omega
    simp [hne, A.rightBound]
  tensor := fun k b α β =>
    if h0 : k.1 = j then
      let r : Fin R := ⟨β.1 / A.bondDim (j + 1), by
        have hβ := β.2
        have hkj : k.1 + 1 = j + 1 := by omega
        simp only [hkj, ↓reduceIte] at hβ
        exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hβ (mul_comm _ _))⟩
      let β' : Fin (A.bondDim (k.1 + 1)) := ⟨β.1 % A.bondDim (j + 1), by
        have hβ := β.2
        have hkj : k.1 + 1 = j + 1 := by omega
        simp only [hkj, ↓reduceIte] at hβ
        have hpos : 0 < A.bondDim (j + 1) := by
          by_contra h0'; push Not at h0'; simp [Nat.le_zero.mp h0'] at hβ
        simpa [hkj] using Nat.mod_lt β.1 hpos⟩
      let α' : Fin (A.bondDim k.1) := ⟨α.1, by
        have hα := α.2
        have hne : k.1 ≠ j + 1 := by omega
        simpa [hne] using hα⟩
      ∑ b' : Bool, F r b b' * A.tensor k b' α' β'
    else if h1 : k.1 = j + 1 then
      let r : Fin R := ⟨α.1 / A.bondDim (j + 1), by
        have hα := α.2
        simp only [h1, ↓reduceIte] at hα
        exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hα (mul_comm _ _))⟩
      let α' : Fin (A.bondDim k.1) := ⟨α.1 % A.bondDim (j + 1), by
        have hα := α.2
        simp only [h1, ↓reduceIte] at hα
        have hpos : 0 < A.bondDim (j + 1) := by
          by_contra h0'; push Not at h0'; simp [Nat.le_zero.mp h0'] at hα
        simpa [h1] using Nat.mod_lt α.1 hpos⟩
      let β' : Fin (A.bondDim (k.1 + 1)) := ⟨β.1, by
        have hβ := β.2
        have hne : k.1 + 1 ≠ j + 1 := by omega
        simp only [hne, ↓reduceIte] at hβ
        exact hβ⟩
      ∑ b' : Bool, G r b b' * A.tensor k b' α' β'
    else
      let α' : Fin (A.bondDim k.1) := ⟨α.1, by
        have hα := α.2; simp only [h1, ↓reduceIte] at hα; exact hα⟩
      let β' : Fin (A.bondDim (k.1 + 1)) := ⟨β.1, by
        have hβ := β.2
        have hne : k.1 + 1 ≠ j + 1 := by omega
        simp only [hne, ↓reduceIte] at hβ
        exact hβ⟩
      A.tensor k b α' β'

/-- Applying an operator-Schmidt-rank-`R` two-qubit gate on `(j, j + 1)` multiplies the bond
dimension at cut `j + 1` by `R` and preserves every other cut's bond dimension. -/
theorem mpsApplyTwoQubitDecomp_bondDim {n R : ℕ} (A : MatrixProductState n)
    (j : ℕ) (hj : j + 1 < n) (F G : Fin R → Matrix Bool Bool ℂ) (k : ℕ) :
    (mpsApplyTwoQubitDecomp A j hj F G).bondDim k =
      if k = j + 1 then R * A.bondDim (j + 1) else A.bondDim k := by
  rfl

/-- **Exact two-qubit gate MPS update (TEBD step, `main.tex:67, 146`)**:
applying `mpsApplyTwoQubitDecomp A j hj F G` computes the exact action of
`∑_{r < R} (F_r)_j (G_r)_{j+1}` on `|ψ_A⟩`. -/
theorem mpsState_applyTwoQubitDecomp {n R : ℕ} (A : MatrixProductState n)
    (j : ℕ) (hj : j + 1 < n) (F G : Fin R → Matrix Bool Bool ℂ) :
    mpsState (mpsApplyTwoQubitDecomp A j hj F G) =
      ∑ r : Fin R,
        Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
          (siteOp n ⟨j, Nat.lt_of_succ_lt hj⟩ (F r) *
            siteOp n ⟨j + 1, hj⟩ (G r)) (mpsState A) := by
  let q0 : Fin n := ⟨j, Nat.lt_of_succ_lt hj⟩
  let q1 : Fin n := ⟨j + 1, hj⟩
  have hsum_single : ∀ r : Fin R,
      Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
        (siteOp n q0 (F r) * siteOp n q1 (G r)) (mpsState A) =
        mpsState (mpsApplySingleQubit (mpsApplySingleQubit A q1 (G r)) q0 (F r)) := by
    intro r
    rw [mpsState_applySingleQubit, mpsState_applySingleQubit, map_mul, mul_apply_eq_comp]
  have hsum_eq :
      (∑ r : Fin R,
        Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
          (siteOp n ⟨j, Nat.lt_of_succ_lt hj⟩ (F r) *
            siteOp n ⟨j + 1, hj⟩ (G r)) (mpsState A)) =
        ∑ r : Fin R, mpsState (mpsApplySingleQubit (mpsApplySingleQubit A q1 (G r)) q0 (F r)) :=
    Finset.sum_congr rfl fun r _ => hsum_single r
  rw [hsum_eq]
  let B := mpsApplyTwoQubitDecomp A j hj F G
  let C : Fin R → MatrixProductState n := fun r =>
    mpsApplySingleQubit (mpsApplySingleQubit A q1 (G r)) q0 (F r)
  have hB_le : ∀ (k : ℕ) (hk : k ≤ j) (x : Fin n → Bool) (α : Fin (B.bondDim k)),
      mpsPrefixVec B x k (by omega) α =
        mpsPrefixVec A x k (by omega) ⟨α.1, by
          have h := α.2; simp only [B, mpsApplyTwoQubitDecomp_bondDim,
            show k ≠ j + 1 by omega, ↓reduceIte] at h; exact h⟩ := by
    intro k
    induction k with
    | zero => intro _ _ _; rw [mpsPrefixVec_zero, mpsPrefixVec_zero]
    | succ k ih =>
      intro hk x β
      rw [mpsPrefixVec_succ, mpsPrefixVec_succ]
      have hne1 : k ≠ j + 1 := by omega
      have hne2 : k + 1 ≠ j + 1 := by omega
      refine Finset.sum_nbij
        (fun α => (⟨α.1, by
          have h := α.2; simp only [B, mpsApplyTwoQubitDecomp_bondDim, hne1, ↓reduceIte] at h
          exact h⟩ : Fin (A.bondDim k)))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ hab => Fin.ext (by simpa using congr_arg Fin.val hab))
        (fun α _ => ⟨⟨α.1, by simp [B, mpsApplyTwoQubitDecomp_bondDim, hne1, α.2]⟩,
          Finset.mem_univ _, Fin.ext rfl⟩)
        (fun α _ => ?_)
      rw [ih (by omega) x α]
      congr 1
      change B.tensor ⟨k, by omega⟩ (x ⟨k, by omega⟩) α β = _
      simp only [B, mpsApplyTwoQubitDecomp, show k ≠ j by omega, hne1, ↓reduceDIte]
  have hB_ge : ∀ (k : ℕ) (hjk : j + 2 ≤ k) (hkn : k ≤ n) (x : Fin n → Bool)
      (β : Fin (B.bondDim k)),
      mpsPrefixVec B x k hkn β =
        ∑ r : Fin R,
          mpsPrefixVec (C r) x k hkn ⟨β.1, by
            have h := β.2; simp only [B, mpsApplyTwoQubitDecomp_bondDim,
              show k ≠ j + 1 by omega, ↓reduceIte] at h; exact h⟩ := by
    intro k
    induction k with
    | zero => intro hjk; omega
    | succ k ih =>
      intro hjk hkn x β
      by_cases hbase : k = j + 1
      · subst hbase
        rw [mpsPrefixVec_succ]
        simp_rw [mpsPrefixVec_succ]
        -- At `k = j + 1`, `B.bondDim (j + 1) = R * A.bondDim (j + 1)`; reindex by `(r, γ)`.
        let d := A.bondDim (j + 1)
        by_cases hd0 : d = 0
        · have hB0 : B.bondDim (j + 1) = 0 := by simp [B, mpsApplyTwoQubitDecomp_bondDim, d, hd0]
          have hC0 : ∀ r, (C r).bondDim (j + 1) = 0 := fun _ => hd0
          have hE1 : IsEmpty (Fin (B.bondDim (j + 1))) := by rw [hB0]; infer_instance
          have hE2 : ∀ r, IsEmpty (Fin ((C r).bondDim (j + 1))) := fun r => by
            rw [hC0 r]; infer_instance
          simp [Finset.univ_eq_empty]
        · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
          let e : Fin R × Fin d ≃ Fin (B.bondDim (j + 1)) :=
            { toFun := fun p => ⟨p.1.1 * d + p.2.1, by
                simp only [B, mpsApplyTwoQubitDecomp_bondDim, ↓reduceIte]
                have h1 : p.1.1 * d + p.2.1 < (p.1.1 + 1) * d := by
                  rw [add_mul, one_mul]; exact Nat.add_lt_add_left p.2.2 _
                have h2 : (p.1.1 + 1) * d ≤ R * d := Nat.mul_le_mul_right d p.1.2
                exact lt_of_lt_of_le h1 h2⟩
              invFun := fun α =>
                (⟨α.1 / d, by
                  have h := α.2; simp only [B, mpsApplyTwoQubitDecomp_bondDim, ↓reduceIte] at h
                  exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq h (mul_comm _ _))⟩,
                 ⟨α.1 % d, Nat.mod_lt α.1 hd_pos⟩)
              left_inv := fun ⟨r, γ⟩ => by
                ext
                · dsimp
                  rw [mul_comm r.1 d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt γ.2, add_zero]
                · dsimp
                  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt γ.2]
              right_inv := fun α => by
                ext; dsimp; exact Nat.div_add_mod' α.1 d }
          have hsum_e :
              ∑ α : Fin (B.bondDim (j + 1)),
                  mpsPrefixVec B x (j + 1) (Nat.le_of_succ_le hkn) α *
                    B.tensor ⟨j + 1, hkn⟩ (x ⟨j + 1, hkn⟩) α β =
                ∑ p : Fin R × Fin d,
                  mpsPrefixVec B x (j + 1) (Nat.le_of_succ_le hkn) (e p) *
                    B.tensor ⟨j + 1, hkn⟩ (x ⟨j + 1, hkn⟩) (e p) β :=
            (Fintype.sum_equiv e (fun p => mpsPrefixVec B x (j + 1) (Nat.le_of_succ_le hkn) (e p) *
                B.tensor ⟨j + 1, hkn⟩ (x ⟨j + 1, hkn⟩) (e p) β)
              (fun α => mpsPrefixVec B x (j + 1) (Nat.le_of_succ_le hkn) α *
                B.tensor ⟨j + 1, hkn⟩ (x ⟨j + 1, hkn⟩) α β)
              (fun _ => rfl)).symm
          simp_rw [mpsPrefixVec_succ] at hsum_e
          rw [hsum_e, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun γ _ => ?_
          have hdiv : (e (r, γ)).1 / d = r.1 := by
            change (r.1 * d + γ.1) / d = r.1
            rw [mul_comm r.1 d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt γ.2, add_zero]
          have hmod : (e (r, γ)).1 % d = γ.1 := by
            change (r.1 * d + γ.1) % d = γ.1
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt γ.2]
          congr 1
          · refine Finset.sum_nbij
              (fun α => (⟨α.1, by
                have h := α.2
                simp only [B, mpsApplyTwoQubitDecomp_bondDim, show j ≠ j + 1 by omega,
                  ↓reduceIte] at h
                exact h⟩ : Fin ((C r).bondDim j)))
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ hab => Fin.ext (by simpa using congr_arg Fin.val hab))
              (fun α _ => ⟨⟨α.1, by
                have h : α.1 < A.bondDim j := α.2
                simp [B, mpsApplyTwoQubitDecomp_bondDim, h]⟩,
                Finset.mem_univ _, Fin.ext rfl⟩)
              (fun α _ => ?_)
            have hL1 := hB_le j le_rfl x α
            have hCbd : (C r).bondDim = A.bondDim := rfl
            have hL2 : mpsPrefixVec (C r) x j (by omega)
                ⟨α.1, by
                  have h := α.2
                  simp only [B, mpsApplyTwoQubitDecomp_bondDim, show j ≠ j + 1 by omega,
                    ↓reduceIte] at h
                  exact h⟩ =
                mpsPrefixVec A x j (by omega)
                ⟨α.1, by
                  have h := α.2
                  simp only [B, mpsApplyTwoQubitDecomp_bondDim, show j ≠ j + 1 by omega,
                    ↓reduceIte] at h
                  exact h⟩ := by
              have hC_lt : ∀ (t : ℕ) (ht : t ≤ j) (u : Fin ((C r).bondDim t)),
                  mpsPrefixVec (C r) x t (by omega) u =
                    mpsPrefixVec A x t (by omega) (u.cast (congr_fun hCbd t)) := by
                intro t
                induction t with
                | zero => intro _ _; rw [mpsPrefixVec_zero, mpsPrefixVec_zero]
                | succ t iht =>
                  intro ht u
                  rw [mpsPrefixVec_succ, mpsPrefixVec_succ]
                  have hne0 : (⟨t, by omega⟩ : Fin n) ≠ q0 := by simp [q0, Fin.ext_iff]; omega
                  have hne1 : (⟨t, by omega⟩ : Fin n) ≠ q1 := by simp [q1, Fin.ext_iff]; omega
                  refine Finset.sum_nbij (fun v => v.cast (congr_fun hCbd t))
                    (fun _ _ => Finset.mem_univ _)
                    (fun a _ b _ hab => Fin.ext (by simpa using congr_arg Fin.val hab))
                    (fun v _ => ⟨v.cast (congr_fun hCbd t).symm, Finset.mem_univ _,
                      Fin.ext rfl⟩)
                    (fun v _ => ?_)
                  rw [iht (by omega) v]
                  congr 1
                  change (C r).tensor ⟨t, by omega⟩ (x ⟨t, by omega⟩) v u = _
                  simp only [C, mpsApplySingleQubit, hne0, hne1, ↓reduceIte]
                  rfl
              exact hC_lt j le_rfl _
            rw [hL1, hL2]
            congr 1
            change B.tensor ⟨j, by omega⟩ (x ⟨j, by omega⟩) α (e (r, γ)) =
              (C r).tensor ⟨j, by omega⟩ (x ⟨j, by omega⟩) _ γ
            have hne01 : q0 ≠ q1 := by simp [q0, q1, Fin.ext_iff]
            simp only [B, mpsApplyTwoQubitDecomp, C, mpsApplySingleQubit, ↓reduceDIte,
              show (⟨j, by omega⟩ : Fin n) = q0 from rfl, ite_true, hne01, ite_false,
              Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
            refine Finset.sum_congr rfl fun b' _ => ?_
            congr 2
            · exact Fin.ext hdiv
            · exact Fin.ext hmod
          · have hne10 : q1 ≠ q0 := by simp [q0, q1, Fin.ext_iff]
            simp only [B, mpsApplyTwoQubitDecomp, C, mpsApplySingleQubit,
              show j + 1 ≠ j by omega, ↓reduceDIte,
              show (⟨j + 1, hkn⟩ : Fin n) = q1 from rfl, hne10, ite_false, ite_true,
              Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
            refine Finset.sum_congr rfl fun b' _ => ?_
            congr 2
            · exact Fin.ext hdiv
            · exact Fin.ext hmod
      · have hjk' : j + 2 ≤ k := by omega
        rw [mpsPrefixVec_succ]
        simp_rw [mpsPrefixVec_succ, ih hjk' (by omega) x _, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hne_k : k ≠ j + 1 := by omega
        have hne_k0 : (⟨k, hkn⟩ : Fin n) ≠ q0 := by simp [q0, Fin.ext_iff]; omega
        have hne_k1 : (⟨k, hkn⟩ : Fin n) ≠ q1 := by simp [q1, Fin.ext_iff]; omega
        refine Finset.sum_nbij
          (fun α => (⟨α.1, by
            have h := α.2; simp only [B, mpsApplyTwoQubitDecomp_bondDim, hne_k, ↓reduceIte] at h
            exact h⟩ : Fin ((C r).bondDim k)))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ hab => Fin.ext (by simpa using congr_arg Fin.val hab))
          (fun α _ => ⟨⟨α.1, by
            have h : α.1 < A.bondDim k := α.2
            simp [B, mpsApplyTwoQubitDecomp_bondDim, hne_k, h]⟩,
            Finset.mem_univ _, Fin.ext rfl⟩)
          (fun α _ => ?_)
        congr 1
        simp only [B, mpsApplyTwoQubitDecomp, C, mpsApplySingleQubit,
          show k ≠ j by omega, hne_k, hne_k0, hne_k1, ↓reduceDIte, ite_false]
  have hofLp_sum : ∀ (s : Finset (Fin R)) (f : Fin R → Qubits n) (x : Fin n → Bool),
      (∑ r ∈ s, f r).ofLp x = ∑ r ∈ s, (f r).ofLp x := by
    intro s f x
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  ext x
  rw [mpsState_ofLp, hofLp_sum, mpsAmplitude_eq]
  simpa only [mpsState_ofLp, mpsAmplitude_eq] using
    hB_ge n (by omega) le_rfl x ⟨0, by rw [B.rightBound]; exact Nat.zero_lt_one⟩

/-- **CNOT MPS bond-dimension bound (`main.tex:67, 146`)**:
applying a CNOT gate on adjacent sites `(j, j + 1)` to any MPS `A` produces an exact MPS whose
bond dimension at cut `j + 1` is at most `2 * A.bondDim (j + 1)` (using the rank-2 decomposition
`CNOT = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ X`). -/
theorem exists_mps_apply_adjacent_cnot {n : ℕ} (A : MatrixProductState n)
    (j : ℕ) (hj : j + 1 < n) :
    ∃ B : MatrixProductState n,
      mpsState B =
        Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
          (place (adjacentWires j hj) Gate.cnot : Matrix _ _ ℂ) (mpsState A) ∧
      B.bondDim (j + 1) = 2 * A.bondDim (j + 1) ∧
      (∀ k ≠ j + 1, B.bondDim k = A.bondDim k) := by
  let P0 : Matrix Bool Bool ℂ := fun y x => if y = false ∧ x = false then 1 else 0
  let P1 : Matrix Bool Bool ℂ := fun y x => if y = true ∧ x = true then 1 else 0
  let F : Fin 2 → Matrix Bool Bool ℂ := fun r => if r = 0 then P0 else P1
  let G : Fin 2 → Matrix Bool Bool ℂ := fun r => if r = 0 then 1 else pauliX
  refine ⟨mpsApplyTwoQubitDecomp A j hj F G, ?_, by simp [mpsApplyTwoQubitDecomp_bondDim],
    fun k hk => by simp [mpsApplyTwoQubitDecomp_bondDim, hk]⟩
  rw [mpsState_applyTwoQubitDecomp]
  have hlin :
      (∑ r : Fin 2,
          Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
            (siteOp n ⟨j, Nat.lt_of_succ_lt hj⟩ (F r) * siteOp n ⟨j + 1, hj⟩ (G r)) (mpsState A)) =
        Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
          (∑ r : Fin 2, siteOp n ⟨j, Nat.lt_of_succ_lt hj⟩ (F r) * siteOp n ⟨j + 1, hj⟩ (G r))
          (mpsState A) := by
    rw [map_sum]
    simp [Fin.sum_univ_two]
  rw [hlin]
  congr 1
  congr 1
  ext y x
  rw [Matrix.sum_apply, Fin.sum_univ_two, place_apply]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [F, G, ↓reduceIte, h10]
  have hne : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin n) ≠ ⟨j + 1, hj⟩ := by simp [Fin.ext_iff]
  have hmul : ∀ (M N : Matrix Bool Bool ℂ),
      (siteOp n ⟨j, Nat.lt_of_succ_lt hj⟩ M * siteOp n ⟨j + 1, hj⟩ N) y x =
        if ∀ k, k ≠ ⟨j, Nat.lt_of_succ_lt hj⟩ → k ≠ ⟨j + 1, hj⟩ → y k = x k then
          M (y ⟨j, Nat.lt_of_succ_lt hj⟩) (x ⟨j, Nat.lt_of_succ_lt hj⟩) *
            N (y ⟨j + 1, hj⟩) (x ⟨j + 1, hj⟩)
        else 0 := by
    intro M N
    rw [Matrix.mul_apply]
    by_cases hoff : ∀ k, k ≠ ⟨j, Nat.lt_of_succ_lt hj⟩ → k ≠ ⟨j + 1, hj⟩ → y k = x k
    · rw [ite_eq_left hoff]
      let z0 : Fin n → Bool := Function.update x ⟨j + 1, hj⟩ (y ⟨j + 1, hj⟩)
      rw [Finset.sum_eq_single z0]
      · rw [siteOp_apply, siteOp_apply]
        have hyz : ∀ k, k ≠ ⟨j, Nat.lt_of_succ_lt hj⟩ → y k = z0 k := fun k hk => by
          by_cases h1 : k = ⟨j + 1, hj⟩
          · rw [h1]; simp [z0]
          · simp [z0, h1, hoff k hk h1]
        have hzx : ∀ k, k ≠ ⟨j + 1, hj⟩ → z0 k = x k := fun k hk => by simp [z0, hk]
        rw [ite_eq_left hyz, ite_eq_left hzx]
        simp [z0, hne]
      · intro z _ hz
        by_cases hyz : ∀ k, k ≠ ⟨j, Nat.lt_of_succ_lt hj⟩ → y k = z k
        · have hzx : ¬(∀ k, k ≠ ⟨j + 1, hj⟩ → z k = x k) := by
            intro hzx; apply hz; funext k
            by_cases h1 : k = ⟨j + 1, hj⟩
            · rw [h1]; simp [z0, (hyz ⟨j + 1, hj⟩ hne.symm).symm]
            · simp [z0, h1, hzx k h1]
          rw [siteOp_apply n ⟨j + 1, hj⟩ N, ite_eq_right hzx, mul_zero]
        · rw [siteOp_apply n ⟨j, Nat.lt_of_succ_lt hj⟩ M, ite_eq_right hyz, zero_mul]
      · intro h; exact absurd (Finset.mem_univ z0) h
    · rw [ite_eq_right hoff]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hyz : ∀ k, k ≠ ⟨j, Nat.lt_of_succ_lt hj⟩ → y k = z k
      · have hzx : ¬(∀ k, k ≠ ⟨j + 1, hj⟩ → z k = x k) := fun hzx =>
          hoff fun k h0 h1 => (hyz k h0).trans (hzx k h1)
        rw [siteOp_apply n ⟨j + 1, hj⟩ N, ite_eq_right hzx, mul_zero]
      · rw [siteOp_apply n ⟨j, Nat.lt_of_succ_lt hj⟩ M, ite_eq_right hyz, zero_mul]
  rw [hmul, hmul]
  have hiff : (∀ k, k ≠ ⟨j, Nat.lt_of_succ_lt hj⟩ → k ≠ ⟨j + 1, hj⟩ → y k = x k) ↔
      (∀ k, (¬∃ i : Fin 2, adjacentWires j hj i = k) → y k = x k) := by
    constructor
    · intro h k hk
      exact h k (fun h0 => hk ⟨0, by simpa [adjacentWires_zero] using h0.symm⟩)
        (fun h1 => hk ⟨1, by simpa [adjacentWires_one] using h1.symm⟩)
    · intro h k hk0 hk1
      refine h k ?_
      rintro ⟨i, rfl⟩
      fin_cases i
      · exact hk0 (adjacentWires_zero j hj)
      · exact hk1 (adjacentWires_one j hj)
  by_cases hc : ∀ k, k ≠ ⟨j, Nat.lt_of_succ_lt hj⟩ → k ≠ ⟨j + 1, hj⟩ → y k = x k
  · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left (hiff.mp hc), Gate.cnot_apply]
    have hfun : (y ∘ adjacentWires j hj = Function.update (x ∘ adjacentWires j hj) 1
          ((x ∘ adjacentWires j hj) 1 ^^ (x ∘ adjacentWires j hj) 0)) ↔
        (y ⟨j, Nat.lt_of_succ_lt hj⟩ = x ⟨j, Nat.lt_of_succ_lt hj⟩ ∧
          y ⟨j + 1, hj⟩ = (x ⟨j + 1, hj⟩ ^^ x ⟨j, Nat.lt_of_succ_lt hj⟩)) := by
      rw [funext_iff, Fin.forall_fin_two]
      simp [Function.comp_apply, adjacentWires_zero, adjacentWires_one]
    rw [ite_congr (propext hfun) (fun _ => rfl) (fun _ => rfl)]
    cases hy0 : y ⟨j, Nat.lt_of_succ_lt hj⟩ <;> cases hx0 : x ⟨j, Nat.lt_of_succ_lt hj⟩ <;>
      cases hy1 : y ⟨j + 1, hj⟩ <;> cases hx1 : x ⟨j + 1, hj⟩ <;>
      simp [P0, P1, pauliX_apply]
  · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right (mt hiff.mpr hc), add_zero]

end Papers.arxiv_2301_08609
