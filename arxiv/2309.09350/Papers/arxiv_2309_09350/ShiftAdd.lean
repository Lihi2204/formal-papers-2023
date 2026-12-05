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

public import Papers.arxiv_2309_09350.Arithmetic
public import Papers.arxiv_2309_09350.KernelLCU
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Constant Addition & Controlled Upshift (`arXiv:2309.09350`, Lemma 4 & Corollary 1)

This module establishes both the exact information-theoretic lower bounds (Case-1 disproofs of the
literal `O(m)` claims in Lemma 4 and Corollary 1) and the sharp `O(n)` repaired implementations
needed downstream in `MainTheorems.lean`:

* **Wire-touching lower bound (`circuit_eval_untouched`, `touchedWires_card_le`)**: any quantum
  circuit over arity-`≤ 3` gates that flips bit `k` on some computational basis input must act
  on wire `k`.
* **Disproof of literal Lemma 4 (`add_const_gate_lower_bound`, `lemma_add_Om_disproof`)**: for
  every `1 ≤ m < n` and nonzero `1 ≤ c < 2^m`, any arity-`≤ 3` quantum circuit implementing
  `|j⟩ ↦ |j + c mod 2^n⟩` (with arbitrary ancilla and borrowed qubits) requires at least
  `(n - m) / 3` gates (`n - m ≤ 3 * C.length`), refuting any uniform `O(m)` bound.
* **Disproof of literal Corollary 1 (`cushift_gate_lower_bound`, `cor_cushift_Om_disproof`)**:
  for every `2 ≤ K` and `2*K ≤ 2^m < 2^n`, any arity-`≤ 3` quantum circuit implementing
  `controlled-USHIFT` requires `n - m ≤ 3 * C.length`, refuting any uniform `O(m)` bound.
* **Sharp `O(n)` repairs (`lemma_add_repaired`, `cor_cushift_repaired`,
  `cor_cushift_repaired_with_borr`)**: both operations are implemented with `m + 1` ancillas,
  `0` external borrowed qubits (and trivially `1` borrowed qubit for Corollary 1), and `≤ 114 n`
  `ClassicalGates` (`{NOT, CNOT, Toffoli}`), leaving the downstream `O(n) + O(M^{3/2})` complexity
  of Theorems 1–3 completely unchanged.

## Main definitions

* `filterBits`, `addConstCodes`, `ctrlUshiftCodes`.

## Main results

* `add_const_gate_lower_bound`, `lemma_add_Om_disproof`.
* `cushift_gate_lower_bound`, `cor_cushift_Om_disproof`.
* `lemma_add_repaired`, `cor_cushift_repaired`, `cor_cushift_repaired_with_borr`.
-/

public section

namespace Papers.arxiv_2309_09350

open Cslib.Quantum Cslib.Quantum.GateCode Finset

/-! ### Wire-touching lower bound for arbitrary arity-`≤ 3` quantum circuits -/

/-- Evaluation of a finite sum of `Qubits N` vectors at a basis string `y`. -/
private theorem ket_finset_sum_apply {ι : Type*} {N : ℕ} (s : Finset ι) (f : ι → Qubits N)
    (y : Fin N → Bool) : (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

/-- Expansion of any `ψ : Qubits N` in the computational basis `ket x`. -/
private theorem ket_expand {N : ℕ} (ψ : Qubits N) :
    ψ = ∑ x : Fin N → Bool, ψ x • ket x := by
  ext y
  rw [ket_finset_sum_apply]
  rw [Finset.sum_eq_single y]
  · simp [PiLp.smul_apply, ket_apply]
  · intro x _ hx
    simp [PiLp.smul_apply, ket_apply, Ne.symm hx]
  · simp

/-- If a placed gate `pg` does not act on wire `k`, it preserves support on `{z | z k = b}`. -/
private theorem placedGate_eval_untouched {N : ℕ} (pg : PlacedGate N) (k : Fin N)
    (hk : ∀ i, pg.wires i ≠ k) (b : Bool) (ψ : Qubits N)
    (hψ : ∀ z, z k ≠ b → ψ z = 0) :
    ∀ z, z k ≠ b → PlacedGate.eval pg ψ z = 0 := by
  intro z hz
  conv_lhs => rw [ket_expand ψ]
  rw [map_sum, ket_finset_sum_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  by_cases hx : x k = b
  · have hnot : ¬ ∀ j : Fin N, (¬ ∃ i, pg.wires i = j) → z j = x j := by
      intro hall
      have hzk : z k = x k := hall k fun ⟨i, hi⟩ => hk i hi
      exact hz (hzk.trans hx)
    simp only [hnot, ↓reduceIte, mul_zero]
  · simp [hψ x hx]

/-- If no gate in `C` touches wire `k`, then `Circuit.eval C (ket x)` has zero amplitude on
every basis state `y` with `y k ≠ x k`. -/
theorem circuit_eval_untouched {N : ℕ} (C : Circuit N) (k : Fin N)
    (hk : ∀ pg ∈ C, ∀ i, pg.wires i ≠ k) (x y : Fin N → Bool) (hxy : y k ≠ x k) :
    Circuit.eval C (ket x) y = 0 := by
  suffices h : ∀ (C' : Circuit N) (ψ : Qubits N),
      (∀ pg ∈ C', ∀ i, pg.wires i ≠ k) →
      (∀ z, z k ≠ x k → ψ z = 0) →
      ∀ z, z k ≠ x k → Circuit.eval C' ψ z = 0 by
    exact h C (ket x) hk (fun z hz => by
      rw [ket_apply]
      have hne : z ≠ x := fun heq => hz (by rw [heq])
      simp [hne]) y hxy
  intro C'
  induction C' with
  | nil => intro ψ _ hψ z hz; simpa [Circuit.eval_nil] using hψ z hz
  | cons pg rest ih =>
    intro ψ hno hψ z hz
    rw [Circuit.eval_cons]
    refine ih (PlacedGate.eval pg ψ)
      (fun g hg => hno g (List.mem_cons_of_mem _ hg))
      (placedGate_eval_untouched pg k (hno pg (List.mem_cons_self ..)) (x k) ψ hψ) z hz

/-- Set of all wires touched by at least one gate in circuit `C`. -/
private def touchedWires {N : ℕ} (C : Circuit N) : Finset (Fin N) :=
  C.foldr (fun pg s => (Finset.univ.image pg.wires) ∪ s) ∅

private theorem mem_touchedWires_iff {N : ℕ} {C : Circuit N} {k : Fin N} :
    k ∈ touchedWires C ↔ ∃ pg ∈ C, ∃ i, pg.wires i = k := by
  induction C with
  | nil => simp [touchedWires]
  | cons pg rest ih =>
    simp only [touchedWires, List.foldr_cons, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, List.mem_cons]
    rw [show rest.foldr (fun pg s => Finset.univ.image pg.wires ∪ s) ∅ = touchedWires rest from rfl,
      ih]
    constructor
    · rintro (⟨i, hi⟩ | ⟨g, hg, i, hi⟩)
      · exact ⟨pg, Or.inl rfl, i, hi⟩
      · exact ⟨g, Or.inr hg, i, hi⟩
    · rintro ⟨g, rfl | hg, i, hi⟩
      · exact Or.inl ⟨i, hi⟩
      · exact Or.inr ⟨g, hg, i, hi⟩

private theorem touchedWires_card_le {N : ℕ} (C : Circuit N)
    (harity : ∀ pg ∈ C, pg.arity ≤ 3) :
    (touchedWires C).card ≤ 3 * C.length := by
  induction C with
  | nil => simp [touchedWires]
  | cons pg rest ih =>
    simp only [touchedWires, List.foldr_cons, List.length_cons]
    have hpg : (Finset.univ.image pg.wires).card ≤ 3 :=
      (Finset.card_image_le.trans (by simp)).trans (harity pg (List.mem_cons_self ..))
    have hrest := ih fun g hg => harity g (List.mem_cons_of_mem _ hg)
    calc (Finset.univ.image pg.wires ∪ touchedWires rest).card
        ≤ (Finset.univ.image pg.wires).card + (touchedWires rest).card := Finset.card_union_le _ _
      _ ≤ 3 + 3 * rest.length := by omega
      _ = 3 * (rest.length + 1) := by omega

/-- Helper: `testBit` of a number strictly below `2^k` at position `k` is `false`. -/
private theorem testBit_self_of_lt_two_pow {v k : ℕ} (hv : v < 2 ^ k) : v.testBit k = false :=
  Nat.testBit_lt_two_pow hv

/-- Helper: `testBit` of `2^k` at position `k` is `true`. -/
private theorem testBit_two_pow_self (k : ℕ) : (2 ^ k).testBit k = true := by
  simp

/-! ### Case-1 Disproofs of Literal Lemma 4 and Corollary 1 -/

/-- **Exact gate lower bound for constant addition (refutes literal Lemma 4's `O(m)` claim)**:
for any `1 ≤ m < n`, any nonzero `1 ≤ c < 2^m`, and any quantum circuit `C` over arity-`≤ 3`
gates implementing `|j⟩ ↦ |j + c mod 2^n⟩` with arbitrary ancilla (`a`) and borrowed (`b`)
qubits, `C` must act on every upper wire `k ∈ [m, n)`, so `n - m ≤ 3 * C.length`. -/
theorem add_const_gate_lower_bound {m n c a b : ℕ}
    (hc1 : 1 ≤ c) (hcm : c < 2 ^ m) (C : Circuit (n + a + b))
    (harity : ∀ pg ∈ C, pg.arity ≤ 3)
    (himpl : ImplementsWithAncillaBorrowed n a b
      (gateOfUnitary (downshiftPowMatrix n c) (downshiftPowMatrix_mem_unitaryGroup n c)) C) :
    n - m ≤ 3 * C.length := by
  let S : Finset (Fin (n + a + b)) :=
    (Finset.Ico m n).attach.image fun k => ⟨k.val, by have := (Finset.mem_Ico.mp k.2).2; omega⟩
  have hScard : S.card = n - m := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Nat.card_Ico]
    · intro k₁ k₂ h
      exact Subtype.ext (congrArg Fin.val h)
  have hSsub : S ⊆ touchedWires C := by
    intro w hw
    simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hw
    obtain ⟨k, hk, rfl⟩ := hw
    obtain ⟨hmk, hkn⟩ := Finset.mem_Ico.mp hk
    have hc_lt_2k : c < 2 ^ k := lt_of_lt_of_le hcm (Nat.pow_le_pow_right (by norm_num) hmk)
    have h2k_lt_2n : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hkn
    let x : Fin n → Bool := natToBits n (2 ^ k - c)
    let y : Fin n → Bool := natToBits n (2 ^ k)
    let g : Fin b → Bool := fun _ => false
    have hx_val : bitsToNat x = 2 ^ k - c := by
      rw [bitsToNat_natToBits, Nat.mod_eq_of_lt (by omega)]
    have hy_val : bitsToNat y = 2 ^ k := by
      rw [bitsToNat_natToBits, Nat.mod_eq_of_lt h2k_lt_2n]
    have hxk : x ⟨k, hkn⟩ = false := by
      rw [← testBit_bitsToNat x ⟨k, hkn⟩, hx_val]
      exact testBit_self_of_lt_two_pow (k := k) (by omega)
    have hyk : y ⟨k, hkn⟩ = true := by
      rw [← testBit_bitsToNat y ⟨k, hkn⟩, hy_val]
      exact testBit_two_pow_self k
    have heval : Circuit.eval C (ket (combineRegs x (fun _ => false) g))
        (combineRegs y (fun _ => false) g) = 1 := by
      rw [implementsWithAncillaBorrowed_iff] at himpl
      rw [himpl x g, ket_finset_sum_apply, Finset.sum_eq_single y]
      · rw [PiLp.smul_apply, smul_eq_mul, ket_apply]
        simp only [↓reduceIte, mul_one, gateOfUnitary_coe, ofFinMatrix_apply,
          downshiftPowMatrix_apply, bitsEquivFin_apply_val, hx_val, hy_val]
        have hmod : (2 ^ k - c + c) % 2 ^ n = 2 ^ k := by
          rw [show 2 ^ k - c + c = 2 ^ k by omega, Nat.mod_eq_of_lt h2k_lt_2n]
        simp [hmod]
      · intro z _ hz
        rw [PiLp.smul_apply, smul_eq_mul, ket_apply]
        have hne : combineRegs y (fun _ : Fin a => false) g ≠
            combineRegs z (fun _ : Fin a => false) g := fun h =>
          hz ((combineRegs_eq_iff.mp h).1).symm
        simp [hne]
      · simp
    by_contra hnot
    have hno : ∀ pg ∈ C, ∀ i, pg.wires i ≠ ⟨k, by omega⟩ := fun pg hpg i hi =>
      hnot (mem_touchedWires_iff.mpr ⟨pg, hpg, i, hi⟩)
    have hzero := circuit_eval_untouched C ⟨k, by omega⟩ hno
      (combineRegs x (fun _ => false) g) (combineRegs y (fun _ => false) g) (by
        rw [combineRegs_sys x _ g ⟨k, hkn⟩, combineRegs_sys y _ g ⟨k, hkn⟩, hxk, hyk]
        decide)
    rw [heval] at hzero
    exact one_ne_zero hzero
  calc n - m = S.card := hScard.symm
    _ ≤ (touchedWires C).card := Finset.card_le_card hSsub
    _ ≤ 3 * C.length := touchedWires_card_le C harity

/-- **Disproof of literal Lemma 4 (`arXiv:2309.09350`, line 912)**: no uniform constant `B` exists
such that adding an `m`-bit constant `c < 2^m` to an `n`-qubit register (`m < n`) uses `≤ B * m`
gates over any arity-`≤ 3` gate set. -/
theorem lemma_add_Om_disproof :
    ¬ ∃ B : ℕ, ∀ (m n c : ℕ), 1 ≤ m → m < n → 1 ≤ c → c < 2 ^ m →
      ∃ C : Circuit (n + (m + 1) + 0),
        (∀ pg ∈ C, pg.arity ≤ 3) ∧ C.length ≤ B * m ∧
        ImplementsWithAncillaBorrowed n (m + 1) 0
          (gateOfUnitary (downshiftPowMatrix n c) (downshiftPowMatrix_mem_unitaryGroup n c)) C := by
  rintro ⟨B, hB⟩
  obtain ⟨C, har, hlen, himpl⟩ := hB 1 (3 * B + 2) 1 le_rfl (by omega) le_rfl (by norm_num)
  have hlb := add_const_gate_lower_bound (m := 1) (n := 3 * B + 2) (c := 1) le_rfl
    (by norm_num) C har himpl
  omega

/-- **Exact gate lower bound for `controlled-USHIFT` (refutes literal Corollary 1's `O(m)` claim)**:
for any `2 ≤ K`, `2 * K ≤ 2 ^ m`, and `n : ℕ`, any arity-`≤ 3` quantum circuit implementing
`Λ_1(USHIFT_n)` (on `n + 1` system qubits, with arbitrary ancilla and borrowed qubits) must act
on every wire `k ∈ [m, n)`, so `n - m ≤ 3 * C.length`. -/
theorem cushift_gate_lower_bound {K m n a b : ℕ} (hK : 2 ≤ K) (hKm : 2 * K ≤ 2 ^ m)
    (C : Circuit ((n + 1) + a + b))
    (harity : ∀ pg ∈ C, pg.arity ≤ 3)
    (himpl : ImplementsWithAncillaBorrowed (n + 1) a b
      (gateOfUnitary (ctrlOneBlock n (ushiftMatrix K n))
        (ctrlOneBlock_mem_unitaryGroup (ushiftMatrix_mem_unitaryGroup K n))) C) :
    n - m ≤ 3 * C.length := by
  let S : Finset (Fin ((n + 1) + a + b)) :=
    (Finset.Ico m n).attach.image fun k => ⟨k.val, by have := (Finset.mem_Ico.mp k.2).2; omega⟩
  have hScard : S.card = n - m := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Nat.card_Ico]
    · intro k₁ k₂ h
      exact Subtype.ext (congrArg Fin.val h)
  have hSsub : S ⊆ touchedWires C := by
    intro w hw
    simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hw
    obtain ⟨k, hk, rfl⟩ := hw
    obtain ⟨hmk, hkn⟩ := Finset.mem_Ico.mp hk
    have hKm1 : 1 ≤ K - 1 := by omega
    have hK_lt_2k : K - 1 < 2 ^ k := by
      have : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hmk
      omega
    have h2k_lt_2n : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hkn
    have h2n_succ : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ', two_mul]
    let x : Fin (n + 1) → Bool := natToBits (n + 1) (2 ^ n + 2 ^ k)
    let y : Fin (n + 1) → Bool := natToBits (n + 1) (2 ^ n + (2 ^ k - (K - 1)))
    let g : Fin b → Bool := fun _ => false
    have hx_val : bitsToNat x = 2 ^ n + 2 ^ k := by
      rw [bitsToNat_natToBits, Nat.mod_eq_of_lt (by omega)]
    have hy_val : bitsToNat y = 2 ^ n + (2 ^ k - (K - 1)) := by
      rw [bitsToNat_natToBits, Nat.mod_eq_of_lt (by omega)]
    have hxk : x ⟨k, by omega⟩ = true := by
      rw [← testBit_bitsToNat x ⟨k, by omega⟩, hx_val]
      have hdiv : (2 ^ n + 2 ^ k) / 2 ^ k = 2 ^ (n - k) + 1 := by
        have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
          rw [← pow_add, show k + (n - k) = n by omega]
        rw [hpow, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_self (Nat.two_pow_pos k)]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.and_comm, Nat.and_one_is_mod]
      have heven : 2 ∣ 2 ^ (n - k) := dvd_pow_self 2 (by omega)
      obtain ⟨q, hq⟩ := heven
      rw [hq, show 2 * q + 1 = 1 + 2 * q by omega, Nat.add_mul_mod_self_left]
      rfl
    have hyk : y ⟨k, by omega⟩ = false := by
      rw [← testBit_bitsToNat y ⟨k, by omega⟩, hy_val]
      have hdiv : (2 ^ n + (2 ^ k - (K - 1))) / 2 ^ k = 2 ^ (n - k) := by
        have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
          rw [← pow_add, show k + (n - k) = n by omega]
        rw [hpow, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt (by omega), add_zero]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.and_comm, Nat.and_one_is_mod]
      have heven : 2 ∣ 2 ^ (n - k) := dvd_pow_self 2 (by omega)
      obtain ⟨q, hq⟩ := heven
      rw [hq, Nat.mul_mod_right]
      rfl
    have heval : Circuit.eval C (ket (combineRegs x (fun _ => false) g))
        (combineRegs y (fun _ => false) g) = 1 := by
      rw [implementsWithAncillaBorrowed_iff] at himpl
      rw [himpl x g, ket_finset_sum_apply, Finset.sum_eq_single y]
      · rw [PiLp.smul_apply, smul_eq_mul, ket_apply]
        simp only [↓reduceIte, mul_one, gateOfUnitary_coe, ofFinMatrix_apply,
          ctrlOneBlock_apply, bitsEquivFin_apply_val, hx_val, hy_val]
        have hny : ¬ (2 ^ n + (2 ^ k - (K - 1)) < 2 ^ n) := by omega
        have hnx : ¬ (2 ^ n + 2 ^ k < 2 ^ n) := by omega
        simp only [hny, hnx, ↓reduceDIte, ushiftMatrix_eq, upshiftPowMatrix_apply]
        have hmod : (2 ^ k - (K - 1) + (K - 1)) % 2 ^ n = 2 ^ k := by
          rw [show 2 ^ k - (K - 1) + (K - 1) = 2 ^ k by omega, Nat.mod_eq_of_lt h2k_lt_2n]
        simp [hmod]
      · intro z _ hz
        rw [PiLp.smul_apply, smul_eq_mul, ket_apply]
        have hne : combineRegs y (fun _ : Fin a => false) g ≠
            combineRegs z (fun _ : Fin a => false) g := fun h =>
          hz ((combineRegs_eq_iff.mp h).1).symm
        simp [hne]
      · simp
    by_contra hnot
    have hno : ∀ pg ∈ C, ∀ i, pg.wires i ≠ ⟨k, by omega⟩ := fun pg hpg i hi =>
      hnot (mem_touchedWires_iff.mpr ⟨pg, hpg, i, hi⟩)
    have hzero := circuit_eval_untouched C ⟨k, by omega⟩ hno
      (combineRegs x (fun _ => false) g) (combineRegs y (fun _ => false) g) (by
        rw [combineRegs_sys x _ g ⟨k, by omega⟩, combineRegs_sys y _ g ⟨k, by omega⟩, hxk, hyk]
        decide)
    rw [heval] at hzero
    exact one_ne_zero hzero
  calc n - m = S.card := hScard.symm
    _ ≤ (touchedWires C).card := Finset.card_le_card hSsub
    _ ≤ 3 * C.length := touchedWires_card_le C harity

/-- **Disproof of literal Corollary 1 (`arXiv:2309.09350`, line 928)**: no uniform constant `B`
exists such that `controlled-USHIFT` on `n + 1` qubits uses `≤ B * m` gates over arity-`≤ 3`
gates (`m = ⌈log₂(2K)⌉ < n`). -/
theorem cor_cushift_Om_disproof :
    ¬ ∃ B : ℕ, ∀ (K m n : ℕ), 2 ≤ K → 2 * K ≤ 2 ^ m → m < n →
      ∃ C : Circuit ((n + 1) + (m + 1) + 1),
        (∀ pg ∈ C, pg.arity ≤ 3) ∧ C.length ≤ B * m ∧
        ImplementsWithAncillaBorrowed (n + 1) (m + 1) 1
          (gateOfUnitary (ctrlOneBlock n (ushiftMatrix K n))
            (ctrlOneBlock_mem_unitaryGroup (ushiftMatrix_mem_unitaryGroup K n))) C := by
  rintro ⟨B, hB⟩
  obtain ⟨C, har, hlen, himpl⟩ := hB 2 2 (6 * B + 3) le_rfl (by norm_num) (by omega)
  have hlb := cushift_gate_lower_bound (K := 2) (m := 2) (n := 6 * B + 3) le_rfl (by norm_num)
    C har himpl
  omega

/-! ### Sharp `O(n)` Repairs of Lemma 4 and Corollary 1 -/

/-- Selects the subset of wires in `qs` whose index corresponds to a `1`-bit in `c`. -/
def filterBits (c : ℕ) : List ℕ → List ℕ
  | [] => []
  | q :: qs => if c % 2 = 1 then q :: filterBits (c / 2) qs else filterBits (c / 2) qs

private theorem filterBits_sublist (c : ℕ) (qs : List ℕ) : List.Sublist (filterBits c qs) qs := by
  induction qs generalizing c with
  | nil => simp [filterBits]
  | cons q qs ih =>
    simp only [filterBits]
    split_ifs
    · exact List.Sublist.cons_cons q (ih (c / 2))
    · exact List.Sublist.cons q (ih (c / 2))

private theorem filterBits_length_le (c : ℕ) (qs : List ℕ) :
    (filterBits c qs).length ≤ qs.length :=
  (filterBits_sublist c qs).length_le

private theorem regVal_eq_of_flip_filterBits {N : ℕ} (c : ℕ) (qs : List ℕ)
    (hnd : qs.Nodup) (hlt : ∀ q ∈ qs, q < N) (x y : Fin N → Bool)
    (hc : c < 2 ^ qs.length)
    (hflip : ∀ q ∈ qs, readBit y q = if q ∈ filterBits c qs then !readBit x q else readBit x q)
    (hzero : regVal qs x = 0) :
    regVal qs y = c := by
  induction qs generalizing c with
  | nil => simp [regVal_nil] at hc ⊢; omega
  | cons q qs ih =>
    rw [List.nodup_cons] at hnd
    have hq_not_fb : ∀ d, q ∉ filterBits d qs := fun d h =>
      hnd.1 ((filterBits_sublist d qs).subset h)
    rw [regVal_cons] at hzero
    have hx_q : readBit x q = false := by
      cases h : readBit x q <;> simp [h] at hzero; rfl
    have hx_qs : regVal qs x = 0 := by
      cases h : readBit x q <;> simp [h] at hzero; omega
    rw [regVal_cons]
    have hq_mem : q ∈ filterBits c (q :: qs) ↔ c % 2 = 1 := by
      simp only [filterBits]
      split_ifs with h1
      · simp [h1]
      · simp [h1, hq_not_fb (c / 2)]
    have hy_q : readBit y q = decide (c % 2 = 1) := by
      rw [hflip q (List.mem_cons_self ..), hx_q, Bool.not_false]
      by_cases h1 : c % 2 = 1
      · simp [hq_mem.mpr h1, h1]
      · simp [mt hq_mem.mp h1, h1]
    have hy_qs : regVal qs y = c / 2 := by
      refine ih (c / 2) hnd.2 (fun r hr => hlt r (List.mem_cons_of_mem _ hr))
        (by rw [List.length_cons, pow_succ'] at hc; omega) (fun r hr => ?_) hx_qs
      have hr_ne : r ≠ q := fun h => hnd.1 (h ▸ hr)
      rw [hflip r (List.mem_cons_of_mem _ hr)]
      have hiff : r ∈ filterBits c (q :: qs) ↔ r ∈ filterBits (c / 2) qs := by
        simp only [filterBits]
        split_ifs
        · simp [hr_ne]
        · rfl
      rw [if_congr hiff rfl rfl]
    rw [hy_q, hy_qs]
    have hmod2 : c % 2 < 2 := Nat.mod_lt c (by norm_num)
    by_cases h1 : c % 2 = 1 <;> simp [h1] <;> omega

/-- Classical circuit adding an `m`-bit constant `c < 2^m` to an `n`-qubit register (`1 ≤ m < n`),
using `m + 1` clean ancillas and `0` external borrowed qubits (`≤ 112 n` `ClassicalGates`). -/
def addConstCodes (m n c : ℕ) : List GateCode :=
  let sys := List.range n
  let anc := (List.range m).map (· + n)
  let load := notLayerCodes (filterBits c anc)
  load ++ addMToNCodes anc sys (n + m) ++ load

/-- **Repaired Lemma 4 (`arXiv:2309.09350`)**: adding a classically known `m`-bit constant
`c < 2^m` to an `n`-qubit register (`1 ≤ m < n`) can be achieved using `m + 1` ancilla qubits,
`0` external borrowed qubits, and `≤ 112 n` `{NOT, CNOT, Toffoli}` gates (matching the `Ω(n - m)`
lower bound up to a constant factor). -/
theorem lemma_add_repaired {m n c : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hc : c < 2 ^ m) :
    ∃ C : Circuit (n + (m + 1) + 0),
      Circuit.IsOver ClassicalGates C ∧
      C.length ≤ 112 * n ∧
      ImplementsWithAncillaBorrowed n (m + 1) 0
        (gateOfUnitary (downshiftPowMatrix n c) (downshiftPowMatrix_mem_unitaryGroup n c)) C := by
  let N := n + (m + 1) + 0
  let sys := List.range n
  let anc := (List.range m).map (· + n)
  let fb := filterBits c anc
  have hnd : ((n + m) :: (anc ++ sys)).Nodup := by
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, List.nodup_range.map (fun _ _ h => by omega), List.nodup_range, ?_⟩
    · simp only [anc, sys, List.mem_append, List.mem_map, List.mem_range, not_or]
      exact ⟨fun ⟨k, hk, h⟩ => by omega, fun h => by omega⟩
    · intro x hx y hy hxy
      simp only [anc, sys, List.mem_map, List.mem_range] at hx hy
      obtain ⟨k, _, rfl⟩ := hx; omega
  have hlt : ∀ q ∈ (n + m) :: (anc ++ sys), q < N := by
    intro q hq
    simp only [anc, sys, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hq
    rcases hq with rfl | ⟨k, hk, rfl⟩ | h <;> dsimp [N] <;> omega
  have hnd_anc : anc.Nodup := (List.nodup_append.mp (List.nodup_cons.mp hnd).2).1
  have hlt_anc : ∀ q ∈ anc, q < N := fun q hq => hlt q (by simp [hq])
  have hnd_fb : fb.Nodup := hnd_anc.sublist (filterBits_sublist c anc)
  have hlt_fb : ∀ q ∈ fb, q < N := fun q hq => hlt_anc q ((filterBits_sublist c anc).subset hq)
  have hcls_load : IsClassical N (notLayerCodes fb) := notLayerCodes_isClassical hlt_fb
  have hcls_add : IsClassical N (addMToNCodes anc sys (n + m)) :=
    addMToNCodes_isClassical (by simp [anc]; omega) (by simp [anc, sys]; omega) hnd hlt
  have hcls_full : IsClassical N (addConstCodes m n c) := by
    simp only [addConstCodes, IsClassical.append]
    exact ⟨⟨hcls_load, hcls_add⟩, hcls_load⟩
  have hlen : (Circuit.ofCodes N (addConstCodes m n c)).length ≤ 112 * n := by
    rw [length_ofCodes_of_wf (fun g hg => (hcls_full g hg).2)]
    simp only [addConstCodes, List.length_append, notLayerCodes_length]
    have h1 : (filterBits c anc).length ≤ m := by
      simpa [anc] using filterBits_length_le c anc
    have h2 : (addMToNCodes anc sys (n + m)).length ≤ 110 * n := by
      simpa [sys] using addMToNCodes_length anc sys (n + m) (by simp [anc]; omega)
        (by simp [anc, sys]; omega)
    dsimp only [anc, sys] at h1 h2
    omega
  refine ⟨Circuit.ofCodes N (addConstCodes m n c), isOver_ofCodes_classical hcls_full, hlen, ?_⟩
  rw [implementsWithAncillaBorrowed_iff]
  intro x g
  rw [Circuit.eval_ofCodes_ket hcls_full]
  set st := combineRegs x (fun _ : Fin (m + 1) => false) g
  set st₁ := classicalRun (notLayerCodes fb) st
  set st₂ := classicalRun (addMToNCodes anc sys (n + m)) st₁
  set st₃ := classicalRun (notLayerCodes fb) st₂
  have h1_bit : ∀ p : Fin N, st₁ p = if p.val ∈ fb then !st p else st p :=
    classicalRun_notLayerCodes hnd_fb hlt_fb st
  have h1_sys : regVal sys st₁ = bitsToNat x := by
    have hcongr : regVal sys st₁ = regVal sys st := regVal_congr fun q hq => by
      have hqN : q < N := hlt q (by simp [hq])
      have hq_nfb : q ∉ fb := fun h => by
        have hqa := (filterBits_sublist c anc).subset h
        exact (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.2 q hqa q hq rfl
      rw [readBit_of_lt _ hqN, readBit_of_lt _ hqN, h1_bit ⟨q, hqN⟩]; simp [hq_nfb]
    rw [hcongr]
    exact regVal_range_eq_bitsToNat x _ g
  have h1_anc : regVal anc st₁ = c := by
    refine regVal_eq_of_flip_filterBits c anc hnd_anc hlt_anc st st₁
      (by simp only [anc, List.length_map, List.length_range]; exact hc) (fun q hq => by
        have hqN := hlt_anc q hq
        rw [readBit_of_lt _ hqN, readBit_of_lt _ hqN, h1_bit ⟨q, hqN⟩]) ?_
    refine regVal_eq_of_testBit (Nat.two_pow_pos _) fun i hi => ?_
    simp only [anc, List.length_map, List.length_range] at hi
    have hget : anc.getD i 0 = n + i := by
      simp [anc, List.getD_eq_getElem?_getD, hi]; omega
    rw [hget, readBit_of_lt _ (by dsimp [N]; omega), Nat.zero_testBit]
    exact combineRegs_anc x (fun _ : Fin (m + 1) => false) g ⟨i, by omega⟩
  obtain ⟨h2_sys, h2_out⟩ := classicalRun_addMToNCodes (by simp [anc]; omega)
    (by simp [anc, sys]; omega) hnd hlt st₁
  have h3_bit : ∀ p : Fin N, st₃ p = if p.val ∈ fb then !st₂ p else st₂ p :=
    classicalRun_notLayerCodes hnd_fb hlt_fb st₂
  let y : Fin n → Bool := natToBits n ((bitsToNat x + c) % 2 ^ n)
  have hrun_eq : classicalRun (addConstCodes m n c) st =
      combineRegs y (fun _ : Fin (m + 1) => false) g := by
    have hstep : classicalRun (addConstCodes m n c) st = st₃ := by
      simp [addConstCodes, classicalRun_append, st₃, st₂, st₁, fb, anc, sys]
    rw [hstep]
    funext p
    by_cases hp : p.val < n
    · have hp_sys : p.val ∈ sys := by simp [sys, hp]
      have hp_nfb : p.val ∉ fb := fun h => by
        have hqa := (filterBits_sublist c anc).subset h
        exact (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.2 p.val hqa p.val hp_sys rfl
      rw [h3_bit p]
      simp only [hp_nfb, ↓reduceIte]
      have hval2 : regVal sys st₂ = (bitsToNat x + c) % 2 ^ n := by
        simpa [sys, h1_sys, h1_anc] using h2_sys
      have htb := regVal_testBit sys st₂ p.val (by simp [sys, hp])
      have hget : sys.getD p.val 0 = p.val := by simp [sys, List.getD_eq_getElem?_getD, hp]
      rw [hget, readBit_of_lt _ p.isLt, hval2] at htb
      rw [← htb]
      have hcomb : combineRegs y (fun _ : Fin (m + 1) => false) g p = y ⟨p.val, hp⟩ :=
        combineRegs_sys y _ g ⟨p.val, hp⟩
      rw [hcomb]
      have hyb : y ⟨p.val, hp⟩ = ((bitsToNat x + c) % 2 ^ n).testBit p.val := by
        rw [← testBit_bitsToNat y ⟨p.val, hp⟩, bitsToNat_natToBits,
          Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos n))]
      exact hyb.symm
    · have hp_nsys : p.val ∉ sys := by simp [sys, hp]
      have hst2_eq : st₂ p = st₁ p := by
        have := h2_out p.val hp_nsys
        rwa [readBit_of_lt _ p.isLt, readBit_of_lt _ p.isLt] at this
      rw [h3_bit p, hst2_eq, h1_bit p]
      have hst_p : st p = combineRegs y (fun _ : Fin (m + 1) => false) g p := by
        let idx : Fin (m + 1) := ⟨p.val - n, by omega⟩
        have hpeq : p = ⟨n + idx.val, by dsimp [idx]; omega⟩ := Fin.ext (by dsimp [idx]; omega)
        dsimp only [st]
        rw [hpeq, combineRegs_anc, combineRegs_anc]
      rw [← hst_p]
      split_ifs <;> simp
  rw [hrun_eq]
  symm
  rw [Finset.sum_eq_single y]
  · rw [gateOfUnitary_coe, ofFinMatrix_apply, downshiftPowMatrix_apply, bitsEquivFin_apply_val,
      bitsEquivFin_apply_val]
    have hy_v : bitsToNat y = (bitsToNat x + c) % 2 ^ n := by
      rw [bitsToNat_natToBits, Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos n))]
    simp [hy_v]
  · intro z _ hz
    rw [gateOfUnitary_coe, ofFinMatrix_apply, downshiftPowMatrix_apply, bitsEquivFin_apply_val,
      bitsEquivFin_apply_val]
    have hne : bitsToNat z ≠ (bitsToNat x + c) % 2 ^ n := fun h => by
      apply hz
      have h1 : bitsToNat y = (bitsToNat x + c) % 2 ^ n := by
        rw [bitsToNat_natToBits, Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos n))]
      rw [← natToBits_bitsToNat z, ← natToBits_bitsToNat y, h, h1]
    simp [hne]
  · simp

/-- Classical circuit implementing `controlled-USHIFT_n = Λ_1((S_n^↑)^{K-1})` on `n + 1` system
qubits (`0..n-1` target, `n` control) using `m + 1` clean ancillas (`n+1..n+m+1`) and `0` external
borrowed qubits (`≤ 114 n` `{NOT, CNOT, Toffoli}` gates). -/
def ctrlUshiftCodes (K m n : ℕ) : List GateCode :=
  let sys := List.range n
  let anc := (List.range m).map (· + (n + 1))
  let load := ctrlNotLayerCodes n (filterBits (K - 1) anc)
  load ++ subMToNCodes anc sys (n + 1 + m) ++ load

/-- Shared correctness theorem for `ctrlUshiftCodes` with any number `b` of extra untouched
borrowed qubits (`b = 0` for tight ancilla budget; `b = 1` matching Corollary 1's signature). -/
theorem ctrlUshiftCodes_implements {K m n b : ℕ} (hK : 1 ≤ K) (hKm : 2 * K ≤ 2 ^ m)
    (hmn : m < n) :
    let N := (n + 1) + (m + 1) + b
    Circuit.IsOver ClassicalGates (Circuit.ofCodes N (ctrlUshiftCodes K m n)) ∧
    (Circuit.ofCodes N (ctrlUshiftCodes K m n)).length ≤ 114 * n ∧
    ImplementsWithAncillaBorrowed (n + 1) (m + 1) b
      (gateOfUnitary (ctrlOneBlock n (ushiftMatrix K n))
        (ctrlOneBlock_mem_unitaryGroup (ushiftMatrix_mem_unitaryGroup K n)))
      (Circuit.ofCodes N (ctrlUshiftCodes K m n)) := by
  intro N
  have hm1 : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    subst hm0; simp at hKm; omega
  have hKm1 : K - 1 < 2 ^ m := by omega
  let sys := List.range n
  let anc := (List.range m).map (· + (n + 1))
  let fb := filterBits (K - 1) anc
  have hnd : ((n + 1 + m) :: (anc ++ sys)).Nodup := by
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, List.nodup_range.map (fun _ _ h => by omega), List.nodup_range, ?_⟩
    · simp only [anc, sys, List.mem_append, List.mem_map, List.mem_range, not_or]
      exact ⟨fun ⟨k, hk, h⟩ => by omega, fun h => by omega⟩
    · intro x hx y hy hxy
      simp only [anc, sys, List.mem_map, List.mem_range] at hx hy
      obtain ⟨k, _, rfl⟩ := hx; omega
  have hlt : ∀ q ∈ (n + 1 + m) :: (anc ++ sys), q < N := by
    intro q hq
    simp only [anc, sys, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hq
    rcases hq with rfl | ⟨k, hk, rfl⟩ | h <;> dsimp [N] <;> omega
  have hnd_anc : anc.Nodup := (List.nodup_append.mp (List.nodup_cons.mp hnd).2).1
  have hlt_anc : ∀ q ∈ anc, q < N := fun q hq => hlt q (by simp [hq])
  have hnd_fb : fb.Nodup := hnd_anc.sublist (filterBits_sublist (K - 1) anc)
  have hlt_fb : ∀ q ∈ fb, q < N :=
    fun q hq => hlt_anc q ((filterBits_sublist (K - 1) anc).subset hq)
  have hn_lt : n < N := by dsimp [N]; omega
  have hn_nanc : n ∉ anc := by
    simp only [anc, List.mem_map, List.mem_range]; rintro ⟨k, _, h⟩; omega
  have hn_nfb : n ∉ fb := fun h => hn_nanc ((filterBits_sublist (K - 1) anc).subset h)
  have hn_nsys : n ∉ sys := by simp [sys]
  have hcls_load : IsClassical N (ctrlNotLayerCodes n fb) :=
    ctrlNotLayerCodes_isClassical hn_lt hn_nfb hlt_fb
  have hcls_sub : IsClassical N (subMToNCodes anc sys (n + 1 + m)) :=
    subMToNCodes_isClassical (by simp [anc]; omega) (by simp [anc, sys]; omega) hnd hlt
  have hcls_full : IsClassical N (ctrlUshiftCodes K m n) := by
    simp only [ctrlUshiftCodes, IsClassical.append]
    exact ⟨⟨hcls_load, hcls_sub⟩, hcls_load⟩
  have hlen : (Circuit.ofCodes N (ctrlUshiftCodes K m n)).length ≤ 114 * n := by
    rw [length_ofCodes_of_wf (fun g hg => (hcls_full g hg).2)]
    simp only [ctrlUshiftCodes, List.length_append, ctrlNotLayerCodes_length]
    have h1 : (filterBits (K - 1) anc).length ≤ m := by
      simpa [anc] using filterBits_length_le (K - 1) anc
    have h2 : (subMToNCodes anc sys (n + 1 + m)).length ≤ 112 * n := by
      simpa [sys] using subMToNCodes_length anc sys (n + 1 + m) (by simp [anc]; omega)
        (by simp [anc, sys]; omega)
    dsimp only [anc, sys] at h1 h2
    omega
  refine ⟨isOver_ofCodes_classical hcls_full, hlen, ?_⟩
  rw [implementsWithAncillaBorrowed_iff]
  intro x g
  rw [Circuit.eval_ofCodes_ket hcls_full]
  set st := combineRegs x (fun _ : Fin (m + 1) => false) g
  set st₁ := classicalRun (ctrlNotLayerCodes n fb) st
  set st₂ := classicalRun (subMToNCodes anc sys (n + 1 + m)) st₁
  set st₃ := classicalRun (ctrlNotLayerCodes n fb) st₂
  have hst_n : readBit st n = x ⟨n, by omega⟩ := by
    rw [readBit_of_lt _ hn_lt]
    exact combineRegs_sys x (fun _ : Fin (m + 1) => false) g ⟨n, by omega⟩
  have h1_bit : ∀ p : Fin N, st₁ p = if p.val ∈ fb then (st p ^^ x ⟨n, by omega⟩) else st p :=
    fun p => by simpa [hst_n] using classicalRun_ctrlNotLayerCodes hn_nfb hnd_fb hlt_fb st p
  have h1_n : readBit st₁ n = x ⟨n, by omega⟩ := by
    rw [readBit_of_lt _ hn_lt, h1_bit ⟨n, hn_lt⟩]
    simp only [hn_nfb, ↓reduceIte]
    dsimp only [st]
    exact combineRegs_sys x (fun _ : Fin (m + 1) => false) g ⟨n, by omega⟩
  -- Split `x : Fin (n + 1) → Bool` into low `n` bits (`j = bitsToNat x % 2^n`) and MSB `x n`.
  have hx_split : bitsToNat x = regVal sys st + if x ⟨n, by omega⟩ then 2 ^ n else 0 := by
    have hlow : regVal sys st = bitsToNat (fun i : Fin n => x i.castSucc) := by
      refine regVal_eq_of_testBit (by simp [sys, bitsToNat_lt]) fun i hi => ?_
      simp only [sys, List.length_range] at hi
      have hget : sys.getD i 0 = i := by simp [sys, List.getD_eq_getElem?_getD, hi]
      rw [hget, readBit_of_lt _ (by omega)]
      dsimp only [st]
      rw [combineRegs_sys x _ g ⟨i, by omega⟩]
      exact (testBit_bitsToNat (fun j : Fin n => x j.castSucc) ⟨i, hi⟩).symm
    rw [hlow, bitsToNat_succ_last]
    have hmsb : x (Fin.last n) = x ⟨n, by omega⟩ := rfl
    rw [hmsb]
  have hreg_lt : regVal sys st < 2 ^ n := by simpa [sys] using regVal_lt sys st
  have h1_sys : regVal sys st₁ = regVal sys st := regVal_congr fun q hq => by
    have hqN : q < N := hlt q (by simp [hq])
    have hq_nfb : q ∉ fb := fun h => by
      have hqa := (filterBits_sublist (K - 1) anc).subset h
      exact (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.2 q hqa q hq rfl
    rw [readBit_of_lt _ hqN, readBit_of_lt _ hqN, h1_bit ⟨q, hqN⟩]; simp [hq_nfb]
  have hanc_zero : regVal anc st = 0 := by
    refine regVal_eq_of_testBit (Nat.two_pow_pos _) fun i hi => ?_
    simp only [anc, List.length_map, List.length_range] at hi
    have hget : anc.getD i 0 = n + 1 + i := by
      simp [anc, List.getD_eq_getElem?_getD, hi]; omega
    rw [hget, readBit_of_lt _ (by omega), Nat.zero_testBit]
    exact combineRegs_anc x (fun _ : Fin (m + 1) => false) g ⟨i, by omega⟩
  have h1_anc : regVal anc st₁ = if x ⟨n, by omega⟩ then K - 1 else 0 := by
    cases hxn : x ⟨n, by omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hanc_zero]
      refine regVal_congr fun q hq => ?_
      have hqN := hlt_anc q hq
      rw [readBit_of_lt _ hqN, readBit_of_lt _ hqN, h1_bit ⟨q, hqN⟩, hxn]
      split_ifs <;> simp
    · simp only [↓reduceIte]
      refine regVal_eq_of_flip_filterBits (K - 1) anc hnd_anc hlt_anc st st₁
        (by simp only [anc, List.length_map, List.length_range]; exact hKm1) (fun q hq => by
          have hqN := hlt_anc q hq
          rw [readBit_of_lt _ hqN, readBit_of_lt _ hqN, h1_bit ⟨q, hqN⟩, hxn]
          split_ifs <;> simp) hanc_zero
  obtain ⟨h2_sys, h2_out⟩ := classicalRun_subMToNCodes (by simp [anc]; omega)
    (by simp [anc, sys]; omega) hnd hlt st₁
  have h2_n : readBit st₂ n = x ⟨n, by omega⟩ := (h2_out n hn_nsys).trans h1_n
  have h3_bit : ∀ p : Fin N, st₃ p = if p.val ∈ fb then (st₂ p ^^ x ⟨n, by omega⟩) else st₂ p :=
    fun p => by simpa [h2_n] using classicalRun_ctrlNotLayerCodes hn_nfb hnd_fb hlt_fb st₂ p
  let targetLo : ℕ :=
    if x ⟨n, by omega⟩ then (regVal sys st + 2 ^ n - (K - 1)) % 2 ^ n else regVal sys st
  have htargetLo_lt : targetLo < 2 ^ n := by
    dsimp only [targetLo]
    split_ifs
    · exact Nat.mod_lt _ (Nat.two_pow_pos n)
    · exact hreg_lt
  let y : Fin (n + 1) → Bool :=
    natToBits (n + 1) (targetLo + if x ⟨n, by omega⟩ then 2 ^ n else 0)
  have hy_val : bitsToNat y = targetLo + if x ⟨n, by omega⟩ then 2 ^ n else 0 := by
    rw [bitsToNat_natToBits, Nat.mod_eq_of_lt]
    have h2n : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ', two_mul]
    split_ifs <;> omega
  have hrun_eq : classicalRun (ctrlUshiftCodes K m n) st =
      combineRegs y (fun _ : Fin (m + 1) => false) g := by
    have hstep : classicalRun (ctrlUshiftCodes K m n) st = st₃ := by
      simp [ctrlUshiftCodes, classicalRun_append, st₃, st₂, st₁, fb, anc, sys]
    rw [hstep]
    funext p
    by_cases hp : p.val < n
    · have hp_sys : p.val ∈ sys := by simp [sys, hp]
      have hp_nfb : p.val ∉ fb := fun h => by
        have hqa := (filterBits_sublist (K - 1) anc).subset h
        exact (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.2 p.val hqa p.val hp_sys rfl
      rw [h3_bit p]
      simp only [hp_nfb, ↓reduceIte]
      have hval2 : regVal sys st₂ = targetLo := by
        have hlen_sys : sys.length = n := List.length_range
        rw [h2_sys, h1_sys, h1_anc, hlen_sys]
        dsimp only [targetLo]
        cases x ⟨n, by omega⟩
        · simp [Nat.mod_eq_of_lt hreg_lt]
        · simp
      have htb := regVal_testBit sys st₂ p.val (by simp [sys, hp])
      have hget : sys.getD p.val 0 = p.val := by simp [sys, List.getD_eq_getElem?_getD, hp]
      rw [hget, readBit_of_lt _ p.isLt, hval2] at htb
      rw [← htb, combineRegs_sys y _ g ⟨p.val, by omega⟩]
      have hy_bit : y ⟨p.val, by omega⟩ = targetLo.testBit p.val := by
        rw [← testBit_bitsToNat y ⟨p.val, by omega⟩, hy_val]
        cases x ⟨n, by omega⟩
        · simp
        · simp only [↓reduceIte]
          have hdiv : (targetLo + 2 ^ n) / 2 ^ p.val = targetLo / 2 ^ p.val + 2 ^ (n - p.val) := by
            have hpow : 2 ^ n = 2 ^ p.val * 2 ^ (n - p.val) := by
              rw [← pow_add, show p.val + (n - p.val) = n by omega]
            rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos p.val)]
          rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            hdiv, Nat.and_comm, Nat.and_one_is_mod, Nat.and_comm, Nat.and_one_is_mod]
          have heven : 2 ∣ 2 ^ (n - p.val) := dvd_pow_self 2 (by omega)
          obtain ⟨q, hq⟩ := heven
          rw [hq, Nat.add_mul_mod_self_left]
      exact hy_bit.symm
    · have hp_nsys : p.val ∉ sys := by simp [sys, hp]
      have hst2_eq : st₂ p = st₁ p := by
        have := h2_out p.val hp_nsys
        rwa [readBit_of_lt _ p.isLt, readBit_of_lt _ p.isLt] at this
      rw [h3_bit p, hst2_eq, h1_bit p]
      have hid : (if p.val ∈ fb then ((if p.val ∈ fb then (st p ^^ x ⟨n, by omega⟩) else st p) ^^
          x ⟨n, by omega⟩) else (if p.val ∈ fb then (st p ^^ x ⟨n, by omega⟩) else st p)) =
          st p := by
        split_ifs
        · rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
        · rfl
      rw [hid]
      by_cases hpn : p.val = n
      · have hp_eq : p = ⟨n, hn_lt⟩ := Fin.ext hpn
        dsimp only [st]
        rw [hp_eq, combineRegs_sys x _ g ⟨n, by omega⟩, combineRegs_sys y _ g ⟨n, by omega⟩]
        have hy_n : y ⟨n, by omega⟩ = x ⟨n, by omega⟩ := by
          rw [← testBit_bitsToNat y ⟨n, by omega⟩, hy_val, Nat.testBit, Nat.shiftRight_eq_div_pow,
            Nat.and_comm, Nat.and_one_is_mod]
          cases hxn : x ⟨n, by omega⟩
          · simp [Nat.div_eq_of_lt htargetLo_lt]
          · simp only [↓reduceIte]
            rw [Nat.add_div_right _ (Nat.two_pow_pos n), Nat.div_eq_of_lt htargetLo_lt]
            rfl
        exact hy_n.symm
      · by_cases hpa : p.val < (n + 1) + (m + 1)
        · let idx : Fin (m + 1) := ⟨p.val - (n + 1), by omega⟩
          have hp_eq : p = ⟨(n + 1) + idx.val, by dsimp [idx]; omega⟩ :=
            Fin.ext (by dsimp [idx]; omega)
          dsimp only [st]
          rw [hp_eq, combineRegs_anc, combineRegs_anc]
        · let idx : Fin b := ⟨p.val - ((n + 1) + (m + 1)), by omega⟩
          have hp_eq : p = ⟨(n + 1) + (m + 1) + idx.val, by dsimp [idx]; omega⟩ :=
            Fin.ext (by dsimp [idx]; omega)
          dsimp only [st]
          rw [hp_eq, combineRegs_borr, combineRegs_borr]
  rw [hrun_eq]
  symm
  rw [Finset.sum_eq_single y]
  · cases hxn : x ⟨n, by omega⟩
    · have hy_eq : bitsToNat y = regVal sys st := by simp [hy_val, targetLo, hxn]
      have hx_eq : bitsToNat x = regVal sys st := by simp [hx_split, hxn]
      simp only [gateOfUnitary_coe, ofFinMatrix_apply, ctrlOneBlock_apply, bitsEquivFin_apply_val,
        hy_eq, hreg_lt, ↓reduceDIte]
      have hfin : bitsEquivFin (n + 1) y = bitsEquivFin (n + 1) x := by
        apply Fin.ext
        rw [bitsEquivFin_apply_val, bitsEquivFin_apply_val, hy_eq, hx_eq]
      simp [hfin]
    · have hy_eq : bitsToNat y = targetLo + 2 ^ n := by simp [hy_val, hxn]
      have hx_eq : bitsToNat x = regVal sys st + 2 ^ n := by simp [hx_split, hxn]
      have hny : ¬ (targetLo + 2 ^ n < 2 ^ n) := by omega
      have hnx : ¬ (regVal sys st + 2 ^ n < 2 ^ n) := by omega
      simp only [gateOfUnitary_coe, ofFinMatrix_apply, ctrlOneBlock_apply, bitsEquivFin_apply_val,
        hy_eq, hx_eq, hny, hnx, ↓reduceDIte, ushiftMatrix_eq, upshiftPowMatrix_apply,
        Nat.add_sub_cancel]
      have hlo_eq : targetLo = (regVal sys st + 2 ^ n - (K - 1)) % 2 ^ n := by
        simp [targetLo, hxn]
      have hK_lt_2n : K - 1 < 2 ^ n :=
        lt_of_lt_of_le hKm1 (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hcheck : regVal sys st = (targetLo + (K - 1)) % 2 ^ n := by
        rw [hlo_eq, Nat.mod_add_mod,
          show regVal sys st + 2 ^ n - (K - 1) + (K - 1) = regVal sys st + 2 ^ n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hreg_lt]
      simp [hcheck]
  · intro z _ hz
    have hzero : ctrlOneBlock n (ushiftMatrix K n) (bitsEquivFin (n + 1) z)
        (bitsEquivFin (n + 1) x) = 0 := by
      cases hxn : x ⟨n, by omega⟩
      · have hx_eq : bitsToNat x = regVal sys st := by simp [hx_split, hxn]
        simp only [ctrlOneBlock_apply, bitsEquivFin_apply_val, hx_eq, hreg_lt, ↓reduceDIte]
        split_ifs with hz_lt heq
        · exfalso; apply hz
          have hy_eq : bitsToNat y = regVal sys st := by simp [hy_val, targetLo, hxn]
          have hzx : bitsToNat z = bitsToNat x := by
            have := congrArg Fin.val heq
            simpa [bitsEquivFin_apply_val] using this
          have hxy : bitsToNat x = bitsToNat y := by rw [hx_eq, hy_eq]
          rw [← natToBits_bitsToNat z, ← natToBits_bitsToNat y, hzx, hxy]
        · rfl
        · rfl
      · have hx_eq : bitsToNat x = regVal sys st + 2 ^ n := by simp [hx_split, hxn]
        have hnx : ¬ (regVal sys st + 2 ^ n < 2 ^ n) := by omega
        simp only [ctrlOneBlock_apply, bitsEquivFin_apply_val, hx_eq, hnx, ↓reduceDIte]
        split_ifs with hz_lt heq
        · exfalso
          have hzx : bitsToNat z = bitsToNat x := by
            have := congrArg Fin.val heq
            simpa [bitsEquivFin_apply_val] using this
          omega
        · rfl
        · rw [ushiftMatrix_eq, upshiftPowMatrix_apply]
          simp only [Nat.add_sub_cancel]
          have hne : regVal sys st ≠ (bitsToNat z - 2 ^ n + (K - 1)) % 2 ^ n := by
            intro heq'
            apply hz
            have hz_ge : 2 ^ n ≤ bitsToNat z := Nat.le_of_not_lt hz_lt
            have hz_lt2 : bitsToNat z < 2 ^ n + 2 ^ n := by
              have := bitsToNat_lt z; rwa [pow_succ', two_mul] at this
            have hK_lt_2n : K - 1 < 2 ^ n :=
              lt_of_lt_of_le hKm1 (Nat.pow_le_pow_right (by norm_num) (by omega))
            have hsub_eq : bitsToNat z - 2 ^ n = (regVal sys st + 2 ^ n - (K - 1)) % 2 ^ n := by
              have h1 : (bitsToNat z - 2 ^ n + (K - 1) + (2 ^ n - (K - 1))) % 2 ^ n =
                  (regVal sys st + (2 ^ n - (K - 1))) % 2 ^ n := by
                rw [Nat.add_mod (bitsToNat z - 2 ^ n + (K - 1)), ← heq', Nat.add_mod_mod]
              rw [show bitsToNat z - 2 ^ n + (K - 1) + (2 ^ n - (K - 1)) =
                  (bitsToNat z - 2 ^ n) + 2 ^ n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : bitsToNat z - 2 ^ n < 2 ^ n),
                show regVal sys st + (2 ^ n - (K - 1)) =
                  regVal sys st + 2 ^ n - (K - 1) by omega] at h1
              exact h1
            have hy_eq : bitsToNat y = (regVal sys st + 2 ^ n - (K - 1)) % 2 ^ n + 2 ^ n := by
              simp [hy_val, targetLo, hxn]
            have hzy : bitsToNat z = bitsToNat y := by omega
            rw [← natToBits_bitsToNat z, ← natToBits_bitsToNat y, hzy]
          simp [hne]
    rw [gateOfUnitary_coe, ofFinMatrix_apply, hzero, zero_smul]
  · simp

/-- **Repaired Corollary 1 (`arXiv:2309.09350`, tight `0`-borrowed form)**: `controlled-USHIFT_n`
can be executed using `m + 1` ancilla qubits, `0` external borrowed qubits, and `≤ 114 n`
`{NOT, CNOT, Toffoli}` gates (`m < n`, `2 * K ≤ 2 ^ m`). -/
theorem cor_cushift_repaired {K m n : ℕ} (hK : 1 ≤ K) (hKm : 2 * K ≤ 2 ^ m) (hmn : m < n) :
    ∃ C : Circuit ((n + 1) + (m + 1) + 0),
      Circuit.IsOver ClassicalGates C ∧
      C.length ≤ 114 * n ∧
      ImplementsWithAncillaBorrowed (n + 1) (m + 1) 0
        (gateOfUnitary (ctrlOneBlock n (ushiftMatrix K n))
          (ctrlOneBlock_mem_unitaryGroup (ushiftMatrix_mem_unitaryGroup K n))) C :=
  ⟨_, ctrlUshiftCodes_implements (b := 0) hK hKm hmn⟩

/-- **Repaired Corollary 1 (`arXiv:2309.09350`, 1-borrowed signature)**: matching Corollary 1's
register budget (`m + 1` ancillas, `1` borrowed qubit) with `≤ 114 n` `{NOT, CNOT, Toffoli}`
gates. -/
theorem cor_cushift_repaired_with_borr {K m n : ℕ} (hK : 1 ≤ K) (hKm : 2 * K ≤ 2 ^ m)
    (hmn : m < n) :
    ∃ C : Circuit ((n + 1) + (m + 1) + 1),
      Circuit.IsOver ClassicalGates C ∧
      C.length ≤ 114 * n ∧
      ImplementsWithAncillaBorrowed (n + 1) (m + 1) 1
        (gateOfUnitary (ctrlOneBlock n (ushiftMatrix K n))
          (ctrlOneBlock_mem_unitaryGroup (ushiftMatrix_mem_unitaryGroup K n))) C :=
  ⟨_, ctrlUshiftCodes_implements (b := 1) hK hKm hmn⟩

end Papers.arxiv_2309_09350
