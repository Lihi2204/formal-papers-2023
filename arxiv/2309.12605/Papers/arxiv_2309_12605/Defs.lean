module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen-Jie Liu, Yong Xu, James C. N. Yang,
   Wen-Bin Yu, Lian-Hua Chi, "Privacy-Preserving Quantum Two-Party Geometric Intersection",
   arXiv:2309.12605v1, https://arxiv.org/abs/2309.12605, DOI:
   https://doi.org/10.32604/cmc.2019.03551. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card

/-!
# Core Definitions for the PQGI Protocol (`arXiv:2309.12605v1`)

This module defines the geometric problems (Section 2.1, Problems 1–2), grid-set intersection
counts, quantum registers, unitary oracle operators (`O_A`, `O_B`, `O_f`, and `O_A ⊗ I`), and
protocol states (`|ψ_A⟩`, `|ψ_A'⟩`, `|ψ_AB⟩`, `|ψ_AB'⟩`) from Section 2 and Section 3 of
Wen-Jie Liu, Yong Xu, James C. N. Yang, Wen-Bin Yu, and Lian-Hua Chi, *Privacy-Preserving
Quantum Two-Party Geometric Intersection* (`arXiv:2309.12605v1`, `paper.md:31-130`). Data
labels are represented as `r`-bit strings `BitString r` (numbered `0, …, 2^r - 1` via
`BitString.equivFin r`).

## Main definitions

* `pointInclusion`, `geometricIntersection`: Problems 1 and 2 (`paper.md:37-40`).
* `gridIntersectionCount`: the count `t = ∑_{i,j} 1_{a_i ⊕ b_j = 0}` (`paper.md:128`).
* `PartyReg`, `JointReg`: qubit register index types for Alice, Bob, and the joint system.
* `oracleMatrix`, `oracleOp`: unitary encoding oracle `O_A` / `O_B` (`paper.md:76, 82`).
* `xorOracleMatrix`, `xorOracleOp`: unitary XOR oracle `O_f` (`paper.md:102`).
* `checkMatrix`, `checkOp`: Alice's Step 3 verification operator `O_A ⊗ I` (`paper.md:115`).
* `initialState`, `encodedState`, `psiAB`, `psiAB'`: the protocol quantum states.
* `dataAZeroSet`, `dataBZeroSet`: computational-basis events `D_a = |0⟩` and `D_b = |0⟩`.

## Main results

* `pointInclusion_iff_geometricIntersection`: Problem 1 reduces to Problem 2 (`paper.md:40`).
* `gridIntersectionCount_pos_iff`, `gridIntersectionCount_eq_card_inter`: intersection count
  characterizations (`paper.md:128`).
* `checkMatrix_eq_kronecker`: `checkMatrix a N = oracleMatrix a ⊗ₖ 1`.
-/

public section

namespace Papers.arxiv_2309_12605

open scoped BigOperators ComplexOrder Kronecker Matrix
open Cslib Cslib.BitString Cslib.Quantum Finset Matrix

/-! ### Section 2.1: Privacy-Preserving Point Inclusion and Geometric Intersection -/

/-- **Problem 1 (Privacy-preserving point inclusion, `paper.md:37`)**: deciding whether Alice's
private point `pA` belongs to Bob's private geometric graph `GB`. -/
def pointInclusion {α : Type*} (pA : α) (GB : Set α) : Prop :=
  pA ∈ GB

/-- **Problem 2 (Privacy-preserving two-party geometric intersection, `paper.md:39`)**: deciding
whether Alice's and Bob's private geometric graphs `GA` and `GB` have nonempty intersection. -/
def geometricIntersection {α : Type*} (GA GB : Set α) : Prop :=
  (GA ∩ GB).Nonempty

/-- Characterization of `pointInclusion`. -/
theorem pointInclusion_iff {α : Type*} (pA : α) (GB : Set α) :
    pointInclusion pA GB ↔ pA ∈ GB := by
  rfl

/-- Characterization of `geometricIntersection`. -/
theorem geometricIntersection_iff {α : Type*} (GA GB : Set α) :
    geometricIntersection GA GB ↔ (GA ∩ GB).Nonempty := by
  rfl

/-- **Problem 1 as a special case of Problem 2 (`paper.md:40`)**: point inclusion `pA ∈ GB` is
equivalent to geometric intersection of the singleton `{pA}` with `GB`. -/
theorem pointInclusion_iff_geometricIntersection {α : Type*} (pA : α) (GB : Set α) :
    pointInclusion pA GB ↔ geometricIntersection {pA} GB := by
  simp [pointInclusion, geometricIntersection]

/-! ### Bitstring XOR and Grid-Set Intersection Count -/

/-- Coordinatewise XOR of two `r`-bit strings vanishes if and only if they are equal. -/
theorem bitString_add_eq_zero_iff {r : ℕ} (x y : BitString r) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc
      x = x + y + y := (BitString.add_cancel_right x y).symm
      _ = 0 + y := by rw [h]
      _ = y := zero_add y
  · rintro rfl
    exact BitString.add_self x

/-- Any `r`-bit string with positive unsigned value (`≥ 1`, as in `paper.md:65, 222`) is
nonzero (`≠ |0⟩^{⊗ r}`). -/
theorem bitString_ne_zero_of_pos_val {r : ℕ} {x : BitString r}
    (hx : 1 ≤ (BitString.equivFin r x : ℕ)) : x ≠ 0 := by
  intro h0
  rw [h0] at hx
  change 1 ≤ (BitString.equivFin r (fun _ => false) : ℕ) at hx
  rw [BitString.val_equivFin_false] at hx
  omega

/-- The number `t = ∑_{i=0}^{M-1} ∑_{j=0}^{N-1} 1_{a_i ⊕ b_j = 0}` of matching grid pairs
between Alice's grid list `a` and Bob's grid list `b` (`paper.md:128`). -/
def gridIntersectionCount {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) : ℕ :=
  #(Finset.univ.filter fun p : Fin M × Fin N => a p.1 + b p.2 = 0)

/-- `gridIntersectionCount a b` equals the number of index pairs `(i, j)` with `a i = b j`. -/
theorem gridIntersectionCount_eq_card_eq {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    gridIntersectionCount a b = #(Finset.univ.filter fun p : Fin M × Fin N => a p.1 = b p.2) := by
  unfold gridIntersectionCount
  congr 1
  ext p
  simp [bitString_add_eq_zero_iff]

/-- `gridIntersectionCount a b` is at most `M * N`. -/
theorem gridIntersectionCount_le {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    gridIntersectionCount a b ≤ M * N := by
  unfold gridIntersectionCount
  calc
    #(Finset.univ.filter fun p : Fin M × Fin N => a p.1 + b p.2 = 0)
        ≤ #(Finset.univ : Finset (Fin M × Fin N)) := card_filter_le _ _
    _ = M * N := by simp

/-- The intersection count `t` is positive if and only if there exist `i, j` with `a i = b j`
(`paper.md:128`). -/
theorem gridIntersectionCount_pos_iff {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    0 < gridIntersectionCount a b ↔ ∃ i : Fin M, ∃ j : Fin N, a i = b j := by
  rw [gridIntersectionCount_eq_card_eq, Finset.card_pos]
  constructor
  · rintro ⟨⟨i, j⟩, h⟩
    exact ⟨i, j, (Finset.mem_filter.mp h).2⟩
  · rintro ⟨i, j, hij⟩
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩

/-- The intersection count `t` is positive if and only if the grid sets `Set.range a` and
`Set.range b` intersect (`paper.md:128`). -/
theorem gridIntersectionCount_pos_iff_geometricIntersection {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    0 < gridIntersectionCount a b ↔ geometricIntersection (Set.range a) (Set.range b) := by
  rw [gridIntersectionCount_pos_iff, geometricIntersection_iff]
  constructor
  · rintro ⟨i, j, hij⟩
    exact ⟨a i, ⟨i, rfl⟩, ⟨j, hij.symm⟩⟩
  · rintro ⟨x, ⟨i, rfl⟩, ⟨j, hj⟩⟩
    exact ⟨i, j, hj.symm⟩

/-- Under the standing uniqueness hypothesis (`paper.md:65`, where `a` and `b` enumerate distinct
grid serial numbers), `gridIntersectionCount a b` equals the cardinality of the set intersection
`S_A ∩ S_B`. -/
theorem gridIntersectionCount_eq_card_inter {M N r : ℕ}
    {a : Fin M → BitString r} {b : Fin N → BitString r}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    gridIntersectionCount a b =
      #(Finset.univ.image a ∩ Finset.univ.image b) := by
  rw [gridIntersectionCount_eq_card_eq]
  refine Finset.card_bij (fun p _ => a p.1) ?_ ?_ ?_
  · intro p hp
    have heq : a p.1 = b p.2 := (Finset.mem_filter.mp hp).2
    refine Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem a (Finset.mem_univ _), ?_⟩
    rw [heq]
    exact Finset.mem_image_of_mem b (Finset.mem_univ _)
  · intro p₁ hp₁ p₂ hp₂ h
    have h₁ : a p₁.1 = b p₁.2 := (Finset.mem_filter.mp hp₁).2
    have h₂ : a p₂.1 = b p₂.2 := (Finset.mem_filter.mp hp₂).2
    exact Prod.ext (ha h) (hb (h₁.symm.trans (h.trans h₂)))
  · intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxa, hxb⟩
    rcases Finset.mem_image.mp hxa with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxb with ⟨j, _, hj⟩
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm⟩, rfl⟩

/-! ### Quantum Registers and Permutation Unitaries -/

/-- Basis index type of one party's register: `⌈log₂ M⌉` address qubits paired with `r` data
qubits (`paper.md:73`). -/
abbrev PartyReg (M r : ℕ) : Type :=
  BitString (Nat.clog 2 M) × BitString r

/-- Basis index type of the joint Alice–Bob system: `(A_a, D_a)` paired with `(A_b, D_b)`
(`paper.md:99-105`). -/
abbrev JointReg (M N r : ℕ) : Type :=
  PartyReg M r × PartyReg N r

/-- Cardinality of one party's register basis is `2 ^ (⌈log₂ M⌉ + r)`. -/
theorem card_partyReg (M r : ℕ) :
    Fintype.card (PartyReg M r) = 2 ^ (Nat.clog 2 M + r) := by
  simp [PartyReg, pow_add]

/-- Cardinality of the joint register basis is `2 ^ (⌈log₂ M⌉ + ⌈log₂ N⌉ + 2 * r)`. -/
theorem card_jointReg (M N r : ℕ) :
    Fintype.card (JointReg M N r) = 2 ^ (Nat.clog 2 M + Nat.clog 2 N + 2 * r) := by
  simp only [JointReg, PartyReg, Fintype.card_prod, BitString.card, ← pow_add]
  congr 1
  omega

/-- Construct the unitary permutation matrix associated with a bijection `σ` on a finite basis. -/
def permUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    unitaryGroup ι ℂ :=
  ⟨Matrix.of fun y x => if y = σ x then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext x₁ x₂
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, apply_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single (σ x₁)]
    · by_cases h : x₁ = x₂
      · subst h; simp
      · have hne : σ x₁ ≠ σ x₂ := fun hσ => h (σ.injective hσ)
        simp [h, hne]
    · intro y _ hy
      simp [hy]
    · intro h
      exact absurd (Finset.mem_univ _) h⟩

/-- Matrix entry formula for `permUnitary`. -/
theorem permUnitary_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (y x : ι) :
    (permUnitary σ : Matrix ι ι ℂ) y x = if y = σ x then 1 else 0 := by
  rfl

/-- Action of `unitaryEquiv (permUnitary σ)` on a computational basis ket `|x⟩`. -/
theorem unitaryEquiv_permUnitary_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (x : ι) :
    unitaryEquiv (permUnitary σ) (ket x) = ket (σ x) := by
  ext y
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single x]
  · simp [permUnitary_apply, ket_apply]
  · intro z _ hz
    simp [ket_apply, hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Action of `unitaryEquiv (permUnitary σ)` on an arbitrary state vector when `σ` is an
involution. -/
theorem unitaryEquiv_permUnitary_apply_of_involutive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (hσ : Function.Involutive σ) (ψ : EuclideanSpace ℂ ι) (y : ι) :
    (unitaryEquiv (permUnitary σ) ψ).ofLp y = ψ.ofLp (σ y) := by
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (σ y)]
  · simp [permUnitary_apply, hσ y]
  · intro z _ hz
    have hne : y ≠ σ z := by
      intro hy
      apply hz
      rw [hy, hσ z]
    simp [permUnitary_apply, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- An involutive permutation induces an involutive unitary matrix. -/
theorem permUnitary_mul_self_of_involutive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (hσ : Function.Involutive σ) :
    permUnitary σ * permUnitary σ = 1 := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, permUnitary_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (σ x)]
  · simp [hσ x]
  · intro z _ hz
    simp [hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### Party Lookup, Encoding Oracles `O_A`, `O_B`, XOR Oracle `O_f`, and Check Operator -/

/-- Decodable lookup of a party's `r`-bit grid label at address `addr : BitString (Nat.clog 2 M)`,
returning `0` on out-of-range padding addresses `addr ≥ M`. -/
def addrLookup {M r : ℕ} (a : Fin M → BitString r) (addr : BitString (Nat.clog 2 M)) :
    BitString r :=
  if h : (BitString.equivFin (Nat.clog 2 M) addr : ℕ) < M then
    a ⟨(BitString.equivFin (Nat.clog 2 M) addr : ℕ), h⟩
  else
    0

/-- Looking up the canonical address encoding `indexBits i` returns `a i`. -/
@[simp] theorem addrLookup_indexBits {M r : ℕ} (a : Fin M → BitString r) (i : Fin M) :
    addrLookup a (indexBits i) = a i := by
  unfold addrLookup
  have hval : (BitString.equivFin (Nat.clog 2 M) (indexBits i) : ℕ) = i.val := by
    simp [indexBits]
  simp [hval, i.isLt]

/-- The basis involution underlying the party oracle `O_A` / `O_B`:
`(addr, d) ↦ (addr, d ⊕ a[addr])` (`paper.md:76, 82, 115`). -/
def oraclePerm {M r : ℕ} (a : Fin M → BitString r) : Equiv.Perm (PartyReg M r) where
  toFun p := (p.1, p.2 + addrLookup a p.1)
  invFun p := (p.1, p.2 + addrLookup a p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- Applying `oraclePerm a` to `(addr, d)` XORs `addrLookup a addr` into `d`. -/
theorem oraclePerm_apply {M r : ℕ} (a : Fin M → BitString r) (p : PartyReg M r) :
    oraclePerm a p = (p.1, p.2 + addrLookup a p.1) := by
  rfl

/-- `oraclePerm a` is an involution. -/
theorem oraclePerm_involutive {M r : ℕ} (a : Fin M → BitString r) :
    Function.Involutive (oraclePerm a) := fun p => by
  simp [oraclePerm_apply]

/-- Unitary matrix representation of the party encoding oracle `O_A` / `O_B` (`paper.md:76, 82`). -/
def oracleMatrix {M r : ℕ} (a : Fin M → BitString r) : unitaryGroup (PartyReg M r) ℂ :=
  permUnitary (oraclePerm a)

/-- The unitary operator `O_A` / `O_B` acting on a party's `(⌈log₂ M⌉ + r)`-qubit Hilbert space. -/
noncomputable def oracleOp {M r : ℕ} (a : Fin M → BitString r) :
    EuclideanSpace ℂ (PartyReg M r) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (PartyReg M r) :=
  unitaryEquiv (oracleMatrix a)

/-- Amplitude action of `O_A` on an arbitrary state vector. -/
theorem oracleOp_apply {M r : ℕ} (a : Fin M → BitString r)
    (ψ : EuclideanSpace ℂ (PartyReg M r)) (p : PartyReg M r) :
    (oracleOp a ψ).ofLp p = ψ.ofLp (p.1, p.2 + addrLookup a p.1) :=
  unitaryEquiv_permUnitary_apply_of_involutive (oraclePerm a) (oraclePerm_involutive a) ψ p

/-- `O_A` acts on basis kets by `|addr, d⟩ ↦ |addr, d ⊕ a[addr]⟩`. -/
theorem oracleOp_ket {M r : ℕ} (a : Fin M → BitString r)
    (addr : BitString (Nat.clog 2 M)) (d : BitString r) :
    oracleOp a (ket (addr, d)) = ket (addr, d + addrLookup a addr) :=
  unitaryEquiv_permUnitary_ket (oraclePerm a) (addr, d)

/-- `O_A` maps `|i⟩|0⟩` to `|i⟩|a_i⟩` for every `i : Fin M`. -/
theorem oracleOp_ket_zero {M r : ℕ} (a : Fin M → BitString r) (i : Fin M) :
    oracleOp a (ket (indexBits i, (0 : BitString r))) = ket (indexBits i, a i) := by
  rw [oracleOp_ket, addrLookup_indexBits, zero_add]

/-- `O_A` uncomputes `|i⟩|a_i⟩` back to `|i⟩|0⟩` for every `i : Fin M`. -/
theorem oracleOp_ket_self {M r : ℕ} (a : Fin M → BitString r) (i : Fin M) :
    oracleOp a (ket (indexBits i, a i)) = ket (indexBits i, (0 : BitString r)) := by
  rw [oracleOp_ket, addrLookup_indexBits, BitString.add_self]

/-- `oracleMatrix a` is involutive: `O_A * O_A = 1`. -/
theorem oracleMatrix_mul_self {M r : ℕ} (a : Fin M → BitString r) :
    oracleMatrix a * oracleMatrix a = 1 :=
  permUnitary_mul_self_of_involutive (oraclePerm a) (oraclePerm_involutive a)

/-- `oracleOp a` is involutive: `O_A (O_A ψ) = ψ`. -/
theorem oracleOp_involutive {M r : ℕ} (a : Fin M → BitString r) :
    Function.Involutive (oracleOp a) := by
  intro ψ
  unfold oracleOp
  rw [← unitaryEquiv_mul, oracleMatrix_mul_self, unitaryEquiv_one]

/-- The public, input-independent basis involution underlying the XOR oracle `O_f`:
`((ia, da), (ib, db)) ↦ ((ia, da), (ib, da ⊕ db))` (`paper.md:102`). -/
def xorOraclePerm (M N r : ℕ) : Equiv.Perm (JointReg M N r) where
  toFun p := (p.1, (p.2.1, p.1.2 + p.2.2))
  invFun p := (p.1, (p.2.1, p.1.2 + p.2.2))
  left_inv p := by simp
  right_inv p := by simp

/-- Applying `xorOraclePerm` XORs `D_a` into `D_b`. -/
theorem xorOraclePerm_apply (M N r : ℕ) (p : JointReg M N r) :
    xorOraclePerm M N r p = (p.1, (p.2.1, p.1.2 + p.2.2)) := by
  rfl

/-- `xorOraclePerm` is an involution. -/
theorem xorOraclePerm_involutive (M N r : ℕ) :
    Function.Involutive (xorOraclePerm M N r) := fun p => by
  simp [xorOraclePerm_apply]

/-- Unitary matrix representation of the XOR oracle `O_f` (`paper.md:102`). -/
def xorOracleMatrix (M N r : ℕ) : unitaryGroup (JointReg M N r) ℂ :=
  permUnitary (xorOraclePerm M N r)

/-- The unitary operator `O_f` acting on the joint Alice–Bob register space. -/
noncomputable def xorOracleOp (M N r : ℕ) :
    EuclideanSpace ℂ (JointReg M N r) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (JointReg M N r) :=
  unitaryEquiv (xorOracleMatrix M N r)

/-- Amplitude action of `O_f` on an arbitrary joint state vector. -/
theorem xorOracleOp_apply {M N r : ℕ}
    (ψ : EuclideanSpace ℂ (JointReg M N r)) (p : JointReg M N r) :
    (xorOracleOp M N r ψ).ofLp p = ψ.ofLp (p.1, (p.2.1, p.1.2 + p.2.2)) :=
  unitaryEquiv_permUnitary_apply_of_involutive (xorOraclePerm M N r)
    (xorOraclePerm_involutive M N r) ψ p

/-- `O_f` acts on computational basis kets by `|ia, da, ib, db⟩ ↦ |ia, da, ib, da ⊕ db⟩`. -/
theorem xorOracleOp_ket {M N r : ℕ}
    (ia : BitString (Nat.clog 2 M)) (da : BitString r)
    (ib : BitString (Nat.clog 2 N)) (db : BitString r) :
    xorOracleOp M N r (ket ((ia, da), (ib, db))) = ket ((ia, da), (ib, da + db)) :=
  unitaryEquiv_permUnitary_ket (xorOraclePerm M N r) ((ia, da), (ib, db))

/-- `xorOracleMatrix` is involutive: `O_f * O_f = 1`. -/
theorem xorOracleMatrix_mul_self (M N r : ℕ) :
    xorOracleMatrix M N r * xorOracleMatrix M N r = 1 :=
  permUnitary_mul_self_of_involutive (xorOraclePerm M N r) (xorOraclePerm_involutive M N r)

/-- `xorOracleOp` is involutive: `O_f (O_f ψ) = ψ`. -/
theorem xorOracleOp_involutive (M N r : ℕ) :
    Function.Involutive (xorOracleOp M N r) := by
  intro ψ
  unfold xorOracleOp
  rw [← unitaryEquiv_mul, xorOracleMatrix_mul_self, unitaryEquiv_one]

/-- The basis involution underlying Step 3's verification operator `O_A ⊗ I`:
acting by `O_A` on `(A_a, D_a)` and identically on `(A_b, D_b)` (`paper.md:115`). -/
def checkPerm {M r : ℕ} (a : Fin M → BitString r) (N : ℕ) : Equiv.Perm (JointReg M N r) where
  toFun p := (oraclePerm a p.1, p.2)
  invFun p := (oraclePerm a p.1, p.2)
  left_inv p := by simp [oraclePerm_apply]
  right_inv p := by simp [oraclePerm_apply]

/-- Applying `checkPerm a N` applies `oraclePerm a` to Alice's register and preserves Bob's. -/
theorem checkPerm_apply {M r : ℕ} (a : Fin M → BitString r) (N : ℕ) (p : JointReg M N r) :
    checkPerm a N p = (oraclePerm a p.1, p.2) := by
  rfl

/-- `checkPerm a N` is an involution. -/
theorem checkPerm_involutive {M r : ℕ} (a : Fin M → BitString r) (N : ℕ) :
    Function.Involutive (checkPerm a N) := fun p => by
  simp [checkPerm_apply, oraclePerm_apply]

/-- Unitary matrix representation of Alice's Step 3 operator `O_A ⊗ I` (`paper.md:115`). -/
def checkMatrix {M r : ℕ} (a : Fin M → BitString r) (N : ℕ) :
    unitaryGroup (JointReg M N r) ℂ :=
  permUnitary (checkPerm a N)

/-- `checkMatrix a N` equals the Kronecker product `O_A ⊗ I` (`paper.md:115`). -/
theorem checkMatrix_eq_kronecker {M r : ℕ} (a : Fin M → BitString r) (N : ℕ) :
    (checkMatrix a N : Matrix (JointReg M N r) (JointReg M N r) ℂ) =
      (oracleMatrix a : Matrix (PartyReg M r) (PartyReg M r) ℂ) ⊗ₖ
        (1 : Matrix (PartyReg N r) (PartyReg N r) ℂ) := by
  ext ⟨ya, yb⟩ ⟨xa, xb⟩
  simp only [checkMatrix, oracleMatrix, permUnitary_apply, checkPerm_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : ya = oraclePerm a xa <;> by_cases h2 : yb = xb <;> simp [h1, h2]

/-- The unitary operator `O_A ⊗ I` acting on the joint register space in Step 3 (`paper.md:115`). -/
noncomputable def checkOp {M r : ℕ} (a : Fin M → BitString r) (N : ℕ) :
    EuclideanSpace ℂ (JointReg M N r) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (JointReg M N r) :=
  unitaryEquiv (checkMatrix a N)

/-- Amplitude action of `O_A ⊗ I` on an arbitrary joint state vector. -/
theorem checkOp_apply {M N r : ℕ} (a : Fin M → BitString r)
    (ψ : EuclideanSpace ℂ (JointReg M N r)) (p : JointReg M N r) :
    (checkOp a N ψ).ofLp p = ψ.ofLp ((p.1.1, p.1.2 + addrLookup a p.1.1), p.2) :=
  unitaryEquiv_permUnitary_apply_of_involutive (checkPerm a N) (checkPerm_involutive a N) ψ p

/-- `checkOp a N` acts on computational basis kets by applying `O_A` to `(A_a, D_a)`. -/
theorem checkOp_ket {M N r : ℕ} (a : Fin M → BitString r)
    (ia : BitString (Nat.clog 2 M)) (da : BitString r)
    (ib : BitString (Nat.clog 2 N)) (db : BitString r) :
    checkOp a N (ket ((ia, da), (ib, db))) =
      ket ((ia, da + addrLookup a ia), (ib, db)) :=
  unitaryEquiv_permUnitary_ket (checkPerm a N) ((ia, da), (ib, db))

/-- `checkOp a N` acts on product states as `(O_A ψ_A) ⊗ ψ_B`. -/
theorem checkOp_prodState {M N r : ℕ} (a : Fin M → BitString r)
    (ψA : EuclideanSpace ℂ (PartyReg M r)) (ψB : EuclideanSpace ℂ (PartyReg N r)) :
    checkOp a N (prodState ψA ψB) = prodState (oracleOp a ψA) ψB := by
  ext ⟨ya, yb⟩
  rw [checkOp, unitaryEquiv_apply, checkMatrix_eq_kronecker,
    kronecker_mulVec_prodState, prodState_apply, oracleOp, unitaryEquiv_apply,
    Matrix.one_mulVec]

/-! ### Protocol Quantum States and Measurement Events -/

/-- A party's initial uniform superposition state
`|ψ⟩ = (1 / √M) ∑_{i=0}^{M-1} |i⟩ ⊗ |0⟩^{⊗ r}` (`paper.md:53-55, 73`). -/
noncomputable def initialState (M r : ℕ) : EuclideanSpace ℂ (PartyReg M r) :=
  (((Real.sqrt M)⁻¹ : ℝ) : ℂ) • ∑ i : Fin M, ket (indexBits i, (0 : BitString r))

/-- A party's encoded state after applying `O_A` / `O_B`:
`|ψ'⟩ = (1 / √M) ∑_{i=0}^{M-1} |i⟩|a_i⟩` (`paper.md:76, 82, 85`). -/
noncomputable def encodedState {M r : ℕ} (a : Fin M → BitString r) :
    EuclideanSpace ℂ (PartyReg M r) :=
  (((Real.sqrt M)⁻¹ : ℝ) : ℂ) • ∑ i : Fin M, ket (indexBits i, a i)

/-- The joint state `|ψ_AB⟩` produced by Bob in Step 2 via `O_f (|ψ_A'⟩ ⊗ |ψ_B'⟩)`
(`paper.md:102-105`). -/
noncomputable def psiAB {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    EuclideanSpace ℂ (JointReg M N r) :=
  xorOracleOp M N r (prodState (encodedState a) (encodedState b))

/-- The joint state `|ψ_AB'⟩` produced by Alice in Step 3 via `(O_A ⊗ I) |ψ_AB⟩`
(`paper.md:115-120`). -/
noncomputable def psiAB' {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    EuclideanSpace ℂ (JointReg M N r) :=
  checkOp a N (psiAB a b)

/-- Explicit superposition expansion of `initialState M r`. -/
theorem initialState_eq_sum (M r : ℕ) :
    initialState M r =
      (((Real.sqrt M)⁻¹ : ℝ) : ℂ) • ∑ i : Fin M, ket (indexBits i, (0 : BitString r)) := by
  rfl

/-- Explicit superposition expansion of `encodedState a`. -/
theorem encodedState_eq_sum {M r : ℕ} (a : Fin M → BitString r) :
    encodedState a =
      (((Real.sqrt M)⁻¹ : ℝ) : ℂ) • ∑ i : Fin M, ket (indexBits i, a i) := by
  rfl

/-- Definition of `psiAB` via the Step 2 XOR oracle `O_f`. -/
theorem psiAB_eq_xorOracle {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    psiAB a b = xorOracleOp M N r (prodState (encodedState a) (encodedState b)) := by
  rfl

/-- Definition of `psiAB'` via Alice's Step 3 verification operator `O_A ⊗ I`. -/
theorem psiAB'_eq_checkOp {M N r : ℕ}
    (a : Fin M → BitString r) (b : Fin N → BitString r) :
    psiAB' a b = checkOp a N (psiAB a b) := by
  rfl

/-- Computational-basis event that Alice's data register `D_a` equals `|0⟩^{⊗ r}`
(`paper.md:120, 222`). -/
def dataAZeroSet (M N r : ℕ) : Finset (JointReg M N r) :=
  Finset.univ.filter fun p : JointReg M N r => p.1.2 = 0

/-- Membership characterization for `dataAZeroSet`. -/
theorem mem_dataAZeroSet {M N r : ℕ} (p : JointReg M N r) :
    p ∈ dataAZeroSet M N r ↔ p.1.2 = 0 := by
  simp [dataAZeroSet]

/-- Computational-basis event that Bob's data register `D_b` equals `|0⟩^{⊗ r}`
(`paper.md:128`). -/
def dataBZeroSet (M N r : ℕ) : Finset (JointReg M N r) :=
  Finset.univ.filter fun p : JointReg M N r => p.2.2 = 0

/-- Membership characterization for `dataBZeroSet`. -/
theorem mem_dataBZeroSet {M N r : ℕ} (p : JointReg M N r) :
    p ∈ dataBZeroSet M N r ↔ p.2.2 = 0 := by
  simp [dataBZeroSet]

/-- Amplitude formula for `initialState M r`. -/
theorem initialState_apply (M r : ℕ) (p : PartyReg M r) :
    (initialState M r).ofLp p =
      if (∃ i : Fin M, indexBits i = p.1) ∧ p.2 = 0 then (((Real.sqrt M)⁻¹ : ℝ) : ℂ) else 0 := by
  unfold initialState
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, ket_apply]
  by_cases h : (∃ i : Fin M, indexBits i = p.1) ∧ p.2 = 0
  · rcases h with ⟨⟨i, hi⟩, hp2⟩
    simp only [show (∃ i : Fin M, indexBits i = p.1) ∧ p.2 = 0 from ⟨⟨i, hi⟩, hp2⟩]
    rw [Finset.sum_eq_single i]
    · simp [Prod.ext_iff, hi, hp2]
    · intro k _ hki
      have hne : p ≠ (indexBits k, (0 : BitString r)) := by
        intro heq
        apply hki
        exact indexBits_injective ((congrArg Prod.fst heq).symm.trans hi.symm)
      simp [hne]
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'
  · simp only [h, ↓reduceIte]
    have hsum : (∑ i : Fin M, if p = (indexBits i, (0 : BitString r)) then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : p ≠ (indexBits i, (0 : BitString r)) := by
        intro heq
        apply h
        exact ⟨⟨i, (congrArg Prod.fst heq).symm⟩, congrArg Prod.snd heq⟩
      simp [hne]
    rw [hsum, mul_zero]

/-- Amplitude formula for `encodedState a`. -/
theorem encodedState_apply {M r : ℕ} (a : Fin M → BitString r) (p : PartyReg M r) :
    (encodedState a).ofLp p =
      if ∃ i : Fin M, indexBits i = p.1 ∧ a i = p.2 then (((Real.sqrt M)⁻¹ : ℝ) : ℂ) else 0 := by
  unfold encodedState
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, ket_apply]
  by_cases h : ∃ i : Fin M, indexBits i = p.1 ∧ a i = p.2
  · rcases h with ⟨i, hi1, hi2⟩
    simp only [show ∃ i : Fin M, indexBits i = p.1 ∧ a i = p.2 from ⟨i, hi1, hi2⟩, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp [hi1, hi2]
    · intro k _ hki
      have hne : p ≠ (indexBits k, a k) := by
        intro heq
        apply hki
        exact indexBits_injective ((congrArg Prod.fst heq).symm.trans hi1.symm)
      simp [hne]
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'
  · simp only [h, ↓reduceIte]
    have hsum : (∑ i : Fin M, if p = (indexBits i, a i) then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : p ≠ (indexBits i, a i) := by
        intro heq
        apply h
        exact ⟨i, (congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩
      simp [hne]
    rw [hsum, mul_zero]

/-- `encodedState a` has unit norm whenever `0 < M`. -/
theorem norm_encodedState {M r : ℕ} (hM : 0 < M) (a : Fin M → BitString r) :
    ‖encodedState a‖ = 1 := by
  have hsq : ‖encodedState a‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm :
        ∑ p : PartyReg M r, ‖(encodedState a).ofLp p‖ ^ 2 =
          ∑ p ∈ Finset.univ.image (fun i : Fin M => (indexBits i, a i)),
            ((M : ℝ)⁻¹) := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun p hp => ?_
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        have hex : ∃ k : Fin M, indexBits k = indexBits i ∧ a k = a i := ⟨i, rfl, rfl⟩
        rw [encodedState_apply]
        simp only [hex, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
          Real.sq_sqrt (Nat.cast_nonneg M)]
      · intro p _ hp
        have hnot : ¬∃ i : Fin M, indexBits i = p.1 ∧ a i = p.2 := by
          rintro ⟨i, h1, h2⟩
          apply hp
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Prod.ext h1 h2⟩
        rw [encodedState_apply]
        simp only [hnot, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
    rw [hterm, Finset.sum_const, Finset.card_image_of_injective]
    · simp [hM.ne']
    · intro i j hij
      exact indexBits_injective (congrArg Prod.fst hij)
  nlinarith [norm_nonneg (encodedState a)]

/-- `initialState M r` has unit norm whenever `0 < M`. -/
theorem norm_initialState {M r : ℕ} (hM : 0 < M) : ‖initialState M r‖ = 1 := by
  simpa [initialState, encodedState] using norm_encodedState hM (fun _ : Fin M => (0 : BitString r))

end Papers.arxiv_2309_12605
