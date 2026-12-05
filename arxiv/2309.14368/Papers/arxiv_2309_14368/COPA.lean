module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinsong Xu, Wenjie Liu, Wenbin Yu, "Quantum
   forgery attacks on COPA,AES-COPA and marble authenticated encryption algorithms",
   arXiv:2309.14368, https://arxiv.org/abs/2309.14368, DOI:
   https://doi.org/10.1007/s11128-021-03036-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.QueryComplexity.Quantum.SimonSearch
public import Papers.arxiv_2309_14368.GF128
public import Papers.arxiv_2309_14368.SimonCollision
import Mathlib.Tactic.Ring

/-!
# COPA Authenticated Encryption and Section 3 Quantum Forgery Attacks

This module formalizes the COPA authenticated encryption algorithm (`arXiv:2309.14368`, Section
2.1) and all five quantum forgery attacks of Section 3:

* **Section 3.2, Case 1** (`d = 1`, no associated data, Eqs. 1–3): oracle `copaNoADOneOracle`,
  period `6L`, forgery `M[1] ⊕ 6L`, and quantum recovery via `Cslib.Quantum.simonAlg`.
* **Section 3.2, Case 2** (`d ≥ 2`, no associated data, Eqs. 4–6): oracle `copaNoADTwoOracle`,
  period `σ ⊕ 5L`, forgery `M[2] ⊕ 5L ‖ M[1] ⊕ 5L ‖ M[3] ‖ ⋯ ‖ M[d]`, and quantum recovery.
* **Section 3.3, Case 1** (`a = d = 2`, full AD, Eqs. 7–9): oracle `copaADTwoFullOracle`
  satisfying the **exact** `SimonPromise` unconditionally for every permutation `E` with period
  `1 ‖ E(α₀ ⊕ 15L) ⊕ E(α₁ ⊕ 15L)`, combined AD + message forgery, and unconditional quantum
  recovery with probability `≥ 1 - (2^129 - 1) / 2^m`.
* **Section 3.3, Case 2** (`a = d = 2`, fractional AD, Eqs. 10–11): oracle `copaADTwoFracOracle`
  satisfying the **exact** `SimonPromise` unconditionally, combined forgery (including explicit
  `unpad10StarBlock` inversion), and unconditional quantum recovery.
* **Section 3.3, Case 3** (`a, d > 2`, full or fractional AD, Eqs. 12–13): oracle
  `copaADGeThreeOracle`, period `σ ⊕ 17L`, combined AD + message forgery for arbitrary `a, d ≥ 3`,
  quantum recovery, and a compiling counterexample to the literal `M[2] ⊕ 5L ‖ M[2] ⊕ 5L` print
  typo on `main.tex:482` (`copaTag_ad_ge_three_literal_typo_counterexample`).

## Main definitions

* `Papers.arxiv_2309_14368.toBitOracle`: conjugate a `GF128 → GF128` oracle into
  `Cslib.BitString 128 → Cslib.BitString 128` via `gf128EquivBitString`.
* `Papers.arxiv_2309_14368.copaL`, `Papers.arxiv_2309_14368.copaPMAC`,
  `Papers.arxiv_2309_14368.copaState`, `Papers.arxiv_2309_14368.copaTag`,
  `Papers.arxiv_2309_14368.copaCiphertext`: the COPA specification.
* `Papers.arxiv_2309_14368.copaNoADOneOracle`, `Papers.arxiv_2309_14368.copaNoADTwoOracle`,
  `Papers.arxiv_2309_14368.copaADTwoFullOracle`,
  `Papers.arxiv_2309_14368.copaADTwoFracOracle`,
  `Papers.arxiv_2309_14368.copaADGeThreeOracle`: the five Section 3 Simon oracles.

## Main results

* `Papers.arxiv_2309_14368.copa_noAD_one_quantum_attack`,
  `Papers.arxiv_2309_14368.copa_noAD_ge_two_quantum_attack`,
  `Papers.arxiv_2309_14368.copa_ad_two_full_quantum_attack`,
  `Papers.arxiv_2309_14368.copa_ad_two_frac_quantum_attack`,
  `Papers.arxiv_2309_14368.copa_ad_ge_three_quantum_attack`: end-to-end quantum period
  recovery and tag-forgery theorems for all Section 3 cases.
* `Papers.arxiv_2309_14368.copaTag_ad_ge_three_literal_typo_counterexample`: Case-1 source note
  counterexample for `main.tex:482`.
-/

public section

namespace Papers.arxiv_2309_14368

open Finset Cslib Cslib.QueryComplexity Cslib.Quantum

/-! ### Bit-String Oracle Bridge for `GF128` Functions -/

/-- Conjugate a `GF128 → GF128` function into a 128-bit Boolean oracle
`Cslib.BitString 128 → Cslib.BitString 128` along `gf128EquivBitString`. -/
noncomputable def toBitOracle (f : GF128 → GF128) : BitString 128 → BitString 128 :=
  fun x => gf128EquivBitString (f (gf128EquivBitString.symm x))

/-- Conjugate a `Bool × GF128 → GF128` function into `Bool × Cslib.BitString 128 → BitString 128`.
-/
noncomputable def toBoolBitOracle (f : Bool × GF128 → GF128) :
    Bool × BitString 128 → BitString 128 :=
  fun p => gf128EquivBitString (f (p.1, gf128EquivBitString.symm p.2))

/-- Periodicity in `GF128` transfers directly to `toBitOracle`. -/
theorem toBitOracle_periodic {f : GF128 → GF128} {s : GF128}
    (hf : ∀ x, f (x + s) = f x) (x : BitString 128) :
    toBitOracle f (x + gf128EquivBitString s) = toBitOracle f x := by
  unfold toBitOracle
  rw [map_add, AddEquiv.symm_apply_apply, hf]

/-- The collision probability of `toBitOracle f` equals the `GF128` collision fraction. -/
theorem collisionProb_toBitOracle (f : GF128 → GF128) (t : GF128) :
    collisionProb (toBitOracle f) (gf128EquivBitString t) =
      (#{x : GF128 | f x = f (x + t)} : ℝ) / 2 ^ 128 :=
  collisionProb_conj gf128EquivBitString f t

/-- A `GF128` collision bound transfers directly to all nonzero non-period shifts of
`toBitOracle f`. -/
theorem collisionProb_toBitOracle_le {f : GF128 → GF128} {s : GF128} {p₀ : ℝ}
    (hcoll : ∀ t : GF128, t ≠ 0 → t ≠ s → (#{x : GF128 | f x = f (x + t)} : ℝ) / 2 ^ 128 ≤ p₀)
    (t : BitString 128) (ht0 : t ≠ 0) (hts : t ≠ gf128EquivBitString s) :
    collisionProb (toBitOracle f) t ≤ p₀ := by
  set t' : GF128 := gf128EquivBitString.symm t
  have ht_eq : t = gf128EquivBitString t' := (AddEquiv.apply_symm_apply _ _).symm
  have ht'0 : t' ≠ 0 := by
    intro h0
    apply ht0
    rw [ht_eq, h0, map_zero]
  have ht's : t' ≠ s := by
    intro hs
    apply hts
    rw [ht_eq, hs]
  rw [ht_eq, collisionProb_toBitOracle]
  exact hcoll t' ht'0 ht's

/-- An exact Simon promise on `Bool × GF128` transfers directly to `toBoolBitOracle`. -/
theorem toBoolBitOracle_simonPromise {f : Bool × GF128 → GF128} {sb : Bool} {s : GF128}
    (hP : ∀ (b₁ b₂ : Bool) (x₁ x₂ : GF128),
      f (b₁, x₁) = f (b₂, x₂) ↔ (b₂ = b₁ ∧ x₂ = x₁) ∨ (b₂ = b₁ + sb ∧ x₂ = x₁ + s)) :
    ∀ p q : Bool × BitString 128,
      toBoolBitOracle f p = toBoolBitOracle f q ↔ q = p ∨ q = p + (sb, gf128EquivBitString s) := by
  intro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
  unfold toBoolBitOracle
  rw [gf128EquivBitString.injective.eq_iff, hP]
  constructor
  · rintro (⟨rfl, hx⟩ | ⟨rfl, hx⟩)
    · exact Or.inl (Prod.ext rfl (gf128EquivBitString.symm.injective hx))
    · right
      refine Prod.ext rfl ?_
      apply gf128EquivBitString.symm.injective
      change gf128EquivBitString.symm x₂ = gf128EquivBitString.symm (x₁ + gf128EquivBitString s)
      rw [map_add, AddEquiv.symm_apply_apply]
      exact hx
  · rintro (h | h)
    · rcases Prod.ext_iff.mp h with ⟨hb, hx⟩
      exact Or.inl ⟨hb, congrArg gf128EquivBitString.symm hx⟩
    · rcases Prod.ext_iff.mp h with ⟨hb, hx⟩
      right
      refine ⟨hb, ?_⟩
      have hx' := congrArg gf128EquivBitString.symm hx
      simpa [map_add] using hx'

/-! ### COPA Specification (`arXiv:2309.14368`, Section 2.1) -/

/-- The COPA secret offset $L = E_k(0)$ (`arXiv:2309.14368`, Table 1). -/
noncomputable def copaL (E : Equiv.Perm GF128) : GF128 := E 0

/-- For the shifted inverse permutation `invPerm c`, $L = c^{-1}$. -/
theorem copaL_invPerm (c : GF128) : copaL (invPerm c) = c⁻¹ := by
  simp [copaL]

/-- For the shifted inverse permutation `invPerm 1`, $L = 1$. -/
theorem copaL_invPerm_one : copaL (invPerm 1) = 1 := by
  simp [copaL]

/-- Sum of encrypted non-final associated-data blocks in COPA's PMAC1' phase:
$\bigoplus_{i=1}^{a-1} E_k(A[i] \oplus 2^{i-1} 3^3 L)$ (with 0-based index `idx`). -/
noncomputable def copaPMACPrefixSum (E : Equiv.Perm GF128) : ℕ → List GF128 → GF128
  | _, [] => 0
  | _, [_] => 0
  | idx, a :: b :: rest =>
    E (a + c2 ^ idx * c3 ^ 3 * copaL E) + copaPMACPrefixSum E (idx + 1) (b :: rest)

/-- COPA associated-data processing $V(A)$ (`arXiv:2309.14368`, Sections 2.1 and 3.3).
When `A = []` (no associated data), $V = 0$. When `A` is nonempty of length $a \ge 1$ with last
block padded iff `frac = true`,
$V = E_k(\bigoplus_{i=1}^{a-1} E_k(A[i] \oplus 2^{i-1} 3^3 L) \oplus A[a] \oplus 2^{a-1} 3^{4+p} L)$
where $p = 1$ if `frac` and $p = 0$ otherwise. -/
noncomputable def copaPMAC (E : Equiv.Perm GF128) (A : List GF128) (frac : Bool) : GF128 :=
  match A with
  | [] => 0
  | a :: rest =>
    let lastBlock := (a :: rest).getLast (List.cons_ne_nil _ _)
    let lastExp := if frac then 5 else 4
    E (copaPMACPrefixSum E 0 (a :: rest) + lastBlock + c2 ^ rest.length * c3 ^ lastExp * copaL E)

/-- COPA associated-data processing with a raw fractional last block `lastFrac`
($1 \le |\mathrm{lastFrac}| < 128$), applying $10^*$ padding via `pad10StarBlock`. -/
noncomputable def copaPMACFrac (E : Equiv.Perm GF128) (prefixBlocks : List GF128)
    (lastFrac : List Bool) : GF128 :=
  copaPMAC E (prefixBlocks ++ [pad10StarBlock lastFrac]) true

/-- Message-block encryption sum $\bigoplus_{i=1}^{d} E_k(M[i] \oplus 2^{i-1} 3 L)$ starting at
0-based index `idx`. -/
noncomputable def copaMsgSum (E : Equiv.Perm GF128) : ℕ → List GF128 → GF128
  | _, [] => 0
  | idx, m :: rest => E (m + c2 ^ idx * c3 * copaL E) + copaMsgSum E (idx + 1) rest

/-- Empty-message evaluation of `copaMsgSum`. -/
@[simp] theorem copaMsgSum_nil (E : Equiv.Perm GF128) (idx : ℕ) :
    copaMsgSum E idx [] = 0 := by rfl

/-- Step evaluation of `copaMsgSum` on a cons cell. -/
@[simp] theorem copaMsgSum_cons (E : Equiv.Perm GF128) (idx : ℕ) (m : GF128) (rest : List GF128) :
    copaMsgSum E idx (m :: rest) =
      E (m + c2 ^ idx * c3 * copaL E) + copaMsgSum E (idx + 1) rest := by rfl

/-- COPA internal state $S = V \oplus L \oplus \bigoplus_{i=1}^{d} E_k(M[i] \oplus 2^{i-1} 3 L)$
(`arXiv:2309.14368`, Eqs. 1, 5, Section 3.3). -/
noncomputable def copaState (E : Equiv.Perm GF128) (V : GF128) (M : List GF128) : GF128 :=
  V + copaL E + copaMsgSum E 0 M

/-- Single-block expansion of `copaState`. -/
theorem copaState_singleton (E : Equiv.Perm GF128) (V m : GF128) :
    copaState E V [m] = V + copaL E + E (m + c3 * copaL E) := by
  unfold copaState
  simp

/-- Two-block expansion of `copaState`. -/
theorem copaState_pair (E : Equiv.Perm GF128) (V m₁ m₂ : GF128) :
    copaState E V [m₁, m₂] =
      V + copaL E + (E (m₁ + c3 * copaL E) + E (m₂ + c6 * copaL E)) := by
  unfold copaState
  simp [c2_mul_c3]

/-- Congruence bridge for `copaState` when an alternate message sum equals `copaMsgSum`. -/
theorem copaState_of_msgSum_eq {E : Equiv.Perm GF128} {V : GF128} {M : List GF128} {s : GF128}
    (h : s = copaMsgSum E 0 M) : V + copaL E + s = copaState E V M := by
  unfold copaState
  rw [h]

/-- Message checksum $\Sigma = M[1] \oplus \cdots \oplus M[d]$. -/
noncomputable def copaChecksum : List GF128 → GF128
  | [] => 0
  | m :: rest => m + copaChecksum rest

/-- Empty-message checksum is $0$. -/
@[simp] theorem copaChecksum_nil : copaChecksum [] = 0 := by rfl

/-- Step evaluation of `copaChecksum` on a cons cell. -/
@[simp] theorem copaChecksum_cons (m : GF128) (rest : List GF128) :
    copaChecksum (m :: rest) = m + copaChecksum rest := by rfl

/-- COPA ciphertext blocks $C[1], \dots, C[d]$ generated from running chain states $V_i$. -/
noncomputable def copaCiphertextAux (E : Equiv.Perm GF128) : ℕ → GF128 → List GF128 → List GF128
  | _, _, [] => []
  | idx, st, m :: rest =>
    let st' := st + E (m + c2 ^ idx * c3 * copaL E)
    (E st' + c2 ^ idx * c2 * copaL E) :: copaCiphertextAux E (idx + 1) st' rest

/-- COPA ciphertext blocks $C = (C[1], \dots, C[d])$ given AD digest $V$ and message $M$. -/
noncomputable def copaCiphertext (E : Equiv.Perm GF128) (V : GF128) (M : List GF128) : List GF128 :=
  copaCiphertextAux E 0 (V + copaL E) M

/-- COPA authentication tag
$T = E_k(E_k(\Sigma \oplus 2^{d-1} 3^2 L) \oplus S) \oplus 2^{d-1} 7 L$ for $d = |M| \ge 1$
(`arXiv:2309.14368`, Sections 3.2 and 3.3). -/
noncomputable def copaTag (E : Equiv.Perm GF128) (V : GF128) (M : List GF128) : GF128 :=
  let d := M.length
  E (E (copaChecksum M + c2 ^ (d - 1) * c3 ^ 2 * copaL E) + copaState E V M) +
    c2 ^ (d - 1) * c7 * copaL E

/-- Swap invariance of the first two message blocks in `copaMsgSum`: replacing
$(M[1], M[2])$ by $(M[2] \oplus 5L, M[1] \oplus 5L)$ preserves `copaMsgSum`. -/
theorem copaMsgSum_swap_five (E : Equiv.Perm GF128) (m₁ m₂ : GF128) (rest : List GF128) :
    copaMsgSum E 0 ((m₂ + c5 * copaL E) :: (m₁ + c5 * copaL E) :: rest) =
      copaMsgSum E 0 (m₁ :: m₂ :: rest) := by
  simp only [copaMsgSum, Nat.zero_add, pow_zero, one_mul, pow_one]
  have h1 : m₂ + c5 * copaL E + c3 * copaL E = m₂ + c2 * c3 * copaL E := by
    rw [c2_mul_c3, add_assoc, ← add_mul, c5_add_c3]
  have h2 : m₁ + c5 * copaL E + c2 * c3 * copaL E = m₁ + c3 * copaL E := by
    rw [c2_mul_c3, add_assoc, ← add_mul, c5_add_c6]
  rw [h1, h2]
  ring

/-- Swap invariance of `copaChecksum`: replacing $(M[1], M[2])$ by
$(M[2] \oplus 5L, M[1] \oplus 5L)$ preserves $\Sigma$. -/
theorem copaChecksum_swap_five (E : Equiv.Perm GF128) (m₁ m₂ : GF128) (rest : List GF128) :
    copaChecksum ((m₂ + c5 * copaL E) :: (m₁ + c5 * copaL E) :: rest) =
      copaChecksum (m₁ :: m₂ :: rest) := by
  simp only [copaChecksum]
  calc
    m₂ + c5 * copaL E + (m₁ + c5 * copaL E + copaChecksum rest)
        = m₁ + (m₂ + copaChecksum rest) + (c5 * copaL E + c5 * copaL E) := by ring
    _ = m₁ + (m₂ + copaChecksum rest) := by rw [gf128_add_self, add_zero]

/-- Swap invariance of `copaState` for any AD digest `V` and any $d \ge 2$ message blocks. -/
theorem copaState_swap_five (E : Equiv.Perm GF128) (V m₁ m₂ : GF128) (rest : List GF128) :
    copaState E V ((m₂ + c5 * copaL E) :: (m₁ + c5 * copaL E) :: rest) =
      copaState E V (m₁ :: m₂ :: rest) := by
  unfold copaState
  rw [copaMsgSum_swap_five]

/-- Swap invariance of `copaTag` for any AD digest `V` and any $d \ge 2$ message blocks. -/
theorem copaTag_swap_five (E : Equiv.Perm GF128) (V m₁ m₂ : GF128) (rest : List GF128) :
    copaTag E V ((m₂ + c5 * copaL E) :: (m₁ + c5 * copaL E) :: rest) =
      copaTag E V (m₁ :: m₂ :: rest) := by
  unfold copaTag
  simp only [List.length_cons]
  rw [copaChecksum_swap_five, copaState_swap_five]

/-- Swap invariance of `copaPMAC` for any $a \ge 3$ associated-data blocks (full or fractional):
replacing $(A[1], A[2])$ by $(A[2] \oplus 17L, A[1] \oplus 17L)$ preserves $V(A)$. -/
theorem copaPMAC_swap_seventeen (E : Equiv.Perm GF128) (a₁ a₂ a₃ : GF128) (rest : List GF128)
    (frac : Bool) :
    copaPMAC E ((a₂ + c17 * copaL E) :: (a₁ + c17 * copaL E) :: a₃ :: rest) frac =
      copaPMAC E (a₁ :: a₂ :: a₃ :: rest) frac := by
  unfold copaPMAC
  simp only [List.length_cons, List.getLast_cons (List.cons_ne_nil _ _)]
  simp only [copaPMACPrefixSum, Nat.zero_add, pow_zero, one_mul, pow_one]
  have h1 : a₂ + c17 * copaL E + c3 ^ 3 * copaL E = a₂ + c2 * c3 ^ 3 * copaL E := by
    rw [c2_mul_c3_cube, c3_cube, add_assoc, ← add_mul, c17_add_c15]
  have h2 : a₁ + c17 * copaL E + c2 * c3 ^ 3 * copaL E = a₁ + c3 ^ 3 * copaL E := by
    rw [c2_mul_c3_cube, c3_cube, add_assoc, ← add_mul, c17_add_c30]
  rw [h1, h2]
  congr 1
  ring

/-! ### Section 3.2, Case 1: COPA without Associated Data ($d = 1$, Eqs. 1–3) -/

/-- The Section 3.2 Case 1 Simon oracle $f(x) = \mathrm{Tag\_COPA}(x)$ (`arXiv:2309.14368`, Eq. 3).
-/
noncomputable def copaNoADOneOracle (E : Equiv.Perm GF128) (x : GF128) : GF128 :=
  copaTag E 0 [x]

/-- Explicit expansion of `copaNoADOneOracle` matching Eq. (2) and Eq. (3) (`arXiv:2309.14368`,
lines 302 and 310). -/
theorem copaNoADOneOracle_eq (E : Equiv.Perm GF128) (x : GF128) :
    copaNoADOneOracle E x =
      E (E (x + c5 * copaL E) + E (x + c3 * copaL E) + copaL E) + c7 * copaL E := by
  simp only [copaNoADOneOracle, copaTag, copaChecksum, copaState, copaMsgSum,
    List.length_singleton, Nat.sub_self, pow_zero, one_mul, add_zero, zero_add, c3_sq]
  congr 1; congr 1; ring

/-- Periodicity of `copaNoADOneOracle` with period $s = 6L$ (`arXiv:2309.14368`, Section 3.2,
Case 1, lines 314–324). -/
theorem copaNoADOneOracle_periodic (E : Equiv.Perm GF128) (x : GF128) :
    copaNoADOneOracle E (x + c6 * copaL E) = copaNoADOneOracle E x := by
  rw [copaNoADOneOracle_eq, copaNoADOneOracle_eq]
  have h1 : x + c6 * copaL E + c5 * copaL E = x + c3 * copaL E := by
    rw [add_assoc, ← add_mul, c6_add_c5]
  have h2 : x + c6 * copaL E + c3 * copaL E = x + c5 * copaL E := by
    rw [add_assoc, ← add_mul, c6_add_c3]
  rw [h1, h2]
  congr 1; congr 1; ring

/-- Tag forgery for COPA without associated data ($d = 1$): $M[1]$ and $M[1] \oplus 6L$ share the
exact same tag, and are distinct whenever $L \neq 0$ (`arXiv:2309.14368`, line 336). -/
theorem copaTag_noAD_one_forgery (E : Equiv.Perm GF128) (m₁ : GF128) :
    copaTag E 0 [m₁ + c6 * copaL E] = copaTag E 0 [m₁] ∧
      (copaL E ≠ 0 → ([m₁ + c6 * copaL E] : List GF128) ≠ [m₁]) := by
  refine ⟨copaNoADOneOracle_periodic E m₁, fun hL heq => ?_⟩
  have hm := List.cons.inj heq |>.1
  have h0 : c6 * copaL E = 0 := by
    have h1 := congrArg (m₁ + ·) hm
    simpa [gf128_add_cancel_left] using h1
  exact mul_ne_zero c6_ne_zero hL h0

/-- **End-to-end quantum forgery attack on COPA without AD ($d = 1$)** (`arXiv:2309.14368`,
Section 3.2, Case 1): `m` rounds of `Cslib.Quantum.simonAlg` on `copaNoADOneOracle E` recover the
period $s = 6L$ with probability at least $1 - (2^{128} - 2) ((1 + p_0) / 2)^m$, and any single
block $m_1$ is forged by $m_1 \oplus s$. -/
theorem copa_noAD_one_quantum_attack {m N : ℕ} (E_idx : Fin N ≃ (Fin 128 → Bool) × Fin 128)
    (i₀ : Fin N) (E : Equiv.Perm GF128) {p₀ : ℝ}
    (hL : copaL E ≠ 0)
    (hcoll : ∀ t : GF128, t ≠ 0 → t ≠ c6 * copaL E →
      (#{x : GF128 | copaNoADOneOracle E x = copaNoADOneOracle E (x + t)} : ℝ) / 2 ^ 128 ≤ p₀) :
    1 - (2 ^ 128 - 2) * ((1 + p₀) / 2) ^ m ≤
      measureProb (run (simonAlg m E_idx i₀) (simonInit i₀)
          (simonInput E_idx (toBitOracle (copaNoADOneOracle E))) (m * 128))
        (simonFound m (gf128EquivBitString (c6 * copaL E))) ∧
    ∀ m₁ : GF128, copaTag E 0 [m₁ + c6 * copaL E] = copaTag E 0 [m₁] ∧
      ([m₁ + c6 * copaL E] : List GF128) ≠ [m₁] := by
  have hs0 : gf128EquivBitString (c6 * copaL E) ≠ 0 := by
    intro h
    exact mul_ne_zero c6_ne_zero hL (gf128EquivBitString.injective (by simpa using h))
  refine ⟨le_measureProb_simonFound_of_collisionBound E_idx i₀ hs0
    (toBitOracle_periodic (copaNoADOneOracle_periodic E))
    (collisionProb_toBitOracle_le hcoll),
    fun m₁ => ⟨(copaTag_noAD_one_forgery E m₁).1, (copaTag_noAD_one_forgery E m₁).2 hL⟩⟩

/-! ### Section 3.2, Case 2: COPA without Associated Data ($d \ge 2$, Eqs. 4–6) -/

/-- The Section 3.2 Case 2 Simon oracle $f(x) = \mathrm{Tag\_COPA}(x \| x \oplus \sigma)$
(`arXiv:2309.14368`, Eq. 6). -/
noncomputable def copaNoADTwoOracle (E : Equiv.Perm GF128) (σ x : GF128) : GF128 :=
  copaTag E 0 [x, x + σ]

/-- Explicit expansion of `copaNoADTwoOracle` matching Eq. (6) (`arXiv:2309.14368`, line 365). -/
theorem copaNoADTwoOracle_eq (E : Equiv.Perm GF128) (σ x : GF128) :
    copaNoADTwoOracle E σ x =
      E (E (σ + c10 * copaL E) + E (x + σ + c6 * copaL E) + E (x + c3 * copaL E) + copaL E) +
        c14 * copaL E := by
  simp only [copaNoADTwoOracle, copaTag, copaChecksum, copaState, copaMsgSum,
    List.length_cons, List.length_nil, Nat.add_sub_cancel, pow_zero, pow_one,
    one_mul, add_zero, zero_add, c2_mul_c3, c2_mul_c3_sq, c2_mul_c7]
  have hsum : x + (x + σ) = σ := gf128_add_cancel_left x σ
  rw [hsum]
  congr 1; congr 1; ring

/-- Periodicity of `copaNoADTwoOracle` with period $s = \sigma \oplus 5L$ (`arXiv:2309.14368`,
Section 3.2, Case 2, lines 368–379). -/
theorem copaNoADTwoOracle_periodic (E : Equiv.Perm GF128) (σ x : GF128) :
    copaNoADTwoOracle E σ (x + (σ + c5 * copaL E)) = copaNoADTwoOracle E σ x := by
  rw [copaNoADTwoOracle_eq, copaNoADTwoOracle_eq]
  have h1 : x + (σ + c5 * copaL E) + σ + c6 * copaL E = x + c3 * copaL E := by
    calc
      x + (σ + c5 * copaL E) + σ + c6 * copaL E
          = x + (σ + σ) + (c5 + c6) * copaL E := by ring
      _ = x + c3 * copaL E := by rw [gf128_add_self, add_zero, c5_add_c6]
  have h2 : x + (σ + c5 * copaL E) + c3 * copaL E = x + σ + c6 * copaL E := by
    calc
      x + (σ + c5 * copaL E) + c3 * copaL E
          = x + σ + (c5 + c3) * copaL E := by ring
      _ = x + σ + c6 * copaL E := by rw [c5_add_c3]
  rw [h1, h2]
  congr 1; congr 1; ring

/-- Tag forgery for COPA without associated data ($d \ge 2$): $M = M[1]\|M[2]\|\cdots\|M[d]$ and
$M' = (M[2] \oplus 5L)\|(M[1] \oplus 5L)\|M[3]\|\cdots\|M[d]$ share the same state $S$, tag $T$, and
suffix ciphertext blocks $C[2..d]$, and $M' \neq M \iff M[1] \oplus M[2] \neq 5L$
(`arXiv:2309.14368`, line 380). -/
theorem copaTag_noAD_ge_two_forgery (E : Equiv.Perm GF128) (m₁ m₂ : GF128) (rest : List GF128) :
    copaState E 0 ((m₂ + c5 * copaL E) :: (m₁ + c5 * copaL E) :: rest) =
      copaState E 0 (m₁ :: m₂ :: rest) ∧
    copaTag E 0 ((m₂ + c5 * copaL E) :: (m₁ + c5 * copaL E) :: rest) =
      copaTag E 0 (m₁ :: m₂ :: rest) ∧
    (((m₂ + c5 * copaL E) :: (m₁ + c5 * copaL E) :: rest) ≠ m₁ :: m₂ :: rest ↔
      m₁ + m₂ ≠ c5 * copaL E) := by
  refine ⟨copaState_swap_five E 0 m₁ m₂ rest, copaTag_swap_five E 0 m₁ m₂ rest, ?_⟩
  constructor
  · intro hne heq
    apply hne
    have h1 : m₂ + c5 * copaL E = m₁ := by
      rw [← heq, add_comm m₁ m₂, gf128_add_cancel_left]
    have h2 : m₁ + c5 * copaL E = m₂ := by
      rw [← heq, gf128_add_cancel_left]
    rw [h1, h2]
  · intro hne heq
    have hm1 : m₂ + c5 * copaL E = m₁ := (List.cons.inj heq).1
    apply hne
    have h1 := congrArg (· + m₂) hm1
    rw [add_comm m₁ m₂]
    calc m₂ + m₁ = m₂ + (m₂ + c5 * copaL E) := by rw [← hm1]
      _ = c5 * copaL E := gf128_add_cancel_left m₂ _

/-- **End-to-end quantum forgery attack on COPA without AD ($d \ge 2$)** (`arXiv:2309.14368`,
Section 3.2, Case 2): recovering $s = \sigma \oplus 5L$ via `Cslib.Quantum.simonAlg` yields
$5L = s \oplus \sigma$ and forges any $d \ge 2$ message $M$ with $M[1] \oplus M[2] \neq 5L$. -/
theorem copa_noAD_ge_two_quantum_attack {m N : ℕ} (E_idx : Fin N ≃ (Fin 128 → Bool) × Fin 128)
    (i₀ : Fin N) (E : Equiv.Perm GF128) (σ : GF128) {p₀ : ℝ}
    (hσ : σ ≠ c5 * copaL E)
    (hcoll : ∀ t : GF128, t ≠ 0 → t ≠ σ + c5 * copaL E →
      (#{x : GF128 | copaNoADTwoOracle E σ x = copaNoADTwoOracle E σ (x + t)} : ℝ) / 2 ^ 128 ≤ p₀) :
    1 - (2 ^ 128 - 2) * ((1 + p₀) / 2) ^ m ≤
      measureProb (run (simonAlg m E_idx i₀) (simonInit i₀)
          (simonInput E_idx (toBitOracle (copaNoADTwoOracle E σ))) (m * 128))
        (simonFound m (gf128EquivBitString (σ + c5 * copaL E))) ∧
    (σ + c5 * copaL E) + σ = c5 * copaL E ∧
    ∀ (m₁ m₂ : GF128) (rest : List GF128), m₁ + m₂ ≠ c5 * copaL E →
      copaTag E 0 ((m₂ + c5 * copaL E) :: (m₁ + c5 * copaL E) :: rest) =
        copaTag E 0 (m₁ :: m₂ :: rest) ∧
      ((m₂ + c5 * copaL E) :: (m₁ + c5 * copaL E) :: rest) ≠ m₁ :: m₂ :: rest := by
  have hs_gf : σ + c5 * copaL E ≠ 0 := by
    intro h
    apply hσ
    have h1 := congrArg (σ + ·) h
    simpa [gf128_add_cancel_left] using h1.symm
  have hs0 : gf128EquivBitString (σ + c5 * copaL E) ≠ 0 := by
    intro h
    exact hs_gf (gf128EquivBitString.injective (by simpa using h))
  refine ⟨le_measureProb_simonFound_of_collisionBound E_idx i₀ hs0
    (toBitOracle_periodic (copaNoADTwoOracle_periodic E σ))
    (collisionProb_toBitOracle_le hcoll),
    by rw [add_comm (σ + _), gf128_add_cancel_left],
    fun m₁ m₂ rest hne => ⟨(copaTag_noAD_ge_two_forgery E m₁ m₂ rest).2.1,
      (copaTag_noAD_ge_two_forgery E m₁ m₂ rest).2.2.mpr hne⟩⟩

/-! ### Section 3.3, Case 1: COPA with Full Associated Data ($a = d = 2$, Eqs. 7–9) -/

/-- The Section 3.3 Case 1 Simon oracle $f(b, x) = \mathrm{Tag\_COPA}(\alpha_b \| x, m \| m)$
(`arXiv:2309.14368`, Eq. 9). -/
noncomputable def copaADTwoFullOracle (E : Equiv.Perm GF128) (α₀ α₁ m : GF128)
    (p : Bool × GF128) : GF128 :=
  copaTag E (copaPMAC E [if p.1 then α₁ else α₀, p.2] false) [m, m]

/-- The AD-shift value $\delta = E_k(\alpha_0 \oplus 15L) \oplus E_k(\alpha_1 \oplus 15L)$
(`arXiv:2309.14368`, Section 3.3, Cases 1 and 2). -/
noncomputable def copaADTwoShift (E : Equiv.Perm GF128) (α₀ α₁ : GF128) : GF128 :=
  E (α₀ + c15 * copaL E) + E (α₁ + c15 * copaL E)

/-- Explicit expansion of `copaADTwoFullOracle` matching Eq. (9) (`arXiv:2309.14368`, line 415). -/
theorem copaADTwoFullOracle_eq (E : Equiv.Perm GF128) (α₀ α₁ m : GF128) (b : Bool) (x : GF128) :
    copaADTwoFullOracle E α₀ α₁ m (b, x) =
      E (E (E ((if b then α₁ else α₀) + c15 * copaL E) + x + c2 * c3 ^ 4 * copaL E) +
        (E (c10 * copaL E) + E (m + c6 * copaL E) + E (m + c3 * copaL E)) + copaL E) +
        c14 * copaL E := by
  simp only [copaADTwoFullOracle, copaTag, copaPMAC, copaPMACPrefixSum, copaChecksum, copaState,
    copaMsgSum, List.length_cons, List.length_nil, List.getLast_cons (List.cons_ne_nil _ _),
    List.getLast_singleton, Nat.add_sub_cancel, pow_zero, pow_one, one_mul, add_zero,
    zero_add, Bool.false_eq_true, ↓reduceIte, c3_cube, c2_mul_c3, c2_mul_c3_sq, c2_mul_c7,
    gf128_add_self]
  congr 1; congr 1; ring

/-- **Unconditional exact Simon promise for Section 3.3 Case 1** (`arXiv:2309.14368`, line 420):
for EVERY block-cipher permutation `E`, `copaADTwoFullOracle` has zero extra collisions and exact
hidden period `(true, copaADTwoShift E α₀ α₁)`. -/
theorem copaADTwoFullOracle_simonPromise (E : Equiv.Perm GF128) (α₀ α₁ m : GF128)
    (b₁ b₂ : Bool) (x₁ x₂ : GF128) :
    copaADTwoFullOracle E α₀ α₁ m (b₁, x₁) = copaADTwoFullOracle E α₀ α₁ m (b₂, x₂) ↔
      (b₂ = b₁ ∧ x₂ = x₁) ∨ (b₂ = b₁ + true ∧ x₂ = x₁ + copaADTwoShift E α₀ α₁) := by
  rw [copaADTwoFullOracle_eq, copaADTwoFullOracle_eq]
  have hcancel : ∀ u v k : GF128, u + k = v + k ↔ u = v := fun u v k =>
    ⟨fun h => by simpa [gf128_add_cancel_right] using congrArg (· + k) h, fun h => by rw [h]⟩
  rw [hcancel, E.injective.eq_iff, hcancel, hcancel, E.injective.eq_iff, hcancel]
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, copaADTwoShift]
  · constructor
    · intro h
      left
      refine ⟨trivial, ?_⟩
      have h1 := congrArg (E (α₀ + c15 * copaL E) + ·) h
      simpa [gf128_add_cancel_left] using h1.symm
    · rintro (⟨_, rfl⟩ | ⟨h, _⟩)
      · rfl
      · cases h
  · constructor
    · intro h
      right
      refine ⟨rfl, ?_⟩
      have h1 := congrArg (E (α₁ + c15 * copaL E) + ·) h
      have h2 : x₂ = E (α₁ + c15 * copaL E) + (E (α₀ + c15 * copaL E) + x₁) := by
        simpa [gf128_add_cancel_left] using h1.symm
      rw [h2]; ring
    · rintro (⟨h, _⟩ | ⟨_, rfl⟩)
      · cases h
      · calc E (α₀ + c15 * copaL E) + x₁
            = E (α₁ + c15 * copaL E) + E (α₁ + c15 * copaL E) +
                (E (α₀ + c15 * copaL E) + x₁) := by rw [gf128_add_self, zero_add]
          _ = E (α₁ + c15 * copaL E) +
                (x₁ + (E (α₀ + c15 * copaL E) + E (α₁ + c15 * copaL E))) := by ring
  · constructor
    · intro h
      right
      refine ⟨rfl, ?_⟩
      have h1 := congrArg (E (α₀ + c15 * copaL E) + ·) h
      have h2 : x₂ = E (α₀ + c15 * copaL E) + (E (α₁ + c15 * copaL E) + x₁) := by
        simpa [gf128_add_cancel_left] using h1.symm
      rw [h2]; ring
    · rintro (⟨h, _⟩ | ⟨_, rfl⟩)
      · cases h
      · calc E (α₁ + c15 * copaL E) + x₁
            = E (α₀ + c15 * copaL E) + E (α₀ + c15 * copaL E) +
                (E (α₁ + c15 * copaL E) + x₁) := by rw [gf128_add_self, zero_add]
          _ = E (α₀ + c15 * copaL E) +
                (x₁ + (E (α₀ + c15 * copaL E) + E (α₁ + c15 * copaL E))) := by ring
  · constructor
    · intro h
      left
      refine ⟨trivial, ?_⟩
      have h1 := congrArg (E (α₁ + c15 * copaL E) + ·) h
      simpa [gf128_add_cancel_left] using h1.symm
    · rintro (⟨_, rfl⟩ | ⟨h, _⟩)
      · rfl
      · cases h

/-- Combined AD and message tag forgery for COPA with full AD ($a = d = 2$) (`arXiv:2309.14368`,
Section 3.3, Case 1, line 440). -/
theorem copaTag_ad_two_full_forgery (E : Equiv.Perm GF128) (α₀ α₁ a₂ m₁ m₂ : GF128) :
    copaPMAC E [α₁, a₂ + copaADTwoShift E α₀ α₁] false = copaPMAC E [α₀, a₂] false ∧
    copaTag E (copaPMAC E [α₁, a₂ + copaADTwoShift E α₀ α₁] false)
        [m₂ + c5 * copaL E, m₁ + c5 * copaL E] =
      copaTag E (copaPMAC E [α₀, a₂] false) [m₁, m₂] := by
  have hV : copaPMAC E [α₁, a₂ + copaADTwoShift E α₀ α₁] false = copaPMAC E [α₀, a₂] false := by
    simp only [copaPMAC, copaPMACPrefixSum, copaADTwoShift, List.length_cons, List.length_nil,
      List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, Nat.zero_add, pow_zero,
      pow_one, one_mul, add_zero, Bool.false_eq_true, ↓reduceIte, c3_cube]
    congr 1
    calc
      E (α₁ + c15 * copaL E) + (a₂ + (E (α₀ + c15 * copaL E) + E (α₁ + c15 * copaL E))) +
          c2 * c3 ^ 4 * copaL E
          = (E (α₁ + c15 * copaL E) + E (α₁ + c15 * copaL E)) +
              E (α₀ + c15 * copaL E) + a₂ + c2 * c3 ^ 4 * copaL E := by ring
      _ = E (α₀ + c15 * copaL E) + a₂ + c2 * c3 ^ 4 * copaL E := by
            rw [gf128_add_self, zero_add]
  exact ⟨hV, by rw [hV]; exact copaTag_swap_five E _ m₁ m₂ []⟩

/-- **Unconditional end-to-end quantum forgery attack on COPA with full AD ($a = d = 2$)**
(`arXiv:2309.14368`, Section 3.3, Case 1): requires NO extra collision bound on `E`. -/
theorem copa_ad_two_full_quantum_attack {m_rounds N : ℕ}
    (E_idx : Fin N ≃ (Fin 129 → Bool) × Fin 129) (i₀ : Fin N)
    (E : Equiv.Perm GF128) (α₀ α₁ m : GF128) :
    1 - (2 ^ 129 - 1) / 2 ^ m_rounds ≤
      measureProb (run (simonAlg m_rounds E_idx i₀) (simonInit i₀)
          (simonInput E_idx (embedBoolProd (toBoolBitOracle (copaADTwoFullOracle E α₀ α₁ m))))
          (m_rounds * 129))
        (simonFound m_rounds
          (boolProdEquivBitString 128 (true, gf128EquivBitString (copaADTwoShift E α₀ α₁)))) ∧
    ∀ a₂ m₁ m₂ : GF128,
      copaTag E (copaPMAC E [α₁, a₂ + copaADTwoShift E α₀ α₁] false)
          [m₂ + c5 * copaL E, m₁ + c5 * copaL E] =
        copaTag E (copaPMAC E [α₀, a₂] false) [m₁, m₂] :=
  ⟨le_measureProb_simonFound_boolProd E_idx i₀
      (toBoolBitOracle_simonPromise (copaADTwoFullOracle_simonPromise E α₀ α₁ m)),
    fun a₂ m₁ m₂ => (copaTag_ad_two_full_forgery E α₀ α₁ a₂ m₁ m₂).2⟩

/-! ### Section 3.3, Case 2: COPA with Fractional Associated Data ($a = d = 2$, Eqs. 10–11) -/

/-- The Section 3.3 Case 2 Simon oracle $f(b, x) = \mathrm{Tag\_COPA}(\alpha_b \| x, m \| m)$ with
fractional-AD mask $2 \cdot 3^5 L$ (`arXiv:2309.14368`, Eq. 11). -/
noncomputable def copaADTwoFracOracle (E : Equiv.Perm GF128) (α₀ α₁ m : GF128)
    (p : Bool × GF128) : GF128 :=
  copaTag E (copaPMAC E [if p.1 then α₁ else α₀, p.2] true) [m, m]

/-- Explicit expansion of `copaADTwoFracOracle` matching Eq. (11) (`arXiv:2309.14368`, line 453).
-/
theorem copaADTwoFracOracle_eq (E : Equiv.Perm GF128) (α₀ α₁ m : GF128) (b : Bool) (x : GF128) :
    copaADTwoFracOracle E α₀ α₁ m (b, x) =
      E (E (E ((if b then α₁ else α₀) + c15 * copaL E) + x + c2 * c3 ^ 5 * copaL E) +
        (E (c10 * copaL E) + E (m + c6 * copaL E) + E (m + c3 * copaL E)) + copaL E) +
        c14 * copaL E := by
  simp only [copaADTwoFracOracle, copaTag, copaPMAC, copaPMACPrefixSum, copaChecksum, copaState,
    copaMsgSum, List.length_cons, List.length_nil, List.getLast_cons (List.cons_ne_nil _ _),
    List.getLast_singleton, Nat.add_sub_cancel, pow_zero, pow_one, one_mul, add_zero,
    zero_add, ↓reduceIte, c3_cube, c2_mul_c3, c2_mul_c3_sq, c2_mul_c7, gf128_add_self]
  congr 1; congr 1; ring

/-- **Unconditional exact Simon promise for Section 3.3 Case 2** (`arXiv:2309.14368`, line 456):
same hidden period `(true, copaADTwoShift E α₀ α₁)` with zero extra collisions. -/
theorem copaADTwoFracOracle_simonPromise (E : Equiv.Perm GF128) (α₀ α₁ m : GF128)
    (b₁ b₂ : Bool) (x₁ x₂ : GF128) :
    copaADTwoFracOracle E α₀ α₁ m (b₁, x₁) = copaADTwoFracOracle E α₀ α₁ m (b₂, x₂) ↔
      (b₂ = b₁ ∧ x₂ = x₁) ∨ (b₂ = b₁ + true ∧ x₂ = x₁ + copaADTwoShift E α₀ α₁) := by
  rw [copaADTwoFracOracle_eq, copaADTwoFracOracle_eq]
  have hcancel : ∀ u v k : GF128, u + k = v + k ↔ u = v := fun u v k =>
    ⟨fun h => by simpa [gf128_add_cancel_right] using congrArg (· + k) h, fun h => by rw [h]⟩
  rw [hcancel, E.injective.eq_iff, hcancel, hcancel, E.injective.eq_iff, hcancel]
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, copaADTwoShift]
  · constructor
    · intro h
      left
      refine ⟨trivial, ?_⟩
      have h1 := congrArg (E (α₀ + c15 * copaL E) + ·) h
      simpa [gf128_add_cancel_left] using h1.symm
    · rintro (⟨_, rfl⟩ | ⟨h, _⟩)
      · rfl
      · cases h
  · constructor
    · intro h
      right
      refine ⟨rfl, ?_⟩
      have h1 := congrArg (E (α₁ + c15 * copaL E) + ·) h
      have h2 : x₂ = E (α₁ + c15 * copaL E) + (E (α₀ + c15 * copaL E) + x₁) := by
        simpa [gf128_add_cancel_left] using h1.symm
      rw [h2]; ring
    · rintro (⟨h, _⟩ | ⟨_, rfl⟩)
      · cases h
      · calc E (α₀ + c15 * copaL E) + x₁
            = E (α₁ + c15 * copaL E) + E (α₁ + c15 * copaL E) +
                (E (α₀ + c15 * copaL E) + x₁) := by rw [gf128_add_self, zero_add]
          _ = E (α₁ + c15 * copaL E) +
                (x₁ + (E (α₀ + c15 * copaL E) + E (α₁ + c15 * copaL E))) := by ring
  · constructor
    · intro h
      right
      refine ⟨rfl, ?_⟩
      have h1 := congrArg (E (α₀ + c15 * copaL E) + ·) h
      have h2 : x₂ = E (α₀ + c15 * copaL E) + (E (α₁ + c15 * copaL E) + x₁) := by
        simpa [gf128_add_cancel_left] using h1.symm
      rw [h2]; ring
    · rintro (⟨h, _⟩ | ⟨_, rfl⟩)
      · cases h
      · calc E (α₁ + c15 * copaL E) + x₁
            = E (α₀ + c15 * copaL E) + E (α₀ + c15 * copaL E) +
                (E (α₁ + c15 * copaL E) + x₁) := by rw [gf128_add_self, zero_add]
          _ = E (α₀ + c15 * copaL E) +
                (x₁ + (E (α₀ + c15 * copaL E) + E (α₁ + c15 * copaL E))) := by ring
  · constructor
    · intro h
      left
      refine ⟨trivial, ?_⟩
      have h1 := congrArg (E (α₁ + c15 * copaL E) + ·) h
      simpa [gf128_add_cancel_left] using h1.symm
    · rintro (⟨_, rfl⟩ | ⟨h, _⟩)
      · rfl
      · cases h

/-- Combined AD and message tag forgery for COPA with fractional AD ($a = d = 2$)
(`arXiv:2309.14368`, Section 3.3, Case 2, line 456). When the shifted padded block
`pad10StarBlock a₂ + δ` is validly unpaddable (`∉ {0, pad10StarBlock []}`), there exists a genuine
nonempty fractional block `a₂'` (`1 ≤ |a₂'| < 128`) realizing the forgery. -/
theorem copaTag_ad_two_frac_forgery (E : Equiv.Perm GF128) (α₀ α₁ m₁ m₂ : GF128)
    (a₂ : List Bool)
    (hne0 : pad10StarBlock a₂ + copaADTwoShift E α₀ α₁ ≠ 0)
    (hne1 : pad10StarBlock a₂ + copaADTwoShift E α₀ α₁ ≠ pad10StarBlock []) :
    ∃ a₂' : List Bool, 1 ≤ a₂'.length ∧ a₂'.length < 128 ∧
      unpad10StarBlock (pad10StarBlock a₂ + copaADTwoShift E α₀ α₁) = some a₂' ∧
      copaTag E (copaPMACFrac E [α₁] a₂') [m₂ + c5 * copaL E, m₁ + c5 * copaL E] =
        copaTag E (copaPMACFrac E [α₀] a₂) [m₁, m₂] := by
  obtain ⟨a₂', hpos, hlt, hunpad, hpad⟩ := exists_nonempty_unpad10StarBlock hne0 hne1
  refine ⟨a₂', hpos, hlt, hunpad, ?_⟩
  have hV : copaPMACFrac E [α₁] a₂' = copaPMACFrac E [α₀] a₂ := by
    simp only [copaPMACFrac, copaPMAC, copaPMACPrefixSum, List.singleton_append, List.length_cons,
      List.length_nil, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
      Nat.zero_add, pow_zero, pow_one, one_mul, add_zero, ↓reduceIte, c3_cube]
    rw [hpad]
    unfold copaADTwoShift
    congr 1
    calc
      E (α₁ + c15 * copaL E) +
          (pad10StarBlock a₂ + (E (α₀ + c15 * copaL E) + E (α₁ + c15 * copaL E))) +
          c2 * c3 ^ 5 * copaL E
          = (E (α₁ + c15 * copaL E) + E (α₁ + c15 * copaL E)) +
              E (α₀ + c15 * copaL E) + pad10StarBlock a₂ + c2 * c3 ^ 5 * copaL E := by ring
      _ = E (α₀ + c15 * copaL E) + pad10StarBlock a₂ + c2 * c3 ^ 5 * copaL E := by
            rw [gf128_add_self, zero_add]
  rw [hV]
  exact copaTag_swap_five E _ m₁ m₂ []

/-- **Unconditional end-to-end quantum forgery attack on COPA with fractional AD ($a = d = 2$)**
(`arXiv:2309.14368`, Section 3.3, Case 2). -/
theorem copa_ad_two_frac_quantum_attack {m_rounds N : ℕ}
    (E_idx : Fin N ≃ (Fin 129 → Bool) × Fin 129) (i₀ : Fin N)
    (E : Equiv.Perm GF128) (α₀ α₁ m : GF128) :
    1 - (2 ^ 129 - 1) / 2 ^ m_rounds ≤
      measureProb (run (simonAlg m_rounds E_idx i₀) (simonInit i₀)
          (simonInput E_idx (embedBoolProd (toBoolBitOracle (copaADTwoFracOracle E α₀ α₁ m))))
          (m_rounds * 129))
        (simonFound m_rounds
          (boolProdEquivBitString 128 (true, gf128EquivBitString (copaADTwoShift E α₀ α₁)))) :=
  le_measureProb_simonFound_boolProd E_idx i₀
    (toBoolBitOracle_simonPromise (copaADTwoFracOracle_simonPromise E α₀ α₁ m))

/-! ### Section 3.3, Case 3: COPA with Associated Data ($a, d > 2$, Eqs. 12–13) -/

/-- The Section 3.3 Case 3 Simon oracle
$f(x) = \mathrm{Tag\_COPA}(x \| x \oplus \sigma \| A[3], m \| m \| m)$
for full (`frac = false`) or fractional (`frac = true`) last AD block (`arXiv:2309.14368`, Eq. 13).
-/
noncomputable def copaADGeThreeOracle (E : Equiv.Perm GF128) (σ a₃ : GF128) (frac : Bool)
    (m x : GF128) : GF128 :=
  copaTag E (copaPMAC E [x, x + σ, a₃] frac) [m, m, m]

/-- Explicit expansion of `copaADGeThreeOracle` matching Eq. (13) (`arXiv:2309.14368`,
Section 3.3, Case 3). -/
theorem copaADGeThreeOracle_eq (E : Equiv.Perm GF128) (σ a₃ : GF128) (frac : Bool)
    (m x : GF128) :
    copaADGeThreeOracle E σ a₃ frac m x =
      E (E (E (x + c15 * copaL E) + E (x + σ + c30 * copaL E) + a₃ +
            c2 ^ 2 * c3 ^ (if frac then 5 else 4) * copaL E) +
          (E (copaChecksum [m, m, m] + c2 ^ 2 * c3 ^ 2 * copaL E) +
            copaL E + copaMsgSum E 0 [m, m, m])) +
        c2 ^ 2 * c7 * copaL E := by
  simp only [copaADGeThreeOracle, copaTag, copaState, copaPMAC, copaPMACPrefixSum,
    List.length_cons, List.length_nil, List.getLast_cons (List.cons_ne_nil _ _),
    List.getLast_singleton, Nat.zero_add, Nat.add_sub_cancel, pow_zero, pow_one, one_mul,
    add_zero]
  rw [c2_mul_c3_cube, c3_cube]
  congr 1; congr 1; ring

/-- Periodicity of `copaADGeThreeOracle` with period $s = \sigma \oplus 17L$ (`arXiv:2309.14368`,
Section 3.3, Case 3, line 482). -/
theorem copaADGeThreeOracle_periodic (E : Equiv.Perm GF128) (σ a₃ : GF128) (frac : Bool)
    (m x : GF128) :
    copaADGeThreeOracle E σ a₃ frac m (x + (σ + c17 * copaL E)) =
      copaADGeThreeOracle E σ a₃ frac m x := by
  unfold copaADGeThreeOracle
  have h1 : x + (σ + c17 * copaL E) = (x + σ) + c17 * copaL E := by ring
  have h2 : x + (σ + c17 * copaL E) + σ = x + c17 * copaL E := by
    calc x + (σ + c17 * copaL E) + σ = x + (σ + σ) + c17 * copaL E := by ring
      _ = x + c17 * copaL E := by rw [gf128_add_self, add_zero]
  rw [h2, h1]
  rw [copaPMAC_swap_seventeen E x (x + σ) a₃ [] frac]

/-- Combined AD and message tag forgery for COPA with $a, d > 2$ (`arXiv:2309.14368`, Section 3.3,
Case 3, line 482, with repaired message block swap $M[2] \oplus 5L \| M[1] \oplus 5L \| \cdots$).
-/
theorem copaTag_ad_ge_three_forgery (E : Equiv.Perm GF128) (a₁ a₂ a₃ : GF128)
    (restA : List GF128) (frac : Bool) (m₁ m₂ m₃ : GF128) (restM : List GF128) :
    copaTag E (copaPMAC E ((a₂ + c17 * copaL E) :: (a₁ + c17 * copaL E) :: a₃ :: restA) frac)
        ((m₂ + c5 * copaL E) :: (m₁ + c5 * copaL E) :: m₃ :: restM) =
      copaTag E (copaPMAC E (a₁ :: a₂ :: a₃ :: restA) frac) (m₁ :: m₂ :: m₃ :: restM) := by
  rw [copaPMAC_swap_seventeen, copaTag_swap_five]

/-- **Case-1 Source Note Counterexample (`arXiv:2309.14368`, Section 3.3, Case 3, `main.tex:482`)**:
The literal printed message $M[2] \oplus 5L \| M[2] \oplus 5L \| \cdots \| M[d]$ (repeating $M[2]$
instead of $M[1]$ in the second block) does NOT preserve the COPA tag in general, even on a
non-degenerate 128-bit permutation `E = invPerm 1` with `L = 1 ≠ 0` and full AD. -/
theorem copaTag_ad_ge_three_literal_typo_counterexample :
    let E := invPerm 1
    ∃ (a₁ a₂ a₃ m₁ m₂ m₃ : GF128),
      copaTag E (copaPMAC E [a₂ + c17 * copaL E, a₁ + c17 * copaL E, a₃] false)
          [m₂ + c5 * copaL E, m₂ + c5 * copaL E, m₃] ≠
        copaTag E (copaPMAC E [a₁, a₂, a₃] false) [m₁, m₂, m₃] := by
  have hL : copaL (invPerm 1) = 1 := by simp [copaL]
  refine ⟨0, 0, 0, c6, c3, 0, ?_⟩
  rw [copaPMAC_swap_seventeen]
  intro htag
  unfold copaTag at htag
  have hcancel : ∀ u v k : GF128, u + k = v + k → u = v := fun u v k h => by
    simpa [gf128_add_cancel_right] using congrArg (· + k) h
  have hinner := (invPerm 1).injective (hcancel _ _ _ htag)
  simp only [List.length_cons, List.length_nil, copaChecksum, copaState, copaMsgSum,
    Nat.zero_add, Nat.add_sub_cancel, pow_zero, pow_one, one_mul, add_zero, hL, mul_one,
    c2_mul_c3] at hinner
  have hcheck_lhs : c3 + c5 + (c3 + c5) = 0 := gf128_add_self _
  have hcheck_rhs : c6 + c3 = c5 := c6_add_c3
  have hm1 : c3 + c5 + c3 = c5 := by rw [add_comm c3 c5, gf128_add_cancel_right]
  have hm2 : c3 + c5 + c6 = 0 := by
    calc c3 + c5 + c6 = c3 + (c5 + c6) := by ring
      _ = c3 + c3 := by rw [c5_add_c6]
      _ = 0 := gf128_add_self _
  have hm4 : c3 + c6 = c5 := by rw [add_comm, c6_add_c3]
  have h' : invPerm 1 (c2 ^ 2 * c3 ^ 2) +
      (copaPMAC (invPerm 1) [0, 0, 0] false + 1 +
        (invPerm 1 c5 + (invPerm 1 0 + invPerm 1 (c2 ^ 2 * c3)))) =
      invPerm 1 (c5 + c2 ^ 2 * c3 ^ 2) +
      (copaPMAC (invPerm 1) [0, 0, 0] false + 1 +
        (invPerm 1 c5 + (invPerm 1 c5 + invPerm 1 (c2 ^ 2 * c3)))) := by
    simpa only [hcheck_lhs, hcheck_rhs, hm1, hm2, hm4, zero_add] using hinner
  set K := copaPMAC (invPerm 1) [0, 0, 0] false + 1 + invPerm 1 (c2 ^ 2 * c3)
  have hsimp : invPerm 1 (c2 ^ 2 * c3 ^ 2) + (invPerm 1 c5 + invPerm 1 0) =
      invPerm 1 (c5 + c2 ^ 2 * c3 ^ 2) := by
    have h1 := congrArg (· + K) h'
    have hL' : invPerm 1 (c2 ^ 2 * c3 ^ 2) +
        (copaPMAC (invPerm 1) [0, 0, 0] false + 1 +
          (invPerm 1 c5 + (invPerm 1 0 + invPerm 1 (c2 ^ 2 * c3)))) + K =
        invPerm 1 (c2 ^ 2 * c3 ^ 2) + (invPerm 1 c5 + invPerm 1 0) := by
      calc _ = invPerm 1 (c2 ^ 2 * c3 ^ 2) + (invPerm 1 c5 + invPerm 1 0) + (K + K) := by
            simp only [K]; ring
        _ = _ := by rw [gf128_add_self, add_zero]
    have hR' : invPerm 1 (c5 + c2 ^ 2 * c3 ^ 2) +
        (copaPMAC (invPerm 1) [0, 0, 0] false + 1 +
          (invPerm 1 c5 + (invPerm 1 c5 + invPerm 1 (c2 ^ 2 * c3)))) + K =
        invPerm 1 (c5 + c2 ^ 2 * c3 ^ 2) := by
      calc _ = invPerm 1 (c5 + c2 ^ 2 * c3 ^ 2) + (invPerm 1 c5 + invPerm 1 c5) + (K + K) := by
            simp only [K]; ring
        _ = _ := by rw [gf128_add_self, gf128_add_self, add_zero, add_zero]
    rw [hL', hR'] at h1
    exact h1
  have h2 : (2 : GF128) = 0 := CharTwo.two_eq_zero
  have hX : gf128X ≠ 0 := by rw [← c2_eq_gf128X]; exact c2_ne_zero
  have h20 : c2 ^ 2 * c3 ^ 2 + 1 = gf128X ^ 4 + gf128X ^ 2 + 1 := by
    rw [c3_sq, c2_eq_gf128X, c5_eq_gf128X_sq_add_one]; ring
  have h21 : c5 + c2 ^ 2 * c3 ^ 2 + 1 = gf128X ^ 4 := by
    rw [c3_sq, c2_eq_gf128X, c5_eq_gf128X_sq_add_one]
    calc (gf128X ^ 2 + 1) + gf128X ^ 2 * (gf128X ^ 2 + 1) + 1
        = gf128X ^ 4 + 2 * (gf128X ^ 2 + 1) := by ring
      _ = gf128X ^ 4 := by rw [h2, zero_mul, add_zero]
  have hd1 : gf128X ^ 4 + gf128X ^ 2 + 1 ≠ 0 := by
    rw [← c7_sq]; exact pow_ne_zero 2 c7_ne_zero
  have hx2 : gf128X ^ 2 ≠ 0 := pow_ne_zero 2 hX
  have hx4 : gf128X ^ 4 ≠ 0 := pow_ne_zero 4 hX
  simp only [invPerm_apply] at hsimp
  rw [h20, h21, zero_add, inv_one, c5_add_one] at hsimp
  have hmul := congrArg (fun z => z * (gf128X ^ 4 * (gf128X ^ 4 + gf128X ^ 2 + 1))) hsimp
  have hclear : gf128X ^ 4 + gf128X ^ 2 * (gf128X ^ 4 + gf128X ^ 2 + 1) +
      gf128X ^ 4 * (gf128X ^ 4 + gf128X ^ 2 + 1) = gf128X ^ 4 + gf128X ^ 2 + 1 := by
    have hL1 : (gf128X ^ 4 + gf128X ^ 2 + 1)⁻¹ * (gf128X ^ 4 * (gf128X ^ 4 + gf128X ^ 2 + 1)) =
        gf128X ^ 4 := by
      rw [mul_left_comm, inv_mul_cancel₀ hd1, mul_one]
    have hL2 : (gf128X ^ 2)⁻¹ * (gf128X ^ 4 * (gf128X ^ 4 + gf128X ^ 2 + 1)) =
        gf128X ^ 2 * (gf128X ^ 4 + gf128X ^ 2 + 1) := by
      calc (gf128X ^ 2)⁻¹ * (gf128X ^ 4 * (gf128X ^ 4 + gf128X ^ 2 + 1))
          = ((gf128X ^ 2)⁻¹ * gf128X ^ 2) * (gf128X ^ 2 * (gf128X ^ 4 + gf128X ^ 2 + 1)) := by
              ring
        _ = gf128X ^ 2 * (gf128X ^ 4 + gf128X ^ 2 + 1) := by rw [inv_mul_cancel₀ hx2, one_mul]
    have hR1 : (gf128X ^ 4)⁻¹ * (gf128X ^ 4 * (gf128X ^ 4 + gf128X ^ 2 + 1)) =
        gf128X ^ 4 + gf128X ^ 2 + 1 := by
      rw [← mul_assoc, inv_mul_cancel₀ hx4, one_mul]
    rw [add_mul, add_mul, one_mul, hL1, hL2, hR1] at hmul
    simpa [add_assoc] using hmul
  have hc38 : c3 ^ 8 = 0 := by
    have hdiff : (gf128X ^ 4 + gf128X ^ 2 * (gf128X ^ 4 + gf128X ^ 2 + 1) +
        gf128X ^ 4 * (gf128X ^ 4 + gf128X ^ 2 + 1)) + (gf128X ^ 4 + gf128X ^ 2 + 1) = 0 := by
      rw [hclear, gf128_add_self]
    have hexp : c3 ^ 8 = (gf128X ^ 4 + gf128X ^ 2 * (gf128X ^ 4 + gf128X ^ 2 + 1) +
        gf128X ^ 4 * (gf128X ^ 4 + gf128X ^ 2 + 1)) + (gf128X ^ 4 + gf128X ^ 2 + 1) +
        2 * (4 * gf128X ^ 7 + 13 * gf128X ^ 6 + 28 * gf128X ^ 5 + 33 * gf128X ^ 4 +
          28 * gf128X ^ 3 + 13 * gf128X ^ 2 + 4 * gf128X) := by
      rw [c3_eq_gf128X_add_one]
      ring
    rw [hexp, hdiff, h2, zero_mul, add_zero]
  exact pow_ne_zero 8 c3_ne_zero hc38

/-- **End-to-end quantum forgery attack on COPA with AD ($a, d > 2$)** (`arXiv:2309.14368`,
Section 3.3, Case 3): `Cslib.Quantum.simonAlg` recovers $s = \sigma \oplus 17L$, yielding
$17L = s \oplus \sigma$ and forging both AD and message blocks for arbitrary $a, d \ge 3$. -/
theorem copa_ad_ge_three_quantum_attack {m_rounds N : ℕ}
    (E_idx : Fin N ≃ (Fin 128 → Bool) × Fin 128) (i₀ : Fin N)
    (E : Equiv.Perm GF128) (σ a₃ : GF128) (frac : Bool) (m : GF128) {p₀ : ℝ}
    (hσ : σ ≠ c17 * copaL E)
    (hcoll : ∀ t : GF128, t ≠ 0 → t ≠ σ + c17 * copaL E →
      (#{x : GF128 | copaADGeThreeOracle E σ a₃ frac m x =
        copaADGeThreeOracle E σ a₃ frac m (x + t)} : ℝ) / 2 ^ 128 ≤ p₀) :
    1 - (2 ^ 128 - 2) * ((1 + p₀) / 2) ^ m_rounds ≤
      measureProb (run (simonAlg m_rounds E_idx i₀) (simonInit i₀)
          (simonInput E_idx (toBitOracle (copaADGeThreeOracle E σ a₃ frac m))) (m_rounds * 128))
        (simonFound m_rounds (gf128EquivBitString (σ + c17 * copaL E))) ∧
    (σ + c17 * copaL E) + σ = c17 * copaL E ∧
    ∀ (a₁ a₂ : GF128) (restA : List GF128) (m₁ m₂ m₃ : GF128) (restM : List GF128),
      copaTag E (copaPMAC E ((a₂ + c17 * copaL E) :: (a₁ + c17 * copaL E) :: a₃ :: restA) frac)
          ((m₂ + c5 * copaL E) :: (m₁ + c5 * copaL E) :: m₃ :: restM) =
        copaTag E (copaPMAC E (a₁ :: a₂ :: a₃ :: restA) frac) (m₁ :: m₂ :: m₃ :: restM) := by
  have hs_gf : σ + c17 * copaL E ≠ 0 := by
    intro h
    apply hσ
    have h1 := congrArg (σ + ·) h
    simpa [gf128_add_cancel_left] using h1.symm
  have hs0 : gf128EquivBitString (σ + c17 * copaL E) ≠ 0 := by
    intro h
    exact hs_gf (gf128EquivBitString.injective (by simpa using h))
  refine ⟨le_measureProb_simonFound_of_collisionBound E_idx i₀ hs0
    (toBitOracle_periodic (copaADGeThreeOracle_periodic E σ a₃ frac m))
    (collisionProb_toBitOracle_le hcoll),
    by rw [add_comm (σ + _), gf128_add_cancel_left],
    fun a₁ a₂ restA m₁ m₂ m₃ restM =>
      copaTag_ad_ge_three_forgery E a₁ a₂ a₃ restA frac m₁ m₂ m₃ restM⟩

end Papers.arxiv_2309_14368
