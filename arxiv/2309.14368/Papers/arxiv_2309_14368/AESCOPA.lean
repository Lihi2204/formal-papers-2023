module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinsong Xu, Wenjie Liu, Wenbin Yu, "Quantum
   forgery attacks on COPA,AES-COPA and marble authenticated encryption algorithms",
   arXiv:2309.14368v1, https://arxiv.org/abs/2309.14368v1, DOI:
   https://doi.org/10.1007/s11128-021-03036-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.QueryComplexity.Quantum.SimonSearch
public import Papers.arxiv_2309_14368.COPA
import Mathlib.Tactic.Ring

/-!
# AES-COPA (v.1 and v.2) and Section 4 Quantum Forgery Attacks

This module formalizes both versions of AES-COPA (`arXiv:2309.14368`, Section 2.1, Table 2) and all
five fractional-message quantum forgery attacks of Section 4:

* **Nonce-appended AD** (`aesCopaV`): $X[1] \| \cdots \| X[x] = A[1] \| \cdots \| A[a] \| N$
  processed identically to COPA's `copaPMAC`.
* **AES-COPA v.1, Case 1** (`d = 2`, fractional `M[2]`, Eqs. 14–16): `aesCopaV1TwoOracle`, period
  `6L`, forgery `(M[1] ⊕ 6L) ‖ M[2]` preserving `(C[2], T)`, and quantum recovery.
* **AES-COPA v.1, Case 2** (`d > 2`, fractional `M[d]`, Eqs. 17–19): `aesCopaV1GeThreeOracle`,
  period `σ ⊕ 5L`, forgery `(M[2] ⊕ 5L) ‖ (M[1] ⊕ 5L) ‖ ⋯ ‖ M[d]` preserving `(C[d], T)`, and
  quantum recovery.
* **AES-COPA v.2, Case 1** (`d = 1`, fractional `M[1]`, Eqs. 20–21): `aesCopaV2OneOracle`, period
  `24L`, forgery `⌊M[1]|10* ⊕ 24L⌋_{10*}`, and quantum recovery.
* **AES-COPA v.2, Case 2** (`d = 2`, fractional `M[2]`, Eqs. 22–23): `aesCopaV2TwoOracle`, period
  `σ ⊕ 17L`, forgery `⌊(M[2]|10* ⊕ 17L) ‖ (M[1] ⊕ 17L)⌋_{10*}`, and quantum recovery.
* **AES-COPA v.2, Case 3** (`d > 2`, fractional `M[d]`, `main.tex:601`): repaired `5L` swap
  (`aesCopaV2_ge_three_forgery` and `aesCopaV2_ge_three_quantum_attack`), together with a compiling
  counterexample (`aesCopaV2_ge_three_literal_ref_counterexample`) showing that the literal
  cross-reference to Section 4.2 Case 2 (`17L` swap) fails for `d = 3`.

## Main definitions

* `Papers.arxiv_2309_14368.aesCopaV`: nonce-appended associated-data digest.
* `Papers.arxiv_2309_14368.aesCopaV1PreTag`, `Papers.arxiv_2309_14368.aesCopaV1Encrypt`,
  `Papers.arxiv_2309_14368.aesCopaV1Tag`: AES-COPA v.1 fractional encryption and tag.
* `Papers.arxiv_2309_14368.aesCopaV2Tag`, `Papers.arxiv_2309_14368.aesCopaV2TagFrac`:
  AES-COPA v.2 full and fractional tag computation.

## Main results

* `Papers.arxiv_2309_14368.aesCopaV1_two_quantum_attack`,
  `Papers.arxiv_2309_14368.aesCopaV1_ge_three_quantum_attack`
* `Papers.arxiv_2309_14368.aesCopaV2_one_quantum_attack`,
  `Papers.arxiv_2309_14368.aesCopaV2_two_quantum_attack`,
  `Papers.arxiv_2309_14368.aesCopaV2_ge_three_quantum_attack`
* `Papers.arxiv_2309_14368.aesCopaV2_ge_three_literal_ref_counterexample`
-/

public section

namespace Papers.arxiv_2309_14368

open Cslib.QueryComplexity Cslib.Quantum Finset

/-! ### Nonce-Appended Associated Data (`arXiv:2309.14368`, Section 4, line 497) -/

/-- Associated-data and nonce digest $V$ for AES-COPA: the public nonce $N$ is appended to $A$
and processed identically to COPA's `copaPMAC` (`arXiv:2309.14368`, line 497). -/
noncomputable def aesCopaV (E : Equiv.Perm GF128) (A : List GF128) (N : GF128)
    (frac : Bool) : GF128 :=
  copaPMAC E (A ++ [N]) frac

/-- Because `aesCopaV` uses `copaPMAC` on $A \| N$, COPA's two-block AD swap (`17L`) applies
immediately to AES-COPA whenever $A$ has at least two blocks (`arXiv:2309.14368`, line 497). -/
theorem aesCopaV_swap_seventeen (E : Equiv.Perm GF128) (a₁ a₂ : GF128) (restA : List GF128)
    (N : GF128) (frac : Bool) :
    aesCopaV E ((a₂ + c17 * copaL E) :: (a₁ + c17 * copaL E) :: restA) N frac =
      aesCopaV E (a₁ :: a₂ :: restA) N frac := by
  unfold aesCopaV
  cases restA with
  | nil =>
      simpa using copaPMAC_swap_seventeen E a₁ a₂ N [] frac
  | cons a₃ tail =>
      simpa using copaPMAC_swap_seventeen E a₁ a₂ a₃ (tail ++ [N]) frac

/-! ### Section 4.1: AES-COPA v.1 (`arXiv:2309.14368`, Table 2 left, Eqs. 14–19) -/

/-- Pre-`XLS` intermediate tag $T'$ of AES-COPA v.1 on $d - 1 \ge 1$ full blocks `M_full`
(`arXiv:2309.14368`, Table 2 left; Eqs. 14 and 17):
$$T' = E_k\bigl(E_k(\Sigma' \oplus 2^{d-2} 3^2 L) \oplus S'\bigr) \oplus 2^{d-2} 7 L.$$ -/
noncomputable def aesCopaV1PreTag (E : Equiv.Perm GF128) (V : GF128)
    (M_full : List GF128) : GF128 :=
  E (E (copaChecksum M_full + c2 ^ (M_full.length - 1) * c3 ^ 2 * copaL E) +
    copaState E V M_full) + c2 ^ (M_full.length - 1) * c7 * copaL E

/-- AES-COPA v.1 encryption on $d - 1 \ge 1$ full blocks `M_full` and a fractional last block
`m_last` of length `r` bits (`1 ≤ r ≤ 127`), parameterized by the invertible mixing bijection
`xls : Equiv.Perm (Cslib.BitString r × GF128)` (`arXiv:2309.14368`, Table 2 left). -/
noncomputable def aesCopaV1Encrypt {r : ℕ} (E : Equiv.Perm GF128)
    (xls : Equiv.Perm (Cslib.BitString r × GF128)) (V : GF128)
    (M_full : List GF128) (m_last : Cslib.BitString r) :
    List GF128 × Cslib.BitString r × GF128 :=
  let p := xls (m_last, aesCopaV1PreTag E V M_full)
  (copaCiphertext E V M_full, p.1, p.2)

/-- Authentication tag $T$ of AES-COPA v.1 (`arXiv:2309.14368`, Table 2 left). -/
noncomputable def aesCopaV1Tag {r : ℕ} (E : Equiv.Perm GF128)
    (xls : Equiv.Perm (Cslib.BitString r × GF128)) (V : GF128)
    (M_full : List GF128) (m_last : Cslib.BitString r) : GF128 :=
  (xls (m_last, aesCopaV1PreTag E V M_full)).2

/-- Invertibility property of `XLS_d` stated in Section 4.1 (`arXiv:2309.14368`, line 501):
whenever `(m₁, t₁) ≠ (m₂, t₂)`, their `XLS_d` images are distinct. -/
theorem aesCopaV1_xls_injective {r : ℕ} (xls : Equiv.Perm (Cslib.BitString r × GF128))
    {m₁ m₂ : Cslib.BitString r} {t₁ t₂ : GF128} (h : m₁ ≠ m₂ ∨ t₁ ≠ t₂) :
    xls (m₁, t₁) ≠ xls (m₂, t₂) := by
  intro heq
  have hp := xls.injective heq
  rcases h with hm | ht
  · exact hm (congrArg Prod.fst hp)
  · exact ht (congrArg Prod.snd hp)

/-! #### Section 4.1, Case 1: $d = 2$ with fractional $M[2]$ (Eqs. 14–16) -/

/-- Explicit expansion of $T'$ for $d = 2$ matching Eq. (15) (`arXiv:2309.14368`, line 511). -/
theorem aesCopaV1PreTag_single_eq (E : Equiv.Perm GF128) (V m₁ : GF128) :
    aesCopaV1PreTag E V [m₁] =
      E (E (m₁ + c5 * copaL E) + E (m₁ + c3 * copaL E) + copaL E + V) + c7 * copaL E := by
  simp only [aesCopaV1PreTag, copaChecksum_cons, copaChecksum_nil, copaState_singleton,
    List.length_cons, List.length_nil, Nat.sub_self, pow_zero, one_mul, add_zero, c3_sq]
  congr 1; congr 1; ring

/-- Shifting $M[1]$ by $6L$ preserves the AES-COPA v.1 pre-tag $T'$ when $d = 2$. -/
theorem aesCopaV1PreTag_single_shift_six (E : Equiv.Perm GF128) (V m₁ : GF128) :
    aesCopaV1PreTag E V [m₁ + c6 * copaL E] = aesCopaV1PreTag E V [m₁] := by
  rw [aesCopaV1PreTag_single_eq, aesCopaV1PreTag_single_eq]
  have h1 : m₁ + c6 * copaL E + c5 * copaL E = m₁ + c3 * copaL E := by
    calc m₁ + c6 * copaL E + c5 * copaL E = m₁ + (c6 + c5) * copaL E := by ring
      _ = m₁ + c3 * copaL E := by rw [c6_add_c5]
  have h2 : m₁ + c6 * copaL E + c3 * copaL E = m₁ + c5 * copaL E := by
    calc m₁ + c6 * copaL E + c3 * copaL E = m₁ + (c6 + c3) * copaL E := by ring
      _ = m₁ + c5 * copaL E := by rw [c6_add_c3]
  rw [h1, h2]
  congr 1; congr 1; ring

/-- The Section 4.1 Case 1 Simon oracle $f(x) = \mathrm{Tag\_AES\text{-}COPA\_v.1}(x)$
(`arXiv:2309.14368`, Eq. 16). -/
noncomputable def aesCopaV1TwoOracle {r : ℕ} (E : Equiv.Perm GF128)
    (xls : Equiv.Perm (Cslib.BitString r × GF128)) (V : GF128)
    (m_last : Cslib.BitString r) (x : GF128) : GF128 :=
  aesCopaV1Tag E xls V [x] m_last

/-- Explicit expansion of `aesCopaV1TwoOracle` matching Eq. (16) (`arXiv:2309.14368`, line 517). -/
theorem aesCopaV1TwoOracle_eq {r : ℕ} (E : Equiv.Perm GF128)
    (xls : Equiv.Perm (Cslib.BitString r × GF128)) (V : GF128)
    (m_last : Cslib.BitString r) (x : GF128) :
    aesCopaV1TwoOracle E xls V m_last x =
      (xls (m_last, E (E (x + c5 * copaL E) + E (x + c3 * copaL E) + copaL E + V) +
        c7 * copaL E)).2 := by
  unfold aesCopaV1TwoOracle aesCopaV1Tag
  rw [aesCopaV1PreTag_single_eq]

/-- Periodicity of `aesCopaV1TwoOracle` with period $s = 6L$ (`arXiv:2309.14368`, line 521). -/
theorem aesCopaV1TwoOracle_periodic {r : ℕ} (E : Equiv.Perm GF128)
    (xls : Equiv.Perm (Cslib.BitString r × GF128)) (V : GF128)
    (m_last : Cslib.BitString r) (x : GF128) :
    aesCopaV1TwoOracle E xls V m_last (x + c6 * copaL E) =
      aesCopaV1TwoOracle E xls V m_last x := by
  unfold aesCopaV1TwoOracle aesCopaV1Tag
  rw [aesCopaV1PreTag_single_shift_six]

/-- Forgery validity for AES-COPA v.1 with $d = 2$ (`arXiv:2309.14368`, line 521): replacing
$M[1]$ by $M[1] \oplus 6L$ preserves both the final ciphertext block $C[2]$ and the tag $T$,
producing a distinct message whenever $L \neq 0$. -/
theorem aesCopaV1_two_forgery {r : ℕ} (E : Equiv.Perm GF128)
    (xls : Equiv.Perm (Cslib.BitString r × GF128)) (V m₁ : GF128)
    (m_last : Cslib.BitString r) :
    (aesCopaV1Encrypt E xls V [m₁ + c6 * copaL E] m_last).2 =
      (aesCopaV1Encrypt E xls V [m₁] m_last).2 ∧
    aesCopaV1Tag E xls V [m₁ + c6 * copaL E] m_last = aesCopaV1Tag E xls V [m₁] m_last ∧
    (copaL E ≠ 0 → m₁ + c6 * copaL E ≠ m₁) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [aesCopaV1Encrypt, aesCopaV1PreTag_single_shift_six]
  · simp only [aesCopaV1Tag, aesCopaV1PreTag_single_shift_six]
  · intro hL hEq
    have h0 : c6 * copaL E = 0 := by
      have h1 := congrArg (m₁ + ·) hEq
      simpa [gf128_add_cancel_left] using h1
    exact mul_ne_zero c6_ne_zero hL h0

/-- **End-to-end quantum forgery attack on AES-COPA v.1 ($d = 2$, fractional $M[2]$)**
(`arXiv:2309.14368`, Section 4.1, Case 1). -/
theorem aesCopaV1_two_quantum_attack {r m_rounds N : ℕ}
    (E_idx : Fin N ≃ (Fin 128 → Bool) × Fin 128) (i₀ : Fin N)
    (E : Equiv.Perm GF128) (xls : Equiv.Perm (Cslib.BitString r × GF128)) (V : GF128)
    (m_last : Cslib.BitString r) {p₀ : ℝ}
    (hL : copaL E ≠ 0)
    (hcoll : ∀ t : GF128, t ≠ 0 → t ≠ c6 * copaL E →
      (#{x : GF128 | aesCopaV1TwoOracle E xls V m_last x =
        aesCopaV1TwoOracle E xls V m_last (x + t)} : ℝ) / 2 ^ 128 ≤ p₀) :
    1 - (2 ^ 128 - 2) * ((1 + p₀) / 2) ^ m_rounds ≤
      measureProb (run (simonAlg m_rounds E_idx i₀) (simonInit i₀)
          (simonInput E_idx (toBitOracle (aesCopaV1TwoOracle E xls V m_last))) (m_rounds * 128))
        (simonFound m_rounds (gf128EquivBitString (c6 * copaL E))) ∧
    ∀ m₁ : GF128,
      aesCopaV1Tag E xls V [m₁ + c6 * copaL E] m_last = aesCopaV1Tag E xls V [m₁] m_last ∧
      m₁ + c6 * copaL E ≠ m₁ := by
  have hs0 : gf128EquivBitString (c6 * copaL E) ≠ 0 := by
    intro h
    exact mul_ne_zero c6_ne_zero hL (gf128EquivBitString.injective (by simpa using h))
  refine ⟨le_measureProb_simonFound_of_collisionBound E_idx i₀ hs0
    (toBitOracle_periodic (aesCopaV1TwoOracle_periodic E xls V m_last))
    (collisionProb_toBitOracle_le hcoll),
    fun m₁ => ⟨(aesCopaV1_two_forgery E xls V m₁ m_last).2.1,
      (aesCopaV1_two_forgery E xls V m₁ m_last).2.2 hL⟩⟩

/-! #### Section 4.1, Case 2: $d > 2$ with fractional $M[d]$ (Eqs. 17–19) -/

/-- Swapping the first two full blocks with mask $5L$ preserves the AES-COPA v.1 pre-tag $T'$
for any $d > 2$ (`arXiv:2309.14368`, Section 4.1, Case 2, Eq. 17). -/
theorem aesCopaV1PreTag_swap_five (E : Equiv.Perm GF128) (V m₁ m₂ : GF128) (rest : List GF128) :
    aesCopaV1PreTag E V ((m₂ + c5 * copaL E) :: (m₁ + c5 * copaL E) :: rest) =
      aesCopaV1PreTag E V (m₁ :: m₂ :: rest) := by
  unfold aesCopaV1PreTag
  have hlen : ((m₂ + c5 * copaL E) :: (m₁ + c5 * copaL E) :: rest).length =
      (m₁ :: m₂ :: rest).length := by simp
  have hsum : copaChecksum ((m₂ + c5 * copaL E) :: (m₁ + c5 * copaL E) :: rest) =
      copaChecksum (m₁ :: m₂ :: rest) := by
    simp only [copaChecksum_cons]
    calc (m₂ + c5 * copaL E) + ((m₁ + c5 * copaL E) + copaChecksum rest)
        = m₁ + (m₂ + copaChecksum rest) + (c5 * copaL E + c5 * copaL E) := by ring
      _ = m₁ + (m₂ + copaChecksum rest) := by rw [gf128_add_self, add_zero]
  have hst : copaState E V ((m₂ + c5 * copaL E) :: (m₁ + c5 * copaL E) :: rest) =
      copaState E V (m₁ :: m₂ :: rest) :=
    copaState_swap_five E V m₁ m₂ rest
  rw [hlen, hsum, hst]

/-- The Section 4.1 Case 2 Simon oracle
$f(x) = \mathrm{Tag\_AES\text{-}COPA\_v.1}(x \| x \oplus \sigma)$ (`arXiv:2309.14368`, Eq. 19). -/
noncomputable def aesCopaV1GeThreeOracle {r : ℕ} (E : Equiv.Perm GF128)
    (xls : Equiv.Perm (Cslib.BitString r × GF128)) (V σ : GF128)
    (m_last : Cslib.BitString r) (x : GF128) : GF128 :=
  aesCopaV1Tag E xls V [x, x + σ] m_last

/-- Explicit pre-tag expansion for `d = 3` matching Eq. (19) (`arXiv:2309.14368`, line 545). -/
theorem aesCopaV1PreTag_pair_eq (E : Equiv.Perm GF128) (V σ x : GF128) :
    aesCopaV1PreTag E V [x, x + σ] =
      E (E (σ + c10 * copaL E) + E (x + σ + c6 * copaL E) + E (x + c3 * copaL E) +
        copaL E + V) + c14 * copaL E := by
  simp only [aesCopaV1PreTag, copaChecksum_cons, copaChecksum_nil, copaState_pair,
    List.length_cons, List.length_nil, Nat.add_sub_cancel, zero_add, pow_one, add_zero,
    c2_mul_c3_sq, c2_mul_c7]
  have hsum : x + (x + σ) = σ := gf128_add_cancel_left x σ
  rw [hsum]
  congr 1; congr 1; ring

/-- Explicit expansion of `aesCopaV1GeThreeOracle` matching Eq. (19) (`arXiv:2309.14368`,
line 545). -/
theorem aesCopaV1GeThreeOracle_eq {r : ℕ} (E : Equiv.Perm GF128)
    (xls : Equiv.Perm (Cslib.BitString r × GF128)) (V σ : GF128)
    (m_last : Cslib.BitString r) (x : GF128) :
    aesCopaV1GeThreeOracle E xls V σ m_last x =
      (xls (m_last, E (E (σ + c10 * copaL E) + E (x + σ + c6 * copaL E) + E (x + c3 * copaL E) +
        copaL E + V) + c14 * copaL E)).2 := by
  unfold aesCopaV1GeThreeOracle aesCopaV1Tag
  rw [aesCopaV1PreTag_pair_eq]

/-- Periodicity of `aesCopaV1GeThreeOracle` with period $s = \sigma \oplus 5L$ (`arXiv:2309.14368`,
line 548). -/
theorem aesCopaV1GeThreeOracle_periodic {r : ℕ} (E : Equiv.Perm GF128)
    (xls : Equiv.Perm (Cslib.BitString r × GF128)) (V σ : GF128)
    (m_last : Cslib.BitString r) (x : GF128) :
    aesCopaV1GeThreeOracle E xls V σ m_last (x + (σ + c5 * copaL E)) =
      aesCopaV1GeThreeOracle E xls V σ m_last x := by
  unfold aesCopaV1GeThreeOracle aesCopaV1Tag
  have h1 : x + (σ + c5 * copaL E) = (x + σ) + c5 * copaL E := by ring
  have h2 : x + (σ + c5 * copaL E) + σ = x + c5 * copaL E := by
    calc x + (σ + c5 * copaL E) + σ = x + (σ + σ) + c5 * copaL E := by ring
      _ = x + c5 * copaL E := by rw [gf128_add_self, add_zero]
  rw [h2, h1, aesCopaV1PreTag_swap_five]

/-- Forgery validity for AES-COPA v.1 with $d > 2$ (`arXiv:2309.14368`, line 548). -/
theorem aesCopaV1_ge_three_forgery {r : ℕ} (E : Equiv.Perm GF128)
    (xls : Equiv.Perm (Cslib.BitString r × GF128)) (V m₁ m₂ : GF128)
    (rest : List GF128) (m_last : Cslib.BitString r) :
    (aesCopaV1Encrypt E xls V ((m₂ + c5 * copaL E) :: (m₁ + c5 * copaL E) :: rest) m_last).2 =
      (aesCopaV1Encrypt E xls V (m₁ :: m₂ :: rest) m_last).2 ∧
    aesCopaV1Tag E xls V ((m₂ + c5 * copaL E) :: (m₁ + c5 * copaL E) :: rest) m_last =
      aesCopaV1Tag E xls V (m₁ :: m₂ :: rest) m_last ∧
    (((m₂ + c5 * copaL E) :: (m₁ + c5 * copaL E) :: rest) ≠ m₁ :: m₂ :: rest ↔
      m₁ + m₂ ≠ c5 * copaL E) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [aesCopaV1Encrypt, aesCopaV1PreTag_swap_five]
  · simp only [aesCopaV1Tag, aesCopaV1PreTag_swap_five]
  · constructor
    · intro hne heq
      apply hne
      have hm1 : m₂ + c5 * copaL E = m₁ := by rw [← heq, add_comm m₁ m₂, gf128_add_cancel_left]
      have hm2 : m₁ + c5 * copaL E = m₂ := by rw [← heq, gf128_add_cancel_left]
      rw [hm1, hm2]
    · intro hne heq
      apply hne
      have h1 : m₂ + c5 * copaL E = m₁ := List.cons.inj heq |>.1
      have h2 := congrArg (m₂ + ·) h1
      simpa [gf128_add_cancel_left, add_comm] using h2.symm

/-- **End-to-end quantum forgery attack on AES-COPA v.1 ($d > 2$, fractional $M[d]$)**
(`arXiv:2309.14368`, Section 4.1, Case 2). -/
theorem aesCopaV1_ge_three_quantum_attack {r m_rounds N : ℕ}
    (E_idx : Fin N ≃ (Fin 128 → Bool) × Fin 128) (i₀ : Fin N)
    (E : Equiv.Perm GF128) (xls : Equiv.Perm (Cslib.BitString r × GF128)) (V σ : GF128)
    (m_last : Cslib.BitString r) {p₀ : ℝ}
    (hσ : σ ≠ c5 * copaL E)
    (hcoll : ∀ t : GF128, t ≠ 0 → t ≠ σ + c5 * copaL E →
      (#{x : GF128 | aesCopaV1GeThreeOracle E xls V σ m_last x =
        aesCopaV1GeThreeOracle E xls V σ m_last (x + t)} : ℝ) / 2 ^ 128 ≤ p₀) :
    1 - (2 ^ 128 - 2) * ((1 + p₀) / 2) ^ m_rounds ≤
      measureProb (run (simonAlg m_rounds E_idx i₀) (simonInit i₀)
          (simonInput E_idx (toBitOracle (aesCopaV1GeThreeOracle E xls V σ m_last)))
          (m_rounds * 128))
        (simonFound m_rounds (gf128EquivBitString (σ + c5 * copaL E))) ∧
    (σ + c5 * copaL E) + σ = c5 * copaL E ∧
    ∀ (m₁ m₂ : GF128) (rest : List GF128), m₁ + m₂ ≠ c5 * copaL E →
      aesCopaV1Tag E xls V ((m₂ + c5 * copaL E) :: (m₁ + c5 * copaL E) :: rest) m_last =
        aesCopaV1Tag E xls V (m₁ :: m₂ :: rest) m_last ∧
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
    (toBitOracle_periodic (aesCopaV1GeThreeOracle_periodic E xls V σ m_last))
    (collisionProb_toBitOracle_le hcoll),
    by rw [add_comm (σ + _), gf128_add_cancel_left],
    fun m₁ m₂ rest hne => ⟨(aesCopaV1_ge_three_forgery E xls V m₁ m₂ rest m_last).2.1,
      (aesCopaV1_ge_three_forgery E xls V m₁ m₂ rest m_last).2.2.mpr hne⟩⟩

/-! ### Section 4.2: AES-COPA v.2 (`arXiv:2309.14368`, Table 2 right, Eqs. 20–23) -/

/-- Auxiliary message-layer sum for AES-COPA v.2 (`arXiv:2309.14368`, Table 2 right; Eqs. 20, 22).
For full messages (`P = false`), every block $i \ge 1$ uses mask $2^{i-1} 3 L$. For fractional
messages (`P = true`), block $1$ uses $3L$ (matching Eq. 20 for $d = 1$) while for $d \ge 2$ the
final padded block $d$ uses $2^{d-1} 3 \cdot 7 L$ (matching Eq. 22 for $d = 2$ and Case 3 for
$d > 2$). -/
noncomputable def aesCopaV2MsgSum (E : Equiv.Perm GF128) (L : GF128) (P : Bool) :
    ℕ → List GF128 → GF128
  | _, [] => 0
  | i, [m] => E (m + c2 ^ i * c3 * (if P && i != 0 then c7 else 1) * L)
  | i, m :: rest => E (m + c2 ^ i * c3 * L) + aesCopaV2MsgSum E L P (i + 1) rest

/-- Internal state $S$ of AES-COPA v.2 (`arXiv:2309.14368`, Table 2 right). -/
noncomputable def aesCopaV2State (E : Equiv.Perm GF128) (V : GF128) (M : List GF128)
    (P : Bool) : GF128 :=
  V + copaL E + aesCopaV2MsgSum E (copaL E) P 0 M

/-- Authentication tag $T$ of AES-COPA v.2 on padded blocks `M` with fractional flag `P`
(`arXiv:2309.14368`, Table 2 right):
$$T = E_k\bigl(E_k(\Sigma \oplus 2^{d-1} 3^2 7^P L) \oplus S\bigr) \oplus 2^d 7 L.$$ -/
noncomputable def aesCopaV2Tag (E : Equiv.Perm GF128) (V : GF128) (M : List GF128)
    (P : Bool) : GF128 :=
  E (E (copaChecksum M + c2 ^ (M.length - 1) * c3 ^ 2 * (if P then c7 else 1) * copaL E) +
    aesCopaV2State E V M P) + c2 ^ M.length * c7 * copaL E

/-- AES-COPA v.2 tag for a fractional message consisting of full blocks `M_full` followed by a
fractional last bit-string `m_last` ($1 \le |m_{\mathrm{last}}| < 128$), padded via
`pad10StarBlock`. -/
noncomputable def aesCopaV2TagFrac (E : Equiv.Perm GF128) (V : GF128) (M_full : List GF128)
    (m_last : List Bool) : GF128 :=
  aesCopaV2Tag E V (M_full ++ [pad10StarBlock m_last]) true

/-- On full messages (`P = false`), `aesCopaV2MsgSum` agrees identically with `copaMsgSum`. -/
theorem aesCopaV2MsgSum_false_eq (E : Equiv.Perm GF128) :
    ∀ (i : ℕ) (M : List GF128), aesCopaV2MsgSum E (copaL E) false i M = copaMsgSum E i M
  | _, [] => by simp [aesCopaV2MsgSum]
  | i, [m] => by simp [aesCopaV2MsgSum]
  | i, m :: m' :: rest => by
      rw [copaMsgSum_cons]
      simp only [aesCopaV2MsgSum]
      rw [aesCopaV2MsgSum_false_eq E (i + 1) (m' :: rest)]

/-- On full messages (`P = false`), the internal state `aesCopaV2State` coincides identically with
`copaState`. -/
theorem aesCopaV2State_false_eq_copaState (E : Equiv.Perm GF128) (V : GF128) (M : List GF128) :
    aesCopaV2State E V M false = copaState E V M :=
  copaState_of_msgSum_eq (aesCopaV2MsgSum_false_eq E 0 M)

/-! #### Section 4.2, Case 1: $d = 1$ with fractional $M[1]$ (Eqs. 20–21) -/

/-- The Section 4.2 Case 1 Simon oracle $f(x) = \mathrm{Tag\_AES\text{-}COPA\_v.2}(x)$
(`arXiv:2309.14368`, Eq. 21). -/
noncomputable def aesCopaV2OneOracle (E : Equiv.Perm GF128) (V x : GF128) : GF128 :=
  aesCopaV2Tag E V [x] true

/-- Explicit expansion of `aesCopaV2OneOracle` matching Eqs. (20)–(21) (`arXiv:2309.14368`,
lines 568–575). -/
theorem aesCopaV2OneOracle_eq (E : Equiv.Perm GF128) (V x : GF128) :
    aesCopaV2OneOracle E V x =
      E (E (x + c27 * copaL E) + E (x + c3 * copaL E) + copaL E + V) + c14 * copaL E := by
  simp only [aesCopaV2OneOracle, aesCopaV2Tag, aesCopaV2State, aesCopaV2MsgSum,
    copaChecksum_cons, copaChecksum_nil, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.sub_self, pow_zero, pow_one, one_mul, mul_one, add_zero, bne_self_eq_false,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte, c3_sq_mul_c7, c2_mul_c7]
  congr 1; congr 1; ring

/-- Periodicity of `aesCopaV2OneOracle` with period $s = 24L$ (`arXiv:2309.14368`, line 580). -/
theorem aesCopaV2OneOracle_periodic (E : Equiv.Perm GF128) (V x : GF128) :
    aesCopaV2OneOracle E V (x + c24 * copaL E) = aesCopaV2OneOracle E V x := by
  rw [aesCopaV2OneOracle_eq, aesCopaV2OneOracle_eq]
  have h1 : x + c24 * copaL E + c27 * copaL E = x + c3 * copaL E := by
    calc x + c24 * copaL E + c27 * copaL E = x + (c24 + c27) * copaL E := by ring
      _ = x + c3 * copaL E := by rw [c24_add_c27]
  have h2 : x + c24 * copaL E + c3 * copaL E = x + c27 * copaL E := by
    calc x + c24 * copaL E + c3 * copaL E = x + (c24 + c3) * copaL E := by ring
      _ = x + c27 * copaL E := by rw [c24_add_c3]
  rw [h1, h2]
  congr 1; congr 1; ring

/-- Forgery validity for AES-COPA v.2 with $d = 1$ fractional message (`arXiv:2309.14368`,
line 580): whenever `pad10StarBlock m₁ + 24L ∉ {0, pad10StarBlock []}`, unpadding yields a genuine
nonempty fractional block `m₁'` (`1 ≤ |m₁'| < 128`) with the identical tag, distinct from `m₁`
whenever `L ≠ 0`. -/
theorem aesCopaV2_one_forgery (E : Equiv.Perm GF128) (V : GF128) (m₁ : List Bool)
    (hne0 : pad10StarBlock m₁ + c24 * copaL E ≠ 0)
    (hne1 : pad10StarBlock m₁ + c24 * copaL E ≠ pad10StarBlock []) :
    ∃ m₁' : List Bool, 1 ≤ m₁'.length ∧ m₁'.length < 128 ∧
      unpad10StarBlock (pad10StarBlock m₁ + c24 * copaL E) = some m₁' ∧
      aesCopaV2TagFrac E V [] m₁' = aesCopaV2TagFrac E V [] m₁ ∧
      (copaL E ≠ 0 → m₁' ≠ m₁) := by
  obtain ⟨m₁', hpos, hlt, hunpad, hpad⟩ := exists_nonempty_unpad10StarBlock hne0 hne1
  refine ⟨m₁', hpos, hlt, hunpad, ?_, ?_⟩
  · unfold aesCopaV2TagFrac
    simp only [List.nil_append]
    rw [hpad]
    exact aesCopaV2OneOracle_periodic E V (pad10StarBlock m₁)
  · intro hL heq
    subst heq
    have h0 : c24 * copaL E = 0 := by
      have h1 := congrArg (pad10StarBlock m₁' + ·) hpad
      simpa [gf128_add_cancel_left] using h1.symm
    exact mul_ne_zero c24_ne_zero hL h0

/-- **End-to-end quantum forgery attack on AES-COPA v.2 ($d = 1$, fractional $M[1]$)**
(`arXiv:2309.14368`, Section 4.2, Case 1). -/
theorem aesCopaV2_one_quantum_attack {m_rounds N : ℕ}
    (E_idx : Fin N ≃ (Fin 128 → Bool) × Fin 128) (i₀ : Fin N)
    (E : Equiv.Perm GF128) (V : GF128) {p₀ : ℝ}
    (hL : copaL E ≠ 0)
    (hcoll : ∀ t : GF128, t ≠ 0 → t ≠ c24 * copaL E →
      (#{x : GF128 | aesCopaV2OneOracle E V x =
        aesCopaV2OneOracle E V (x + t)} : ℝ) / 2 ^ 128 ≤ p₀) :
    1 - (2 ^ 128 - 2) * ((1 + p₀) / 2) ^ m_rounds ≤
      measureProb (run (simonAlg m_rounds E_idx i₀) (simonInit i₀)
          (simonInput E_idx (toBitOracle (aesCopaV2OneOracle E V))) (m_rounds * 128))
        (simonFound m_rounds (gf128EquivBitString (c24 * copaL E))) ∧
    ∀ m₁ : List Bool,
      pad10StarBlock m₁ + c24 * copaL E ≠ 0 →
      pad10StarBlock m₁ + c24 * copaL E ≠ pad10StarBlock [] →
      ∃ m₁' : List Bool, 1 ≤ m₁'.length ∧ m₁'.length < 128 ∧
        aesCopaV2TagFrac E V [] m₁' = aesCopaV2TagFrac E V [] m₁ ∧ m₁' ≠ m₁ := by
  have hs0 : gf128EquivBitString (c24 * copaL E) ≠ 0 := by
    intro h
    exact mul_ne_zero c24_ne_zero hL (gf128EquivBitString.injective (by simpa using h))
  refine ⟨le_measureProb_simonFound_of_collisionBound E_idx i₀ hs0
    (toBitOracle_periodic (aesCopaV2OneOracle_periodic E V))
    (collisionProb_toBitOracle_le hcoll),
    fun m₁ h0 h1 => by
      obtain ⟨m₁', hp, hl, _, htag, hne⟩ := aesCopaV2_one_forgery E V m₁ h0 h1
      exact ⟨m₁', hp, hl, htag, hne hL⟩⟩

/-! #### Section 4.2, Case 2: $d = 2$ with fractional $M[2]$ (Eqs. 22–23) -/

/-- The Section 4.2 Case 2 Simon oracle
$f(x) = \mathrm{Tag\_AES\text{-}COPA\_v.2}(x \| x \oplus \sigma)$ (`arXiv:2309.14368`, Eq. 23). -/
noncomputable def aesCopaV2TwoOracle (E : Equiv.Perm GF128) (V σ x : GF128) : GF128 :=
  aesCopaV2Tag E V [x, x + σ] true

/-- Explicit expansion of `aesCopaV2TwoOracle` matching Eqs. (22)–(23) (`arXiv:2309.14368`,
lines 585–596). -/
theorem aesCopaV2TwoOracle_eq (E : Equiv.Perm GF128) (V σ x : GF128) :
    aesCopaV2TwoOracle E V σ x =
      E (E (σ + c54 * copaL E) + E (x + c3 * copaL E) + E (x + σ + c18 * copaL E) +
        V + copaL E) + c28 * copaL E := by
  have h1ne : (true && (1 : ℕ) != 0) = true := rfl
  have h28 : c2 ^ (1 + 1) * c7 = c28 := c2_sq_mul_c7
  simp only [aesCopaV2TwoOracle, aesCopaV2Tag, aesCopaV2State, aesCopaV2MsgSum,
    copaChecksum_cons, copaChecksum_nil, List.length_cons, List.length_nil, Nat.add_sub_cancel,
    zero_add, pow_zero, pow_one, one_mul, add_zero, h1ne, ↓reduceIte, c2_mul_c3_sq_mul_c7,
    c2_mul_c3_mul_c7, h28]
  have hsum : x + (x + σ) = σ := gf128_add_cancel_left x σ
  rw [hsum]
  congr 1; congr 1; ring

/-- Swapping the two blocks of a fractional 2-block message with mask $17L$ preserves
`aesCopaV2Tag` (`arXiv:2309.14368`, Section 4.2, Case 2). -/
theorem aesCopaV2Tag_two_swap_seventeen (E : Equiv.Perm GF128) (V m₁ m₂ : GF128) :
    aesCopaV2Tag E V [m₂ + c17 * copaL E, m₁ + c17 * copaL E] true =
      aesCopaV2Tag E V [m₁, m₂] true := by
  have h1ne : (true && (1 : ℕ) != 0) = true := rfl
  simp only [aesCopaV2Tag, aesCopaV2State, aesCopaV2MsgSum, copaChecksum_cons, copaChecksum_nil,
    List.length_cons, List.length_nil, Nat.add_sub_cancel, zero_add, pow_zero, pow_one, one_mul,
    add_zero, h1ne, ↓reduceIte, c2_mul_c3_mul_c7]
  have hsum : (m₂ + c17 * copaL E) + (m₁ + c17 * copaL E) = m₁ + m₂ := by
    calc (m₂ + c17 * copaL E) + (m₁ + c17 * copaL E)
        = (m₁ + m₂) + (c17 * copaL E + c17 * copaL E) := by ring
      _ = m₁ + m₂ := by rw [gf128_add_self, add_zero]
  have h1 : m₂ + c17 * copaL E + c3 * copaL E = m₂ + c18 * copaL E := by
    calc m₂ + c17 * copaL E + c3 * copaL E = m₂ + (c17 + c3) * copaL E := by ring
      _ = m₂ + c18 * copaL E := by rw [c17_add_c3]
  have h2 : m₁ + c17 * copaL E + c18 * copaL E = m₁ + c3 * copaL E := by
    calc m₁ + c17 * copaL E + c18 * copaL E = m₁ + (c17 + c18) * copaL E := by ring
      _ = m₁ + c3 * copaL E := by rw [c17_add_c18]
  rw [hsum, h1, h2]
  congr 1; congr 1; ring

/-- Periodicity of `aesCopaV2TwoOracle` with period $s = \sigma \oplus 17L$ (`arXiv:2309.14368`,
line 599). -/
theorem aesCopaV2TwoOracle_periodic (E : Equiv.Perm GF128) (V σ x : GF128) :
    aesCopaV2TwoOracle E V σ (x + (σ + c17 * copaL E)) = aesCopaV2TwoOracle E V σ x := by
  unfold aesCopaV2TwoOracle
  have h1 : x + (σ + c17 * copaL E) = (x + σ) + c17 * copaL E := by ring
  have h2 : x + (σ + c17 * copaL E) + σ = x + c17 * copaL E := by
    calc x + (σ + c17 * copaL E) + σ = x + (σ + σ) + c17 * copaL E := by ring
      _ = x + c17 * copaL E := by rw [gf128_add_self, add_zero]
  rw [h2, h1, aesCopaV2Tag_two_swap_seventeen]

/-- Forgery validity for AES-COPA v.2 with $d = 2$ fractional $M[2]$ (`arXiv:2309.14368`,
line 599): whenever `m₁ + 17L ∉ {0, pad10StarBlock []}`, unpadding yields a genuine nonempty
fractional block `m₂'` (`1 ≤ |m₂'| < 128`) whose forged tag matches `M[1] ‖ M[2]`. -/
theorem aesCopaV2_two_forgery (E : Equiv.Perm GF128) (V m₁ : GF128) (m₂ : List Bool)
    (hne0 : m₁ + c17 * copaL E ≠ 0)
    (hne1 : m₁ + c17 * copaL E ≠ pad10StarBlock []) :
    ∃ m₂' : List Bool, 1 ≤ m₂'.length ∧ m₂'.length < 128 ∧
      unpad10StarBlock (m₁ + c17 * copaL E) = some m₂' ∧
      aesCopaV2TagFrac E V [pad10StarBlock m₂ + c17 * copaL E] m₂' =
        aesCopaV2TagFrac E V [m₁] m₂ ∧
      (m₁ + pad10StarBlock m₂ ≠ c17 * copaL E →
        pad10StarBlock m₂ + c17 * copaL E ≠ m₁) := by
  obtain ⟨m₂', hpos, hlt, hunpad, hpad⟩ := exists_nonempty_unpad10StarBlock hne0 hne1
  refine ⟨m₂', hpos, hlt, hunpad, ?_, ?_⟩
  · unfold aesCopaV2TagFrac
    simp only [List.singleton_append]
    rw [hpad]
    exact aesCopaV2Tag_two_swap_seventeen E V m₁ (pad10StarBlock m₂)
  · intro hne heq
    apply hne
    have h1 := congrArg (pad10StarBlock m₂ + ·) heq
    rw [gf128_add_cancel_left, add_comm] at h1
    exact h1.symm

/-- **End-to-end quantum forgery attack on AES-COPA v.2 ($d = 2$, fractional $M[2]$)**
(`arXiv:2309.14368`, Section 4.2, Case 2). -/
theorem aesCopaV2_two_quantum_attack {m_rounds N : ℕ}
    (E_idx : Fin N ≃ (Fin 128 → Bool) × Fin 128) (i₀ : Fin N)
    (E : Equiv.Perm GF128) (V σ : GF128) {p₀ : ℝ}
    (hσ : σ ≠ c17 * copaL E)
    (hcoll : ∀ t : GF128, t ≠ 0 → t ≠ σ + c17 * copaL E →
      (#{x : GF128 | aesCopaV2TwoOracle E V σ x =
        aesCopaV2TwoOracle E V σ (x + t)} : ℝ) / 2 ^ 128 ≤ p₀) :
    1 - (2 ^ 128 - 2) * ((1 + p₀) / 2) ^ m_rounds ≤
      measureProb (run (simonAlg m_rounds E_idx i₀) (simonInit i₀)
          (simonInput E_idx (toBitOracle (aesCopaV2TwoOracle E V σ))) (m_rounds * 128))
        (simonFound m_rounds (gf128EquivBitString (σ + c17 * copaL E))) ∧
    (σ + c17 * copaL E) + σ = c17 * copaL E ∧
    ∀ (m₁ : GF128) (m₂ : List Bool),
      m₁ + c17 * copaL E ≠ 0 → m₁ + c17 * copaL E ≠ pad10StarBlock [] →
      ∃ m₂' : List Bool, 1 ≤ m₂'.length ∧ m₂'.length < 128 ∧
        aesCopaV2TagFrac E V [pad10StarBlock m₂ + c17 * copaL E] m₂' =
          aesCopaV2TagFrac E V [m₁] m₂ := by
  have hs_gf : σ + c17 * copaL E ≠ 0 := by
    intro h
    apply hσ
    have h1 := congrArg (σ + ·) h
    simpa [gf128_add_cancel_left] using h1.symm
  have hs0 : gf128EquivBitString (σ + c17 * copaL E) ≠ 0 := by
    intro h
    exact hs_gf (gf128EquivBitString.injective (by simpa using h))
  refine ⟨le_measureProb_simonFound_of_collisionBound E_idx i₀ hs0
    (toBitOracle_periodic (aesCopaV2TwoOracle_periodic E V σ))
    (collisionProb_toBitOracle_le hcoll),
    by rw [add_comm (σ + _), gf128_add_cancel_left],
    fun m₁ m₂ h0 h1 => by
      obtain ⟨m₂', hp, hl, _, htag, _⟩ := aesCopaV2_two_forgery E V m₁ m₂ h0 h1
      exact ⟨m₂', hp, hl, htag⟩⟩

/-! #### Section 4.2, Case 3: $d > 2$ with fractional $M[d]$ (`main.tex:601`) -/

/-- Repaired forgery for AES-COPA v.2 with $d > 2$ and fractional $M[d]$ (`arXiv:2309.14368`,
Section 4.2, Case 3, `main.tex:601`): because blocks $M[1]$ and $M[2]$ are full non-final blocks
with masks $3L$ and $6L$, the valid swap mask is $5L$ (as in Section 3.2, Case 2), NOT $17L$. -/
theorem aesCopaV2Tag_ge_three_swap_five (E : Equiv.Perm GF128) (V m₁ m₂ m₃ : GF128)
    (rest : List GF128) (P : Bool) :
    aesCopaV2Tag E V ((m₂ + c5 * copaL E) :: (m₁ + c5 * copaL E) :: m₃ :: rest) P =
      aesCopaV2Tag E V (m₁ :: m₂ :: m₃ :: rest) P := by
  simp only [aesCopaV2Tag, aesCopaV2State, aesCopaV2MsgSum, List.length_cons, Nat.zero_add,
    pow_zero, pow_one, one_mul, c2_mul_c3]
  have hsum : copaChecksum ((m₂ + c5 * copaL E) :: (m₁ + c5 * copaL E) :: m₃ :: rest) =
      copaChecksum (m₁ :: m₂ :: m₃ :: rest) := by
    simp only [copaChecksum_cons]
    calc (m₂ + c5 * copaL E) + ((m₁ + c5 * copaL E) + (m₃ + copaChecksum rest))
        = m₁ + (m₂ + (m₃ + copaChecksum rest)) + (c5 * copaL E + c5 * copaL E) := by ring
      _ = m₁ + (m₂ + (m₃ + copaChecksum rest)) := by rw [gf128_add_self, add_zero]
  have h1 : m₂ + c5 * copaL E + c3 * copaL E = m₂ + c6 * copaL E := by
    calc m₂ + c5 * copaL E + c3 * copaL E = m₂ + (c5 + c3) * copaL E := by ring
      _ = m₂ + c6 * copaL E := by rw [c5_add_c3]
  have h2 : m₁ + c5 * copaL E + c6 * copaL E = m₁ + c3 * copaL E := by
    calc m₁ + c5 * copaL E + c6 * copaL E = m₁ + (c5 + c6) * copaL E := by ring
      _ = m₁ + c3 * copaL E := by rw [c5_add_c6]
  rw [hsum, h1, h2]
  congr 1; congr 1; ring

/-- Fractional-message corollary of `aesCopaV2Tag_ge_three_swap_five` for arbitrary $d \ge 3$. -/
theorem aesCopaV2_ge_three_forgery (E : Equiv.Perm GF128) (V m₁ m₂ : GF128)
    (rest : List GF128) (m_last : List Bool) :
    aesCopaV2TagFrac E V ((m₂ + c5 * copaL E) :: (m₁ + c5 * copaL E) :: rest) m_last =
      aesCopaV2TagFrac E V (m₁ :: m₂ :: rest) m_last ∧
    (((m₂ + c5 * copaL E) :: (m₁ + c5 * copaL E) :: rest) ≠ m₁ :: m₂ :: rest ↔
      m₁ + m₂ ≠ c5 * copaL E) := by
  refine ⟨?_, ?_⟩
  · unfold aesCopaV2TagFrac
    cases rest with
    | nil =>
        simpa using aesCopaV2Tag_ge_three_swap_five E V m₁ m₂ (pad10StarBlock m_last) [] true
    | cons m₃ tail =>
        simpa using aesCopaV2Tag_ge_three_swap_five E V m₁ m₂ m₃
          (tail ++ [pad10StarBlock m_last]) true
  · constructor
    · intro hne heq
      apply hne
      have hm1 : m₂ + c5 * copaL E = m₁ := by rw [← heq, add_comm m₁ m₂, gf128_add_cancel_left]
      have hm2 : m₁ + c5 * copaL E = m₂ := by rw [← heq, gf128_add_cancel_left]
      rw [hm1, hm2]
    · intro hne heq
      apply hne
      have h1 : m₂ + c5 * copaL E = m₁ := List.cons.inj heq |>.1
      have h2 := congrArg (m₂ + ·) h1
      simpa [gf128_add_cancel_left, add_comm] using h2.symm

/-- The Section 4.2 Case 3 Simon oracle on 3-block fractional messages (`d = 3`). -/
noncomputable def aesCopaV2GeThreeOracle (E : Equiv.Perm GF128) (V σ : GF128)
    (m_last : List Bool) (x : GF128) : GF128 :=
  aesCopaV2TagFrac E V [x, x + σ] m_last

/-- Explicit expansion of `aesCopaV2GeThreeOracle` (`d = 3`, fractional `M[3]`). -/
theorem aesCopaV2GeThreeOracle_eq (E : Equiv.Perm GF128) (V σ : GF128)
    (m_last : List Bool) (x : GF128) :
    aesCopaV2GeThreeOracle E V σ m_last x =
      E ((E (x + c3 * copaL E) + E (x + σ + c6 * copaL E)) +
        (E (σ + pad10StarBlock m_last + c2 ^ 2 * c3 ^ 2 * c7 * copaL E) + V + copaL E +
          E (pad10StarBlock m_last + c2 ^ 2 * c3 * c7 * copaL E))) +
        c2 ^ 3 * c7 * copaL E := by
  simp only [aesCopaV2GeThreeOracle, aesCopaV2TagFrac, aesCopaV2Tag, aesCopaV2State,
    aesCopaV2MsgSum, copaChecksum_cons, copaChecksum_nil, List.cons_append, List.nil_append,
    List.length_cons, List.length_nil, Nat.add_sub_cancel, zero_add, pow_zero, pow_one, one_mul,
    add_zero, c2_mul_c3, ↓reduceIte]
  have h2ne : ((1 + 1 : ℕ) != 0) = true := rfl
  simp only [h2ne, Bool.and_self, ↓reduceIte]
  have hxx : x + (x + σ + pad10StarBlock m_last) = σ + pad10StarBlock m_last := by
    calc x + (x + σ + pad10StarBlock m_last) = (x + x) + (σ + pad10StarBlock m_last) := by ring
      _ = σ + pad10StarBlock m_last := by rw [gf128_add_self, zero_add]
  rw [hxx]
  congr 1; congr 1; ring

/-- Periodicity of `aesCopaV2GeThreeOracle` with period $s = \sigma \oplus 5L$. -/
theorem aesCopaV2GeThreeOracle_periodic (E : Equiv.Perm GF128) (V σ : GF128)
    (m_last : List Bool) (x : GF128) :
    aesCopaV2GeThreeOracle E V σ m_last (x + (σ + c5 * copaL E)) =
      aesCopaV2GeThreeOracle E V σ m_last x := by
  unfold aesCopaV2GeThreeOracle
  have h1 : x + (σ + c5 * copaL E) = (x + σ) + c5 * copaL E := by ring
  have h2 : x + (σ + c5 * copaL E) + σ = x + c5 * copaL E := by
    calc x + (σ + c5 * copaL E) + σ = x + (σ + σ) + c5 * copaL E := by ring
      _ = x + c5 * copaL E := by rw [gf128_add_self, add_zero]
  rw [h2, h1]
  exact (aesCopaV2_ge_three_forgery E V x (x + σ) [] m_last).1

/-- **End-to-end quantum forgery attack on AES-COPA v.2 ($d > 2$, fractional $M[d]$)**
(`arXiv:2309.14368`, Section 4.2, Case 3, repaired to the `5L` swap). -/
theorem aesCopaV2_ge_three_quantum_attack {m_rounds N : ℕ}
    (E_idx : Fin N ≃ (Fin 128 → Bool) × Fin 128) (i₀ : Fin N)
    (E : Equiv.Perm GF128) (V σ : GF128) (m_last : List Bool) {p₀ : ℝ}
    (hσ : σ ≠ c5 * copaL E)
    (hcoll : ∀ t : GF128, t ≠ 0 → t ≠ σ + c5 * copaL E →
      (#{x : GF128 | aesCopaV2GeThreeOracle E V σ m_last x =
        aesCopaV2GeThreeOracle E V σ m_last (x + t)} : ℝ) / 2 ^ 128 ≤ p₀) :
    1 - (2 ^ 128 - 2) * ((1 + p₀) / 2) ^ m_rounds ≤
      measureProb (run (simonAlg m_rounds E_idx i₀) (simonInit i₀)
          (simonInput E_idx (toBitOracle (aesCopaV2GeThreeOracle E V σ m_last))) (m_rounds * 128))
        (simonFound m_rounds (gf128EquivBitString (σ + c5 * copaL E))) ∧
    (σ + c5 * copaL E) + σ = c5 * copaL E ∧
    ∀ (m₁ m₂ : GF128) (rest : List GF128), m₁ + m₂ ≠ c5 * copaL E →
      aesCopaV2TagFrac E V ((m₂ + c5 * copaL E) :: (m₁ + c5 * copaL E) :: rest) m_last =
        aesCopaV2TagFrac E V (m₁ :: m₂ :: rest) m_last ∧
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
    (toBitOracle_periodic (aesCopaV2GeThreeOracle_periodic E V σ m_last))
    (collisionProb_toBitOracle_le hcoll),
    by rw [add_comm (σ + _), gf128_add_cancel_left],
    fun m₁ m₂ rest hne => ⟨(aesCopaV2_ge_three_forgery E V m₁ m₂ rest m_last).1,
      (aesCopaV2_ge_three_forgery E V m₁ m₂ rest m_last).2.mpr hne⟩⟩

/-- **Counterexample to the literal Section 4.2 Case 2 cross-reference (`arXiv:2309.14368`,
Section 4.2, Case 3, `main.tex:601`)**:
The literal sentence "The process of our quantum forgery attack is as same as Case 2 in Sect. 4.2"
would swap `M[1]` and `M[2]` using mask `17L`, which fails for `d = 3` because `M[2]` is a full
non-final block with mask `6L` rather than `18L`. On the non-degenerate 128-bit permutation
`E = invPerm 1` (`L = 1 ≠ 0`), the `17L` swap produces a strictly different tag. -/
theorem aesCopaV2_ge_three_literal_ref_counterexample :
    let E := invPerm 1
    ∃ (V m₁ m₂ : GF128) (m_last : List Bool),
      1 ≤ m_last.length ∧ m_last.length < 128 ∧
      aesCopaV2TagFrac E V [m₂ + c17 * copaL E, m₁ + c17 * copaL E] m_last ≠
        aesCopaV2TagFrac E V [m₁, m₂] m_last := by
  have hL : copaL (invPerm 1) = 1 := copaL_invPerm_one
  refine ⟨0, c3, c3, [true], by simp, by simp, ?_⟩
  intro htag
  simp only [aesCopaV2TagFrac, aesCopaV2Tag, aesCopaV2State, aesCopaV2MsgSum,
    List.cons_append, List.nil_append, List.length_cons, List.length_nil, Nat.add_sub_cancel,
    zero_add, hL, mul_one, pow_zero, pow_one, one_mul, c2_mul_c3, ↓reduceIte] at htag
  have h2ne : ((1 + 1 : ℕ) != 0) = true := rfl
  simp only [h2ne, Bool.and_self, ↓reduceIte] at htag
  have hsum : copaChecksum [c3 + c17, c3 + c17, pad10StarBlock [true]] =
      copaChecksum [c3, c3, pad10StarBlock [true]] := by
    simp only [copaChecksum_cons, copaChecksum_nil]
    calc c3 + c17 + (c3 + c17 + (pad10StarBlock [true] + 0))
        = c3 + (c3 + (pad10StarBlock [true] + 0)) + (c17 + c17) := by ring
      _ = c3 + (c3 + (pad10StarBlock [true] + 0)) := by rw [gf128_add_self, add_zero]
  rw [hsum] at htag
  have hcancel : ∀ u v k : GF128, u + k = v + k → u = v := fun u v k h => by
    simpa [gf128_add_cancel_right] using congrArg (· + k) h
  have hinner := (invPerm 1).injective (hcancel _ _ _ htag)
  have h11 : (1 + 1 : ℕ) = 2 := rfl
  rw [h11] at hinner
  set K := invPerm 1 (copaChecksum [c3, c3, pad10StarBlock [true]] + c2 ^ 2 * c3 ^ 2 * c7) +
    1 + invPerm 1 (pad10StarBlock [true] + c2 ^ 2 * c3 * c7)
  have hpair : invPerm 1 (c3 + c17 + c3) + invPerm 1 (c3 + c17 + c6) =
      invPerm 1 (c3 + c3) + invPerm 1 (c3 + c6) := by
    have h1 := congrArg (· + K) hinner
    have hL' : invPerm 1 (copaChecksum [c3, c3, pad10StarBlock [true]] + c2 ^ 2 * c3 ^ 2 * c7) +
        (1 + (invPerm 1 (c3 + c17 + c3) + (invPerm 1 (c3 + c17 + c6) +
          invPerm 1 (pad10StarBlock [true] + c2 ^ 2 * c3 * c7)))) + K =
        invPerm 1 (c3 + c17 + c3) + invPerm 1 (c3 + c17 + c6) := by
      calc _ = invPerm 1 (c3 + c17 + c3) + invPerm 1 (c3 + c17 + c6) + (K + K) := by
            simp only [K]; ring
        _ = _ := by rw [gf128_add_self, add_zero]
    have hR' : invPerm 1 (copaChecksum [c3, c3, pad10StarBlock [true]] + c2 ^ 2 * c3 ^ 2 * c7) +
        (1 + (invPerm 1 (c3 + c3) + (invPerm 1 (c3 + c6) +
          invPerm 1 (pad10StarBlock [true] + c2 ^ 2 * c3 * c7)))) + K =
        invPerm 1 (c3 + c3) + invPerm 1 (c3 + c6) := by
      calc _ = invPerm 1 (c3 + c3) + invPerm 1 (c3 + c6) + (K + K) := by simp only [K]; ring
        _ = _ := by rw [gf128_add_self K, add_zero]
    rw [hL', hR'] at h1
    exact h1
  have ha1 : c3 + c17 + c3 + 1 = gf128X ^ 4 := by
    rw [add_comm c3 c17, gf128_add_cancel_right]
    exact c17_add_one
  have ha2 : c3 + c17 + c6 + 1 = gf128X ^ 4 + gf128X ^ 2 + 1 := by
    have : c3 + c6 = c5 := by rw [add_comm, c6_add_c3]
    calc c3 + c17 + c6 + 1 = (c3 + c6) + c17 + 1 := by ring
      _ = c5 + c17 + 1 := by rw [this]
      _ = gf128X ^ 4 + gf128X ^ 2 + 1 := c5_add_c17_add_one
  have ha3 : c3 + c3 + 1 = 1 := by rw [gf128_add_self, zero_add]
  have ha4 : c3 + c6 + 1 = gf128X ^ 2 := by
    rw [add_comm c3 c6, c6_add_c3]
    exact c5_add_one
  simp only [invPerm_apply] at hpair
  rw [ha1, ha2, ha3, ha4, inv_one] at hpair
  have hX : gf128X ≠ 0 := by rw [← c2_eq_gf128X]; exact c2_ne_zero
  have hd1 : gf128X ^ 4 ≠ 0 := pow_ne_zero 4 hX
  have hd2 : gf128X ^ 4 + gf128X ^ 2 + 1 ≠ 0 := by
    rw [← c7_sq]; exact pow_ne_zero 2 c7_ne_zero
  have hd3 : gf128X ^ 2 ≠ 0 := pow_ne_zero 2 hX
  have hmul := congrArg (fun z => z * (gf128X ^ 4 * (gf128X ^ 4 + gf128X ^ 2 + 1))) hpair
  have hL1 : (gf128X ^ 4)⁻¹ * (gf128X ^ 4 * (gf128X ^ 4 + gf128X ^ 2 + 1)) =
      gf128X ^ 4 + gf128X ^ 2 + 1 := by
    rw [← mul_assoc, inv_mul_cancel₀ hd1, one_mul]
  have hL2 : (gf128X ^ 4 + gf128X ^ 2 + 1)⁻¹ * (gf128X ^ 4 * (gf128X ^ 4 + gf128X ^ 2 + 1)) =
      gf128X ^ 4 := by
    rw [mul_left_comm, inv_mul_cancel₀ hd2, mul_one]
  have hR2 : (gf128X ^ 2)⁻¹ * (gf128X ^ 4 * (gf128X ^ 4 + gf128X ^ 2 + 1)) =
      gf128X ^ 2 * (gf128X ^ 4 + gf128X ^ 2 + 1) := by
    calc (gf128X ^ 2)⁻¹ * (gf128X ^ 4 * (gf128X ^ 4 + gf128X ^ 2 + 1))
        = ((gf128X ^ 2)⁻¹ * gf128X ^ 2) * (gf128X ^ 2 * (gf128X ^ 4 + gf128X ^ 2 + 1)) := by ring
      _ = gf128X ^ 2 * (gf128X ^ 4 + gf128X ^ 2 + 1) := by rw [inv_mul_cancel₀ hd3, one_mul]
  rw [add_mul, add_mul, one_mul, hL1, hL2, hR2] at hmul
  have h2 : (2 : GF128) = 0 := CharTwo.two_eq_zero
  have hc38 : c3 ^ 8 = 0 := by
    have hdiff : ((gf128X ^ 4 + gf128X ^ 2 + 1) + gf128X ^ 4) +
        (gf128X ^ 4 * (gf128X ^ 4 + gf128X ^ 2 + 1) +
          gf128X ^ 2 * (gf128X ^ 4 + gf128X ^ 2 + 1)) = 0 := by
      rw [hmul, gf128_add_self]
    have hexp : c3 ^ 8 =
        ((gf128X ^ 4 + gf128X ^ 2 + 1) + gf128X ^ 4) +
          (gf128X ^ 4 * (gf128X ^ 4 + gf128X ^ 2 + 1) +
            gf128X ^ 2 * (gf128X ^ 4 + gf128X ^ 2 + 1)) +
        2 * (4 * gf128X ^ 7 + 13 * gf128X ^ 6 + 28 * gf128X ^ 5 + 33 * gf128X ^ 4 +
          28 * gf128X ^ 3 + 13 * gf128X ^ 2 + 4 * gf128X) := by
      rw [c3_eq_gf128X_add_one]
      ring
    rw [hexp, hdiff, h2, zero_mul, add_zero]
  exact pow_ne_zero 8 c3_ne_zero hc38

end Papers.arxiv_2309_14368
