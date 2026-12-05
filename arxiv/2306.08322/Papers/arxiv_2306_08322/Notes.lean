module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishabh Gupta, Deepika Saxena, Ashutosh
   Kumar Singh, "Cryptography approach for Secure Outsourced Data Storage in Cloud Environment",
   arXiv:2306.08322, https://arxiv.org/abs/2306.08322. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import Papers.arxiv_2306_08322.Asymmetric
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Formalization Notes and Literal-Statement Disproofs (`arXiv:2306.08322`, Section 4)

Compiling counterexample and disproof theorems under standard Lean axioms documenting the literal
quantifier and modeling discrepancies in Section 4 (`main.tex`,
lines 238 and 246–280, Eqs. (1)–(6)) of Gupta, Saxena, and Singh (`arXiv:2306.08322`), together
with their sharp canonical repairs in `Defs.lean`, `Symmetric.lean`, and `Asymmetric.lean`.

## Main results

- `Papers.arxiv_2306_08322.universal_asymmetric_correctness_breaks_confidentiality`: the literal
  unpaired universal quantifier `∀ D_i, P_b, P_v` on `main.tex:238` lets any holder of any single
  arbitrary private key `sk₀` decrypt every ciphertext under every public key `pk`; contrasted with
  matched-keypair `PKE.Correct` via `elGamal_matched_vs_mismatched_witness`.
- `Papers.arxiv_2306_08322.eq1_literal_forces_subsingleton_keys` and
  `Papers.arxiv_2306_08322.eq1_literal_impossible_perfectlySecret`: literal Eq. (1)
  (`main.tex:247`) forces `Subsingleton K`, making perfect secrecy impossible on any nontrivial
  plaintext space.
- `Papers.arxiv_2306_08322.eq2_literal_forces_subsingleton_ciphertext` and
  `Papers.arxiv_2306_08322.eq2_literal_contradicts_correctness`: literal Eqs. (2) and (5)
  (`main.tex:253, 274`) force `Subsingleton C`, contradicting decryption correctness on any
  nontrivial plaintext space.
- `Papers.arxiv_2306_08322.eq3_literal_forces_subsingleton_plaintext` and
  `Papers.arxiv_2306_08322.eq4_literal_forces_subsingleton_keyPairs`: literal Eqs. (3), (4), and
  (6) (`main.tex:259, 268, 279`) force subsingleton plaintext or key spaces.
-/

public section

namespace Papers.arxiv_2306_08322

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.PerfectSecrecy

universe u

/-! ## Discrepancy 1: Unpaired Universal Quantifier over `(P_b, P_v)` (`main.tex:238`) -/

/-- If asymmetric decryption inverted encryption for all *unpaired* `(pk, sk) : PK × SK` (as read
literally from the universal quantifiers on `main.tex:238`), then whenever `SK` is nonempty there
exists a single fixed decryption map (using any outsider's key `sk₀ : SK`) that recovers every
plaintext `d` encrypted under every public key `pk`. -/
theorem universal_asymmetric_correctness_breaks_confidentiality {D PK SK C : Type u}
    [Nonempty SK] (encrypt : D → PK → C) (decrypt : C → SK → D)
    (huniv : ∀ (d : D) (pk : PK) (sk : SK), decrypt (encrypt d pk) sk = d) :
    ∃ recover : C → D, ∀ (pk : PK) (d : D), recover (encrypt d pk) = d := by
  obtain ⟨sk₀⟩ := ‹Nonempty SK›
  exact ⟨fun c ↦ decrypt c sk₀, fun pk d ↦ huniv d pk sk₀⟩

/-- Concrete contrast on `elGamalCloudPKE 7 1`: under the repaired matched-pair correctness
(`Cslib.Crypto.PKE.Correct`), honest ciphertext `(1, 3 + 5)` under `pk = 3 • 1` decrypts to
`some 5` under the matching key `sk = 3`, whereas the mismatched key `sk' = 4` fails to recover
`some 5`. -/
theorem elGamal_matched_vs_mismatched_witness :
    ∃ ct ∈ (ProbComp.eval ((elGamalCloudPKE 7 1).encrypt ((3 : ZMod 7) • (1 : ZMod 7))
        (5 : ZMod 7))).support,
      (elGamalCloudPKE 7 1).decrypt (3 : ZMod 7) ct = some (5 : ZMod 7) ∧
      (elGamalCloudPKE 7 1).decrypt (4 : ZMod 7) ct ≠ some (5 : ZMod 7) := by
  obtain ⟨ct, hct, hfail⟩ := elGamalCloudPKE_mismatched_sk_fails (q := 7)
    (sk := (3 : ZMod 7)) (sk' := (4 : ZMod 7)) (d := (5 : ZMod 7)) (by decide)
  refine ⟨ct, hct, ?_, hfail⟩
  have hkey : ((3 : ZMod 7) • (1 : ZMod 7), (3 : ZMod 7)) ∈
      (ProbComp.eval (elGamalCloudPKE 7 1).keyGen).support :=
    elGamalCloudPKE_keyGen_mem_support 7 1 3
  exact elGamalCloudPKE_correct 7 1 _ hkey (5 : ZMod 7) ct hct

/-! ## Discrepancy 2: Literal Universal Quantifiers in Eqs. (1)–(6) (`main.tex:246-280`) -/

/-- Literal Eq. (1) (`main.tex:247`, `S_k = K_G^{SY}(CG) ∀ S_k ∈ S_K`): if a deterministic constant
output `k₀ : K` equals every key `k : K`, then `K` is a subsingleton. -/
theorem eq1_literal_forces_subsingleton_keys {K : Type u}
    (heq1 : ∃ k₀ : K, ∀ k : K, k = k₀) :
    Subsingleton K := by
  obtain ⟨k₀, hk₀⟩ := heq1
  exact ⟨fun a b ↦ (hk₀ a).trans (hk₀ b).symm⟩

/-- Under literal Eq. (1) (`∃ k₀, ∀ k : K, k = k₀`), no private-key encryption scheme over a
finite nontrivial plaintext space (`2 ≤ Nat.card D`) can achieve `PerfectlySecret`, by Shannon's
key-space bound (`EncScheme.perfectlySecret_keySpace_ge`). -/
theorem eq1_literal_impossible_perfectlySecret {D K C : Type u} [Finite D] [Nontrivial D]
    (heq1 : ∃ k₀ : K, ∀ k : K, k = k₀) (scheme : EncScheme D K C) :
    ¬ scheme.PerfectlySecret := by
  have hsub : Subsingleton K := eq1_literal_forces_subsingleton_keys heq1
  have hfinK : Finite K := Finite.of_subsingleton
  intro hsec
  have hle : Nat.card D ≤ Nat.card K := EncScheme.perfectlySecret_keySpace_ge scheme hsec
  have hK : Nat.card K ≤ 1 := by
    have hle1 : Nat.card K ≤ Nat.card Unit :=
      Nat.card_le_card_of_injective (fun _ : K ↦ ()) (fun _ _ _ ↦ hsub.elim _ _)
    simpa only [Nat.card_unique] using hle1
  have hD : 1 < Nat.card D := Finite.one_lt_card
  omega

/-- Literal Eqs. (2) and (5) (`main.tex:253, 274`, `D_i^E = Ω_E(D_i, k) ∀ D_i, k, D_i^E`):
quantifying universally over the ciphertext `c : C` forces `Subsingleton C` whenever `D` and `K`
are nonempty. -/
theorem eq2_literal_forces_subsingleton_ciphertext {D K C : Type u} [Nonempty D] [Nonempty K]
    (encrypt : D → K → C) (heq2 : ∀ (d : D) (k : K) (c : C), c = encrypt d k) :
    Subsingleton C := by
  obtain ⟨d₀⟩ := ‹Nonempty D›
  obtain ⟨k₀⟩ := ‹Nonempty K›
  exact ⟨fun c₁ c₂ ↦ (heq2 d₀ k₀ c₁).trans (heq2 d₀ k₀ c₂).symm⟩

/-- Literal Eqs. (2) and (5) contradict round-trip decryption correctness
(`decrypt (encrypt d k) k = d`) on any nontrivial plaintext space `D` with nonempty key space `K`.
-/
theorem eq2_literal_contradicts_correctness {D K C : Type u} [Nontrivial D] [Nonempty K]
    (encrypt : D → K → C) (decrypt : C → K → D)
    (hcorr : ∀ (d : D) (k : K), decrypt (encrypt d k) k = d) :
    ¬ (∀ (d : D) (k : K) (c : C), c = encrypt d k) := by
  intro heq2
  obtain ⟨d₀, d₁, hne⟩ := exists_pair_ne D
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have : Nonempty D := ⟨d₀⟩
  have hsub : Subsingleton C :=
    eq2_literal_forces_subsingleton_ciphertext encrypt heq2
  have hc : encrypt d₀ k₀ = encrypt d₁ k₀ := Subsingleton.elim _ _
  have hd : d₀ = d₁ := by
    calc d₀ = decrypt (encrypt d₀ k₀) k₀ := (hcorr d₀ k₀).symm
      _ = decrypt (encrypt d₁ k₀) k₀ := by rw [hc]
      _ = d₁ := hcorr d₁ k₀
  exact hne hd

/-- Literal Eqs. (3) and (6) (`main.tex:259, 279`, `D_i = Λ_D(D_i^E, k) ∀ D_i^E, k, D_i`):
quantifying universally over the plaintext `d : D` forces `Subsingleton D` whenever `C` and `K`
are nonempty. -/
theorem eq3_literal_forces_subsingleton_plaintext {D K C : Type u} [Nonempty C] [Nonempty K]
    (decrypt : C → K → D) (heq3 : ∀ (c : C) (k : K) (d : D), d = decrypt c k) :
    Subsingleton D := by
  obtain ⟨c₀⟩ := ‹Nonempty C›
  obtain ⟨k₀⟩ := ‹Nonempty K›
  exact ⟨fun d₁ d₂ ↦ (heq3 c₀ k₀ d₁).trans (heq3 c₀ k₀ d₂).symm⟩

/-- Literal Eq. (4) (`main.tex:268`, `(P_b, P_v) = K_G^{AS}(CG) ∀ P_b ∈ P_B, P_v ∈ P_V`):
quantifying universally over both `pk` and `sk` equal to a single constant pair forces both
`Subsingleton PK` and `Subsingleton SK`. -/
theorem eq4_literal_forces_subsingleton_keyPairs {PK SK : Type u}
    (heq4 : ∃ p₀ : PK × SK, ∀ (pk : PK) (sk : SK), (pk, sk) = p₀) :
    Subsingleton PK ∧ Subsingleton SK := by
  obtain ⟨⟨pk₀, sk₀⟩, hp₀⟩ := heq4
  refine ⟨⟨fun a b ↦ ?_⟩, ⟨fun a b ↦ ?_⟩⟩
  · have ha : a = pk₀ := congrArg Prod.fst (hp₀ a sk₀)
    have hb : b = pk₀ := congrArg Prod.fst (hp₀ b sk₀)
    exact ha.trans hb.symm
  · have ha : a = sk₀ := congrArg Prod.snd (hp₀ pk₀ a)
    have hb : b = sk₀ := congrArg Prod.snd (hp₀ pk₀ b)
    exact ha.trans hb.symm

end Papers.arxiv_2306_08322

end
