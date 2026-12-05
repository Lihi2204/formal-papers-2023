module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Grierson, William J Buchanan, Craig
   Thomson, Baraq Ghaleb, Leandros Maglaras, Chris Eckl, "Scalable Multi-domain Trust
   Infrastructures for Segmented Networks", arXiv:2310.04898, https://arxiv.org/abs/2310.04898.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2310_04898.CurvesAndSignatures
public import Papers.arxiv_2310_04898.DistributedKeyGen
public import Papers.arxiv_2310_04898.ThresholdSigning

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Protocol 3: Gossip Signature Aggregation and Complexity Bounds (Section 4 of arXiv:2310.04898)

Formalizes the signature aggregation gossip protocol and its algebraic and probabilistic
complexity properties from Section 4 (`main.tex`, lines 239–255)
of Grierson et al., *Scalable Multi-domain Trust Infrastructures for Segmented Networks*
(`arXiv:2310.04898`):

1. **Partial Aggregated Transcripts & Disjoint Aggregation** (`main.tex:241, 250`):
   - `PartialTranscript` models an aggregated partial signature `(T, R_T, z_T)` over a subset
     `T ⊆ S` of signers, together with its partial verification invariant (`Valid`).
   - `PartialTranscript.singleton_valid`, `PartialTranscript.mergeDisjoint_valid`, and
     `PartialTranscript.full_verifies_eddsa` prove that verified partial responses aggregate
     homomorphically over disjoint subsets and produce a valid Section 2.1 EdDSA signature once
     all contributors in `S` are accumulated.
2. **Overlap Double-Counting Counterexample & Deduplicating Merge** (`main.tex:253`):
   - `gossip_naive_overlap_add_invalid` gives a concrete counterexample showing that naively
     adding two overlapping transcripts (`transcript_j + transcript_ℓ`) double-counts shared
     contributors and produces an invalid EdDSA signature.
   - `GossipTranscript` repairs Protocol 3 Step 3 with contributor-indexed deduplicating merge
     (`GossipTranscript.merge`), proving idempotence, associativity, commutativity on compatible
     transcripts, and preservation of `PartialTranscript.Valid` under arbitrary overlaps.
3. **Verification Work & Randomized Broadcast Termination / Complexity** (`main.tex:241–250`):
   - `naive_all_to_all_verification_ops`: quadratic `n²` verification work without aggregation.
   - `expectedBroadcastsPerRound_le_two` & `expected_total_broadcasts_le`: each round with
     broadcast probability `2 / n` produces at most `2` expected broadcasts (`≤ 2 R` over `R`
     rounds).
   - `no_broadcast_single_round_le_exp_neg_two`, `broadcast_occurs_single_round_ge`,
     `no_broadcast_multi_round_le_exp`, and `no_broadcast_log_rounds_le_inv_rpow`: for `n ≥ 2`,
     `c ≥ 4`, and `R ≥ c ln n`, the probability that no ready node broadcasts is at most
     `(1 - 2/n)^(n R) ≤ e^(-2R) ≤ n^(-2c) ≤ n^(-8)`.
   - `expected_broadcasts_log_rounds_le_log_sq`: for `n ≥ 3` and `c ≥ 4`, `O(c log n)` rounds
     yield `≤ 4 c (ln n)² = O(c log² n)` expected broadcasts (`main.tex:243`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2310_04898

open Cslib.Crypto.Protocols.SecretSharing

/-! ### 1. Partial Aggregated Signature Transcripts (`main.tex:241, 250–255`) -/

/-- An aggregated partial FROST-EdDSA transcript over a subset `contributors ⊆ S` of signers
(`main.tex:241, 247–254`). -/
@[ext]
structure PartialTranscript {Party : Type*} (S : Finset Party) (G : Type*) (q : ℕ) where
  /-- The subset of signers in `S` whose partial signatures have been aggregated. -/
  contributors : Finset S
  /-- The aggregated commitment `R_T = ∑_{ℓ ∈ T} R_ℓ`. -/
  aggCommitment : G
  /-- The aggregated response scalar `z_T = ∑_{ℓ ∈ T} z_ℓ`. -/
  aggResponse : ZMod q

namespace PartialTranscript

section Basic

variable {q : ℕ} {Party G : Type*}

/-- Singleton partial transcript formed by a single signer `l ∈ S`. -/
def singleton {S : Finset Party} (l : S) (R_l : G) (z_l : ZMod q) : PartialTranscript S G q where
  contributors := {l}
  aggCommitment := R_l
  aggResponse := z_l

/-- Additive merge of two partial transcripts with disjoint contributor sets (`main.tex:253`). -/
def mergeDisjoint [DecidableEq Party] [Add G] {S : Finset Party}
    (t₁ t₂ : PartialTranscript S G q) : PartialTranscript S G q where
  contributors := t₁.contributors ∪ t₂.contributors
  aggCommitment := t₁.aggCommitment + t₂.aggCommitment
  aggResponse := t₁.aggResponse + t₂.aggResponse

end Basic

section Verification

variable {q : ℕ} [Fact q.Prime] {Party G M : Type*} [Fintype Party]
  [AddCommGroup G] [Module (ZMod q) G]

/-- Partial verification invariant for an aggregated transcript `t` (`main.tex:241, 253`):
`t.aggCommitment` matches the sum of signer commitments over `t.contributors`, and
`t.aggResponse • g = t.aggCommitment + c • ∑_{ℓ ∈ T} λ_ℓ • pk_ℓ`. -/
def Valid (params : Shamir.Params (ZMod q) Party) (g : G) {S : Finset Party}
    (H₁ : Party → M → (S → NonceCommitment G) → ZMod q)
    (H₂ : G → G → M → ZMod q) (pk : G) (m : M) (commits : S → NonceCommitment G)
    (pkShare : S → G) (t : PartialTranscript S G q) : Prop :=
  t.aggCommitment = ∑ l ∈ t.contributors, frostSignerCommitment H₁ m commits l ∧
    t.aggResponse • g = t.aggCommitment +
      frostChallenge H₁ H₂ pk m commits •
        (∑ l ∈ t.contributors, frostLagrangeCoeff params S l • pkShare l)

/-- A single signer passing `frostPartialVerify` yields a valid singleton `PartialTranscript`. -/
theorem singleton_valid (params : Shamir.Params (ZMod q) Party) (g : G) {S : Finset Party}
    (H₁ : Party → M → (S → NonceCommitment G) → ZMod q)
    (H₂ : G → G → M → ZMod q) (pk : G) (m : M) (commits : S → NonceCommitment G)
    (pkShare : S → G) (l : S) (z_l : ZMod q)
    (hver : frostPartialVerify params g H₁ H₂ pk m commits l (pkShare l) z_l) :
    Valid params g H₁ H₂ pk m commits pkShare
      (singleton l (frostSignerCommitment H₁ m commits l) z_l) := by
  refine ⟨by simp [singleton], ?_⟩
  simp only [singleton, Finset.sum_singleton]
  rw [← mul_smul]
  exact (frostPartialVerify_iff ..).mp hver

/-- **Disjoint Aggregation Homomorphism** (`main.tex:241`): merging two valid partial transcripts
over disjoint contributor sets yields a valid partial transcript over their union. -/
theorem mergeDisjoint_valid [DecidableEq Party] (params : Shamir.Params (ZMod q) Party) (g : G)
    {S : Finset Party} (H₁ : Party → M → (S → NonceCommitment G) → ZMod q)
    (H₂ : G → G → M → ZMod q) (pk : G) (m : M) (commits : S → NonceCommitment G)
    (pkShare : S → G) (t₁ t₂ : PartialTranscript S G q)
    (hdisj : Disjoint t₁.contributors t₂.contributors)
    (h₁ : Valid params g H₁ H₂ pk m commits pkShare t₁)
    (h₂ : Valid params g H₁ H₂ pk m commits pkShare t₂) :
    Valid params g H₁ H₂ pk m commits pkShare (mergeDisjoint t₁ t₂) := by
  refine ⟨?_, ?_⟩
  · simp only [mergeDisjoint, Finset.sum_union hdisj, h₁.1, h₂.1]
  · simp only [mergeDisjoint, Finset.sum_union hdisj, add_smul, smul_add, h₁.2, h₂.2]
    abel

/-- **Full-Transcript EdDSA Verification** (`main.tex:243, 250`): once a valid partial transcript
covers all signers in `S` whose verification shares interpolate to `pk`, `(aggCommitment,
aggResponse)` passes standard Section 2.1 `eddsaVerify`. -/
theorem full_verifies_eddsa (params : Shamir.Params (ZMod q) Party) (g : G) {S : Finset Party}
    (H₁ : Party → M → (S → NonceCommitment G) → ZMod q)
    (H₂ : G → G → M → ZMod q) (pk : G) (m : M) (commits : S → NonceCommitment G)
    (pkShare : S → G) (t : PartialTranscript S G q)
    (hfull : t.contributors = Finset.univ)
    (hpk : ∑ l : S, frostLagrangeCoeff params S l • pkShare l = pk)
    (hval : Valid params g H₁ H₂ pk m commits pkShare t) :
    eddsaVerify g H₂ pk (t.aggCommitment, t.aggResponse) m := by
  have hR : t.aggCommitment = frostGroupCommitment H₁ m commits := by
    rw [hval.1, hfull, frostGroupCommitment_eq]
  rw [eddsaVerify_iff, hval.2, hfull, hpk, frostChallenge_eq, ← hR]

end Verification

end PartialTranscript

/-! ### 2. Overlap Double-Counting Counterexample & Deduplicating Gossip Merge (`main.tex:253`) -/

/-- Concrete counterexample to naive addition of overlapping transcripts (`main.tex:253`:
`transcript_j := transcript_j + transcript_ℓ`): in a 3-of-3 signing coalition over `𝔽₇` with
overlapping subsets `T₁ = {0, 1}` and `T₂ = {1, 2}`, naive addition double-counts signer `1`
and fails standard EdDSA verification (`eddsaVerify`). -/
theorem gossip_naive_overlap_add_invalid :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let params : Shamir.Params (ZMod 7) (Fin 3) :=
      { threshold := 2
        threshold_lt_card := by decide
        point := fun i => (i.val + 1 : ZMod 7)
        point_injective := by decide
        point_nonzero := by decide }
    let inps : Fin 3 → DKGPartyInput params := fun j =>
      ⟨(j.val + 1 : ZMod 7), fun _ => 0, 0⟩
    let S : Finset (Fin 3) := Finset.univ
    let H₁ : Fin 3 → Unit → (S → NonceCommitment (ZMod 7)) → ZMod 7 := fun _ _ _ => 1
    let H₂ : ZMod 7 → ZMod 7 → Unit → ZMod 7 := fun _ _ _ => 1
    let nonces : S → SigningNonce 7 := fun _ => ⟨1, 0⟩
    let commits : S → NonceCommitment (ZMod 7) := fun l => nonceCommit (1 : ZMod 7) (nonces l)
    let pk := dkgGroupPublicKey (1 : ZMod 7) inps
    let z : S → ZMod 7 := fun l =>
      frostResponseShare params H₁ H₂ pk () commits l (nonces l)
        (dkgSigningShare params inps l.1)
    let R : S → ZMod 7 := fun l => frostSignerCommitment H₁ () commits l
    let T₁ : Finset S := {⟨0, by decide⟩, ⟨1, by decide⟩}
    let T₂ : Finset S := {⟨1, by decide⟩, ⟨2, by decide⟩}
    let t₁ : PartialTranscript S (ZMod 7) 7 := ⟨T₁, ∑ l ∈ T₁, R l, ∑ l ∈ T₁, z l⟩
    let t₂ : PartialTranscript S (ZMod 7) 7 := ⟨T₂, ∑ l ∈ T₂, R l, ∑ l ∈ T₂, z l⟩
    let tNaive := PartialTranscript.mergeDisjoint t₁ t₂
    tNaive.contributors = Finset.univ ∧
      ¬eddsaVerify (1 : ZMod 7) H₂ pk (tNaive.aggCommitment, tNaive.aggResponse) () := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  dsimp only
  let params : Shamir.Params (ZMod 7) (Fin 3) :=
    { threshold := 2
      threshold_lt_card := by decide
      point := fun i => (i.val + 1 : ZMod 7)
      point_injective := by decide
      point_nonzero := by decide }
  let inps : Fin 3 → DKGPartyInput params := fun j => ⟨(j.val + 1 : ZMod 7), fun _ => 0, 0⟩
  let S : Finset (Fin 3) := Finset.univ
  let H₁ : Fin 3 → Unit → (S → NonceCommitment (ZMod 7)) → ZMod 7 := fun _ _ _ => 1
  let H₂ : ZMod 7 → ZMod 7 → Unit → ZMod 7 := fun _ _ _ => 1
  let nonces : S → SigningNonce 7 := fun _ => ⟨1, 0⟩
  let commits : S → NonceCommitment (ZMod 7) := fun l => nonceCommit (1 : ZMod 7) (nonces l)
  let pk := dkgGroupPublicKey (1 : ZMod 7) inps
  let z : S → ZMod 7 := fun l =>
    frostResponseShare params H₁ H₂ pk () commits l (nonces l)
      (dkgSigningShare params inps l.1)
  let R : S → ZMod 7 := fun l => frostSignerCommitment H₁ () commits l
  let l0 : S := ⟨0, by decide⟩
  let l1 : S := ⟨1, by decide⟩
  let l2 : S := ⟨2, by decide⟩
  let T₁ : Finset S := {l0, l1}
  let T₂ : Finset S := {l1, l2}
  refine ⟨?_, ?_⟩
  · ext ⟨x, hx⟩
    fin_cases x <;> simp [PartialTranscript.mergeDisjoint]
  · rw [eddsaVerify_iff]
    have hS : Shamir.authorized params S := Shamir.authorized_univ params
    have hsk : ∀ l : Fin 3, dkgSigningShare params inps l = 6 := by
      intro l
      rw [dkg_signingShare_eq_shamir_sum]
      have htail : (∑ j : Fin 3, (inps j).tailCoeffs) = 0 := by
        ext k
        simp [inps]
      rw [htail, Shamir.share_zero_randomness, dkgGroupSecret_eq]
      simp only [inps, Fin.sum_univ_three]
      decide
    have hlam1 : frostLagrangeCoeff params S l1 ≠ 0 := by
      rw [frostLagrangeCoeff_eq]
      refine Shamir.Polynomial.lagrangeWeightAtZero_ne_zero ?_ ?_ l1
      · intro a b hab
        exact Subtype.ext (params.point_injective hab)
      · intro a
        exact params.point_nonzero a.1
    have hsum_ver : (∑ l : S, z l) • (1 : ZMod 7) = (∑ l : S, R l) + (1 : ZMod 7) • pk := by
      have h := frost_end_to_end_dkg_signing_verifies_eddsa params (1 : ZMod 7) inps hS H₁ H₂ ()
        nonces
      dsimp only at h
      rw [frostAggregateSignature_eq, eddsaVerify_iff, frostGroupCommitment_eq] at h
      exact h
    have hT1_z : ∑ l ∈ T₁, z l = z l0 + z l1 := Finset.sum_pair (by decide : l0 ≠ l1)
    have hT2_z : ∑ l ∈ T₂, z l = z l1 + z l2 := Finset.sum_pair (by decide : l1 ≠ l2)
    have hT1_R : ∑ l ∈ T₁, R l = R l0 + R l1 := Finset.sum_pair (by decide : l0 ≠ l1)
    have hT2_R : ∑ l ∈ T₂, R l = R l1 + R l2 := Finset.sum_pair (by decide : l1 ≠ l2)
    have huniv : (Finset.univ : Finset S) = {l0, l1, l2} := by
      ext ⟨x, hx⟩
      fin_cases x <;> simp [l0, l1, l2]
    have hsum_all_z : (∑ l : S, z l) = z l0 + z l1 + z l2 := by
      rw [huniv, Finset.sum_insert (by decide : l0 ∉ ({l1, l2} : Finset S)),
        Finset.sum_pair (by decide : l1 ≠ l2)]
      ring
    have hsum_all_R : (∑ l : S, R l) = R l0 + R l1 + R l2 := by
      rw [huniv, Finset.sum_insert (by decide : l0 ∉ ({l1, l2} : Finset S)),
        Finset.sum_pair (by decide : l1 ≠ l2)]
      ring
    have h1_ver : z l1 = R l1 + frostLagrangeCoeff params S l1 * 6 := by
      have h := frost_partialVerify_complete params (1 : ZMod 7) H₁ H₂ pk () commits l1
        (nonces l1) (dkgSigningShare params inps l1.1) rfl
      rw [frostPartialVerify_iff, frostChallenge_eq] at h
      have hsk1 : dkgSigningShare params inps l1.1 = 6 := hsk l1.1
      change z l1 • (1 : ZMod 7) =
        R l1 + (1 * frostLagrangeCoeff params S l1) • (dkgSigningShare params inps l1.1 • 1) at h
      rw [hsk1] at h
      simpa only [one_mul, smul_eq_mul, mul_one] using h
    intro heq
    change (∑ l ∈ T₁, z l + ∑ l ∈ T₂, z l) • (1 : ZMod 7) =
      (∑ l ∈ T₁, R l + ∑ l ∈ T₂, R l) + (1 : ZMod 7) • pk at heq
    simp only [smul_eq_mul, mul_one, one_mul] at heq hsum_ver
    rw [hT1_z, hT2_z, hT1_R, hT2_R] at heq
    rw [hsum_all_z, hsum_all_R] at hsum_ver
    have hzero : frostLagrangeCoeff params S l1 * 6 = 0 := by
      linear_combination heq - hsum_ver - h1_ver
    have h6 : (6 : ZMod 7) ≠ 0 := by decide
    exact mul_ne_zero hlam1 h6 hzero

/-- Repaired contributor-indexed gossip transcript (`main.tex:253`): maps each signer `l ∈ S` to
at most one verified partial contribution `(R_l, z_l)` so repeated gossip of overlapping subsets
never double-counts any signer. -/
@[ext]
structure GossipTranscript {Party : Type*} (S : Finset Party) (G : Type*) (q : ℕ) where
  /-- Partial map assigning each included signer `l ∈ S` its `(R_l, z_l)` contribution. -/
  entries : S → Option (G × ZMod q)

namespace GossipTranscript

section Algebra

variable {q : ℕ} {Party G : Type*}

/-- The set of signers currently represented in a `GossipTranscript`. -/
def contributors {S : Finset Party} (t : GossipTranscript S G q) : Finset S :=
  Finset.univ.filter fun l => (t.entries l).isSome

/-- Singleton `GossipTranscript` containing a single signer `l`'s contribution `(R_l, z_l)`. -/
def singleton [DecidableEq Party] {S : Finset Party} (l : S) (R_l : G) (z_l : ZMod q) :
    GossipTranscript S G q where
  entries := fun i => if i = l then some (R_l, z_l) else none

/-- Deduplicating union merge of two gossip transcripts (`main.tex:253` repaired): preserves
existing entries and inserts missing entries from `t₂` without double-counting overlaps. -/
def merge {S : Finset Party} (t₁ t₂ : GossipTranscript S G q) :
    GossipTranscript S G q where
  entries := fun l => (t₁.entries l).or (t₂.entries l)

/-- `GossipTranscript.merge` is idempotent. -/
theorem merge_idem {S : Finset Party} (t : GossipTranscript S G q) :
    merge t t = t := by
  ext l
  cases h : t.entries l <;> simp [merge, h]

/-- `GossipTranscript.merge` is associative. -/
theorem merge_assoc {S : Finset Party} (t₁ t₂ t₃ : GossipTranscript S G q) :
    merge (merge t₁ t₂) t₃ = merge t₁ (merge t₂ t₃) := by
  ext l
  cases h₁ : t₁.entries l <;> cases h₂ : t₂.entries l <;> cases h₃ : t₃.entries l <;>
    simp [merge, h₁, h₂, h₃]

/-- `GossipTranscript.merge` is commutative whenever `t₁` and `t₂` agree on overlapping signers. -/
theorem merge_comm_of_compatible {S : Finset Party} (t₁ t₂ : GossipTranscript S G q)
    (hcompat : ∀ l p₁ p₂, t₁.entries l = some p₁ → t₂.entries l = some p₂ → p₁ = p₂) :
    merge t₁ t₂ = merge t₂ t₁ := by
  ext l
  cases h₁ : t₁.entries l with
  | none =>
    cases h₂ : t₂.entries l <;> simp [merge, h₁, h₂]
  | some p₁ =>
    cases h₂ : t₂.entries l with
    | none => simp [merge, h₁, h₂]
    | some p₂ =>
      simp [merge, h₁, h₂, hcompat l p₁ p₂ h₁ h₂]

/-- Merging two gossip transcripts takes the exact union of their contributor sets. -/
theorem contributors_merge [DecidableEq Party] {S : Finset Party}
    (t₁ t₂ : GossipTranscript S G q) :
    (merge t₁ t₂).contributors = t₁.contributors ∪ t₂.contributors := by
  ext l
  simp only [contributors, merge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  cases h₁ : t₁.entries l <;> cases h₂ : t₂.entries l <;> simp [h₁, h₂]

/-- Aggregate a deduplicated `GossipTranscript` into a `PartialTranscript` by summing each
included contributor once. -/
def toPartialTranscript [AddCommMonoid G] {S : Finset Party} (t : GossipTranscript S G q) :
    PartialTranscript S G q where
  contributors := t.contributors
  aggCommitment := ∑ l ∈ t.contributors, (t.entries l).elim 0 Prod.fst
  aggResponse := ∑ l ∈ t.contributors, (t.entries l).elim 0 Prod.snd

end Algebra

section Verification

variable {q : ℕ} [Fact q.Prime] {Party G M : Type*} [Fintype Party]
  [AddCommGroup G] [Module (ZMod q) G]

/-- All entries stored in a `GossipTranscript` match `commits` and pass `frostPartialVerify`. -/
def AllValid (params : Shamir.Params (ZMod q) Party) (g : G) {S : Finset Party}
    (H₁ : Party → M → (S → NonceCommitment G) → ZMod q)
    (H₂ : G → G → M → ZMod q) (pk : G) (m : M) (commits : S → NonceCommitment G)
    (pkShare : S → G) (t : GossipTranscript S G q) : Prop :=
  ∀ l p, t.entries l = some p →
    p.1 = frostSignerCommitment H₁ m commits l ∧
      frostPartialVerify params g H₁ H₂ pk m commits l (pkShare l) p.2

/-- Deduplicating merge preserves `AllValid` under arbitrary overlapping contributor sets. -/
theorem merge_allValid (params : Shamir.Params (ZMod q) Party) (g : G) {S : Finset Party}
    (H₁ : Party → M → (S → NonceCommitment G) → ZMod q)
    (H₂ : G → G → M → ZMod q) (pk : G) (m : M) (commits : S → NonceCommitment G)
    (pkShare : S → G) (t₁ t₂ : GossipTranscript S G q)
    (h₁ : AllValid params g H₁ H₂ pk m commits pkShare t₁)
    (h₂ : AllValid params g H₁ H₂ pk m commits pkShare t₂) :
    AllValid params g H₁ H₂ pk m commits pkShare (merge t₁ t₂) := by
  intro l p hp
  simp only [merge] at hp
  cases he : t₁.entries l with
  | none =>
    rw [he] at hp
    exact h₂ l p hp
  | some p₁ =>
    rw [he] at hp
    simp only [Option.or] at hp
    cases hp
    exact h₁ l p he

/-- Every `AllValid` deduplicated gossip transcript aggregates to a valid `PartialTranscript`
(and therefore verifies under standard EdDSA once `contributors = Finset.univ`). -/
theorem toPartialTranscript_valid (params : Shamir.Params (ZMod q) Party) (g : G)
    {S : Finset Party} (H₁ : Party → M → (S → NonceCommitment G) → ZMod q)
    (H₂ : G → G → M → ZMod q) (pk : G) (m : M) (commits : S → NonceCommitment G)
    (pkShare : S → G) (t : GossipTranscript S G q)
    (hval : AllValid params g H₁ H₂ pk m commits pkShare t) :
    PartialTranscript.Valid params g H₁ H₂ pk m commits pkShare t.toPartialTranscript := by
  refine ⟨?_, ?_⟩
  · dsimp only [toPartialTranscript]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [contributors, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    cases he : t.entries l with
    | none =>
      rw [he] at hl
      simp at hl
    | some p => exact (hval l p he).1
  · dsimp only [toPartialTranscript]
    rw [Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [contributors, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    cases he : t.entries l with
    | none =>
      rw [he] at hl
      simp at hl
    | some p =>
      obtain ⟨hR, hz⟩ := hval l p he
      dsimp only [Option.elim]
      rw [← mul_smul, hR]
      exact (frostPartialVerify_iff ..).mp hz

end Verification

end GossipTranscript

/-! ### 3. Verification Work and Randomized Gossip Broadcast Bounds (`main.tex:241–250`) -/

section ComplexityBounds

/-- Naive all-to-all signature verification work (`main.tex:241`): `n` participants each
verifying `n` individual shares perform `n²` verification checks in total. -/
theorem naive_all_to_all_verification_ops (n : ℕ) :
    ∑ _ : Fin n, n = n ^ 2 := by
  simp [sq]

/-- Expected number of broadcasts in a single round of Protocol 3 (`main.tex:243, 250`) when
`k` participants hold full transcripts and each independently broadcasts with probability
`2 / n`. -/
noncomputable def expectedBroadcastsPerRound (n k : ℕ) : ℝ :=
  (k : ℝ) * (2 / (n : ℝ))

/-- When all `n ≥ 1` participants hold a full transcript, the expected number of broadcasts in a
single round is exactly `2`. -/
theorem expectedBroadcastsPerRound_self {n : ℕ} (hn : n ≠ 0) :
    expectedBroadcastsPerRound n n = 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  dsimp only [expectedBroadcastsPerRound]
  field_simp [hn']

/-- In any round with `k ≤ n` ready participants, the expected number of broadcasts is at most
`2`. -/
theorem expectedBroadcastsPerRound_le_two {n k : ℕ} (hkn : k ≤ n) :
    expectedBroadcastsPerRound n k ≤ 2 := by
  dsimp only [expectedBroadcastsPerRound]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hk' : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn
    calc (k : ℝ) * (2 / (n : ℝ)) ≤ (n : ℝ) * (2 / (n : ℝ)) := by gcongr
      _ = 2 := by field_simp [hn0.ne']

/-- Over `R` rounds with `ready r ≤ n` ready participants in round `r`, the expected cumulative
number of broadcasts is at most `2 R`. -/
theorem expected_total_broadcasts_le (n R : ℕ) (ready : Fin R → ℕ)
    (hready : ∀ r, ready r ≤ n) :
    (∑ r : Fin R, expectedBroadcastsPerRound n (ready r)) ≤ 2 * (R : ℝ) := by
  calc (∑ r : Fin R, expectedBroadcastsPerRound n (ready r))
      ≤ ∑ _ : Fin R, (2 : ℝ) := Finset.sum_le_sum fun r _ =>
        expectedBroadcastsPerRound_le_two (hready r)
    _ = 2 * (R : ℝ) := by simp [mul_comm]

/-- Single-round no-broadcast probability bound (`main.tex:243, 250`): when `n ≥ 2` participants
independently broadcast with probability `2 / n`, the probability `(1 - 2 / n)^n` that none
broadcasts is at most `e^(-2)`. -/
theorem no_broadcast_single_round_le_exp_neg_two {n : ℕ} (hn : 2 ≤ n) :
    (1 - 2 / (n : ℝ)) ^ n ≤ Real.exp (-2) := by
  have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num) hn2
  have hnonneg : 0 ≤ 1 - 2 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn0]
    exact hn2
  have hstep : 1 - 2 / (n : ℝ) ≤ Real.exp (-(2 / (n : ℝ))) := by
    have h := Real.add_one_le_exp (-(2 / (n : ℝ)))
    linarith
  calc (1 - 2 / (n : ℝ)) ^ n
      ≤ (Real.exp (-(2 / (n : ℝ)))) ^ n := pow_le_pow_left₀ hnonneg hstep n
    _ = Real.exp ((n : ℝ) * (-(2 / (n : ℝ)))) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (-2) := by
        congr 1
        field_simp [hn0.ne']

/-- Lower bound on single-round broadcast termination probability (`main.tex:243, 250`): for
`n ≥ 2`, at least one ready participant broadcasts in a given round with probability at least
`1 - e^(-2)`. -/
theorem broadcast_occurs_single_round_ge {n : ℕ} (hn : 2 ≤ n) :
    1 - Real.exp (-2) ≤ 1 - (1 - 2 / (n : ℝ)) ^ n := by
  linarith [no_broadcast_single_round_le_exp_neg_two hn]

/-- Multi-round no-broadcast failure bound (`main.tex:243`): over `R` independent rounds with
`n ≥ 2` ready participants, the probability of zero broadcasts is at most `e^(-2 R)`. -/
theorem no_broadcast_multi_round_le_exp {n : ℕ} (hn : 2 ≤ n) (R : ℕ) :
    ((1 - 2 / (n : ℝ)) ^ n) ^ R ≤ Real.exp (-(2 * (R : ℝ))) := by
  have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num) hn2
  have hnonneg : 0 ≤ (1 - 2 / (n : ℝ)) ^ n := by
    refine pow_nonneg ?_ n
    rw [sub_nonneg, div_le_one hn0]
    exact hn2
  calc ((1 - 2 / (n : ℝ)) ^ n) ^ R
      ≤ (Real.exp (-2)) ^ R :=
        pow_le_pow_left₀ hnonneg (no_broadcast_single_round_le_exp_neg_two hn) R
    _ = Real.exp ((R : ℝ) * (-2)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (-(2 * (R : ℝ))) := by ring_nf

/-- High-probability termination in `O(c log n)` rounds (`main.tex:243`): for `n ≥ 2`, success
parameter `c ≥ 4`, and `R ≥ c ln n` rounds, the no-broadcast failure probability is at most
`n^(-2 c) ≤ n^(-8)`. -/
theorem no_broadcast_log_rounds_le_inv_rpow {n R : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 4 ≤ c)
    (hR : c * Real.log (n : ℝ) ≤ (R : ℝ)) :
    ((1 - 2 / (n : ℝ)) ^ n) ^ R ≤ (n : ℝ) ^ (-(2 * c)) ∧
      (n : ℝ) ^ (-(2 * c)) ≤ (n : ℝ) ^ (-(8 : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
  refine ⟨?_, ?_⟩
  · calc ((1 - 2 / (n : ℝ)) ^ n) ^ R
        ≤ Real.exp (-(2 * (R : ℝ))) := no_broadcast_multi_round_le_exp hn R
      _ ≤ Real.exp (-(2 * c) * Real.log (n : ℝ)) := by
          apply Real.exp_le_exp.mpr
          nlinarith
      _ = (n : ℝ) ^ (-(2 * c)) := by
          rw [Real.rpow_def_of_pos hn0, mul_comm]
  · exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)

/-- Expected broadcast communication bound (`main.tex:243`): for `n ≥ 3` (so `ln n ≥ 1`),
`c ≥ 4`, and `R ≤ c ln n + 1` rounds, the expected cumulative broadcasts `2 R` satisfy
`2 R ≤ 4 c (ln n)² = O(c log² n)`. -/
theorem expected_broadcasts_log_rounds_le_log_sq {n R : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : 4 ≤ c)
    (hR : (R : ℝ) ≤ c * Real.log (n : ℝ) + 1) :
    2 * (R : ℝ) ≤ 4 * c * (Real.log (n : ℝ)) ^ 2 := by
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) := by
      have h3 : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hlog_sq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
  have h1_le : (1 : ℝ) ≤ c * (Real.log (n : ℝ)) ^ 2 := by nlinarith
  nlinarith

end ComplexityBounds

end Papers.arxiv_2310_04898
