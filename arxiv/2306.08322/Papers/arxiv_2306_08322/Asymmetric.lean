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

public import CslibFrontier.Crypto.Computational.ElGamal.ExplicitCoin
public import CslibFrontier.Crypto.Computational.Encryption.Deterministic
public import Papers.arxiv_2306_08322.Defs
import CslibFrontier.Languages.Probabilistic.Semantics
import Mathlib.Data.ZMod.Units

/-!
# Asymmetric Outsourced Cloud Data Storage (`arXiv:2306.08322`, Sections 1, 3, and 4)

Correctness, honest-but-curious CSP chosen-plaintext analysis, deterministic public-key
vulnerability, and randomized ElGamal repair for the asymmetric outsourced cloud storage model of
Gupta, Saxena, and Singh (`arXiv:2306.08322`, `main.tex`,
Sections 1, 3, and 4, Eqs. (4)–(6)).

## Main results

- `Papers.arxiv_2306_08322.multiOwnerPKE_correct` and
  `Papers.arxiv_2306_08322.multiOwnerAsymDecrypt_eq_some`: end-to-end correctness of the
  `n`-owner / `m`-user asymmetric outsourced cloud storage protocol under any correct
  `Cslib.Crypto.PKE` scheme and routing map `target : Fin n → Fin m` (`main.tex:235, 238`,
  Eqs. (4)–(6)).
- `Papers.arxiv_2306_08322.multiOwnerPKE_eval_cpaExperiment`: the honest-but-curious CSP's
  chosen-plaintext experiment observes only the public-key marginal.
- `Papers.arxiv_2306_08322.deterministicAsymmetric_csp_cpa_advantage_one`,
  `Papers.arxiv_2306_08322.multiOwnerDeterministicAsymmetric_csp_cpa_advantage_one`, and
  `Papers.arxiv_2306_08322.asymptotic_deterministicAsymmetric_not_indcpa`: any correct
  deterministic public-key scheme (as written literally in Eq. (5), `main.tex:238, 271-275`)
  suffers chosen-plaintext distinguishing advantage `1` against an honest-but-curious CSP holding
  the public keys, and fails asymptotic IND-CPA security.
- `Papers.arxiv_2306_08322.elGamalCloudPKE`,
  `Papers.arxiv_2306_08322.elGamalMultiOwnerCloud_correct`,
  `Papers.arxiv_2306_08322.elGamalCloudPKE_nondeterministic`, and
  `Papers.arxiv_2306_08322.asymmetricCloud_nonvacuity_witness`: concrete non-degenerate
  randomized ElGamal cloud storage repair (`Cslib.Crypto.elGamalExplicitCoinPKE`) and concrete
  deterministic vulnerability witness (`unitMulDetScheme`).
-/

public section

namespace Papers.arxiv_2306_08322

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Probability
open Turing.MultiTapeTM

/-! ## Multi-Owner / Multi-User Asymmetric Cloud Storage Correctness (`main.tex:235, 238`) -/

section MultiOwnerPKE

variable {D PK SK C : Type}

/-- A tuple `(pks, sks)` belongs to the support of `(multiOwnerPKE E target).keyGen` iff each user
`j : Fin m` holds a matched key pair `(pks j, sks j)` in the support of `E.keyGen`. -/
theorem mem_support_multiOwnerPKE_keyGen_iff {n m : ℕ} (E : PKE PK SK D C)
    (target : Fin n → Fin m) (pks : Fin m → PK) (sks : Fin m → SK) :
    (pks, sks) ∈ (ProbComp.eval (multiOwnerPKE E target).keyGen).support ↔
      ∀ j : Fin m, (pks j, sks j) ∈ (ProbComp.eval E.keyGen).support := by
  simp only [multiOwnerPKE_keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, ProbComp.mem_support_pi_iff]
  constructor
  · rintro ⟨pairs, hpairs, hEq⟩ j
    have h1 : (fun k ↦ (pairs k).1) = pks := (congrArg Prod.fst hEq).symm
    have h2 : (fun k ↦ (pairs k).2) = sks := (congrArg Prod.snd hEq).symm
    have hpair : pairs j = (pks j, sks j) :=
      Prod.ext (congrFun h1 j) (congrFun h2 j)
    rw [← hpair]
    exact hpairs j
  · intro h
    exact ⟨fun j ↦ (pks j, sks j), h, rfl⟩

/-- Per-owner decryption correctness in the three-entity asymmetric outsourced cloud model
(`main.tex:235, 238`): for any supported user key pairs and honest stored ciphertexts relayed by
the honest-but-curious CSP, target user `target i` recovers `some (data i)`. -/
theorem multiOwnerAsymDecrypt_eq_some {n m : ℕ} {E : PKE PK SK D C} (hE : E.Correct)
    (target : Fin n → Fin m) {pks : Fin m → PK} {sks : Fin m → SK}
    (hkeys : (pks, sks) ∈ (ProbComp.eval (multiOwnerPKE E target).keyGen).support)
    (data : Fin n → D) {stored : Fin n → C}
    (hstored : stored ∈ (ProbComp.eval ((multiOwnerPKE E target).encrypt pks data)).support)
    (i : Fin n) :
    multiOwnerAsymDecrypt E target sks (cspStoreAndForward stored) i = some (data i) := by
  have hk : (pks (target i), sks (target i)) ∈ (ProbComp.eval E.keyGen).support :=
    (mem_support_multiOwnerPKE_keyGen_iff E target pks sks).mp hkeys (target i)
  have hc : stored i ∈ (ProbComp.eval (E.encrypt (pks (target i)) (data i))).support := by
    rw [multiOwnerPKE_encrypt, ProbComp.mem_support_pi_iff] at hstored
    exact hstored i
  rw [multiOwnerAsymDecrypt_eq, cspStoreAndForward_eq]
  exact hE (pks (target i), sks (target i)) hk (data i) (stored i) hc

/-- End-to-end correctness of `multiOwnerPKE E target`: whenever the base public-key encryption
scheme `E` satisfies `PKE.Correct`, the `n`-owner / `m`-user outsourced cloud storage scheme
satisfies `PKE.Correct` (`main.tex:235, 238`, Eqs. (4)–(6)). -/
theorem multiOwnerPKE_correct {n m : ℕ} {E : PKE PK SK D C} (hE : E.Correct)
    (target : Fin n → Fin m) :
    (multiOwnerPKE E target).Correct := by
  intro keys hkeys data stored hstored
  refine multiOwnerPKE_decrypt_eq_some E target keys.2 stored data fun i ↦ ?_
  simpa only [multiOwnerAsymDecrypt_eq, cspStoreAndForward_eq] using
    multiOwnerAsymDecrypt_eq_some hE target hkeys data hstored i

/-- The honest-but-curious CSP's chosen-plaintext experiment on `multiOwnerPKE E target` depends
only on the public-key marginal of `multiOwnerPKE.keyGen`, never on the users' private keys
(direct specialization of `Cslib.Crypto.PKE.eval_cpaExperiment`). -/
theorem multiOwnerPKE_eval_cpaExperiment {σ : Type} {n m : ℕ} (E : PKE PK SK D C)
    (target : Fin n → Fin m)
    (valid : (Fin m → PK) → (Fin n → D) → (Fin n → D) → Bool)
    (A : TwoStage (Fin m → PK) (MessagePair (Fin n → D)) (Fin n → C) Bool σ) (b : Bool) :
    ProbComp.eval ((multiOwnerPKE E target).cpaExperiment valid A b) =
      Game.withSetup ((ProbComp.eval (multiOwnerPKE E target).keyGen).map Prod.fst)
        (lrExperiment valid (multiOwnerPKE E target).encrypt A b) :=
  PKE.eval_cpaExperiment (multiOwnerPKE E target) valid A b

end MultiOwnerPKE

/-! ## Deterministic Asymmetric Vulnerability against an Honest-but-Curious CSP
(`main.tex:73, 238, 271-275`, Eq. (5)) -/

/-- **Deterministic public-key encryption fails chosen-plaintext confidentiality against an
honest-but-curious CSP** (`main.tex:73, 238, 271-275`, Eq. (5)): for any correct deterministic
asymmetric cloud scheme `A` and any two distinct admissible plaintexts `d₀ ≠ d₁`, the public-key
re-encryption adversary `A.toPKE.detAdversary d₀ d₁` achieves chosen-plaintext advantage `1`. -/
theorem deterministicAsymmetric_csp_cpa_advantage_one {D PK SK C : Type} [BEq C] [LawfulBEq C]
    (A : DeterministicAsymmetricCloudScheme D PK SK C) (valid : PK → D → D → Bool)
    {d₀ d₁ : D} (hd : d₀ ≠ d₁)
    (hvalid : ∀ keys ∈ (ProbComp.eval A.keyGen).support, valid keys.1 d₀ d₁ = true) :
    Experiment.advantage
      (A.toPKE.cpaExperiment valid (A.toPKE.detAdversary d₀ d₁) false)
      (A.toPKE.cpaExperiment valid (A.toPKE.detAdversary d₀ d₁) true) = 1 :=
  PKE.advantage_cpaExperiment_detAdversary A.toPKE valid
    (by simpa only [DeterministicAsymmetricCloudScheme.toPKE_keyGen] using hvalid)
    (fun keys _ ↦ ⟨A.encrypt d₀ keys.1, by
      simp only [DeterministicAsymmetricCloudScheme.toPKE_encrypt, ProbComp.eval_pure]⟩)
    (fun keys hkeys _ hc₁ ↦ A.toPKE_correct.notMem_support_encrypt hd hkeys hc₁)

/-- Multi-owner lift of deterministic asymmetric CSP vulnerability: in the `n`-owner / `m`-user
cloud storage scheme built from any deterministic asymmetric scheme `A`, an honest-but-curious
CSP knowing the public keys distinguishes any two distinct admissible dataset tuples `d₀ ≠ d₁`
with advantage `1`. -/
theorem multiOwnerDeterministicAsymmetric_csp_cpa_advantage_one {D PK SK C : Type}
    {n m : ℕ} [BEq (Fin n → C)] [LawfulBEq (Fin n → C)]
    (A : DeterministicAsymmetricCloudScheme D PK SK C) (target : Fin n → Fin m)
    (valid : (Fin m → PK) → (Fin n → D) → (Fin n → D) → Bool)
    {d₀ d₁ : Fin n → D} (hd : d₀ ≠ d₁)
    (hvalid : ∀ keys ∈ (ProbComp.eval (multiOwnerPKE A.toPKE target).keyGen).support,
      valid keys.1 d₀ d₁ = true) :
    Experiment.advantage
      ((multiOwnerPKE A.toPKE target).cpaExperiment valid
        ((multiOwnerPKE A.toPKE target).detAdversary d₀ d₁) false)
      ((multiOwnerPKE A.toPKE target).cpaExperiment valid
        ((multiOwnerPKE A.toPKE target).detAdversary d₀ d₁) true) = 1 := by
  have hcorr : (multiOwnerPKE A.toPKE target).Correct :=
    multiOwnerPKE_correct A.toPKE_correct target
  refine PKE.advantage_cpaExperiment_detAdversary (multiOwnerPKE A.toPKE target) valid hvalid
    (fun keys _ ↦ ⟨fun i ↦ A.encrypt (d₀ i) (keys.1 (target i)), ?_⟩)
    (fun keys hkeys _ hc₁ ↦ hcorr.notMem_support_encrypt hd hkeys hc₁)
  simpa only [multiOwnerPKE_encrypt, DeterministicAsymmetricCloudScheme.toPKE_encrypt] using
    ProbComp.eval_pi_pure (fun i : Fin n ↦ A.encrypt (d₀ i) (keys.1 (target i)))

/-- Asymptotic impossibility of IND-CPA security for deterministic public-key encryption
(direct 1:1 recall of `Cslib.Crypto.Encryption.not_indcpaOn_of_deterministic`). -/
theorem asymptotic_deterministicAsymmetric_not_indcpa {Msg : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (decrypt : ℕ → List Bool → List Bool → Option Msg) {m₀ m₁ : ℕ → Msg} (n₀ : ℕ)
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, pk, msg⟩ ↦ encrypt n pk msg))
    (hm₀ : ComputableInPolyTime m₀ encUnary encMsg)
    (hm₁ : ComputableInPolyTime m₁ encUnary encMsg)
    (hcorrect : ∀ n, n₀ ≤ n → (PKE.mk (keyGen n) (encrypt n) (decrypt n)).Correct)
    (hm : ∀ n, n₀ ≤ n → m₀ n ≠ m₁ n)
    (hvalid : ∀ n, n₀ ≤ n → ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      valid n keys.1 (m₀ n) (m₁ n) = true)
    (hdet : ∀ n, n₀ ≤ n → ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∃ c, ProbComp.eval (encrypt n keys.1 (m₀ n)) = PMF.pure c) :
    ¬ Encryption.INDCPAOn valid encMsg keyGen encrypt :=
  Encryption.not_indcpaOn_of_deterministic decrypt n₀ hencrypt hm₀ hm₁ hcorrect hm hvalid hdet

/-! ## Concrete Non-Degenerate Witness: Deterministic Unit-Multiplication Scheme -/

/-- Non-degenerate deterministic asymmetric cloud scheme over `ZMod q` (`[NeZero q]`): key pairs are
`(u, u⁻¹)` drawn uniformly from `(ZMod q)ˣ`, encryption multiplies by `u`, and decryption
multiplies by `u⁻¹`. For `q = 7`, there are `6` key pairs (`4` with `pk ≠ sk`) and `7` messages. -/
noncomputable def unitMulDetScheme (q : ℕ) [NeZero q] :
    DeterministicAsymmetricCloudScheme (ZMod q) (ZMod q)ˣ (ZMod q)ˣ (ZMod q) where
  keyGen := do
    let u ← ProbComp.uniform (ZMod q)ˣ
    return (u, u⁻¹)
  encrypt d pk := (pk : ZMod q) * d
  decrypt c sk := (sk : ZMod q) * c
  decrypt_encrypt pk sk hkeys d := by
    have hmem : (pk, sk) ∈
        (ProbComp.eval (ProbComp.uniform (ZMod q)ˣ >>= fun u ↦ pure (u, u⁻¹))).support := hkeys
    rw [ProbComp.mem_support_eval_uniform_bind_pure] at hmem
    obtain ⟨u, hu⟩ := hmem
    have hpk : pk = u := (congrArg Prod.fst hu).symm
    have hsk : sk = u⁻¹ := (congrArg Prod.snd hu).symm
    rw [hpk, hsk, ← mul_assoc]
    simp

/-- Concrete deterministic CSP vulnerability witness on `unitMulDetScheme 7`: the honest-but-curious
CSP achieves chosen-plaintext advantage `1` on distinct messages `1, 2 : ZMod 7`. -/
theorem unitMulDetScheme_csp_advantage_one :
    Experiment.advantage
      ((unitMulDetScheme 7).toPKE.cpaExperiment (fun _ _ _ ↦ true)
        ((unitMulDetScheme 7).toPKE.detAdversary (1 : ZMod 7) (2 : ZMod 7)) false)
      ((unitMulDetScheme 7).toPKE.cpaExperiment (fun _ _ _ ↦ true)
        ((unitMulDetScheme 7).toPKE.detAdversary (1 : ZMod 7) (2 : ZMod 7)) true) = 1 :=
  deterministicAsymmetric_csp_cpa_advantage_one (unitMulDetScheme 7) (fun _ _ _ ↦ true)
    (by decide) (fun _ _ ↦ rfl)

/-! ## Concrete Randomized Repair: ElGamal Outsourced Cloud Storage -/

/-- Randomized ElGamal public-key encryption over `ZMod q` (`[NeZero q]`) with generator `g`,
directly reusing `Cslib.Crypto.elGamalExplicitCoinPKE`. -/
noncomputable def elGamalCloudPKE (q : ℕ) [NeZero q] (g : ZMod q) :
    PKE (ZMod q) (ZMod q) (ZMod q) (ZMod q × ZMod q) :=
  (elGamalExplicitCoinPKE (G := ZMod q) q g).toPKE

/-- `elGamalCloudPKE q g` satisfies canonical `Cslib.Crypto.PKE.Correct`. -/
theorem elGamalCloudPKE_correct (q : ℕ) [NeZero q] (g : ZMod q) :
    (elGamalCloudPKE q g).Correct :=
  elGamalExplicitCoinPKEWith_correct q g _

/-- Every pair `(α • g, α)` belongs to the support of `(elGamalCloudPKE q g).keyGen`. -/
theorem elGamalCloudPKE_keyGen_mem_support (q : ℕ) [NeZero q] (g : ZMod q) (α : ZMod q) :
    (α • g, α) ∈ (ProbComp.eval (elGamalCloudPKE q g).keyGen).support := by
  change (α • g, α) ∈
    (ProbComp.eval (ProbComp.uniform (ZMod q) >>= fun r ↦ pure (r • g, r))).support
  rw [ProbComp.mem_support_eval_uniform_bind_pure]
  exact ⟨α, rfl⟩

/-- The `n`-owner / `m`-user asymmetric outsourced cloud storage scheme instantiated with
randomized ElGamal satisfies full multi-owner `PKE.Correct`. -/
theorem elGamalMultiOwnerCloud_correct {n m : ℕ} (q : ℕ) [NeZero q] (g : ZMod q)
    (target : Fin n → Fin m) :
    (multiOwnerPKE (elGamalCloudPKE q g) target).Correct :=
  multiOwnerPKE_correct (elGamalCloudPKE_correct q g) target

/-- Randomized ElGamal encryption over `ZMod q` (`2 ≤ q`, `g = 1`) is genuinely non-deterministic:
for every public key `pk` and plaintext `d`, the ciphertext distribution is never a point mass
`PMF.pure c`, avoiding the deterministic CPA break of Eq. (5). -/
theorem elGamalCloudPKE_nondeterministic {q : ℕ} [NeZero q] (hq : 2 ≤ q) (pk d : ZMod q) :
    ∀ c : ZMod q × ZMod q,
      ProbComp.eval ((elGamalCloudPKE q 1).encrypt pk d) ≠ PMF.pure c := by
  have : Fact (1 < q) := ⟨by omega⟩
  have h01 : (0 : ZMod q) ≠ (1 : ZMod q) := zero_ne_one
  intro c hc
  have hmem : ∀ β : ZMod q,
      (β • (1 : ZMod q), β • pk + d) ∈
        (ProbComp.eval ((elGamalCloudPKE q 1).encrypt pk d)).support := fun β ↦ by
    change (β • (1 : ZMod q), β • pk + d) ∈
      (ProbComp.eval (ProbComp.uniform (ZMod q) >>= fun r ↦
        pure (r • (1 : ZMod q), r • pk + d))).support
    rw [ProbComp.mem_support_eval_uniform_bind_pure]
    exact ⟨β, rfl⟩
  have h0 := hmem 0
  have h1 := hmem 1
  rw [hc, PMF.mem_support_pure_iff] at h0 h1
  have hfst : (0 : ZMod q) = (1 : ZMod q) := by
    have h01' := congrArg Prod.fst (h0.trans h1.symm)
    simp only [zero_smul, one_smul] at h01'
    exact h01'
  exact h01 hfst

/-- Under `elGamalCloudPKE q 1` (`2 ≤ q`), a mismatched private key `sk' ≠ sk` fails to recover
the plaintext `d` from the honest ciphertext `(1, sk + d)` encrypted under `pk = sk • 1` —
contrasting with the unpaired universal quantifier written literally on `main.tex:238`. -/
theorem elGamalCloudPKE_mismatched_sk_fails {q : ℕ} [NeZero q] (sk sk' d : ZMod q)
    (hne : sk' ≠ sk) :
    ∃ ct ∈ (ProbComp.eval ((elGamalCloudPKE q 1).encrypt (sk • (1 : ZMod q)) d)).support,
      (elGamalCloudPKE q 1).decrypt sk' ct ≠ some d := by
  refine ⟨((1 : ZMod q) • (1 : ZMod q), (1 : ZMod q) • (sk • (1 : ZMod q)) + d), ?_, ?_⟩
  · change ((1 : ZMod q) • (1 : ZMod q), (1 : ZMod q) • (sk • (1 : ZMod q)) + d) ∈
      (ProbComp.eval (ProbComp.uniform (ZMod q) >>= fun r ↦
        pure (r • (1 : ZMod q), r • (sk • (1 : ZMod q)) + d))).support
    rw [ProbComp.mem_support_eval_uniform_bind_pure]
    exact ⟨1, rfl⟩
  · intro hdec
    have hval : (1 : ZMod q) • (sk • (1 : ZMod q)) + d - sk' • ((1 : ZMod q) • (1 : ZMod q)) = d :=
      Option.some.inj hdec
    simp only [smul_eq_mul, one_mul, mul_one] at hval
    have : sk = sk' := by
      have hsub := congrArg (fun x ↦ x - d) hval
      simp only [sub_self] at hsub
      have hsub' : sk - sk' = 0 := by
        simpa [add_sub_right_comm] using hsub
      exact sub_eq_zero.mp hsub'
    exact hne this.symm

/-- Concrete non-degenerate witness for asymmetric outsourced cloud storage (`3` owners, `2` users,
`ZMod 7`, `target := ![0, 1, 0]`): simultaneously establishes multi-owner ElGamal correctness,
non-determinism of randomized ElGamal encryption, and deterministic CPA advantage `1` on
`unitMulDetScheme 7`. -/
theorem asymmetricCloud_nonvacuity_witness :
    (multiOwnerPKE (elGamalCloudPKE 7 1) (![0, 1, 0] : Fin 3 → Fin 2)).Correct ∧
    (∀ (pk d : ZMod 7) (c : ZMod 7 × ZMod 7),
      ProbComp.eval ((elGamalCloudPKE 7 1).encrypt pk d) ≠ PMF.pure c) ∧
    Experiment.advantage
      ((unitMulDetScheme 7).toPKE.cpaExperiment (fun _ _ _ ↦ true)
        ((unitMulDetScheme 7).toPKE.detAdversary (1 : ZMod 7) (2 : ZMod 7)) false)
      ((unitMulDetScheme 7).toPKE.cpaExperiment (fun _ _ _ ↦ true)
        ((unitMulDetScheme 7).toPKE.detAdversary (1 : ZMod 7) (2 : ZMod 7)) true) = 1 :=
  ⟨elGamalMultiOwnerCloud_correct 7 1 ![0, 1, 0],
   elGamalCloudPKE_nondeterministic (by omega),
   unitMulDetScheme_csp_advantage_one⟩

end Papers.arxiv_2306_08322

end
