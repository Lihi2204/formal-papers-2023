module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan De Oliveira Nunes, Seoyeon Hwang,
   Sashidhar Jakkamsetti, Norrathep Rattanavipanon, Gene Tsudik, "PARseL: Towards a Verified
   Root-of-Trust over seL4", arXiv:2308.11921, https://arxiv.org/abs/2308.11921. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11921.SystemModel

/-!
# PARseL Security Analysis: Security Definition and 3-Case Proof

Formalizes Section 6 (`sec:security_analysis`, `main.tex:1017-1058`) of `arXiv:2308.11921`,
including:
* The **Security Definition** (`main.tex:1021-1033`) for a static root of trust for measurement of
  user-level processes;
* The 3-case **Security Argument** (`main.tex:1036-1058`, ending with $\qed$) wired directly to the
  verified `SP` runtime (`RuntimeSP.lean`) and `seL4`/PARseL transition system (`SystemModel.lean`):
  - **Case (1)**: *Loading the Right Software on the Wrong Device* (`main.tex:1041`);
  - **Case (2)**: *Loading the Wrong Software on the Right Device* (`main.tex:1044`);
  - **Case (3)**: *Loading the Wrong Software on the Wrong Device* (`main.tex:1047`);
* Instantiations for both asymmetric public-key (`EdDSA`, `sigWords = 8`) and symmetric shared-key
  (`HMAC-SHA256`, `sigWords = 4`) configurations (`main.tex:506-508, 686-697, 870`);
* An unconditional, concrete, non-degenerate 2-device / 2-process joint-hypothesis witness
  (`parsel_security_nonvacuity_witness`) and negative sharpness theorems proving the necessity of
  unique device keys (`case1_requires_unique_keys`) and collision-free boot hashing
  (`case2_requires_collision_free_hash`).

## Main definitions

* `Papers.arxiv_2308_11921.expectedDigest`: the verifier's expected digest
  `Hash(Chal ‖ pk ‖ Hash(ℬ))` for target binary `ℬ`.
* `Papers.arxiv_2308_11921.vrfAccepts`: verifier acceptance predicate for `(ℬ, chal, pk, σ)`
  against target prover `targetPrv`.
* `Papers.arxiv_2308_11921.AuthenticProcessOnDevice`: the Section 6 Security Definition target
  condition (isolated user-level process on `targetPrv` loaded with `ℬ` at boot, preserving
  W^X code integrity and attesting `(chal, pk)`).

## Main results

* `Papers.arxiv_2308_11921.security_case1_wrong_device`: Case (1) rejection of wrong-device
  attestations even with the expected binary `ℬ`.
* `Papers.arxiv_2308_11921.security_case2_wrong_software`: Case (2) rejection of wrong-binary
  attestations even on the right device `targetPrv`.
* `Papers.arxiv_2308_11921.security_case3_wrong_software_wrong_device`: Case (3) joint mismatch
  and rejection on wrong software and wrong device.
* `Papers.arxiv_2308_11921.parsel_security_completeness`,
  `Papers.arxiv_2308_11921.parsel_security_soundness`,
  `Papers.arxiv_2308_11921.parsel_satisfies_security_definition`: full bidirectional Section 6
  security characterization (completeness and soundness) wired to `parselLTS`.
* `Papers.arxiv_2308_11921.parsel_security_ed25519`,
  `Papers.arxiv_2308_11921.parsel_security_hmac`: concrete asymmetric and symmetric corollaries.
* `Papers.arxiv_2308_11921.parsel_security_nonvacuity_witness`: unconditional concrete witness
  satisfying all standing and local hypotheses simultaneously on 2 devices and 2 user processes.
* `Papers.arxiv_2308_11921.case1_requires_unique_keys`,
  `Papers.arxiv_2308_11921.case2_requires_collision_free_hash`: hypothesis-sharpness break tests.
-/

public section

namespace Papers.arxiv_2308_11921

open Cslib

/-- The digest `Hash(Chal ‖ pk ‖ Hash(ℬ))` computed by the verifier `Vrf` when checking an
attestation response `(σ, pk)` for expected binary `ℬ` and challenge `Chal`
(`main.tex:679-696`). -/
def expectedDigest {sigWords : ℕ} (crypto : CryptoOps sigWords)
    (hashBinary : Binary → ByteBlock 32) (expectedBin : Binary)
    (chalWords pkWords : Fin 4 → SeL4Word) : ByteBlock 32 :=
  crypto.hash (attestPayload (uintsToBytesBE chalWords) (uintsToBytesBE pkWords)
    (hashBinary expectedBin))

/-- Verifier acceptance predicate for `(expectedBin, chalWords, pkWords, sig)` under the target
prover's verification key `vk` (public key for EdDSA or shared secret key for HMAC,
`main.tex:506-508, 683-697`). -/
def vrfAccepts {VerifKey : Type*} {sigWords : ℕ}
    (verify : VerifKey → ByteBlock 32 → ByteBlock (8 * sigWords) → Bool)
    (crypto : CryptoOps sigWords) (hashBinary : Binary → ByteBlock 32)
    (vk : VerifKey) (expectedBin : Binary)
    (chalWords pkWords : Fin 4 → SeL4Word) (sig : ByteBlock (8 * sigWords)) : Prop :=
  verify vk (expectedDigest crypto hashBinary expectedBin chalWords pkWords) sig = true

/-- The Section 6 **Security Definition** (`main.tex:1021-1033`) target condition: there exists an
isolated user-level process `P` on the target device state `s` that was loaded at boot time with
the verifier-selected binary `ℬ` (retaining W^X and exact code integrity) and legitimately emitted
the attestation `(chalWords, pkWords, sig)` through `SP`. -/
def AuthenticProcessOnDevice {maxProcs sigWords : ℕ} (expectedBin : Binary)
    (chalWords pkWords : Fin 4 → SeL4Word) (sig : ByteBlock (8 * sigWords))
    (s : ParselDeviceState maxProcs sigWords) : Prop :=
  ∃ (pid : Fin maxProcs) (proc : UserProcState) (rec : AttestationRecord maxProcs sigWords),
    rec ∈ s.log ∧
    s.procs pid = some proc ∧
    rec.pid = pid ∧
    proc.bootBinary = expectedBin ∧
    proc.currentCode = expectedBin ∧
    Capability.writeCode ∉ proc.caps ∧
    proc.badge = pid.val ∧
    rec.chalWords = chalWords ∧
    rec.pkWords = pkWords ∧
    rec.sigBytes = sig

/-- **Section 6, Case (1): Loading the Right Software on the Wrong Device (`main.tex:1041`)**:
Suppose adversarial device `dAdv ≠ targetPrv` runs PARseL (reachable from `init (keyOf dAdv)`),
loads the expected binary `expectedBin`, and emits attestation record `rec`. Because device secret
keys are unique (`keyOf dAdv ≠ keyOf targetPrv`) and verification binds to `targetPrv`'s key,
`Vrf` refuses to accept `rec.sigBytes`. -/
theorem security_case1_wrong_device {DeviceId VerifKey : Type*} {maxProcs sigWords : ℕ}
    (crypto : CryptoOps sigWords) (hsig : sigWords ≤ seL4MsgMaxLength)
    (hashBinary : Binary → ByteBlock 32)
    (keyOf : DeviceId → ByteBlock 32)
    (verifKeyOf : DeviceId → VerifKey)
    (verify : VerifKey → ByteBlock 32 → ByteBlock (8 * sigWords) → Bool)
    {targetPrv dAdv : DeviceId} (hneDev : dAdv ≠ targetPrv)
    (hkeyInj : Function.Injective keyOf)
    (hkeyBind : ∀ d₁ d₂ k,
      verify (verifKeyOf targetPrv) d₁ (crypto.sign k d₂) = true → k = keyOf targetPrv)
    {sAdv : ParselDeviceState maxProcs sigWords}
    {actsAdv : List (ParselAction maxProcs sigWords)}
    (hreachAdv : (parselLTS crypto hashBinary).MTr (ParselDeviceState.init (keyOf dAdv))
      actsAdv sAdv)
    {rec : AttestationRecord maxProcs sigWords} (hrec : rec ∈ sAdv.log)
    (expectedBin : Binary) (chalWords pkWords : Fin 4 → SeL4Word) :
    ¬ vrfAccepts verify crypto hashBinary (verifKeyOf targetPrv) expectedBin
        chalWords pkWords rec.sigBytes := by
  have hinv := parselLTS_mtrInv crypto hsig hashBinary (keyOf dAdv)
    (ParselDeviceState.init (keyOf dAdv)) actsAdv sAdv hreachAdv
    (parselDeviceInv_init crypto hashBinary (keyOf dAdv))
  obtain ⟨proc, _, _, _, hsigEq⟩ := hinv.log_authentic rec hrec
  intro hacc
  unfold vrfAccepts at hacc
  rw [hsigEq] at hacc
  have hkEq := hkeyBind _ _ _ hacc
  exact hneDev (hkeyInj hkEq)

/-- **Section 6, Case (2): Loading the Wrong Software on the Right Device (`main.tex:1044`)**:
Suppose on the correct target device `targetPrv` (reachable from `init (keyOf targetPrv)`),
process `rec.pid` was loaded at boot with an incorrect/malicious binary `B_adv ≠ expectedBin`,
and `SP` emits `rec ∈ s.log`. Under collision-freeness of `hashBinary` and `crypto.hash` on the
relevant inputs plus digest-binding verification, `Vrf` refuses to accept `rec.sigBytes` for
`expectedBin`. -/
theorem security_case2_wrong_software {VerifKey : Type*} {maxProcs sigWords : ℕ}
    (crypto : CryptoOps sigWords) (hsig : sigWords ≤ seL4MsgMaxLength)
    (hashBinary : Binary → ByteBlock 32)
    (keyPrv : ByteBlock 32) (vkPrv : VerifKey)
    (verify : VerifKey → ByteBlock 32 → ByteBlock (8 * sigWords) → Bool)
    (hdigBind : ∀ d₁ d₂,
      verify vkPrv d₁ (crypto.sign keyPrv d₂) = true → d₁ = d₂)
    {s : ParselDeviceState maxProcs sigWords}
    {acts : List (ParselAction maxProcs sigWords)}
    (hreach : (parselLTS crypto hashBinary).MTr (ParselDeviceState.init keyPrv) acts s)
    {rec : AttestationRecord maxProcs sigWords} (hrec : rec ∈ s.log)
    {proc : UserProcState} (hproc : s.procs rec.pid = some proc)
    {expectedBin : Binary} (hneBin : proc.bootBinary ≠ expectedBin)
    (chalWords pkWords : Fin 4 → SeL4Word)
    (hnoBinCol : hashBinary proc.bootBinary = hashBinary expectedBin →
      proc.bootBinary = expectedBin)
    (hnoPayCol :
      crypto.hash (attestPayload (uintsToBytesBE rec.chalWords) (uintsToBytesBE rec.pkWords)
        (hashBinary proc.bootBinary)) =
      expectedDigest crypto hashBinary expectedBin chalWords pkWords →
      attestPayload (uintsToBytesBE rec.chalWords) (uintsToBytesBE rec.pkWords)
        (hashBinary proc.bootBinary) =
      attestPayload (uintsToBytesBE chalWords) (uintsToBytesBE pkWords)
        (hashBinary expectedBin)) :
    ¬ vrfAccepts verify crypto hashBinary vkPrv expectedBin chalWords pkWords rec.sigBytes := by
  have hinv := parselLTS_mtrInv crypto hsig hashBinary keyPrv
    (ParselDeviceState.init keyPrv) acts s hreach
    (parselDeviceInv_init crypto hashBinary keyPrv)
  obtain ⟨proc', hp', _, _, hsigEq⟩ := hinv.log_authentic rec hrec
  have hpeq : proc' = proc := Option.some.inj (hp'.symm.trans hproc)
  rw [hpeq] at hsigEq
  intro hacc
  unfold vrfAccepts at hacc
  rw [hsigEq] at hacc
  have hdigEq : expectedDigest crypto hashBinary expectedBin chalWords pkWords =
      crypto.hash (attestPayload (uintsToBytesBE rec.chalWords) (uintsToBytesBE rec.pkWords)
        (hashBinary proc.bootBinary)) :=
    hdigBind _ _ hacc
  have hpayEq := hnoPayCol hdigEq.symm
  have hmeasEq := (attestPayload_injective hpayEq).2.2
  exact hneBin (hnoBinCol hmeasEq)

/-- **Section 6, Case (3): Loading the Wrong Software on the Wrong Device (`main.tex:1047`)**:
When an adversary loads an incorrect binary `B_adv ≠ expectedBin` on a wrong device
`dAdv ≠ targetPrv`, both the secret key and the boot measurement mismatch, and `Vrf` refuses to
accept the response. -/
theorem security_case3_wrong_software_wrong_device {DeviceId VerifKey : Type*}
    {maxProcs sigWords : ℕ}
    (crypto : CryptoOps sigWords) (hsig : sigWords ≤ seL4MsgMaxLength)
    (hashBinary : Binary → ByteBlock 32)
    (keyOf : DeviceId → ByteBlock 32)
    (verifKeyOf : DeviceId → VerifKey)
    (verify : VerifKey → ByteBlock 32 → ByteBlock (8 * sigWords) → Bool)
    {targetPrv dAdv : DeviceId} (hneDev : dAdv ≠ targetPrv)
    (hkeyInj : Function.Injective keyOf)
    (hkeyBind : ∀ d₁ d₂ k,
      verify (verifKeyOf targetPrv) d₁ (crypto.sign k d₂) = true → k = keyOf targetPrv)
    {sAdv : ParselDeviceState maxProcs sigWords}
    {actsAdv : List (ParselAction maxProcs sigWords)}
    (hreachAdv : (parselLTS crypto hashBinary).MTr (ParselDeviceState.init (keyOf dAdv))
      actsAdv sAdv)
    {rec : AttestationRecord maxProcs sigWords} (hrec : rec ∈ sAdv.log)
    {proc : UserProcState} (hproc : sAdv.procs rec.pid = some proc)
    {expectedBin : Binary} (hneBin : proc.bootBinary ≠ expectedBin)
    (hnoBinCol : hashBinary proc.bootBinary = hashBinary expectedBin →
      proc.bootBinary = expectedBin)
    (chalWords pkWords : Fin 4 → SeL4Word) :
    keyOf dAdv ≠ keyOf targetPrv ∧
    sAdv.spState.mmap rec.pid ≠ hashBinary expectedBin ∧
    ¬ vrfAccepts verify crypto hashBinary (verifKeyOf targetPrv) expectedBin
        chalWords pkWords rec.sigBytes := by
  have hinv := parselLTS_mtrInv crypto hsig hashBinary (keyOf dAdv)
    (ParselDeviceState.init (keyOf dAdv)) actsAdv sAdv hreachAdv
    (parselDeviceInv_init crypto hashBinary (keyOf dAdv))
  have hmeas := (hinv.proc_wellFormed rec.pid proc hproc).2.2.2
  refine ⟨fun hk => hneDev (hkeyInj hk), ?_,
    security_case1_wrong_device crypto hsig hashBinary keyOf verifKeyOf verify hneDev hkeyInj
      hkeyBind hreachAdv hrec expectedBin chalWords pkWords⟩
  rw [hmeas]
  intro hcol
  exact hneBin (hnoBinCol hcol)

/-- **Section 6 Completeness (Forward Direction of `Security Definition`, `main.tex:1026-1033`)**:
If `targetPrv` is in a reachable runtime state with a live isolated user process `pid` that was
loaded at boot with `expectedBin`, then one runtime attestation step (`upRequestAttest`) produces
a signature `σ` that `Vrf` accepts and satisfies `AuthenticProcessOnDevice`. -/
theorem parsel_security_completeness {VerifKey : Type*} {maxProcs sigWords : ℕ}
    (crypto : CryptoOps sigWords) (hsig : sigWords ≤ seL4MsgMaxLength)
    (hashBinary : Binary → ByteBlock 32)
    (keyPrv : ByteBlock 32) (vkPrv : VerifKey)
    (verify : VerifKey → ByteBlock 32 → ByteBlock (8 * sigWords) → Bool)
    (hcomplete : ∀ digest, verify vkPrv digest (crypto.sign keyPrv digest) = true)
    {s : ParselDeviceState maxProcs sigWords}
    {acts : List (ParselAction maxProcs sigWords)}
    (hreach : (parselLTS crypto hashBinary).MTr (ParselDeviceState.init keyPrv) acts s)
    (hphase : s.phase = .runtime)
    {pid : Fin maxProcs} {proc : UserProcState} {expectedBin : Binary}
    (hproc : s.procs pid = some proc) (halive : proc.alive = true)
    (hbin : proc.bootBinary = expectedBin)
    (chalWords pkWords : Fin 4 → SeL4Word) :
    ∃ (sig : ByteBlock (8 * sigWords)) (s' : ParselDeviceState maxProcs sigWords),
      (parselLTS crypto hashBinary).Tr s (.upRequestAttest pid chalWords pkWords sig) s' ∧
      vrfAccepts verify crypto hashBinary vkPrv expectedBin chalWords pkWords sig ∧
      AuthenticProcessOnDevice expectedBin chalWords pkWords sig s' := by
  have hinv := parselLTS_mtrInv crypto hsig hashBinary keyPrv
    (ParselDeviceState.init keyPrv) acts s hreach
    (parselDeviceInv_init crypto hashBinary keyPrv)
  have hwf := hinv.proc_wellFormed pid proc hproc
  obtain ⟨sig, sp', hspTr, hfc⟩ :=
    spRuntimeLTS_exists_step crypto hsig s.spState pid chalWords pkWords
  rw [hinv.signKey_eq, hwf.2.2.2, hbin] at hfc
  let s' : ParselDeviceState maxProcs sigWords :=
    { s with
      spState := sp'
      log := ⟨pid, proc.badge, chalWords, pkWords, sig⟩ :: s.log }
  refine ⟨sig, s', ?_, ?_, ?_⟩
  · exact ⟨hphase, proc, sp', hproc, halive, hspTr, rfl⟩
  · unfold vrfAccepts expectedDigest
    rw [hfc]
    exact hcomplete _
  · refine ⟨pid, proc, ⟨pid, proc.badge, chalWords, pkWords, sig⟩,
      List.mem_cons_self, hproc, rfl, hbin, hwf.2.1.trans hbin, hwf.1, hwf.2.2.1, rfl, rfl, rfl⟩

/-- **Section 6 Soundness (Reverse Direction of `Security Definition` & `Security Argument` $\qed$,
`main.tex:1026-1058`)**:
In any reachable PARseL state `s` on `targetPrv`, assuming ideal unforgeability of `SP`'s
signatures under `vkPrv` (eliminated via computational EUF-CMA reduction in
`ComputationalSecurity.lean`) and collision-freeness of `hashBinary` and `crypto.hash` against
`expectedBin`, whenever `Vrf` accepts `(expectedBin, chalWords, pkWords, sig)`, there exists an
isolated user-level process `P` on `targetPrv` loaded at boot with `expectedBin` (preserving W^X
code integrity and unforgeable badge binding) that legitimately issued `(chalWords, pkWords, sig)`.
-/
theorem parsel_security_soundness {VerifKey : Type*} {maxProcs sigWords : ℕ}
    (crypto : CryptoOps sigWords) (hsig : sigWords ≤ seL4MsgMaxLength)
    (hashBinary : Binary → ByteBlock 32)
    (keyPrv : ByteBlock 32) (vkPrv : VerifKey)
    (verify : VerifKey → ByteBlock 32 → ByteBlock (8 * sigWords) → Bool)
    {s : ParselDeviceState maxProcs sigWords}
    {acts : List (ParselAction maxProcs sigWords)}
    (hreach : (parselLTS crypto hashBinary).MTr (ParselDeviceState.init keyPrv) acts s)
    {expectedBin : Binary} {chalWords pkWords : Fin 4 → SeL4Word}
    {sig : ByteBlock (8 * sigWords)}
    (hacc : vrfAccepts verify crypto hashBinary vkPrv expectedBin chalWords pkWords sig)
    (hunf : ∀ digest,
      verify vkPrv digest sig = true →
      ∃ rec ∈ s.log,
        rec.sigBytes = sig ∧
        crypto.hash (attestPayload (uintsToBytesBE rec.chalWords) (uintsToBytesBE rec.pkWords)
          (s.spState.mmap rec.pid)) = digest)
    (hnoPayCol : ∀ rec ∈ s.log,
      crypto.hash (attestPayload (uintsToBytesBE rec.chalWords) (uintsToBytesBE rec.pkWords)
        (s.spState.mmap rec.pid)) =
      expectedDigest crypto hashBinary expectedBin chalWords pkWords →
      attestPayload (uintsToBytesBE rec.chalWords) (uintsToBytesBE rec.pkWords)
        (s.spState.mmap rec.pid) =
      attestPayload (uintsToBytesBE chalWords) (uintsToBytesBE pkWords)
        (hashBinary expectedBin))
    (hnoBinCol : ∀ pid proc, s.procs pid = some proc →
      hashBinary proc.bootBinary = hashBinary expectedBin → proc.bootBinary = expectedBin) :
    AuthenticProcessOnDevice expectedBin chalWords pkWords sig s := by
  have hinv := parselLTS_mtrInv crypto hsig hashBinary keyPrv
    (ParselDeviceState.init keyPrv) acts s hreach
    (parselDeviceInv_init crypto hashBinary keyPrv)
  obtain ⟨rec, hrec, hsigEq, hdigEq⟩ := hunf _ hacc
  obtain ⟨proc, hproc, hcode, _, _⟩ := hinv.log_authentic rec hrec
  have hwf := hinv.proc_wellFormed rec.pid proc hproc
  have hpayEq := hnoPayCol rec hrec hdigEq
  obtain ⟨hchalB, hpkB, hmeasEq⟩ := attestPayload_injective hpayEq
  have hchalW : rec.chalWords = chalWords := uintsToBytesBE_injective hchalB
  have hpkW : rec.pkWords = pkWords := uintsToBytesBE_injective hpkB
  rw [hwf.2.2.2] at hmeasEq
  have hbinEq : proc.bootBinary = expectedBin := hnoBinCol rec.pid proc hproc hmeasEq
  exact ⟨rec.pid, proc, rec, hrec, hproc, rfl, hbinEq, hcode.trans hbinEq,
    hwf.1, hwf.2.2.1, hchalW, hpkW, hsigEq⟩

/-- **Section 6 Full Bidirectional Security Characterization (`main.tex:1021-1058`)**:
In a reachable PARseL state `s` on `targetPrv`, under completeness, unforgeability, and
collision-freeness on `s.log`, verifier acceptance `vrfAccepts` holds if and only if
`AuthenticProcessOnDevice` holds. -/
theorem parsel_satisfies_security_definition {VerifKey : Type*} {maxProcs sigWords : ℕ}
    (crypto : CryptoOps sigWords) (hsig : sigWords ≤ seL4MsgMaxLength)
    (hashBinary : Binary → ByteBlock 32)
    (keyPrv : ByteBlock 32) (vkPrv : VerifKey)
    (verify : VerifKey → ByteBlock 32 → ByteBlock (8 * sigWords) → Bool)
    (hcomplete : ∀ digest, verify vkPrv digest (crypto.sign keyPrv digest) = true)
    {s : ParselDeviceState maxProcs sigWords}
    {acts : List (ParselAction maxProcs sigWords)}
    (hreach : (parselLTS crypto hashBinary).MTr (ParselDeviceState.init keyPrv) acts s)
    {expectedBin : Binary} {chalWords pkWords : Fin 4 → SeL4Word}
    {sig : ByteBlock (8 * sigWords)}
    (hunf : ∀ digest,
      verify vkPrv digest sig = true →
      ∃ rec ∈ s.log,
        rec.sigBytes = sig ∧
        crypto.hash (attestPayload (uintsToBytesBE rec.chalWords) (uintsToBytesBE rec.pkWords)
          (s.spState.mmap rec.pid)) = digest)
    (hnoPayCol : ∀ rec ∈ s.log,
      crypto.hash (attestPayload (uintsToBytesBE rec.chalWords) (uintsToBytesBE rec.pkWords)
        (s.spState.mmap rec.pid)) =
      expectedDigest crypto hashBinary expectedBin chalWords pkWords →
      attestPayload (uintsToBytesBE rec.chalWords) (uintsToBytesBE rec.pkWords)
        (s.spState.mmap rec.pid) =
      attestPayload (uintsToBytesBE chalWords) (uintsToBytesBE pkWords)
        (hashBinary expectedBin))
    (hnoBinCol : ∀ pid proc, s.procs pid = some proc →
      hashBinary proc.bootBinary = hashBinary expectedBin → proc.bootBinary = expectedBin) :
    vrfAccepts verify crypto hashBinary vkPrv expectedBin chalWords pkWords sig ↔
      AuthenticProcessOnDevice expectedBin chalWords pkWords sig s := by
  have hinv := parselLTS_mtrInv crypto hsig hashBinary keyPrv
    (ParselDeviceState.init keyPrv) acts s hreach
    (parselDeviceInv_init crypto hashBinary keyPrv)
  constructor
  · intro hacc
    exact parsel_security_soundness crypto hsig hashBinary keyPrv vkPrv verify hreach hacc hunf
      hnoPayCol hnoBinCol
  · rintro ⟨pid, proc, rec, hrec, hproc, hpid, hbin, _, _, _, hchal, hpk, hsigEq⟩
    obtain ⟨proc', hp', _, _, hrecSig⟩ := hinv.log_authentic rec hrec
    rw [hpid] at hp'
    have hpeq : proc' = proc := Option.some.inj (hp'.symm.trans hproc)
    subst hpeq
    unfold vrfAccepts expectedDigest
    rw [← hsigEq, hrecSig, hchal, hpk, hbin]
    exact hcomplete _

/-- **Asymmetric Public-Key (EdDSA, `sigWords = 8`, 64 bytes) Instantiation (`main.tex:507,
686-697, 870`)**: specialization of `parsel_security_soundness` for Ed25519 signatures. -/
theorem parsel_security_ed25519 {PubKey : Type*} {maxProcs : ℕ}
    (crypto : CryptoOps 8) (hashBinary : Binary → ByteBlock 32)
    (privKey : ByteBlock 32) (pubKey : PubKey)
    (ed25519Verify : PubKey → ByteBlock 32 → ByteBlock 64 → Bool)
    {s : ParselDeviceState maxProcs 8} {acts : List (ParselAction maxProcs 8)}
    (hreach : (parselLTS crypto hashBinary).MTr (ParselDeviceState.init privKey) acts s)
    {expectedBin : Binary} {chalWords pkWords : Fin 4 → SeL4Word} {sig : ByteBlock 64}
    (hacc : vrfAccepts ed25519Verify crypto hashBinary pubKey expectedBin chalWords pkWords sig)
    (hunf : ∀ digest,
      ed25519Verify pubKey digest sig = true →
      ∃ rec ∈ s.log,
        rec.sigBytes = sig ∧
        crypto.hash (attestPayload (uintsToBytesBE rec.chalWords) (uintsToBytesBE rec.pkWords)
          (s.spState.mmap rec.pid)) = digest)
    (hnoPayCol : ∀ rec ∈ s.log,
      crypto.hash (attestPayload (uintsToBytesBE rec.chalWords) (uintsToBytesBE rec.pkWords)
        (s.spState.mmap rec.pid)) =
      expectedDigest crypto hashBinary expectedBin chalWords pkWords →
      attestPayload (uintsToBytesBE rec.chalWords) (uintsToBytesBE rec.pkWords)
        (s.spState.mmap rec.pid) =
      attestPayload (uintsToBytesBE chalWords) (uintsToBytesBE pkWords)
        (hashBinary expectedBin))
    (hnoBinCol : ∀ pid proc, s.procs pid = some proc →
      hashBinary proc.bootBinary = hashBinary expectedBin → proc.bootBinary = expectedBin) :
    AuthenticProcessOnDevice expectedBin chalWords pkWords sig s :=
  parsel_security_soundness crypto (by decide) hashBinary privKey pubKey ed25519Verify
    hreach hacc hunf hnoPayCol hnoBinCol

/-- **Symmetric Shared-Key (HMAC-SHA256, `sigWords = 4`, 32 bytes) Instantiation (`main.tex:507,
870`)**: specialization of `parsel_security_soundness` where `verify` recomputes `HMAC(K, digest)`
with the shared secret key `sharedKey`. -/
theorem parsel_security_hmac {maxProcs : ℕ}
    (crypto : CryptoOps 4) (hashBinary : Binary → ByteBlock 32)
    (sharedKey : ByteBlock 32)
    {s : ParselDeviceState maxProcs 4} {acts : List (ParselAction maxProcs 4)}
    (hreach : (parselLTS crypto hashBinary).MTr (ParselDeviceState.init sharedKey) acts s)
    {expectedBin : Binary} {chalWords pkWords : Fin 4 → SeL4Word} {tag : ByteBlock 32}
    (hacc : vrfAccepts (fun k d t => decide (crypto.sign k d = t)) crypto hashBinary
      sharedKey expectedBin chalWords pkWords tag)
    (hunf : ∀ digest,
      decide (crypto.sign sharedKey digest = tag) = true →
      ∃ rec ∈ s.log,
        rec.sigBytes = tag ∧
        crypto.hash (attestPayload (uintsToBytesBE rec.chalWords) (uintsToBytesBE rec.pkWords)
          (s.spState.mmap rec.pid)) = digest)
    (hnoPayCol : ∀ rec ∈ s.log,
      crypto.hash (attestPayload (uintsToBytesBE rec.chalWords) (uintsToBytesBE rec.pkWords)
        (s.spState.mmap rec.pid)) =
      expectedDigest crypto hashBinary expectedBin chalWords pkWords →
      attestPayload (uintsToBytesBE rec.chalWords) (uintsToBytesBE rec.pkWords)
        (s.spState.mmap rec.pid) =
      attestPayload (uintsToBytesBE chalWords) (uintsToBytesBE pkWords)
        (hashBinary expectedBin))
    (hnoBinCol : ∀ pid proc, s.procs pid = some proc →
      hashBinary proc.bootBinary = hashBinary expectedBin → proc.bootBinary = expectedBin) :
    AuthenticProcessOnDevice expectedBin chalWords pkWords tag s :=
  parsel_security_soundness crypto (by decide) hashBinary sharedKey sharedKey
    (fun k d t => decide (crypto.sign k d = t)) hreach hacc hunf hnoPayCol hnoBinCol

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness & Sharpness Break Tests -/

private def witnessHashBin (b : Binary) : ByteBlock 32 :=
  fun i => if i.val = 0 then b.headD 0 else if i.val = 1 then UInt8.ofNat b.length else 0

private def witnessHashPayload (p : ByteBlock 96) : ByteBlock 32 :=
  fun i => p ⟨64 + i.val, by omega⟩

private def witnessCrypto : CryptoOps 8 where
  hash := witnessHashPayload
  sign := fun k d => (concatBytes k d : ByteBlock 64)

private def witnessVerify (vk : ByteBlock 32) (d : ByteBlock 32) (sig : ByteBlock 64) : Bool :=
  List.ofFn sig == List.ofFn (concatBytes vk d : ByteBlock 64)

private def witnessKeyOf (dev : Fin 2) : ByteBlock 32 :=
  fun _ => if dev.val = 0 then 0x5a else 0xa5

private def witnessChal : Fin 4 → SeL4Word := fun j => UInt64.ofNat (j.val + 1)

private def witnessPk : Fin 4 → SeL4Word := fun j => UInt64.ofNat (j.val + 17)

private def witnessBinGood : Binary := [0x11, 0x22]

private def witnessBinBad : Binary := [0xaa, 0xbb, 0xcc]

/-- **Unconditional Non-Degenerate Joint-Hypothesis Witness**:
Demonstrates on a concrete 2-device (`Fin 2`), 2-process (`maxProcs = 2`) PARseL system with
distinct non-zero device keys, distinct non-zero binaries (`[0x11, 0x22] ≠ [0xaa, 0xbb, 0xcc]`),
and non-zero challenge/public-key words that:
1. Both devices execute full boot (`secureBoot → spawnUP → spawnUP → finishBoot`) and runtime
   attestation (`upRequestAttest`) traces in `parselLTS`;
2. `ParselDeviceInv` holds on both devices;
3. `Vrf` accepts the honest process (`witnessBinGood`) on `targetPrv = 0`;
4. `Vrf` rejects Case (1) (`witnessBinGood` on `wrongPrv = 1`), Case (2) (`witnessBinBad` on
   `targetPrv = 0`), and Case (3) (`witnessBinBad` on `wrongPrv = 1`). -/
theorem parsel_security_nonvacuity_witness :
    ∃ (crypto : CryptoOps 8)
      (hashBinary : Binary → ByteBlock 32)
      (keyOf : Fin 2 → ByteBlock 32)
      (verify : ByteBlock 32 → ByteBlock 32 → ByteBlock 64 → Bool)
      (binGood binBad : Binary)
      (chalWords pkWords : Fin 4 → SeL4Word)
      (s0 s1 : ParselDeviceState 2 8)
      (acts0 acts1 : List (ParselAction 2 8))
      (sigGood sigBad0 sigGood1 sigBad1 : ByteBlock 64),
      binGood ≠ binBad ∧
      keyOf 0 ≠ keyOf 1 ∧
      (parselLTS crypto hashBinary).MTr (ParselDeviceState.init (keyOf 0)) acts0 s0 ∧
      (parselLTS crypto hashBinary).MTr (ParselDeviceState.init (keyOf 1)) acts1 s1 ∧
      ParselDeviceInv crypto hashBinary (keyOf 0) s0 ∧
      ParselDeviceInv crypto hashBinary (keyOf 1) s1 ∧
      vrfAccepts verify crypto hashBinary (keyOf 0) binGood chalWords pkWords sigGood ∧
      ¬ vrfAccepts verify crypto hashBinary (keyOf 0) binGood chalWords pkWords sigGood1 ∧
      ¬ vrfAccepts verify crypto hashBinary (keyOf 0) binGood chalWords pkWords sigBad0 ∧
      ¬ vrfAccepts verify crypto hashBinary (keyOf 0) binGood chalWords pkWords sigBad1 := by
  refine ⟨witnessCrypto, witnessHashBin, witnessKeyOf, witnessVerify,
    witnessBinGood, witnessBinBad, witnessChal, witnessPk, ?_⟩
  have hcomplete : ∀ d : Fin 2, ∀ digest,
      witnessVerify (witnessKeyOf d) digest (witnessCrypto.sign (witnessKeyOf d) digest) = true :=
    fun _ _ => by simp [witnessVerify, witnessCrypto]
  have hkeyInj : Function.Injective witnessKeyOf := by
    intro a b h
    have h0 := congrFun h 0
    rcases a with ⟨av, hav⟩
    rcases b with ⟨bv, hbv⟩
    have ha : av = 0 ∨ av = 1 := by omega
    have hb : bv = 0 ∨ bv = 1 := by omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · simp [witnessKeyOf] at h0
    · simp [witnessKeyOf] at h0
    · rfl
  have hkeyBind : ∀ d₁ d₂ k,
      witnessVerify (witnessKeyOf 0) d₁ (witnessCrypto.sign k d₂) = true →
        k = witnessKeyOf 0 := by
    intro d₁ d₂ k hv
    simp only [witnessVerify, witnessCrypto, beq_iff_eq] at hv
    exact (concatBytes_injective (List.ofFn_inj.mp hv)).1
  have hdigBind : ∀ d₁ d₂,
      witnessVerify (witnessKeyOf 0) d₁ (witnessCrypto.sign (witnessKeyOf 0) d₂) = true →
        d₁ = d₂ := by
    intro d₁ d₂ hv
    simp only [witnessVerify, witnessCrypto, beq_iff_eq] at hv
    exact (concatBytes_injective (List.ofFn_inj.mp hv)).2.symm
  -- Helper to boot a device with `witnessBinGood` at pid 0 and `witnessBinBad` at pid 1
  have hboot : ∀ dev : Fin 2,
      ∃ (sBoot : ParselDeviceState 2 8) (actsB : List (ParselAction 2 8))
        (p0 p1 : UserProcState),
        (parselLTS witnessCrypto witnessHashBin).MTr
          (ParselDeviceState.init (witnessKeyOf dev)) actsB sBoot ∧
        sBoot.phase = .runtime ∧
        sBoot.procs 0 = some p0 ∧ p0.alive = true ∧ p0.bootBinary = witnessBinGood ∧
        sBoot.procs 1 = some p1 ∧ p1.alive = true ∧ p1.bootBinary = witnessBinBad := by
    intro dev
    let sInit : ParselDeviceState 2 8 := ParselDeviceState.init (witnessKeyOf dev)
    let s1 : ParselDeviceState 2 8 :=
      { sInit with phase := .bootSpawn, rpAlive := true, psmtAlive := true, iupAlive := true }
    let p0 : UserProcState :=
      { bootBinary := witnessBinGood, currentCode := witnessBinGood, dataMem := [],
        caps := ({Capability.readCode, Capability.execCode} : Set Capability) ∪ {.ipcEndpoint 0},
        badge := 0, alive := true }
    let s2 : ParselDeviceState 2 8 :=
      { s1 with
        spState := { s1.spState with
          mmap := fun q => if q = 0 then witnessHashBin witnessBinGood else s1.spState.mmap q }
        procs := fun q => if q = 0 then some p0 else s1.procs q
        nextIdx := 1 }
    let p1 : UserProcState :=
      { bootBinary := witnessBinBad, currentCode := witnessBinBad, dataMem := [],
        caps := ({Capability.readCode, Capability.execCode} : Set Capability) ∪ {.ipcEndpoint 1},
        badge := 1, alive := true }
    let s3 : ParselDeviceState 2 8 :=
      { s2 with
        spState := { s2.spState with
          mmap := fun q => if q = 1 then witnessHashBin witnessBinBad else s2.spState.mmap q }
        procs := fun q => if q = 1 then some p1 else s2.procs q
        nextIdx := 2 }
    let sRun : ParselDeviceState 2 8 :=
      { s3 with phase := .runtime, rpAlive := false, psmtAlive := false, iupAlive := false }
    have t1 : (parselLTS witnessCrypto witnessHashBin).Tr sInit .secureBoot s1 :=
      ⟨ParselDeviceState.init_phase _, rfl⟩
    have t2 : (parselLTS witnessCrypto witnessHashBin).Tr s1
        (.spawnUP witnessBinGood {Capability.readCode, Capability.execCode}) s2 := by
      refine ⟨rfl, rfl, rfl, by simp, ?_⟩
      have hidx0 : s1.nextIdx = 0 := ParselDeviceState.init_nextIdx _
      refine ⟨by omega, ?_⟩
      simp only [s2, hidx0]
      rfl
    have t3 : (parselLTS witnessCrypto witnessHashBin).Tr s2
        (.spawnUP witnessBinBad {Capability.readCode, Capability.execCode}) s3 :=
      ⟨rfl, rfl, rfl, by simp, ⟨by simp [s2], rfl⟩⟩
    have t4 : (parselLTS witnessCrypto witnessHashBin).Tr s3 .finishBoot sRun :=
      ⟨rfl, rfl⟩
    have hmtr : (parselLTS witnessCrypto witnessHashBin).MTr sInit
        [.secureBoot,
         .spawnUP witnessBinGood {Capability.readCode, Capability.execCode},
         .spawnUP witnessBinBad {Capability.readCode, Capability.execCode},
         .finishBoot] sRun :=
      .stepL t1 (.stepL t2 (.stepL t3 (.stepL t4 .refl)))
    refine ⟨sRun, _, p0, p1, hmtr, rfl, ?_, rfl, rfl, ?_, rfl, rfl⟩
    · simp [sRun, s3, s2]
    · simp [sRun, s3]
  -- Boot device 0 and run attestations from pid 0 (good) and pid 1 (bad)
  obtain ⟨s0Boot, acts0B, p00, p01, hreach0B, hp0B, h00, ha00, hb00, h01, ha01, hb01⟩ := hboot 0
  obtain ⟨sigGood, s0A, htr0A, haccGood, _⟩ :=
    parsel_security_completeness witnessCrypto (by decide) witnessHashBin (witnessKeyOf 0)
      (witnessKeyOf 0) witnessVerify (hcomplete 0) hreach0B hp0B h00 ha00 hb00 witnessChal witnessPk
  have hreach0A : (parselLTS witnessCrypto witnessHashBin).MTr
      (ParselDeviceState.init (witnessKeyOf 0))
      (acts0B ++ [.upRequestAttest 0 witnessChal witnessPk sigGood]) s0A :=
    (LTS.MTr.append_iff _).mpr ⟨s0Boot, hreach0B, .stepL htr0A .refl⟩
  rcases htr0A with ⟨_, _, sp0A, _, _, _, hs0AEq⟩
  have hphase0A : s0A.phase = .runtime := by rw [hs0AEq]; exact hp0B
  have h01A : s0A.procs 1 = some p01 := by rw [hs0AEq]; exact h01
  obtain ⟨sigBad0, s0Final, htr0B, _, _⟩ :=
    parsel_security_completeness witnessCrypto (by decide) witnessHashBin (witnessKeyOf 0)
      (witnessKeyOf 0) witnessVerify (hcomplete 0) hreach0A hphase0A h01A ha01 hb01
      witnessChal witnessPk
  have hreach0Final : (parselLTS witnessCrypto witnessHashBin).MTr
      (ParselDeviceState.init (witnessKeyOf 0))
      ((acts0B ++ [.upRequestAttest 0 witnessChal witnessPk sigGood]) ++
        [.upRequestAttest 1 witnessChal witnessPk sigBad0]) s0Final :=
    (LTS.MTr.append_iff _).mpr ⟨s0A, hreach0A, .stepL htr0B .refl⟩
  rcases htr0B with ⟨_, w0B, sp0B, _, _, _, hs0FinalEq⟩
  -- Boot device 1 and run attestations from pid 0 (good) and pid 1 (bad)
  obtain ⟨s1Boot, acts1B, p10, p11, hreach1B, hp1B, h10, ha10, hb10, h11, ha11, hb11⟩ := hboot 1
  obtain ⟨sigGood1, s1A, htr1A, _, _⟩ :=
    parsel_security_completeness witnessCrypto (by decide) witnessHashBin (witnessKeyOf 1)
      (witnessKeyOf 1) witnessVerify (hcomplete 1) hreach1B hp1B h10 ha10 hb10 witnessChal witnessPk
  have hreach1A : (parselLTS witnessCrypto witnessHashBin).MTr
      (ParselDeviceState.init (witnessKeyOf 1))
      (acts1B ++ [.upRequestAttest 0 witnessChal witnessPk sigGood1]) s1A :=
    (LTS.MTr.append_iff _).mpr ⟨s1Boot, hreach1B, .stepL htr1A .refl⟩
  rcases htr1A with ⟨_, w1A, sp1A, _, _, _, hs1AEq⟩
  have hphase1A : s1A.phase = .runtime := by rw [hs1AEq]; exact hp1B
  have h11A : s1A.procs 1 = some p11 := by rw [hs1AEq]; exact h11
  obtain ⟨sigBad1, s1Final, htr1B, _, _⟩ :=
    parsel_security_completeness witnessCrypto (by decide) witnessHashBin (witnessKeyOf 1)
      (witnessKeyOf 1) witnessVerify (hcomplete 1) hreach1A hphase1A h11A ha11 hb11
      witnessChal witnessPk
  have hreach1Final : (parselLTS witnessCrypto witnessHashBin).MTr
      (ParselDeviceState.init (witnessKeyOf 1))
      ((acts1B ++ [.upRequestAttest 0 witnessChal witnessPk sigGood1]) ++
        [.upRequestAttest 1 witnessChal witnessPk sigBad1]) s1Final :=
    (LTS.MTr.append_iff _).mpr ⟨s1A, hreach1A, .stepL htr1B .refl⟩
  rcases htr1B with ⟨_, w1B, sp1B, _, _, _, hs1FinalEq⟩
  -- Assemble all conclusions using Cases 1, 2, 3!
  have hinv0 := parselLTS_mtrInv witnessCrypto (by decide) witnessHashBin (witnessKeyOf 0)
    _ _ _ hreach0Final (parselDeviceInv_init witnessCrypto witnessHashBin (witnessKeyOf 0))
  have hinv1 := parselLTS_mtrInv witnessCrypto (by decide) witnessHashBin (witnessKeyOf 1)
    _ _ _ hreach1Final (parselDeviceInv_init witnessCrypto witnessHashBin (witnessKeyOf 1))
  have hrecGood1 :
      (⟨0, w1A.badge, witnessChal, witnessPk, sigGood1⟩ : AttestationRecord 2 8) ∈ s1Final.log := by
    rw [hs1FinalEq, hs1AEq]
    simp
  have hrecBad1 :
      (⟨1, w1B.badge, witnessChal, witnessPk, sigBad1⟩ : AttestationRecord 2 8) ∈ s1Final.log := by
    rw [hs1FinalEq]
    simp
  have hrecBad0 :
      (⟨1, w0B.badge, witnessChal, witnessPk, sigBad0⟩ : AttestationRecord 2 8) ∈ s0Final.log := by
    rw [hs0FinalEq]
    simp
  have hrejGood1 := security_case1_wrong_device witnessCrypto (by decide) witnessHashBin
    witnessKeyOf witnessKeyOf witnessVerify (by decide : (1 : Fin 2) ≠ 0) hkeyInj hkeyBind
    hreach1Final hrecGood1 witnessBinGood witnessChal witnessPk
  have hrejBad1 := security_case1_wrong_device witnessCrypto (by decide) witnessHashBin
    witnessKeyOf witnessKeyOf witnessVerify (by decide : (1 : Fin 2) ≠ 0) hkeyInj hkeyBind
    hreach1Final hrecBad1 witnessBinGood witnessChal witnessPk
  have h01Final : s0Final.procs 1 = some p01 := by rw [hs0FinalEq]; exact h01A
  have hrejBad0 : ¬ vrfAccepts witnessVerify witnessCrypto witnessHashBin (witnessKeyOf 0)
      witnessBinGood witnessChal witnessPk sigBad0 := by
    refine security_case2_wrong_software witnessCrypto (by decide) witnessHashBin
      (witnessKeyOf 0) (witnessKeyOf 0) witnessVerify hdigBind hreach0Final hrecBad0 h01Final
      (by rw [hb01]; decide) witnessChal witnessPk ?_ ?_
    · intro hcol
      have h0 := congrFun hcol 0
      rw [hb01] at h0
      simp [witnessHashBin, witnessBinBad, witnessBinGood] at h0
    · intro hdig
      have h0 := congrFun hdig 0
      simp only [witnessCrypto, witnessHashPayload, expectedDigest, attestPayload_meas] at h0
      rw [hb01] at h0
      simp [witnessHashBin, witnessBinBad, witnessBinGood] at h0
  exact ⟨s0Final, s1Final, _, _, sigGood, sigBad0, sigGood1, sigBad1,
    by decide, fun h => by have h0 := congrFun h 0; simp [witnessKeyOf] at h0,
    hreach0Final, hreach1Final, hinv0, hinv1, haccGood, hrejGood1, hrejBad0, hrejBad1⟩

/-- **Sharpness Break Test for Case (1) (`main.tex:1041`)**:
If key uniqueness is dropped (`keyOf dAdv = keyOf targetPrv` for `dAdv ≠ targetPrv`), then an
adversarial device `dAdv` running `expectedBin` produces a signature accepted by `Vrf` as if it
came from `targetPrv`. -/
theorem case1_requires_unique_keys {VerifKey : Type*} {sigWords : ℕ}
    (crypto : CryptoOps sigWords) (hashBinary : Binary → ByteBlock 32)
    (keyShared : ByteBlock 32) (vkShared : VerifKey)
    (verify : VerifKey → ByteBlock 32 → ByteBlock (8 * sigWords) → Bool)
    (hcomplete : ∀ digest, verify vkShared digest (crypto.sign keyShared digest) = true)
    (expectedBin : Binary) (chalWords pkWords : Fin 4 → SeL4Word) :
    let keyOf : Fin 2 → ByteBlock 32 := fun _ => keyShared
    let sigFromWrongDevice := crypto.sign (keyOf 1)
      (expectedDigest crypto hashBinary expectedBin chalWords pkWords)
    (1 : Fin 2) ≠ 0 ∧
    vrfAccepts verify crypto hashBinary vkShared expectedBin chalWords pkWords
      sigFromWrongDevice :=
  ⟨by decide, hcomplete _⟩

/-- **Sharpness Break Test for Case (2) (`main.tex:1044`)**:
If `hashBinary` collides on a malicious binary `B_adv ≠ expectedBin`
(`hashBinary B_adv = hashBinary expectedBin`), then `targetPrv`'s `SP` signing `B_adv`'s
measurement produces a signature accepted by `Vrf` for `expectedBin`. -/
theorem case2_requires_collision_free_hash {VerifKey : Type*} {sigWords : ℕ}
    (crypto : CryptoOps sigWords) (hashBinary : Binary → ByteBlock 32)
    (keyPrv : ByteBlock 32) (vkPrv : VerifKey)
    (verify : VerifKey → ByteBlock 32 → ByteBlock (8 * sigWords) → Bool)
    (hcomplete : ∀ digest, verify vkPrv digest (crypto.sign keyPrv digest) = true)
    {expectedBin maliciousBin : Binary} (hne : maliciousBin ≠ expectedBin)
    (hcol : hashBinary maliciousBin = hashBinary expectedBin)
    (chalWords pkWords : Fin 4 → SeL4Word) :
    let sigForMalicious := crypto.sign keyPrv
      (expectedDigest crypto hashBinary maliciousBin chalWords pkWords)
    maliciousBin ≠ expectedBin ∧
    vrfAccepts verify crypto hashBinary vkPrv expectedBin chalWords pkWords sigForMalicious := by
  refine ⟨hne, ?_⟩
  unfold vrfAccepts expectedDigest
  rw [hcol]
  exact hcomplete _

end Papers.arxiv_2308_11921
