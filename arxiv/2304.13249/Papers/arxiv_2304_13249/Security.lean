module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kentaro Ohno, Misato Nakabayashi, "A
   Security Verification Framework of Cryptographic Protocols Using Machine Learning",
   arXiv:2304.13249, https://arxiv.org/abs/2304.13249. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic
public import Papers.arxiv_2304_13249.Syntax

import Mathlib.Tactic.Linarith

/-!
# Dolev–Yao Symbolic Deduction, Session Key Confidentiality, and Data Augmentation Soundness

Formalizes the symbolic Dolev–Yao security model (`main.tex:308-329`), session key confidentiality
(`main.tex:310`), the three insecurity-inducing data augmentation transformations of Section 4.2.3
(`main.tex:734-766`), and concrete confidentiality/insecurity proofs for ISO/IEC 11770-3 Key
Transport Mechanism 4 (`main.tex:476-482`), its Rule-1 augmented variant (`main.tex:758-762`), and
the worked generation Example (`main.tex:680-685`).

## Main definitions

* `DolevYaoDerivable`: inductive Dolev–Yao term derivation closure under idealized synthesis
  (`senc`, `aenc`, `sign`, `hash`, `exp`) and analysis (symmetric decryption with the matching key,
  asymmetric decryption with the recipient's long-term private key $\mathit{lsk}_P$, and signature
  payload extraction).
* `adversaryInitialKnowledge`, `transmittedTerms`, `adversaryKnowledge`: public atomic knowledge
  plus all messages transmitted over the insecure channel (`sendIR` / `sendRI`).
* `SessionKeyConfidential`: symbolic confidentiality predicate asserting the adversary cannot
  derive the session key from `adversaryKnowledge P`.
* `augmentLeakTerm`, `replaceSencKeyTerm`, `replaceSencKeyProtocol`, `IsAdversaryConstructible`:
  formalizations of the three Section 4.2.3 augmentation mutations (`main.tex:748-754`).

## Main results

* `DolevYaoDerivable.mono`, `DolevYaoDerivable.bind`: monotonicity and idempotence (cut
  elimination) of Dolev–Yao deduction.
* `augmentLeakSessionKey_not_confidential`, `augmentLeakSecretKey_aenc_not_confidential`,
  `augmentLeakSecretKey_senc_not_confidential`: soundness of Data Augmentation Rule 1
  (`main.tex:750`).
* `augmentWeakSenc_not_confidential`, `replaceSencKeyProtocol_not_confidential`: soundness of Data
  Augmentation Rule 2 (`main.tex:751`).
* `augmentPublicSessionKey_not_confidential`: soundness of Data Augmentation Rule 3
  (`main.tex:752`).
* `iso11770_confidential`: passive Dolev–Yao confidentiality of ISO/IEC 11770-3 Key Transport
  Mechanism 4 (Eq. (10), `main.tex:476-482`).
* `iso11770Augmented_not_confidential`: insecurity of its Rule-1 augmented modification
  (`main.tex:758-762`).
* `exampleKeyEst_not_confidential`: insecurity of the randomly generated establishment-type
  Example (`main.tex:680-685`), illustrating Section 4.2.3 (`main.tex:736`).
-/

namespace Papers.arxiv_2304_13249

public section

/-! ### Dolev–Yao Symbolic Intruder Deduction (`main.tex:320-324`) -/

/-- Inductive Dolev–Yao symbolic term derivation from a knowledge set `K` under idealized
cryptographic primitives (`main.tex:321-323`). -/
inductive DolevYaoDerivable (K : Set KeyExchangeTerm) : KeyExchangeTerm → Prop where
  /-- Any term already in `K` is derivable. -/
  | ax {t : KeyExchangeTerm} (ht : t ∈ K) : DolevYaoDerivable K t
  /-- Symmetric encryption synthesis: from payload `ms` and key `k`, derive `senc(ms; k)`. -/
  | senc_intro {ms : List KeyExchangeTerm} {k : KeyExchangeTerm}
      (hms : ∀ m ∈ ms, DolevYaoDerivable K m) (hk : DolevYaoDerivable K k) :
      DolevYaoDerivable K (mkSenc ms k)
  /-- Public-key encryption synthesis: from payload `ms` and key `k`, derive `aenc(ms; k)`. -/
  | aenc_intro {ms : List KeyExchangeTerm} {k : KeyExchangeTerm}
      (hms : ∀ m ∈ ms, DolevYaoDerivable K m) (hk : DolevYaoDerivable K k) :
      DolevYaoDerivable K (mkAenc ms k)
  /-- Digital signature synthesis: from payload `ms` and key `k`, derive `sign(ms; k)`. -/
  | sign_intro {ms : List KeyExchangeTerm} {k : KeyExchangeTerm}
      (hms : ∀ m ∈ ms, DolevYaoDerivable K m) (hk : DolevYaoDerivable K k) :
      DolevYaoDerivable K (mkSign ms k)
  /-- Hash synthesis: from `ms`, derive `hash(ms)`. -/
  | hash_intro {ms : List KeyExchangeTerm}
      (hms : ∀ m ∈ ms, DolevYaoDerivable K m) :
      DolevYaoDerivable K (.app .hash ms)
  /-- Exponentiation synthesis: from `m₀` and `m₁`, derive `exp(m₀; m₁)`. -/
  | exp_intro {m₀ m₁ : KeyExchangeTerm}
      (h₀ : DolevYaoDerivable K m₀) (h₁ : DolevYaoDerivable K m₁) :
      DolevYaoDerivable K (.app .exp [m₀, m₁])
  /-- Symmetric decryption: from `senc(ms; k)` and `k`, extract any payload element `m ∈ ms`. -/
  | senc_elim {ms : List KeyExchangeTerm} {k m : KeyExchangeTerm}
      (hc : DolevYaoDerivable K (mkSenc ms k)) (hk : DolevYaoDerivable K k) (hm : m ∈ ms) :
      DolevYaoDerivable K m
  /-- Asymmetric decryption: from `aenc(ms; pk_p)` and matching long-term private key `lsk_p`,
  extract any payload element `m ∈ ms` (`main.tex:322`). -/
  | aenc_elim {ms : List KeyExchangeTerm} {p : Party} {m : KeyExchangeTerm}
      (hc : DolevYaoDerivable K (mkAencParty p ms))
      (hsk : DolevYaoDerivable K (.atom (.lsk p))) (hm : m ∈ ms) :
      DolevYaoDerivable K m
  /-- Signature message recovery: from `sign(ms; k)`, extract any signed payload element
  `m ∈ ms` (without revealing the signing key `k`). -/
  | sign_elim {ms : List KeyExchangeTerm} {k m : KeyExchangeTerm}
      (hs : DolevYaoDerivable K (mkSign ms k)) (hm : m ∈ ms) :
      DolevYaoDerivable K m

namespace DolevYaoDerivable

/-- Monotonicity of Dolev–Yao deduction in the knowledge set `K`. -/
theorem mono {K₁ K₂ : Set KeyExchangeTerm} (hsub : K₁ ⊆ K₂) {t : KeyExchangeTerm}
    (ht : DolevYaoDerivable K₁ t) : DolevYaoDerivable K₂ t := by
  induction ht with
  | ax h => exact .ax (hsub h)
  | senc_intro _ _ ihm ihk => exact .senc_intro ihm ihk
  | aenc_intro _ _ ihm ihk => exact .aenc_intro ihm ihk
  | sign_intro _ _ ihm ihk => exact .sign_intro ihm ihk
  | hash_intro _ ihm => exact .hash_intro ihm
  | exp_intro _ _ ih0 ih1 => exact .exp_intro ih0 ih1
  | senc_elim _ _ hm ihc ihk => exact .senc_elim ihc ihk hm
  | aenc_elim _ _ hm ihc ihsk => exact .aenc_elim ihc ihsk hm
  | sign_elim _ hm ihs => exact .sign_elim ihs hm

/-- Cut-elimination / idempotence of Dolev–Yao deduction: if every term in `K₂` is derivable from
`K₁`, then every term derivable from `K₂` is derivable from `K₁`. -/
theorem bind {K₁ K₂ : Set KeyExchangeTerm} (h : ∀ u ∈ K₂, DolevYaoDerivable K₁ u)
    {t : KeyExchangeTerm} (ht : DolevYaoDerivable K₂ t) : DolevYaoDerivable K₁ t := by
  induction ht with
  | ax hu => exact h _ hu
  | senc_intro _ _ ihm ihk => exact .senc_intro ihm ihk
  | aenc_intro _ _ ihm ihk => exact .aenc_intro ihm ihk
  | sign_intro _ _ ihm ihk => exact .sign_intro ihm ihk
  | hash_intro _ ihm => exact .hash_intro ihm
  | exp_intro _ _ ih0 ih1 => exact .exp_intro ih0 ih1
  | senc_elim _ _ hm ihc ihk => exact .senc_elim ihc ihk hm
  | aenc_elim _ _ hm ihc ihsk => exact .aenc_elim ihc ihsk hm
  | sign_elim _ hm ihs => exact .sign_elim ihs hm

end DolevYaoDerivable

/-! ### Adversary Knowledge and Session Key Confidentiality (`main.tex:309-310, 840`) -/

/-- Initial public knowledge of the adversary: all public atomic nodes $\mathbf{AN}_{\mathbf{Pub}}$
(`main.tex:840`). -/
def adversaryInitialKnowledge : Set KeyExchangeTerm :=
  { t | ∃ a ∈ publicAtoms, t = .atom a }

/-- Terms transmitted over the insecure network channel (`sendIR` or `sendRI`) in protocol `P`. -/
def transmittedTerms (P : KeyExchangeProtocol) : Set KeyExchangeTerm :=
  { t | ∃ s ∈ P, (s.behavior = .sendIR ∨ s.behavior = .sendRI) ∧ t ∈ s.payload }

/-- Knowledge set observed by a passive Dolev–Yao eavesdropper on protocol `P`: initial public
atoms together with every transmitted message term. -/
def adversaryKnowledge (P : KeyExchangeProtocol) : Set KeyExchangeTerm :=
  adversaryInitialKnowledge ∪ transmittedTerms P

/-- Session key confidentiality predicate (`main.tex:310`): the adversary cannot symbolically derive
session key `sk` from `adversaryKnowledge P`. -/
def SessionKeyConfidential (P : KeyExchangeProtocol) (sk : KeyExchangeTerm) : Prop :=
  ¬ DolevYaoDerivable (adversaryKnowledge P) sk

/-- Characterization of `SessionKeyConfidential`. -/
theorem sessionKeyConfidential_iff {P : KeyExchangeProtocol} {sk : KeyExchangeTerm} :
    SessionKeyConfidential P sk ↔ ¬ DolevYaoDerivable (adversaryKnowledge P) sk :=
  Iff.rfl

/-- Appending extra steps to a protocol can only enlarge `adversaryKnowledge`. -/
theorem adversaryKnowledge_subset_append (P Q : KeyExchangeProtocol) :
    adversaryKnowledge P ⊆ adversaryKnowledge (P ++ Q) := by
  intro t ht
  rcases ht with hinit | ⟨s, hs, hbeh, htpay⟩
  · exact Or.inl hinit
  · exact Or.inr ⟨s, List.mem_append_left Q hs, hbeh, htpay⟩

/-! ### Data Augmentation Soundness (Section 4.2.3, `main.tex:748-763`) -/

/-- Augmentation operator appending a network transmission of term `t` (`main.tex:750`). -/
def augmentLeakTerm (P : KeyExchangeProtocol) (b : KeyExchangeBehavior) (t : KeyExchangeTerm) :
    KeyExchangeProtocol :=
  P ++ [⟨b, [t]⟩]

/-- Data Augmentation Rule 1a (`main.tex:750`): sending the session key `sk` over the
communication channel (`sendIR` or `sendRI`) breaks session key confidentiality. -/
theorem augmentLeakSessionKey_not_confidential (P : KeyExchangeProtocol)
    {b : KeyExchangeBehavior} (hb : b = .sendIR ∨ b = .sendRI) (sk : KeyExchangeTerm) :
    ¬ SessionKeyConfidential (augmentLeakTerm P b sk) sk := by
  intro hconf
  apply hconf
  apply DolevYaoDerivable.ax
  right
  exact ⟨⟨b, [sk]⟩, by simp [augmentLeakTerm], hb, by simp⟩

/-- Data Augmentation Rule 1b (`main.tex:750`, asymmetric decryption): if protocol `P` transmits
`aenc_p(ms)` containing `sk ∈ ms`, then augmenting `P` to leak `lsk_p` over the channel breaks
session key confidentiality. -/
theorem augmentLeakSecretKey_aenc_not_confidential {P : KeyExchangeProtocol}
    {p : Party} {ms : List KeyExchangeTerm} {sk : KeyExchangeTerm}
    (hciph : mkAencParty p ms ∈ transmittedTerms P) (hsk : sk ∈ ms)
    {b : KeyExchangeBehavior} (hb : b = .sendIR ∨ b = .sendRI) :
    ¬ SessionKeyConfidential (augmentLeakTerm P b (.atom (.lsk p))) sk := by
  intro hconf
  apply hconf
  have hc : DolevYaoDerivable (adversaryKnowledge (augmentLeakTerm P b (.atom (.lsk p))))
      (mkAencParty p ms) :=
    DolevYaoDerivable.ax (adversaryKnowledge_subset_append P _ (Or.inr hciph))
  have hlsk : DolevYaoDerivable (adversaryKnowledge (augmentLeakTerm P b (.atom (.lsk p))))
      (.atom (.lsk p)) :=
    DolevYaoDerivable.ax (Or.inr ⟨⟨b, [.atom (.lsk p)]⟩, by simp [augmentLeakTerm], hb, by simp⟩)
  exact DolevYaoDerivable.aenc_elim hc hlsk hsk

/-- Data Augmentation Rule 1c (`main.tex:750`, symmetric decryption): if protocol `P` transmits
`senc(ms; k)` containing `sk ∈ ms`, then augmenting `P` to leak `k` over the channel breaks
session key confidentiality. -/
theorem augmentLeakSecretKey_senc_not_confidential {P : KeyExchangeProtocol}
    {ms : List KeyExchangeTerm} {k sk : KeyExchangeTerm}
    (hciph : mkSenc ms k ∈ transmittedTerms P) (hsk : sk ∈ ms)
    {b : KeyExchangeBehavior} (hb : b = .sendIR ∨ b = .sendRI) :
    ¬ SessionKeyConfidential (augmentLeakTerm P b k) sk := by
  intro hconf
  apply hconf
  have hc : DolevYaoDerivable (adversaryKnowledge (augmentLeakTerm P b k)) (mkSenc ms k) :=
    DolevYaoDerivable.ax (adversaryKnowledge_subset_append P _ (Or.inr hciph))
  have hk : DolevYaoDerivable (adversaryKnowledge (augmentLeakTerm P b k)) k :=
    DolevYaoDerivable.ax (Or.inr ⟨⟨b, [k]⟩, by simp [augmentLeakTerm], hb, by simp⟩)
  exact DolevYaoDerivable.senc_elim hc hk hsk

/-- Data Augmentation Rule 2 (`main.tex:751`): if a protocol encrypts `sk` symmetrically using a
key `kAdv` known to (derivable by) the adversary, then session key confidentiality fails. -/
theorem augmentWeakSenc_not_confidential {P : KeyExchangeProtocol}
    {ms : List KeyExchangeTerm} {kAdv sk : KeyExchangeTerm}
    (hciph : mkSenc ms kAdv ∈ transmittedTerms P) (hsk : sk ∈ ms)
    (hkAdv : DolevYaoDerivable (adversaryKnowledge P) kAdv) :
    ¬ SessionKeyConfidential P sk := by
  intro hconf
  apply hconf
  exact DolevYaoDerivable.senc_elim (DolevYaoDerivable.ax (Or.inr hciph)) hkAdv hsk

/-- Term-level replacement of the symmetric encryption key `oldKey` with `newKey` in top-level and
nested `senc` ciphertexts (implementing Data Augmentation Rule 2, `main.tex:751`). -/
def replaceSencKeyTerm (oldKey newKey : KeyExchangeTerm) : KeyExchangeTerm → KeyExchangeTerm
  | .atom a => .atom a
  | .app .senc args =>
    let args' := args.attach.map fun ⟨t, _⟩ ↦ replaceSencKeyTerm oldKey newKey t
    match args.getLast? with
    | some k =>
      if k = oldKey then
        .app .senc (args'.dropLast ++ [newKey])
      else
        .app .senc args'
    | none => .app .senc []
  | .app f args =>
    .app f (args.attach.map fun ⟨t, _⟩ ↦ replaceSencKeyTerm oldKey newKey t)
termination_by t => sizeOf t
decreasing_by
  · have h1 : sizeOf t < sizeOf args := List.sizeOf_lt_of_mem ‹t ∈ args›
    simp only [MessageTerm.app.sizeOf_spec]
    omega
  · have h1 : sizeOf t < sizeOf args := List.sizeOf_lt_of_mem ‹t ∈ args›
    simp only [MessageTerm.app.sizeOf_spec]
    omega

/-- Protocol-level replacement of symmetric encryption key `oldKey` by `newKey` across all steps. -/
def replaceSencKeyProtocol (oldKey newKey : KeyExchangeTerm) (P : KeyExchangeProtocol) :
    KeyExchangeProtocol :=
  P.map fun s ↦ ⟨s.behavior, s.payload.map (replaceSencKeyTerm oldKey newKey)⟩

/-- `replaceSencKeyTerm` rewrites `mkSenc ms oldKey` to `mkSenc (ms.map ...) newKey`. -/
theorem replaceSencKeyTerm_mkSenc (oldKey newKey : KeyExchangeTerm) (ms : List KeyExchangeTerm) :
    replaceSencKeyTerm oldKey newKey (mkSenc ms oldKey) =
      mkSenc (ms.map (replaceSencKeyTerm oldKey newKey)) newKey := by
  rw [mkSenc_eq_app, replaceSencKeyTerm]
  simp [mkSenc_eq_app, List.dropLast_append_of_ne_nil]

/-- Soundness of the concrete Rule-2 transformation `replaceSencKeyProtocol`: if a protocol
transmits `senc(ms; K)` containing a plaintext atom `sk` (e.g. `SK_R`) and `K` is replaced by any
public atom `a ∈ publicAtoms`, the resulting protocol violates confidentiality of `sk`. -/
theorem replaceSencKeyProtocol_not_confidential {P : KeyExchangeProtocol}
    {ms : List KeyExchangeTerm} {oldKey : KeyExchangeTerm} {a skAtom : KeyExchangeAtom}
    (ha : a ∈ publicAtoms)
    (hciph : mkSenc ms oldKey ∈ transmittedTerms P)
    (hsk : .atom skAtom ∈ ms) :
    ¬ SessionKeyConfidential (replaceSencKeyProtocol oldKey (.atom a) P) (.atom skAtom) := by
  obtain ⟨s, hs, hbeh, htpay⟩ := hciph
  have hciph' :
      mkSenc (ms.map (replaceSencKeyTerm oldKey (.atom a))) (.atom a) ∈
        transmittedTerms (replaceSencKeyProtocol oldKey (.atom a) P) := by
    refine ⟨⟨s.behavior, s.payload.map (replaceSencKeyTerm oldKey (.atom a))⟩,
      List.mem_map_of_mem hs, hbeh, ?_⟩
    rw [← replaceSencKeyTerm_mkSenc oldKey (.atom a) ms]
    exact List.mem_map_of_mem htpay
  have hsk' : .atom skAtom ∈ ms.map (replaceSencKeyTerm oldKey (.atom a)) := by
    refine List.mem_map.mpr ⟨.atom skAtom, hsk, ?_⟩
    rw [replaceSencKeyTerm]
  have hkAdv :
      DolevYaoDerivable (adversaryKnowledge (replaceSencKeyProtocol oldKey (.atom a) P))
        (.atom a) :=
    DolevYaoDerivable.ax (Or.inl ⟨a, ha, rfl⟩)
  exact augmentWeakSenc_not_confidential hciph' hsk' hkAdv

/-- Terms constructible purely by applying cryptographic operations (`senc`, `aenc`, `sign`,
`hash`, `exp`) to base terms in `K` (Data Augmentation Rule 3, `main.tex:752`). -/
inductive IsAdversaryConstructible (K : Set KeyExchangeTerm) : KeyExchangeTerm → Prop where
  | base {t : KeyExchangeTerm} (ht : t ∈ K) : IsAdversaryConstructible K t
  | senc {ms : List KeyExchangeTerm} {k : KeyExchangeTerm}
      (hms : ∀ m ∈ ms, IsAdversaryConstructible K m) (hk : IsAdversaryConstructible K k) :
      IsAdversaryConstructible K (mkSenc ms k)
  | aenc {ms : List KeyExchangeTerm} {k : KeyExchangeTerm}
      (hms : ∀ m ∈ ms, IsAdversaryConstructible K m) (hk : IsAdversaryConstructible K k) :
      IsAdversaryConstructible K (mkAenc ms k)
  | sign {ms : List KeyExchangeTerm} {k : KeyExchangeTerm}
      (hms : ∀ m ∈ ms, IsAdversaryConstructible K m) (hk : IsAdversaryConstructible K k) :
      IsAdversaryConstructible K (mkSign ms k)
  | hash {ms : List KeyExchangeTerm}
      (hms : ∀ m ∈ ms, IsAdversaryConstructible K m) :
      IsAdversaryConstructible K (.app .hash ms)
  | exp {m₀ m₁ : KeyExchangeTerm}
      (h₀ : IsAdversaryConstructible K m₀) (h₁ : IsAdversaryConstructible K m₁) :
      IsAdversaryConstructible K (.app .exp [m₀, m₁])

/-- Data Augmentation Rule 3 (`main.tex:752`): creating a session key purely from information
known to the adversary (`IsAdversaryConstructible (adversaryKnowledge P) sk`) breaks session key
confidentiality. -/
theorem augmentPublicSessionKey_not_confidential {P : KeyExchangeProtocol} {sk : KeyExchangeTerm}
    (hbuild : IsAdversaryConstructible (adversaryKnowledge P) sk) :
    ¬ SessionKeyConfidential P sk := by
  have hderiv : DolevYaoDerivable (adversaryKnowledge P) sk := by
    induction hbuild with
    | base ht => exact DolevYaoDerivable.ax ht
    | senc _ _ ihm ihk => exact DolevYaoDerivable.senc_intro ihm ihk
    | aenc _ _ ihm ihk => exact DolevYaoDerivable.aenc_intro ihm ihk
    | sign _ _ ihm ihk => exact DolevYaoDerivable.sign_intro ihm ihk
    | hash _ ihm => exact DolevYaoDerivable.hash_intro ihm
    | exp _ _ ih0 ih1 => exact DolevYaoDerivable.exp_intro ih0 ih1
  exact fun hconf ↦ hconf hderiv

/-! ### Case Studies: ISO/IEC 11770-3, Augmented ISO/IEC 11770-3, and Worked Example -/

/-- The encrypted session-key subterm $\mathrm{aenc}_I(\mathit{ID}_R, \mathit{SK}_R)$ appearing
in ISO/IEC 11770-3 Key Transport Mechanism 4 (Eq. (10), `main.tex:479`). -/
@[expose] def isoAencTerm : KeyExchangeTerm :=
  mkAencParty .initiator [.atom (.id .responder), .atom (.sessionKey .responder)]

/-- Structural confidentiality invariant for ISO/IEC 11770-3: terms observable or constructible by
a passive Dolev–Yao adversary without $\mathit{lsk}_I$ never contain bare $\mathit{SK}_R$ or
$\mathit{lsk}_I$, except that `isoAencTerm` is permitted as an opaque ciphertext. -/
private inductive IsoSafeTerm : KeyExchangeTerm → Prop where
  | atom {a : KeyExchangeAtom} (hsk : a ≠ .sessionKey .responder)
      (hlsk : a ≠ .lsk .initiator) : IsoSafeTerm (.atom a)
  | cipher : IsoSafeTerm isoAencTerm
  | app {f : KeyExchangeFunc} {args : List KeyExchangeTerm}
      (hargs : ∀ t ∈ args, IsoSafeTerm t) : IsoSafeTerm (.app f args)

private theorem isoSafeTerm_not_sessionKey : ¬ IsoSafeTerm (.atom (.sessionKey .responder)) := by
  intro h
  cases h with
  | atom hsk _ => exact hsk rfl

private theorem isoSafeTerm_not_lskI : ¬ IsoSafeTerm (.atom (.lsk .initiator)) := by
  intro h
  cases h with
  | atom _ hlsk => exact hlsk rfl

private theorem isoSafeTerm_of_derivable {t : KeyExchangeTerm}
    (ht : DolevYaoDerivable (adversaryKnowledge iso11770Protocol) t) :
    IsoSafeTerm t := by
  induction ht with
  | ax hmem =>
    rcases hmem with ⟨a, ha, rfl⟩ | ⟨s, hs, _, htpay⟩
    · refine IsoSafeTerm.atom ?_ ?_
      · intro heq
        subst heq
        exact sessionKey_not_mem_publicAtoms .responder ha
      · intro heq
        subst heq
        exact lsk_not_mem_publicAtoms .initiator ha
    · simp only [iso11770Protocol_eq, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · simp only [List.mem_singleton] at htpay
        subst htpay
        exact IsoSafeTerm.atom (by simp) (by simp)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at htpay
        rcases htpay with rfl | rfl | rfl | rfl | rfl
        · exact IsoSafeTerm.atom (by simp) (by simp)
        · exact IsoSafeTerm.atom (by simp) (by simp)
        · exact IsoSafeTerm.atom (by simp) (by simp)
        · exact IsoSafeTerm.cipher
        · refine IsoSafeTerm.app ?_
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
            or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact IsoSafeTerm.atom (by simp) (by simp)
          · exact IsoSafeTerm.atom (by simp) (by simp)
          · exact IsoSafeTerm.atom (by simp) (by simp)
          · exact IsoSafeTerm.cipher
          · exact IsoSafeTerm.atom (by simp) (by simp)
  | senc_intro _ _ ihm ihk =>
    refine IsoSafeTerm.app ?_
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ihm x hx
    · exact ihk
  | aenc_intro _ _ ihm ihk =>
    refine IsoSafeTerm.app ?_
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ihm x hx
    · exact ihk
  | sign_intro _ _ ihm ihk =>
    refine IsoSafeTerm.app ?_
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ihm x hx
    · exact ihk
  | hash_intro _ ihm => exact IsoSafeTerm.app ihm
  | exp_intro _ _ ih0 ih1 =>
    refine IsoSafeTerm.app ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ih0
    · exact ih1
  | senc_elim _ _ hm ihc _ =>
    cases ihc with
    | app hargs => exact hargs _ (List.mem_append_left _ hm)
  | @aenc_elim ms p m _ _ hm ihc ihsk =>
    have hcase : ∀ u, IsoSafeTerm u → u = mkAencParty p ms → IsoSafeTerm m := by
      intro u hu heq
      cases hu with
      | atom =>
        simp [mkAencParty_eq_app] at heq
      | cipher =>
        simp only [isoAencTerm, mkAencParty_eq_app, MessageTerm.app.injEq, true_and] at heq
        have hlast := congrArg List.getLast? heq
        simp only [List.cons_append, List.nil_append, List.getLast?_append_of_ne_nil _
          (List.cons_ne_nil _ _), List.getLast?_singleton] at hlast
        cases hlast
        exact absurd ihsk isoSafeTerm_not_lskI
      | app hargs =>
        simp only [mkAencParty_eq_app, MessageTerm.app.injEq] at heq
        rcases heq with ⟨_, rfl⟩
        exact hargs m (List.mem_append_left _ hm)
    exact hcase _ ihc rfl
  | sign_elim _ hm ihs =>
    cases ihs with
    | app hargs => exact hargs _ (List.mem_append_left _ hm)

/-- Passive Dolev–Yao session key confidentiality of ISO/IEC 11770-3 Key Transport Mechanism 4
(Eq. (10), `main.tex:476-482`): the adversary cannot derive $\mathit{SK}_R$ from the public atoms
and observed protocol transcript. -/
theorem iso11770_confidential :
    SessionKeyConfidential iso11770Protocol (.atom (.sessionKey .responder)) := by
  intro hderiv
  exact isoSafeTerm_not_sessionKey (isoSafeTerm_of_derivable hderiv)

/-- The Rule-1 augmented modification of ISO/IEC 11770-3 (`main.tex:758-762`) violates session key
confidentiality because $\mathit{SK}_R$ is transmitted in plaintext in message 2. -/
theorem iso11770Augmented_not_confidential :
    ¬ SessionKeyConfidential iso11770AugmentedProtocol (.atom (.sessionKey .responder)) := by
  intro hconf
  apply hconf
  apply DolevYaoDerivable.ax
  right
  let aencTerm := mkAencParty .initiator [.atom (.id .responder), .atom (.sessionKey .responder)]
  let signTerm := mkSignParty .responder
    [.atom (.id .initiator), .atom (.esk .initiator), .atom (.esk .responder), aencTerm]
  let msg2 : KeyExchangeStep :=
    ⟨.sendRI, [.atom (.id .initiator), .atom (.esk .initiator),
      .atom (.esk .responder), aencTerm, signTerm, .atom (.sessionKey .responder)]⟩
  exact ⟨msg2, by simp [iso11770AugmentedProtocol_eq, msg2, aencTerm, signTerm], Or.inr rfl,
    by simp [msg2]⟩

/-- The establishment-type protocol from the worked generation Example (`main.tex:680-685`) is
insecure against a passive Dolev–Yao adversary: $\mathit{esk}_I$ is sent in plaintext in message 1
and $\mathit{pk}_R \in \mathbf{AN}_{\mathbf{Pub}}$, so the adversary derives the accepted session
key $\mathrm{hash}(\mathit{esk}_I, \mathit{pk}_R)$ (illustrating `main.tex:736`). -/
theorem exampleKeyEst_not_confidential :
    ¬ SessionKeyConfidential exampleKeyEstProtocol
        (.app .hash [.atom (.esk .initiator), .atom (.pk .responder)]) := by
  apply augmentPublicSessionKey_not_confidential
  apply IsAdversaryConstructible.hash
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · apply IsAdversaryConstructible.base
    right
    let msg1 : KeyExchangeStep :=
      ⟨.sendIR, [
        mkAenc [.atom (.id .responder)] (.atom (.pk .responder)),
        .app .hash [mkSenc [.atom (.esk .initiator)] (.atom .presharedKey)],
        .atom (.esk .initiator)
      ]⟩
    exact ⟨msg1, by simp [exampleKeyEstProtocol_eq, exampleGeneratedProtocol_eq, msg1], Or.inl rfl,
      by simp [msg1]⟩
  · apply IsAdversaryConstructible.base
    left
    exact ⟨.pk .responder, pk_mem_publicAtoms .responder, rfl⟩

end

end Papers.arxiv_2304_13249
