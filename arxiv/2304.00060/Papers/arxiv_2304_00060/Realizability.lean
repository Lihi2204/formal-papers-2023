module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harald Ruess, Natarajan Shankar,
   "Evidential Transactions with Cyberlogic", arXiv:2304.00060,
   https://arxiv.org/abs/2304.00060. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Encryption.Scheme
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import Papers.arxiv_2304_00060.ProofSystem

/-!
# Cryptographic Key Infrastructure and BHK Realizability for Cyberlogic

This module formalizes the cryptographic attestation certificate infrastructure (`Prv(K)`,
`Pub(K)`, `Encr`, `Decr`, `c : K ▷ φ`) and the Brouwer-Heyting-Kolmogorov (BHK) realizability
semantics of Cyberlogic from Chapter 2 of Harald Ruess and Natarajan Shankar, *Evidential
Transactions with Cyberlogic* (`arXiv:2304.00060`, `main.tex:454-483`), connecting directly to
`CslibFrontier`'s canonical `Cslib.Crypto.Signature.Scheme` and `Cslib.Crypto.PKE`.

## Main definitions

- `Papers.arxiv_2304_00060.KeyPairCrypto`: principal-indexed public/private key infrastructure
  satisfying `Decr(Pub(K), Encr(Prv(K), φ)) = some φ` (`main.tex:456`).
- `Papers.arxiv_2304_00060.KeyPairCrypto.CertRealizes`: direct cryptographic certificate
  realization `c : K ▷ φ` (`main.tex:461-463`).
- `Papers.arxiv_2304_00060.BHKInterpretation`,
  `Papers.arxiv_2304_00060.BHKInterpretation.Realizer`: BHK realizers for intuitionistic
  connectives, quantifiers, attestations, and knowledge (`main.tex:465-476`).

## Main results

- `KeyPairCrypto.encr_realizes`: every honestly signed statement realizes its attestation.
- `crypto_attest_verify_of_sign`, `crypto_pke_recover_of_encrypt`: soundness bridges to
  `Cslib.Crypto.Signature.Scheme.Correct` and `Cslib.Crypto.PKE.Correct`.
- `BHKInterpretation.bhk_soundness`: every Cyberlogic sequent derivation preserves BHK
  realizability (`main.tex:464-482`).
-/

public section

namespace Papers.arxiv_2304_00060

/-- Public/private key infrastructure for Cyberlogic principals (`main.tex:454-463`): each
principal `K` possesses a key pair `(prv K, pub K)` supporting signing (`encr`) and verification
(`decr`) satisfying `decr (pub K) (encr (prv K) m) = some m` (`main.tex:456`). -/
structure KeyPairCrypto (Principal Msg Cert PK SK : Type) where
  /-- Private key `Prv(K)` of principal `K`. -/
  prv : Principal → SK
  /-- Public key `Pub(K)` of principal `K`. -/
  pub : Principal → PK
  /-- Signing / private-key encryption `Encr(Prv(K), φ)`. -/
  encr : SK → Msg → Cert
  /-- Verification / public-key decryption `Decr(Pub(K), c)`. -/
  decr : PK → Cert → Option Msg
  /-- Soundness law (`main.tex:456`): decrypting with `Pub(K)` recovers a message signed with
  `Prv(K)`. -/
  decr_encr : ∀ K m, decr (pub K) (encr (prv K) m) = some m

/-- Certificate realization predicate `c : K ▷ φ` (`main.tex:461-463`): certificate `c` directly
realizes principal `K`'s attestation of `φ` when `Decr(Pub(K), c) = some φ`. -/
@[expose]
def KeyPairCrypto.CertRealizes {Principal Msg Cert PK SK : Type}
    (C : KeyPairCrypto Principal Msg Cert PK SK) (c : Cert) (K : Principal) (φ : Msg) : Prop :=
  C.decr (C.pub K) c = some φ

/-- Every honestly signed statement realizes its attestation (`main.tex:456, 463`). -/
theorem KeyPairCrypto.encr_realizes {Principal Msg Cert PK SK : Type}
    (C : KeyPairCrypto Principal Msg Cert PK SK) (K : Principal) (φ : Msg) :
    C.CertRealizes (C.encr (C.prv K) φ) K φ :=
  C.decr_encr K φ

/-- Bridge from `CslibFrontier`'s canonical `Cslib.Crypto.Signature.Scheme`: whenever a signature
scheme `S` is correct (`S.Correct`), any family of supported principal key pairs and supported
signatures passes verification (`main.tex:454-463`). -/
theorem crypto_attest_verify_of_sign {PK SK Msg Sig Principal : Type}
    (S : Cslib.Crypto.Signature.Scheme PK SK Msg Sig) (hCorr : S.Correct)
    (keys : Principal → PK × SK)
    (hKeys : ∀ K, keys K ∈ (Cslib.ProbComp.eval S.keyGen).support)
    (K : Principal) (φ : Msg) (σ : Sig)
    (hSig : σ ∈ (Cslib.ProbComp.eval (S.sign (keys K).2 φ)).support) :
    S.verify (keys K).1 φ σ = true :=
  hCorr (keys K) (hKeys K) φ σ hSig

/-- Bridge from `CslibFrontier`'s canonical `Cslib.Crypto.PKE`: whenever a public-key encryption
scheme `E` is correct (`E.Correct`), decrypting any supported ciphertext under a supported key
pair recovers the message (`main.tex:456`). -/
theorem crypto_pke_recover_of_encrypt {PK SK Msg C : Type}
    (E : Cslib.Crypto.PKE PK SK Msg C) (hCorr : E.Correct)
    (keys : PK × SK) (hKeys : keys ∈ (Cslib.ProbComp.eval E.keyGen).support)
    (m : Msg) (ct : C)
    (hCt : ct ∈ (Cslib.ProbComp.eval (E.encrypt keys.1 m)).support) :
    E.decrypt keys.2 ct = some m :=
  hCorr keys hKeys m ct hCt

/-- Concrete BHK realizability interpretation (`main.tex:464-476`): evidence types for atomic
relations paired with a public/private key infrastructure and coalition knowledge predicate. -/
structure BHKInterpretation (sig : Signature.{0}) where
  /-- Domain `Dom(S)` of each sort `S`. -/
  Dom : sig.SortId → Type
  /-- Interpretation of constants. -/
  constInterp : ∀ {s : sig.SortId}, sig.Const s → Dom s
  /-- Interpretation of functions. -/
  funcInterp : ∀ {n : ℕ} {args : Fin n → sig.SortId} {ret : sig.SortId},
    sig.Func n args ret → (∀ i : Fin n, Dom (args i)) → Dom ret
  /-- Evidence type for atomic relations `r(d₁, …, dₙ)`. -/
  AtomEv : ∀ {n : ℕ} {args : Fin n → sig.SortId},
    sig.Rel n args → (∀ i : Fin n, Dom (args i)) → Type
  /-- Certificate type for direct signed attestations of principal `K`. -/
  Cert : Type
  /-- Public key type. -/
  PK : Type
  /-- Private key type. -/
  SK : Type
  /-- Key infrastructure over principals (`Dom sig.principalSort`) and closed formulas. -/
  crypto : KeyPairCrypto (Dom sig.principalSort) (Sentence sig) Cert PK SK
  /-- Coalition knowledge predicate (monotone in the set of principals). -/
  LocalKnow : Set (Dom sig.principalSort) → Prop
  /-- Monotonicity of `LocalKnow` in the principal coalition. -/
  localKnow_mono : ∀ {Q₁ Q₂}, Q₁ ⊆ Q₂ → LocalKnow Q₁ → LocalKnow Q₂

namespace BHKInterpretation

variable {sig : Signature.{0}} (B : BHKInterpretation sig)

/-- Variable environment into a BHK interpretation. -/
@[ext]
structure Env (ctx : List sig.SortId) : Type where
  /-- Assignment of each de Bruijn variable to an element of `B.Dom`. -/
  toFun : ∀ {s : sig.SortId}, Var ctx s → B.Dom s

/-- Empty variable environment. -/
@[expose]
def envNil : B.Env [] := ⟨fun v ↦ nomatch v⟩

/-- Extend a BHK environment with one value. -/
@[expose]
def envCons {ctx : List sig.SortId} {s : sig.SortId} (d : B.Dom s) (ρ : B.Env ctx) :
    B.Env (s :: ctx) :=
  ⟨fun {_} v ↦ match v with
    | .zero => d
    | .succ v => ρ.toFun v⟩

/-- Evaluate a term in `B`. -/
@[expose]
def evalTerm {ctx : List sig.SortId} (ρ : B.Env ctx) :
    ∀ {s : sig.SortId}, Term sig ctx s → B.Dom s
  | _, .var v => ρ.toFun v
  | _, .const c => B.constInterp c
  | _, .func f ts => B.funcInterp f (fun i ↦ evalTerm ρ (ts i))

/-- Pull back a BHK environment along a renaming. -/
@[expose]
def envCompRenaming {ctx ctx' : List sig.SortId} (ρ : B.Env ctx') (r : Renaming ctx ctx') :
    B.Env ctx :=
  ⟨fun v ↦ ρ.toFun (r.toFun v)⟩

/-- Pull back a BHK environment along a substitution. -/
@[expose]
def envCompSubst {ctx ctx' : List sig.SortId} (ρ : B.Env ctx') (σ : Subst sig ctx ctx') :
    B.Env ctx :=
  ⟨fun v ↦ B.evalTerm ρ (σ.toFun v)⟩

theorem evalTerm_rename {ctx ctx' : List sig.SortId} (ρ : B.Env ctx') (r : Renaming ctx ctx')
    {s : sig.SortId} (t : Term sig ctx s) :
    B.evalTerm ρ (Term.rename r t) = B.evalTerm (B.envCompRenaming ρ r) t := by
  induction t with
  | var _ | const _ => rfl
  | func f ts ih => simp only [Term.rename_func, evalTerm]; congr 1; funext i; exact ih i

theorem evalTerm_subst {ctx ctx' : List sig.SortId} (ρ : B.Env ctx') (σ : Subst sig ctx ctx')
    {s : sig.SortId} (t : Term sig ctx s) :
    B.evalTerm ρ (Term.subst σ t) = B.evalTerm (B.envCompSubst ρ σ) t := by
  induction t with
  | var _ | const _ => rfl
  | func f ts ih => simp only [Term.subst_func, evalTerm]; congr 1; funext i; exact ih i

/-- BHK evidence type `Realizer B ρ φ` implementing the Brouwer-Heyting-Kolmogorov clauses of
`main.tex:465-474`:
- `PUnit` (`*`) for `⊤`, `PEmpty` for `⊥`;
- product `×` (`(c, d)`) for `φ ∧ ψ`;
- disjoint sum `⊕` (`inl c` / `inr d`) for `φ ∨ ψ`;
- function space `→` for `φ ⇒ ψ`;
- dependent product `(d : B.Dom s) → …` for `(∀ x : S) φ`;
- dependent pair `(d : B.Dom s) × …` for `(∃ x : S) φ`;
- attestation and coalition-knowledge evidence types. -/
@[expose]
def Realizer : ∀ {ctx : List sig.SortId}, B.Env ctx → Formula sig ctx → Type
  | _, _, .top => PUnit
  | _, _, .bot => PEmpty
  | _, ρ, .rel r ts => B.AtomEv r (fun i ↦ B.evalTerm ρ (ts i))
  | _, ρ, .attest _ φ => Realizer ρ φ
  | _, ρ, .know Q φ => PLift (B.LocalKnow (B.evalTerm ρ '' Q)) → Realizer ρ φ
  | _, ρ, .and φ ψ => Realizer ρ φ × Realizer ρ ψ
  | _, ρ, .or φ ψ => Realizer ρ φ ⊕ Realizer ρ ψ
  | _, ρ, .imp φ ψ => Realizer ρ φ → Realizer ρ ψ
  | _, ρ, .all s φ => (d : B.Dom s) → Realizer (B.envCons d ρ) φ
  | _, ρ, .ex s φ => (d : B.Dom s) × Realizer (B.envCons d ρ) φ

/-- Constructive realizability predicate `IsRealizable B ρ φ`: formula `φ` has a BHK realizer
under environment `ρ` (`main.tex:479`). -/
@[expose]
def IsRealizable {ctx : List sig.SortId} (ρ : B.Env ctx) (φ : Formula sig ctx) : Prop :=
  Nonempty (B.Realizer ρ φ)

/-- Transport a BHK realizer across variable renaming. -/
noncomputable def realizerRename {ctx ctx' : List sig.SortId} (ρ : B.Env ctx')
    (r : Renaming ctx ctx') :
    (φ : Formula sig ctx) →
      B.Realizer ρ (Formula.rename r φ) ≃ B.Realizer (B.envCompRenaming ρ r) φ
  | .top => Equiv.refl _
  | .bot => Equiv.refl _
  | .rel _ ts =>
    Equiv.cast (by
      have hts : (fun i ↦ B.evalTerm ρ (Term.rename r (ts i))) =
          (fun i ↦ B.evalTerm (B.envCompRenaming ρ r) (ts i)) := by
        funext i; exact B.evalTerm_rename ρ r (ts i)
      simp only [Formula.rename, Realizer, hts])
  | .attest _ φ => realizerRename ρ r φ
  | .know Q φ =>
    have hQ : B.evalTerm ρ '' (Term.rename r '' Q) =
        B.evalTerm (B.envCompRenaming ρ r) '' Q := by
      rw [Set.image_image]; ext _; simp only [Set.mem_image, B.evalTerm_rename]
    Equiv.arrowCongr (Equiv.cast (by rw [hQ])) (realizerRename ρ r φ)
  | .and φ ψ => Equiv.prodCongr (realizerRename ρ r φ) (realizerRename ρ r ψ)
  | .or φ ψ => Equiv.sumCongr (realizerRename ρ r φ) (realizerRename ρ r ψ)
  | .imp φ ψ => Equiv.arrowCongr (realizerRename ρ r φ) (realizerRename ρ r ψ)
  | .all s φ =>
    Equiv.piCongrRight fun d ↦
      have hlift : B.envCompRenaming (B.envCons d ρ) (Renaming.lift s r) =
          B.envCons d (B.envCompRenaming ρ r) := by
        ext _ v; cases v <;> rfl
      (realizerRename (B.envCons d ρ) (Renaming.lift s r) φ).trans (Equiv.cast (by rw [hlift]))
  | .ex s φ =>
    Equiv.sigmaCongrRight fun d ↦
      have hlift : B.envCompRenaming (B.envCons d ρ) (Renaming.lift s r) =
          B.envCons d (B.envCompRenaming ρ r) := by
        ext _ v; cases v <;> rfl
      (realizerRename (B.envCons d ρ) (Renaming.lift s r) φ).trans (Equiv.cast (by rw [hlift]))

/-- Transport a BHK realizer across simultaneous substitution. -/
noncomputable def realizerSubst {ctx ctx' : List sig.SortId} (ρ : B.Env ctx')
    (σ : Subst sig ctx ctx') :
    (φ : Formula sig ctx) →
      B.Realizer ρ (Formula.subst σ φ) ≃ B.Realizer (B.envCompSubst ρ σ) φ
  | .top => Equiv.refl _
  | .bot => Equiv.refl _
  | .rel _ ts =>
    Equiv.cast (by
      have hts : (fun i ↦ B.evalTerm ρ (Term.subst σ (ts i))) =
          (fun i ↦ B.evalTerm (B.envCompSubst ρ σ) (ts i)) := by
        funext i; exact B.evalTerm_subst ρ σ (ts i)
      simp only [Formula.subst, Realizer, hts])
  | .attest _ φ => realizerSubst ρ σ φ
  | .know Q φ =>
    have hQ : B.evalTerm ρ '' (Term.subst σ '' Q) =
        B.evalTerm (B.envCompSubst ρ σ) '' Q := by
      rw [Set.image_image]; ext _; simp only [Set.mem_image, B.evalTerm_subst]
    Equiv.arrowCongr (Equiv.cast (by rw [hQ])) (realizerSubst ρ σ φ)
  | .and φ ψ => Equiv.prodCongr (realizerSubst ρ σ φ) (realizerSubst ρ σ ψ)
  | .or φ ψ => Equiv.sumCongr (realizerSubst ρ σ φ) (realizerSubst ρ σ ψ)
  | .imp φ ψ => Equiv.arrowCongr (realizerSubst ρ σ φ) (realizerSubst ρ σ ψ)
  | .all s φ =>
    Equiv.piCongrRight fun d ↦
      have hlift : B.envCompSubst (B.envCons d ρ) (Subst.lift s σ) =
          B.envCons d (B.envCompSubst ρ σ) := by
        ext _ v
        cases v with
        | zero => rfl
        | succ v =>
          change B.evalTerm (B.envCons d ρ) (Term.rename (Renaming.shift s) (σ.toFun v)) = _
          exact B.evalTerm_rename (B.envCons d ρ) (Renaming.shift s) (σ.toFun v)
      (realizerSubst (B.envCons d ρ) (Subst.lift s σ) φ).trans (Equiv.cast (by rw [hlift]))
  | .ex s φ =>
    Equiv.sigmaCongrRight fun d ↦
      have hlift : B.envCompSubst (B.envCons d ρ) (Subst.lift s σ) =
          B.envCons d (B.envCompSubst ρ σ) := by
        ext _ v
        cases v with
        | zero => rfl
        | succ v =>
          change B.evalTerm (B.envCons d ρ) (Term.rename (Renaming.shift s) (σ.toFun v)) = _
          exact B.evalTerm_rename (B.envCons d ρ) (Renaming.shift s) (σ.toFun v)
      (realizerSubst (B.envCons d ρ) (Subst.lift s σ) φ).trans (Equiv.cast (by rw [hlift]))

/-- BHK realizability soundness (`main.tex:464-482`): under any BHK interpretation where coalition
knowledge holds (`∀ Q, B.LocalKnow Q`), every derivable Cyberlogic sequent `Γ ⊢ φ` maps realizers
of `Γ` to a realizer of `φ`. -/
theorem bhk_soundness {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ : Formula sig ctx}
    (hKnow : ∀ Q, B.LocalKnow Q) (d : Deriv sig Γ φ) (ρ : B.Env ctx)
    (hΓ : ∀ ψ ∈ Γ, B.IsRealizable ρ ψ) : B.IsRealizable ρ φ := by
  rcases d.toDerivN with ⟨_, hn⟩
  clear d
  induction hn with
  | ax _ _ h => exact hΓ _ h
  | topR => exact ⟨PUnit.unit⟩
  | botL h =>
    rcases hΓ _ h with ⟨e⟩
    exact nomatch e
  | andR _ _ ih₁ ih₂ =>
    rcases ih₁ ρ hΓ with ⟨c⟩
    rcases ih₂ ρ hΓ with ⟨d'⟩
    exact ⟨(c, d')⟩
  | andL h _ ih =>
    rcases hΓ _ h with ⟨⟨c, d'⟩⟩
    refine ih ρ (fun _ hχ ↦ ?_)
    rcases List.mem_cons.mp hχ with rfl | hχ
    · exact ⟨c⟩
    · rcases List.mem_cons.mp hχ with rfl | hχ
      · exact ⟨d'⟩
      · exact hΓ _ hχ
  | orR1 _ ih =>
    rcases ih ρ hΓ with ⟨c⟩
    exact ⟨Sum.inl c⟩
  | orR2 _ ih =>
    rcases ih ρ hΓ with ⟨c⟩
    exact ⟨Sum.inr c⟩
  | orL h _ _ ih₁ ih₂ =>
    rcases hΓ _ h with ⟨c | d'⟩
    · exact ih₁ ρ (fun _ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ ⟨c⟩) (hΓ _))
    · exact ih₂ ρ (fun _ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ ⟨d'⟩) (hΓ _))
  | impR _ ih =>
    exact ⟨fun c ↦ Classical.choice
      (ih ρ (fun _ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ ⟨c⟩) (hΓ _)))⟩
  | impL h _ _ ih₁ ih₂ =>
    rcases hΓ _ h with ⟨f⟩
    rcases ih₁ ρ hΓ with ⟨c⟩
    exact ih₂ ρ (fun _ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ ⟨f c⟩) (hΓ _))
  | allR _ ih =>
    refine ⟨fun d ↦ Classical.choice (ih (B.envCons d ρ) (fun _ hχ ↦ ?_))⟩
    rcases List.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
    rcases hΓ ψ hψ with ⟨c⟩
    exact ⟨(B.realizerRename (B.envCons d ρ) (Renaming.shift _) ψ).symm c⟩
  | @allL _ _ _ _ φ _ t h _ ih =>
    rcases hΓ _ h with ⟨f⟩
    have hinst : B.IsRealizable ρ (Formula.subst0 φ t) := by
      have heqv : B.envCompSubst ρ (Subst.single t) = B.envCons (B.evalTerm ρ t) ρ := by
        ext _ v; cases v <;> rfl
      refine ⟨(B.realizerSubst ρ (Subst.single t) φ).symm (heqv.symm ▸ f (B.evalTerm ρ t))⟩
    exact ih ρ (fun _ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ hinst) (hΓ _))
  | exR t _ ih =>
    rcases ih ρ hΓ with ⟨c⟩
    have heqv : B.envCompSubst ρ (Subst.single t) = B.envCons (B.evalTerm ρ t) ρ := by
      ext _ v; cases v <;> rfl
    exact ⟨⟨B.evalTerm ρ t, heqv ▸ (B.realizerSubst ρ (Subst.single t) _ c)⟩⟩
  | exL h _ ih =>
    rcases hΓ _ h with ⟨⟨d, c⟩⟩
    have hres := ih (B.envCons d ρ) (fun _ hχ ↦ by
      rcases List.mem_cons.mp hχ with rfl | hχ
      · exact ⟨c⟩
      · rcases List.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
        rcases hΓ ψ hψ with ⟨c'⟩
        exact ⟨(B.realizerRename (B.envCons d ρ) (Renaming.shift _) ψ).symm c'⟩)
    rcases hres with ⟨r⟩
    exact ⟨B.realizerRename (B.envCons d ρ) (Renaming.shift _) _ r⟩
  | attestR _ ih => exact ih ρ hΓ
  | @attestL _ _ _ k φ _ h _ ih =>
    exact ih ρ (fun _ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ hΓ (.attest k φ) h) (hΓ _))
  | knowR hΔ _ ih =>
    refine ⟨fun _ ↦ Classical.choice (ih ρ (fun ψ hψ ↦ hΓ ψ (hΔ ψ hψ).1))⟩
  | knowL h _ ih =>
    rcases hΓ _ h with ⟨f⟩
    exact ih ρ (fun _ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ ⟨f ⟨hKnow _⟩⟩) (hΓ _))

end BHKInterpretation

end Papers.arxiv_2304_00060
