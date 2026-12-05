module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Battarbee, Delaram Kahrobaei,
   Ludovic Perret, Siamak F. Shahandashti, "SPDH-Sign: towards Efficient, Post-quantum
   Group-based Signatures", arXiv:2304.12900, https://arxiv.org/abs/2304.12900. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Basic
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Identification
public import Papers.arxiv_2304_12900.SemidirectAction
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SPDH-ID Identification Scheme and Eavesdropping Security (Sections 1.2 and 3.1)

This module formalizes Section 1.2 (identification schemes, transcripts, completeness, special
soundness, special honest-verifier zero knowledge, and the direct, eavesdropping, and inversion
attack games by direct reuse of `Cslib.Crypto.Protocols.SigmaProtocol`) and Section 3.1 (Protocol 1
`SPDH-ID`, Theorem `zkp-properties`, and Theorem `thm:id-security`) of `arXiv:2304.12900`.

## Main definitions

* `Papers.arxiv_2304_12900.SpdhSecret`, `Papers.arxiv_2304_12900.SpdhPublic`: secret and
  public key spaces for `N`-fold `SPDH-ID`.
* `Papers.arxiv_2304_12900.spdhRelAll`, `Papers.arxiv_2304_12900.spdhRelAny`: full
  `N`-coordinate and single-coordinate witness relations.
* `Papers.arxiv_2304_12900.spdhKeyGen`, `Papers.arxiv_2304_12900.spdhSigma`: Protocol 1
  (`SPDH-ID_{g, φ}(N)`).
* `Papers.arxiv_2304_12900.spdhSimulate`, `Papers.arxiv_2304_12900.spdhExtractAny`:
  special HVZK simulator and transcript-only extractor.
* `Papers.arxiv_2304_12900.sdlpOfOneWayAny`, `Papers.arxiv_2304_12900.spdhIdToSdlp`:
  self-randomizing reduction from the single-coordinate inversion game and eavesdropping
  impersonators to the SDLP game.

## Main results

* `Papers.arxiv_2304_12900.spdhSigma_complete`,
  `Papers.arxiv_2304_12900.spdhSigma_specialSoundness_one`,
  `Papers.arxiv_2304_12900.spdhSigma_specialSoundness_any`,
  `Papers.arxiv_2304_12900.spdhSigma_specialHVZK`: Theorem `zkp-properties`.
* `Papers.arxiv_2304_12900.not_transcriptOnly_full_specialSoundness`: counterexample showing
  that for `N ≥ 2` and `period g φ ≥ 2`, no transcript-only extractor can recover all `N` secret
  coordinates from two transcripts with distinct challenges.
* `Papers.arxiv_2304_12900.oneWayGame_spdhRelAny_le_sdlpGame`: self-randomizing reduction from
  single-coordinate inversion to SDLP.
* `Papers.arxiv_2304_12900.spdhId_eavesdrop_security`: Theorem `thm:id-security`,
  `eav-adv(A, SPDH-ID_{g, φ}(N)) ≤ √(sdlp-adv(B, (g, φ))) + 1 / 2^N`.
-/

public section

namespace Papers.arxiv_2304_12900

open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol Cslib.Probability

/-! ### Section 1.2: Upstream Identification Scheme Framework -/

/-- An identification scheme (Section 1.2, `main.tex:231-247`) is modeled directly by
`Cslib.Crypto.Protocols.SigmaProtocol`. -/
abbrev IdentificationScheme := SigmaProtocol

/-- Completeness of an identification scheme (`main.tex:300-302`). -/
abbrev IdComplete := @SigmaProtocol.Complete

/-- Special soundness of an identification scheme (`main.tex:388-394`, `def:knowledge`). -/
abbrev IdSpecialSoundness := @SigmaProtocol.SpecialSoundness

/-- Special honest-verifier zero knowledge (`main.tex:388-394`, `def:knowledge`). -/
abbrev IdSpecialHVZK := @SigmaProtocol.SpecialHVZK

/-- Direct attack game (`main.tex:306-313`, Boneh–Shoup Attack Game 18.1). -/
noncomputable abbrev idDirectAttack := @SigmaProtocol.directAttack

/-- Eavesdropping attack game (`main.tex:343-351`, Boneh–Shoup Attack Game 18.2). -/
noncomputable abbrev idEavesdropAttack := @SigmaProtocol.eavesdropAttack

/-- Inversion attack game (`main.tex:398-405`, Boneh–Shoup Attack Game 19.2). -/
noncomputable abbrev idInversionAttack := @SigmaProtocol.oneWayGame

/-! ### Section 3.1: Protocol 1 (`SPDH-ID`) -/

section SpdhId

variable {G : Type} [Group G] [Finite G]

/-- Secret key type `ℤ_n^N` of `SPDH-ID_{g, φ}(N)` (`main.tex:629-647`). -/
abbrev SpdhSecret (g : G) (φ : MulAut G) (N : ℕ) :=
  Fin N → ZMod (period g φ)

/-- Public key type `𝒳_{g, φ}^N × 𝒳_{g, φ}^N` of `SPDH-ID_{g, φ}(N)` (`main.tex:647`). -/
abbrev SpdhPublic (g : G) (φ : MulAut G) (N : ℕ) :=
  (Fin N → CycleElem g φ) × (Fin N → CycleElem g φ)

/-- Full `N`-coordinate binary relation `ℛ ⊂ ℤ_n^N × (𝒳_{g, φ}^N × 𝒳_{g, φ}^N)`
(`main.tex:629-630`): `s_i ⊛ X_i = Y_i` for every `i : Fin N`. -/
def spdhRelAll (g : G) (φ : MulAut G) (N : ℕ)
    (s : SpdhSecret g φ N) (pk : SpdhPublic g φ N) : Prop :=
  ∀ i : Fin N, s i +ᵥ pk.1 i = pk.2 i

/-- Single-coordinate (relaxed OR) relation: `s_i ⊛ X_i = Y_i` for at least one `i : Fin N`. -/
def spdhRelAny (g : G) (φ : MulAut G) (N : ℕ)
    (s : SpdhSecret g φ N) (pk : SpdhPublic g φ N) : Prop :=
  ∃ i : Fin N, s i +ᵥ pk.1 i = pk.2 i

/-- Key generation `KeyGen_{g, φ}(N)` of Protocol 1 (`main.tex:641-647`, Figure 7
`main.tex:828-838`): sample `X_i ← 𝒳_{g, φ}`, `s_i ← ℤ_n` uniformly, set `Y_i := s_i ⊛ X_i`. -/
noncomputable def spdhKeyGen (g : G) (φ : MulAut G) (N : ℕ) :
    PMF (SpdhSecret g φ N × SpdhPublic g φ N) := do
  let X ← PMF.uniformOfFintype (Fin N → CycleElem g φ)
  let s ← PMF.uniformOfFintype (SpdhSecret g φ N)
  return (s, (X, fun i => s i +ᵥ X i))

/-- Every key pair in the support of `spdhKeyGen` satisfies the full relation `spdhRelAll`. -/
theorem spdhKeyGen_support_relAll (g : G) (φ : MulAut G) (N : ℕ) :
    ∀ key ∈ (spdhKeyGen g φ N).support, spdhRelAll g φ N key.1 key.2 := by
  intro key hkey
  simp only [spdhKeyGen, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey
  obtain ⟨X, -, s, -, rfl⟩ := hkey
  intro i
  rfl

/-- Protocol 1 (`SPDH-ID_{g, φ}(N)`, `main.tex:634-721`): `N`-fold parallel execution of the
group-action Sigma protocol on `(ℤ_n, 𝒳_{g, φ}, ⊛)`. Challenge bit `false` represents `0` and
`true` represents `1`. -/
noncomputable def spdhSigma (g : G) (φ : MulAut G) [DecidableEq G] (N : ℕ) :
    SigmaProtocol (SpdhSecret g φ N) (SpdhPublic g φ N)
      (Fin N → CycleElem g φ) (Fin N → Bool) (SpdhSecret g φ N) where
  State := Fin N → ZMod (period g φ)
  commit _ pk :=
    (PMF.uniformOfFintype (Fin N → ZMod (period g φ))).map fun t =>
      (fun i => t i +ᵥ pk.1 i, t)
  respond s _ t c := fun i => if c i then t i - s i else t i
  verify pk I c p :=
    decide (∀ i : Fin N, (if c i then p i +ᵥ pk.2 i else p i +ᵥ pk.1 i) = I i)

/-- Acceptance characterization for `spdhSigma`. -/
theorem spdhSigma_accepts_iff (g : G) (φ : MulAut G) [DecidableEq G] (N : ℕ)
    (pk : SpdhPublic g φ N) (I : Fin N → CycleElem g φ) (c : Fin N → Bool)
    (p : SpdhSecret g φ N) :
    (spdhSigma g φ N).Accepts pk I c p ↔
      ∀ i : Fin N, (if c i then p i +ᵥ pk.2 i else p i +ᵥ pk.1 i) = I i := by
  simp only [SigmaProtocol.Accepts, spdhSigma, decide_eq_true_eq]

/-- The commitment marginal of `spdhSigma` is uniform on `𝒳_{g, φ}^N`. -/
theorem spdhSigma_commit_map_fst (g : G) (φ : MulAut G) [DecidableEq G] (N : ℕ)
    (s : SpdhSecret g φ N) (pk : SpdhPublic g φ N) :
    ((spdhSigma g φ N).commit s pk).map Prod.fst =
      PMF.uniformOfFintype (Fin N → CycleElem g φ) := by
  let e : SpdhSecret g φ N ≃ (Fin N → CycleElem g φ) :=
    Equiv.piCongrRight fun i =>
      Equiv.ofBijective (fun t : ZMod (period g φ) => t +ᵥ pk.1 i)
        (zmodAction_bijective_right g φ (pk.1 i))
  rw [spdhSigma, PMF.map_comp]
  exact PMF.uniformOfFintype_map_equiv e

/-- Honest-verifier zero-knowledge simulator for `SPDH-ID_{g, φ}(N)` (`main.tex:745`):
sample `p_i ← ℤ_n` uniformly and set `I_i := p_i ⊛ Y_i` if `c_i = 1`, else `p_i ⊛ X_i`. -/
noncomputable def spdhSimulate (g : G) (φ : MulAut G) (N : ℕ)
    (pk : SpdhPublic g φ N) (c : Fin N → Bool) :
    PMF ((Fin N → CycleElem g φ) × SpdhSecret g φ N) :=
  (PMF.uniformOfFintype (SpdhSecret g φ N)).map fun p =>
    (fun i => if c i then p i +ᵥ pk.2 i else p i +ᵥ pk.1 i, p)

/-- Transcript-only extractor for `SPDH-ID_{g, φ}(N)` (`main.tex:744`): at every coordinate `i`,
outputs `p'_i - p_i` when `c_i = 1` and `p_i - p'_i` when `c_i = 0`, without inspecting `pk` or
computing discrete logarithms. -/
noncomputable def spdhExtractAny (g : G) (φ : MulAut G) (N : ℕ)
    (_pk : SpdhPublic g φ N) (_I : Fin N → CycleElem g φ)
    (c : Fin N → Bool) (p : SpdhSecret g φ N)
    (_c' : Fin N → Bool) (p' : SpdhSecret g φ N) : SpdhSecret g φ N :=
  fun i => if c i then p' i - p i else p i - p' i

/-- **Theorem `zkp-properties` (1: Completeness)** (`main.tex:727-743`):
`SPDH-ID_{g, φ}(N)` is complete for `spdhRelAll` for every `N : ℕ`. -/
theorem spdhSigma_complete (g : G) (φ : MulAut G) [DecidableEq G] (N : ℕ) :
    (spdhSigma g φ N).Complete (spdhRelAll g φ N) := by
  intro s pk hR c tz htz
  simp only [SigmaProtocol.transcript, spdhSigma, PMF.map_comp, PMF.mem_support_map_iff] at htz
  obtain ⟨t, -, rfl⟩ := htz
  rw [spdhSigma_accepts_iff]
  intro i
  simp only [Function.comp_apply]
  cases hci : c i
  · simp
  · simp only [↓reduceIte, ← hR i, ← add_vadd, sub_add_cancel]

/-- Coordinatewise extraction lemma: if two accepting transcripts agree on `I` and differ at
challenge bit `i`, then `spdhExtractAny` recovers `s_i` at coordinate `i`. -/
theorem spdhExtractAny_coord (g : G) (φ : MulAut G) [DecidableEq G] (N : ℕ)
    {pk : SpdhPublic g φ N} {I : Fin N → CycleElem g φ}
    {c c' : Fin N → Bool} {p p' : SpdhSecret g φ N}
    (hacc : (spdhSigma g φ N).Accepts pk I c p)
    (hacc' : (spdhSigma g φ N).Accepts pk I c' p')
    {i : Fin N} (hci : c i ≠ c' i) :
    spdhExtractAny g φ N pk I c p c' p' i +ᵥ pk.1 i = pk.2 i := by
  rw [spdhSigma_accepts_iff] at hacc hacc'
  have hi := hacc i
  have hi' := hacc' i
  unfold spdhExtractAny
  cases hc : c i <;> cases hc' : c' i
  · exact absurd (hc.trans hc'.symm) hci
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hi ⊢
    simp only [hc', ↓reduceIte] at hi'
    have heq : p' i +ᵥ pk.2 i = p i +ᵥ pk.1 i := hi'.trans hi.symm
    have hact := congrArg (fun x => (-p' i) +ᵥ x) heq
    simp only [← add_vadd, neg_add_cancel, zero_vadd] at hact
    simpa only [sub_eq_neg_add] using hact.symm
  · simp only [hc, ↓reduceIte] at hi ⊢
    simp only [hc', Bool.false_eq_true, ↓reduceIte] at hi'
    have heq : p i +ᵥ pk.2 i = p' i +ᵥ pk.1 i := hi.trans hi'.symm
    have hact := congrArg (fun x => (-p i) +ᵥ x) heq
    simp only [← add_vadd, neg_add_cancel, zero_vadd] at hact
    simpa only [sub_eq_neg_add] using hact.symm
  · exact absurd (hc.trans hc'.symm) hci

/-- **Theorem `zkp-properties` (2: Special soundness for `N = 1`)** (`main.tex:727-744`):
for `N = 1`, `SPDH-ID_{g, φ}(1)` has full special soundness with the transcript-only extractor
`spdhExtractAny`. -/
theorem spdhSigma_specialSoundness_one (g : G) (φ : MulAut G) [DecidableEq G] :
    (spdhSigma g φ 1).SpecialSoundness (spdhRelAll g φ 1) (spdhExtractAny g φ 1) := by
  intro pk I c p c' p' hc hacc hacc' i
  have hi : c i ≠ c' i := by
    intro heq
    apply hc
    funext j
    rw [Subsingleton.elim j i]
    exact heq
  exact spdhExtractAny_coord g φ 1 hacc hacc' hi

/-- **Theorem `zkp-properties` (2: Single-coordinate special soundness for all `N`)**:
for every `N : ℕ`, two accepting transcripts with the same commitment and distinct challenges
`c ≠ c'` allow `spdhExtractAny` to recover the secret at every coordinate where `c` and `c'`
differ, yielding special soundness for `spdhRelAny`. -/
theorem spdhSigma_specialSoundness_any (g : G) (φ : MulAut G) [DecidableEq G] (N : ℕ) :
    (spdhSigma g φ N).SpecialSoundness (spdhRelAny g φ N) (spdhExtractAny g φ N) := by
  intro pk I c p c' p' hc hacc hacc'
  have hex : ∃ i : Fin N, c i ≠ c' i := by
    by_contra hall
    push Not at hall
    exact hc (funext hall)
  obtain ⟨i, hi⟩ := hex
  exact ⟨i, spdhExtractAny_coord g φ N hacc hacc' hi⟩

/-- **Discrepancy witness for `zkp-properties` (2) when `N ≥ 2` and `period g φ ≥ 2`**:
no transcript-only extractor `extract(I, c, p, c', p')` (as in Definition `def:knowledge`,
`main.tex:391`) can recover the full `N`-tuple witness `sk` satisfying `spdhRelAll`, because two
distinct keys sharing coordinate `0` and differing at coordinate `1` admit identical accepting
transcripts for challenges differing only at coordinate `0`. -/
theorem not_transcriptOnly_full_specialSoundness (g : G) (φ : MulAut G) [DecidableEq G]
    {N : ℕ} (hN : 2 ≤ N) (hn : 2 ≤ period g φ) :
    ¬ ∃ extract : (Fin N → CycleElem g φ) → (Fin N → Bool) → SpdhSecret g φ N →
        (Fin N → Bool) → SpdhSecret g φ N → SpdhSecret g φ N,
      ∀ pk I c p c' p', c ≠ c' →
        (spdhSigma g φ N).Accepts pk I c p →
        (spdhSigma g φ N).Accepts pk I c' p' →
        spdhRelAll g φ N (extract I c p c' p') pk := by
  rintro ⟨extract, hex⟩
  let x₀ : CycleElem g φ := cycleOf g φ 0
  let x₁ : CycleElem g φ := (1 : ZMod (period g φ)) +ᵥ x₀
  let X : Fin N → CycleElem g φ := fun _ => x₀
  let pk₁ : SpdhPublic g φ N := (X, X)
  let pk₂ : SpdhPublic g φ N := (X, fun i => if i.1 = 0 then x₀ else x₁)
  let c : Fin N → Bool := fun _ => false
  let c' : Fin N → Bool := fun i => decide (i.1 = 0)
  let z0 : SpdhSecret g φ N := fun _ => 0
  have hne : c ≠ c' := by
    intro heq
    have h0 := congrFun heq ⟨0, by omega⟩
    simp [c, c'] at h0
  have ha1 : (spdhSigma g φ N).Accepts pk₁ X c z0 := by
    rw [spdhSigma_accepts_iff]
    intro i
    simp [c, z0, pk₁, X]
  have ha1' : (spdhSigma g φ N).Accepts pk₁ X c' z0 := by
    rw [spdhSigma_accepts_iff]
    intro i
    by_cases hi : i.1 = 0 <;> simp [c', hi, z0, pk₁, X]
  have ha2 : (spdhSigma g φ N).Accepts pk₂ X c z0 := by
    rw [spdhSigma_accepts_iff]
    intro i
    simp [c, z0, pk₂, X]
  have ha2' : (spdhSigma g φ N).Accepts pk₂ X c' z0 := by
    rw [spdhSigma_accepts_iff]
    intro i
    by_cases hi : i.1 = 0 <;> simp [c', hi, z0, pk₂, X]
  have hr1 := hex pk₁ X c z0 c' z0 hne ha1 ha1' ⟨1, by omega⟩
  have hr2 := hex pk₂ X c z0 c' z0 hne ha2 ha2' ⟨1, by omega⟩
  simp only [pk₁, pk₂, X, Nat.one_ne_zero, ↓reduceIte] at hr1 hr2
  have h01 : (0 : ZMod (period g φ)) = 1 := by
    have hval1 : extract X c z0 c' z0 ⟨1, by omega⟩ = 0 :=
      (zmodAction_eq_self_iff g φ _ x₀).mp hr1
    have hval2 : extract X c z0 c' z0 ⟨1, by omega⟩ = 1 :=
      zmodAction_free g φ hr2
    exact hval1.symm.trans hval2
  have : Nontrivial (ZMod (period g φ)) := ZMod.nontrivial_iff.mpr (by omega)
  exact zero_ne_one h01

/-- **Theorem `zkp-properties` (3: Special honest-verifier zero knowledge)** (`main.tex:727-746`):
`SPDH-ID_{g, φ}(N)` satisfies exact special HVZK for `spdhRelAll` with simulator `spdhSimulate`. -/
theorem spdhSigma_specialHVZK (g : G) (φ : MulAut G) [DecidableEq G] (N : ℕ) :
    (spdhSigma g φ N).SpecialHVZK (spdhRelAll g φ N) (spdhSimulate g φ N) where
  accepts pk c tz htz := by
    simp only [spdhSimulate, PMF.mem_support_map_iff] at htz
    obtain ⟨p, -, rfl⟩ := htz
    rw [spdhSigma_accepts_iff]
    intro i
    rfl
  transcript_eq s pk hR c := by
    let e : SpdhSecret g φ N ≃ SpdhSecret g φ N :=
      { toFun := fun p i => if c i then p i + s i else p i
        invFun := fun t i => if c i then t i - s i else t i
        left_inv := fun p => by
          funext i
          cases hci : c i <;> simp [hci]
        right_inv := fun t => by
          funext i
          cases hci : c i <;> simp [hci] }
    have hunif :
        (PMF.uniformOfFintype (SpdhSecret g φ N)).map e =
          PMF.uniformOfFintype (SpdhSecret g φ N) :=
      PMF.uniformOfFintype_map_equiv e
    rw [SigmaProtocol.transcript, spdhSigma, PMF.map_comp, ← hunif, PMF.map_comp, spdhSimulate]
    congr 1
    funext p
    simp only [Function.comp_apply, Prod.mk.injEq]
    constructor
    · funext i
      cases hci : c i
      · simp [e, hci]
      · simp only [e, hci, ↓reduceIte, ← hR i, add_vadd, Equiv.coe_fn_mk]
    · funext i
      cases hci : c i <;> simp [e, hci]

/-! ### Self-Randomizing Reduction to SDLP and Theorem `thm:id-security` -/

/-- Self-randomizing reduction converting an adversary `B` for the single-coordinate inversion
game `oneWayGame (spdhKeyGen g φ N) (spdhRelAny g φ N)` into an SDLP adversary on `(g, φ)`:
given an SDLP challenge `y = x ⊛ 1`, it samples `a, b ← ℤ_n^N`, forms `N` independent uniform
key pairs `(X_i, Y_i) = (a_i ⊛ 1, b_i ⊛ y)`, runs `B(X, Y)`, finds any valid coordinate `i`
with `s_i ⊛ X_i = Y_i`, and outputs `s_i + a_i - b_i = x`. -/
noncomputable def sdlpOfOneWayAny (g : G) (φ : MulAut G) [DecidableEq G] (N : ℕ)
    (B : SpdhPublic g φ N → PMF (SpdhSecret g φ N))
    (y : CycleElem g φ) : PMF (ZMod (period g φ)) := do
  let a ← PMF.uniformOfFintype (SpdhSecret g φ N)
  let b ← PMF.uniformOfFintype (SpdhSecret g φ N)
  let X : Fin N → CycleElem g φ := fun i => a i +ᵥ cycleOf g φ 0
  let Y : Fin N → CycleElem g φ := fun i => b i +ᵥ y
  let s ← B (X, Y)
  match (List.finRange N).find? (fun i => decide (s i +ᵥ X i = Y i)) with
  | some i => return s i + a i - b i
  | none => return 0

/-- For every fixed `x ∈ ℤ_n`, self-randomizing `y = x ⊛ 1` with independent uniform
`a, b ∈ ℤ_n^N` produces the exact public-key marginal of `spdhKeyGen g φ N`, and any valid
single-coordinate witness `s` recovers `x` exactly. -/
theorem oneWayGame_spdhRelAny_le_sdlpGame (g : G) (φ : MulAut G) [DecidableEq G] (N : ℕ)
    [∀ s pk, Decidable (spdhRelAny g φ N s pk)]
    (B : SpdhPublic g φ N → PMF (SpdhSecret g φ N)) :
    oneWayGame (spdhKeyGen g φ N) (spdhRelAny g φ N) B true ≤
      sdlpGame g φ (sdlpOfOneWayAny g φ N B) true := by
  have hstep : ∀ x : ZMod (period g φ),
      oneWayGame (spdhKeyGen g φ N) (spdhRelAny g φ N) B true ≤
        ((sdlpOfOneWayAny g φ N B (x +ᵥ cycleOf g φ 0)).bind fun x' =>
          PMF.pure (decide (x' = x))) true := by
    intro x
    let eA : SpdhSecret g φ N ≃ (Fin N → CycleElem g φ) :=
      Equiv.piCongrRight fun _ =>
        Equiv.ofBijective (fun u : ZMod (period g φ) => u +ᵥ cycleOf g φ 0)
          (zmodAction_bijective_right g φ (cycleOf g φ 0))
    have hpk :
        oneWayGame (spdhKeyGen g φ N) (spdhRelAny g φ N) B =
          (PMF.uniformOfFintype (SpdhSecret g φ N)).bind fun a =>
            (PMF.uniformOfFintype (SpdhSecret g φ N)).bind fun b =>
              (B (fun i => a i +ᵥ cycleOf g φ 0, fun i => b i +ᵥ (x +ᵥ cycleOf g φ 0))).bind
                fun s =>
                  PMF.pure (decide (spdhRelAny g φ N s
                    (fun i => a i +ᵥ cycleOf g φ 0, fun i => b i +ᵥ (x +ᵥ cycleOf g φ 0)))) := by
      simp only [oneWayGame, spdhKeyGen, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.bind_bind, PMF.pure_bind]
      rw [← PMF.uniformOfFintype_map_equiv eA, PMF.bind_map]
      congr 1
      funext a
      let eB : SpdhSecret g φ N ≃ SpdhSecret g φ N :=
        { toFun := fun b i => b i + x - a i
          invFun := fun s i => s i + a i - x
          left_inv := fun b => by funext i; ring
          right_inv := fun s => by funext i; ring }
      dsimp only [Function.comp_apply]
      conv_lhs => rw [← PMF.uniformOfFintype_bind_equiv eB]
      congr 1
      funext b
      have hX : eA a = (fun i => a i +ᵥ cycleOf g φ 0) := rfl
      have hY : (fun i => eB b i +ᵥ (a i +ᵥ cycleOf g φ 0)) =
          (fun i => b i +ᵥ (x +ᵥ cycleOf g φ 0)) := by
        funext i
        simp only [eB, Equiv.coe_fn_mk, ← add_vadd]
        congr 1
        ring
      rw [hX, hY]
    rw [hpk]
    simp only [sdlpOfOneWayAny, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind]
    refine PMF.bind_apply_mono_on_support _ _ fun a _ => ?_
    refine PMF.bind_apply_mono_on_support _ _ fun b _ => ?_
    refine PMF.bind_apply_mono_on_support _ _ fun s _ => ?_
    cases hfind : (List.finRange N).find? (fun i =>
        decide (s i +ᵥ (a i +ᵥ cycleOf g φ 0) = b i +ᵥ (x +ᵥ cycleOf g φ 0))) with
    | none =>
      have hnot : ¬ spdhRelAny g φ N s
          (fun i => a i +ᵥ cycleOf g φ 0, fun i => b i +ᵥ (x +ᵥ cycleOf g φ 0)) := by
        rintro ⟨i, hi⟩
        have hfalse := List.find?_eq_none.mp hfind i (List.mem_finRange i)
        exact hfalse (decide_eq_true hi)
      rw [decide_eq_false hnot, PMF.pure_apply]
      simp
    | some i =>
      have hi : s i +ᵥ (a i +ᵥ cycleOf g φ 0) = b i +ᵥ (x +ᵥ cycleOf g φ 0) := by
        simpa using List.find?_some hfind
      rw [← add_vadd, ← add_vadd] at hi
      have hlin : s i + a i = b i + x := zmodAction_free g φ hi
      have hx : s i + a i - b i = x := (eq_sub_of_add_eq' hlin.symm).symm
      simp only [PMF.pure_bind, hx, decide_true, PMF.pure_apply_self]
      exact PMF.coe_le_one _ _
  calc
    oneWayGame (spdhKeyGen g φ N) (spdhRelAny g φ N) B true
      = ((PMF.uniformOfFintype (ZMod (period g φ))).bind fun _ =>
          oneWayGame (spdhKeyGen g φ N) (spdhRelAny g φ N) B) true := by
            rw [PMF.bind_const]
    _ ≤ ((PMF.uniformOfFintype (ZMod (period g φ))).bind fun x =>
          (sdlpOfOneWayAny g φ N B (x +ᵥ cycleOf g φ 0)).bind fun x' =>
            PMF.pure (decide (x' = x))) true :=
      PMF.bind_apply_mono_on_support _ _ fun x _ => hstep x
    _ = sdlpGame g φ (sdlpOfOneWayAny g φ N B) true := by
      rw [sdlpGame_eq_bind]

/-- Explicit black-box SDLP adversary `B` constructed from an eavesdropping impersonator `A`
against `SPDH-ID_{g, φ}(N)` (Theorem `thm:id-security`, `main.tex:752-766`). -/
noncomputable def spdhIdToSdlp (g : G) (φ : MulAut G) [DecidableEq G] (N Q : ℕ)
    (A : Impersonator
      (SpdhPublic g φ N × (Fin Q → (Fin N → CycleElem g φ) × (Fin N → Bool) × SpdhSecret g φ N))
      (Fin N → CycleElem g φ) (Fin N → Bool) (SpdhSecret g φ N)) :
    CycleElem g φ → PMF (ZMod (period g φ)) :=
  sdlpOfOneWayAny g φ N
    ((A.withSimulatedViews (spdhSimulate g φ N)).rewind (spdhExtractAny g φ N))

/-- **Theorem `thm:id-security`** (`main.tex:752-766`): for any finite group `G` (generalizing
both abelian and non-abelian finite groups), any `(g, φ) ∈ G ⋊ Aut(G)`, any `N, Q : ℕ`, and any
eavesdropping impersonator `A` making `Q` transcript queries against `SPDH-ID_{g, φ}(N)`, the
explicit black-box SDLP adversary `B = spdhIdToSdlp g φ N Q A` satisfies
`eav-adv(A, SPDH-ID_{g, φ}(N)) ≤ √(sdlp-adv(B, (g, φ))) + 1 / 2^N`. -/
theorem spdhId_eavesdrop_security (g : G) (φ : MulAut G) [DecidableEq G] (N Q : ℕ)
    (A : Impersonator
      (SpdhPublic g φ N × (Fin Q → (Fin N → CycleElem g φ) × (Fin N → Bool) × SpdhSecret g φ N))
      (Fin N → CycleElem g φ) (Fin N → Bool) (SpdhSecret g φ N)) :
    (Game.succProbability ((spdhSigma g φ N).eavesdropAttack (spdhKeyGen g φ N) Q A) : ℝ) ≤
      √(sdlpAdv g φ (spdhIdToSdlp g φ N Q A)) + 1 / (2 : ℝ) ^ N := by
  classical
  rw [SigmaProtocol.eavesdropAttack_eq_directAttack (spdhSigma_specialHVZK g φ N)
    (spdhKeyGen_support_relAll g φ N)]
  have hdir := SigmaProtocol.succProbability_directAttack_le
    ((spdhSigma_specialSoundness_any g φ N).specialSoundOn (spdhKeyGen g φ N))
    (A.withSimulatedViews (spdhSimulate g φ N))
  have hcard : (Fintype.card (Fin N → Bool) : ℝ) = (2 : ℝ) ^ N := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcard] at hdir
  have hred :
      (Game.succProbability (oneWayGame (spdhKeyGen g φ N) (spdhRelAny g φ N)
        ((A.withSimulatedViews (spdhSimulate g φ N)).rewind (spdhExtractAny g φ N))) : ℝ) ≤
      sdlpAdv g φ (spdhIdToSdlp g φ N Q A) := by
    rw [sdlpAdv_eq_succProbability]
    simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal]
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (oneWayGame_spdhRelAny_le_sdlpGame g φ N _)
  have hsqrt :
      √(Game.succProbability (oneWayGame (spdhKeyGen g φ N) (spdhRelAny g φ N)
        ((A.withSimulatedViews (spdhSimulate g φ N)).rewind (spdhExtractAny g φ N))) : ℝ) ≤
      √(sdlpAdv g φ (spdhIdToSdlp g φ N Q A)) :=
    Real.sqrt_le_sqrt hred
  linarith

end SpdhId

end Papers.arxiv_2304_12900
