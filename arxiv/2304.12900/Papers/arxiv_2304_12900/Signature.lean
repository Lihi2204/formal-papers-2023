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

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamir
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.ForkingReduction
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
public import Papers.arxiv_2304_12900.Identification
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# SPDH-Sign Digital Signature Scheme and ROM EUF-CMA Security (Sections 1.3 and 3.2)

This module formalizes Section 1.3 (random-oracle signature schemes, chosen-message attack games,
and the Fiat–Shamir transform by direct reuse of `Cslib.Crypto.Protocols.ROMSignature` and
`Cslib.Crypto.Protocols.SigmaProtocol.fiatShamir`) and Section 3.2 (Protocol 2 `SPDH-Sign`,
correctness, commitment unpredictability, and Theorem `thm:sig-sec`) of `arXiv:2304.12900`.

## Main definitions

* `Papers.arxiv_2304_12900.spdhHashPoint`: the canonical embedding `(m, I) ↦ (I, m)` matching
  Figure 7 (`H : 𝒳_{g, φ}^N × ℳ → {0, 1}^N`, `main.tex:772, 849, 866`).
* `Papers.arxiv_2304_12900.spdhSign`: Protocol 2 (`SPDH-Sign_{g, φ}(N) = FS(SPDH-ID_{g, φ}(N))`).
* `Papers.arxiv_2304_12900.spdhSignToSdlp`: explicit black-box SDLP adversary obtained by
  composing `FiatShamir.reduction` with the self-randomizing reduction `sdlpOfOneWayAny`.
* `Papers.arxiv_2304_12900.zeroQueryForger`: explicit `CallBounded 0 0` forger witnessing the
  `1 / 2^N` zero-query forging probability.

## Main results

* `Papers.arxiv_2304_12900.spdhSign_correct`: honest `SPDH-Sign` signatures verify.
* `Papers.arxiv_2304_12900.spdhSigma_commit_map_fst_eq`: each commitment in `𝒳_{g, φ}^N` occurs
  with exact probability `1 / n^N`.
* `Papers.arxiv_2304_12900.fiatShamir_eufCma_le_twoRel`: general two-relation Fiat–Shamir ROM
  security bound separating the HVZK relation (`spdhRelAll`) from the extraction relation
  (`spdhRelAny`).
* `Papers.arxiv_2304_12900.spdhSign_eufCma_security_sharp` and `spdhSign_eufCma_security`:
  Theorem `thm:sig-sec` with sharp `(Q_ro + 1) / 2^N` verification-query term.
* `Papers.arxiv_2304_12900.spdhSign_eufCma_security_of_totalQueries`: exact literal inequality
  of Theorem `thm:sig-sec` when `Q_ro ≥ 1` counts total hash queries including verification.
* `Papers.arxiv_2304_12900.zeroQueryForger_succProbability_ge` and
  `spdhSign_zeroQuery_counterexample`: proof that at `Q_s = Q_ro = 0`, `zeroQueryForger` achieves
  advantage at least `1 / 2^N`, strictly exceeding `0 + 0 / 2^N + √(1 * sdlpAdv)` for any
  challenge-independent adversary when `period g φ > 4^N`.
-/

public section

namespace Papers.arxiv_2304_12900

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Crypto.Protocols.ROMSignature Cslib.Probability Cslib.OracleComp
open scoped ENNReal NNReal

/-! ### Section 1.3: Upstream Signature and Fiat–Shamir Framework -/

/-- Random-oracle signature scheme (`main.tex:408-410`), directly reusing
`Cslib.Crypto.Protocols.ROMSignature.Scheme`. -/
abbrev SignatureSchemeROM := ROMSignature.Scheme

/-- Chosen-message attack game in the random-oracle model (`main.tex:413-421`,
Boneh–Shoup Attack Game 13.1). -/
noncomputable abbrev chosenMessageAttackROM := @ROMSignature.eufCmaGame

/-- Fiat–Shamir transform (`main.tex:455-474`), directly reusing
`Cslib.Crypto.Protocols.SigmaProtocol.fiatShamir`. -/
noncomputable abbrev fiatShamirTransform := @SigmaProtocol.fiatShamir

/-! ### Two-Relation Fiat–Shamir Bound (HVZK on `R_all`, Extraction on `R_ext`) -/

section TwoRelationFiatShamir

variable {X Y T C Z M Query : Type}
variable (hashPoint : (M × T) ↪ Query)
variable [DecidableEq M] [DecidableEq Query] [Fintype C] [Nonempty C]

private theorem eufCmaGame_fiatShamir_eq (P : SigmaProtocol X Y T C Z) (keyGen : PMF (X × Y))
    (A : Forger Y M (T × Z) Query C) :
    eufCmaGame (fiatShamir hashPoint P keyGen) A = keyGen.bind fun key => A.coins.bind fun s =>
      ((interpret (handler (fiatShamir hashPoint P keyGen) key) (A.forge key.2 s)).run ([],
        [])).bind
        (ForkingReduction.finishGame (FiatShamir.check hashPoint P key.2)) := by
  simp only [eufCmaGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [show (fiatShamir hashPoint P keyGen).keyGen = keyGen.map fun key => (key.2, key) from rfl,
    PMF.bind_map]
  refine congrArg keyGen.bind (funext fun key => congrArg A.coins.bind (funext fun s =>
    congrArg (PMF.bind _) (funext fun _ => ?_)))
  simp only [fiatShamir, ForkingReduction.finishGame, FiatShamir.check, interpret_map,
    interpret_query, StateT.run_map, PMF.monad_map_eq_map, PMF.bind_map]
  rfl

omit [DecidableEq M] in
private theorem handler_fiatShamir_eq_lazy (P : SigmaProtocol X Y T C Z)
    (keyGen : PMF (X × Y)) (key : X × Y) :
    handler (fiatShamir hashPoint P keyGen) key =
      RandomOracle.lazyProgramHandler (Reply := fun _ : M => T × Z)
        (PMF.uniformOfFintype C) (fun _ : M => true) (fun _ h _ => Bool.noConfusion h)
        (fun _ => P.commit key.1 key.2) (fun m ts => hashPoint (m, ts.1))
        (fun m ts c signed => ((ts.1, P.respond key.1 key.2 ts.2 c), m :: signed)) := by
  funext q ⟨cache, signed⟩
  cases q with
  | inl _ =>
    simp only [pmf_norm, handler, fiatShamir, RandomOracle.lazyProgramHandler, ↓reduceDIte,
      interpret_map, interpret_query, StateT.run_map, oracle]
    rfl
  | inr _ =>
    simp only [pmf_norm, handler, RandomOracle.lazyProgramHandler, oracle]
    exact (PMF.bind_pure_comp _ _).symm

omit [DecidableEq M] in
private theorem overwrite_eq_gameHandler [Nonempty T] [Nonempty Z]
    {P : SigmaProtocol X Y T C Z} {R : X → Y → Prop} {simulate : Y → C → PMF (T × Z)}
    (hzk : P.SpecialHVZK R simulate) {key : X × Y} (hkey : R key.1 key.2) :
    RandomOracle.overwriteProgramHandler (Reply := fun _ : M => T × Z)
        (PMF.uniformOfFintype C) (fun _ : M => true) (fun _ h _ => Bool.noConfusion h)
        (fun _ => P.commit key.1 key.2) (fun m ts => hashPoint (m, ts.1))
        (fun m ts c signed => ((ts.1, P.respond key.1 key.2 ts.2 c), m :: signed)) =
      fun q st => (simulateConversation simulate key.2).bind fun v =>
        ForkingReduction.gameHandler (FiatShamir.signer hashPoint) v q st := by
  funext q ⟨cache, signed⟩
  cases q with
  | inl _ =>
    simp only [pmf_norm, RandomOracle.overwriteProgramHandler, ↓reduceDIte,
      ForkingReduction.gameHandler, FiatShamir.signer, ForkingReduction.recordGame,
      simulateConversation, hzk.transcript_eq key.1 key.2 hkey, SigmaProtocol.transcript]
    rw [PMF.bind_comm]
  | inr _ =>
    simp only [RandomOracle.overwriteProgramHandler, ForkingReduction.gameHandler,
      PMF.bind_const, oracle]

private theorem run_bind_finishGame_le_twoRel [Nonempty T] [Nonempty Z]
    {P : SigmaProtocol X Y T C Z} {keyGen : PMF (X × Y)}
    {R : X → Y → Prop} {simulate : Y → C → PMF (T × Z)} (hzk : P.SpecialHVZK R simulate)
    {key : X × Y} (hkey : R key.1 key.2) {δ : ℝ≥0∞}
    (hcommit : ∀ t, (P.commit key.1 key.2).map Prod.fst t ≤ δ)
    (A : Forger Y M (T × Z) Query C) {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro)
    (c : A.Coins) :
    ((interpret (handler (fiatShamir hashPoint P keyGen) key) (A.forge key.2 c)).run ([], [])).bind
        (ForkingReduction.finishGame (FiatShamir.check hashPoint P key.2)) true ≤
      ((PMF.iid (simulateConversation simulate key.2) (Qs + Qro)).map List.ofFn).bind (fun trs =>
        ((interpret countingUniform
          (FiatShamir.forkingProgram hashPoint P A (key.2, c, trs))).run 0).map
          fun ((_, outcome), _) => outcome.won) true + (Qs * (Qs + Qro) : ℕ) * δ := by
  have hclose :=
    RandomOracle.closeTo_run_lazyProgramHandler_overwriteProgramHandler_of_isQueryBounded
      (Reply := fun _ : M => T × Z) (PMF.uniformOfFintype C) (fun _ : M => true)
      (fun _ h _ => Bool.noConfusion h) (fun _ => P.commit key.1 key.2)
      (fun m ts => hashPoint (m, ts.1))
      (fun m ts c signed => ((ts.1, P.respond key.1 key.2 ts.2 c), m :: signed))
      (fun _ _ => RandomOracle.map_comp_apply_le_of_injective
        (fun _ _ h => (Prod.mk.inj (hashPoint.injective h)).2) hcommit)
      ((hA key.2 c).1.of_le fun q => by cases q <;> rfl) (hA.isQueryBounded key.2 c) [] []
  rw [handler_fiatShamir_eq_lazy]
  have hle :=
    (hclose.bind_left (ForkingReduction.finishGame (FiatShamir.check hashPoint P key.2))) {true}
  simp only [PMF.toOuterMeasure_apply_singleton, List.length_nil, zero_add] at hle
  refine hle.trans_eq ?_
  rw [overwrite_eq_gameHandler hashPoint hzk hkey,
    ← (hA.isQueryBounded key.2 c).run_interpret_presample (simulateConversation simulate key.2)
      (FiatShamir.signer hashPoint).fallback
      (ForkingReduction.gameHandler (FiatShamir.signer hashPoint)) ([], []),
    PMF.bind_bind]
  refine congrArg (· + (Qs * (Qs + Qro) : ℕ) * δ) <| congrArg (fun p : PMF Bool => p true) <|
    congrArg (PMF.bind _) <| funext fun _ => ?_
  rw [PMF.bind_map, FiatShamir.forkingProgram, ForkingReduction.map_run_program]
  rfl

private theorem fork_le_oneWayGame_twoRel [Nonempty T] [Nonempty Z] [DecidableEq C]
    {P : SigmaProtocol X Y T C Z} {keyGen : PMF (X × Y)}
    {Rext : X → Y → Prop} [∀ x y, Decidable (Rext x y)]
    {extract : Y → T → C → Z → C → Z → X} (hsound : P.SpecialSoundOn keyGen Rext extract)
    (simulate : Y → C → PMF (T × Z)) (fallback : X)
    (A : Forger Y M (T × Z) Query C) (Qs Qro : ℕ) :
    (Forking.fork (keyGen.bind fun key => FiatShamir.coins simulate A (Qs + Qro) key.2)
        (forkingAlgorithm (Classical.arbitrary C) (Qro + 1)
          (FiatShamir.forkingProgram hashPoint P A))).map
          Option.isSome true ≤
      oneWayGame keyGen Rext
        (FiatShamir.reduction hashPoint P simulate extract fallback A Qs Qro) true := by
  have hfork :
      Forking.fork (keyGen.bind fun key => FiatShamir.coins simulate A (Qs + Qro) key.2)
        (forkingAlgorithm (Classical.arbitrary C) (Qro + 1)
          (FiatShamir.forkingProgram hashPoint P A)) =
      keyGen.bind fun key => Forking.fork (FiatShamir.coins simulate A (Qs + Qro) key.2)
        (forkingAlgorithm (Classical.arbitrary C) (Qro + 1)
          (FiatShamir.forkingProgram hashPoint P A)) := by
    simp only [Forking.fork, PMF.monad_bind_eq_bind, PMF.bind_bind]
  rw [hfork, PMF.map_bind]
  simp only [pmf_norm, oneWayGame, FiatShamir.reduction]
  refine PMF.bind_apply_mono_on_support _ _ fun key hkey => ?_
  rw [← PMF.bind_pure_comp]
  refine PMF.bind_apply_mono_on_support _ _ fun result hresult => ?_
  rcases result with _ | ⟨j, ⟨⟨_, outcome⟩, _⟩, ⟨⟨_, outcome'⟩, _⟩⟩
  · simp
  · obtain ⟨s, hs, hpt, hne, hv, hv'⟩ := ForkingReduction.exists_of_mem_support_fork
      (first := FiatShamir.coins simulate A (Qs + Qro) key.2) (FiatShamir.signer hashPoint)
      (fun s => FiatShamir.check hashPoint P s.1)
      (fun _ => FiatShamir.rejectsProgrammed hashPoint P _)
      (fun s => A.forge s.1 s.2.1) (fun s => s.2.2) hresult
    simp only [FiatShamir.coins, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
    obtain ⟨_, -, _, -, rfl⟩ := hs
    have ht : outcome.commitment = outcome'.commitment :=
      congrArg Prod.snd (hashPoint.injective hpt)
    simp [hsound key hkey outcome.commitment outcome.challenge outcome.response
      outcome'.challenge outcome'.response hne hv (by rwa [ht])]

/-- Two-relation Fiat–Shamir ROM EUF-CMA bound: separates the honest-key/HVZK relation `R` from
the special-soundness extraction relation `Rext`, reusing `ForkingReduction` and `FiatShamir`. -/
theorem fiatShamir_eufCma_le_twoRel [Nonempty T] [Nonempty Z] [DecidableEq C]
    {P : SigmaProtocol X Y T C Z} {keyGen : PMF (X × Y)}
    {R Rext : X → Y → Prop} [∀ x y, Decidable (Rext x y)]
    {extract : Y → T → C → Z → C → Z → X} {simulate : Y → C → PMF (T × Z)} {δ : ℝ≥0}
    (hkey : ∀ key ∈ keyGen.support, R key.1 key.2)
    (hsound : P.SpecialSoundOn keyGen Rext extract)
    (hzk : P.SpecialHVZK R simulate)
    (hcommit : ∀ key ∈ keyGen.support, ∀ t, (P.commit key.1 key.2).map Prod.fst t ≤ δ)
    (fallback : X) (A : Forger Y M (T × Z) Query C)
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (eufCmaGame (fiatShamir hashPoint P keyGen) A) : ℝ) ≤
      Qs * (Qs + Qro) * δ + (Qro + 1) / Fintype.card C +
        √((Qro + 1) * Game.succProbability
          (oneWayGame keyGen Rext
            (FiatShamir.reduction hashPoint P simulate extract fallback A Qs Qro))) := by
  classical
  set first := keyGen.bind fun key => FiatShamir.coins simulate A (Qs + Qro) key.2 with hfirst
  have hA' : eufCmaGame (fiatShamir hashPoint P keyGen) A true ≤
      first.bind (fun s =>
        ((interpret countingUniform (FiatShamir.forkingProgram hashPoint P A s)).run 0).map
          fun ((_, outcome), _) => outcome.won) true + (Qs * (Qs + Qro) : ℕ) * (δ : ℝ≥0∞) := by
    rw [eufCmaGame_fiatShamir_eq hashPoint, hfirst]
    simp only [FiatShamir.coins, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
      PMF.pure_bind]
    exact PMF.bind_apply_le_add_const_on_support _ _ fun key hkey' =>
      PMF.bind_apply_le_add_const_on_support _ _ fun c _ =>
        run_bind_finishGame_le_twoRel hashPoint hzk (hkey key hkey') (hcommit key hkey') A hA c
  have h := ForkingReduction.toReal_le_add_sqrt_fork_of_le first (FiatShamir.signer hashPoint)
    (fun s => FiatShamir.check hashPoint P s.1)
    (fun _ => FiatShamir.rejectsProgrammed hashPoint P _)
    (fun s => A.forge s.1 s.2.1) (fun s => s.2.2) (fun s => (hA s.1 s.2.1).2)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top) hA'
    (fork_le_oneWayGame_twoRel (P := P) hashPoint hsound simulate fallback A Qs Qro)
    (PMF.apply_ne_top _ _)
  simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.coe_toReal] at h ⊢
  push_cast at h ⊢
  linarith

end TwoRelationFiatShamir

/-! ### Section 3.2: Protocol 2 (`SPDH-Sign`) and Theorem `thm:sig-sec` -/

section SpdhSign

variable {G : Type} [Group G] [Finite G] [DecidableEq G]

/-- Hash query point embedding `(m, I) ↦ (I, m)` matching Figure 7 (`H : 𝒳_{g, φ}^N × ℳ → {0, 1}^N`,
`main.tex:772, 849, 866`). -/
def spdhHashPoint (g : G) (φ : MulAut G) (N : ℕ) (M : Type) :
    (M × (Fin N → CycleElem g φ)) ↪ ((Fin N → CycleElem g φ) × M) :=
  (Equiv.prodComm M (Fin N → CycleElem g φ)).toEmbedding

/-- Protocol 2 (`SPDH-Sign_{g, φ}(N)`, `main.tex:771-884`): the Fiat–Shamir transform of
`SPDH-ID_{g, φ}(N)` with random oracle `H : 𝒳_{g, φ}^N × ℳ → {0, 1}^N`. -/
noncomputable def spdhSign (g : G) (φ : MulAut G) (N : ℕ) (M : Type) :
    ROMSignature.Scheme (SpdhPublic g φ N) (SpdhSecret g φ N × SpdhPublic g φ N)
      M ((Fin N → CycleElem g φ) × SpdhSecret g φ N)
      ((Fin N → CycleElem g φ) × M) (Fin N → Bool) :=
  fiatShamir (spdhHashPoint g φ N M) (spdhSigma g φ N) (spdhKeyGen g φ N)

/-- **Correctness of `SPDH-Sign`** (`main.tex:408-410, 771-884`): every honestly generated
signature verifies under the shared random oracle. -/
theorem spdhSign_correct (g : G) (φ : MulAut G) (N : ℕ) (M : Type) [DecidableEq M] :
    (spdhSign g φ N M).Correct :=
  fiatShamir_correct (spdhHashPoint g φ N M) (spdhSigma_complete g φ N)
    (spdhKeyGen_support_relAll g φ N)

/-- **Commitment unpredictability** (`main.tex:899`): for every key and every commitment
`I ∈ 𝒳_{g, φ}^N`, `SPDH-ID` selects `I` with exact probability `1 / n^N`. -/
theorem spdhSigma_commit_map_fst_eq (g : G) (φ : MulAut G) (N : ℕ)
    (s : SpdhSecret g φ N) (pk : SpdhPublic g φ N) (I : Fin N → CycleElem g φ) :
    ((spdhSigma g φ N).commit s pk).map Prod.fst I = ((period g φ : ℝ≥0∞) ^ N)⁻¹ := by
  rw [spdhSigma_commit_map_fst, PMF.uniformOfFintype_apply, Fintype.card_fun,
    card_cycleElem_eq_period, Fintype.card_fin, Nat.cast_pow]

/-- Explicit black-box SDLP adversary `B` constructed from a ROM EUF-CMA forger `A` against
`SPDH-Sign_{g, φ}(N)` (Theorem `thm:sig-sec`, `main.tex:891-901`). -/
noncomputable def spdhSignToSdlp (g : G) (φ : MulAut G) (N : ℕ) {M : Type} [DecidableEq M]
    (A : Forger (SpdhPublic g φ N) M ((Fin N → CycleElem g φ) × SpdhSecret g φ N)
      ((Fin N → CycleElem g φ) × M) (Fin N → Bool))
    (Qs Qro : ℕ) : CycleElem g φ → PMF (ZMod (period g φ)) :=
  sdlpOfOneWayAny g φ N
    (FiatShamir.reduction (spdhHashPoint g φ N M) (spdhSigma g φ N)
      (spdhSimulate g φ N) (spdhExtractAny g φ N) 0 A Qs Qro)

/-- **Theorem `thm:sig-sec` (sharp form)** (`main.tex:891-901`): for any finite group `G`,
`(g, φ) ∈ G ⋊ Aut(G)`, `N : ℕ`, message space `M`, and any ROM forger `A` making at most `Qs`
signing queries and `Qro` random-oracle queries, the explicit black-box SDLP adversary
`B = spdhSignToSdlp g φ N A Qs Qro` satisfies
`cma-adv^ro(SPDH-Sign, A) ≤ Qs * (Qs + Qro) / n^N + (Qro + 1) / 2^N + √((Qro + 1) * sdlp-adv)`. -/
theorem spdhSign_eufCma_security_sharp (g : G) (φ : MulAut G) (N : ℕ) {M : Type} [DecidableEq M]
    (A : Forger (SpdhPublic g φ N) M ((Fin N → CycleElem g φ) × SpdhSecret g φ N)
      ((Fin N → CycleElem g φ) × M) (Fin N → Bool))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (eufCmaGame (spdhSign g φ N M) A) : ℝ) ≤
      (Qs : ℝ) * (Qs + Qro) / (period g φ : ℝ) ^ N + (Qro + 1 : ℝ) / (2 : ℝ) ^ N +
        √((Qro + 1 : ℝ) * sdlpAdv g φ (spdhSignToSdlp g φ N A Qs Qro)) := by
  classical
  have hn_pos : (0 : ℝ≥0) < (period g φ : ℝ≥0) := Nat.cast_pos.mpr (period_pos g φ)
  have hpow_ne : ((period g φ : ℝ≥0) ^ N) ≠ 0 := pow_ne_zero N hn_pos.ne'
  have hbound := fiatShamir_eufCma_le_twoRel (spdhHashPoint g φ N M)
    (P := spdhSigma g φ N) (keyGen := spdhKeyGen g φ N)
    (R := spdhRelAll g φ N) (Rext := spdhRelAny g φ N)
    (extract := spdhExtractAny g φ N) (simulate := spdhSimulate g φ N)
    (δ := ((period g φ : ℝ≥0) ^ N)⁻¹)
    (spdhKeyGen_support_relAll g φ N)
    ((spdhSigma_specialSoundness_any g φ N).specialSoundOn (spdhKeyGen g φ N))
    (spdhSigma_specialHVZK g φ N)
    (fun key _ I => by
      rw [spdhSigma_commit_map_fst_eq, ENNReal.coe_inv hpow_ne, ENNReal.coe_pow,
        ENNReal.coe_natCast])
    0 A hA
  have hcard : (Fintype.card (Fin N → Bool) : ℝ) = (2 : ℝ) ^ N := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcard, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast, ← div_eq_mul_inv] at hbound
  have hred :
      (Game.succProbability (oneWayGame (spdhKeyGen g φ N) (spdhRelAny g φ N)
        (FiatShamir.reduction (spdhHashPoint g φ N M) (spdhSigma g φ N)
          (spdhSimulate g φ N) (spdhExtractAny g φ N) 0 A Qs Qro)) : ℝ) ≤
      sdlpAdv g φ (spdhSignToSdlp g φ N A Qs Qro) := by
    rw [sdlpAdv_eq_succProbability]
    simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal]
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (oneWayGame_spdhRelAny_le_sdlpGame g φ N _)
  have hsqrt :
      √(((Qro : ℝ) + 1) * Game.succProbability (oneWayGame (spdhKeyGen g φ N) (spdhRelAny g φ N)
        (FiatShamir.reduction (spdhHashPoint g φ N M) (spdhSigma g φ N)
          (spdhSimulate g φ N) (spdhExtractAny g φ N) 0 A Qs Qro))) ≤
      √(((Qro : ℝ) + 1) * sdlpAdv g φ (spdhSignToSdlp g φ N A Qs Qro)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hred (by positivity))
  exact hbound.trans (by linarith)

/-- **Theorem `thm:sig-sec` (repaired paper form)** (`main.tex:891-901`): for `1 ≤ N`, relaxes
`Qs * (Qs + Qro) / n^N` to `(Qs / n) * (Qs + Qro + 1)` while retaining the necessary
`(Qro + 1) / 2^N` verification-query term. -/
theorem spdhSign_eufCma_security (g : G) (φ : MulAut G) {N : ℕ} (hN : 1 ≤ N)
    {M : Type} [DecidableEq M]
    (A : Forger (SpdhPublic g φ N) M ((Fin N → CycleElem g φ) × SpdhSecret g φ N)
      ((Fin N → CycleElem g φ) × M) (Fin N → Bool))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (eufCmaGame (spdhSign g φ N M) A) : ℝ) ≤
      (Qs : ℝ) / (period g φ : ℝ) * (Qs + Qro + 1) + (Qro + 1 : ℝ) / (2 : ℝ) ^ N +
        √((Qro + 1 : ℝ) * sdlpAdv g φ (spdhSignToSdlp g φ N A Qs Qro)) := by
  have hsharp := spdhSign_eufCma_security_sharp g φ N A hA
  have hn1 : (1 : ℝ) ≤ (period g φ : ℝ) := by exact_mod_cast period_pos g φ
  have hn_pos : (0 : ℝ) < (period g φ : ℝ) := by linarith
  have hpow : (period g φ : ℝ) ≤ (period g φ : ℝ) ^ N := by
    calc (period g φ : ℝ) = (period g φ : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (period g φ : ℝ) ^ N := pow_le_pow_right₀ hn1 hN
  have hfirst :
      (Qs : ℝ) * (Qs + Qro) / (period g φ : ℝ) ^ N ≤
        (Qs : ℝ) / (period g φ : ℝ) * (Qs + Qro + 1) := by
    calc (Qs : ℝ) * (Qs + Qro) / (period g φ : ℝ) ^ N
        ≤ (Qs : ℝ) * (Qs + Qro) / (period g φ : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hn_pos hpow
      _ = (Qs : ℝ) / (period g φ : ℝ) * (Qs + Qro) := by ring
      _ ≤ (Qs : ℝ) / (period g φ : ℝ) * (Qs + Qro + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- **Theorem `thm:sig-sec` (total-query convention)**: when `1 ≤ N`, `1 ≤ Qro`, and `Qro` counts
total hash queries including the verifier's final hash query (so the adversary itself makes at
most `Qro - 1` hash queries), the paper's exact literal inequality with `Qro / 2^N` holds. -/
theorem spdhSign_eufCma_security_of_totalQueries (g : G) (φ : MulAut G) {N : ℕ} (hN : 1 ≤ N)
    {M : Type} [DecidableEq M]
    (A : Forger (SpdhPublic g φ N) M ((Fin N → CycleElem g φ) × SpdhSecret g φ N)
      ((Fin N → CycleElem g φ) × M) (Fin N → Bool))
    {Qs Qro : ℕ} (hQro : 1 ≤ Qro) (hA : A.CallBounded Qs (Qro - 1)) :
    (Game.succProbability (eufCmaGame (spdhSign g φ N M) A) : ℝ) ≤
      (Qs : ℝ) / (period g φ : ℝ) * (Qs + Qro + 1) + (Qro : ℝ) / (2 : ℝ) ^ N +
        √((Qro + 1 : ℝ) * sdlpAdv g φ (spdhSignToSdlp g φ N A Qs (Qro - 1))) := by
  have h := spdhSign_eufCma_security g φ hN A hA
  have hcast : ((Qro - 1 : ℕ) : ℝ) + 1 = (Qro : ℝ) := by
    rw [Nat.cast_sub hQro, Nat.cast_one]
    ring
  rw [hcast] at h
  have h1 :
      (Qs : ℝ) / (period g φ : ℝ) * (Qs + ((Qro - 1 : ℕ) : ℝ) + 1) ≤
        (Qs : ℝ) / (period g φ : ℝ) * (Qs + Qro + 1) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hle : ((Qro - 1 : ℕ) : ℝ) ≤ (Qro : ℝ) := by exact_mod_cast Nat.sub_le Qro 1
    linarith
  have h2 :
      √((Qro : ℝ) * sdlpAdv g φ (spdhSignToSdlp g φ N A Qs (Qro - 1))) ≤
        √(((Qro : ℝ) + 1) * sdlpAdv g φ (spdhSignToSdlp g φ N A Qs (Qro - 1))) := by
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) (sdlpAdv_nonneg g φ _))
  linarith

/-! ### Zero-Query Counterexample to the Omitted `+ 1` in `Q_ro / 2^N` -/

/-- A `CallBounded 0 0` forger against `SPDH-Sign_{g, φ}(N)` that makes zero signing queries and
zero random-oracle queries: it sets `I_i = X_i` and `p_i = 0`, outputting `(m₀, (X, 0))` without
consulting `Y = pk.2` or the random oracle. -/
noncomputable def zeroQueryForger (g : G) (φ : MulAut G) (N : ℕ) {M : Type} (m₀ : M) :
    Forger (SpdhPublic g φ N) M ((Fin N → CycleElem g φ) × SpdhSecret g φ N)
      ((Fin N → CycleElem g φ) × M) (Fin N → Bool) where
  Coins := PUnit
  coins := PMF.pure PUnit.unit
  forge pk _ := pure (m₀, (pk.1, 0))

omit [DecidableEq G] in
/-- `zeroQueryForger` makes `0` signing queries and `0` random-oracle queries. -/
theorem zeroQueryForger_callBounded (g : G) (φ : MulAut G) (N : ℕ) {M : Type} (m₀ : M) :
    (zeroQueryForger g φ N m₀).CallBounded 0 0 := by
  intro _ _
  exact ⟨.pure _ _, .pure _ _⟩

/-- `zeroQueryForger` wins `eufCmaGame (spdhSign g φ N M)` with probability at least `1 / 2^N`,
because the verifier's fresh random-oracle query hits the all-zero challenge `fun _ => false`
with exact probability `1 / 2^N`. -/
theorem zeroQueryForger_succProbability_ge (g : G) (φ : MulAut G) (N : ℕ)
    {M : Type} [DecidableEq M] (m₀ : M) :
    1 / (2 : ℝ) ^ N ≤
      (Game.succProbability (eufCmaGame (spdhSign g φ N M) (zeroQueryForger g φ N m₀)) : ℝ) := by
  have hge : ((2 : ℝ≥0∞) ^ N)⁻¹ ≤
      eufCmaGame (spdhSign g φ N M) (zeroQueryForger g φ N m₀) true := by
    rw [spdhSign, eufCmaGame_fiatShamir_eq]
    calc ((2 : ℝ≥0∞) ^ N)⁻¹
        = ((spdhKeyGen g φ N).bind fun _ =>
            (PMF.uniformOfFintype (Fin N → Bool)).map (fun c => decide (c = fun _ => false)))
            true := by
          rw [PMF.bind_const, PMF.map_apply, tsum_eq_single (fun _ : Fin N => false)]
          · simp [PMF.uniformOfFintype_apply]
          · intro c hc
            simp [hc]
      _ ≤ _ := by
          refine PMF.bind_apply_mono_on_support _ _ fun key _ => ?_
          simp only [zeroQueryForger, PMF.pure_bind, interpret_pure, StateT.run_pure,
            PMF.monad_pure_eq_pure, ForkingReduction.finishGame, FiatShamir.check, oracle,
            List.contains_nil, Bool.not_false, Bool.and_true]
          rw [memoize_of_none _ _ _ rfl]
          simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map]
          rw [← PMF.bind_pure_comp]
          refine PMF.bind_apply_mono_on_support _ _ fun c _ => ?_
          by_cases hc : c = (fun _ : Fin N => false)
          · subst hc
            have hacc : (spdhSigma g φ N).verify key.2 key.2.1 (fun _ => false) 0 = true := by
              rw [← SigmaProtocol.Accepts, spdhSigma_accepts_iff]
              intro i
              simp
            simp [hacc]
          · simp [hc]
  simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal]
  have hreal := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hge
  rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ← one_div] at hreal
  exact hreal

omit [DecidableEq G] in
/-- Any challenge-independent SDLP adversary achieves exact advantage `1 / period g φ`. -/
theorem sdlpAdv_const (g : G) (φ : MulAut G) (μ : PMF (ZMod (period g φ))) :
    sdlpAdv g φ (fun _ => μ) = 1 / (period g φ : ℝ) := by
  rw [sdlpAdv_eq_succProbability, Game.succProbability, ENNReal.coe_toNNReal_eq_toReal]
  have hgame : sdlpGame g φ (fun _ => μ) true = (period g φ : ℝ≥0∞)⁻¹ := by
    rw [sdlpGame_eq_bind, PMF.bind_comm]
    rw [PMF.bind_apply]
    have hinner : ∀ x' : ZMod (period g φ),
        ((PMF.uniformOfFintype (ZMod (period g φ))).bind fun x =>
          PMF.pure (decide (x' = x))) true = (period g φ : ℝ≥0∞)⁻¹ := by
      intro x'
      rw [PMF.bind_apply, tsum_eq_single x']
      · simp [PMF.uniformOfFintype_apply, ZMod.card]
      · intro x hx
        simp [Ne.symm hx]
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hgame, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- **Counterexample to omitting `+ 1` from `(Q_ro + 1) / 2^N` in Theorem `thm:sig-sec`**:
for `Q_s = 0`, `Q_ro = 0`, `N ≥ 1`, and `4^N < period g φ`, the `CallBounded 0 0` adversary
`zeroQueryForger` achieves EUF-CMA advantage `≥ 1 / 2^N`, strictly exceeding the bound
`0 / n * 1 + 0 / 2^N + √(1 * sdlpAdv)` for any challenge-independent SDLP adversary `μ`
(whose advantage is `1 / n`). -/
theorem spdhSign_zeroQuery_counterexample (g : G) (φ : MulAut G) {N : ℕ}
    (hn : 4 ^ N < period g φ) {M : Type} [DecidableEq M] (m₀ : M)
    (μ : PMF (ZMod (period g φ))) :
    (0 : ℝ) / (period g φ : ℝ) * (0 + 0 + 1) + (0 : ℝ) / (2 : ℝ) ^ N +
      √((0 + 1 : ℝ) * sdlpAdv g φ (fun _ => μ)) <
        (Game.succProbability (eufCmaGame (spdhSign g φ N M) (zeroQueryForger g φ N m₀)) : ℝ) := by
  have hge := zeroQueryForger_succProbability_ge g φ N m₀
  rw [sdlpAdv_const]
  have h4 : ((4 : ℝ) ^ N) < (period g φ : ℝ) := by exact_mod_cast hn
  have h2pow : ((2 : ℝ) ^ N) ^ 2 = (4 : ℝ) ^ N := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hinv : 1 / (period g φ : ℝ) < (1 / (2 : ℝ) ^ N) ^ 2 := by
    rw [div_pow, one_pow, h2pow]
    exact one_div_lt_one_div_of_lt (by positivity) h4
  have hsqrt : √(1 / (period g φ : ℝ)) < 1 / (2 : ℝ) ^ N := by
    calc √(1 / (period g φ : ℝ))
        < √((1 / (2 : ℝ) ^ N) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hinv
      _ = 1 / (2 : ℝ) ^ N := Real.sqrt_sq (by positivity)
  simp only [zero_div, zero_mul, zero_add, one_mul]
  linarith

end SpdhSign

end Papers.arxiv_2304_12900
