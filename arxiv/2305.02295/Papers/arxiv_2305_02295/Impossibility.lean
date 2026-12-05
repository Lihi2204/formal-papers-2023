module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Gafni, Giuliano Losa, "Time is not a
   Healer, but it Sure Makes Hindsight 20:20", arXiv:2305.02295,
   https://arxiv.org/abs/2305.02295. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02295.Models
public import Papers.arxiv_2305_02295.GetCore
public import Papers.arxiv_2305_02295.GossipSim
public import Cslib.Computability.Distributed.FLP.Impossibility

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Impossibility of Consensus in the Fail-To-Send Model (and Corollaries)

Formalizes Section 4 (`main.tex:367-484`) of Eli Gafni and Giuliano Losa,
*"Time is not a Healer, but it Sure Makes Hindsight 20:20"* (`arXiv:2305.02295`):
the bivalent/dependent-configuration proof of impossibility of consensus in the 1-resilient
fail-to-send model, and its transfer via Section 3's simulations to the fail-to-receive and
asynchronous FLP models.

## Main definitions

- `IsFailureFree`, `IsPSilent`, `IsOneSilent`, `pSilentAdv`: failure-free, `p`-silent, and
  1-silent fail-to-send executions (`main.tex:220, 374-377`).
- `IsLiteralPseudoConsensus`: literal global-from-`c₁` reading of pseudo-consensus
  (`main.tex:382-384`), shown in `Witnesses.lean` to admit a 2-round protocol that terminates
  in every execution.
- `IsEventualPseudoConsensus`: sharp suffix/eventual pseudo-consensus formulation (requiring
  termination in failure-free and 1-silent continuations from every reachable configuration,
  matching `main.tex:379-380, 390-392` and Volzer [2004]).
- `IsPDependent`: `p`-dependent configuration (`main.tex:390-392`).
- `IsAdjacentConfigs`, `IsAdjacentSeq`: adjacent configurations and adjacent sequences
  (`main.tex:395-398`).

## Main results

- `exists_pDependent_of_adjacentSeq` (Lemma `l1`, `main.tex:401-420`): every adjacent sequence
  of reachable configurations whose endpoints have distinct failure-free decisions contains a
  `p`-dependent configuration.
- `exists_pDependent_init` (Lemma `l2`, `main.tex:424-436`): there exists a `p`-dependent
  initial configuration.
- `exists_pDependent_step` (Lemma `l3`, `main.tex:438-462`): every reachable `p`-dependent
  configuration has a 1-round fail-to-send successor `c'` that is `q`-dependent for some `q`.
- `exists_nonDeciding_exec_of_eventualPseudoConsensus` (Theorem, `main.tex:473-479`): every
  eventual pseudo-consensus algorithm has an infinite non-deciding execution.
- `not_solvesConsensus_fts`, `not_solvesConsensus_ftr`, `not_solvesConsensus_flp`: consensus
  is impossible in the fail-to-send (`n ≥ 2`), fail-to-receive (`n ≥ 2`), and FLP (`n ≥ 3`)
  models, plus `cslib_flp_consensus_impossible` recalling `Cslib.FLP.Consensus.one_not_exists`.
-/

namespace Papers.arxiv_2305_02295

public section

universe u v

/-! ### Failure-Free, `p`-Silent, and 1-Silent Executions (`main.tex:374-377`) -/

/-- A fail-to-send schedule is *failure-free* if no message is dropped in any round
(`main.tex:220`). -/
@[expose] def IsFailureFree {P : Type u} (adv : FtsAdv P) : Prop :=
  ∀ r : ℕ, (adv r).2 = ∅

/-- Canonical `p`-silent fail-to-send adversary schedule: in every round, all messages sent by
process `p` are dropped (`main.tex:375`). -/
@[expose] def pSilentAdv {P : Type u} [Fintype P] (p : P) : FtsAdv P :=
  fun _ => (p, Finset.univ)

/-- First projection of `pSilentAdv`. -/
@[simp] theorem pSilentAdv_fst {P : Type u} [Fintype P] (p : P) (r : ℕ) :
    (pSilentAdv p r).1 = p := rfl

/-- Second projection of `pSilentAdv`. -/
@[simp] theorem pSilentAdv_snd {P : Type u} [Fintype P] (p : P) (r : ℕ) :
    (pSilentAdv p r).2 = Finset.univ := rfl

/-- A fail-to-send schedule is *`p`-silent* if in every round every message of `p` is dropped
(`main.tex:374-375`). -/
@[expose] def IsPSilent {P : Type u} [Fintype P] (p : P) (adv : FtsAdv P) : Prop :=
  ∀ r : ℕ, (adv r).1 = p ∧ (adv r).2 = Finset.univ

/-- A fail-to-send schedule is *1-silent* if it is `p`-silent for some process `p`
(`main.tex:376`). -/
@[expose] def IsOneSilent {P : Type u} [Fintype P] (adv : FtsAdv P) : Prop :=
  ∃ p : P, IsPSilent p adv

/-- The canonical `p`-silent schedule `pSilentAdv p` is `p`-silent. -/
theorem isPSilent_pSilentAdv {P : Type u} [Fintype P] (p : P) : IsPSilent p (pSilentAdv p) :=
  fun _ => ⟨rfl, rfl⟩

/-- The canonical `p`-silent schedule `pSilentAdv p` is 1-silent. -/
theorem isOneSilent_pSilentAdv {P : Type u} [Fintype P] (p : P) : IsOneSilent (pSilentAdv p) :=
  ⟨p, isPSilent_pSilentAdv p⟩

/-- Any two failure-free schedules produce the exact same execution from any configuration `c`
(`main.tex:380`). -/
theorem ftsExecFrom_failureFree_eq {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (c : Config P V S) {adv₁ adv₂ : FtsAdv P}
    (h₁ : IsFailureFree adv₁) (h₂ : IsFailureFree adv₂) :
    A.ftsExecFrom c adv₁ = A.ftsExecFrom c adv₂ := by
  apply Cslib.ωSequence.ext
  intro r
  induction r with
  | zero => rfl
  | succ r ih =>
    change A.ftsStep (adv₁ r).1 (adv₁ r).2 (A.ftsExecFrom c adv₁ r) =
      A.ftsStep (adv₂ r).1 (adv₂ r).2 (A.ftsExecFrom c adv₂ r)
    rw [ih, h₁ r, h₂ r]
    exact A.ftsStep_empty_eq (adv₁ r).1 (adv₂ r).1 _

/-- Every `p`-silent schedule agrees with `pSilentAdv p`. -/
theorem eq_pSilentAdv_of_isPSilent {P : Type u} [Fintype P] {p : P} {adv : FtsAdv P}
    (h : IsPSilent p adv) : adv = pSilentAdv p := by
  funext r
  exact Prod.ext (h r).1 (h r).2

/-- A configuration `c` is reachable in the fail-to-send model if it occurs at some round `r` of
some fail-to-send execution `A.ftsExec inp adv`. -/
@[expose] def FtsReachable {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (c : Config P V S) : Prop :=
  ∃ (inp : P → V) (adv : FtsAdv P) (r : ℕ), A.ftsExec inp adv r = c

/-- Every initial configuration is reachable. -/
theorem FtsReachable.init {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    [Nonempty P] (A : SyncAlg P V S M) (inp : P → V) :
    FtsReachable A (A.initConfig inp) :=
  ⟨inp, fun _ => (Classical.arbitrary P, ∅), 0, rfl⟩

/-- Splice an adversary schedule `adv₁` after round `r₀` of schedule `adv₀`. -/
private def spliceFtsAdv {P : Type u} (r₀ : ℕ) (adv₀ adv₁ : FtsAdv P) : FtsAdv P :=
  fun r => if r < r₀ then adv₀ r else adv₁ (r - r₀)

private theorem ftsExec_splice_prefix {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (inp : P → V) (r₀ : ℕ) (adv₀ adv₁ : FtsAdv P) :
    ∀ k ≤ r₀, A.ftsExec inp (spliceFtsAdv r₀ adv₀ adv₁) k = A.ftsExec inp adv₀ k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < r₀ := by omega
    simp only [SyncAlg.ftsExec_succ, ih (Nat.le_of_lt hlt), spliceFtsAdv, hlt, ↓reduceIte]

private theorem ftsExec_splice_suffix {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (inp : P → V) (r₀ : ℕ) (adv₀ adv₁ : FtsAdv P) (k : ℕ) :
    A.ftsExec inp (spliceFtsAdv r₀ adv₀ adv₁) (r₀ + k) =
      A.ftsExecFrom (A.ftsExec inp adv₀ r₀) adv₁ k := by
  rw [SyncAlg.ftsExec_add, ftsExec_splice_prefix A inp r₀ adv₀ adv₁ r₀ le_rfl]
  have hAdv : (fun i => spliceFtsAdv r₀ adv₀ adv₁ (r₀ + i)) = adv₁ := by
    funext i
    have hNot : ¬ (r₀ + i < r₀) := by omega
    simp [spliceFtsAdv, hNot]
  rw [hAdv]

/-- Any 1-round fail-to-send step from a reachable configuration yields a reachable
configuration. -/
theorem FtsReachable.step {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    {A : SyncAlg P V S M} {c : Config P V S} (h : FtsReachable A c) (p : P) (drop : Finset P) :
    FtsReachable A (A.ftsStep p drop c) := by
  rcases h with ⟨inp, adv₀, r₀, hr₀⟩
  refine ⟨inp, spliceFtsAdv r₀ adv₀ (fun _ => (p, drop)), r₀ + 1, ?_⟩
  rw [ftsExec_splice_suffix A inp r₀ adv₀ _ 1, hr₀]
  rfl

/-! ### Decisions, Pseudo-Consensus, and `p`-Dependent Configurations (`main.tex:382-398`) -/

/-- Execution from `c` under schedule `adv` *decides `b`* if every process eventually outputs `b`
(`main.tex:386`). -/
@[expose] def DecidesFrom {P : Type u} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P Bool S M) (c : Config P Bool S) (adv : FtsAdv P) (b : Bool) : Prop :=
  ∀ q : P, ∃ r : ℕ, (A.ftsExecFrom c adv r q).out = some b

/-- The decision of a deciding execution is unique when `P` is nonempty. -/
theorem DecidesFrom.unique {P : Type u} {S M : Type*} [DecidableEq P] [Nonempty P]
    {A : SyncAlg P Bool S M} {c : Config P Bool S} {adv : FtsAdv P} {b₁ b₂ : Bool}
    (h₁ : DecidesFrom A c adv b₁) (h₂ : DecidesFrom A c adv b₂) : b₁ = b₂ := by
  let p := Classical.arbitrary P
  rcases h₁ p with ⟨r₁, hr₁⟩
  rcases h₂ p with ⟨r₂, hr₂⟩
  have hm₁ := A.ftsExecFrom_out_mono c adv (le_max_left r₁ r₂) hr₁
  have hm₂ := A.ftsExecFrom_out_mono c adv (le_max_right r₁ r₂) hr₂
  exact Option.some.inj (hm₁.symm.trans hm₂)

/-- The failure-free execution from `c` decides `b`. -/
@[expose] def DecidesFailureFree {P : Type u} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P Bool S M) (c : Config P Bool S) (b : Bool) : Prop :=
  ∃ adv : FtsAdv P, IsFailureFree adv ∧ DecidesFrom A c adv b

/-- Uniqueness of the failure-free decision from `c`. -/
theorem DecidesFailureFree.unique {P : Type u} {S M : Type*} [DecidableEq P] [Nonempty P]
    {A : SyncAlg P Bool S M} {c : Config P Bool S} {b₁ b₂ : Bool}
    (h₁ : DecidesFailureFree A c b₁) (h₂ : DecidesFailureFree A c b₂) : b₁ = b₂ := by
  rcases h₁ with ⟨adv₁, hff₁, hd₁⟩
  rcases h₂ with ⟨adv₂, hff₂, hd₂⟩
  have hEq := ftsExecFrom_failureFree_eq A c hff₁ hff₂
  exact hd₁.unique (by intro q; rcases hd₂ q with ⟨r, hr⟩; exact ⟨r, by rw [hEq]; exact hr⟩)

/-- **Literal pseudo-consensus (`main.tex:382-384`)**: Agreement and Validity hold in all
fail-to-send executions, while Termination is required only in globally failure-free and
globally 1-silent executions starting from initial configurations. (As shown in `Witnesses.lean`,
this literal global reading admits a 2-round protocol that terminates in every execution.) -/
structure IsLiteralPseudoConsensus {P : Type u} {S M : Type*} [Fintype P] [DecidableEq P]
    (A : SyncAlg P Bool S M) : Prop where
  /-- Agreement across all fail-to-send executions. -/
  agreement : ∀ (inp : P → Bool) (adv : FtsAdv P) (r₁ r₂ : ℕ) (p q : P) (v₁ v₂ : Bool),
    (A.ftsExec inp adv r₁ p).out = some v₁ → (A.ftsExec inp adv r₂ q).out = some v₂ → v₁ = v₂
  /-- Validity across all fail-to-send executions. -/
  validity : ∀ (inp : P → Bool) (adv : FtsAdv P) (r : ℕ) (p : P) (v : Bool),
    (A.ftsExec inp adv r p).out = some v → ∃ q, inp q = v
  /-- Termination in every globally failure-free execution from an initial configuration. -/
  termination_failureFree : ∀ (inp : P → Bool) (adv : FtsAdv P),
    IsFailureFree adv → ∀ q : P, ∃ r v, (A.ftsExec inp adv r q).out = some v
  /-- Termination in every globally 1-silent execution from an initial configuration. -/
  termination_oneSilent : ∀ (inp : P → Bool) (adv : FtsAdv P),
    IsOneSilent adv → ∀ q : P, ∃ r v, (A.ftsExec inp adv r q).out = some v

/-- **Eventual (suffix) pseudo-consensus** (sharp repair of `main.tex:374-392`, matching
Volzer [2004] and `Cslib.FLP.Algorithm.PseudoTermination`): Agreement and Validity hold in all
fail-to-send executions, and from every reachable configuration `c`, both the failure-free
continuation and every 1-silent continuation terminate at every process. -/
structure IsEventualPseudoConsensus {P : Type u} {S M : Type*} [Fintype P] [DecidableEq P]
    (A : SyncAlg P Bool S M) : Prop where
  /-- Agreement across all fail-to-send executions. -/
  agreement : ∀ (inp : P → Bool) (adv : FtsAdv P) (r₁ r₂ : ℕ) (p q : P) (v₁ v₂ : Bool),
    (A.ftsExec inp adv r₁ p).out = some v₁ → (A.ftsExec inp adv r₂ q).out = some v₂ → v₁ = v₂
  /-- Validity across all fail-to-send executions. -/
  validity : ∀ (inp : P → Bool) (adv : FtsAdv P) (r : ℕ) (p : P) (v : Bool),
    (A.ftsExec inp adv r p).out = some v → ∃ q, inp q = v
  /-- Termination in every failure-free continuation from a reachable configuration. -/
  termination_failureFree_from : ∀ c, FtsReachable A c → ∀ adv, IsFailureFree adv →
    ∀ q : P, ∃ r v, (A.ftsExecFrom c adv r q).out = some v
  /-- Termination in every 1-silent continuation from a reachable configuration. -/
  termination_oneSilent_from : ∀ c, FtsReachable A c → ∀ adv, IsOneSilent adv →
    ∀ q : P, ∃ r v, (A.ftsExecFrom c adv r q).out = some v

/-- Every eventual pseudo-consensus algorithm satisfies literal pseudo-consensus. -/
theorem IsEventualPseudoConsensus.to_literal {P : Type u} {S M : Type*}
    [Fintype P] [DecidableEq P] [Nonempty P] {A : SyncAlg P Bool S M}
    (h : IsEventualPseudoConsensus A) : IsLiteralPseudoConsensus A :=
  ⟨h.agreement, h.validity,
    fun inp adv hff => h.termination_failureFree_from _ (FtsReachable.init A inp) adv hff,
    fun inp adv h1s => h.termination_oneSilent_from _ (FtsReachable.init A inp) adv h1s⟩

/-- Agreement holds along any continuation from a reachable configuration. -/
theorem IsEventualPseudoConsensus.agreement_from {P : Type u} {S M : Type*}
    [Fintype P] [DecidableEq P] {A : SyncAlg P Bool S M}
    (h : IsEventualPseudoConsensus A) {c : Config P Bool S} (hc : FtsReachable A c)
    (adv : FtsAdv P) {r₁ r₂ : ℕ} {p q : P} {v₁ v₂ : Bool}
    (h₁ : (A.ftsExecFrom c adv r₁ p).out = some v₁)
    (h₂ : (A.ftsExecFrom c adv r₂ q).out = some v₂) : v₁ = v₂ := by
  rcases hc with ⟨inp, adv₀, r₀, hr₀⟩
  have heq₁ : (A.ftsExec inp (spliceFtsAdv r₀ adv₀ adv) (r₀ + r₁) p).out = some v₁ := by
    rw [ftsExec_splice_suffix, hr₀]; exact h₁
  have heq₂ : (A.ftsExec inp (spliceFtsAdv r₀ adv₀ adv) (r₀ + r₂) q).out = some v₂ := by
    rw [ftsExec_splice_suffix, hr₀]; exact h₂
  exact h.agreement inp (spliceFtsAdv r₀ adv₀ adv) (r₀ + r₁) (r₀ + r₂) p q v₁ v₂ heq₁ heq₂

/-- From any reachable configuration of an eventual pseudo-consensus algorithm, the failure-free
continuation decides a unique bit `b`. -/
theorem IsEventualPseudoConsensus.exists_failureFree_decision {P : Type u} {S M : Type*}
    [Fintype P] [DecidableEq P] [Nonempty P] {A : SyncAlg P Bool S M}
    (h : IsEventualPseudoConsensus A) {c : Config P Bool S} (hc : FtsReachable A c) :
    ∃ b : Bool, DecidesFailureFree A c b := by
  let advFF : FtsAdv P := fun _ => (Classical.arbitrary P, ∅)
  have hff : IsFailureFree advFF := fun _ => rfl
  let p₀ := Classical.arbitrary P
  rcases h.termination_failureFree_from c hc advFF hff p₀ with ⟨r₀, b, hb⟩
  refine ⟨b, advFF, hff, fun q => ?_⟩
  rcases h.termination_failureFree_from c hc advFF hff q with ⟨rq, vq, hvq⟩
  have heq : vq = b := h.agreement_from hc advFF hvq hb
  exact ⟨rq, heq ▸ hvq⟩

/-- From any reachable configuration of an eventual pseudo-consensus algorithm, the `p`-silent
continuation decides a unique bit `b`. -/
theorem IsEventualPseudoConsensus.exists_pSilent_decision {P : Type u} {S M : Type*}
    [Fintype P] [DecidableEq P] {A : SyncAlg P Bool S M}
    (h : IsEventualPseudoConsensus A) {c : Config P Bool S} (hc : FtsReachable A c) (p : P) :
    ∃ b : Bool, DecidesFrom A c (pSilentAdv p) b := by
  rcases h.termination_oneSilent_from c hc (pSilentAdv p) (isOneSilent_pSilentAdv p) p with
    ⟨r₀, b, hb⟩
  refine ⟨b, fun q => ?_⟩
  rcases h.termination_oneSilent_from c hc (pSilentAdv p) (isOneSilent_pSilentAdv p) q with
    ⟨rq, vq, hvq⟩
  have heq : vq = b := h.agreement_from hc (pSilentAdv p) hvq hb
  exact ⟨rq, heq ▸ hvq⟩

/-- Every fail-to-send consensus algorithm is an eventual pseudo-consensus algorithm
(`main.tex:371`). -/
theorem IsEventualPseudoConsensus.of_consensus {P : Type u} {S M : Type u}
    [Fintype P] [DecidableEq P] {A : SyncAlg P Bool S M}
    (hSol : ModelAlg.SolvesTask (m := .fts) ⟨S, M, A⟩ consensusTask) :
    IsEventualPseudoConsensus A := by
  rcases hSol with ⟨hTerm, hSpec⟩
  have hAgree : ∀ (inp : P → Bool) (adv : FtsAdv P) (r₁ r₂ : ℕ) (p q : P) (v₁ v₂ : Bool),
      (A.ftsExec inp adv r₁ p).out = some v₁ →
      (A.ftsExec inp adv r₂ q).out = some v₂ → v₁ = v₂ := by
    intro inp adv r₁ r₂ p q v₁ v₂ h₁ h₂
    have hCons := hSpec inp (ULift.up adv)
    have hm₁ : v₁ ∈ ModelExec.outputs (m := .fts) (alg := ⟨S, M, A⟩) (ULift.up adv) := ⟨r₁, p, h₁⟩
    have hm₂ : v₂ ∈ ModelExec.outputs (m := .fts) (alg := ⟨S, M, A⟩) (ULift.up adv) := ⟨r₂, q, h₂⟩
    exact hCons.1 v₁ hm₁ v₂ hm₂
  have hValid : ∀ (inp : P → Bool) (adv : FtsAdv P) (r : ℕ) (p : P) (v : Bool),
      (A.ftsExec inp adv r p).out = some v → ∃ q, inp q = v := by
    intro inp adv r p v hv
    have hCons := hSpec inp (ULift.up adv)
    have hm : v ∈ ModelExec.outputs (m := .fts) (alg := ⟨S, M, A⟩) (ULift.up adv) := ⟨r, p, hv⟩
    exact consensusTask_validity_iff_subset.mp hCons.2 hm
  have hTermFrom : ∀ c, FtsReachable A c → ∀ adv, ∀ q : P,
      ∃ r v, (A.ftsExecFrom c adv r q).out = some v := by
    intro c hc adv q
    rcases hc with ⟨inp, adv₀, r₀, hr₀⟩
    rcases hTerm inp (ULift.up (spliceFtsAdv r₀ adv₀ adv)) q with ⟨r, v, hv⟩
    have hMono := A.ftsExecFrom_out_mono (A.initConfig inp) (spliceFtsAdv r₀ adv₀ adv)
      (le_max_left r r₀) hv
    have hEq : max r r₀ = r₀ + (max r r₀ - r₀) := by omega
    change (A.ftsExec inp (spliceFtsAdv r₀ adv₀ adv) (max r r₀) q).out = some v at hMono
    rw [hEq, ftsExec_splice_suffix, hr₀] at hMono
    exact ⟨max r r₀ - r₀, v, hMono⟩
  exact ⟨hAgree, hValid, fun c hc adv _ => hTermFrom c hc adv,
    fun c hc adv _ => hTermFrom c hc adv⟩

/-- **Definition (`p`-dependent configuration, `main.tex:390-392`)**: a configuration `c` is
`p`-dependent when the decision in the failure-free execution from `c` differs from the decision
in the `p`-silent execution from `c`. -/
@[expose] def IsPDependent {P : Type u} {S M : Type*} [Fintype P] [DecidableEq P]
    (A : SyncAlg P Bool S M) (p : P) (c : Config P Bool S) : Prop :=
  ∃ b₀ b₁ : Bool, b₀ ≠ b₁ ∧ DecidesFailureFree A c b₀ ∧ DecidesFrom A c (pSilentAdv p) b₁

/-- In a `p`-dependent configuration `c`, no process has decided yet (`main.tex:393`). -/
theorem IsPDependent.no_proc_decided {P : Type u} {S M : Type*} [Fintype P] [DecidableEq P]
    {A : SyncAlg P Bool S M} {p : P} {c : Config P Bool S} (hDep : IsPDependent A p c) (q : P) :
    (c q).out = none := by
  rcases hDep with ⟨b₀, b₁, hne, ⟨advFF, _, hdFF⟩, hdSil⟩
  cases hq : (c q).out with
  | none => rfl
  | some v =>
    exfalso
    rcases hdFF q with ⟨r₀, hr₀⟩
    rcases hdSil q with ⟨r₁, hr₁⟩
    have hv₀ : v = b₀ := Option.some.inj
      ((A.ftsExecFrom_out_mono c advFF (Nat.zero_le r₀) hq).symm.trans hr₀)
    have hv₁ : v = b₁ := Option.some.inj
      ((A.ftsExecFrom_out_mono c (pSilentAdv p) (Nat.zero_le r₁) hq).symm.trans hr₁)
    exact hne (hv₀.symm.trans hv₁)

/-- Two configurations are *adjacent at `p`* when they agree on every process `q ≠ p`
(`main.tex:396-397`). -/
@[expose] def IsAdjacentConfigs {P : Type u} {V : Type v} {S : Type*}
    (p : P) (c₁ c₂ : Config P V S) : Prop :=
  ∀ q, q ≠ p → c₁ q = c₂ q

/-- **Definition (`main.tex:395-398`)**: a finite sequence `c₀, ..., cₘ` is a sequence of adjacent
configurations when each consecutive pair differs in at most one process `pᵢ`. -/
@[expose] def IsAdjacentSeq {P : Type u} {V : Type v} {S : Type*} {m : ℕ}
    (cs : Fin (m + 1) → Config P V S) : Prop :=
  ∀ i : Fin m, ∃ p : P, IsAdjacentConfigs p (cs i.castSucc) (cs i.succ)

/-! ### Section 4 Lemmas (`l1`, `l2`, `l3`) and Main Theorem (`main.tex:401-479`) -/

/-- Indistinguishability under `p`-silent execution (`main.tex:416`): if `c₁` and `c₂` agree off
`p`, then along `pSilentAdv p` every process `q ≠ p` has the exact same state in every round. -/
theorem pSilent_indistinguishable_of_adjacent {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : SyncAlg P V S M) {p : P} {c₁ c₂ : Config P V S}
    (hAdj : IsAdjacentConfigs p c₁ c₂) (r : ℕ) {q : P} (hqp : q ≠ p) :
    A.ftsExecFrom c₁ (pSilentAdv p) r q = A.ftsExecFrom c₂ (pSilentAdv p) r q := by
  induction r generalizing q with
  | zero => exact hAdj q hqp
  | succ r ih =>
    have hRecv : A.ftsRecv p Finset.univ (A.ftsExecFrom c₁ (pSilentAdv p) r) q =
        A.ftsRecv p Finset.univ (A.ftsExecFrom c₂ (pSilentAdv p) r) q := by
      funext s
      by_cases hsp : s = p
      · subst hsp; rw [A.ftsRecv_univ_drop, A.ftsRecv_univ_drop]
      · by_cases hsq : s = q
        · subst hsq; rw [A.ftsRecv_self, A.ftsRecv_self]
        · rw [A.ftsRecv_of_ne_of_not_drop _ hsq (fun h => hsp h.1),
              A.ftsRecv_of_ne_of_not_drop _ hsq (fun h => hsp h.1), ih hsp]
    rw [SyncAlg.ftsExecFrom_succ, SyncAlg.ftsExecFrom_succ, pSilentAdv_fst, pSilentAdv_snd]
    ext
    · rw [SyncAlg.ftsStep_input, SyncAlg.ftsStep_input, ih hqp]
    · rw [SyncAlg.ftsStep_internal, SyncAlg.ftsStep_internal, ih hqp, hRecv]
    · rw [SyncAlg.ftsStep_out, SyncAlg.ftsStep_out, ih hqp, hRecv]

/-- Adjacent reachable configurations have the exact same `p`-silent decision
(`main.tex:416-417`). -/
private theorem decides_pSilent_of_adjacent {P : Type u} {S M : Type*}
    [Fintype P] [DecidableEq P] (hcard : 2 ≤ Fintype.card P) {A : SyncAlg P Bool S M}
    (hPC : IsEventualPseudoConsensus A) {p : P} {c₁ c₂ : Config P Bool S}
    (hc₁ : FtsReachable A c₁) (hAdj : IsAdjacentConfigs p c₁ c₂) {b : Bool}
    (hb₂ : DecidesFrom A c₂ (pSilentAdv p) b) : DecidesFrom A c₁ (pSilentAdv p) b := by
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  have hExQ : ∃ q : P, q ≠ p := by
    have hPos : 0 < (Finset.univ.erase p).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]; omega
    rcases Finset.card_pos.mp hPos with ⟨q, hq⟩
    exact ⟨q, (Finset.mem_erase.mp hq).1⟩
  rcases hExQ with ⟨q, hqp⟩
  rcases hPC.exists_pSilent_decision hc₁ p with ⟨b₁, hb₁⟩
  rcases hb₁ q with ⟨r₁, hr₁⟩
  rcases hb₂ q with ⟨r₂, hr₂⟩
  have hr₂' : (A.ftsExecFrom c₁ (pSilentAdv p) r₂ q).out = some b := by
    rw [pSilent_indistinguishable_of_adjacent A hAdj r₂ hqp]; exact hr₂
  have hm₁ := A.ftsExecFrom_out_mono c₁ (pSilentAdv p) (le_max_left r₁ r₂) hr₁
  have hm₂ := A.ftsExecFrom_out_mono c₁ (pSilentAdv p) (le_max_right r₁ r₂) hr₂'
  have hbEq : b₁ = b := Option.some.inj (hm₁.symm.trans hm₂)
  rwa [← hbEq]

/-- Discrete intermediate-value helper on `Fin (m + 1)`. -/
private theorem exists_adj_ne_fin {α : Type*} {m : ℕ} (f : Fin (m + 1) → α)
    (hne : f 0 ≠ f (Fin.last m)) : ∃ j : Fin m, f j.castSucc ≠ f j.succ := by
  induction m with
  | zero => exact absurd rfl hne
  | succ m ih =>
    by_cases hLast : f (Fin.last m).castSucc = f (Fin.last (m + 1))
    · have hne' : f 0 ≠ f (Fin.last m).castSucc := fun h => hne (h.trans hLast)
      rcases ih (fun i => f i.castSucc) hne' with ⟨j, hj⟩
      exact ⟨j.castSucc, hj⟩
    · exact ⟨Fin.last m, hLast⟩

/-- **Lemma `l1` (`main.tex:401-420`)**: Consider a sequence of adjacent reachable configurations
`c₀, ..., cₘ`. If the failure-free decision from `c₀` differs from the failure-free decision from
`cₘ`, then there exist `k : Fin (m + 1)` and `p : P` such that `cₖ` is `p`-dependent. -/
theorem exists_pDependent_of_adjacentSeq {P : Type u} {S M : Type*}
    [Fintype P] [DecidableEq P] (hcard : 2 ≤ Fintype.card P) {A : SyncAlg P Bool S M}
    (hPC : IsEventualPseudoConsensus A) {m : ℕ} (cs : Fin (m + 1) → Config P Bool S)
    (hAdj : IsAdjacentSeq cs) (hReach : ∀ i, FtsReachable A (cs i))
    {b₀ b₁ : Bool} (hne : b₀ ≠ b₁)
    (hDec₀ : DecidesFailureFree A (cs 0) b₀)
    (hDecM : DecidesFailureFree A (cs (Fin.last m)) b₁) :
    ∃ (k : Fin (m + 1)) (p : P), IsPDependent A p (cs k) := by
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  let ffDec : Fin (m + 1) → Bool := fun i =>
    Classical.choose (hPC.exists_failureFree_decision (hReach i))
  have hffSpec : ∀ i, DecidesFailureFree A (cs i) (ffDec i) := fun i =>
    Classical.choose_spec (hPC.exists_failureFree_decision (hReach i))
  have h0 : ffDec 0 = b₀ := (hffSpec 0).unique hDec₀
  have hM : ffDec (Fin.last m) = b₁ := (hffSpec (Fin.last m)).unique hDecM
  have hDiff : ffDec 0 ≠ ffDec (Fin.last m) := by rw [h0, hM]; exact hne
  rcases exists_adj_ne_fin ffDec hDiff with ⟨j, hjDiff⟩
  rcases hAdj j with ⟨p, hpAdj⟩
  rcases hPC.exists_pSilent_decision (hReach j.succ) p with ⟨bSil, hbSil⟩
  by_cases hCase : bSil = ffDec j.succ
  · -- `c_j` and `c_{j-1}` agree off `p`, so `c_{j-1}` has `p`-silent decision `ffDec j.succ`.
    have hbPrev : DecidesFrom A (cs j.castSucc) (pSilentAdv p) (ffDec j.succ) :=
      decides_pSilent_of_adjacent hcard hPC (hReach j.castSucc) hpAdj (hCase ▸ hbSil)
    exact ⟨j.castSucc, p, ffDec j.castSucc, ffDec j.succ, hjDiff, hffSpec j.castSucc, hbPrev⟩
  · exact ⟨j.succ, p, ffDec j.succ, bSil, Ne.symm hCase, hffSpec j.succ, hbSil⟩

/-- **Lemma `l2` (`main.tex:424-436`)**: For every eventual pseudo-consensus algorithm with
`2 ≤ Fintype.card P`, there exist an input assignment `inp` and a process `p` such that
`A.initConfig inp` is `p`-dependent. -/
theorem exists_pDependent_init {P : Type u} {S M : Type*}
    [Fintype P] [DecidableEq P] (hcard : 2 ≤ Fintype.card P) {A : SyncAlg P Bool S M}
    (hPC : IsEventualPseudoConsensus A) :
    ∃ (inp : P → Bool) (p : P), IsPDependent A p (A.initConfig inp) := by
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  let n := Fintype.card P
  let e : P ≃ Fin n := Fintype.equivFin P
  let inpOf : Fin (n + 1) → P → Bool := fun i q => decide ((e q).val < i.val)
  let cs : Fin (n + 1) → Config P Bool S := fun i => A.initConfig (inpOf i)
  have hAdj : IsAdjacentSeq cs := by
    intro i
    refine ⟨e.symm i, fun q hq => ?_⟩
    have hValNe : (e q).val ≠ i.val := by
      intro hEq
      apply hq
      apply e.injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext hEq
    have hInpEq : inpOf i.castSucc q = inpOf i.succ q := by
      simp only [inpOf, Fin.val_castSucc, Fin.val_succ]
      congr 1
      exact propext ⟨fun h => Nat.lt_succ_of_lt h, fun h => by omega⟩
    ext <;> simp [cs, hInpEq]
  have hReach : ∀ i, FtsReachable A (cs i) := fun i => FtsReachable.init A (inpOf i)
  have hDec0 : DecidesFailureFree A (cs 0) false := by
    rcases hPC.exists_failureFree_decision (hReach 0) with ⟨b, advFF, hff, hd⟩
    rcases hd (Classical.arbitrary P) with ⟨r, hr⟩
    rcases hPC.validity (inpOf 0) advFF r (Classical.arbitrary P) b hr with ⟨q, hq⟩
    have hFalse : inpOf 0 q = false := by simp [inpOf]
    have hb : b = false := hq.symm.trans hFalse
    exact ⟨advFF, hff, hb ▸ hd⟩
  have hDecN : DecidesFailureFree A (cs (Fin.last n)) true := by
    rcases hPC.exists_failureFree_decision (hReach (Fin.last n)) with ⟨b, advFF, hff, hd⟩
    rcases hd (Classical.arbitrary P) with ⟨r, hr⟩
    rcases hPC.validity (inpOf (Fin.last n)) advFF r (Classical.arbitrary P) b hr with ⟨q, hq⟩
    have hTrue : inpOf (Fin.last n) q = true := by
      simp only [inpOf, Fin.val_last, decide_eq_true_eq]
      exact (e q).isLt
    have hb : b = true := hq.symm.trans hTrue
    exact ⟨advFF, hff, hb ▸ hd⟩
  rcases exists_pDependent_of_adjacentSeq hcard hPC cs hAdj hReach Bool.false_ne_true
    hDec0 hDecN with ⟨k, p, hkDep⟩
  exact ⟨inpOf k, p, hkDep⟩

/-- **Lemma `l3` (`main.tex:438-462`)**: If a reachable configuration `c` is `p`-dependent, then
there exist a process `q` and a drop set `drop : Finset P` such that `A.ftsStep p drop c` is
`q`-dependent. -/
theorem exists_pDependent_step {P : Type u} {S M : Type*}
    [Fintype P] [DecidableEq P] (hcard : 2 ≤ Fintype.card P) {A : SyncAlg P Bool S M}
    (hPC : IsEventualPseudoConsensus A) {c : Config P Bool S} (hc : FtsReachable A c)
    {p : P} (hDep : IsPDependent A p c) :
    ∃ (q : P) (drop : Finset P), IsPDependent A q (A.ftsStep p drop c) := by
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  rcases hDep with ⟨bFF, bSil, hne, ⟨advFF, hff, hdFF⟩, hdSil⟩
  let c' := A.ftsStep p Finset.univ c
  have hc'Reach : FtsReachable A c' := hc.step p Finset.univ
  have hc'Sil : DecidesFrom A c' (pSilentAdv p) bSil := by
    intro r
    rcases hdSil r with ⟨k, hk⟩
    have hm := A.ftsExecFrom_out_mono c (pSilentAdv p) (Nat.le_add_left k 1) hk
    rw [SyncAlg.ftsExecFrom_add] at hm
    exact ⟨k, hm⟩
  rcases hPC.exists_failureFree_decision hc'Reach with ⟨b', hb'⟩
  by_cases hCase : b' ≠ bSil
  · -- Case 1: failure-free decision from `c'` differs from `bSil`, so `c'` itself is `p`-dependent.
    exact ⟨p, Finset.univ, b', bSil, hCase, hb', hc'Sil⟩
  · -- Case 2: `b' = bSil`. Interpolate from `drop = univ.erase p` to `drop = ∅`.
    push Not at hCase
    subst hCase
    let others : Finset P := Finset.univ.erase p
    let m := Fintype.card { x : P // x ∈ others }
    let e : { x : P // x ∈ others } ≃ Fin m := Fintype.equivFin { x : P // x ∈ others }
    let dropOf : Fin (m + 1) → Finset P := fun i =>
      others.filter fun x => if hx : x ∈ others then i.val ≤ (e ⟨x, hx⟩).val else False
    let cs : Fin (m + 1) → Config P Bool S := fun i => A.ftsStep p (dropOf i) c
    have hAdj : IsAdjacentSeq cs := by
      intro i
      let q := (e.symm i).val
      refine ⟨q, fun r hrq => ?_⟩
      -- Every `r ≠ q` has the same membership in `dropOf i.castSucc` and `dropOf i.succ`.
      have hMemIff : r ∈ dropOf i.castSucc ↔ r ∈ dropOf i.succ := by
        simp only [dropOf, Finset.mem_filter]
        by_cases hro : r ∈ others
        · simp only [hro, true_and, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ]
          have hValNe : (e ⟨r, hro⟩).val ≠ i.val := by
            intro hEq
            apply hrq
            have hSub : (⟨r, hro⟩ : { x : P // x ∈ others }) = e.symm i := by
              apply e.injective
              rw [Equiv.apply_symm_apply]
              exact Fin.ext hEq
            exact congrArg Subtype.val hSub
          omega
        · simp [hro]
      have hRecvEq : A.ftsRecv p (dropOf i.castSucc) c r = A.ftsRecv p (dropOf i.succ) c r := by
        funext s
        by_cases hsr : s = r
        · subst hsr; rw [A.ftsRecv_self, A.ftsRecv_self]
        · by_cases hDrop : s = p ∧ r ∈ dropOf i.castSucc
          · rw [hDrop.1, A.ftsRecv_of_drop _ hDrop.2, A.ftsRecv_of_drop _ (hMemIff.mp hDrop.2)]
          · have hDrop' : ¬ (s = p ∧ r ∈ dropOf i.succ) := fun h => hDrop ⟨h.1, hMemIff.mpr h.2⟩
            rw [A.ftsRecv_of_ne_of_not_drop _ hsr hDrop, A.ftsRecv_of_ne_of_not_drop _ hsr hDrop']
      ext
      · simp [cs]
      · simp only [cs, SyncAlg.ftsStep_internal, hRecvEq]
      · simp only [cs, SyncAlg.ftsStep_out, hRecvEq]
    have hReach : ∀ i, FtsReachable A (cs i) := fun i => hc.step p (dropOf i)
    have hCs0 : cs 0 = c' := by
      have hDrop0 : dropOf 0 = others := by
        ext x
        simp only [dropOf, Fin.val_zero]
        by_cases hxo : x ∈ others <;> simp [hxo]
      have hIns : insert p others = Finset.univ := Finset.insert_erase (Finset.mem_univ p)
      change A.ftsStep p (dropOf 0) c = A.ftsStep p Finset.univ c
      rw [hDrop0, ← hIns, A.ftsStep_insert_self p others c]
    have hCsM : cs (Fin.last m) = A.ftsStep p ∅ c := by
      have hDropM : dropOf (Fin.last m) = ∅ := by
        ext x
        simp only [dropOf, Finset.mem_filter, Fin.val_last, Finset.notMem_empty, iff_false, not_and]
        intro hxo
        simp only [hxo, ↓reduceDIte, not_le]
        exact (e ⟨x, hxo⟩).isLt
      change A.ftsStep p (dropOf (Fin.last m)) c = A.ftsStep p ∅ c
      rw [hDropM]
    have hDec0 : DecidesFailureFree A (cs 0) b' := hCs0 ▸ hb'
    have hDecM : DecidesFailureFree A (cs (Fin.last m)) bFF := by
      let advFF' : FtsAdv P := fun r => advFF (1 + r)
      have hff' : IsFailureFree advFF' := fun r => hff (1 + r)
      refine ⟨advFF', hff', fun r => ?_⟩
      rcases hdFF r with ⟨k, hk⟩
      have hm := A.ftsExecFrom_out_mono c advFF (Nat.le_add_left k 1) hk
      rw [SyncAlg.ftsExecFrom_add] at hm
      have hStep1 : A.ftsExecFrom c advFF 1 = cs (Fin.last m) := by
        rw [hCsM]
        change A.ftsStep (advFF 0).1 (advFF 0).2 c = A.ftsStep p ∅ c
        rw [hff 0]
        exact A.ftsStep_empty_eq (advFF 0).1 p c
      rw [hStep1] at hm
      exact ⟨k, hm⟩
    rcases exists_pDependent_of_adjacentSeq hcard hPC cs hAdj hReach (Ne.symm hne)
      hDec0 hDecM with ⟨k, q, hkDep⟩
    exact ⟨q, dropOf k, hkDep⟩

/-- **Main Theorem (`main.tex:473-479`)**: Every eventual pseudo-consensus algorithm with
`2 ≤ Fintype.card P` has an infinite fail-to-send execution in which no process ever decides. -/
theorem exists_nonDeciding_exec_of_eventualPseudoConsensus {P : Type u} {S M : Type*}
    [Fintype P] [DecidableEq P] (hcard : 2 ≤ Fintype.card P) {A : SyncAlg P Bool S M}
    (hPC : IsEventualPseudoConsensus A) :
    ∃ (inp : P → Bool) (adv : FtsAdv P), ∀ (r : ℕ) (q : P), (A.ftsExec inp adv r q).out = none := by
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  rcases exists_pDependent_init hcard hPC with ⟨inp, p₀, hInitDep⟩
  let DepState := { t : Config P Bool S × P // FtsReachable A t.1 ∧ IsPDependent A t.2 t.1 }
  let initSt : DepState := ⟨(A.initConfig inp, p₀), FtsReachable.init A inp, hInitDep⟩
  let nextDrop : DepState → Finset P := fun st =>
    Classical.choose (Classical.choose_spec
      (exists_pDependent_step hcard hPC st.2.1 st.2.2))
  let nextProc : DepState → P := fun st =>
    Classical.choose (exists_pDependent_step hcard hPC st.2.1 st.2.2)
  let stepSt : DepState → DepState := fun st =>
    ⟨(A.ftsStep st.1.2 (nextDrop st) st.1.1, nextProc st),
      st.2.1.step st.1.2 (nextDrop st),
      Classical.choose_spec (Classical.choose_spec
        (exists_pDependent_step hcard hPC st.2.1 st.2.2))⟩
  let states : ℕ → DepState := Nat.rec initSt (fun _ cur => stepSt cur)
  let adv : FtsAdv P := fun r => ((states r).1.2, nextDrop (states r))
  have hExecEq : ∀ r, A.ftsExec inp adv r = (states r).1.1 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      change A.ftsStep (adv r).1 (adv r).2 (A.ftsExec inp adv r) = (stepSt (states r)).1.1
      rw [ih]
  refine ⟨inp, adv, fun r q => ?_⟩
  rw [hExecEq r]
  exact (states r).2.2.no_proc_decided q

/-! ### Consensus Impossibility Corollaries (`main.tex:143-155, 371`) -/

/-- **Consensus Impossibility in Fail-To-Send (`main.tex:369-371`)**: for `n ≥ 2`, no algorithm
solves binary consensus in the 1-resilient fail-to-send model. -/
theorem not_solvesConsensus_fts {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 2 ≤ Fintype.card P) :
    ¬ SolvesColorlessTask P Bool .fts consensusTask := by
  rintro ⟨⟨S, M, A⟩, hSol⟩
  have hPC : IsEventualPseudoConsensus A := IsEventualPseudoConsensus.of_consensus hSol
  rcases exists_nonDeciding_exec_of_eventualPseudoConsensus hcard hPC with ⟨inp, adv, hNoOut⟩
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  rcases hSol.1 inp (ULift.up adv) (Classical.arbitrary P) with ⟨r, v, hv⟩
  rw [hNoOut r (Classical.arbitrary P)] at hv
  cases hv

/-- **Consensus Impossibility in Fail-To-Receive (`main.tex:149, 289`)**: for `n ≥ 2`, no algorithm
solves binary consensus in the 1-resilient fail-to-receive model. -/
theorem not_solvesConsensus_ftr {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 2 ≤ Fintype.card P) :
    ¬ SolvesColorlessTask P Bool .ftr consensusTask := by
  intro hFtr
  exact not_solvesConsensus_fts hcard
    (solvesColorlessTask_of_simulates (ftr_simulates_by_fts hcard) consensusTask hFtr)

/-- **FLP Impossibility via Section 3 Simulation (`main.tex:143-155`)**: for `n ≥ 3`, no algorithm
solves binary consensus in the asynchronous 1-resilient FLP model, proved by combining
`FLP ≡ fail-to-send` (`flp_equiv_fts`) with `not_solvesConsensus_fts`. -/
theorem not_solvesConsensus_flp {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) :
    ¬ SolvesColorlessTask P Bool .flp consensusTask := by
  intro hFlp
  exact not_solvesConsensus_fts (by omega)
    (solvesColorlessTask_of_simulates (flp_equiv_fts hcard).1 consensusTask hFlp)

/-- Direct recall of upstream `Cslib.FLP.Consensus.one_not_exists` (`main.tex:492`), showing
binary 1-resilient consensus impossibility in Cslib's asynchronous FLP model for all `n ≥ 2`. -/
theorem cslib_flp_consensus_impossible {P M S : Type*} [Fintype P] [DecidableEq P] [DecidableEq M]
    (hcard : 2 ≤ Fintype.card P) :
    ¬ ∃ a : Cslib.FLP.Algorithm P M S, a.Consensus 1 :=
  Cslib.FLP.Consensus.one_not_exists hcard

end

end Papers.arxiv_2305_02295
