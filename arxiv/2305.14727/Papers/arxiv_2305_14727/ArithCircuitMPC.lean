module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelo Saadeh, Pierre Senellart, Stéphane
   Bressan, "Confidential Truth Finding with Multi-Party Computation (Extended Version)",
   arXiv:2305.14727, https://arxiv.org/abs/2305.14727. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic
public import Papers.arxiv_2305_14727.ProperComposition
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Server–Client Arithmetic-Circuit MPC over Additive Secret Sharing with Beaver Triples

This module formalizes the general `(m + 1)`-party (`1` client at party `0` plus `m` servers at
parties `j.succ` for `j : Fin m`) arithmetic-circuit evaluation protocol over `ZMod p` in the
`beaverTripleWorld p m` model, used to establish Theorem 1 (`main.tex:393-399`) of
[Saadeh–Senellart–Bressan, *Confidential Truth Finding with Multi-Party Computation
(Extended Version)*, arXiv:2305.14727].

Given any arithmetic circuit `C : Cslib.Circuits.Circuit (arithSignature (ZMod p)) nIn nOut`:

1. **Setup (`additiveShareSetup`):** the sources' private input vector `x : Fin nIn → ZMod p` is
   additively secret-shared coordinatewise across the `m` servers (`j.succ`) via
   `ProbComp.sampleAdditiveShares m (x a)`, while the client (`0`) starts with `()`.
2. **Gate-by-gate evaluation (`arithProgSteps`):** the `m` servers evaluate `C.program` locally on
   `.const` and `.add` gates and invoke `sharedRingMulSpec p m` via `Fin.succEmb` (replaced via
   `Protocol.compose` with `Beaver.beaverMulProtocol p m`) on `.mul` gates, preserving the
   invariant that the sum of all `m` servers' shares on every wire equals
   `C.program.trace (arithInterpretation (ZMod p)) x`.
3. **Output delivery (`gatherListSteps`):** each server `j.succ` sends its final shares of
   `C.outputs` to the client `0`, who sums them to reconstruct
   `C.eval (arithInterpretation (ZMod p)) x`.

## Main results

- `client_output_arithCircuitBeaverProtocol`: exact client output correctness on every supported
  execution in `beaverTripleWorld p m`.
- `perfectPassiveSecure_arithCircuitBeaver`: exact passive (semi-honest) security against every
  static coalition `I : Finset (Fin (m + 1))` missing at least one server (`∃ j₀, j₀.succ ∉ I`),
  including every single server, the client alone, and the client colluding with any proper subset
  of servers (e.g., for `m = 2`, the client operating one server as in `main.tex:180-181`).
- `serverViewDist_arithCircuitBeaver_indep`: for any server-only coalition missing at least one
  server (`0 ∉ I`), the servers' joint view distribution is completely independent of the sources'
  secret input `x`.
-/

public section

namespace Papers.arxiv_2305_14727

open Cslib Cslib.Probability Cslib.Circuits
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Beaver
open Cslib.Crypto.Protocols.MPC.Composition

/-! ### Party input/output types and initial additive secret-sharing setup -/

/-- Protocol input types for `1` client (`0 : Fin (m + 1)`) and `m` servers (`j.succ`): the client
receives `Unit`, while each server receives additive input shares `Fin nIn → ZMod p`. -/
@[expose, reducible] def ServerClientIn (p m nIn : ℕ) : Fin (m + 1) → Type :=
  Fin.cases Unit (fun _ => Fin nIn → ZMod p)

/-- Protocol output types for `1` client (`0 : Fin (m + 1)`) and `m` servers (`j.succ`): the client
outputs `Fin nOut → ZMod p`, while each server outputs `Unit`. -/
@[expose, reducible] def ServerClientOut (p m nOut : ℕ) : Fin (m + 1) → Type :=
  Fin.cases (Fin nOut → ZMod p) (fun _ => Unit)

/-- Assemble the `(m + 1)`-party protocol input tuple from per-coordinate server shares
`s : Fin nIn → Fin m → ZMod p`. -/
@[expose] def packServerShares {p m nIn : ℕ} (s : Fin nIn → Fin m → ZMod p) :
    (i : Fin (m + 1)) → ServerClientIn p m nIn i :=
  Fin.cases () (fun j a => s a j)

/-- Trusted initial additive secret-sharing setup (`main.tex:254-258, 350`): deals independent
uniform additive shares of each coordinate `x a` across the `m` servers, and `()` to the client.
-/
@[expose] noncomputable def additiveShareSetup (p m nIn : ℕ) [NeZero p]
    (x : Fin nIn → ZMod p) : PMF ((i : Fin (m + 1)) → ServerClientIn p m nIn i) :=
  (ProbComp.eval (OracleComp.pi fun a : Fin nIn => ProbComp.sampleAdditiveShares m (x a))).map
    packServerShares

/-- Ideal deterministic `(m + 1)`-party output tuple of circuit `C` on input `x`: the client (`0`)
receives `C.eval (arithInterpretation (ZMod p)) x` and every server (`j.succ`) receives `()`. -/
@[expose] def clientCircuitOut (p m : ℕ) {nIn nOut : ℕ}
    (C : Circuit (arithSignature (ZMod p)) nIn nOut) (x : Fin nIn → ZMod p) :
    (i : Fin (m + 1)) → ServerClientOut p m nOut i :=
  Fin.cases (C.eval (arithInterpretation (ZMod p)) x) (fun _ => ())

/-- Congruence characterization of `clientCircuitOut`: if `C.eval (arithInterpretation (ZMod p)) x`
equals `y`, then `Fin.cases y (fun _ => ()) = clientCircuitOut p m C x`. -/
theorem clientCircuitOut_eq_finCases {p m nIn nOut : ℕ}
    (C : Circuit (arithSignature (ZMod p)) nIn nOut) (x : Fin nIn → ZMod p)
    (y : Fin nOut → ZMod p) (hy : C.eval (arithInterpretation (ZMod p)) x = y) :
    (Fin.cases y (fun _ => ()) : (i : Fin (m + 1)) → ServerClientOut p m nOut i) =
      clientCircuitOut p m C x := by
  subst hy
  rfl

/-! ### Stage 1: Gate-by-gate arithmetic-circuit evaluation on the `m` servers -/

/-- State type during gate-by-gate evaluation of a `g`-gate program on `nIn` inputs: the client
(`0`) holds `Unit` and each server (`j.succ`) holds a wire valuation `Wire nIn g → ZMod p`. -/
@[expose, reducible] def ServerWireState (p m nIn g : ℕ) : Fin (m + 1) → Type :=
  Fin.cases Unit (fun _ => Wire nIn g → ZMod p)

/-- Schedule for evaluating a single arithmetic gate `line` on the `m` servers inside `Fin (m + 1)`:
`.const` and `.add` require no communication (`[]`), while `.mul` invokes `sharedRingMulSpec p m`
across the `m` servers via `Fin.succEmb`. -/
@[expose, reducible] def arithLineSchedule (p m : ℕ) {nIn g : ℕ}
    (line : Line (arithSignature (ZMod p)) nIn g) : Schedule (m + 1) (sharedRingMulSpec p m) :=
  match line with
  | ⟨.const _, _⟩ => []
  | ⟨.add, _⟩ => []
  | ⟨.mul, _⟩ => [.oracle () (Fin.succEmb m)]

/-- Extend a server wire valuation `w : Wire nIn g → ZMod p` by assigning `v` to the new gate
`Wire.gate (Fin.last g)`. -/
@[expose] def extendArithWire {p nIn g : ℕ} (v : ZMod p) (w : Wire nIn g → ZMod p) :
    Wire nIn (g + 1) → ZMod p :=
  Wire.lastCases v w

/-- Evaluating `extendArithWire v w` at the newly added gate wire yields `v`. -/
@[simp] theorem extendArithWire_last {p nIn g : ℕ} (v : ZMod p) (w : Wire nIn g → ZMod p) :
    extendArithWire v w (.gate (Fin.last g)) = v := by
  simp [extendArithWire, Wire.lastCases]

/-- Evaluating `extendArithWire v w` at an earlier wire `wire.castSucc` yields `w wire`. -/
@[simp] theorem extendArithWire_castSucc {p nIn g : ℕ} (v : ZMod p) (w : Wire nIn g → ZMod p)
    (wire : Wire nIn g) :
    extendArithWire v w wire.castSucc = w wire := by
  cases wire <;> simp [extendArithWire, Wire.lastCases]

/-- Step-by-step evaluation of one arithmetic gate `line` among the `m` servers (`Fin.succEmb m`)
while the client (`0`) remains idle. -/
@[expose] def arithLineSteps (p m : ℕ) [NeZero m] {nIn g : ℕ}
    (line : Line (arithSignature (ZMod p)) nIn g) :
    Steps (ServerWireState p m nIn g) (ServerWireState p m nIn (g + 1))
      (arithLineSchedule p m line) :=
  match line with
  | ⟨.const c, _⟩ =>
    .done fun i =>
      Fin.cases (fun _ => ()) (fun j w => extendArithWire (ringConstShare c j) w) i
  | ⟨.add, wires⟩ =>
    .done fun i =>
      Fin.cases (fun _ => ()) (fun _ w => extendArithWire (w (wires 0) + w (wires 1)) w) i
  | ⟨.mul, wires⟩ =>
    Steps.oracle (m := m + 1) (spec := sharedRingMulSpec p m)
      (State := ServerWireState p m nIn g) (Out := ServerWireState p m nIn (g + 1))
      (op := ()) (parties := Fin.succEmb m) (sc := [])
      (fun _ w_s => (w_s (wires 0), w_s (wires 1)))
      (.done fun i =>
        Fin.cases (fun _ => ())
          (fun j st => extendArithWire (st.2 j rfl) st.1) i)

/-- Schedule for evaluating an arithmetic straight-line program `prog`. -/
@[expose, reducible] def arithProgSchedule (p m : ℕ) {nIn g : ℕ}
    (prog : Program (arithSignature (ZMod p)) nIn g) :
    Schedule (m + 1) (sharedRingMulSpec p m) :=
  match prog with
  | .empty => []
  | .gate p' line => arithProgSchedule p m p' ++ arithLineSchedule p m line

/-- Step-by-step evaluation of an arithmetic straight-line program `prog` on the `m` servers. -/
@[expose] def arithProgSteps (p m : ℕ) [NeZero m] {nIn g : ℕ}
    (prog : Program (arithSignature (ZMod p)) nIn g) :
    Steps (ServerClientIn p m nIn) (ServerWireState p m nIn g) (arithProgSchedule p m prog) :=
  match prog with
  | .empty =>
    .done fun i =>
      Fin.cases (fun _ => ()) (fun _ x_in => Wire.elim x_in Fin.elim0) i
  | .gate p' line => (arithProgSteps p m p').append (arithLineSteps p m line)

/-! ### Stage 2: Output share delivery to the client (`0`) -/

/-- Schedule for delivering `nOut`-length output shares from each server in `L` to the client `0`.
-/
@[expose, reducible] def gatherListSchedule (p m nOut : ℕ) :
    List (Fin m) → Schedule (m + 1) (sharedRingMulSpec p m)
  | [] => []
  | s :: L =>
    .message s.succ 0 (Fin nOut → ZMod p) :: gatherListSchedule p m nOut L

/-- Step-by-step output share delivery along sender list `L`: each server `s.succ` sends its
`Fin nOut → ZMod p` vector to the client `0`, who accumulates their sum. -/
@[expose] def gatherListSteps (p m nOut : ℕ) :
    (L : List (Fin m)) →
      Steps (fun _ : Fin (m + 1) => Fin nOut → ZMod p)
        (ServerClientOut p m nOut) (gatherListSchedule p m nOut L)
  | [] =>
    .done fun i =>
      Fin.cases (fun acc => acc) (fun _ _ => ()) i
  | s :: L =>
    Steps.message (m := m + 1) (spec := sharedRingMulSpec p m)
      (sender := s.succ) (receiver := 0) (Msg := Fin nOut → ZMod p)
      (fun st_s => st_s)
      ((gatherListSteps p m nOut L).mapState fun i st =>
        if h : i = 0 then st.1 + st.2 h else st.1)

/-- Full output delivery schedule across all `m` servers (`List.finRange m`). -/
@[expose, reducible] def clientGatherSchedule (p m nOut : ℕ) :
    Schedule (m + 1) (sharedRingMulSpec p m) :=
  gatherListSchedule p m nOut (List.finRange m)

/-- Full `(m + 1)`-party schedule for evaluating arithmetic circuit `C` and delivering outputs to
the client `0`. -/
@[expose, reducible] def arithCircuitHybridSchedule (p m : ℕ) {nIn nOut : ℕ}
    (C : Circuit (arithSignature (ZMod p)) nIn nOut) :
    Schedule (m + 1) (sharedRingMulSpec p m) :=
  arithProgSchedule p m C.program ++ clientGatherSchedule p m nOut

/-- Hybrid `(m + 1)`-party protocol in `sharedRingMulWorld p m` evaluating arithmetic circuit `C`
on additively secret-shared inputs and reconstructing the output at the client `0`. -/
@[expose] def arithCircuitHybridProtocol (p m : ℕ) [NeZero m] {nIn nOut : ℕ}
    (C : Circuit (arithSignature (ZMod p)) nIn nOut) :
    Protocol (m + 1) (sharedRingMulSpec p m) (arithCircuitHybridSchedule p m C)
      (ServerClientIn p m nIn) (fun _ => Unit) (ServerClientOut p m nOut) where
  sampleCoins _ := pure ()
  steps :=
    ((arithProgSteps p m C.program).mapState fun _ st => st.1).append
      ((gatherListSteps p m nOut (List.finRange m)).mapState fun i =>
        Fin.cases (fun _ => (0 : Fin nOut → ZMod p))
          (fun _ w o => w (C.outputs o)) i)

/-- Concrete Beaver-triple `(m + 1)`-party arithmetic-circuit MPC protocol in
`beaverTripleWorld p m`, obtained by composing `arithCircuitHybridProtocol` with
`Beaver.beaverMulProtocol p m`. -/
@[expose] noncomputable def arithCircuitBeaverProtocol (p m : ℕ) [NeZero m] {nIn nOut : ℕ}
    (C : Circuit (arithSignature (ZMod p)) nIn nOut) :
    Protocol (m + 1) (beaverTripleSpec p m)
      (Schedule.compose (fun _ => beaverMulSchedule p m) (arithCircuitHybridSchedule p m C))
      (ServerClientIn p m nIn)
      (Schedule.ComposedCoins (fun _ _ => Unit) (fun _ => Unit)
        (arithCircuitHybridSchedule p m C))
      (ServerClientOut p m nOut) :=
  (arithCircuitHybridProtocol p m C).compose (beaverMulSub p m)

/-! ### Schedule properness: every coalition missing at least one server is proper -/

/-- If `I` misses some server `j₀.succ` under `Fin.succEmb m`, the induced server sub-coalition
is proper. -/
theorem subCoalition_succEmb_ne_univ {m : ℕ} {I : Finset (Fin (m + 1))}
    {j₀ : Fin m} (hj₀ : j₀.succ ∉ I) :
    subCoalition (Fin.succEmb m) I ≠ Finset.univ := by
  intro huniv
  have hmem : j₀ ∈ subCoalition (Fin.succEmb m) I := huniv ▸ Finset.mem_univ j₀
  exact hj₀ (mem_subCoalition.mp hmem)

private theorem scheduleProperFor_arithLineSchedule {p m nIn g : ℕ}
    (line : Line (arithSignature (ZMod p)) nIn g)
    {I : Finset (Fin (m + 1))} {j₀ : Fin m} (hj₀ : j₀.succ ∉ I) :
    ScheduleProperFor (arithLineSchedule p m line) I := by
  rcases line with ⟨op, wires⟩
  cases op with
  | const _ => exact scheduleProperFor_nil I
  | add => exact scheduleProperFor_nil I
  | mul =>
    exact scheduleProperFor_cons_oracle (subCoalition_succEmb_ne_univ hj₀)
      (scheduleProperFor_nil I)

private theorem scheduleProperFor_arithProgSchedule {p m nIn g : ℕ}
    (prog : Program (arithSignature (ZMod p)) nIn g)
    {I : Finset (Fin (m + 1))} {j₀ : Fin m} (hj₀ : j₀.succ ∉ I) :
    ScheduleProperFor (arithProgSchedule p m prog) I := by
  induction prog with
  | empty => exact scheduleProperFor_nil I
  | gate p' line ih =>
    exact scheduleProperFor_append ih (scheduleProperFor_arithLineSchedule line hj₀)

private theorem scheduleProperFor_gatherListSchedule {p m nOut : ℕ}
    (L : List (Fin m)) (I : Finset (Fin (m + 1))) :
    ScheduleProperFor (gatherListSchedule p m nOut L) I := by
  induction L with
  | nil => exact scheduleProperFor_nil I
  | cons _ _ ih => exact scheduleProperFor_cons_message ih

/-- Every coalition `I : Finset (Fin (m + 1))` missing at least one server `j₀ : Fin m`
(`j₀.succ ∉ I`) satisfies `ScheduleProperFor` for `arithCircuitHybridSchedule`. -/
theorem scheduleProperFor_arithCircuitHybridSchedule {p m nIn nOut : ℕ}
    (C : Circuit (arithSignature (ZMod p)) nIn nOut)
    {I : Finset (Fin (m + 1))} {j₀ : Fin m} (hj₀ : j₀.succ ∉ I) :
    ScheduleProperFor (arithCircuitHybridSchedule p m C) I :=
  scheduleProperFor_append (scheduleProperFor_arithProgSchedule C.program hj₀)
    (scheduleProperFor_gatherListSchedule (List.finRange m) I)

/-! ### Exact analysis of the deterministic output-gathering phase -/

/-- Deterministic received transcript along `gatherListSchedule` when server `s` holds `msgs s`. -/
private def deliverGatherList {p m nOut : ℕ} (msgs : Fin m → Fin nOut → ZMod p) :
    (L : List (Fin m)) → (i : Fin (m + 1)) → (gatherListSchedule p m nOut L).Received i
  | [], _ => ()
  | s :: L, i => (fun _ => msgs s, deliverGatherList msgs L i)

private theorem deliverGatherList_nonClient {p m nOut : ℕ}
    (msgs₁ msgs₂ : Fin m → Fin nOut → ZMod p) (L : List (Fin m))
    {i : Fin (m + 1)} (hi : i ≠ 0) :
    deliverGatherList msgs₁ L i = deliverGatherList msgs₂ L i := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    exact Prod.ext (Round.received_message_eq_of_ne hi _ _) ih

private theorem evalWith_gatherListSteps {p m nOut : ℕ}
    (W : MultiOracleWorld (sharedRingMulSpec p m)) :
    ∀ (L : List (Fin m)) (st : Fin (m + 1) → Fin nOut → ZMod p),
      (gatherListSteps p m nOut L).evalWith W st =
        PMF.pure (deliverGatherList (fun s => st s.succ) L)
  | [], _ => rfl
  | s :: L, st => by
    simp only [gatherListSteps, Steps.evalWith_message, Steps.evalWith_mapState]
    rw [evalWith_gatherListSteps W L]
    simp only [PMF.pure_map]
    refine congrArg PMF.pure (funext fun i => Prod.ext rfl ?_)
    have hst : (fun k : Fin m =>
        if h : k.succ = 0 then
          st k.succ + Round.deliverMessage (spec := sharedRingMulSpec p m)
            (sender := s.succ) (receiver := 0) (st s.succ) k.succ h
        else st k.succ) = fun k : Fin m => st k.succ := by
      funext k
      simp [Fin.succ_ne_zero]
    rw [hst]
    rfl

private theorem outputAt_gatherListSteps_client {p m nOut : ℕ} :
    ∀ (L : List (Fin m)) (msgs : Fin m → Fin nOut → ZMod p) (acc : Fin nOut → ZMod p),
      (gatherListSteps p m nOut L).outputAt 0 acc
        (deliverGatherList msgs L 0) =
      acc + (L.map msgs).sum
  | [], _, acc => by
    simp only [gatherListSteps, Steps.outputAt, deliverGatherList, List.map_nil, List.sum_nil,
      add_zero]
    rfl
  | s :: L, msgs, acc => by
    simp only [gatherListSteps, Steps.outputAt, Steps.outputAt_mapState, deliverGatherList,
      ↓reduceDIte, List.map_cons, List.sum_cons]
    rw [outputAt_gatherListSteps_client L msgs (acc + msgs s), add_assoc]

private theorem outputAt_gatherListSteps_server {p m nOut : ℕ}
    (L : List (Fin m)) (j : Fin m) (st : Fin nOut → ZMod p)
    (r : (gatherListSchedule p m nOut L).Received j.succ) :
    (gatherListSteps p m nOut L).outputAt j.succ st r = () :=
  PUnit.ext _ _

/-! ### Uniform `(m - 1)`-server randomness parameterization outside an honest server `j₀` -/

/-- The finite product type of the `m - 1` servers' (`j ≠ j₀`) received shares at every `.mul` gate
of an arithmetic program `prog`. -/
@[reducible] private def MulSharesErase (p m : ℕ) (j₀ : Fin m) :
    {nIn g : ℕ} → Program (arithSignature (ZMod p)) nIn g → Type
  | _, _, .empty => Unit
  | _, _, .gate p' line =>
      match line.op with
      | .const _ => MulSharesErase p m j₀ p'
      | .add => MulSharesErase p m j₀ p'
      | .mul => MulSharesErase p m j₀ p' × ((j : Finset.univ.erase j₀) → ZMod p)

private instance instFintypeMulSharesErase {p m : ℕ} [NeZero p] (j₀ : Fin m) :
    ∀ {nIn g : ℕ} (prog : Program (arithSignature (ZMod p)) nIn g),
      Fintype (MulSharesErase p m j₀ prog)
  | _, _, .empty => inferInstanceAs (Fintype Unit)
  | _, _, .gate p' ⟨.const _, _⟩ => instFintypeMulSharesErase j₀ p'
  | _, _, .gate p' ⟨.add, _⟩ => instFintypeMulSharesErase j₀ p'
  | _, _, .gate p' ⟨.mul, _⟩ =>
      let _ := instFintypeMulSharesErase j₀ p'
      inferInstanceAs (Fintype (MulSharesErase p m j₀ p' × ((j : Finset.univ.erase j₀) → ZMod p)))

private instance instNonemptyMulSharesErase {p m : ℕ} [NeZero p] (j₀ : Fin m) :
    ∀ {nIn g : ℕ} (prog : Program (arithSignature (ZMod p)) nIn g),
      Nonempty (MulSharesErase p m j₀ prog)
  | _, _, .empty => ⟨()⟩
  | _, _, .gate p' ⟨.const _, _⟩ => instNonemptyMulSharesErase j₀ p'
  | _, _, .gate p' ⟨.add, _⟩ => instNonemptyMulSharesErase j₀ p'
  | _, _, .gate p' ⟨.mul, _⟩ =>
      let ⟨h⟩ := instNonemptyMulSharesErase j₀ p'
      ⟨(h, 0)⟩

/-- Deterministic received transcript of any party `i : Fin (m + 1)` along `arithProgSchedule`
from `(m - 1)`-server randomness `mulE` (outside `j₀`) and true wire trace `x` — for every server
`j ≠ j₀` and for the client `0`, this does NOT depend on `x`. -/
private def progRecvOfErase {p m : ℕ} (j₀ : Fin m) {nIn : ℕ} (x : Fin nIn → ZMod p) :
    {g : ℕ} → (prog : Program (arithSignature (ZMod p)) nIn g) →
      MulSharesErase p m j₀ prog →
      (i : Fin (m + 1)) → (arithProgSchedule p m prog).Received i
  | _, .empty, _, _ => ()
  | _, .gate p' ⟨.const _, _⟩, mulE, i =>
      Schedule.Received.append (progRecvOfErase j₀ x p' mulE i) ()
  | _, .gate p' ⟨.add, _⟩, mulE, i =>
      Schedule.Received.append (progRecvOfErase j₀ x p' mulE i) ()
  | _, .gate p' ⟨.mul, wires⟩, mulE, i =>
      let prodVal := p'.trace (arithInterpretation (ZMod p)) x (wires 0) *
        p'.trace (arithInterpretation (ZMod p)) x (wires 1)
      let ans : Fin m → ZMod p := ProbComp.completeSharesErase j₀ prodVal mulE.2
      Schedule.Received.append (progRecvOfErase j₀ x p' mulE.1 i)
        (Round.deliverOracle (spec := sharedRingMulSpec p m) (op := ())
          (Fin.succEmb m) ans i, ())

/-- For every party `i ≠ j₀.succ` (every server `j ≠ j₀` AND the client `0`),
`progRecvOfErase j₀ x prog mulE i` is completely independent of `x`. -/
private theorem progRecvOfErase_eq_of_ne {p m : ℕ} (j₀ : Fin m) {nIn : ℕ}
    (x₁ x₂ : Fin nIn → ZMod p) :
    ∀ {g : ℕ} (prog : Program (arithSignature (ZMod p)) nIn g)
      (mulE : MulSharesErase p m j₀ prog) {i : Fin (m + 1)}, i ≠ j₀.succ →
      progRecvOfErase j₀ x₁ prog mulE i = progRecvOfErase j₀ x₂ prog mulE i
  | _, .empty, _, _, _ => rfl
  | _, .gate p' ⟨.const _, _⟩, mulE, i, hi => by
      dsimp only [progRecvOfErase]
      rw [progRecvOfErase_eq_of_ne j₀ x₁ x₂ p' mulE hi]
  | _, .gate p' ⟨.add, _⟩, mulE, i, hi => by
      dsimp only [progRecvOfErase]
      rw [progRecvOfErase_eq_of_ne j₀ x₁ x₂ p' mulE hi]
  | _, .gate p' ⟨.mul, wires⟩, mulE, i, hi => by
      dsimp only [progRecvOfErase]
      rw [progRecvOfErase_eq_of_ne j₀ x₁ x₂ p' mulE.1 hi]
      refine congrArg (Schedule.Received.append _) (Prod.ext ?_ rfl)
      refine Round.received_oracle_ext fun s hs => ?_
      have hsne : s ≠ j₀ := fun h => hi (by rw [← hs, h]; rfl)
      simp [Round.deliverOracle_apply, ProbComp.completeSharesErase, hsne]

private theorem evalWith_arithLineSteps_const {p m nIn g : ℕ} [NeZero p] [NeZero m]
    (x : Fin nIn → ZMod p) (p' : Program (arithSignature (ZMod p)) nIn g)
    (c : ZMod p) (wires : Fin 0 → Wire nIn g)
    (st : (i : Fin (m + 1)) → ServerWireState p m nIn g i)
    (hst : ∀ wire : Wire nIn g,
      ∑ j : Fin m, st j.succ wire = p'.trace (arithInterpretation (ZMod p)) x wire) :
    (arithLineSteps p m ⟨.const c, wires⟩).evalWith (sharedRingMulWorld p m) st =
      PMF.pure (fun _ => ()) ∧
    ∀ wire : Wire nIn (g + 1),
      ∑ j : Fin m, (arithLineSteps p m ⟨.const c, wires⟩).outputAt j.succ (st j.succ) () wire =
        (p'.gate ⟨.const c, wires⟩).trace (arithInterpretation (ZMod p)) x wire := by
  refine ⟨rfl, fun wire => ?_⟩
  change ∑ j : Fin m, extendArithWire (ringConstShare c j) (st j.succ) wire = _
  refine Wire.lastCases ?_ (fun w => ?_) wire
  · rw [Program.trace_gate_last]
    trans ∑ j : Fin m, ringConstShare c j
    · exact Finset.sum_congr rfl fun j _ => extendArithWire_last _ _
    · simp [arithInterpretation, arithInterpretationWith]
  · rw [Program.trace_gate_castSucc]
    trans ∑ j : Fin m, st j.succ w
    · exact Finset.sum_congr rfl fun j _ => extendArithWire_castSucc _ _ _
    · exact hst w

private theorem evalWith_arithLineSteps_add {p m nIn g : ℕ} [NeZero p] [NeZero m]
    (x : Fin nIn → ZMod p) (p' : Program (arithSignature (ZMod p)) nIn g)
    (wires : Fin 2 → Wire nIn g)
    (st : (i : Fin (m + 1)) → ServerWireState p m nIn g i)
    (hst : ∀ wire : Wire nIn g,
      ∑ j : Fin m, st j.succ wire = p'.trace (arithInterpretation (ZMod p)) x wire) :
    (arithLineSteps p m ⟨.add, wires⟩).evalWith (sharedRingMulWorld p m) st =
      PMF.pure (fun _ => ()) ∧
    ∀ wire : Wire nIn (g + 1),
      ∑ j : Fin m, (arithLineSteps p m ⟨.add, wires⟩).outputAt j.succ (st j.succ) () wire =
        (p'.gate ⟨.add, wires⟩).trace (arithInterpretation (ZMod p)) x wire := by
  refine ⟨rfl, fun wire => ?_⟩
  change ∑ j : Fin m,
    extendArithWire (st j.succ (wires 0) + st j.succ (wires 1)) (st j.succ) wire = _
  refine Wire.lastCases ?_ (fun w => ?_) wire
  · rw [Program.trace_gate_last]
    trans ∑ j : Fin m, (st j.succ (wires 0) + st j.succ (wires 1))
    · exact Finset.sum_congr rfl fun j _ => extendArithWire_last _ _
    · simp only [arithInterpretation, arithInterpretationWith_add, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) (hst (wires 0)) (hst (wires 1))
  · rw [Program.trace_gate_castSucc]
    trans ∑ j : Fin m, st j.succ w
    · exact Finset.sum_congr rfl fun j _ => extendArithWire_castSucc _ _ _
    · exact hst w

private theorem evalWith_arithLineSteps_mul {p m nIn g : ℕ} [NeZero p] [NeZero m]
    (j₀ : Fin m) (x : Fin nIn → ZMod p) (p' : Program (arithSignature (ZMod p)) nIn g)
    (wires : Fin 2 → Wire nIn g)
    (st : (i : Fin (m + 1)) → ServerWireState p m nIn g i)
    (hst : ∀ wire : Wire nIn g,
      ∑ j : Fin m, st j.succ wire = p'.trace (arithInterpretation (ZMod p)) x wire) :
    let prodVal : ZMod p := p'.trace (arithInterpretation (ZMod p)) x (wires 0) *
      p'.trace (arithInterpretation (ZMod p)) x (wires 1)
    ((arithLineSteps p m ⟨.mul, wires⟩).evalWith (sharedRingMulWorld p m) st =
      (PMF.uniformOfFintype ((j : Finset.univ.erase j₀) → ZMod p)).map (fun m_last i =>
        (Round.deliverOracle (spec := sharedRingMulSpec p m) (op := ())
          (Fin.succEmb m) (ProbComp.completeSharesErase (G := ZMod p) j₀ prodVal m_last) i, ()))) ∧
    ∀ (m_last : (j : Finset.univ.erase j₀) → ZMod p) (wire : Wire nIn (g + 1)),
      ∑ j : Fin m,
        (arithLineSteps p m ⟨.mul, wires⟩).outputAt j.succ (st j.succ)
          (Round.deliverOracle (spec := sharedRingMulSpec p m) (op := ())
            (Fin.succEmb m)
            (ProbComp.completeSharesErase (G := ZMod p) j₀ prodVal m_last) j.succ, ())
          wire =
        (p'.gate ⟨.mul, wires⟩).trace (arithInterpretation (ZMod p)) x wire := by
  dsimp only
  constructor
  · simp only [arithLineSteps, sharedRingMulWorld_eq_sampleAdditiveShares,
      Steps.evalWith_oracle, Steps.evalWith_done, PMF.pure_map]
    have hq0 : ∑ s : Fin m, st (Fin.succEmb m s) (wires 0) =
        p'.trace (arithInterpretation (ZMod p)) x (wires 0) := hst (wires 0)
    have hq1 : ∑ s : Fin m, st (Fin.succEmb m s) (wires 1) =
        p'.trace (arithInterpretation (ZMod p)) x (wires 1) := hst (wires 1)
    rw [hq0, hq1, ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase j₀, PMF.bind_map]
    rfl
  · intro m_last wire
    change ∑ j : Fin m,
      extendArithWire
        (ProbComp.completeSharesErase (G := ZMod p) j₀
          (p'.trace (arithInterpretation (ZMod p)) x (wires 0) *
            p'.trace (arithInterpretation (ZMod p)) x (wires 1)) m_last j)
        (st j.succ) wire = _
    refine Wire.lastCases ?_ (fun w => ?_) wire
    · rw [Program.trace_gate_last]
      trans ∑ j : Fin m,
          ProbComp.completeSharesErase (G := ZMod p) j₀
            (p'.trace (arithInterpretation (ZMod p)) x (wires 0) *
              p'.trace (arithInterpretation (ZMod p)) x (wires 1)) m_last j
      · exact Finset.sum_congr rfl fun j _ => extendArithWire_last _ _
      · simp [arithInterpretation, arithInterpretationWith, ProbComp.sum_completeSharesErase]
    · rw [Program.trace_gate_castSucc]
      trans ∑ j : Fin m, st j.succ w
      · exact Finset.sum_congr rfl fun j _ => extendArithWire_castSucc _ _ _
      · exact hst w

private theorem evalWith_arithProgSteps {p m nIn : ℕ} [NeZero p] [NeZero m]
    (j₀ : Fin m) (x : Fin nIn → ZMod p) :
    ∀ {g : ℕ} (prog : Program (arithSignature (ZMod p)) nIn g)
      (st : (i : Fin (m + 1)) → ServerClientIn p m nIn i),
      (∀ a : Fin nIn, ∑ j : Fin m, st j.succ a = x a) →
      (arithProgSteps p m prog).evalWith (sharedRingMulWorld p m) st =
        (PMF.uniformOfFintype (MulSharesErase p m j₀ prog)).map (progRecvOfErase j₀ x prog) ∧
      ∀ (mulE : MulSharesErase p m j₀ prog) (wire : Wire nIn g),
        ∑ j : Fin m,
          (arithProgSteps p m prog).outputAt j.succ (st j.succ)
            (progRecvOfErase j₀ x prog mulE j.succ) wire =
          prog.trace (arithInterpretation (ZMod p)) x wire
  | _, .empty, st, hst => by
    constructor
    · simp only [arithProgSteps, Steps.evalWith_done]
      have h1 : PMF.uniformOfFintype (MulSharesErase p m j₀ (.empty : Program _ nIn 0)) =
          PMF.pure () := by
        ext u
        cases u
        simp [PMF.uniformOfFintype_apply, MulSharesErase]
      rw [h1, PMF.pure_map]
    · intro _ wire
      cases wire with
      | input a =>
        exact hst a
      | gate k => exact k.elim0
  | _, .gate p' line, st, hst => by
    obtain ⟨heval_p', hsum_p'⟩ := evalWith_arithProgSteps j₀ x p' st hst
    rcases line with ⟨op, wires⟩
    cases op with
    | const c =>
      constructor
      · rw [arithProgSteps, Steps.evalWith_append, heval_p', PMF.bind_map]
        have hstep : ∀ mulE : MulSharesErase p m j₀ p',
            ((arithLineSteps p m ⟨.const c, wires⟩).evalWith (sharedRingMulWorld p m)
              (fun i => (arithProgSteps p m p').outputAt i (st i)
                (progRecvOfErase j₀ x p' mulE i))).map
              (fun r₂ i => Schedule.Received.append (progRecvOfErase j₀ x p' mulE i) (r₂ i)) =
            PMF.pure (progRecvOfErase j₀ x (p'.gate ⟨.const c, wires⟩) mulE) := by
          intro mulE
          have hline := (evalWith_arithLineSteps_const x p' c wires
            (fun i => (arithProgSteps p m p').outputAt i (st i)
              (progRecvOfErase j₀ x p' mulE i)) (hsum_p' mulE)).1
          rw [hline, PMF.pure_map]
          rfl
        simp only [Function.comp_def, hstep]
        rfl
      · intro mulE wire
        have hline := (evalWith_arithLineSteps_const x p' c wires
          (fun i => (arithProgSteps p m p').outputAt i (st i)
            (progRecvOfErase j₀ x p' mulE i)) (hsum_p' mulE)).2 wire
        simpa [arithProgSteps, progRecvOfErase, Steps.outputAt_append] using hline
    | add =>
      constructor
      · rw [arithProgSteps, Steps.evalWith_append, heval_p', PMF.bind_map]
        have hstep : ∀ mulE : MulSharesErase p m j₀ p',
            ((arithLineSteps p m ⟨.add, wires⟩).evalWith (sharedRingMulWorld p m)
              (fun i => (arithProgSteps p m p').outputAt i (st i)
                (progRecvOfErase j₀ x p' mulE i))).map
              (fun r₂ i => Schedule.Received.append (progRecvOfErase j₀ x p' mulE i) (r₂ i)) =
            PMF.pure (progRecvOfErase j₀ x (p'.gate ⟨.add, wires⟩) mulE) := by
          intro mulE
          have hline := (evalWith_arithLineSteps_add x p' wires
            (fun i => (arithProgSteps p m p').outputAt i (st i)
              (progRecvOfErase j₀ x p' mulE i)) (hsum_p' mulE)).1
          rw [hline, PMF.pure_map]
          rfl
        simp only [Function.comp_def, hstep]
        rfl
      · intro mulE wire
        have hline := (evalWith_arithLineSteps_add x p' wires
          (fun i => (arithProgSteps p m p').outputAt i (st i)
            (progRecvOfErase j₀ x p' mulE i)) (hsum_p' mulE)).2 wire
        simpa [arithProgSteps, progRecvOfErase, Steps.outputAt_append] using hline
    | mul =>
      constructor
      · rw [arithProgSteps, Steps.evalWith_append, heval_p', PMF.bind_map]
        have hstep : ∀ mulE' : MulSharesErase p m j₀ p',
            ((arithLineSteps p m ⟨.mul, wires⟩).evalWith (sharedRingMulWorld p m)
              (fun i => (arithProgSteps p m p').outputAt i (st i)
                (progRecvOfErase j₀ x p' mulE' i))).map
              (fun r₂ i => Schedule.Received.append (progRecvOfErase j₀ x p' mulE' i) (r₂ i)) =
            (PMF.uniformOfFintype ((j : Finset.univ.erase j₀) → ZMod p)).map fun m_last =>
              progRecvOfErase j₀ x (p'.gate ⟨.mul, wires⟩) (mulE', m_last) := by
          intro mulE'
          have hline := (evalWith_arithLineSteps_mul j₀ x p' wires
            (fun i => (arithProgSteps p m p').outputAt i (st i)
              (progRecvOfErase j₀ x p' mulE' i)) (hsum_p' mulE')).1
          rw [hline, PMF.map_comp]
          rfl
        simp only [Function.comp_def, hstep]
        exact PMF.uniformOfFintype_bind_map (α := MulSharesErase p m j₀ p')
          (β := (j : Finset.univ.erase j₀) → ZMod p)
          (f := fun a b => progRecvOfErase j₀ x (p'.gate ⟨.mul, wires⟩) (a, b))
      · intro mulE wire
        have hline := (evalWith_arithLineSteps_mul j₀ x p' wires
          (fun i => (arithProgSteps p m p').outputAt i (st i)
            (progRecvOfErase j₀ x p' mulE.1 i)) (hsum_p' mulE.1)).2 mulE.2 wire
        simpa [arithProgSteps, progRecvOfErase, Steps.outputAt_append] using hline

/-! ### Complete hybrid execution characterization and exact setup simulator -/

/-- Full server shares reconstructed from `(inE, x)` by placing the completing share at `j₀`. -/
private def fullSharesOfErase {p m nIn : ℕ} (j₀ : Fin m) (x : Fin nIn → ZMod p)
    (inE : (j : Finset.univ.erase j₀) → Fin nIn → ZMod p) :
    (i : Fin (m + 1)) → ServerClientIn p m nIn i :=
  packServerShares fun a => ProbComp.completeSharesErase j₀ (x a) (fun k => inE k a)

private theorem additiveShareSetup_eq_map_erase {p m nIn : ℕ} [NeZero p] [NeZero m]
    (j₀ : Fin m) (x : Fin nIn → ZMod p) :
    additiveShareSetup p m nIn x =
      (PMF.uniformOfFintype ((j : Finset.univ.erase j₀) → Fin nIn → ZMod p)).map
        (fullSharesOfErase j₀ x) := by
  let e : (Fin nIn → (j : Finset.univ.erase j₀) → ZMod p) ≃
      ((j : Finset.univ.erase j₀) → Fin nIn → ZMod p) :=
    Equiv.piComm _
  have hpi :
      ProbComp.eval (OracleComp.pi fun a : Fin nIn => ProbComp.sampleAdditiveShares m (x a)) =
        (PMF.uniformOfFintype (Fin nIn → (j : Finset.univ.erase j₀) → ZMod p)).map
          (fun raw a => ProbComp.completeSharesErase j₀ (x a) (raw a)) := by
    have hcongr :
        ProbComp.eval (OracleComp.pi fun a : Fin nIn => ProbComp.sampleAdditiveShares m (x a)) =
          ProbComp.eval (OracleComp.pi fun a : Fin nIn =>
            (ProbComp.completeSharesErase j₀ (x a)) <$>
              ProbComp.uniform ((j : Finset.univ.erase j₀) → ZMod p)) := by
      refine ProbComp.eval_pi_congr fun a => ?_
      rw [ProbComp.eval_map, ProbComp.eval_uniform]
      exact ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase j₀ (x a)
    rw [hcongr, ProbComp.eval_pi_map, ProbComp.eval_pi_uniform]
  rw [additiveShareSetup, hpi, PMF.map_comp, ← PMF.uniformOfFintype_map_equiv e.symm, PMF.map_comp]
  rfl

/-- Server `j`'s output wire shares `Fin nOut → ZMod p` computed deterministically from its own
initial shares `in_j` and its own received program transcript `r_j`. -/
private def serverOutShare {p m nIn nOut : ℕ} [NeZero m]
    (C : Circuit (arithSignature (ZMod p)) nIn nOut) (j : Fin m)
    (in_j : Fin nIn → ZMod p) (r_j : (arithProgSchedule p m C.program).Received j.succ) :
    Fin nOut → ZMod p :=
  fun o => (arithProgSteps p m C.program).outputAt j.succ in_j r_j (C.outputs o)

private theorem evalWith_arithCircuitHybrid_of_erase {p m nIn nOut : ℕ} [NeZero p] [NeZero m]
    (C : Circuit (arithSignature (ZMod p)) nIn nOut) (j₀ : Fin m)
    (x : Fin nIn → ZMod p) (inE : (j : Finset.univ.erase j₀) → Fin nIn → ZMod p) :
    (arithCircuitHybridProtocol p m C).evalWith (sharedRingMulWorld p m)
        (fullSharesOfErase j₀ x inE) =
      (PMF.uniformOfFintype (MulSharesErase p m j₀ C.program)).map fun mulE =>
        let rProg := progRecvOfErase j₀ x C.program mulE
        let outShares : Fin m → Fin nOut → ZMod p :=
          fun j => serverOutShare C j (fullSharesOfErase j₀ x inE j.succ) (rProg j.succ)
        let rGather := deliverGatherList outShares (List.finRange m)
        (fun i => (⟨fullSharesOfErase j₀ x inE i, (),
            Schedule.Received.append (rProg i) (rGather i)⟩ :
            PartyView (ServerClientIn p m nIn) (fun _ => Unit)
              (arithCircuitHybridSchedule p m C) i),
         clientCircuitOut p m C x) := by
  have hst : ∀ a : Fin nIn, ∑ j : Fin m, fullSharesOfErase j₀ x inE j.succ a = x a :=
    fun a => ProbComp.sum_completeSharesErase j₀ (x a) (fun k => inE k a)
  obtain ⟨heval_prog, hsum_prog⟩ := evalWith_arithProgSteps j₀ x C.program
    (fullSharesOfErase j₀ x inE) hst
  rw [Protocol.evalWith_eq]
  have hpi : ProbComp.eval (OracleComp.pi (arithCircuitHybridProtocol p m C).sampleCoins) =
      PMF.pure (fun _ => ()) := ProbComp.eval_pi_pure (fun _ => ())
  rw [hpi, PMF.pure_bind]
  simp only [arithCircuitHybridProtocol, Steps.evalWith_append, Steps.evalWith_mapState,
    heval_prog, PMF.map_bind]
  rw [PMF.bind_map, PMF.map]
  refine congrArg (PMF.bind _) (funext fun mulE => ?_)
  simp only [Function.comp_def, Steps.outputAt_mapState]
  have hgather := evalWith_gatherListSteps (sharedRingMulWorld p m) (List.finRange m)
    (fun i => Fin.cases (motive := fun i => ServerWireState p m nIn C.size i → Fin nOut → ZMod p)
      (fun _ => (0 : Fin nOut → ZMod p))
      (fun _ w o => w (C.outputs o)) i
      ((arithProgSteps p m C.program).outputAt i (fullSharesOfErase j₀ x inE i)
        (progRecvOfErase j₀ x C.program mulE i)))
  rw [hgather, PMF.pure_map, PMF.pure_map]
  refine congrArg PMF.pure (Prod.ext (funext fun i => rfl) (funext fun i => ?_))
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Protocol.outputOfView, Steps.outputAt_append, Steps.outputAt_mapState,
      clientCircuitOut]
    change (gatherListSteps p m nOut (List.finRange m)).outputAt 0 0
      (deliverGatherList (fun s => serverOutShare C s (fullSharesOfErase j₀ x inE s.succ)
        (progRecvOfErase j₀ x C.program mulE s.succ)) (List.finRange m) 0) = _
    rw [outputAt_gatherListSteps_client, zero_add]
    funext o
    have hsum_list :
        ((List.finRange m).map fun s : Fin m =>
          serverOutShare C s (fullSharesOfErase j₀ x inE s.succ)
            (progRecvOfErase j₀ x C.program mulE s.succ)).sum o =
        ∑ s : Fin m, serverOutShare C s (fullSharesOfErase j₀ x inE s.succ)
          (progRecvOfErase j₀ x C.program mulE s.succ) o := by
      have h1 : ∀ (L : List (Fin m)) (f : Fin m → Fin nOut → ZMod p),
          (L.map f).sum o = (L.map fun s => f s o).sum := by
        intro L f
        induction L with
        | nil => rfl
        | cons s L ih => simp [ih]
      rw [h1, Fin.sum_univ_def]
    rw [hsum_list]
    exact hsum_prog mulE (C.outputs o)
  · simp only [Protocol.outputOfView, Steps.outputAt_append, Steps.outputAt_mapState,
      clientCircuitOut]
    exact outputAt_gatherListSteps_server (List.finRange m) j _ _

/-- **Setup simulator for `arithCircuitHybridProtocol p m C`** against any coalition `I` missing
server `j₀.succ` (`hj₀ : j₀.succ ∉ I`): takes ONLY the coalition's ideal outputs `yI` (never the
sources' secret input `x`), samples uniform `(inE, mulE)` for the `m - 1` servers outside `j₀`,
runs those `m - 1` servers locally, and (if the client `0` is in `I`) reconstructs server `j₀`'s
final output share as `y_client - ∑ k ≠ j₀, outShare k`. -/
noncomputable def arithCircuitHybridSetupSim (p m : ℕ) [NeZero p] [NeZero m] {nIn nOut : ℕ}
    (C : Circuit (arithSignature (ZMod p)) nIn nOut)
    (I : Finset (Fin (m + 1))) (j₀ : Fin m) :
    SetupSimulator (arithCircuitHybridSchedule p m C)
      (fun _ => Unit) (ServerClientIn p m nIn) (fun _ => Unit) (ServerClientOut p m nOut) I :=
  fun _ yI => do
    let inE ← ProbComp.uniform ((j : Finset.univ.erase j₀) → Fin nIn → ZMod p)
    let mulE ← ProbComp.uniform (MulSharesErase p m j₀ C.program)
    let rProg0 := progRecvOfErase j₀ (0 : Fin nIn → ZMod p) C.program mulE
    let outShareE : (k : Finset.univ.erase j₀) → Fin nOut → ZMod p :=
      fun k => serverOutShare C k.1 (inE k) (rProg0 k.1.succ)
    let clientOutVec : Fin nOut → ZMod p :=
      if hc : (0 : Fin (m + 1)) ∈ I then yI ⟨0, hc⟩ else 0
    let msgs : Fin m → Fin nOut → ZMod p :=
      ProbComp.completeSharesErase j₀ clientOutVec outShareE
    let rGather := deliverGatherList msgs (List.finRange m)
    return fun ⟨i, _⟩ =>
      ⟨Fin.cases (motive := ServerClientIn p m nIn) () (fun j =>
          if hj : j = j₀ then (0 : Fin nIn → ZMod p)
          else inE ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩) i,
       (),
       Schedule.Received.append (rProg0 i) (rGather i)⟩

/-- Exact hybrid passive security of `arithCircuitHybridProtocol p m C` against every coalition `I`
missing at least one server `j₀.succ` (`hj₀ : j₀.succ ∉ I`). -/
theorem idealJoint_eq_setup_arithCircuitHybrid {p m nIn nOut : ℕ} [NeZero p] [NeZero m]
    (C : Circuit (arithSignature (ZMod p)) nIn nOut)
    {I : Finset (Fin (m + 1))} {j₀ : Fin m} (hj₀ : j₀.succ ∉ I)
    (x : Fin nIn → ZMod p) :
    ProbComp.eval (idealJoint
        (Functionality.ofDeterministic (fun _ : Fin (m + 1) → Unit => clientCircuitOut p m C x))
        I (arithCircuitHybridSetupSim p m C I j₀) (fun _ => ())) =
      (additiveShareSetup p m nIn x).bind
        ((arithCircuitHybridProtocol p m C).realJoint (sharedRingMulWorld p m) I) := by
  have hrhs :
      (additiveShareSetup p m nIn x).bind
        ((arithCircuitHybridProtocol p m C).realJoint (sharedRingMulWorld p m) I) =
      (PMF.uniformOfFintype ((j : Finset.univ.erase j₀) → Fin nIn → ZMod p)).bind fun inE =>
        (PMF.uniformOfFintype (MulSharesErase p m j₀ C.program)).map fun mulE =>
          let rProg := progRecvOfErase j₀ x C.program mulE
          let outShares : Fin m → Fin nOut → ZMod p :=
            fun j => serverOutShare C j (fullSharesOfErase j₀ x inE j.succ) (rProg j.succ)
          let rGather := deliverGatherList outShares (List.finRange m)
          (fun i : I => (⟨fullSharesOfErase j₀ x inE i.1, (),
              Schedule.Received.append (rProg i.1) (rGather i.1)⟩ :
              PartyView (ServerClientIn p m nIn) (fun _ => Unit)
                (arithCircuitHybridSchedule p m C) i.1),
           clientCircuitOut p m C x) := by
    rw [additiveShareSetup_eq_map_erase j₀ x, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun inE => ?_)
    change ((arithCircuitHybridProtocol p m C).evalWith (sharedRingMulWorld p m)
      (fullSharesOfErase j₀ x inE)).map (Prod.map I.restrict id) = _
    rw [evalWith_arithCircuitHybrid_of_erase C j₀ x inE, PMF.map_comp]
    rfl
  rw [hrhs]
  simp only [idealJoint, Functionality.ofDeterministic, arithCircuitHybridSetupSim, pure_bind,
    bind_pure_comp, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_bind,
    PMF.map_comp]
  refine congrArg (PMF.bind _) (funext fun inE => ?_)
  refine congrArg (PMF.map · _) (funext fun mulE => ?_)
  refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) rfl
  have hine : i ≠ j₀.succ := fun h => hj₀ (h ▸ hi)
  have hprog_eq : ∀ q : Fin (m + 1), q ≠ j₀.succ →
      progRecvOfErase j₀ (0 : Fin nIn → ZMod p) C.program mulE q =
        progRecvOfErase j₀ x C.program mulE q :=
    fun q hq => progRecvOfErase_eq_of_ne j₀ 0 x C.program mulE hq
  have hout_real_sum :
      ∑ j : Fin m, serverOutShare C j (fullSharesOfErase j₀ x inE j.succ)
        (progRecvOfErase j₀ x C.program mulE j.succ) =
      C.eval (arithInterpretation (ZMod p)) x := by
    have hst : ∀ a : Fin nIn, ∑ j : Fin m, fullSharesOfErase j₀ x inE j.succ a = x a :=
      fun a => ProbComp.sum_completeSharesErase j₀ (x a) (fun k => inE k a)
    have hsum_prog := (evalWith_arithProgSteps j₀ x C.program
      (fullSharesOfErase j₀ x inE) hst).2 mulE
    funext o
    simpa [Finset.sum_apply, serverOutShare, Circuit.eval] using hsum_prog (C.outputs o)
  have houtE_eq : ∀ k : Finset.univ.erase j₀,
      serverOutShare C k.1 (inE k) (progRecvOfErase j₀ 0 C.program mulE k.1.succ) =
        serverOutShare C k.1 (fullSharesOfErase j₀ x inE k.1.succ)
          (progRecvOfErase j₀ x C.program mulE k.1.succ) := by
    intro ⟨k, hk⟩
    have hkne : k ≠ j₀ := (Finset.mem_erase.mp hk).1
    have hkne' : k.succ ≠ j₀.succ := fun h => hkne (Fin.succ_inj.mp h)
    have hin_k : fullSharesOfErase j₀ x inE k.succ = inE ⟨k, hk⟩ := by
      funext a
      change ProbComp.completeSharesErase (G := ZMod p) j₀ (x a) (fun q => inE q a) k =
        inE ⟨k, hk⟩ a
      simp [ProbComp.completeSharesErase, hkne]
    rw [hin_k, hprog_eq k.succ hkne']
  refine PartyView.ext ?_ rfl ?_
  · revert hi
    refine Fin.cases (fun _ => rfl) (fun j hi => ?_) i
    have hjne : j ≠ j₀ := fun h => hj₀ (by rw [← h]; exact hi)
    funext a
    change (if hj : j = j₀ then (0 : Fin nIn → ZMod p)
      else inE ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩) a =
      ProbComp.completeSharesErase (G := ZMod p) j₀ (x a) (fun q => inE q a) j
    simp [ProbComp.completeSharesErase, hjne]
  · refine congrArg₂ Schedule.Received.append (hprog_eq i hine) ?_
    by_cases hci : i = 0
    · subst hci
      have hmsgs :
          ProbComp.completeSharesErase j₀
            (if hc : (0 : Fin (m + 1)) ∈ I then
              I.restrict (clientCircuitOut p m C x) ⟨0, hc⟩ else 0)
            (fun k : Finset.univ.erase j₀ =>
              serverOutShare C k.1 (inE k) (progRecvOfErase j₀ 0 C.program mulE k.1.succ)) =
          fun j => serverOutShare C j (fullSharesOfErase j₀ x inE j.succ)
            (progRecvOfErase j₀ x C.program mulE j.succ) := by
        simp only [hi, ↓reduceDIte, Finset.restrict_def, clientCircuitOut]
        have hres :
            (fun k : Finset.univ.erase j₀ =>
              serverOutShare C k.1 (inE k) (progRecvOfErase j₀ 0 C.program mulE k.1.succ)) =
            (Finset.univ.erase j₀).restrict (fun j =>
              serverOutShare C j (fullSharesOfErase j₀ x inE j.succ)
                (progRecvOfErase j₀ x C.program mulE j.succ)) := by
          ext k o
          exact congrFun (houtE_eq k) o
        rw [hres]
        exact ProbComp.completeSharesErase_restrict_erase j₀ hout_real_sum
      rw [hmsgs]
    · exact deliverGatherList_nonClient _ _ (List.finRange m) hci

/-! ### Main theorems for `arithCircuitBeaverProtocol` in `beaverTripleWorld p m` -/

/-- Composed Beaver setup simulator for `arithCircuitBeaverProtocol p m C` against any coalition `I`
missing server `j₀.succ`. -/
noncomputable def arithCircuitBeaverSetupSim (p m : ℕ) [NeZero p] [NeZero m] {nIn nOut : ℕ}
    (C : Circuit (arithSignature (ZMod p)) nIn nOut)
    (I : Finset (Fin (m + 1))) (j₀ : Fin m) :
    SetupSimulator
      (Schedule.compose (fun _ => beaverMulSchedule p m) (arithCircuitHybridSchedule p m C))
      (fun _ => Unit) (ServerClientIn p m nIn)
      (Schedule.ComposedCoins (fun _ _ => Unit) (fun _ => Unit)
        (arithCircuitHybridSchedule p m C))
      (ServerClientOut p m nOut) I :=
  composeSetupSim (arithCircuitHybridProtocol p m C)
    (arithCircuitHybridSetupSim p m C I j₀) (beaverMulSubSim p m)

/-- **Perfect passive (semi-honest) security of Beaver arithmetic-circuit evaluation**: for EVERY
modulus `p` (including `p = 2^q`), EVERY `m ≥ 1` servers + `1` client, EVERY arithmetic circuit
`C`, EVERY secret input vector `x : Fin nIn → ZMod p`, and EVERY static coalition
`I : Finset (Fin (m + 1))` missing at least one server `j₀.succ` (`hj₀ : j₀.succ ∉ I`), the real
joint distribution of `I`'s views and all parties' outputs in `beaverTripleWorld p m` equals the
ideal distribution simulated by `arithCircuitBeaverSetupSim` using ONLY `I`'s ideal outputs. -/
theorem perfectPassiveSecure_arithCircuitBeaver {p m nIn nOut : ℕ} [NeZero p] [NeZero m]
    (C : Circuit (arithSignature (ZMod p)) nIn nOut)
    {I : Finset (Fin (m + 1))} {j₀ : Fin m} (hj₀ : j₀.succ ∉ I)
    (x : Fin nIn → ZMod p) :
    ProbComp.eval (idealJoint
        (Functionality.ofDeterministic (fun _ : Fin (m + 1) → Unit => clientCircuitOut p m C x))
        I (arithCircuitBeaverSetupSim p m C I j₀) (fun _ => ())) =
      (additiveShareSetup p m nIn x).bind
        ((arithCircuitBeaverProtocol p m C).realJoint (beaverTripleWorld p m) I) :=
  realJoint_compose_with_setup_beaver (arithCircuitHybridProtocol p m C)
    (fun _ => additiveShareSetup p m nIn x)
    (Functionality.ofDeterministic (fun _ : Fin (m + 1) → Unit => clientCircuitOut p m C x))
    (scheduleProperFor_arithCircuitHybridSchedule C hj₀)
    (arithCircuitHybridSetupSim p m C I j₀)
    (fun _ => ())
    (idealJoint_eq_setup_arithCircuitHybrid C hj₀ x)

/-- **Exact client output correctness of `arithCircuitBeaverProtocol`**: on every supported
execution in `beaverTripleWorld p m` after `additiveShareSetup p m nIn x`, the client (`0`)
outputs `C.eval (arithInterpretation (ZMod p)) x`. -/
theorem client_output_arithCircuitBeaverProtocol {p m nIn nOut : ℕ} [NeZero p] [NeZero m]
    (C : Circuit (arithSignature (ZMod p)) nIn nOut) (x : Fin nIn → ZMod p) :
    ∀ res ∈ ((additiveShareSetup p m nIn x).bind
        ((arithCircuitBeaverProtocol p m C).evalWith (beaverTripleWorld p m))).support,
      res.2 0 = C.eval (arithInterpretation (ZMod p)) x := by
  intro res hres
  have hsec := congrArg (PMF.map Prod.snd)
    (perfectPassiveSecure_arithCircuitBeaver C (I := ∅) (j₀ := (0 : Fin m))
      (Finset.notMem_empty _) x)
  simp only [idealJoint, Functionality.ofDeterministic, pure_bind, bind_pure_comp,
    ProbComp.eval_map, PMF.map_comp] at hsec
  rw [Protocol.bind_realJoint, PMF.map_comp] at hsec
  change PMF.map (Function.const _ (clientCircuitOut p m C x)) _ = PMF.map Prod.snd _ at hsec
  rw [PMF.map_const] at hsec
  have hmem : res.2 ∈
      (((additiveShareSetup p m nIn x).bind
        ((arithCircuitBeaverProtocol p m C).evalWith (beaverTripleWorld p m))).map
          Prod.snd).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨res, hres, rfl⟩
  rw [← hsec, PMF.mem_support_pure_iff] at hmem
  exact congrFun hmem 0

/-- **Zero-leakage server view independence**: for any coalition `I` of servers missing at least
one server (`j₀.succ ∉ I`) and excluding the client (`0 ∉ I`), the coalition's marginal view
distribution in `arithCircuitBeaverProtocol` is completely identical for any two secret input
vectors `x₁, x₂ : Fin nIn → ZMod p`. -/
theorem serverViewDist_arithCircuitBeaver_indep {p m nIn nOut : ℕ} [NeZero p] [NeZero m]
    (C : Circuit (arithSignature (ZMod p)) nIn nOut)
    {I : Finset (Fin (m + 1))} {j₀ : Fin m} (hj₀ : j₀.succ ∉ I)
    (hClient : (0 : Fin (m + 1)) ∉ I) (x₁ x₂ : Fin nIn → ZMod p) :
    ((additiveShareSetup p m nIn x₁).bind
        ((arithCircuitBeaverProtocol p m C).evalWith (beaverTripleWorld p m))).map
          (fun r => I.restrict r.1) =
      ((additiveShareSetup p m nIn x₂).bind
        ((arithCircuitBeaverProtocol p m C).evalWith (beaverTripleWorld p m))).map
          (fun r => I.restrict r.1) := by
  have hview : ∀ x : Fin nIn → ZMod p,
      ((additiveShareSetup p m nIn x).bind
        ((arithCircuitBeaverProtocol p m C).evalWith (beaverTripleWorld p m))).map
          (fun r => I.restrict r.1) =
      ProbComp.eval (arithCircuitBeaverSetupSim p m C I j₀ (fun _ => ())
        (I.restrict (clientCircuitOut p m C x))) := by
    intro x
    have hsec := congrArg (PMF.map Prod.fst)
      (perfectPassiveSecure_arithCircuitBeaver C hj₀ x)
    rw [Protocol.bind_realJoint, PMF.map_comp] at hsec
    simp only [idealJoint, Functionality.ofDeterministic, pure_bind, bind_pure_comp,
      ProbComp.eval_map, PMF.map_comp] at hsec
    change PMF.map id _ = _ at hsec
    rw [PMF.map_id] at hsec
    exact hsec.symm
  rw [hview x₁, hview x₂]
  have hy : I.restrict (clientCircuitOut p m C x₁) = I.restrict (clientCircuitOut p m C x₂) := by
    funext ⟨i, hi⟩
    refine Fin.cases (fun h => (hClient h).elim) (fun j _ => rfl) i hi
  rw [hy]

end Papers.arxiv_2305_14727
