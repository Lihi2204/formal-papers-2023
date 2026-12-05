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

public import CslibFrontier.Crypto.Protocols.MPC.Beaver
public import CslibFrontier.Crypto.Protocols.MPC.Composition
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Proper-Coalition Beaver Composition and Communication-Free Affine Share Maps

This module builds the reusable proper-coalition composition lemmas linking the ideal
`ZMod p` shared-multiplication hybrid world (`sharedRingMulWorld p m`) to Beaver's online
multiplication protocol (`Cslib.Crypto.Protocols.MPC.Beaver.beaverMulProtocol p m` in
`beaverTripleWorld p m`), for the formalization of
[Saadeh–Senellart–Bressan, *Confidential Truth Finding with Multi-Party Computation
(Extended Version)*, arXiv:2305.14727].

Because `Beaver.perfectSemiHonestPrivateProper_beaverMul` establishes perfect semi-honest privacy
for every *proper* server coalition `J ≠ Finset.univ`, replacing every `sharedRingMulSpec p m`
oracle round of an outer protocol `P` with `Beaver.beaverMulProtocol p m` via
`Cslib.Crypto.Protocols.MPC.Protocol.compose` preserves exact real/ideal joint distributions for
every coalition `I` whose induced server sub-coalition at each oracle round is proper
(`ScheduleProperFor sc I`).

We also formalize the communication-free (`Schedule = []`) public affine share transformation
`x ↦ a * x + b` used in Section 4.2 (`main.tex:419-423`) for pre-computed linear normalization.
-/

public section

namespace Papers.arxiv_2305_14727

open Cslib Cslib.Probability
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Beaver
open Cslib.Crypto.Protocols.MPC.Composition

/-! ### Ideal `ZMod p` shared-multiplication oracle specification and Beaver subprotocol -/

/-- `m`-ary oracle specification for shared multiplication over `ZMod p`, matching the input and
output types of `Cslib.Crypto.Protocols.MPC.Beaver.beaverMulProtocol p m` definitionally. -/
@[expose, reducible] def sharedRingMulSpec (p m : ℕ) : MultiOracleSpec where
  Op := Unit
  arity _ := m
  Query _ _ := ZMod p × ZMod p
  Answer _ _ := ZMod p

/-- Ideal memoryless world for `sharedRingMulSpec p m` backed by `sharedMulFunctionality m` over
`ZMod p`. -/
@[expose] noncomputable def sharedRingMulWorld (p m : ℕ) [NeZero p] :
    MultiOracleWorld (sharedRingMulSpec p m) :=
  fun _ q => sharedMulFunctionality (R := ZMod p) m q

/-- Semantic characterization of `sharedRingMulWorld p m`: evaluating the multiplication oracle
samples fresh uniform additive shares of `(∑ i, (q i).1) * (∑ i, (q i).2)`. -/
theorem sharedRingMulWorld_eq_sampleAdditiveShares (p m : ℕ) [NeZero p]
    (q : Fin m → ZMod p × ZMod p) :
    sharedRingMulWorld p m () q =
      ProbComp.sampleAdditiveShares m ((∑ i : Fin m, (q i).1) * (∑ i : Fin m, (q i).2)) :=
  rfl

/-- Subprotocol family replacing the unique `Unit` operation of `sharedRingMulSpec p m` with
`Beaver.beaverMulProtocol p m`. -/
@[expose] def beaverMulSub (p m : ℕ) :
    (op : (sharedRingMulSpec p m).Op) →
      Protocol ((sharedRingMulSpec p m).arity op) (beaverTripleSpec p m)
        (beaverMulSchedule p m) ((sharedRingMulSpec p m).Query op)
        (fun _ => Unit) ((sharedRingMulSpec p m).Answer op) :=
  fun _ => beaverMulProtocol p m

/-- Proper-coalition simulator family for `beaverMulSub p m`. -/
@[expose] noncomputable def beaverMulSubSim (p m : ℕ) [NeZero p] :
    (op : (sharedRingMulSpec p m).Op) →
      (J : Finset (Fin ((sharedRingMulSpec p m).arity op))) →
        CoalitionSimulator (beaverMulSchedule p m) ((sharedRingMulSpec p m).Query op)
          (fun _ => Unit) ((sharedRingMulSpec p m).Answer op) J :=
  fun _ J => beaverMulSim p m J

/-! ### Proper-coalition condition on protocol schedules -/

/-- Predicate stating that every oracle round in `sc` induces a proper sub-coalition
`subCoalition parties I ≠ Finset.univ`. -/
def ScheduleProperFor {m : ℕ} {spec : MultiOracleSpec}
    (sc : Schedule m spec) (I : Finset (Fin m)) : Prop :=
  ∀ (op : spec.Op) (parties : Fin (spec.arity op) ↪ Fin m),
    Round.oracle op parties ∈ sc → subCoalition parties I ≠ Finset.univ

/-- The empty schedule is proper for every coalition. -/
theorem scheduleProperFor_nil {m : ℕ} {spec : MultiOracleSpec} (I : Finset (Fin m)) :
    ScheduleProperFor ([] : Schedule m spec) I := by
  intro _ _ h
  cases h

/-- Prepending a message round preserves `ScheduleProperFor`. -/
theorem scheduleProperFor_cons_message {m : ℕ} {spec : MultiOracleSpec}
    {sender receiver : Fin m} {Msg : Type} {sc : Schedule m spec} {I : Finset (Fin m)}
    (h : ScheduleProperFor sc I) :
    ScheduleProperFor (Round.message sender receiver Msg :: sc) I := by
  intro op parties hmem
  rcases List.mem_cons.mp hmem with hhead | htail
  · cases hhead
  · exact h op parties htail

/-- Prepending an oracle round preserves `ScheduleProperFor` when the induced sub-coalition is
proper. -/
theorem scheduleProperFor_cons_oracle {m : ℕ} {spec : MultiOracleSpec}
    {op : spec.Op} {parties : Fin (spec.arity op) ↪ Fin m} {sc : Schedule m spec}
    {I : Finset (Fin m)}
    (hhead : subCoalition parties I ≠ Finset.univ) (htail : ScheduleProperFor sc I) :
    ScheduleProperFor (Round.oracle op parties :: sc) I := by
  intro op' parties' hmem
  rcases List.mem_cons.mp hmem with heq | hmem'
  · cases heq
    exact hhead
  · exact htail op' parties' hmem'

/-- Concatenating two proper schedules yields a proper schedule. -/
theorem scheduleProperFor_append {m : ℕ} {spec : MultiOracleSpec}
    {sc₁ sc₂ : Schedule m spec} {I : Finset (Fin m)}
    (h₁ : ScheduleProperFor sc₁ I) (h₂ : ScheduleProperFor sc₂ I) :
    ScheduleProperFor (sc₁ ++ sc₂) I := by
  intro op parties hmem
  rcases List.mem_append.mp hmem with hmem₁ | hmem₂
  · exact h₁ op parties hmem₁
  · exact h₂ op parties hmem₂

/-- For the identity embedding `Function.Embedding.refl (Fin m)`, `subCoalition` equals `I`. -/
theorem subCoalition_refl {m : ℕ} (I : Finset (Fin m)) :
    subCoalition (Function.Embedding.refl (Fin m)) I = I := by
  ext s
  simp [mem_subCoalition]

/-- If `I` misses some server `j₀ : Fin m` under `Fin.castSuccEmb`, the induced server
sub-coalition is proper. -/
theorem subCoalition_castSuccEmb_ne_univ {m : ℕ} {I : Finset (Fin (m + 1))}
    {j₀ : Fin m} (hj₀ : j₀.castSucc ∉ I) :
    subCoalition Fin.castSuccEmb I ≠ Finset.univ := by
  intro huniv
  have hmem : j₀ ∈ subCoalition Fin.castSuccEmb I := huniv ▸ Finset.mem_univ j₀
  exact hj₀ (mem_subCoalition.mp hmem)

/-- For any schedule over a non-empty-arity oracle spec, the empty coalition `∅` is proper whenever
every oracle op has nonzero arity. -/
theorem scheduleProperFor_empty_of_neZero {k : ℕ} {spec : MultiOracleSpec}
    (harity : ∀ op : spec.Op, NeZero (spec.arity op))
    (sc : Schedule k spec) :
    ScheduleProperFor sc ∅ := by
  intro op parties _ huniv
  have : NeZero (spec.arity op) := harity op
  have hmem : (0 : Fin (spec.arity op)) ∈ subCoalition parties ∅ := huniv ▸ Finset.mem_univ 0
  exact Finset.notMem_empty _ (mem_subCoalition.mp hmem)

/-! ### Kernel congruence and proper-coalition composition -/

/-- Congruence for `Composition.kernelRun`: two subprotocol kernels that agree on every oracle
round's induced sub-coalition produce the exact same joint distribution. -/
theorem kernelRun_congr {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₁ : Schedule m spec₁}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    {State Out : Fin m → Type}
    {μ₁ μ₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      ((s : Fin (spec₁.arity op)) → spec₁.Query op s) →
      PMF (((s : J) → PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s) ×
        ((s : Fin (spec₁.arity op)) → spec₁.Answer op s))}
    (I : Finset (Fin m)) (steps : Steps State Out sc₁) (st : (i : Fin m) → State i)
    (hμ : ∀ (op : spec₁.Op) (parties : Fin (spec₁.arity op) ↪ Fin m),
      Round.oracle op parties ∈ sc₁ →
      ∀ q, μ₁ op (subCoalition parties I) q = μ₂ op (subCoalition parties I) q) :
    kernelRun μ₁ I steps st = kernelRun μ₂ I steps st := by
  induction steps with
  | done _ => rfl
  | message send next ih =>
    simp only [kernelRun]
    congr 1
    exact ih _ fun op parties hmem q => hμ op parties (List.mem_cons_of_mem _ hmem) q
  | @oracle _ _ op parties rest query next ih =>
    simp only [kernelRun]
    rw [hμ op parties List.mem_cons_self]
    refine congrArg (PMF.bind _) (funext fun ⟨v_sub, ans⟩ => ?_)
    congr 1
    exact ih _ fun op' parties' hmem q => hμ op' parties' (List.mem_cons_of_mem _ hmem) q

/-- Proper-coalition composition identity: if every subprotocol `Sub op` satisfies
`PerfectSemiHonestPrivateProper` in `W₂` for `W₁ op` and `sc₁` is proper for `I`, then the real
joint distribution of `P.compose Sub` in `W₂` equals the real joint distribution of `P` in `W₁`
expanded by `expandSimSteps S₂ I P.steps`. -/
theorem realJoint_compose_of_proper {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₁ : Schedule m spec₁} {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {In Coins₁ Out : Fin m → Type}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    {P : Protocol m spec₁ sc₁ In Coins₁ Out}
    {W₁ : MultiOracleWorld spec₁} {W₂ : MultiOracleWorld spec₂}
    {Sub : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op)}
    {S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J}
    (hSub : ∀ op, PerfectSemiHonestPrivateProper (Sub op) W₂ (W₁ op) (S₂ op))
    {I : Finset (Fin m)} (hI : ScheduleProperFor sc₁ I) (x : (i : Fin m) → In i) :
    (P.compose Sub).realJoint W₂ I x =
      (P.realJoint W₁ I x).bind fun ⟨v₁, y⟩ =>
        (ProbComp.eval (expandSimSteps S₂ I P.steps
          (fun i => (x i.1, (v₁ i).coins)) (fun i => (v₁ i).received))).map fun sub =>
            (fun i : I => ⟨x i.1, ((v₁ i).coins, (sub i).1), (sub i).2⟩, y) := by
  rw [Protocol.realJoint_compose_eq_kernelRun, Protocol.realJoint_bind_expandSimSteps_eq_kernelRun]
  refine congrArg (PMF.bind _) (funext fun c₁ => ?_)
  congr 1
  exact kernelRun_congr I P.steps (fun i => (x i, c₁ i)) fun op parties hmem q =>
    (hSub op (subCoalition parties I) (hI op parties hmem) q).symm

/-- Specialization of `realJoint_compose_of_proper` to replacing `sharedRingMulWorld p m` with
`Beaver.beaverMulProtocol p m` in `beaverTripleWorld p m`. -/
theorem realJoint_compose_beaver {k p m : ℕ} [NeZero p]
    {sc₁ : Schedule k (sharedRingMulSpec p m)} {In Coins₁ Out : Fin k → Type}
    (P : Protocol k (sharedRingMulSpec p m) sc₁ In Coins₁ Out)
    {I : Finset (Fin k)} (hI : ScheduleProperFor sc₁ I) (x : (i : Fin k) → In i) :
    (P.compose (beaverMulSub p m)).realJoint (beaverTripleWorld p m) I x =
      (P.realJoint (sharedRingMulWorld p m) I x).bind fun ⟨v₁, y⟩ =>
        (ProbComp.eval (expandSimSteps (beaverMulSubSim p m) I P.steps
          (fun i => (x i.1, (v₁ i).coins)) (fun i => (v₁ i).received))).map fun sub =>
            (fun i : I => ⟨x i.1, ((v₁ i).coins, (sub i).1), (sub i).2⟩, y) :=
  realJoint_compose_of_proper
    (S₂ := beaverMulSubSim p m)
    (fun _ => perfectSemiHonestPrivateProper_beaverMul p m) hI x

/-- Exact output distribution preservation when composing any protocol over `sharedRingMulSpec p m`
with `beaverMulSub p m` (`m > 0`). -/
theorem outputDist_compose_beaver {k p m : ℕ} [NeZero p] [NeZero m]
    {sc₁ : Schedule k (sharedRingMulSpec p m)} {In Coins₁ Out : Fin k → Type}
    (P : Protocol k (sharedRingMulSpec p m) sc₁ In Coins₁ Out)
    (x : (i : Fin k) → In i) :
    ((P.compose (beaverMulSub p m)).evalWith (beaverTripleWorld p m) x).map Prod.snd =
      (P.evalWith (sharedRingMulWorld p m) x).map Prod.snd := by
  have hEmpty : ScheduleProperFor sc₁ ∅ :=
    scheduleProperFor_empty_of_neZero (fun _ => inferInstance) sc₁
  have hjoint := congrArg (PMF.map Prod.snd) (realJoint_compose_beaver P hEmpty x)
  simp only [Protocol.realJoint, PMF.map_comp, PMF.map_bind] at hjoint
  have hconst :
      (fun pair : ((i : (∅ : Finset (Fin k))) → PartyView In Coins₁ sc₁ i) ×
          ((i : Fin k) → Out i) =>
        (ProbComp.eval (expandSimSteps (beaverMulSubSim p m) ∅ P.steps
          (fun i => (x i.1, (pair.1 i).coins)) (fun i => (pair.1 i).received))).map
          (Prod.snd ∘ fun sub =>
            (fun i : (∅ : Finset (Fin k)) =>
              (⟨x i.1, ((pair.1 i).coins, (sub i).1), (sub i).2⟩ :
                PartyView In (Schedule.ComposedCoins (fun _ _ => Unit) Coins₁ sc₁)
                  (Schedule.compose (fun _ => beaverMulSchedule p m) sc₁) i.1),
              pair.2))) =
      fun pair => PMF.pure pair.2 := by
    funext ⟨v₁, y⟩
    exact PMF.map_const _ y
  calc ((P.compose (beaverMulSub p m)).evalWith (beaverTripleWorld p m) x).map Prod.snd
      = ((P.compose (beaverMulSub p m)).evalWith (beaverTripleWorld p m) x).map
          (Prod.snd ∘ Prod.map (∅ : Finset (Fin k)).restrict id) := rfl
    _ = ((P.evalWith (sharedRingMulWorld p m) x).map
          (Prod.map (∅ : Finset (Fin k)).restrict id)).bind (fun pair => PMF.pure pair.2) := by
        rw [hjoint, hconst]
    _ = (P.evalWith (sharedRingMulWorld p m) x).map Prod.snd := by
        change (((P.evalWith (sharedRingMulWorld p m) x).map
          (Prod.map (∅ : Finset (Fin k)).restrict id)).map Prod.snd) = _
        rw [PMF.map_comp]
        rfl

/-- Composing a proper-coalition perfectly private protocol over `sharedRingMulWorld p m` with
`beaverMulSub p m` preserves `PerfectSemiHonestPrivateProper` in `beaverTripleWorld p m`. -/
theorem perfectSemiHonestPrivateProper_compose_beaver {k p m : ℕ} [NeZero p]
    {sc₁ : Schedule k (sharedRingMulSpec p m)} {In Coins₁ Out : Fin k → Type}
    {P : Protocol k (sharedRingMulSpec p m) sc₁ In Coins₁ Out}
    {f : Functionality k In Out}
    {S₁ : (I : Finset (Fin k)) → CoalitionSimulator sc₁ In Coins₁ Out I}
    (hP : PerfectSemiHonestPrivateProper P (sharedRingMulWorld p m) f S₁)
    (hProp : ∀ I : Finset (Fin k), I ≠ Finset.univ → ScheduleProperFor sc₁ I) :
    PerfectSemiHonestPrivateProper (P.compose (beaverMulSub p m)) (beaverTripleWorld p m) f
      (fun I => composeSim P (S₁ I) (beaverMulSubSim p m)) := by
  intro I hI x
  rw [realJoint_compose_beaver P (hProp I hI) x, ← hP I hI x]
  simp [idealJoint, composeSim, PMF.bind_bind]
  rfl

/-- Expand a setup simulator `S₁` for `P` through subprotocol simulators `S₂`, using each simulated
party's view input `(v₁ i).input` (which encodes the setup-dealt input share). -/
@[expose] noncomputable def composeSetupSim {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₁ : Schedule m spec₁} {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {X In Coins₁ Out : Fin m → Type}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    (P : Protocol m spec₁ sc₁ In Coins₁ Out) {I : Finset (Fin m)}
    (S₁ : SetupSimulator sc₁ X In Coins₁ Out I)
    (S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J) :
    SetupSimulator (Schedule.compose sc₂ sc₁) X In
      (Schedule.ComposedCoins Coins₂ Coins₁ sc₁) Out I :=
  fun xI yI => do
    let v₁ ← S₁ xI yI
    let sub ← expandSimSteps S₂ I P.steps
      (fun i => ((v₁ i).input, (v₁ i).coins)) (fun i => (v₁ i).received)
    return fun i => ⟨(v₁ i).input, ((v₁ i).coins, (sub i).1), (sub i).2⟩

/-- Pointwise setup-composition theorem for Beaver multiplication: for any setup `setup`, any
functionality `f`, and any coalition `I` for which `sc₁` is proper, if `S₁` simulates
`(setup x).bind (P.realJoint (sharedRingMulWorld p m) I)`, then `composeSetupSim P S₁
(beaverMulSubSim p m)` simulates `(setup x).bind ((P.compose (beaverMulSub p m)).realJoint
(beaverTripleWorld p m) I)`. -/
theorem realJoint_compose_with_setup_beaver {k p m : ℕ} [NeZero p]
    {sc₁ : Schedule k (sharedRingMulSpec p m)} {X In Coins₁ Out : Fin k → Type}
    (P : Protocol k (sharedRingMulSpec p m) sc₁ In Coins₁ Out)
    (setup : ((i : Fin k) → X i) → PMF ((i : Fin k) → In i))
    (f : Functionality k X Out)
    {I : Finset (Fin k)} (hI : ScheduleProperFor sc₁ I)
    (S₁ : SetupSimulator sc₁ X In Coins₁ Out I)
    (x : (i : Fin k) → X i)
    (hSim : ProbComp.eval (idealJoint f I S₁ x) =
      (setup x).bind (P.realJoint (sharedRingMulWorld p m) I)) :
    ProbComp.eval (idealJoint f I (composeSetupSim P S₁ (beaverMulSubSim p m)) x) =
      (setup x).bind ((P.compose (beaverMulSub p m)).realJoint (beaverTripleWorld p m) I) := by
  have hreal_in : ∀ (inVal : (i : Fin k) → In i),
      (P.compose (beaverMulSub p m)).realJoint (beaverTripleWorld p m) I inVal =
        (P.realJoint (sharedRingMulWorld p m) I inVal).bind fun ⟨v₁, y⟩ =>
          (ProbComp.eval (expandSimSteps (beaverMulSubSim p m) I P.steps
            (fun i => ((v₁ i).input, (v₁ i).coins)) (fun i => (v₁ i).received))).map fun sub =>
              (fun i : I => ⟨(v₁ i).input, ((v₁ i).coins, (sub i).1), (sub i).2⟩, y) := by
    intro inVal
    rw [realJoint_compose_beaver P hI inVal]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨v₁, y⟩ hmem => ?_
    simp only [Protocol.realJoint, Protocol.evalWith_eq, PMF.mem_support_map_iff,
      PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨views, out⟩, ⟨r, _, recv, _, hres⟩, hv⟩
    cases hres
    cases hv
    rfl
  calc ProbComp.eval (idealJoint f I (composeSetupSim P S₁ (beaverMulSubSim p m)) x)
      = (ProbComp.eval (idealJoint f I S₁ x)).bind fun ⟨v₁, y⟩ =>
          (ProbComp.eval (expandSimSteps (beaverMulSubSim p m) I P.steps
            (fun i => ((v₁ i).input, (v₁ i).coins)) (fun i => (v₁ i).received))).map fun sub =>
              (fun i : I => ⟨(v₁ i).input, ((v₁ i).coins, (sub i).1), (sub i).2⟩, y) := by
        simp [idealJoint, composeSetupSim, PMF.bind_bind]
        rfl
    _ = ((setup x).bind (P.realJoint (sharedRingMulWorld p m) I)).bind fun ⟨v₁, y⟩ =>
          (ProbComp.eval (expandSimSteps (beaverMulSubSim p m) I P.steps
            (fun i => ((v₁ i).input, (v₁ i).coins)) (fun i => (v₁ i).received))).map fun sub =>
              (fun i : I => ⟨(v₁ i).input, ((v₁ i).coins, (sub i).1), (sub i).2⟩, y) := by
        rw [hSim]
    _ = (setup x).bind ((P.compose (beaverMulSub p m)).realJoint (beaverTripleWorld p m) I) := by
        rw [PMF.bind_bind]
        refine congrArg (PMF.bind (setup x)) (funext fun inVal => (hreal_in inVal).symm)

/-- View-distribution transfer under Beaver composition: if coalition `I` (for which `sc₁` is
proper) has identical marginal view distributions on `x` and `x'` in `sharedRingMulWorld p m`
with `I.restrict x = I.restrict x'`, then the same holds in `beaverTripleWorld p m` after
composing with `beaverMulSub p m`. -/
theorem viewDist_compose_beaver_eq {k p m : ℕ} [NeZero p]
    {sc₁ : Schedule k (sharedRingMulSpec p m)} {In Coins₁ Out : Fin k → Type}
    (P : Protocol k (sharedRingMulSpec p m) sc₁ In Coins₁ Out)
    {I : Finset (Fin k)} (hI : ScheduleProperFor sc₁ I)
    {x x' : (i : Fin k) → In i} (hx : I.restrict x = I.restrict x')
    (hview : (P.evalWith (sharedRingMulWorld p m) x).map (fun r => I.restrict r.1) =
      (P.evalWith (sharedRingMulWorld p m) x').map (fun r => I.restrict r.1)) :
    ((P.compose (beaverMulSub p m)).evalWith (beaverTripleWorld p m) x).map
        (fun r => I.restrict r.1) =
      ((P.compose (beaverMulSub p m)).evalWith (beaverTripleWorld p m) x').map
        (fun r => I.restrict r.1) := by
  have hproj : ∀ (z : (i : Fin k) → In i),
      ((P.compose (beaverMulSub p m)).evalWith (beaverTripleWorld p m) z).map
          (fun r => I.restrict r.1) =
        ((P.evalWith (sharedRingMulWorld p m) z).map (fun r => I.restrict r.1)).bind fun v₁ =>
          (ProbComp.eval (expandSimSteps (beaverMulSubSim p m) I P.steps
            (fun i => (z i.1, (v₁ i).coins)) (fun i => (v₁ i).received))).map fun sub =>
              fun i : I => ⟨z i.1, ((v₁ i).coins, (sub i).1), (sub i).2⟩ := by
    intro z
    have hj := congrArg (PMF.map Prod.fst) (realJoint_compose_beaver P hI z)
    simp only [Protocol.realJoint, PMF.map_comp, PMF.map_bind, PMF.bind_map,
      Function.comp_def] at hj ⊢
    exact hj
  rw [hproj x, hproj x', hview]
  refine congrArg (PMF.bind _) (funext fun v₁ => ?_)
  have hxi : (fun i : I => x i.1) = (fun i : I => x' i.1) := hx
  have hst : (fun i : I => (x i.1, (v₁ i).coins)) = (fun i : I => (x' i.1, (v₁ i).coins)) := by
    funext i
    exact Prod.ext (congrFun hxi i) rfl
  rw [hst]
  refine congrArg (PMF.map · _) (funext fun sub => funext fun i => ?_)
  simp [congrFun hxi i]

/-! ### Communication-free public affine share transformation (Section 4.2, `main.tex:419-423`) -/

/-- Canonical additive share of a public constant `c : ZMod p`: party `0` holds `c` and all other
parties hold `0`. -/
@[expose] def ringConstShare {p m : ℕ} [NeZero m] (c : ZMod p) (i : Fin m) : ZMod p :=
  if i = 0 then c else 0

/-- The sum of `ringConstShare c` across all `m` parties equals `c`. -/
@[simp] theorem sum_ringConstShare {p m : ℕ} [NeZero m] (c : ZMod p) :
    ∑ i : Fin m, ringConstShare c i = c := by
  simp [ringConstShare]

/-- Zero-round (`Schedule = []`) `m`-party protocol applying a public affine transformation
`x ↦ a * x + b` to additively shared values over `ZMod p` (Section 4.2, `main.tex:419-423`). -/
@[expose] def affineShareProtocol (p m : ℕ) [NeZero m] (a b : ZMod p) :
    Protocol m noOracleSpec [] (fun _ => ZMod p) (fun _ => Unit) (fun _ => ZMod p) where
  sampleCoins _ := pure ()
  steps := .done fun i st => a * st.1 + ringConstShare b i

/-- Exact additive-share correctness of `affineShareProtocol`: the output shares sum to
`a * (∑ i, x i) + b` with zero communication rounds. -/
theorem sum_output_affineShareProtocol {p m : ℕ} [NeZero m] (a b : ZMod p)
    (x : Fin m → ZMod p)
    {res : ((i : Fin m) → PartyView (fun _ => ZMod p) (fun _ => Unit)
        ([] : Schedule m noOracleSpec) i) × (Fin m → ZMod p)}
    (hres : res ∈ ((affineShareProtocol p m a b).evalWith noOracleWorld x).support) :
    ∑ i : Fin m, res.2 i = a * (∑ i : Fin m, x i) + b := by
  rw [Protocol.evalWith_eq] at hres
  have hpi : ProbComp.eval (OracleComp.pi (affineShareProtocol p m a b).sampleCoins) =
      PMF.pure (fun _ => ()) := ProbComp.eval_pi_pure (fun _ => ())
  rw [hpi, PMF.pure_bind] at hres
  simp only [affineShareProtocol, Steps.evalWith_done, PMF.pure_map,
    PMF.mem_support_pure_iff] at hres
  subst hres
  simp only [Protocol.outputOfView, Steps.outputAt, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_ringConstShare]

/-- Deterministic simulator for `affineShareProtocol` (zero communication, exact privacy against
every static coalition `I`). -/
@[expose] def affineShareSim (p m : ℕ) (I : Finset (Fin m)) :
    CoalitionSimulator ([] : Schedule m noOracleSpec)
      (fun _ => ZMod p) (fun _ => Unit) (fun _ => ZMod p) I :=
  fun xI _ => pure fun i => ⟨xI i, (), ()⟩

/-- `affineShareProtocol` is perfectly semi-honest private against every static coalition `I`
for the deterministic local affine map `fun x i => a * x i + ringConstShare b i`. -/
theorem perfectSemiHonestPrivate_affineShareProtocol (p m : ℕ) [NeZero m] (a b : ZMod p) :
    PerfectSemiHonestPrivate (affineShareProtocol p m a b) noOracleWorld
      (Functionality.ofDeterministic fun x i => a * x i + ringConstShare b i)
      (affineShareSim p m) := by
  refine perfectSemiHonestPrivate_of_deterministic _ _ _ _ (fun I x => ?_) (fun x r hr => ?_)
  · rw [Protocol.evalWith_eq]
    have hpi : ProbComp.eval (OracleComp.pi (affineShareProtocol p m a b).sampleCoins) =
        PMF.pure (fun _ => ()) := ProbComp.eval_pi_pure (fun _ => ())
    rw [hpi, PMF.pure_bind]
    simp [affineShareSim, affineShareProtocol, Finset.restrict]
    rfl
  · rw [Protocol.evalWith_eq] at hr
    have hpi : ProbComp.eval (OracleComp.pi (affineShareProtocol p m a b).sampleCoins) =
        PMF.pure (fun _ => ()) := ProbComp.eval_pi_pure (fun _ => ())
    rw [hpi, PMF.pure_bind] at hr
    simp only [affineShareProtocol, Steps.evalWith_done, PMF.pure_map,
      PMF.mem_support_pure_iff] at hr
    subst hr
    rfl

end Papers.arxiv_2305_14727
