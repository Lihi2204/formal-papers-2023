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

public import Papers.arxiv_2305_14727.ConditionedAddition
public import Papers.arxiv_2305_14727.ProperComposition
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Lemma 1: MPC Protocols for Pseudo-Equality (`Π_ℰ`) and Conditioned Additions

This module formalizes Lemma 1 (Conditioned additions, `main.tex:331-339`) of
[Saadeh–Senellart–Bressan, *Confidential Truth Finding with Multi-Party Computation
(Extended Version)*, arXiv:2305.14727] inside the `Cslib.Crypto.Protocols.MPC` framework over
additive secret sharing in `ZMod p` with Beaver multiplication (`Beaver.beaverMulProtocol`).

## Main definitions

- `condEqHybridProtocol`, `condEqBeaverProtocol`: the `m`-party protocol `Π_ℰ` implementing the
  three degree-2 polynomials for `ℰ(z, κ)` using **one** shared multiplication (`z · z`) followed
  by local additions, subtractions, and public-scalar multiplications.
- `condAddHybridProtocol`, `condAddBeaverProtocol`: the `m`-party conditioned-addition protocol
  computing additive shares of `S = ∑_{r=0}^{k-1} P_κ(z^r) · t^r` using `2k` Beaver
  multiplications.

## Main results

- `sum_output_condEqBeaverProtocol`, `sum_output_condEqBeaverProtocol_ternary`: exact output
  reconstruction for `Π_ℰ` (recovering `eqIndicator (∑ i, z i) κ.toRing` on ternary inputs for
  odd `p > 1`).
- `viewDist_condEqBeaverProtocol_eq`: literal Lemma 1 view-independence for every modulus `p`
  (including `p = 2^q`), every `m`, and every proper coalition `I ≠ Finset.univ` — changing the
  other player's share leaves the corrupted player's view distribution identical.
- `perfectSemiHonestPrivateProper_condEqBeaver`: full simulation-based perfect semi-honest privacy
  (`PerfectSemiHonestPrivateProper`) of `Π_ℰ` in `beaverTripleWorld p m` for odd `p`.
- `sum_output_condAddBeaverProtocol`, `viewDist_condAddBeaverProtocol_eq`,
  `perfectSemiHonestPrivateProper_condAddBeaver`: correctness, view-independence, and full
  `PerfectSemiHonestPrivateProper` (for `k ≥ 1` and every modulus `p`, including `p = 2^q`) of
  the conditioned-addition protocol in `beaverTripleWorld p m`.
-/

public section

namespace Papers.arxiv_2305_14727

open Cslib Cslib.Probability
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Beaver
open Cslib.Crypto.Protocols.MPC.Composition

/-! ### Local share post-processing for the three degree-2 polynomials -/

/-- Party `i`'s local additive share of `condPoly cHalf κ z` from its share `z_i` of `z` and
its share `u_i` of `z²` (`main.tex:314-330`). -/
@[expose] def condPolyShare {p m : ℕ} [NeZero m] (cHalf : ZMod p) (κ : TernaryKey)
    (i : Fin m) (z_i u_i : ZMod p) : ZMod p :=
  match κ with
  | .negOne => cHalf * (u_i - z_i)
  | .zero => ringConstShare 1 i - u_i
  | .one => cHalf * (u_i + z_i)

/-- Algebraic correctness of `condPolyShare`: if `∑ i, u i = (∑ i, z i) * (∑ i, z i)`, then
`∑ i, condPolyShare cHalf κ i (z i) (u i) = condPoly cHalf κ (∑ i, z i)`. -/
theorem sum_condPolyShare {p m : ℕ} [NeZero m] (cHalf : ZMod p) (κ : TernaryKey)
    (z u : Fin m → ZMod p) (hu : ∑ i : Fin m, u i = (∑ i : Fin m, z i) * (∑ i : Fin m, z i)) :
    ∑ i : Fin m, condPolyShare cHalf κ i (z i) (u i) = condPoly cHalf κ (∑ i : Fin m, z i) := by
  cases κ with
  | negOne =>
    rw [condPoly_negOne_eq_mul]
    simp only [condPolyShare, ← Finset.mul_sum, Finset.sum_sub_distrib, hu]
  | zero =>
    rw [condPoly_zero_eq_mul]
    simp only [condPolyShare, Finset.sum_sub_distrib, sum_ringConstShare, hu]
  | one =>
    rw [condPoly_one_eq_mul]
    simp only [condPolyShare, ← Finset.mul_sum, Finset.sum_add_distrib, hu]

/-- Local inverse map recovering `u_i` from `z_i` and `out_i = condPolyShare cHalf κ i z_i u_i`
given `cInv` with `cInv * cHalf = 1`. -/
@[expose] def condPolyShareInv {p m : ℕ} [NeZero m] (cInv : ZMod p) (κ : TernaryKey)
    (i : Fin m) (z_i out_i : ZMod p) : ZMod p :=
  match κ with
  | .negOne => cInv * out_i + z_i
  | .zero => ringConstShare 1 i - out_i
  | .one => cInv * out_i - z_i

private theorem condPolyShareInv_left {p m : ℕ} [NeZero m] {cHalf cInv : ZMod p}
    (hinv : cInv * cHalf = 1) (κ : TernaryKey) (i : Fin m) (z_i u_i : ZMod p) :
    condPolyShareInv cInv κ i z_i (condPolyShare cHalf κ i z_i u_i) = u_i := by
  cases κ with
  | negOne =>
    simp only [condPolyShareInv, condPolyShare, ← mul_assoc, hinv, one_mul, sub_add_cancel]
  | zero =>
    simp only [condPolyShareInv, condPolyShare, sub_sub_cancel]
  | one =>
    simp only [condPolyShareInv, condPolyShare, ← mul_assoc, hinv, one_mul, add_sub_cancel_right]

/-! ### Single-entry pseudo-equality protocol `Π_ℰ` (Lemma 1, `main.tex:331-339`) -/

/-- Schedule for `condEqHybridProtocol`: a single `sharedRingMulSpec p m` call computing `[z²]`. -/
@[expose, reducible] def condEqHybridSchedule (p m : ℕ) : Schedule m (sharedRingMulSpec p m) :=
  [.oracle () (Function.Embedding.refl (Fin m))]

/-- Hybrid `m`-party protocol `Π_ℰ` in `sharedRingMulWorld p m`: invokes `sharedRingMulSpec p m`
once on `(z_i, z_i)` to obtain additive shares `u_i` of `z²`, then outputs `condPolyShare cHalf κ
i z_i u_i` locally (`main.tex:314-339`). -/
@[expose] def condEqHybridProtocol (p m : ℕ) [NeZero m] (cHalf : ZMod p) (κ : TernaryKey) :
    Protocol m (sharedRingMulSpec p m) (condEqHybridSchedule p m)
      (fun _ => ZMod p) (fun _ => Unit) (fun _ => ZMod p) where
  sampleCoins _ := pure ()
  steps :=
    Steps.oracle (m := m) (spec := sharedRingMulSpec p m)
      (State := fun _ => ZMod p × Unit)
      (Out := fun _ => ZMod p)
      (op := ()) (parties := Function.Embedding.refl (Fin m)) (sc := [])
      (fun _ st => (st.1, st.1))
      (.done fun i st => condPolyShare cHalf κ i st.1.1 (st.2 i rfl))

/-- Concrete Beaver-triple `m`-party protocol `Π_ℰ` implementing `ℰ(z, κ)` via one call to
`Beaver.beaverMulProtocol p m` in `beaverTripleWorld p m` (`main.tex:331-339`). -/
@[expose] noncomputable def condEqBeaverProtocol (p m : ℕ) [NeZero m] (cHalf : ZMod p)
    (κ : TernaryKey) :
    Protocol m (beaverTripleSpec p m)
      (Schedule.compose (fun _ => beaverMulSchedule p m) (condEqHybridSchedule p m))
      (fun _ => ZMod p)
      (Schedule.ComposedCoins (fun _ _ => Unit) (fun _ => Unit) (condEqHybridSchedule p m))
      (fun _ => ZMod p) :=
  (condEqHybridProtocol p m cHalf κ).compose (beaverMulSub p m)

private def condEqReceived {p m : ℕ} (u_i : ZMod p) (i : Fin m) :
    (condEqHybridSchedule p m).Received i :=
  (fun _ _ => u_i, ())

private theorem deliverOracle_condEq {p m : ℕ} (u : Fin m → ZMod p) (i : Fin m) :
    (Round.deliverOracle (spec := sharedRingMulSpec p m) (op := ())
      (Function.Embedding.refl (Fin m)) u i, ()) = condEqReceived (u i) i := by
  refine Prod.ext (Round.received_oracle_ext fun _ hs => ?_) rfl
  cases hs
  rfl

private theorem evalWith_condEqHybridProtocol {p m : ℕ} [NeZero p] [NeZero m]
    (cHalf : ZMod p) (κ : TernaryKey) (z : Fin m → ZMod p) :
    (condEqHybridProtocol p m cHalf κ).evalWith (sharedRingMulWorld p m) z =
      (ProbComp.eval (ProbComp.sampleAdditiveShares m
        ((∑ i : Fin m, z i) * (∑ i : Fin m, z i)))).map fun u =>
        (fun i => (⟨z i, (), condEqReceived (u i) i⟩ :
            PartyView (fun _ => ZMod p) (fun _ => Unit) (condEqHybridSchedule p m) i),
         fun i => condPolyShare cHalf κ i (z i) (u i)) := by
  rw [Protocol.evalWith_eq]
  have hpi : ProbComp.eval (OracleComp.pi (condEqHybridProtocol p m cHalf κ).sampleCoins) =
      PMF.pure (fun _ => ()) := ProbComp.eval_pi_pure (fun _ => ())
  rw [hpi, PMF.pure_bind]
  simp only [condEqHybridProtocol, sharedRingMulWorld_eq_sampleAdditiveShares,
    Steps.evalWith_oracle, Steps.evalWith_done, PMF.pure_map, PMF.map_bind]
  rw [PMF.map]
  refine congrArg (PMF.bind _) (funext fun u => congrArg PMF.pure ?_)
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact PartyView.ext rfl rfl (deliverOracle_condEq u i)
  · rfl

/-- Output correctness of `condEqBeaverProtocol`: on every supported execution in
`beaverTripleWorld p m`, the parties' output shares sum to `condPoly cHalf κ (∑ i, z i)`. -/
theorem sum_output_condEqBeaverProtocol {p m : ℕ} [NeZero p] [NeZero m]
    (cHalf : ZMod p) (κ : TernaryKey) (z : Fin m → ZMod p) :
    ∀ res ∈ ((condEqBeaverProtocol p m cHalf κ).evalWith (beaverTripleWorld p m) z).support,
      ∑ i : Fin m, res.2 i = condPoly cHalf κ (∑ i : Fin m, z i) := by
  intro res hres
  have hout : res.2 ∈
      (((condEqBeaverProtocol p m cHalf κ).evalWith (beaverTripleWorld p m) z).map
        Prod.snd).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨res, hres, rfl⟩
  rw [condEqBeaverProtocol, outputDist_compose_beaver, evalWith_condEqHybridProtocol,
    PMF.map_comp] at hout
  supp_cases hout with ⟨u, hu, heq⟩
  have hsum := ProbComp.sum_sampleAdditiveShares _ hu
  rw [← heq]
  exact sum_condPolyShare cHalf κ z u hsum

/-- Exact ternary-input correctness of `condEqBeaverProtocol` over odd `ZMod p` (`p > 1`):
when `∑ i, z i ∈ {-1, 0, 1}`, the output shares sum to `eqIndicator (∑ i, z i) κ.toRing`. -/
theorem sum_output_condEqBeaverProtocol_ternary {p m : ℕ} [Fact (1 < p)] [NeZero m]
    (hp : Odd p) (κ : TernaryKey) (z : Fin m → ZMod p) (hz : IsTernary (∑ i : Fin m, z i)) :
    ∀ res ∈ ((condEqBeaverProtocol p m (halfZMod p) κ).evalWith
      (beaverTripleWorld p m) z).support,
      ∑ i : Fin m, res.2 i = eqIndicator (∑ i : Fin m, z i) κ.toRing := by
  intro res hres
  rw [sum_output_condEqBeaverProtocol (halfZMod p) κ z res hres]
  exact condPoly_zmod_eq_eqIndicator hp κ hz

/-- Proper-coalition schedule check for `condEqHybridSchedule`. -/
theorem scheduleProperFor_condEqHybridSchedule {p m : ℕ} {I : Finset (Fin m)}
    (hI : I ≠ Finset.univ) :
    ScheduleProperFor (condEqHybridSchedule p m) I := by
  refine scheduleProperFor_cons_oracle ?_ (scheduleProperFor_nil I)
  simpa [subCoalition_refl] using hI

/-- **Lemma 1 (Conditioned additions — view independence, `main.tex:331-339`)**: for EVERY
modulus `p` (including `p = 2^q`), EVERY `m ≥ 1`, EVERY proper coalition `I ≠ Finset.univ`
(for `m = 2`, either player `{0}` or `{1}`), and ANY two share profiles `z, z'` agreeing on `I`,
the coalition's marginal view distribution in `condEqBeaverProtocol` is identical — `Π_ℰ` reveals
zero information about the other player's share. -/
theorem viewDist_condEqBeaverProtocol_eq {p m : ℕ} [NeZero p] [NeZero m]
    (cHalf : ZMod p) (κ : TernaryKey) {I : Finset (Fin m)} (hI : I ≠ Finset.univ)
    {z z' : Fin m → ZMod p} (hz : I.restrict z = I.restrict z') :
    ((condEqBeaverProtocol p m cHalf κ).evalWith (beaverTripleWorld p m) z).map
        (fun r => I.restrict r.1) =
      ((condEqBeaverProtocol p m cHalf κ).evalWith (beaverTripleWorld p m) z').map
        (fun r => I.restrict r.1) := by
  refine viewDist_compose_beaver_eq (condEqHybridProtocol p m cHalf κ)
    (scheduleProperFor_condEqHybridSchedule hI) hz ?_
  have hfactor : ∀ w : Fin m → ZMod p,
      ((condEqHybridProtocol p m cHalf κ).evalWith (sharedRingMulWorld p m) w).map
          (fun r => I.restrict r.1) =
        (PMF.uniformOfFintype ((i : I) → ZMod p)).map fun uI (i : I) =>
          (⟨w i.1, (), condEqReceived (uI i) i.1⟩ :
            PartyView (fun _ => ZMod p) (fun _ => Unit) (condEqHybridSchedule p m) i.1) := by
    intro w
    rw [evalWith_condEqHybridProtocol, PMF.map_comp,
      ← ProbComp.eval_restrict_sampleAdditiveShares I hI
        ((∑ i : Fin m, w i) * (∑ i : Fin m, w i)), PMF.map_comp]
    rfl
  rw [hfactor z, hfactor z']
  refine congrArg (PMF.map · _) (funext fun uI => funext fun i => ?_)
  have hwi : z i.1 = z' i.1 := congrFun hz i
  simp [hwi]

/-- Ideal randomized shared-pseudo-equality functionality: samples fresh uniform additive shares
summing to `condPoly cHalf κ (∑ i, z i)`. -/
@[expose] noncomputable def condEqFunctionality (p m : ℕ) [NeZero p]
    (cHalf : ZMod p) (κ : TernaryKey) :
    Functionality m (fun _ => ZMod p) (fun _ => ZMod p) :=
  fun z => ProbComp.sampleAdditiveShares m (condPoly cHalf κ (∑ i : Fin m, z i))

/-- Deterministic proper-coalition simulator for `condEqHybridProtocol` given `cInv` with
`cInv * cHalf = 1`. -/
def condEqHybridSim (p m : ℕ) [NeZero m] (cInv : ZMod p) (κ : TernaryKey)
    (I : Finset (Fin m)) :
    CoalitionSimulator (condEqHybridSchedule p m)
      (fun _ => ZMod p) (fun _ => Unit) (fun _ => ZMod p) I :=
  fun zI outI => pure fun i =>
    ⟨zI i, (), condEqReceived (condPolyShareInv cInv κ i.1 (zI i) (outI i)) i.1⟩

/-- Perfect semi-honest privacy of `condEqHybridProtocol` in `sharedRingMulWorld p m` whenever
`cInv * cHalf = 1` (e.g. `cHalf = halfZMod p`, `cInv = 2` for odd `p`). -/
theorem perfectSemiHonestPrivateProper_condEqHybrid {p m : ℕ} [NeZero p] [NeZero m]
    {cHalf cInv : ZMod p} (hinv : cInv * cHalf = 1) (κ : TernaryKey) :
    PerfectSemiHonestPrivateProper (condEqHybridProtocol p m cHalf κ)
      (sharedRingMulWorld p m) (condEqFunctionality p m cHalf κ)
      (condEqHybridSim p m cInv κ) := by
  classical
  intro I hI z
  obtain ⟨j₀, _⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hI)
  let E : Finset (Fin m) := Finset.univ.erase j₀
  let target : ZMod p := condPoly cHalf κ (∑ i : Fin m, z i)
  let sqTarget : ZMod p := (∑ i : Fin m, z i) * (∑ i : Fin m, z i)
  have hinv' : cHalf * cInv = 1 := (mul_comm _ _).trans hinv
  let e : ((k : E) → ZMod p) ≃ ((k : E) → ZMod p) :=
    { toFun := fun uE k => condPolyShare cHalf κ k.1 (z k.1) (uE k)
      invFun := fun outE k => condPolyShareInv cInv κ k.1 (z k.1) (outE k)
      left_inv := fun uE => funext fun k => condPolyShareInv_left hinv κ k.1 (z k.1) (uE k)
      right_inv := fun outE => funext fun k => by
        cases κ with
        | negOne =>
          simp only [condPolyShare, condPolyShareInv, add_sub_cancel_right, ← mul_assoc, hinv',
            one_mul]
        | zero => simp only [condPolyShare, condPolyShareInv, sub_sub_cancel]
        | one =>
          simp only [condPolyShare, condPolyShareInv, sub_add_cancel, ← mul_assoc, hinv',
            one_mul] }
  simp only [pmf_norm, Protocol.realJoint, evalWith_condEqHybridProtocol, idealJoint,
    condEqFunctionality, condEqHybridSim, bind_pure_comp,
    ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase j₀]
  conv_lhs => rw [← PMF.uniformOfFintype_map_equiv e]
  rw [PMF.bind_map]
  change (PMF.uniformOfFintype ((k : E) → ZMod p)).map _ = _
  refine congrArg (PMF.map · _) (funext fun uE => ?_)
  let u := ProbComp.completeSharesErase j₀ sqTarget uE
  let out : Fin m → ZMod p := fun i => condPolyShare cHalf κ i (z i) (u i)
  have hu_sum : ∑ i : Fin m, u i = sqTarget := ProbComp.sum_completeSharesErase j₀ sqTarget uE
  have hout_sum : ∑ i : Fin m, out i = target := sum_condPolyShare cHalf κ z u hu_sum
  have houtE : e uE = E.restrict out := by
    ext ⟨k, hk⟩
    have hne : k ≠ j₀ := (Finset.mem_erase.mp hk).1
    simp [e, out, Finset.restrict, u, ProbComp.completeSharesErase, hne]
  have hout_eq : ProbComp.completeSharesErase j₀ target (e uE) = out := by
    rw [houtE]
    exact ProbComp.completeSharesErase_restrict_erase j₀ hout_sum
  change (fun i : I =>
      (⟨z i.1, (), condEqReceived
        (condPolyShareInv cInv κ i.1 (z i.1) (ProbComp.completeSharesErase j₀ target (e uE) i.1))
        i.1⟩ : PartyView (fun _ => ZMod p) (fun _ => Unit) (condEqHybridSchedule p m) i.1),
      ProbComp.completeSharesErase j₀ target (e uE)) =
    (fun i : I =>
      (⟨z i.1, (), condEqReceived (u i.1) i.1⟩ :
        PartyView (fun _ => ZMod p) (fun _ => Unit) (condEqHybridSchedule p m) i.1),
      out)
  rw [hout_eq]
  refine Prod.ext (funext fun ⟨i, _⟩ => ?_) rfl
  simp [out, condPolyShareInv_left hinv]

/-- **Lemma 1 (Simulation-based passive security of `Π_ℰ`, `main.tex:331-339`)**: for every odd
modulus `p` and `m ≥ 1`, `condEqBeaverProtocol p m (halfZMod p) κ` achieves
`PerfectSemiHonestPrivateProper` in `beaverTripleWorld p m` for `condEqFunctionality`. -/
theorem perfectSemiHonestPrivateProper_condEqBeaver {p m : ℕ} [NeZero p] [NeZero m]
    (hp : Odd p) (κ : TernaryKey) :
    PerfectSemiHonestPrivateProper
      (condEqBeaverProtocol p m (halfZMod p) κ) (beaverTripleWorld p m)
      (condEqFunctionality p m (halfZMod p) κ)
      (fun I => composeSim (condEqHybridProtocol p m (halfZMod p) κ)
        (condEqHybridSim p m 2 κ I) (beaverMulSubSim p m)) :=
  perfectSemiHonestPrivateProper_compose_beaver
    (perfectSemiHonestPrivateProper_condEqHybrid (two_mul_halfZMod hp) κ)
    (fun _ hI => scheduleProperFor_condEqHybridSchedule hI)

/-! ### Vector conditioned-addition protocol `S = ∑_{r=0}^{k-1} P_κ(z^r) · t^r` (Lemma 1) -/

/-- Schedule for computing a `k`-term conditioned sum: `2k` calls to `sharedRingMulSpec p m`
(one for `(z^r)²` and one for `P_κ(z^r) · t^r` per coordinate `r : Fin k`). -/
@[expose, reducible] def condAddSchedule (p m : ℕ) : ℕ → Schedule m (sharedRingMulSpec p m)
  | 0 => []
  | k + 1 =>
    .oracle () (Function.Embedding.refl (Fin m)) ::
      .oracle () (Function.Embedding.refl (Fin m)) ::
      condAddSchedule p m k

/-- Recursive steps for the `k`-term conditioned-addition protocol in `sharedRingMulWorld p m`,
carrying per-party share vectors `(t_i, z_i)` and running accumulator `acc_i`. -/
@[expose] def condAddLoopSteps (p m : ℕ) [NeZero m] (cHalf : ZMod p) (κ : TernaryKey) :
    (k : ℕ) →
      Steps (fun _ : Fin m => ((Fin k → ZMod p) × (Fin k → ZMod p)) × ZMod p)
        (fun _ : Fin m => ZMod p) (condAddSchedule p m k)
  | 0 => .done fun _ st => st.2
  | k + 1 =>
    Steps.oracle (m := m) (spec := sharedRingMulSpec p m)
      (op := ()) (parties := Function.Embedding.refl (Fin m))
      (fun _ st => (st.1.2 0, st.1.2 0))
      (Steps.oracle (m := m) (spec := sharedRingMulSpec p m)
        (op := ()) (parties := Function.Embedding.refl (Fin m))
        (fun i st => (condPolyShare cHalf κ i (st.1.1.2 0) (st.2 i rfl), st.1.1.1 0))
        ((condAddLoopSteps p m cHalf κ k).mapState fun i st =>
          ((fun r => st.1.1.1.1 r.succ, fun r => st.1.1.1.2 r.succ),
           st.1.1.2 + st.2 i rfl)))

/-- Hybrid `m`-party conditioned-addition protocol in `sharedRingMulWorld p m` computing additive
shares of `∑ r : Fin k, condPoly cHalf κ (z r) * t r` (`main.tex:298-339`). -/
@[expose] def condAddHybridProtocol (p m k : ℕ) [NeZero m] (cHalf : ZMod p) (κ : TernaryKey) :
    Protocol m (sharedRingMulSpec p m) (condAddSchedule p m k)
      (fun _ => (Fin k → ZMod p) × (Fin k → ZMod p)) (fun _ => Unit) (fun _ => ZMod p) where
  sampleCoins _ := pure ()
  steps := (condAddLoopSteps p m cHalf κ k).mapState fun _ st => (st.1, 0)

/-- Concrete Beaver-triple `m`-party conditioned-addition protocol in `beaverTripleWorld p m`,
using `2k` calls to `Beaver.beaverMulProtocol p m` (`main.tex:331-339`). -/
@[expose] noncomputable def condAddBeaverProtocol (p m k : ℕ) [NeZero m] (cHalf : ZMod p)
    (κ : TernaryKey) :
    Protocol m (beaverTripleSpec p m)
      (Schedule.compose (fun _ => beaverMulSchedule p m) (condAddSchedule p m k))
      (fun _ => (Fin k → ZMod p) × (Fin k → ZMod p))
      (Schedule.ComposedCoins (fun _ _ => Unit) (fun _ => Unit) (condAddSchedule p m k))
      (fun _ => ZMod p) :=
  (condAddHybridProtocol p m k cHalf κ).compose (beaverMulSub p m)

/-- Proper-coalition schedule check for `condAddSchedule`. -/
theorem scheduleProperFor_condAddSchedule {p m : ℕ} (k : ℕ) {I : Finset (Fin m)}
    (hI : I ≠ Finset.univ) :
    ScheduleProperFor (condAddSchedule p m k) I := by
  induction k with
  | zero => exact scheduleProperFor_nil I
  | succ k ih =>
    refine scheduleProperFor_cons_oracle (by simpa [subCoalition_refl] using hI) ?_
    refine scheduleProperFor_cons_oracle (by simpa [subCoalition_refl] using hI) ih

/-- Exact joint transcript-and-partial-sum sampler for `condAddLoopSteps`. -/
private noncomputable def condAddLoopDist (p m : ℕ) [NeZero p] (cHalf : ZMod p) (κ : TernaryKey) :
    (k : ℕ) → (Fin k → ZMod p) → (Fin k → ZMod p) →
      ProbComp (((i : Fin m) → (condAddSchedule p m k).Received i) × (Fin m → ZMod p))
  | 0, _, _ => pure (fun _ => (), fun _ => 0)
  | k + 1, t, z => do
    let u ← ProbComp.sampleAdditiveShares m (z 0 * z 0)
    let w ← ProbComp.sampleAdditiveShares m (condPoly cHalf κ (z 0) * t 0)
    let rs ← condAddLoopDist p m cHalf κ k (t ∘ Fin.succ) (z ∘ Fin.succ)
    return (fun i => (fun _ _ => u i, (fun _ _ => w i, rs.1 i)), fun i => w i + rs.2 i)

/-- Extract party `i`'s accumulated product share purely from its received transcript along
`condAddSchedule p m k`. -/
private def condAddSumOfRecv {p m : ℕ} :
    (k : ℕ) → (i : Fin m) → (condAddSchedule p m k).Received i → ZMod p
  | 0, _, _ => 0
  | k + 1, i, (_, (rw, rtail)) => rw i rfl + condAddSumOfRecv k i rtail

private theorem outputAt_condAddLoopSteps {p m : ℕ} [NeZero m] (cHalf : ZMod p) (κ : TernaryKey) :
    ∀ (k : ℕ) (i : Fin m)
      (st : ((Fin k → ZMod p) × (Fin k → ZMod p)) × ZMod p)
      (r : (condAddSchedule p m k).Received i),
      (condAddLoopSteps p m cHalf κ k).outputAt i st r =
        st.2 + condAddSumOfRecv k i r
  | 0, _, _, _ => by simp [condAddLoopSteps, Steps.outputAt, condAddSumOfRecv]
  | k + 1, i, st, (ru, (rw, rtail)) => by
    simp only [condAddLoopSteps, Steps.outputAt, Steps.outputAt_mapState, condAddSumOfRecv]
    rw [outputAt_condAddLoopSteps cHalf κ k i _ rtail, add_assoc]

private theorem sum_condAddLoopDist {p m : ℕ} [NeZero p] [NeZero m]
    (cHalf : ZMod p) (κ : TernaryKey) :
    ∀ (k : ℕ) (t z : Fin k → ZMod p)
      (rs : ((i : Fin m) → (condAddSchedule p m k).Received i) × (Fin m → ZMod p)),
      rs ∈ (ProbComp.eval (condAddLoopDist p m cHalf κ k t z)).support →
      (∀ i : Fin m, rs.2 i = condAddSumOfRecv k i (rs.1 i)) ∧
      (∑ i : Fin m, rs.2 i = ∑ r : Fin k, condPoly cHalf κ (z r) * t r)
  | 0, _, _, rs, hrs => by
    simp only [condAddLoopDist, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hrs
    subst hrs
    simp [condAddSumOfRecv]
  | k + 1, t, z, rs, hrs => by
    supp_cases hrs [condAddLoopDist, bind_pure_comp] with
      ⟨u, _, w, hw, rs_tail, hrs_tail, rfl⟩
    obtain ⟨hrecv, htail⟩ := sum_condAddLoopDist cHalf κ k (t ∘ Fin.succ) (z ∘ Fin.succ)
      rs_tail hrs_tail
    constructor
    · intro i
      simp [condAddSumOfRecv, hrecv i]
    · rw [Fin.sum_univ_succ, Finset.sum_add_distrib, ProbComp.sum_sampleAdditiveShares _ hw, htail]
      rfl

private theorem evalWith_condAddLoopSteps {p m : ℕ} [NeZero p] [NeZero m]
    (cHalf : ZMod p) (κ : TernaryKey) :
    ∀ (k : ℕ) (st : Fin m → ((Fin k → ZMod p) × (Fin k → ZMod p)) × ZMod p),
      (condAddLoopSteps p m cHalf κ k).evalWith (sharedRingMulWorld p m) st =
        (ProbComp.eval (condAddLoopDist p m cHalf κ k
          (fun r => ∑ i : Fin m, (st i).1.1 r)
          (fun r => ∑ i : Fin m, (st i).1.2 r))).map Prod.fst
  | 0, st => by
    simp [condAddLoopSteps, condAddLoopDist]
  | k + 1, st => by
    simp only [condAddLoopSteps, condAddLoopDist, sharedRingMulWorld_eq_sampleAdditiveShares,
      Steps.evalWith_oracle, Steps.evalWith_mapState, Function.Embedding.refl_apply,
      Round.deliverOracle_apply, bind_pure_comp, ProbComp.eval_bind,
      ProbComp.eval_map, PMF.map_bind, PMF.map_comp]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun u hu => ?_
    have hu_sum : ∑ i : Fin m, u i =
        (∑ i : Fin m, (st i).1.2 0) * (∑ i : Fin m, (st i).1.2 0) :=
      ProbComp.sum_sampleAdditiveShares _ hu
    have hpoly : ∑ i : Fin m, condPolyShare cHalf κ i ((st i).1.2 0) (u i) =
        condPoly cHalf κ (∑ i : Fin m, (st i).1.2 0) :=
      sum_condPolyShare cHalf κ (fun i => (st i).1.2 0) u hu_sum
    rw [hpoly]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun w _ => ?_
    rw [evalWith_condAddLoopSteps cHalf κ k]
    simp only [PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun rs => funext fun i => ?_)
    have hdu : Round.deliverOracle (spec := sharedRingMulSpec p m) (op := ())
        (Function.Embedding.refl (Fin m)) u i = fun _ _ => u i :=
      Round.received_oracle_ext fun _ hs => by cases hs; rfl
    have hdw : Round.deliverOracle (spec := sharedRingMulSpec p m) (op := ())
        (Function.Embedding.refl (Fin m)) w i = fun _ _ => w i :=
      Round.received_oracle_ext fun _ hs => by cases hs; rfl
    simp [hdu, hdw]

private theorem evalWith_condAddHybridProtocol {p m k : ℕ} [NeZero p] [NeZero m]
    (cHalf : ZMod p) (κ : TernaryKey) (tz : Fin m → (Fin k → ZMod p) × (Fin k → ZMod p)) :
    (condAddHybridProtocol p m k cHalf κ).evalWith (sharedRingMulWorld p m) tz =
      (ProbComp.eval (condAddLoopDist p m cHalf κ k
        (fun r => ∑ i : Fin m, (tz i).1 r)
        (fun r => ∑ i : Fin m, (tz i).2 r))).map fun rs =>
        (fun i => (⟨tz i, (), rs.1 i⟩ :
            PartyView (fun _ => (Fin k → ZMod p) × (Fin k → ZMod p)) (fun _ => Unit)
              (condAddSchedule p m k) i),
         rs.2) := by
  rw [Protocol.evalWith_eq]
  have hpi : ProbComp.eval (OracleComp.pi (condAddHybridProtocol p m k cHalf κ).sampleCoins) =
      PMF.pure (fun _ => ()) := ProbComp.eval_pi_pure (fun _ => ())
  rw [hpi, PMF.pure_bind]
  simp only [condAddHybridProtocol, Steps.evalWith_mapState]
  rw [evalWith_condAddLoopSteps cHalf κ k, PMF.map_comp]
  refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun rs hrs => ?_
  obtain ⟨hrecv, _⟩ := sum_condAddLoopDist cHalf κ k _ _ rs hrs
  refine Prod.ext rfl (funext fun i => ?_)
  simp [Protocol.outputOfView, Steps.outputAt_mapState, outputAt_condAddLoopSteps, hrecv i]

/-- Output correctness of `condAddBeaverProtocol`: on every supported execution in
`beaverTripleWorld p m`, the parties' output shares sum to
`∑ r : Fin k, condPoly cHalf κ (∑ i, (tz i).2 r) * (∑ i, (tz i).1 r)`. -/
theorem sum_output_condAddBeaverProtocol {p m k : ℕ} [NeZero p] [NeZero m]
    (cHalf : ZMod p) (κ : TernaryKey) (tz : Fin m → (Fin k → ZMod p) × (Fin k → ZMod p)) :
    ∀ res ∈ ((condAddBeaverProtocol p m k cHalf κ).evalWith
      (beaverTripleWorld p m) tz).support,
      ∑ i : Fin m, res.2 i =
        ∑ r : Fin k, condPoly cHalf κ (∑ i : Fin m, (tz i).2 r) * (∑ i : Fin m, (tz i).1 r) := by
  intro res hres
  have hout : res.2 ∈
      (((condAddBeaverProtocol p m k cHalf κ).evalWith (beaverTripleWorld p m) tz).map
        Prod.snd).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨res, hres, rfl⟩
  rw [condAddBeaverProtocol, outputDist_compose_beaver, evalWith_condAddHybridProtocol,
    PMF.map_comp] at hout
  supp_cases hout with ⟨rs, hrs, heq⟩
  rw [← heq]
  exact (sum_condAddLoopDist cHalf κ k _ _ rs hrs).2

/-- Exact ternary-input correctness of `condAddBeaverProtocol` over odd `ZMod p` (`p > 1`):
when every coordinate `∑ i, (tz i).2 r` is ternary, the output shares sum to
`conditionedSum Finset.univ t z κ.toRing`. -/
theorem sum_output_condAddBeaverProtocol_ternary {p m k : ℕ} [Fact (1 < p)] [NeZero m]
    (hp : Odd p) (κ : TernaryKey) (tz : Fin m → (Fin k → ZMod p) × (Fin k → ZMod p))
    (hz : ∀ r : Fin k, IsTernary (∑ i : Fin m, (tz i).2 r)) :
    ∀ res ∈ ((condAddBeaverProtocol p m k (halfZMod p) κ).evalWith
      (beaverTripleWorld p m) tz).support,
      ∑ i : Fin m, res.2 i =
        conditionedSum Finset.univ (fun r => ∑ i : Fin m, (tz i).1 r)
          (fun r => ∑ i : Fin m, (tz i).2 r) κ.toRing := by
  intro res hres
  rw [sum_output_condAddBeaverProtocol (halfZMod p) κ tz res hres]
  exact sum_condPoly_mul_eq_conditionedSum (two_mul_halfZMod hp) Finset.univ _ _ κ (fun r _ => hz r)

/-- For any proper coalition `I ≠ Finset.univ`, the `I`-restricted received transcript of
`condAddLoopDist` is independent of `(t, z)`. -/
private theorem eval_condAddLoopDist_restrict {p m : ℕ} [NeZero p] [NeZero m]
    (cHalf : ZMod p) (κ : TernaryKey) {I : Finset (Fin m)} (hI : I ≠ Finset.univ) :
    ∀ (k : ℕ) (t₁ z₁ t₂ z₂ : Fin k → ZMod p),
      (ProbComp.eval (condAddLoopDist p m cHalf κ k t₁ z₁)).map (fun rs => I.restrict rs.1) =
        (ProbComp.eval (condAddLoopDist p m cHalf κ k t₂ z₂)).map (fun rs => I.restrict rs.1)
  | 0, _, _, _, _ => rfl
  | k + 1, t₁, z₁, t₂, z₂ => by
    have hfactor : ∀ (t z : Fin (k + 1) → ZMod p),
        (ProbComp.eval (condAddLoopDist p m cHalf κ (k + 1) t z)).map (fun rs => I.restrict rs.1) =
          (PMF.uniformOfFintype ((i : I) → ZMod p)).bind fun uI =>
            (PMF.uniformOfFintype ((i : I) → ZMod p)).bind fun wI =>
              ((ProbComp.eval (condAddLoopDist p m cHalf κ k (t ∘ Fin.succ) (z ∘ Fin.succ))).map
                (fun rs => I.restrict rs.1)).map fun rI_tail (i : I) =>
                  (fun _ _ => uI i, (fun _ _ => wI i, rI_tail i)) := by
      intro t z
      calc (ProbComp.eval (condAddLoopDist p m cHalf κ (k + 1) t z)).map
              (fun rs => I.restrict rs.1)
          = ((ProbComp.eval (ProbComp.sampleAdditiveShares m (z 0 * z 0))).map I.restrict).bind
              fun uI =>
                ((ProbComp.eval (ProbComp.sampleAdditiveShares m
                  (condPoly cHalf κ (z 0) * t 0))).map I.restrict).bind fun wI =>
                    ((ProbComp.eval
                      (condAddLoopDist p m cHalf κ k (t ∘ Fin.succ) (z ∘ Fin.succ))).map
                      (fun rs => I.restrict rs.1)).map fun rI_tail (i : I) =>
                        (fun _ _ => uI i, (fun _ _ => wI i, rI_tail i)) := by
            simp only [pmf_norm, condAddLoopDist, bind_pure_comp, Finset.restrict_def]
        _ = _ := by
            rw [ProbComp.eval_restrict_sampleAdditiveShares I hI,
              ProbComp.eval_restrict_sampleAdditiveShares I hI]
    rw [hfactor t₁ z₁, hfactor t₂ z₂,
      eval_condAddLoopDist_restrict cHalf κ hI k (t₁ ∘ Fin.succ) (z₁ ∘ Fin.succ)
        (t₂ ∘ Fin.succ) (z₂ ∘ Fin.succ)]

/-- **Lemma 1 (Vector conditioned additions — view independence, `main.tex:331-339`)**: for EVERY
modulus `p` (including `p = 2^q`), EVERY `m ≥ 1`, EVERY `k`, EVERY proper coalition
`I ≠ Finset.univ`, and ANY two share profiles `tz, tz'` agreeing on `I`, the coalition's marginal
view distribution in `condAddBeaverProtocol` is identical. -/
theorem viewDist_condAddBeaverProtocol_eq {p m k : ℕ} [NeZero p] [NeZero m]
    (cHalf : ZMod p) (κ : TernaryKey) {I : Finset (Fin m)} (hI : I ≠ Finset.univ)
    {tz tz' : Fin m → (Fin k → ZMod p) × (Fin k → ZMod p)} (htz : I.restrict tz = I.restrict tz') :
    ((condAddBeaverProtocol p m k cHalf κ).evalWith (beaverTripleWorld p m) tz).map
        (fun r => I.restrict r.1) =
      ((condAddBeaverProtocol p m k cHalf κ).evalWith (beaverTripleWorld p m) tz').map
        (fun r => I.restrict r.1) := by
  refine viewDist_compose_beaver_eq (condAddHybridProtocol p m k cHalf κ)
    (scheduleProperFor_condAddSchedule k hI) htz ?_
  have hfactor : ∀ (w : Fin m → (Fin k → ZMod p) × (Fin k → ZMod p)),
      ((condAddHybridProtocol p m k cHalf κ).evalWith (sharedRingMulWorld p m) w).map
          (fun r => I.restrict r.1) =
        ((ProbComp.eval (condAddLoopDist p m cHalf κ k
          (fun r => ∑ i : Fin m, (w i).1 r)
          (fun r => ∑ i : Fin m, (w i).2 r))).map (fun rs => I.restrict rs.1)).map
          fun rI (i : I) => (⟨w i.1, (), rI i⟩ :
            PartyView (fun _ => (Fin k → ZMod p) × (Fin k → ZMod p)) (fun _ => Unit)
              (condAddSchedule p m k) i.1) := by
    intro w
    rw [evalWith_condAddHybridProtocol, PMF.map_comp, PMF.map_comp]
    rfl
  rw [hfactor tz, hfactor tz',
    eval_condAddLoopDist_restrict cHalf κ hI k
      (fun r => ∑ i : Fin m, (tz i).1 r) (fun r => ∑ i : Fin m, (tz i).2 r)
      (fun r => ∑ i : Fin m, (tz' i).1 r) (fun r => ∑ i : Fin m, (tz' i).2 r)]
  refine congrArg (PMF.map · _) (funext fun rI => funext fun i => ?_)
  have hi : tz i.1 = tz' i.1 := congrFun htz i
  simp [hi]

/-- Ideal randomized conditioned-addition functionality: samples fresh uniform additive shares
summing to `∑ r : Fin k, condPoly cHalf κ (∑ i, (tz i).2 r) * (∑ i, (tz i).1 r)`. -/
@[expose] noncomputable def condAddFunctionality (p m k : ℕ) [NeZero p]
    (cHalf : ZMod p) (κ : TernaryKey) :
    Functionality m (fun _ => (Fin k → ZMod p) × (Fin k → ZMod p)) (fun _ => ZMod p) :=
  fun tz =>
    ProbComp.sampleAdditiveShares m
      (∑ r : Fin k, condPoly cHalf κ (∑ i : Fin m, (tz i).2 r) * (∑ i : Fin m, (tz i).1 r))

/-- Proper-coalition simulator for `condAddHybridProtocol p m (k + 1) cHalf κ` (for every modulus
`p`, including `p = 2^q`): samples uniform `uI` for the first squaring, simulates the `k`-term
tail on dummy zeros, and solves for the first product share as `outI i - tailSum i`. -/
noncomputable def condAddHybridSim (p m k : ℕ) [NeZero p]
    (cHalf : ZMod p) (κ : TernaryKey) (I : Finset (Fin m)) :
    CoalitionSimulator (condAddSchedule p m (k + 1))
      (fun _ => (Fin (k + 1) → ZMod p) × (Fin (k + 1) → ZMod p))
      (fun _ => Unit) (fun _ => ZMod p) I :=
  fun tzI outI => do
    let uI ← ProbComp.uniform ((i : I) → ZMod p)
    let rs_tail ← condAddLoopDist p m cHalf κ k 0 0
    return fun i =>
      ⟨tzI i, (),
        (fun _ _ => uI i,
         (fun _ _ => outI i - condAddSumOfRecv k i.1 (rs_tail.1 i.1), rs_tail.1 i.1))⟩

/-- Perfect semi-honest privacy of `condAddHybridProtocol p m (k + 1) cHalf κ` in
`sharedRingMulWorld p m` for EVERY modulus `p` (including `p = 2^q`) and EVERY `m ≥ 1`. -/
theorem perfectSemiHonestPrivateProper_condAddHybrid {p m k : ℕ} [NeZero p] [NeZero m]
    (cHalf : ZMod p) (κ : TernaryKey) :
    PerfectSemiHonestPrivateProper (condAddHybridProtocol p m (k + 1) cHalf κ)
      (sharedRingMulWorld p m) (condAddFunctionality p m (k + 1) cHalf κ)
      (condAddHybridSim p m k cHalf κ) := by
  classical
  intro I hI tz
  obtain ⟨j₀, _⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hI)
  let E : Finset (Fin m) := Finset.univ.erase j₀
  let t : Fin (k + 1) → ZMod p := fun r => ∑ i : Fin m, (tz i).1 r
  let z : Fin (k + 1) → ZMod p := fun r => ∑ i : Fin m, (tz i).2 r
  let headTerm : ZMod p := condPoly cHalf κ (z 0) * t 0
  let tailTerm : ZMod p := ∑ r : Fin k, condPoly cHalf κ (z r.succ) * t r.succ
  let totalTerm : ZMod p := ∑ r : Fin (k + 1), condPoly cHalf κ (z r) * t r
  have htotal : totalTerm = headTerm + tailTerm := Fin.sum_univ_succ _
  have hshift : ∀ s_tail : Fin m → ZMod p, ∑ i : Fin m, s_tail i = tailTerm →
      (ProbComp.eval (ProbComp.sampleAdditiveShares m headTerm)).map
          (fun w => (fun i : I => w i.1, fun i : Fin m => w i + s_tail i)) =
        (ProbComp.eval (ProbComp.sampleAdditiveShares m totalTerm)).map
          (fun out => (fun i : I => out i.1 - s_tail i.1, out)) := by
    intro s_tail hs_tail
    simp only [ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase j₀, PMF.map_comp]
    let e : ((q : E) → ZMod p) ≃ ((q : E) → ZMod p) := Equiv.addRight (E.restrict s_tail)
    conv_rhs => rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun wE => ?_)
    let w := ProbComp.completeSharesErase j₀ headTerm wE
    let out : Fin m → ZMod p := fun i => w i + s_tail i
    have hw_sum : ∑ i : Fin m, w i = headTerm :=
      ProbComp.sum_completeSharesErase j₀ headTerm wE
    have hout_sum : ∑ i : Fin m, out i = totalTerm := by
      rw [htotal, ← hw_sum, ← hs_tail, ← Finset.sum_add_distrib]
    have houtE : e wE = E.restrict out := by
      ext ⟨q, hq⟩
      have hne : q ≠ j₀ := (Finset.mem_erase.mp hq).1
      simp [e, out, w, Finset.restrict, ProbComp.completeSharesErase, hne]
    have hout_eq : ProbComp.completeSharesErase j₀ totalTerm (e wE) = out := by
      rw [houtE]
      exact ProbComp.completeSharesErase_restrict_erase j₀ hout_sum
    change (fun i : I => w i.1, out) =
      (fun i : I => ProbComp.completeSharesErase j₀ totalTerm (e wE) i.1 - s_tail i.1,
       ProbComp.completeSharesErase j₀ totalTerm (e wE))
    rw [hout_eq]
    refine Prod.ext (funext fun i => ?_) rfl
    simp [out]
  rw [Protocol.realJoint, evalWith_condAddHybridProtocol, PMF.map_comp]
  simp only [pmf_norm, idealJoint, condAddFunctionality, condAddHybridSim, condAddLoopDist,
    bind_pure_comp]
  have hrhs :
      ((ProbComp.eval (ProbComp.sampleAdditiveShares m (z 0 * z 0))).bind fun u =>
        (ProbComp.eval (ProbComp.sampleAdditiveShares m headTerm)).bind fun w =>
          (ProbComp.eval (condAddLoopDist p m cHalf κ k (t ∘ Fin.succ) (z ∘ Fin.succ))).map
            fun rs =>
              (fun i : I =>
                (⟨tz i.1, (), (fun _ _ => u i.1, (fun _ _ => w i.1, rs.1 i.1))⟩ :
                  PartyView (fun _ => (Fin (k + 1) → ZMod p) × (Fin (k + 1) → ZMod p))
                    (fun _ => Unit) (condAddSchedule p m (k + 1)) i.1),
               fun i : Fin m => w i + rs.2 i)) =
      (ProbComp.eval (ProbComp.sampleAdditiveShares m totalTerm)).bind fun out =>
        (PMF.uniformOfFintype ((i : I) → ZMod p)).bind fun uI =>
          ((ProbComp.eval (condAddLoopDist p m cHalf κ k (t ∘ Fin.succ) (z ∘ Fin.succ))).map
            (fun rs => I.restrict rs.1)).map fun rI_tail =>
              (fun i : I =>
                (⟨tz i.1, (),
                  (fun _ _ => uI i,
                   (fun _ _ => out i.1 - condAddSumOfRecv k i.1 (rI_tail i), rI_tail i))⟩ :
                  PartyView (fun _ => (Fin (k + 1) → ZMod p) × (Fin (k + 1) → ZMod p))
                    (fun _ => Unit) (condAddSchedule p m (k + 1)) i.1),
               out) := by
    calc _
        = (ProbComp.eval (ProbComp.sampleAdditiveShares m (z 0 * z 0))).bind fun u =>
            (ProbComp.eval (condAddLoopDist p m cHalf κ k (t ∘ Fin.succ) (z ∘ Fin.succ))).bind
              fun rs =>
                ((ProbComp.eval (ProbComp.sampleAdditiveShares m headTerm)).map
                  (fun w => (fun i : I => w i.1, fun i : Fin m => w i + rs.2 i))).map
                  fun wout =>
                    (fun i : I =>
                      (⟨tz i.1, (), (fun _ _ => u i.1, (fun _ _ => wout.1 i, rs.1 i.1))⟩ :
                        PartyView (fun _ => (Fin (k + 1) → ZMod p) × (Fin (k + 1) → ZMod p))
                          (fun _ => Unit) (condAddSchedule p m (k + 1)) i.1),
                     wout.2) := by
          refine congrArg (PMF.bind _) (funext fun u => ?_)
          simp only [pmf_norm]
          pmf_swap
      _ = (ProbComp.eval (ProbComp.sampleAdditiveShares m (z 0 * z 0))).bind fun u =>
            (ProbComp.eval (condAddLoopDist p m cHalf κ k (t ∘ Fin.succ) (z ∘ Fin.succ))).bind
              fun rs =>
                (ProbComp.eval (ProbComp.sampleAdditiveShares m totalTerm)).map fun out =>
                  (fun i : I =>
                    (⟨tz i.1, (),
                      (fun _ _ => u i.1,
                       (fun _ _ => out i.1 - condAddSumOfRecv k i.1 (rs.1 i.1), rs.1 i.1))⟩ :
                      PartyView (fun _ => (Fin (k + 1) → ZMod p) × (Fin (k + 1) → ZMod p))
                        (fun _ => Unit) (condAddSchedule p m (k + 1)) i.1),
                   out) := by
          refine congrArg (PMF.bind _) (funext fun u => ?_)
          refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rs hrs => ?_
          obtain ⟨hrecv, hsum⟩ := sum_condAddLoopDist cHalf κ k _ _ rs hrs
          rw [hshift rs.2 hsum, PMF.map_comp]
          refine congrArg (PMF.map · _) (funext fun out => ?_)
          refine Prod.ext (funext fun i => ?_) rfl
          simp [hrecv i.1]
      _ = (ProbComp.eval (ProbComp.sampleAdditiveShares m totalTerm)).bind fun out =>
            ((ProbComp.eval (ProbComp.sampleAdditiveShares m (z 0 * z 0))).map I.restrict).bind
              fun uI =>
                ((ProbComp.eval (condAddLoopDist p m cHalf κ k (t ∘ Fin.succ) (z ∘ Fin.succ))).map
                  (fun rs => I.restrict rs.1)).map fun rI_tail =>
                    (fun i : I =>
                      (⟨tz i.1, (),
                        (fun _ _ => uI i,
                         (fun _ _ => out i.1 - condAddSumOfRecv k i.1 (rI_tail i), rI_tail i))⟩ :
                        PartyView (fun _ => (Fin (k + 1) → ZMod p) × (Fin (k + 1) → ZMod p))
                          (fun _ => Unit) (condAddSchedule p m (k + 1)) i.1),
                     out) := by
          simp only [pmf_norm, Finset.restrict_def]
          have hswap1 :
              (ProbComp.eval (ProbComp.sampleAdditiveShares m (z 0 * z 0))).bind (fun u =>
                (ProbComp.eval (condAddLoopDist p m cHalf κ k
                  (fun x => t x.succ) (fun x => z x.succ))).bind fun rs =>
                    (ProbComp.eval (ProbComp.sampleAdditiveShares m totalTerm)).map fun out =>
                      (fun i : I =>
                        (⟨tz i.1, (),
                          (fun _ _ => u i.1,
                           (fun _ _ => out i.1 - condAddSumOfRecv k i.1 (rs.1 i.1), rs.1 i.1))⟩ :
                          PartyView (fun _ => (Fin (k + 1) → ZMod p) × (Fin (k + 1) → ZMod p))
                            (fun _ => Unit) (condAddSchedule p m (k + 1)) i.1),
                       out)) =
              (ProbComp.eval (ProbComp.sampleAdditiveShares m (z 0 * z 0))).bind (fun u =>
                (ProbComp.eval (ProbComp.sampleAdditiveShares m totalTerm)).bind fun out =>
                  (ProbComp.eval (condAddLoopDist p m cHalf κ k
                    (fun x => t x.succ) (fun x => z x.succ))).map fun rs =>
                      (fun i : I =>
                        (⟨tz i.1, (),
                          (fun _ _ => u i.1,
                           (fun _ _ => out i.1 - condAddSumOfRecv k i.1 (rs.1 i.1), rs.1 i.1))⟩ :
                          PartyView (fun _ => (Fin (k + 1) → ZMod p) × (Fin (k + 1) → ZMod p))
                            (fun _ => Unit) (condAddSchedule p m (k + 1)) i.1),
                       out)) := by
            refine congrArg (PMF.bind _) (funext fun u => ?_)
            pmf_swap
          rw [hswap1, PMF.bind_comm]
      _ = _ := by
          rw [ProbComp.eval_restrict_sampleAdditiveShares I hI]
  rw [eval_condAddLoopDist_restrict cHalf κ hI k (t ∘ Fin.succ) (z ∘ Fin.succ) 0 0] at hrhs
  simpa only [pmf_norm, ProbComp.eval_uniform, Finset.restrict_def, Prod.map_apply,
    id_eq] using hrhs.symm

/-- **Lemma 1 (Simulation-based passive security of conditioned additions, `main.tex:331-339`)**:
for EVERY modulus `p` (including `p = 2^q`), EVERY `m ≥ 1`, and EVERY nonzero vector length
`k + 1`, `condAddBeaverProtocol p m (k + 1) cHalf κ` achieves `PerfectSemiHonestPrivateProper`
in `beaverTripleWorld p m` for `condAddFunctionality`. -/
theorem perfectSemiHonestPrivateProper_condAddBeaver {p m k : ℕ} [NeZero p] [NeZero m]
    (cHalf : ZMod p) (κ : TernaryKey) :
    PerfectSemiHonestPrivateProper
      (condAddBeaverProtocol p m (k + 1) cHalf κ) (beaverTripleWorld p m)
      (condAddFunctionality p m (k + 1) cHalf κ)
      (fun I => composeSim (condAddHybridProtocol p m (k + 1) cHalf κ)
        (condAddHybridSim p m k cHalf κ I) (beaverMulSubSim p m)) :=
  perfectSemiHonestPrivateProper_compose_beaver
    (perfectSemiHonestPrivateProper_condAddHybrid cHalf κ)
    (fun _ hI => scheduleProperFor_condAddSchedule (k + 1) hI)

end Papers.arxiv_2305_14727
