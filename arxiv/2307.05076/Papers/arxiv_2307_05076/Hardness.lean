module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hyland, Julian Gutierrez, Michael
   Wooldridge, "Incentive Engineering for Concurrent Games", arXiv:2307.05076,
   https://arxiv.org/abs/2307.05076, DOI: https://doi.org/10.4204/EPTCS.379.28. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05076.ATMToSynthPolyTime
public import Papers.arxiv_2307_05076.EncodedGames
public import Papers.arxiv_2307_05076.HardnessBackwardBase
public import Papers.arxiv_2307_05076.HardnessForward
import Mathlib.Tactic.Ring

/-!
# Backward Soundness and `2EXPTIME`-Hardness of Concurrent Game Synthesis & Equilibrium Problems

Completes the backward direction of the `AEXPSPACE → TwoPlayerSynth` reduction using the
post-mortem audit spoiler family from `HardnessBackwardBase`, establishes exact equivalence
`atm.Accepts w ↔ (atmToTwoPlayerGame ... w).SystemWins`, and deduces `2EXPTIME`-hardness for:

* 2-player finite-state LTL synthesis (`TwoPlayerSynthProblem`),
* Cost-free Nash equilibrium existence (`NEExistenceProblem`, Theorem 1 lower bound,
  `main.tex:343-346`),
* `E-Nash`, `E-Nash Implementation`, and static `E-Nash Implementation`
  (`ENashProblem`, `ENashImplProblem`, `StaticENashImplProblem`, Theorem 2 lower bound,
  `main.tex:398-406`),
* `A-Nash Implementation` (`ANashImplProblem`, `main.tex:506`).

## Main results

* `Papers.arxiv_2307_05076.accepts_of_atmToTwoPlayerGame_systemWins`: backward soundness.
* `Papers.arxiv_2307_05076.atmToTwoPlayerGame_systemWins_iff`: exact equivalence.
* `Papers.arxiv_2307_05076.twoPlayerSynth_twoExpHard`: `2EXPTIME`-hardness of LTL synthesis.
* `Papers.arxiv_2307_05076.neExistence_twoExpHard`: `2EXPTIME`-hardness of `NE(𝒢⁰) ≠ ∅`.
* `Papers.arxiv_2307_05076.eNash_twoExpHard`, `eNashImpl_twoExpHard`,
  `staticENashImpl_twoExpHard`, `aNashImpl_twoExpHard`: `2EXPTIME`-hardness of `E-Nash` and
  `A-Nash` implementation.
-/

namespace Papers.arxiv_2307_05076

open Cslib.Complexity Turing Turing.MultiTapeTM

public section

section Backward

variable {k : ℕ} {Q : Type} [Fintype Q]

/-- **Backward soundness**: if System wins `atmToTwoPlayerGame` on a space- and time-bounded
alternating Turing machine `atm`, then `atm.Accepts w`. -/
theorem accepts_of_atmToTwoPlayerGame_systemWins
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ S T : ℕ) (w : List Bool)
    (hwin : S + 1 < 2 ^ (atmAddrBits deg c₁ c₂ w.length - 1))
    (hS : atm.toPTM.toNTM.RunsInSpace w S)
    (hT : atm.toPTM.toNTM.RunsInTime w T)
    (hsys : (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).SystemWins) :
    atm.Accepts w := by
  by_contra hnotAcc
  have hnotAccT : ¬ atm.AcceptsWithin T (atm.toPTM.toNTM.initCfg w) := fun h =>
    hnotAcc ((MultiTapeATM.accepts_iff_acceptsWithin hT).mpr h)
  rw [TwoPlayerGame.systemWins_iff] at hsys
  obtain ⟨σ₀, hσ₀⟩ := hsys
  let G := atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w
  let m := atmAddrBits deg c₁ c₂ w.length
  have hm4 : 4 ≤ m := atmAddrBits_ge_four deg c₁ c₂ w.length
  let ρ : Fin (2 ^ m) → Run G.toArenaStructure := fun a =>
    runOf G.toArenaStructure (G.mkProfile σ₀ (envStrategy atm eCore eAct1 deg c₁ c₂ T w a))
  let em : Fin (2 ^ m) → ℕ → EnvMem k Q w.length m T := fun a =>
    envMemRun atm eCore eAct1 deg c₁ c₂ T w (ρ a)
  have hsat : ∀ a : Fin (2 ^ m),
      LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a)) 0 (atmWinFormula k m) := fun a =>
    (atmRun_satisfies_iff atm eCore eAct1 deg c₁ c₂ w (ρ a)).mp (hσ₀ _)
  have hsatF : ∀ a, LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a)) 0
      (LTL.eventually (.var propAccepted)) := fun a => by
    have h := hsat a; rw [atmWinFormula_eq] at h; exact (LTL.sat_and ..).mp h |>.1
  have hsatInc : ∀ a, LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a)) 0
      (ltlIncCounter m) := fun a => by
    have h := hsat a; rw [atmWinFormula_eq] at h
    exact ((LTL.sat_and ..).mp ((LTL.sat_and ..).mp h).2).1
  have hsatMem : ∀ a, LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a)) 0
      (ltlMemConsistent k m) := fun a => by
    have h := hsat a; rw [atmWinFormula_eq] at h
    exact ((LTL.sat_and ..).mp ((LTL.sat_and ..).mp h).2).2
  set a0 : Fin (2 ^ m) := ⟨0, Nat.two_pow_pos m⟩
  obtain ⟨τ_audit, haud0, haudBit0, hbefore0⟩ :=
    exists_first_audit atm eCore eAct1 deg c₁ c₂ T w (ρ a0) (hsatF a0)
  -- Phase-1 synchronization of all `ρ a` with `ρ a0` up to `τ_audit`.
  have hsyncAll : ∀ a : Fin (2 ^ m),
      (∀ u ≤ τ_audit, (ρ a).states u = (ρ a0).states u ∧ em a u = em a0 u) ∧
      (∀ u < τ_audit, (ρ a).actions u = (ρ a0).actions u) := by
    intro a
    have hs := env_sync atm eCore eAct1 deg c₁ c₂ T w σ₀ a0 a τ_audit
      (fun u hu => (hbefore0 u hu).2.2)
    exact ⟨fun u hu => ⟨(hs.1 u hu).1.symm, (hs.1 u hu).2.1.symm⟩, fun u hu => (hs.2 u hu).symm⟩
  have hact1 : ∀ (a : Fin (2 ^ m)) (u : ℕ),
      decodeEnvAct atm eCore eAct1 deg c₁ c₂ w ((ρ a).actions u) = envAct atm w a (em a u) :=
    fun a u => envStrategy_decodeEnvAct atm eCore eAct1 deg c₁ c₂ T w σ₀ a u
  -- In `ρ a`, for every `u ≤ τ_audit` and `j < m`, `F (audit_bit j) ↔ a.val.testBit j`.
  have haudBit_iff : ∀ (a : Fin (2 ^ m)) {u j : ℕ}, u ≤ τ_audit → j < m →
      (LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a)) u
        (LTL.eventually (.var (propAuditBit k j))) ↔ a.val.testBit j = true) := by
    intro a u j hu hj
    have hstA : (ρ a).states τ_audit = atmStateOf atm eCore eAct1 deg c₁ c₂ w (.audit false)
        (em a0 τ_audit).2.1 ⟨0, by omega⟩ := by
      rw [(hsyncAll a).1 τ_audit le_rfl |>.1,
        envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w (ρ a0) τ_audit]
      change atmStateOf atm eCore eAct1 deg c₁ c₂ w
        (em a0 τ_audit).1 (em a0 τ_audit).2.1 (em a0 τ_audit).2.2.1 = _
      rw [haud0]
      congr 1
      exact Fin.ext haudBit0
    have hbefA : ∀ v < τ_audit, ∀ j' < m,
        ¬ LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a)) v (.var (propAuditBit k j')) := by
      intro v hv j' hj'
      have htr := envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w (ρ a) v
      rw [atmTrace_sat_auditBit_iff atm eCore eAct1 deg c₁ c₂ w (ρ a) htr hj']
      rintro ⟨hc, -⟩
      change (em a v).1 = .audit true at hc
      rw [(hsyncAll a).1 v (Nat.le_of_lt hv) |>.2] at hc
      exact (hbefore0 v hv).2.2 true hc
    rw [atmTrace_sat_auditBit_eventually_iff atm eCore eAct1 deg c₁ c₂ w (ρ a)
      hstA hbefA hu hj]
    obtain ⟨hphaseA, -⟩ := atmRun_audit_phase atm eCore eAct1 deg c₁ c₂ w (ρ a) τ_audit
      (em a0 τ_audit).2.1 hstA
    have htrJ := envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w (ρ a) (τ_audit + j)
    rw [hphaseA j (Nat.le_of_lt hj)] at htrJ
    obtain ⟨hcJ, -, hbJ⟩ := atmStateOf_injective atm eCore eAct1 deg c₁ c₂ w htrJ
    rw [hact1 a (τ_audit + j)]
    have hpair : em a (τ_audit + j) =
        ((em a (τ_audit + j)).1, (em a (τ_audit + j)).2.1, (em a (τ_audit + j)).2.2.1,
         (em a (τ_audit + j)).2.2.2.1, (em a (τ_audit + j)).2.2.2.2) := rfl
    rw [hpair]
    change envAct atm w a ((envMemRun atm eCore eAct1 deg c₁ c₂ T w (ρ a) (τ_audit + j)).1,
      _, (envMemRun atm eCore eAct1 deg c₁ c₂ T w (ρ a) (τ_audit + j)).2.2.1, _, _) = true ↔ _
    rw [← hcJ, ← hbJ, envAct_audit]
  have htrace_eq : ∀ (a : Fin (2 ^ m)) {u : ℕ}, u ≤ τ_audit →
      atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a) u =
        atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a0) u := by
    intro a u hu
    simp only [atmTrace_apply, Run.trace_apply, (hsyncAll a).1 u hu |>.1]
  -- Main invariant at the start of configuration block `t`.
  let Inv (t : ℕ) : Prop :=
    ∃ (coins : List Bool) (fc : FinCfg k Q w.length m) (q : Q),
      t ≤ T ∧ coins.length = t ∧
      t * atmBlockLen m < τ_audit ∧
      fc.Matches (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)) ∧
      fc.state = some q ∧
      ¬ atm.AcceptsWithin (T - t) (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)) ∧
      em a0 (t * atmBlockLen m) =
        (.chooseHeads q fc.out (decide (t = 0)), fc.inputPos, ⟨0, by omega⟩,
         fc, ⟨T - t, by omega⟩) ∧
      (∀ (a : Fin (2 ^ m)),
        let τe := t * atmBlockLen m + 2 + a.val * (m + 2) + m + 1
        τe < τ_audit →
        ∀ r,
          (LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a0)) τe
            (.var (propSymIs r (fc.tape r a)))) ∧
          (LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a0)) τe (.var (propHeadAt r)) ↔
            fc.head r = a))
  -- Prove `Inv t` for all `t : ℕ` by induction.
  have hInv : ∀ t : ℕ, Inv t := by
    intro t
    induction t with
    | zero =>
      have h0lt : 0 < τ_audit := by
        by_contra h0
        have heq : τ_audit = 0 := by omega
        rw [heq] at haud0
        exact absurd haud0 (fun h => by cases h)
      let fc0 := FinCfg.init (k := k) atm.toPTM.toNTM.q₀ w.length m hm4
      have hstart0 : em a0 (0 * atmBlockLen m) =
          (.chooseHeads atm.toPTM.toNTM.q₀ fc0.out (decide (0 = 0)), fc0.inputPos, ⟨0, by omega⟩,
           fc0, ⟨T - 0, by omega⟩) := by
        rw [Nat.zero_mul]; rfl
      obtain ⟨-, ⟨symA, headA, seenA, hcells0⟩, -⟩ :=
        backward_block_structure atm eCore eAct1 deg c₁ c₂ T w (ρ a0)
          haud0 hbefore0 (hsatInc a0) (by simpa using h0lt) hstart0
      refine ⟨[], fc0, atm.toPTM.toNTM.q₀, Nat.zero_le T, rfl, by simpa using h0lt,
        FinCfg.init_matches atm w hm4, rfl, by simpa using hnotAccT, hstart0, ?_⟩
      intro a _ _ r
      obtain ⟨-, -, hemE, hokI, -⟩ := hcells0 a.val a.isLt
      have htrE := envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w (ρ a0)
        (0 * atmBlockLen m + 2 + a.val * (m + 2) + m + 1)
      rw [hemE] at htrE
      have ⟨hsym0, hhead0⟩ := hokI rfl r
      rw [atmTrace_sat_emit_symIs atm eCore eAct1 deg c₁ c₂ w (ρ a0) htrE r (fc0.tape r a),
        atmTrace_sat_emit_headAt atm eCore eAct1 deg c₁ c₂ w (ρ a0) htrE r, hsym0, hhead0]
      refine ⟨rfl, ?_⟩
      simp only [fc0, FinCfg.init_head, decide_eq_true_eq, Fin.ext_iff]
      exact eq_comm
    | succ t ih =>
      obtain ⟨coins, fc, q, htLe, hlen, hτlt, hmatch, hfcq, hnotAccRem, hstartT, hcellOk⟩ := ih
      have htLt : t < T := by
        by_contra hge
        have htEq : t = T := by omega
        have hnone := MultiTapeATM.state_stepCoins_eq_none hT (hlen.trans htEq)
        have hsome := hmatch.1.symm.trans hfcq
        rw [hnone] at hsome
        cases hsome
      set τ := t * atmBlockLen m
      obtain ⟨⟨hτ1lt, hst1⟩, ⟨symA, headA, seenA, hcells⟩, hblockEnd⟩ :=
        backward_block_structure atm eCore eAct1 deg c₁ c₂ T w (ρ a0)
          haud0 hbefore0 (hsatInc a0) hτlt hstartT
      set hs : Fin k → Option Bool := fun r =>
        ((decodeSysAct atm eCore eAct1 deg c₁ c₂ w ((ρ a0).actions τ)).2 r).1
      -- Show `hs r = fc.tape r (fc.head r)` via `hcellOk` at cell `fc.head r` + `okHeads`.
      have hhsEq : hs = fun r => fc.tape r (fc.head r) := by
        funext r
        set hr := fc.head r
        obtain ⟨hltE, -, hemE, -, hokH⟩ := hcells hr.val hr.isLt
        have htrE := envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w (ρ a0)
          (τ + 2 + hr.val * (m + 2) + m + 1)
        rw [hemE] at htrE
        have ⟨hsymH, hheadH⟩ := hcellOk hr hltE r
        rw [atmTrace_sat_emit_symIs atm eCore eAct1 deg c₁ c₂ w (ρ a0) htrE r _] at hsymH
        rw [atmTrace_sat_emit_headAt atm eCore eAct1 deg c₁ c₂ w (ρ a0) htrE r] at hheadH
        have hcurT : headA hr r = true := hheadH.mpr rfl
        have hsymEq : symA hr r = hs r := hokH r hcurT
        rw [← hsymEq, hsymH]
      set inSym : Option Bool :=
        if fc.inputPos.val = 0 then none
        else if fc.inputPos.val = w.length + 1 then none
        else some (w.getD (fc.inputPos.val - 1) false)
      set b : Bool :=
        if atm.universal q then decodeEnvAct atm eCore eAct1 deg c₁ c₂ w ((ρ a0).actions (τ + 1))
        else (decodeSysAct atm eCore eAct1 deg c₁ c₂ w ((ρ a0).actions (τ + 1))).1
      set act := atm.action q inSym hs b
      have hactEq : act = atm.action q inSym (fun r => fc.tape r (fc.head r)) b := by
        dsimp only [act]; rw [hhsEq]
      set fc' := fc.step atm w b
      have hcnext : atm.toPTM.stepCoins (coins ++ [b]) (atm.toPTM.toNTM.initCfg w) =
          atm.next b (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)) := by
        rw [MultiTapePTM.stepCoins_append, MultiTapePTM.stepCoins_cons,
          MultiTapePTM.stepCoins_nil]; rfl
      have hmatch' : fc'.Matches
          (atm.toPTM.stepCoins (coins ++ [b]) (atm.toPTM.toNTM.initCfg w)) := by
        rw [hcnext]; exact FinCfg.step_matches atm hm4 hwin hS coins hmatch b
      have hnotAccNext : ¬ atm.AcceptsWithin (T - (t + 1))
          (atm.toPTM.stepCoins (coins ++ [b]) (atm.toPTM.toNTM.initCfg w)) := by
        rw [hcnext]
        have hsub : T - t = (T - (t + 1)) + 1 := by omega
        rw [hsub] at hnotAccRem
        have hcq : (atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg w)).state = some q :=
          hmatch.1.symm.trans hfcq
        cases hu : atm.universal q
        · rw [atm.acceptsWithin_succ_of_existential hcq hu] at hnotAccRem
          exact fun h => hnotAccRem ⟨b, h⟩
        · rw [atm.acceptsWithin_succ_of_universal hcq hu] at hnotAccRem
          have hbEq : b = pickSpoilerMove atm w (T - (t + 1)) fc := by
            dsimp only [b]
            simp only [hu, ↓reduceIte]
            rw [hact1 a0 (τ + 1)]
            change envAct atm w a0 (envMemRun atm eCore eAct1 deg c₁ c₂ T w (ρ a0) (τ + 1)) = _
            rw [hst1, envAct_chooseMove]
            simp only [hu, ↓reduceIte]
            have hremSub : (⟨T - t, by omega⟩ : Fin (T + 1)).val - 1 = T - (t + 1) := by
              dsimp only; omega
            rw [hremSub]
          rw [hbEq]
          have hnotFc : ¬ ∀ b' : Bool,
              atm.AcceptsWithin (T - (t + 1)) (atm.next b' fc.toCfg) := by
            intro hall
            apply hnotAccRem
            intro b'
            exact (FinCfg.toCfg_next_acceptsWithin_iff atm hm4 hwin hS coins
              (rem := T - (t + 1)) hmatch b').mp (hall b')
          have hsp := not_acceptsWithin_next_pickSpoilerMove atm w (T - (t + 1)) fc hnotFc
          intro hacc
          exact hsp ((FinCfg.toCfg_next_acceptsWithin_iff atm hm4 hwin hS coins
            (rem := T - (t + 1)) hmatch (pickSpoilerMove atm w (T - (t + 1)) fc)).mpr hacc)
      have hfc'State : fc'.state = act.state := by
        rw [hactEq]; exact FinCfg.step_state_of_some atm w fc b hfcq
      have hfc'Out : fc'.out = fc.out.push act.output := by
        rw [hactEq]; exact FinCfg.step_out_of_some atm w fc b hfcq
      have hfc'Ipos : fc'.inputPos = moveInputPos fc.inputPos act.inputTape := by
        rw [hactEq]; exact FinCfg.step_inputPos_of_some atm w fc b hfcq
      -- Fold `act` inside `hblockEnd` before splitting on `act.state`.
      change (match act.state with
        | some qnext =>
          τ + atmBlockLen m < τ_audit ∧
          em a0 (τ + atmBlockLen m) =
            (.chooseHeads qnext (fc.out.push act.output) false,
             moveInputPos fc.inputPos act.inputTape, ⟨0, by omega⟩,
             fc', ⟨(⟨T - t, by omega⟩ : Fin (T + 1)).val - 1, by omega⟩)
        | none => fc.out.push act.output = .oneTrue) at hblockEnd
      rcases hq' : act.state with _ | qnext
      · rw [hq'] at hblockEnd
        have hc'None : (atm.toPTM.stepCoins (coins ++ [b])
            (atm.toPTM.toNTM.initCfg w)).state = none := hmatch'.1.symm.trans (hfc'State.trans hq')
        have hc'Out : (atm.toPTM.stepCoins (coins ++ [b])
            (atm.toPTM.toNTM.initCfg w)).output = [true] := by
          rw [← OutTrack.ofList_eq_oneTrue_iff, ← hmatch'.2.2.1, hfc'Out]
          exact hblockEnd
        exact absurd ((atm.acceptsWithin_of_halted hc'None).mpr hc'Out) hnotAccNext
      · rw [hq'] at hblockEnd
        have htauNext : τ + atmBlockLen m = (t + 1) * atmBlockLen m := by dsimp only [τ]; ring
        rw [htauNext] at hblockEnd
        obtain ⟨hτ1Lt, hstartNext⟩ := hblockEnd
        have hnot0 : decide (t + 1 = 0) = false := decide_eq_false (by omega)
        have hremEq : (⟨(⟨T - t, by omega⟩ : Fin (T + 1)).val - 1, by omega⟩ : Fin (T + 1)) =
            ⟨T - (t + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [← hfc'Out, ← hfc'Ipos, ← hnot0, hremEq] at hstartNext
        obtain ⟨⟨-, hst1Next⟩, ⟨symA1, headA1, seenA1, hcells1⟩, -⟩ :=
          backward_block_structure atm eCore eAct1 deg c₁ c₂ T w (ρ a0)
            haud0 hbefore0 (hsatInc a0) hτ1Lt hstartNext
        refine ⟨coins ++ [b], fc', qnext, by omega, by simp [hlen], hτ1Lt, hmatch',
          hfc'State.trans hq', hnotAccNext, hstartNext, ?_⟩
        intro a _ hτe1Lt r
        have hcellStart_and_atTarget_t : ∀ (a' : Fin (2 ^ m)),
            let τ0' := τ + 2 + a'.val * (m + 2)
            LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a)) τ0' (.var propCellStart) ∧
            (LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a)) τ0' (ltlAtTarget k m) ↔
              a' = a) := by
          intro a'
          set τ0' := τ + 2 + a'.val * (m + 2)
          obtain ⟨hltE', hbj', -, -, -⟩ := hcells a'.val a'.isLt
          have hltE'' : τ0' + m + 1 < τ_audit := hltE'
          have htr0 : (ρ a).states τ0' = atmStateOf atm eCore eAct1 deg c₁ c₂ w
              (em a0 τ0').1 (em a0 τ0').2.1 (em a0 τ0').2.2.1 := by
            rw [(hsyncAll a).1 τ0' (by omega) |>.1,
              envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w (ρ a0) τ0']
          obtain ⟨sp, pp, h0'⟩ := hbj' 0 (Nat.zero_le m)
          have h0'' : em a0 τ0' = _ := h0'
          rw [h0''] at htr0
          refine ⟨(atmTrace_sat_cellStart_iff atm eCore eAct1 deg c₁ c₂ w (ρ a) htr0).mpr
            ⟨trivial, rfl⟩, ?_⟩
          rw [ltlAtTarget_eq]
          rw [LTL.sat_bigAnd_iff]
          constructor
          · intro hall
            apply Fin.ext
            rw [← bitsToNat_testBit_of_lt a'.isLt, ← bitsToNat_testBit_of_lt a.isLt,
              bitsToNat_eq_iff]
            intro j hj
            have hφ := hall _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
            obtain ⟨spj, ppj, hj'⟩ := hbj' (j + 1) (by omega)
            have hj'' : em a0 (τ0' + (j + 1)) = _ := hj'
            have htrJ : (ρ a).states (τ0' + (j + 1)) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
                (em a0 (τ0' + (j + 1))).1 (em a0 (τ0' + (j + 1))).2.1
                (em a0 (τ0' + (j + 1))).2.2.1 := by
              rw [(hsyncAll a).1 (τ0' + (j + 1)) (by omega) |>.1,
                envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w (ρ a0) (τ0' + (j + 1))]
            rw [hj''] at htrJ
            rw [LTL.sat_iff, LTL.sat_nextPow_iff,
              atmTrace_sat_addrBit_cellBit atm eCore eAct1 deg c₁ c₂ w (ρ a) htrJ
                (Nat.succ_pos j) (Nat.succ_le_of_lt hj),
              haudBit_iff a (by omega) hj] at hφ
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel] at hφ
            cases h1 : a'.val.testBit j <;> cases h2 : a.val.testBit j <;> simp [h1, h2] at hφ ⊢
          · intro haEq φ hφ
            rw [List.mem_map] at hφ
            obtain ⟨j, hjMem, rfl⟩ := hφ
            have hj : j < m := List.mem_range.mp hjMem
            obtain ⟨spj, ppj, hj'⟩ := hbj' (j + 1) (by omega)
            have hj'' : em a0 (τ0' + (j + 1)) = _ := hj'
            have htrJ : (ρ a).states (τ0' + (j + 1)) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
                (em a0 (τ0' + (j + 1))).1 (em a0 (τ0' + (j + 1))).2.1
                (em a0 (τ0' + (j + 1))).2.2.1 := by
              rw [(hsyncAll a).1 (τ0' + (j + 1)) (by omega) |>.1,
                envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w (ρ a0) (τ0' + (j + 1))]
            rw [hj''] at htrJ
            rw [LTL.sat_iff, LTL.sat_nextPow_iff,
              atmTrace_sat_addrBit_cellBit atm eCore eAct1 deg c₁ c₂ w (ρ a) htrJ
                (Nat.succ_pos j) (Nat.succ_le_of_lt hj),
              haudBit_iff a (by omega) hj]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
              haEq]
        have hcellStart_and_atTarget_t1 : ∀ (a' : Fin (2 ^ m)),
            let τ1' := (t + 1) * atmBlockLen m + 2 + a'.val * (m + 2)
            LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a)) τ1' (.var propCellStart) ∧
            (LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a)) τ1' (ltlAtTarget k m) ↔
              a' = a) := by
          intro a'
          set τ1' := (t + 1) * atmBlockLen m + 2 + a'.val * (m + 2)
          obtain ⟨hltE', hbj', -, -, -⟩ := hcells1 a'.val a'.isLt
          have hltE'' : τ1' + m + 1 < τ_audit := hltE'
          have htr0 : (ρ a).states τ1' = atmStateOf atm eCore eAct1 deg c₁ c₂ w
              (em a0 τ1').1 (em a0 τ1').2.1 (em a0 τ1').2.2.1 := by
            rw [(hsyncAll a).1 τ1' (by omega) |>.1,
              envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w (ρ a0) τ1']
          obtain ⟨sp, pp, h0'⟩ := hbj' 0 (Nat.zero_le m)
          have h0'' : em a0 τ1' = _ := h0'
          rw [h0''] at htr0
          refine ⟨(atmTrace_sat_cellStart_iff atm eCore eAct1 deg c₁ c₂ w (ρ a) htr0).mpr
            ⟨trivial, rfl⟩, ?_⟩
          rw [ltlAtTarget_eq]
          rw [LTL.sat_bigAnd_iff]
          constructor
          · intro hall
            apply Fin.ext
            rw [← bitsToNat_testBit_of_lt a'.isLt, ← bitsToNat_testBit_of_lt a.isLt,
              bitsToNat_eq_iff]
            intro j hj
            have hφ := hall _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
            obtain ⟨spj, ppj, hj'⟩ := hbj' (j + 1) (by omega)
            have hj'' : em a0 (τ1' + (j + 1)) = _ := hj'
            have htrJ : (ρ a).states (τ1' + (j + 1)) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
                (em a0 (τ1' + (j + 1))).1 (em a0 (τ1' + (j + 1))).2.1
                (em a0 (τ1' + (j + 1))).2.2.1 := by
              rw [(hsyncAll a).1 (τ1' + (j + 1)) (by omega) |>.1,
                envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w (ρ a0) (τ1' + (j + 1))]
            rw [hj''] at htrJ
            rw [LTL.sat_iff, LTL.sat_nextPow_iff,
              atmTrace_sat_addrBit_cellBit atm eCore eAct1 deg c₁ c₂ w (ρ a) htrJ
                (Nat.succ_pos j) (Nat.succ_le_of_lt hj),
              haudBit_iff a (by omega) hj] at hφ
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel] at hφ
            cases h1 : a'.val.testBit j <;> cases h2 : a.val.testBit j <;> simp [h1, h2] at hφ ⊢
          · intro haEq φ hφ
            rw [List.mem_map] at hφ
            obtain ⟨j, hjMem, rfl⟩ := hφ
            have hj : j < m := List.mem_range.mp hjMem
            obtain ⟨spj, ppj, hj'⟩ := hbj' (j + 1) (by omega)
            have hj'' : em a0 (τ1' + (j + 1)) = _ := hj'
            have htrJ : (ρ a).states (τ1' + (j + 1)) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
                (em a0 (τ1' + (j + 1))).1 (em a0 (τ1' + (j + 1))).2.1
                (em a0 (τ1' + (j + 1))).2.2.1 := by
              rw [(hsyncAll a).1 (τ1' + (j + 1)) (by omega) |>.1,
                envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w (ρ a0) (τ1' + (j + 1))]
            rw [hj''] at htrJ
            rw [LTL.sat_iff, LTL.sat_nextPow_iff,
              atmTrace_sat_addrBit_cellBit atm eCore eAct1 deg c₁ c₂ w (ρ a) htrJ
                (Nat.succ_pos j) (Nat.succ_le_of_lt hj),
              haudBit_iff a (by omega) hj]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
              haEq]
        set τ0 := τ + 2 + a.val * (m + 2)
        set τ1 := (t + 1) * atmBlockLen m + 2 + a.val * (m + 2)
        have hlt01 : τ0 + 1 ≤ τ1 := by
          dsimp only [τ0, τ1, τ]
          rw [atmBlockLen_eq]
          have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          nlinarith
        have hnextExtract : ∀ ψ : LTL ℕ,
            LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a)) τ0
              (ltlNextTargetMatches k m ψ) →
            LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a)) τ1 ψ := by
          intro ψ hnm
          rw [ltlNextTargetMatches_eq] at hnm
          rw [LTL.sat_next, LTL.sat_unt_iff] at hnm
          obtain ⟨u, huGe, huEnd, huBefore⟩ := hnm
          have hle : u ≤ τ1 := by
            by_contra hgt
            have hnot := huBefore τ1 hlt01 (by omega)
            rw [LTL.sat_neg, LTL.sat_and] at hnot
            exact hnot ⟨(hcellStart_and_atTarget_t1 a).1, (hcellStart_and_atTarget_t1 a).2.mpr rfl⟩
          have huLtAud : u < τ_audit := by omega
          rw [LTL.sat_or, LTL.sat_and, LTL.sat_and] at huEnd
          rcases huEnd with haccU | ⟨hcsU, hatU, hψU⟩
          · have htrU : (ρ a).states u = atmStateOf atm eCore eAct1 deg c₁ c₂ w
                (em a0 u).1 (em a0 u).2.1 (em a0 u).2.2.1 := by
              rw [(hsyncAll a).1 u (Nat.le_of_lt huLtAud) |>.1,
                envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w (ρ a0) u]
            rw [atmTrace_sat_accepted_iff atm eCore eAct1 deg c₁ c₂ w (ρ a) htrU] at haccU
            exact absurd haccU (hbefore0 u huLtAud).2.1
          · have huEq : u = τ1 := by
              by_contra hne
              have huLt : u < τ1 := by omega
              have huGe2 : τ + 2 ≤ u := by dsimp only [τ0] at huGe; omega
              by_cases hinT : u < (t + 1) * atmBlockLen m
              · set remOff := u - (τ + 2)
                set a' := remOff / (m + 2)
                set d := remOff % (m + 2)
                have ha'Lt : a' < 2 ^ m := by
                  have hremLt : remOff < 2 ^ m * (m + 2) := by
                    dsimp only [remOff] at *
                    rw [← htauNext] at hinT
                    rw [atmBlockLen_eq] at hinT
                    omega
                  exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
                have huSplit : u = τ + 2 + a' * (m + 2) + d := by
                  have hdiv := Nat.div_add_mod remOff (m + 2)
                  dsimp only [a', d, remOff] at hdiv ⊢
                  rw [Nat.mul_comm] at hdiv
                  omega
                obtain ⟨-, hbj', hemE', -, -⟩ := hcells a' ha'Lt
                have htrU : (ρ a).states u = atmStateOf atm eCore eAct1 deg c₁ c₂ w
                    (envMemRun atm eCore eAct1 deg c₁ c₂ T w (ρ a0) u).1
                    (envMemRun atm eCore eAct1 deg c₁ c₂ T w (ρ a0) u).2.1
                    (envMemRun atm eCore eAct1 deg c₁ c₂ T w (ρ a0) u).2.2.1 := by
                  rw [(hsyncAll a).1 u (Nat.le_of_lt huLtAud) |>.1,
                    envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w (ρ a0) u]
                have hdLt : d < m + 2 := Nat.mod_lt remOff (by omega)
                by_cases hdm : d ≤ m
                · obtain ⟨sp, pp, hjd⟩ := hbj' d hdm
                  rw [huSplit, hjd] at htrU
                  dsimp only at htrU
                  rw [huSplit] at hcsU
                  rw [atmTrace_sat_cellStart_iff atm eCore eAct1 deg c₁ c₂ w (ρ a) htrU] at hcsU
                  have hd0 : d = 0 := hcsU.2
                  rw [huSplit, hd0, Nat.add_zero] at hatU
                  have ha'Eq := (hcellStart_and_atTarget_t ⟨a', ha'Lt⟩).2.mp hatU
                  have hvalEq : a' = a.val := congrArg Fin.val ha'Eq
                  rw [huSplit, hd0, Nat.add_zero, hvalEq] at huGe
                  dsimp only [τ0] at huGe; omega
                · have hdEq : d = m + 1 := by omega
                  rw [huSplit, hdEq, show τ + 2 + a' * (m + 2) + (m + 1) =
                      τ + 2 + a' * (m + 2) + m + 1 by omega, hemE'] at htrU
                  dsimp only at htrU
                  rw [huSplit, hdEq, show τ + 2 + a' * (m + 2) + (m + 1) =
                      τ + 2 + a' * (m + 2) + m + 1 by omega] at hcsU
                  rw [atmTrace_sat_cellStart_iff atm eCore eAct1 deg c₁ c₂ w (ρ a) htrU] at hcsU
                  exact hcsU.1.elim
              · by_cases h0 : u = (t + 1) * atmBlockLen m
                · have htrU : (ρ a).states u = atmStateOf atm eCore eAct1 deg c₁ c₂ w
                      (em a0 u).1 (em a0 u).2.1 (em a0 u).2.2.1 := by
                    rw [(hsyncAll a).1 u (Nat.le_of_lt huLtAud) |>.1,
                      envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w (ρ a0) u]
                  rw [h0, hstartNext] at htrU
                  dsimp only at htrU
                  rw [h0] at hcsU
                  rw [atmTrace_sat_cellStart_iff atm eCore eAct1 deg c₁ c₂ w (ρ a) htrU] at hcsU
                  exact hcsU.1.elim
                · by_cases h1 : u = (t + 1) * atmBlockLen m + 1
                  · have htrU : (ρ a).states u = atmStateOf atm eCore eAct1 deg c₁ c₂ w
                        (envMemRun atm eCore eAct1 deg c₁ c₂ T w (ρ a0) u).1
                        (envMemRun atm eCore eAct1 deg c₁ c₂ T w (ρ a0) u).2.1
                        (envMemRun atm eCore eAct1 deg c₁ c₂ T w (ρ a0) u).2.2.1 := by
                      rw [(hsyncAll a).1 u (Nat.le_of_lt huLtAud) |>.1,
                        envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w (ρ a0) u]
                    rw [h1, hst1Next] at htrU
                    dsimp only at htrU
                    rw [h1] at hcsU
                    rw [atmTrace_sat_cellStart_iff atm eCore eAct1 deg c₁ c₂ w (ρ a) htrU] at hcsU
                    exact hcsU.1.elim
                  · have huGe3 : (t + 1) * atmBlockLen m + 2 ≤ u := by omega
                    set remOff := u - ((t + 1) * atmBlockLen m + 2)
                    set a' := remOff / (m + 2)
                    set d := remOff % (m + 2)
                    have ha'Lt : a' < a.val := by
                      have hremLt : remOff < a.val * (m + 2) := by
                        dsimp only [remOff, τ1] at huLt ⊢; omega
                      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
                    have ha'Lt2 : a' < 2 ^ m := Nat.lt_trans ha'Lt a.isLt
                    have huSplit : u = (t + 1) * atmBlockLen m + 2 + a' * (m + 2) + d := by
                      have hdiv := Nat.div_add_mod remOff (m + 2)
                      dsimp only [a', d, remOff] at hdiv ⊢
                      rw [Nat.mul_comm] at hdiv
                      omega
                    obtain ⟨-, hbj', hemE', -, -⟩ := hcells1 a' ha'Lt2
                    have htrU : (ρ a).states u = atmStateOf atm eCore eAct1 deg c₁ c₂ w
                        (envMemRun atm eCore eAct1 deg c₁ c₂ T w (ρ a0) u).1
                        (envMemRun atm eCore eAct1 deg c₁ c₂ T w (ρ a0) u).2.1
                        (envMemRun atm eCore eAct1 deg c₁ c₂ T w (ρ a0) u).2.2.1 := by
                      rw [(hsyncAll a).1 u (Nat.le_of_lt huLtAud) |>.1,
                        envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w (ρ a0) u]
                    have hdLt : d < m + 2 := Nat.mod_lt remOff (by omega)
                    by_cases hdm : d ≤ m
                    · obtain ⟨sp, pp, hjd⟩ := hbj' d hdm
                      rw [huSplit, hjd] at htrU
                      dsimp only at htrU
                      rw [huSplit] at hcsU
                      rw [atmTrace_sat_cellStart_iff atm eCore eAct1 deg c₁ c₂ w (ρ a) htrU] at hcsU
                      have hd0 : d = 0 := hcsU.2
                      rw [huSplit, hd0, Nat.add_zero] at hatU
                      have ha'Eq := (hcellStart_and_atTarget_t1 ⟨a', ha'Lt2⟩).2.mp hatU
                      have hvalEq : a' = a.val := congrArg Fin.val ha'Eq
                      omega
                    · have hdEq : d = m + 1 := by omega
                      rw [huSplit, hdEq, show (t + 1) * atmBlockLen m + 2 + a' * (m + 2) + (m + 1) =
                          (t + 1) * atmBlockLen m + 2 + a' * (m + 2) + m + 1 by omega,
                        hemE'] at htrU
                      dsimp only at htrU
                      rw [huSplit, hdEq, show (t + 1) * atmBlockLen m + 2 + a' * (m + 2) + (m + 1) =
                          (t + 1) * atmBlockLen m + 2 + a' * (m + 2) + m + 1 by omega] at hcsU
                      rw [atmTrace_sat_cellStart_iff atm eCore eAct1 deg c₁ c₂ w (ρ a) htrU] at hcsU
                      exact hcsU.1.elim
            rwa [← huEq]
        have hmc := hsatMem a
        rw [ltlMemConsistent_eq] at hmc
        rw [LTL.sat_always_iff] at hmc
        have hmc0 := hmc τ0 (Nat.zero_le _)
        rw [LTL.sat_imp, LTL.sat_and] at hmc0
        have htcAll := hmc0 ⟨(hcellStart_and_atTarget_t a).1,
          (hcellStart_and_atTarget_t a).2.mpr rfl⟩
        rw [LTL.sat_bigAnd_iff] at htcAll
        have htc := htcAll _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
        rw [ltlTapeConsistent_eq] at htc
        rw [LTL.sat_bigAnd_iff] at htc
        obtain ⟨hltE0, -, hemE0, -, -⟩ := hcells a.val a.isLt
        have hltE0' : τ0 + m + 1 < τ_audit := hltE0
        have hemE0' : em a0 (τ0 + m + 1) = _ := hemE0
        have htrE0 : (ρ a).states (τ0 + m + 1) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
            (em a0 (τ0 + m + 1)).1 (em a0 (τ0 + m + 1)).2.1 (em a0 (τ0 + m + 1)).2.2.1 := by
          rw [(hsyncAll a).1 (τ0 + m + 1) (by omega) |>.1,
            envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w (ρ a0) (τ0 + m + 1)]
        rw [hemE0'] at htrE0
        have htrE0_a0 := envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w (ρ a0) (τ0 + m + 1)
        rw [hemE0] at htrE0_a0
        have ⟨hsym0, hhead0⟩ := hcellOk a hltE0 r
        rw [atmTrace_sat_emit_symIs atm eCore eAct1 deg c₁ c₂ w (ρ a0) htrE0_a0 r _] at hsym0
        rw [atmTrace_sat_emit_headAt atm eCore eAct1 deg c₁ c₂ w (ρ a0) htrE0_a0 r] at hhead0
        have hhead0_eq : headA a r = decide (fc.head r = a) := by
          cases hh : headA a r
          · symm; rw [decide_eq_false_iff_not]
            intro h; exact Bool.noConfusion (hh.symm.trans (hhead0.mpr h))
          · symm; rw [decide_eq_true_eq]; exact hhead0.mp hh
        have hfc'Tape : fc'.tape r a =
            if headA a r then (act.workTapes r).1.getD (symA a r) else symA a r := by
          rw [FinCfg.step_tape_of_some atm w fc b hfcq r a, hactEq, hsym0, hhead0_eq]
          by_cases h : fc.head r = a
          · simp [h, inSym]
          · have hne : a ≠ fc.head r := Ne.symm h
            simp [h, hne]
        have hbdT := (hmatch.2.2.2.1 r).2
        have hbdT1 := (hmatch'.2.2.2.1 r).2
        have hfc'Head : fc'.head r =
            match (act.workTapes r).2 with
            | .neg => ⟨if (fc.head r).val = 0 then 0 else (fc.head r).val - 1,
                by have := (fc.head r).isLt; split_ifs <;> omega⟩
            | .zero => fc.head r
            | .pos => ⟨if (fc.head r).val + 1 < 2 ^ m then (fc.head r).val + 1 else 2 ^ m - 1,
                by have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
                   split_ifs with h
                   · exact h
                   · omega⟩ := by
          rw [hactEq]; exact FinCfg.step_head_of_some atm w fc b hfcq r
        have hτ1LtAud : τ1 + m + 1 < τ_audit := hτe1Lt
        have htrSwap : ∀ p, LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a))
              (τ1 + m + 1) (.var p) ↔
            LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a0)) (τ1 + m + 1) (.var p) := by
          intro p
          simp only [LTL.sat_var, htrace_eq a (Nat.le_of_lt hτ1LtAud)]
        have htcPos := htc _ (List.mem_append_right _ (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inl rfl))
        have htcNeg := htc _ (List.mem_append_right _ (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr (Or.inl rfl)))
        have htcLL := htc _ (List.mem_append_right _ (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact Or.inr (Or.inr (Or.inl rfl))))
        have htcLT := htc _ (List.mem_append_right _ (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        have htcLF := htc _ (List.mem_append_right _ (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        constructor
        · have hmemSym : fc'.tape r a ∈ ([none, some false, some true] : List (Option Bool)) := by
            cases h : fc'.tape r a with
            | none => simp
            | some b0 => cases b0 <;> simp
          have hfSym := htc _ (List.mem_append_left _
            (List.mem_map.mpr ⟨fc'.tape r a, hmemSym, rfl⟩))
          rw [LTL.sat_imp, LTL.sat_nextPow_iff] at hfSym
          have hexpH : LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a)) (τ0 + (m + 1))
              (.var (propExpSymIs r (fc'.tape r a))) := by
            rw [show τ0 + (m + 1) = τ0 + m + 1 by omega,
              atmTrace_sat_emit_expSymIs atm eCore eAct1 deg c₁ c₂ w (ρ a) htrE0 r _]
            exact hfc'Tape.symm
          have hres := hnextExtract _ (hfSym hexpH)
          rw [LTL.sat_nextPow_iff, show τ1 + (m + 1) = τ1 + m + 1 by omega, htrSwap] at hres
          exact hres
        · cases hd : (act.workTapes r).2 with
          | zero =>
            have hnotNeg : ¬ LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a)) (τ0 + (m + 1))
                (.var (propDirIsNeg r)) := by
              rw [show τ0 + (m + 1) = τ0 + m + 1 by omega,
                atmTrace_sat_emit_dirIsNeg atm eCore eAct1 deg c₁ c₂ w (ρ a) htrE0 r, hd]
              exact fun h => by cases h
            have hexpLocal : LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a)) (τ0 + (m + 1))
                (.var (propExpHeadLocal r)) ↔ fc'.head r = a := by
              rw [show τ0 + (m + 1) = τ0 + m + 1 by omega,
                atmTrace_sat_emit_expHeadLocal atm eCore eAct1 deg c₁ c₂ w (ρ a) htrE0 r,
                hd, hhead0_eq, decide_eq_true_eq, hfc'Head, hd]
            constructor
            · intro hsatH
              by_contra hne
              have hfNeg := htcNeg
              rw [LTL.sat_imp, LTL.sat_and, LTL.sat_nextPow_iff, LTL.sat_neg, LTL.sat_nextPow_iff,
                LTL.sat_neg] at hfNeg
              have hres := hnextExtract _ (hfNeg ⟨hnotNeg, fun h => hne (hexpLocal.mp h)⟩)
              rw [LTL.sat_nextPow_iff, LTL.sat_neg, show τ1 + (m + 1) = τ1 + m + 1 by omega,
                htrSwap] at hres
              exact hres hsatH
            · intro hheq
              have hfPos := htcPos
              rw [LTL.sat_imp, LTL.sat_and, LTL.sat_nextPow_iff, LTL.sat_neg,
                LTL.sat_nextPow_iff] at hfPos
              have hres := hnextExtract _ (hfPos ⟨hnotNeg, hexpLocal.mpr hheq⟩)
              rw [LTL.sat_nextPow_iff, show τ1 + (m + 1) = τ1 + m + 1 by omega, htrSwap] at hres
              exact hres
          | pos =>
            have hnotNeg : ¬ LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a)) (τ0 + (m + 1))
                (.var (propDirIsNeg r)) := by
              rw [show τ0 + (m + 1) = τ0 + m + 1 by omega,
                atmTrace_sat_emit_dirIsNeg atm eCore eAct1 deg c₁ c₂ w (ρ a) htrE0 r, hd]
              exact fun h => by cases h
            have hexpLocal : LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a)) (τ0 + (m + 1))
                (.var (propExpHeadLocal r)) ↔ fc'.head r = a := by
              rw [show τ0 + (m + 1) = τ0 + m + 1 by omega,
                atmTrace_sat_emit_expHeadLocal atm eCore eAct1 deg c₁ c₂ w (ρ a) htrE0 r, hd]
              by_cases h0 : 0 < a.val
              · simp only [h0, ↓reduceDIte]
                set aPrev : Fin (2 ^ m) := ⟨a.val - 1, by omega⟩
                obtain ⟨hltEp, -, hemEp, -, -⟩ := hcells aPrev.val aPrev.isLt
                have htrEp := envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w (ρ a0)
                  (τ + 2 + aPrev.val * (m + 2) + m + 1)
                rw [hemEp] at htrEp
                obtain ⟨-, hheadP⟩ := hcellOk aPrev hltEp r
                rw [atmTrace_sat_emit_headAt atm eCore eAct1 deg c₁ c₂ w (ρ a0) htrEp r] at hheadP
                rw [hheadP, hfc'Head, hd]
                constructor
                · intro hp
                  apply Fin.ext
                  have hv := congrArg Fin.val hp
                  have hlt1 : (fc.head r).val + 1 < 2 ^ m := hbdT.2
                  simp only [hlt1, ↓reduceIte]
                  dsimp only [aPrev] at hv; omega
                · intro heq
                  apply Fin.ext
                  have hv := congrArg Fin.val heq
                  have hlt1 : (fc.head r).val + 1 < 2 ^ m := hbdT.2
                  simp only [hlt1, ↓reduceIte] at hv
                  dsimp only [aPrev]; omega
              · simp only [h0, ↓reduceDIte, Bool.false_eq_true, false_iff]
                intro heq
                have hv := congrArg Fin.val heq
                rw [hfc'Head, hd] at hv
                have hlt1 : (fc.head r).val + 1 < 2 ^ m := hbdT.2
                simp only [hlt1, ↓reduceIte] at hv
                omega
            constructor
            · intro hsatH
              by_contra hne
              have hfNeg := htcNeg
              rw [LTL.sat_imp, LTL.sat_and, LTL.sat_nextPow_iff, LTL.sat_neg, LTL.sat_nextPow_iff,
                LTL.sat_neg] at hfNeg
              have hres := hnextExtract _ (hfNeg ⟨hnotNeg, fun h => hne (hexpLocal.mp h)⟩)
              rw [LTL.sat_nextPow_iff, LTL.sat_neg, show τ1 + (m + 1) = τ1 + m + 1 by omega,
                htrSwap] at hres
              exact hres hsatH
            · intro hheq
              have hfPos := htcPos
              rw [LTL.sat_imp, LTL.sat_and, LTL.sat_nextPow_iff, LTL.sat_neg,
                LTL.sat_nextPow_iff] at hfPos
              have hres := hnextExtract _ (hfPos ⟨hnotNeg, hexpLocal.mpr hheq⟩)
              rw [LTL.sat_nextPow_iff, show τ1 + (m + 1) = τ1 + m + 1 by omega, htrSwap] at hres
              exact hres
          | neg =>
            have hnegSat : LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a)) (τ0 + (m + 1))
                (.var (propDirIsNeg r)) := by
              rw [show τ0 + (m + 1) = τ0 + m + 1 by omega,
                atmTrace_sat_emit_dirIsNeg atm eCore eAct1 deg c₁ c₂ w (ρ a) htrE0 r, hd]
            by_cases hlast : a.val = 2 ^ m - 1
            · have hlastSat : LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a)) (τ0 + (m + 1))
                  (.var propIsLastCell) := by
                rw [show τ0 + (m + 1) = τ0 + m + 1 by omega,
                  atmTrace_sat_emit_isLastCell atm eCore eAct1 deg c₁ c₂ w (ρ a) htrE0,
                  decide_eq_true_eq]
                exact hlast
              have hfLL := htcLL
              rw [LTL.sat_imp, LTL.sat_and, LTL.sat_nextPow_iff, LTL.sat_nextPow_iff] at hfLL
              have hres := hnextExtract _ (hfLL ⟨hnegSat, hlastSat⟩)
              rw [LTL.sat_nextPow_iff, LTL.sat_neg, show τ1 + (m + 1) = τ1 + m + 1 by omega,
                htrSwap] at hres
              have hnotEq : fc'.head r ≠ a := by
                intro heq; have hv := congrArg Fin.val heq; omega
              exact ⟨fun h => absurd h hres, fun h => absurd h hnotEq⟩
            · have hnotLastSat : ¬ LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a))
                  (τ0 + (m + 1)) (.var propIsLastCell) := by
                rw [show τ0 + (m + 1) = τ0 + m + 1 by omega,
                  atmTrace_sat_emit_isLastCell atm eCore eAct1 deg c₁ c₂ w (ρ a) htrE0,
                  decide_eq_true_eq]
                exact hlast
              set aNext : Fin (2 ^ m) := ⟨a.val + 1, by have := a.isLt; omega⟩
              obtain ⟨hltEn, -, hemEn, -, -⟩ := hcells aNext.val aNext.isLt
              have hltEn' : τ + 2 + aNext.val * (m + 2) + m + 1 < τ_audit := hltEn
              have htau2 : τ0 + (2 * m + 3) = τ + 2 + aNext.val * (m + 2) + m + 1 := by
                dsimp only [τ0, aNext]; ring
              have hnextH_iff : LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a))
                  (τ0 + (2 * m + 3)) (.var (propHeadAt r)) ↔ fc'.head r = a := by
                rw [htau2]
                have htrSwapN : LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a))
                      (τ + 2 + aNext.val * (m + 2) + m + 1) (.var (propHeadAt r)) ↔
                    LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w (ρ a0))
                      (τ + 2 + aNext.val * (m + 2) + m + 1) (.var (propHeadAt r)) := by
                  simp only [LTL.sat_var, htrace_eq a (Nat.le_of_lt hltEn')]
                rw [htrSwapN, (hcellOk aNext hltEn r).2, hfc'Head, hd]
                constructor
                · intro hn
                  apply Fin.ext
                  have hv := congrArg Fin.val hn
                  have hne0 : (fc.head r).val ≠ 0 := by omega
                  simp only [hne0, ↓reduceIte]
                  dsimp only [aNext] at hv; omega
                · intro heq
                  apply Fin.ext
                  have hv := congrArg Fin.val heq
                  have hne0 : (fc.head r).val ≠ 0 := by omega
                  simp only [hne0, ↓reduceIte] at hv
                  dsimp only [aNext]; omega
              constructor
              · intro hsatH
                by_contra hne
                have hfLF := htcLF
                rw [LTL.sat_imp, LTL.sat_and, LTL.sat_and, LTL.sat_nextPow_iff, LTL.sat_nextPow_iff,
                  LTL.sat_neg, LTL.sat_nextPow_iff, LTL.sat_neg] at hfLF
                have hres := hnextExtract _
                  (hfLF ⟨⟨hnegSat, hnotLastSat⟩, fun h => hne (hnextH_iff.mp h)⟩)
                rw [LTL.sat_nextPow_iff, LTL.sat_neg, show τ1 + (m + 1) = τ1 + m + 1 by omega,
                  htrSwap] at hres
                exact hres hsatH
              · intro hheq
                have hfLT := htcLT
                rw [LTL.sat_imp, LTL.sat_and, LTL.sat_and, LTL.sat_nextPow_iff, LTL.sat_nextPow_iff,
                  LTL.sat_neg, LTL.sat_nextPow_iff] at hfLT
                have hres := hnextExtract _
                  (hfLT ⟨⟨hnegSat, hnotLastSat⟩, hnextH_iff.mpr hheq⟩)
                rw [LTL.sat_nextPow_iff, show τ1 + (m + 1) = τ1 + m + 1 by omega, htrSwap] at hres
                exact hres
  -- Instantiate `hInv T`: reaches a running state at step `T`, contradicting `hT`!
  obtain ⟨coins, fc, q, -, hlen, -, hmatch, hfcq, -, -, -⟩ := hInv T
  have hnone := MultiTapeATM.state_stepCoins_eq_none hT hlen
  have hsome := hmatch.1.symm.trans hfcq
  rw [hnone] at hsome
  cases hsome

/-- **Exact equivalence** of the `AEXPSPACE → TwoPlayerSynth` reduction on any space- and
time-bounded alternating Turing machine. -/
theorem atmToTwoPlayerGame_systemWins_iff
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ S T : ℕ) (w : List Bool)
    (hwin : S + 1 < 2 ^ (atmAddrBits deg c₁ c₂ w.length - 1))
    (hS : atm.toPTM.toNTM.RunsInSpace w S)
    (hT : atm.toPTM.toNTM.RunsInTime w T) :
    (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).SystemWins ↔ atm.Accepts w :=
  ⟨accepts_of_atmToTwoPlayerGame_systemWins atm eCore eAct1 deg c₁ c₂ S T w hwin hS hT,
   atmToTwoPlayerGame_systemWins_of_accepts atm eCore eAct1 deg c₁ c₂ S T w hwin hS hT⟩

end Backward

/-! ### `2EXPTIME`-Hardness of Synthesis, `NE(𝒢⁰) ≠ ∅`, `E-Nash`, and `A-Nash` Implementation -/

/-- **2-player finite-state LTL synthesis is `2EXPTIME`-hard** (Pnueli–Rosner 1989). -/
theorem twoPlayerSynth_twoExpHard :
    TwoEXPHard encTwoPlayerGame TwoPlayerSynthProblem := by
  rw [twoEXPHard_iff]
  intro α encA A hA
  rw [TwoEXP_eq_AEXPSPACE, mem_AEXPSPACE_iff] at hA
  obtain ⟨deg, hASP⟩ := hA
  obtain ⟨k, State, hFin, atm, c₁, c₂, hDec⟩ := hASP
  classical
  have : Fintype State := Fintype.ofFinite State
  let eCore : CoreState k State ≃ Fin (Fintype.card (CoreState k State)) :=
    Fintype.equivFin (CoreState k State)
  let eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)) :=
    Fintype.equivFin (SysAct k)
  let f : α → TwoPlayerGame := fun a =>
    atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ (encA a)
  refine ⟨f, ?_, fun a => ?_⟩
  · have henc : ComputableInPolyTime (fun a : α => encA a) encA encBits :=
      ComputableInPolyTime.of_eq (fun _ => rfl)
    exact (computableInPolyTime_atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂).comp henc
  · rw [mem_twoPlayerSynthProblem_iff]
    obtain ⟨hS, hiff⟩ := hDec.1 a
    obtain ⟨T, hT⟩ := hDec.2 a
    have hwin := space_add_one_lt_half_window deg c₁ c₂ (encA a).length
    exact hiff.trans (atmToTwoPlayerGame_systemWins_iff atm eCore eAct1 deg c₁ c₂
      (c₁ * 2 ^ ((encA a).length ^ deg) + c₂) T (encA a) hwin hS hT).symm

/-- **Theorem 1 lower bound (`main.tex:343-346`)**: `NE(𝒢⁰) ≠ ∅` is `2EXPTIME`-hard. -/
theorem neExistence_twoExpHard :
    TwoEXPHard encFinGame NEExistenceProblem :=
  twoPlayerSynth_twoExpHard.trans polyTimeReducible_twoPlayerSynth_neExistence

/-- `E-Nash` (`NE_Υ(𝒢⁰) ≠ ∅`) is `2EXPTIME`-hard. -/
theorem eNash_twoExpHard :
    TwoEXPHard encFinGameGoal ENashProblem :=
  neExistence_twoExpHard.trans polyTimeReducible_neExistence_eNash

/-- **Theorem 2 lower bound (`main.tex:398-406`)**: `E-Nash Implementation` is `2EXPTIME`-hard. -/
theorem eNashImpl_twoExpHard :
    TwoEXPHard encFinGameGoal ENashImplProblem :=
  neExistence_twoExpHard.trans polyTimeReducible_neExistence_eNashImpl

/-- **Theorem 2 lower bound (static restriction, `main.tex:398-406`)**: `E-Nash Implementation`
restricted to static taxation schemes is `2EXPTIME`-hard. -/
theorem staticENashImpl_twoExpHard :
    TwoEXPHard encFinGameGoal StaticENashImplProblem :=
  neExistence_twoExpHard.trans polyTimeReducible_neExistence_staticENashImpl

/-- **`A-Nash Implementation` lower bound (`main.tex:506`)**: `A-Nash Implementation` is
`2EXPTIME`-hard via the polynomial-time reduction `𝒢 ↦ (𝒢⁰, ⊤)`. -/
theorem aNashImpl_twoExpHard :
    TwoEXPHard encFinGameGoal ANashImplProblem :=
  neExistence_twoExpHard.trans polyTimeReducible_neExistence_aNashImpl

end

end Papers.arxiv_2307_05076
