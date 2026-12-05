module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Davies, "Optimal Message-Passing with
   Noisy Beeps", arXiv:2303.15346, https://arxiv.org/abs/2303.15346. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15346.Phase2Decoding
import CslibFrontier.Foundations.Data.Code.NearestDecoding
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Simulation of Broadcast CONGEST in the Noisy Beeping Model

This module formalizes Algorithm `alg:beepsim` and Theorem `thm:main` of Section 4 of Peter Davies,
*"Optimal Message-Passing with Noisy Beeps"* (`arXiv:2303.15346`, `main.tex:251-465`).

## Main definitions

* `localEmptySimProtocol`: 0-round local simulation of a `Broadcast CONGEST` protocol on edgeless
  graphs (e.g., `n = 1`).
* `BeepSimState`, `beepSimProtocol`: concrete noisy-beeping protocol implementing Algorithm
  `alg:beepsim` (`main.tex:251-263`) to simulate any `BroadcastCongestProtocol`.
* `simConst`: explicit constant $c_\varepsilon$ depending only on $(\varepsilon, \gamma, d)$.

## Main results

* `beepSim_round_step`, `execBeepingWithNoise_beepSimProtocol_eq`: lockstep simulation across all
  $2 b_C$ subrounds of each simulated `Broadcast CONGEST` round.
* `roundSimProj_map_eq_fullRoundJointPMF`: each simulated round's randomness and noise has exact
  marginal distribution `fullRoundJointPMF`.
* `thm_main`: **Theorem `thm:main`** (`main.tex:459`) — any $T \le n^d$-round `Broadcast CONGEST`
  protocol with $\gamma \lceil \log_2 n \rceil$-bit messages ($\gamma \ge 1$) is simulated in the
  noisy beeping model in $O(T \Delta \log n)$ rounds, producing the same output with probability at
  least $1 - n^{-2}$ (both pointwise-coupled and for every output event).
* `exists_nondegenerate_simulation`: unconditional non-degenerate witness on $K_3$.
-/

public section

namespace Papers.arxiv_2303_15346

open Cslib Cslib.BitString Finset
open scoped BigOperators unitInterval

/-! ### Edgeless Local Simulation (for `n = 1`) -/

section LocalEmpty

/-- Local simulation of a `Broadcast CONGEST` protocol with empty neighborhoods. -/
def execBroadcastCongestEmpty {V : Type*} {msgLen : ℕ} {Input Output : V → Type*}
    (P : BroadcastCongestProtocol V msgLen Input Output) (v : V) (inpV : Input v) (rV : P.Rand v) :
    (k : ℕ) → k ≤ P.rounds → P.State v
  | 0, _ => P.init v inpV rV
  | k + 1, hk => P.transition v ⟨k, hk⟩
      (execBroadcastCongestEmpty P v inpV rV k (Nat.le_of_succ_le hk)) 0

/-- Zero-round beeping protocol simulating `P` locally when the graph has no edges. -/
abbrev localEmptySimProtocol {V : Type*} {msgLen : ℕ} {Input Output : V → Type*}
    (P : BroadcastCongestProtocol V msgLen Input Output) : BeepingProtocol V Input Output :=
  { State := P.State
    Rand := P.Rand
    rounds := 0
    init := fun v inpV rV ↦ execBroadcastCongestEmpty P v inpV rV P.rounds le_rfl
    action := fun _ t _ ↦ Fin.elim0 t
    transition := fun _ t _ _ ↦ Fin.elim0 t
    output := P.output }

theorem execBeepingWithNoise_localEmptySimProtocol {V : Type*} [Fintype V] {msgLen : ℕ}
    {Input Output : V → Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hEmpty : ∀ v : V, G.neighborFinset v = ∅)
    (P : BroadcastCongestProtocol V msgLen Input Output)
    (inp : ∀ v, Input v) (r : ∀ v, P.Rand v) (η : Fin 0 → V → Bool) :
    execBeepingWithNoise G (localEmptySimProtocol P) inp r η =
      execBroadcastCongest G P inp r := by
  have hst : ∀ (k : ℕ) (hk : k ≤ P.rounds) (v : V),
      execBroadcastCongestEmpty P v (inp v) (r v) k hk =
        execBroadcastCongestState G P inp r k hk v := by
    intro k
    induction k with
    | zero =>
      intro _ v
      simp [execBroadcastCongestEmpty]
    | succ k ih =>
      intro hk v
      simp only [execBroadcastCongestEmpty, execBroadcastCongestState_succ,
        broadcastCongestStep_apply, hEmpty v, Finset.empty_val, Multiset.map_zero]
      rw [ih (Nat.le_of_succ_le hk) v]
  funext v
  rw [execBeepingWithNoise_apply, execBroadcastCongest_apply]
  change P.output v (execBeepingState G (localEmptySimProtocol P) inp r η 0 le_rfl v) = _
  rw [execBeepingState_zero]
  exact congrArg (P.output v) (hst P.rounds le_rfl v)

end LocalEmpty

/-! ### Algorithm `alg:beepsim` (`main.tex:251-263`) -/

section BeepSim

/-- Local state of a node running Algorithm `alg:beepsim` (`main.tex:251-263`). -/
structure BeepSimState (S : Type*) (T aC bC : ℕ) where
  /-- Current simulated `Broadcast CONGEST` local state. -/
  bcState : S
  /-- Pre-sampled Phase 1 random strings `r_v^(s)` for each simulated round `s`. -/
  randStrings : Fin T → BitString aC
  /-- Buffer of noisy bits received during Phase 1 of the current simulated round. -/
  buf1 : BitString bC
  /-- Buffer of noisy bits received during Phase 2 of the current simulated round. -/
  buf2 : BitString bC

/-- Single-subround beep action of Algorithm `alg:beepsim` (`main.tex:251-263`). -/
def beepSimAction {V : Type*} {Input Output : V → Type*}
    {aD aC bC L : ℕ} (hbC : 0 < bC)
    (P : BroadcastCongestProtocol V aD Input Output)
    (C : BitString aC → BitString bC) (D : BitString aD → BitString L)
    (v : V) (t : Fin (P.rounds * (2 * bC)))
    (st : BeepSimState (P.State v) P.rounds aC bC) : Bool :=
  let s : Fin P.rounds :=
    ⟨t.1 / (2 * bC), Nat.div_lt_of_lt_mul (Nat.mul_comm P.rounds (2 * bC) ▸ t.2)⟩
  let rem := t.1 % (2 * bC)
  have hrem : rem < 2 * bC := Nat.mod_lt _ (by omega)
  if h : rem < bC then
    C (st.randStrings s) ⟨rem, h⟩
  else
    combinedCode C D (st.randStrings s) (P.broadcast v s st.bcState) ⟨rem - bC, by omega⟩

/-- Single-subround state transition of Algorithm `alg:beepsim` (`main.tex:251-263`). -/
noncomputable def beepSimTransition {V : Type*} {Input Output : V → Type*}
    {aD aC bC L : ℕ} (hbC : 0 < bC)
    (P : BroadcastCongestProtocol V aD Input Output)
    (C : BitString aC → BitString bC)
    (dec : BitString L → BitString aD) (εVal : ℝ)
    (v : V) (t : Fin (P.rounds * (2 * bC)))
    (st : BeepSimState (P.State v) P.rounds aC bC) (heard : Bool) :
    BeepSimState (P.State v) P.rounds aC bC :=
  let s : Fin P.rounds :=
    ⟨t.1 / (2 * bC), Nat.div_lt_of_lt_mul (Nat.mul_comm P.rounds (2 * bC) ▸ t.2)⟩
  let rem := t.1 % (2 * bC)
  have hrem : rem < 2 * bC := Nat.mod_lt _ (by omega)
  if h : rem < bC then
    { st with buf1 := Function.update st.buf1 ⟨rem, h⟩ heard }
  else
    let buf2' := Function.update st.buf2 ⟨rem - bC, by omega⟩ heard
    if rem + 1 < 2 * bC then
      { st with buf2 := buf2' }
    else
      let Rtilde := phase1Decode C εVal L st.buf1
      let msgs := phase2DecodeStrictNeighbors C dec Rtilde (st.randStrings s) buf2'
      { st with bcState := P.transition v s st.bcState msgs, buf2 := buf2' }

/-- Concrete noisy-beeping protocol implementing Algorithm `alg:beepsim` (`main.tex:251-263`) to
simulate `P` using beep code `C`, distance code `D`, nearest-codeword decoder `dec`, and Phase 1
decoding parameter `εVal` in `P.rounds * (2 * bC)` rounds. -/
noncomputable abbrev beepSimProtocol {V : Type*} {Input Output : V → Type*}
    {aD aC bC L : ℕ} (hbC : 0 < bC)
    (P : BroadcastCongestProtocol V aD Input Output)
    (C : BitString aC → BitString bC) (D : BitString aD → BitString L)
    (dec : BitString L → BitString aD) (εVal : ℝ) :
    BeepingProtocol V Input Output :=
  { State := fun v ↦ BeepSimState (P.State v) P.rounds aC bC
    Rand := fun v ↦ P.Rand v × (Fin P.rounds → BitString aC)
    rounds := P.rounds * (2 * bC)
    init := fun v inpV rV ↦ ⟨P.init v inpV rV.1, rV.2, fun _ ↦ false, fun _ ↦ false⟩
    action := beepSimAction hbC P C D
    transition := beepSimTransition hbC P C dec εVal
    output := fun v st ↦ P.output v st.bcState }

/-- Phase 1 noise vector extracted from a full simulation noise schedule `η` at round `s`. -/
def roundPhase1Noise {V : Type*} {T bC : ℕ} (s : Fin T)
    (η : Fin (T * (2 * bC)) → V → Bool) : V → BitString bC :=
  fun v j ↦ η ⟨s.1 * (2 * bC) + j.1, by
    have h1 : (s.1 + 1) * (2 * bC) ≤ T * (2 * bC) := Nat.mul_le_mul_right _ s.isLt
    have h2 : s.1 * (2 * bC) + j.1 < s.1 * (2 * bC) + 2 * bC := by omega
    linarith [Nat.add_mul s.1 1 (2 * bC)]⟩ v

/-- Phase 2 noise vector extracted from a full simulation noise schedule `η` at round `s`. -/
def roundPhase2Noise {V : Type*} {T bC : ℕ} (s : Fin T)
    (η : Fin (T * (2 * bC)) → V → Bool) : V → BitString bC :=
  fun v j ↦ η ⟨s.1 * (2 * bC) + bC + j.1, by
    have h1 : (s.1 + 1) * (2 * bC) ≤ T * (2 * bC) := Nat.mul_le_mul_right _ s.isLt
    have h2 : s.1 * (2 * bC) + bC + j.1 < s.1 * (2 * bC) + 2 * bC := by omega
    linarith [Nat.add_mul s.1 1 (2 * bC)]⟩ v

/-- Projection of simulation randomness and full noise onto round `s`'s `(r, η1, η2)` triple. -/
def roundSimProj {V : Type*} {T aC bC : ℕ} (s : Fin T)
    (q : (∀ _ : V, Fin T → BitString aC) × (Fin (T * (2 * bC)) → V → Bool)) :
    ((V → BitString aC) × (V → BitString bC)) × (V → BitString bC) :=
  ((fun v ↦ q.1 v s, roundPhase1Noise s q.2), roundPhase2Noise s q.2)

private theorem beepSim_randStrings {V : Type*} [Fintype V] {Input Output : V → Type*}
    {aD aC bC L : ℕ} (hbC : 0 < bC)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : BroadcastCongestProtocol V aD Input Output)
    (C : BitString aC → BitString bC) (D : BitString aD → BitString L)
    (dec : BitString L → BitString aD) (εVal : ℝ)
    (inp : ∀ v, Input v) (rBC : ∀ v, P.Rand v) (rSim : V → Fin P.rounds → BitString aC)
    (η : Fin (P.rounds * (2 * bC)) → V → Bool) :
    ∀ (k : ℕ) (hk : k ≤ P.rounds * (2 * bC)) (v : V),
      (execBeepingState G (beepSimProtocol hbC P C D dec εVal) inp
        (fun u ↦ (rBC u, rSim u)) η k hk v).randStrings = rSim v := by
  intro k
  induction k with
  | zero =>
    intro _ _v
    simp [beepSimProtocol]
  | succ k ih =>
    intro hk v
    rw [execBeepingState_succ, beepingStep_apply]
    dsimp only [beepSimProtocol, beepSimTransition]
    split_ifs
    · exact ih (Nat.le_of_succ_le hk) v
    · exact ih (Nat.le_of_succ_le hk) v
    · exact ih (Nat.le_of_succ_le hk) v

private theorem beepSim_phase1_inv {V : Type*} [Fintype V] [DecidableEq V]
    {Input Output : V → Type*} {aD aC bC L : ℕ} (hbC : 0 < bC)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : BroadcastCongestProtocol V aD Input Output)
    (C : BitString aC → BitString bC) (D : BitString aD → BitString L)
    (dec : BitString L → BitString aD) (εVal : ℝ)
    (inp : ∀ v, Input v) (rBC : ∀ v, P.Rand v) (rSim : V → Fin P.rounds → BitString aC)
    (η : Fin (P.rounds * (2 * bC)) → V → Bool)
    (s : Fin P.rounds) :
    let Q := beepSimProtocol hbC P C D dec εVal
    let base := s.1 * (2 * bC)
    have hbase : base ≤ P.rounds * (2 * bC) := Nat.mul_le_mul_right _ s.isLt.le
    ∀ (j : ℕ) (hj : j ≤ bC) (v : V),
      have hbj : base + j ≤ P.rounds * (2 * bC) := by
        have h1 : (s.1 + 1) * (2 * bC) ≤ P.rounds * (2 * bC) := Nat.mul_le_mul_right _ s.isLt
        dsimp only [base]
        linarith [Nat.add_mul s.1 1 (2 * bC)]
      (execBeepingState G Q inp (fun u ↦ (rBC u, rSim u)) η (base + j) hbj v).bcState =
        (execBeepingState G Q inp (fun u ↦ (rBC u, rSim u)) η base hbase v).bcState ∧
      ∀ i : Fin bC, i.1 < j →
        (execBeepingState G Q inp (fun u ↦ (rBC u, rSim u)) η (base + j) hbj v).buf1 i =
          (phase1Noiseless G C (fun u ↦ rSim u s) v + roundPhase1Noise s η v) i := by
  intro Q base hbase j
  induction j with
  | zero =>
    intro _ v
    refine ⟨rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ j ih =>
    intro hj v
    have hj_le : j ≤ bC := Nat.le_of_succ_le hj
    have hj_lt : j < bC := hj
    have hbj : base + (j + 1) ≤ P.rounds * (2 * bC) := by
      have h1 : (s.1 + 1) * (2 * bC) ≤ P.rounds * (2 * bC) := Nat.mul_le_mul_right _ s.isLt
      dsimp only [base]
      linarith [Nat.add_mul s.1 1 (2 * bC)]
    have hdiv : (base + j) / (2 * bC) = s.1 := by
      rw [Nat.add_div_of_dvd_right (dvd_mul_left (2 * bC) s.1),
        Nat.mul_div_cancel _ (by omega : 0 < 2 * bC), Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : (base + j) % (2 * bC) = j := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hs_eq : (⟨(base + j) / (2 * bC),
        Nat.div_lt_of_lt_mul (Nat.mul_comm P.rounds (2 * bC) ▸ hbj)⟩ : Fin P.rounds) = s :=
      Fin.ext hdiv
    have hstep : execBeepingState G Q inp (fun u ↦ (rBC u, rSim u)) η (base + (j + 1)) hbj v =
        beepingStep G Q ⟨base + j, hbj⟩
          (execBeepingState G Q inp (fun u ↦ (rBC u, rSim u)) η (base + j)
            (Nat.le_of_succ_le hbj))
          (η ⟨base + j, hbj⟩) v :=
      congrFun (execBeepingState_succ G Q inp (fun u ↦ (rBC u, rSim u)) η (base + j) hbj) v
    have hact : ∀ u : V,
        Q.action u ⟨base + j, hbj⟩
          (execBeepingState G Q inp (fun u ↦ (rBC u, rSim u)) η (base + j)
            (Nat.le_of_succ_le hbj) u) =
          C (rSim u s) ⟨j, hj_lt⟩ := by
      intro u
      change beepSimAction hbC P C D u ⟨base + j, hbj⟩ _ = _
      unfold beepSimAction
      simp only [hmod, hj_lt, ↓reduceDIte]
      rw [hs_eq, beepSim_randStrings hbC G P C D dec εVal inp rBC rSim η]
    dsimp only
    rw [hstep, beepingStep_apply]
    simp only [hact]
    change (beepSimTransition hbC P C dec εVal v ⟨base + j, hbj⟩ _ _).bcState = _ ∧
      ∀ i : Fin bC, i.1 < j + 1 →
        (beepSimTransition hbC P C dec εVal v ⟨base + j, hbj⟩ _ _).buf1 i = _
    unfold beepSimTransition
    simp only [hmod, hj_lt, ↓reduceDIte]
    refine ⟨(ih hj_le v).1, fun i hi ↦ ?_⟩
    by_cases hij : i = ⟨j, hj_lt⟩
    · subst hij
      rw [Function.update_self, noisyHeard_eq_xor, ← phase1Noiseless_eq_noiselessHeard]
      rfl
    · rw [Function.update_of_ne hij]
      have hilt : i.1 < j := by
        have hne : i.1 ≠ j := fun h ↦ hij (Fin.ext h)
        omega
      exact (ih hj_le v).2 i hilt

private theorem beepSim_phase2_inv {V : Type*} [Fintype V] [DecidableEq V]
    {Input Output : V → Type*} {aD aC bC L : ℕ} (hbC : 0 < bC)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : BroadcastCongestProtocol V aD Input Output)
    (C : BitString aC → BitString bC) (D : BitString aD → BitString L)
    (dec : BitString L → BitString aD) (εVal : ℝ)
    (inp : ∀ v, Input v) (rBC : ∀ v, P.Rand v) (rSim : V → Fin P.rounds → BitString aC)
    (η : Fin (P.rounds * (2 * bC)) → V → Bool)
    (s : Fin P.rounds) :
    let Q := beepSimProtocol hbC P C D dec εVal
    let base := s.1 * (2 * bC)
    have hbase : base ≤ P.rounds * (2 * bC) := Nat.mul_le_mul_right _ s.isLt.le
    let stStart := execBeepingState G Q inp (fun u ↦ (rBC u, rSim u)) η base hbase
    let m : V → BitString aD := fun u ↦ P.broadcast u s (stStart u).bcState
    ∀ (j : ℕ) (hj : j < bC) (v : V),
      have hbj : base + bC + j ≤ P.rounds * (2 * bC) := by
        have h1 : (s.1 + 1) * (2 * bC) ≤ P.rounds * (2 * bC) := Nat.mul_le_mul_right _ s.isLt
        dsimp only [base]
        linarith [Nat.add_mul s.1 1 (2 * bC)]
      (execBeepingState G Q inp (fun u ↦ (rBC u, rSim u)) η (base + bC + j) hbj v).bcState =
        (stStart v).bcState ∧
      (execBeepingState G Q inp (fun u ↦ (rBC u, rSim u)) η (base + bC + j) hbj v).buf1 =
        phase1Noiseless G C (fun u ↦ rSim u s) v + roundPhase1Noise s η v ∧
      ∀ i : Fin bC, i.1 < j →
        (execBeepingState G Q inp (fun u ↦ (rBC u, rSim u)) η (base + bC + j) hbj v).buf2 i =
          (phase2Noiseless G C D (fun u ↦ rSim u s) m v + roundPhase2Noise s η v) i := by
  intro Q base hbase stStart m j
  induction j with
  | zero =>
    intro _ v
    have hp1 := beepSim_phase1_inv hbC G P C D dec εVal inp rBC rSim η s bC le_rfl v
    refine ⟨hp1.1, funext fun i ↦ hp1.2 i i.isLt, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ j ih =>
    intro hj v
    have hj_lt : j < bC := Nat.lt_of_succ_lt hj
    have hbj : base + bC + (j + 1) ≤ P.rounds * (2 * bC) := by
      have h1 : (s.1 + 1) * (2 * bC) ≤ P.rounds * (2 * bC) := Nat.mul_le_mul_right _ s.isLt
      dsimp only [base]
      linarith [Nat.add_mul s.1 1 (2 * bC)]
    have hdiv : (base + bC + j) / (2 * bC) = s.1 := by
      have hrew : base + bC + j = s.1 * (2 * bC) + (bC + j) := by dsimp only [base]; omega
      rw [hrew, Nat.add_div_of_dvd_right (dvd_mul_left (2 * bC) s.1),
        Nat.mul_div_cancel _ (by omega : 0 < 2 * bC), Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : (base + bC + j) % (2 * bC) = bC + j := by
      have hrew : base + bC + j = s.1 * (2 * bC) + (bC + j) := by dsimp only [base]; omega
      rw [hrew, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hnotlt : ¬ (bC + j < bC) := by omega
    have hlt2 : bC + j + 1 < 2 * bC := by omega
    have hs_eq : (⟨(base + bC + j) / (2 * bC),
        Nat.div_lt_of_lt_mul (Nat.mul_comm P.rounds (2 * bC) ▸ hbj)⟩ : Fin P.rounds) = s :=
      Fin.ext hdiv
    have hstep : execBeepingState G Q inp (fun u ↦ (rBC u, rSim u)) η (base + bC + (j + 1)) hbj v =
        beepingStep G Q ⟨base + bC + j, hbj⟩
          (execBeepingState G Q inp (fun u ↦ (rBC u, rSim u)) η (base + bC + j)
            (Nat.le_of_succ_le hbj))
          (η ⟨base + bC + j, hbj⟩) v :=
      congrFun
        (execBeepingState_succ G Q inp (fun u ↦ (rBC u, rSim u)) η (base + bC + j) hbj) v
    have hact : ∀ u : V,
        Q.action u ⟨base + bC + j, hbj⟩
          (execBeepingState G Q inp (fun u ↦ (rBC u, rSim u)) η (base + bC + j)
            (Nat.le_of_succ_le hbj) u) =
          combinedCode C D (rSim u s) (m u) ⟨j, hj_lt⟩ := by
      intro u
      change beepSimAction hbC P C D u ⟨base + bC + j, hbj⟩ _ = _
      unfold beepSimAction
      simp only [hmod, hnotlt, ↓reduceDIte]
      rw [hs_eq, beepSim_randStrings hbC G P C D dec εVal inp rBC rSim η, (ih hj_lt u).1]
      congr 1
      exact Fin.ext (by dsimp; omega)
    dsimp only
    rw [hstep, beepingStep_apply]
    simp only [hact]
    change (beepSimTransition hbC P C dec εVal v ⟨base + bC + j, hbj⟩ _ _).bcState = _ ∧
      (beepSimTransition hbC P C dec εVal v ⟨base + bC + j, hbj⟩ _ _).buf1 = _ ∧
      ∀ i : Fin bC, i.1 < j + 1 →
        (beepSimTransition hbC P C dec εVal v ⟨base + bC + j, hbj⟩ _ _).buf2 i = _
    unfold beepSimTransition
    simp only [hmod, hnotlt, ↓reduceDIte, hlt2, ↓reduceIte]
    refine ⟨(ih hj_lt v).1, (ih hj_lt v).2.1, fun i hi ↦ ?_⟩
    have hidx : (⟨bC + j - bC, by omega⟩ : Fin bC) = ⟨j, hj_lt⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]
    by_cases hij : i = ⟨j, hj_lt⟩
    · subst hij
      rw [Function.update_self, noisyHeard_eq_xor, ← phase2Noiseless_eq_noiselessHeard]
      rfl
    · rw [Function.update_of_ne hij]
      have hilt : i.1 < j := by
        have hne : i.1 ≠ j := fun h ↦ hij (Fin.ext h)
        omega
      exact (ih hj_lt v).2.2 i hilt

/-- Single simulated round transition of `beepSimProtocol` across `2 * bC` noisy beeping rounds. -/
theorem beepSim_round_step {V : Type*} [Fintype V] [DecidableEq V]
    {Input Output : V → Type*} {aD aC bC L : ℕ} (hbC : 0 < bC)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : BroadcastCongestProtocol V aD Input Output)
    (C : BitString aC → BitString bC) (D : BitString aD → BitString L)
    (dec : BitString L → BitString aD) (εVal : ℝ)
    (inp : ∀ v, Input v) (rBC : ∀ v, P.Rand v) (rSim : V → Fin P.rounds → BitString aC)
    (η : Fin (P.rounds * (2 * bC)) → V → Bool)
    (s : Fin P.rounds) (v : V) :
    let Q := beepSimProtocol hbC P C D dec εVal
    let base := s.1 * (2 * bC)
    have hbase : base ≤ P.rounds * (2 * bC) := Nat.mul_le_mul_right _ s.isLt.le
    have hnext : (s.1 + 1) * (2 * bC) ≤ P.rounds * (2 * bC) := Nat.mul_le_mul_right _ s.isLt
    let stStart := execBeepingState G Q inp (fun u ↦ (rBC u, rSim u)) η base hbase
    let m : V → BitString aD := fun u ↦ P.broadcast u s (stStart u).bcState
    let Rtilde := phase1Decode C εVal L
      (phase1Noiseless G C (fun u ↦ rSim u s) v + roundPhase1Noise s η v)
    let yTilde := phase2Noiseless G C D (fun u ↦ rSim u s) m v + roundPhase2Noise s η v
    (execBeepingState G Q inp (fun u ↦ (rBC u, rSim u)) η ((s.1 + 1) * (2 * bC)) hnext v).bcState =
      P.transition v s (stStart v).bcState
        (phase2DecodeStrictNeighbors C dec Rtilde (rSim v s) yTilde) := by
  intro Q base hbase hnext stStart m Rtilde yTilde
  have hlast_eq : (s.1 + 1) * (2 * bC) = base + bC + (bC - 1) + 1 := by
    have := Nat.add_mul s.1 1 (2 * bC)
    dsimp only [base]
    omega
  have hprev_lt : bC - 1 < bC := by omega
  have hbj : base + bC + (bC - 1) + 1 ≤ P.rounds * (2 * bC) := hlast_eq ▸ hnext
  have hp2 := beepSim_phase2_inv hbC G P C D dec εVal inp rBC rSim η s (bC - 1) hprev_lt
  have hdiv : (base + bC + (bC - 1)) / (2 * bC) = s.1 := by
    have hrew : base + bC + (bC - 1) = s.1 * (2 * bC) + (2 * bC - 1) := by dsimp only [base]; omega
    rw [hrew, Nat.add_div_of_dvd_right (dvd_mul_left (2 * bC) s.1),
      Nat.mul_div_cancel _ (by omega : 0 < 2 * bC), Nat.div_eq_of_lt (by omega), add_zero]
  have hmod : (base + bC + (bC - 1)) % (2 * bC) = 2 * bC - 1 := by
    have hrew : base + bC + (bC - 1) = s.1 * (2 * bC) + (2 * bC - 1) := by dsimp only [base]; omega
    rw [hrew, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hnotlt : ¬ (2 * bC - 1 < bC) := by omega
  have hnotlt2 : ¬ (2 * bC - 1 + 1 < 2 * bC) := by omega
  have hs_eq : (⟨(base + bC + (bC - 1)) / (2 * bC),
      Nat.div_lt_of_lt_mul (Nat.mul_comm P.rounds (2 * bC) ▸ hbj)⟩ : Fin P.rounds) = s :=
    Fin.ext hdiv
  have hact : ∀ u : V,
      Q.action u ⟨base + bC + (bC - 1), hbj⟩
        (execBeepingState G Q inp (fun u ↦ (rBC u, rSim u)) η (base + bC + (bC - 1))
          (Nat.le_of_succ_le hbj) u) =
        combinedCode C D (rSim u s) (m u) ⟨bC - 1, hprev_lt⟩ := by
    intro u
    change beepSimAction hbC P C D u ⟨base + bC + (bC - 1), hbj⟩ _ = _
    unfold beepSimAction
    simp only [hmod, hnotlt, ↓reduceDIte]
    rw [hs_eq, beepSim_randStrings hbC G P C D dec εVal inp rBC rSim η, (hp2 u).1]
    congr 1
    exact Fin.ext (by dsimp; omega)
  have hstate_eq :
      execBeepingState G Q inp (fun u ↦ (rBC u, rSim u)) η ((s.1 + 1) * (2 * bC)) hnext =
      execBeepingState G Q inp (fun u ↦ (rBC u, rSim u)) η (base + bC + (bC - 1) + 1) hbj := by
    congr 1
  rw [hstate_eq, execBeepingState_succ, beepingStep_apply]
  simp only [hact]
  change (beepSimTransition hbC P C dec εVal v ⟨base + bC + (bC - 1), hbj⟩ _ _).bcState = _
  unfold beepSimTransition
  simp only [hmod, hnotlt, ↓reduceDIte, hnotlt2, ↓reduceIte]
  rw [hs_eq, beepSim_randStrings hbC G P C D dec εVal inp rBC rSim η, (hp2 v).1, (hp2 v).2.1]
  have hbuf2_eq :
      Function.update
        (execBeepingState G Q inp (fun u ↦ (rBC u, rSim u)) η (base + bC + (bC - 1))
          (Nat.le_of_succ_le hbj) v).buf2
        ⟨2 * bC - 1 - bC, by omega⟩
        (noisyHeard G (fun u ↦ combinedCode C D (rSim u s) (m u) ⟨bC - 1, hprev_lt⟩)
          (η ⟨base + bC + (bC - 1), hbj⟩) v) = yTilde := by
    funext i
    have hidx : (⟨2 * bC - 1 - bC, by omega⟩ : Fin bC) = ⟨bC - 1, hprev_lt⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]
    by_cases hi : i = ⟨bC - 1, hprev_lt⟩
    · subst hi
      rw [Function.update_self, noisyHeard_eq_xor, ← phase2Noiseless_eq_noiselessHeard]
      rfl
    · rw [Function.update_of_ne hi]
      have hilt : i.1 < bC - 1 := by
        have hne : i.1 ≠ bC - 1 := fun h ↦ hi (Fin.ext h)
        omega
      exact (hp2 v).2.2 i hilt
  rw [hbuf2_eq]

/-- If every simulated round `s` decodes the true `Broadcast CONGEST` neighbor messages accurately,
then `beepSimProtocol` produces the exact same output as `P`. -/
theorem execBeepingWithNoise_beepSimProtocol_eq {V : Type*} [Fintype V] [DecidableEq V]
    {Input Output : V → Type*} {aD aC bC L : ℕ} (hbC : 0 < bC)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : BroadcastCongestProtocol V aD Input Output)
    (C : BitString aC → BitString bC) (D : BitString aD → BitString L)
    (dec : BitString L → BitString aD) (εVal : ℝ)
    (inp : ∀ v, Input v) (rBC : ∀ v, P.Rand v) (rSim : V → Fin P.rounds → BitString aC)
    (η : Fin (P.rounds * (2 * bC)) → V → Bool)
    (hgood : ∀ (s : Fin P.rounds) (v : V),
      let m := fun u ↦ P.broadcast u s (execBroadcastCongestState G P inp rBC s.1 s.isLt.le u)
      let Rtilde := phase1Decode C εVal L
        (phase1Noiseless G C (fun u ↦ rSim u s) v + roundPhase1Noise s η v)
      let yTilde := phase2Noiseless G C D (fun u ↦ rSim u s) m v + roundPhase2Noise s η v
      phase2DecodeStrictNeighbors C dec Rtilde (rSim v s) yTilde =
        (G.neighborFinset v).val.map m) :
    execBeepingWithNoise G (beepSimProtocol hbC P C D dec εVal) inp
      (fun u ↦ (rBC u, rSim u)) η = execBroadcastCongest G P inp rBC := by
  let Q := beepSimProtocol hbC P C D dec εVal
  have hst : ∀ (k : ℕ) (hk : k ≤ P.rounds) (v : V),
      (execBeepingState G Q inp (fun u ↦ (rBC u, rSim u)) η
        (k * (2 * bC)) (Nat.mul_le_mul_right _ hk) v).bcState =
        execBroadcastCongestState G P inp rBC k hk v := by
    intro k
    induction k with
    | zero =>
      intro _ _v
      simp [Q, beepSimProtocol]
    | succ k ih =>
      intro hk v
      let s : Fin P.rounds := ⟨k, hk⟩
      have hstep := beepSim_round_step hbC G P C D dec εVal inp rBC rSim η s v
      have hm_eq : (fun u ↦ P.broadcast u s
          (execBeepingState G Q inp (fun u ↦ (rBC u, rSim u)) η
            (k * (2 * bC)) (Nat.mul_le_mul_right _ s.isLt.le) u).bcState) =
          (fun u ↦ P.broadcast u s (execBroadcastCongestState G P inp rBC k s.isLt.le u)) := by
        funext u
        rw [ih s.isLt.le u]
      dsimp only [s] at hstep
      rw [hstep, hm_eq, ih s.isLt.le v, hgood s v, execBroadcastCongestState_succ,
        broadcastCongestStep_apply]
  funext v
  rw [execBeepingWithNoise_apply, execBroadcastCongest_apply]
  exact congrArg (P.output v) (hst P.rounds le_rfl v)

/-- Marginal distribution of `roundSimProj s` under uniform simulation randomness and independent
beeping noise equals `fullRoundJointPMF V aC bC ε`. -/
theorem roundSimProj_map_eq_fullRoundJointPMF {V : Type*} [Fintype V] [DecidableEq V]
    {T aC bC : ℕ} (ε : I) (s : Fin T) :
    ((Cslib.Probability.PMF.uniformOfFintype (∀ _ : V, Fin T → BitString aC)).bind fun rSim ↦
        (beepingNoisePMF V (T * (2 * bC)) ε).map (rSim, ·)).map (roundSimProj s) =
      fullRoundJointPMF V aC bC ε := by
  have hr_marg :
      (Cslib.Probability.PMF.uniformOfFintype (∀ _ : V, Fin T → BitString aC)).map
          (fun rSim v ↦ rSim v s) =
        Cslib.Probability.PMF.uniformOfFintype (V → BitString aC) := by
    let eFlip : (∀ _ : V, Fin T → BitString aC) ≃ (Fin T × V → BitString aC) :=
      { toFun := fun f p ↦ f p.2 p.1
        invFun := fun g v t ↦ g (t, v)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let emb : V ↪ Fin T × V := ⟨fun v ↦ (s, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have h1 : (Cslib.Probability.PMF.uniformOfFintype (∀ _ : V, Fin T → BitString aC)).map eFlip =
        Cslib.Probability.PMF.uniformOfFintype (Fin T × V → BitString aC) := by
      ext g
      rw [PMF.map_apply, tsum_eq_single (eFlip.symm g)]
      · simp [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_congr eFlip]
      · intro f hf
        exact ite_eq_right fun h ↦ hf (by rw [h, eFlip.symm_apply_apply])
    have hcomp : (fun (rSim : ∀ _ : V, Fin T → BitString aC) (v : V) ↦ rSim v s) =
        (fun g v ↦ g (emb v)) ∘ eFlip := rfl
    rw [hcomp, ← PMF.map_comp, h1,
      Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := BitString aC) emb]
  let μB : PMF (V → BitString bC) := Cslib.Probability.PMF.pi fun _ : V ↦ bscNoise (ι := Fin bC) ε
  have hn_marg :
      (beepingNoisePMF V (T * (2 * bC)) ε).map
          (fun η ↦ (roundPhase1Noise s η, roundPhase2Noise s η)) =
        μB.bind (fun η1 ↦ μB.map (η1, ·)) := by
    let embN : (Bool × Fin bC) ↪ Fin (T * (2 * bC)) :=
      ⟨fun p ↦ if p.1 then
          ⟨s.1 * (2 * bC) + bC + p.2.1, by
            have h1 : (s.1 + 1) * (2 * bC) ≤ T * (2 * bC) := Nat.mul_le_mul_right _ s.isLt
            have h2 : s.1 * (2 * bC) + bC + p.2.1 < s.1 * (2 * bC) + 2 * bC := by omega
            linarith [Nat.add_mul s.1 1 (2 * bC)]⟩
        else
          ⟨s.1 * (2 * bC) + p.2.1, by
            have h1 : (s.1 + 1) * (2 * bC) ≤ T * (2 * bC) := Nat.mul_le_mul_right _ s.isLt
            have h2 : s.1 * (2 * bC) + p.2.1 < s.1 * (2 * bC) + 2 * bC := by omega
            linarith [Nat.add_mul s.1 1 (2 * bC)]⟩,
        fun p₁ p₂ h ↦ by
          rcases p₁ with ⟨b₁, j₁⟩
          rcases p₂ with ⟨b₂, j₂⟩
          cases b₁ <;> cases b₂ <;> simp at h
          · exact Prod.ext rfl (Fin.ext (by omega))
          · omega
          · omega
          · exact Prod.ext rfl (Fin.ext (by omega))⟩
    let eSwap : (Bool × Fin bC → V → Bool) ≃ (V → BitString bC) × (V → BitString bC) :=
      { toFun := fun g ↦ (fun v j ↦ g (false, j) v, fun v j ↦ g (true, j) v)
        invFun := fun q p v ↦ if p.1 then q.2 v p.2 else q.1 v p.2
        left_inv := fun g ↦ by
          funext ⟨b, j⟩ v
          cases b <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hcomp : (fun η : Fin (T * (2 * bC)) → V → Bool ↦
          (roundPhase1Noise s η, roundPhase2Noise s η)) =
        eSwap ∘ (fun η p ↦ η (embN p)) := by
      funext η
      rfl
    rw [hcomp, ← PMF.map_comp]
    have hpi := pi_map_comp_embedding (p := bscNoise (ι := V) ε) embN
    have hbn : (beepingNoisePMF V (T * (2 * bC)) ε) =
        Cslib.Probability.PMF.pi (fun _ : Fin (T * (2 * bC)) ↦ bscNoise (ι := V) ε) := by
      ext η
      rw [beepingNoisePMF_apply, Cslib.Probability.PMF.pi_apply]
    rw [hbn, hpi]
    ext ⟨η1, η2⟩
    rw [PMF.map_apply, tsum_eq_single (eSwap.symm (η1, η2))]
    · simp only [↓reduceIte, eSwap.apply_symm_apply]
      rw [Cslib.Probability.PMF.pi_apply, Fintype.prod_prod_type, Fintype.prod_bool]
      have hfactor : ∀ (η : V → BitString bC),
          ∏ j : Fin bC, bscNoise (ι := V) ε (fun v ↦ η v j) = μB η := by
        intro η
        simp only [μB, Cslib.Probability.PMF.pi_apply, bscNoise_eq_pi]
        exact Finset.prod_comm
      have hL : (∏ x : Fin bC, bscNoise (ι := V) ε (eSwap.symm (η1, η2) (true, x))) *
          (∏ x : Fin bC, bscNoise (ι := V) ε (eSwap.symm (η1, η2) (false, x))) =
          μB η1 * μB η2 := by
        have h1 : (∏ x : Fin bC, bscNoise (ι := V) ε (eSwap.symm (η1, η2) (false, x))) = μB η1 :=
          hfactor η1
        have h2 : (∏ x : Fin bC, bscNoise (ι := V) ε (eSwap.symm (η1, η2) (true, x))) = μB η2 :=
          hfactor η2
        rw [h1, h2, mul_comm]
      rw [hL]
      symm
      simp only [PMF.bind_apply, PMF.map_apply]
      rw [tsum_eq_single η1]
      · rw [tsum_eq_single η2]
        · simp
        · intro η' hη'
          simp [Ne.symm hη']
      · intro η' hη'
        simp [Ne.symm hη']
    · intro g hg
      exact ite_eq_right fun h ↦ hg (by rw [h, eSwap.symm_apply_apply])
  have hrewrite :
      ((Cslib.Probability.PMF.uniformOfFintype (∀ _ : V, Fin T → BitString aC)).bind fun rSim ↦
          (beepingNoisePMF V (T * (2 * bC)) ε).map (rSim, ·)).map (roundSimProj s) =
        ((Cslib.Probability.PMF.uniformOfFintype (∀ _ : V, Fin T → BitString aC)).map
            (fun rSim v ↦ rSim v s)).bind fun r ↦
          ((beepingNoisePMF V (T * (2 * bC)) ε).map
              (fun η ↦ (roundPhase1Noise s η, roundPhase2Noise s η))).map
            (fun q ↦ ((r, q.1), q.2)) := by
    rw [PMF.map_bind, PMF.bind_map]
    congr 1
    funext rSim
    dsimp only [Function.comp_apply]
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  rw [hrewrite, hr_marg, hn_marg]
  ext ⟨⟨r, η1⟩, η2⟩
  rw [fullRoundJointPMF_apply]
  simp only [PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single r]
  · rw [tsum_eq_single (η1, η2)]
    · simp only [↓reduceIte, mul_assoc]
      congr 1
      rw [tsum_eq_single η1]
      · rw [tsum_eq_single η2]
        · simp [μB]
        · intro η' hη'
          simp [Ne.symm hη']
      · intro η' hη'
        simp [Ne.symm hη']
    · intro q hq
      have hne : ¬ (η1 = q.1 ∧ η2 = q.2) := fun h ↦ hq (Prod.ext h.1.symm h.2.symm)
      simp [hne]
  · intro r' hr'
    simp [Ne.symm hr']

end BeepSim

/-! ### Theorem `thm:main` (`main.tex:459`) -/

section MainTheorem

/-- Explicit constant $c_\varepsilon$ sufficient for simulating any $T \le n^d$-round
`Broadcast CONGEST` protocol with $\gamma \lceil \log_2 n \rceil$-bit messages ($\gamma \ge 1$)
under BSC noise rate $\varepsilon \in [0, 1/2)$. -/
noncomputable def simConst (ε : ℝ) (γ d : ℕ) : ℕ :=
  max (cEpsThreshold ε) (d + γ + 8)

theorem cEpsThreshold_le_simConst (ε : ℝ) (γ d : ℕ) :
    cEpsThreshold ε ≤ simConst ε γ d :=
  le_max_left _ _

/-- **Theorem `thm:main`** (`main.tex:459`): any $T \le n^d$-round `Broadcast CONGEST` protocol `P`
with $\gamma \lceil \log_2 n \rceil$-bit messages ($\gamma \ge 1$) can be simulated in the noisy
beeping model (with flip probability $\varepsilon \in [0, 1/2)$) by a single oblivious protocol `Q`
running in at most $2 c_\varepsilon^3 \gamma (\Delta + 1) \lceil \log_2 n \rceil T = O(T \Delta
\log n)$ rounds, producing the exact same output as `P` (under a randomness coupling `proj`) with
probability at least $1 - n^{-2}$ for every graph `G` of maximum degree at most `Δ` and every input
`inp`, and hence preserving every output event `S` up to additive loss $n^{-2}$. -/
theorem thm_main.{uV, uI, uO, uS, uR} {V : Type uV} [Fintype V] [DecidableEq V]
    {Input : V → Type uI} {Output : V → Type uO}
    {Δ γ d : ℕ} {ε : I} (hε : (ε : ℝ) < 1 / 2)
    (hn : 1 ≤ Fintype.card V) (hγ : 1 ≤ γ)
    (P : BroadcastCongestProtocol.{uV, uI, uO, uS, uR} V
      (γ * Nat.clog 2 (Fintype.card V)) Input Output)
    (hT : P.rounds ≤ (Fintype.card V) ^ d) :
    ∃ (Q : BeepingProtocol.{uV, uI, uO, uS, uR} V Input Output) (proj : ∀ v, Q.Rand v → P.Rand v),
      Q.rounds ≤ 2 * (simConst (ε : ℝ) γ d) ^ 3 * γ * (Δ + 1) *
          Nat.clog 2 (Fintype.card V) * P.rounds ∧
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v : V, G.degree v ≤ Δ) →
        ∀ (inp : ∀ v, Input v),
          1 - (Fintype.card V : ℝ) ^ (-2 : ℤ) ≤
            ∑ r : ∀ v, Q.Rand v,
              ((Cslib.Probability.PMF.uniformOfFintype (∀ v, Q.Rand v)) r).toReal *
                ((beepingNoisePMF V Q.rounds ε).toOuterMeasure
                  {η | execBeepingWithNoise G Q inp r η =
                    execBroadcastCongest G P inp (fun v ↦ proj v (r v))}).toReal ∧
          ∀ S : Set (∀ v, Output v),
            ((runBroadcastCongest G P inp).toOuterMeasure S).toReal -
                (Fintype.card V : ℝ) ^ (-2 : ℤ) ≤
              ((runNoisyBeeping G Q ε inp).toOuterMeasure S).toReal := by
  classical
  let n := Fintype.card V
  let ℓ := Nat.clog 2 n
  let cε := simConst (ε : ℝ) γ d
  -- Case 1: `n = 1` (edgeless graph; 0-round local simulation is exact).
  by_cases hn1 : n = 1
  · refine ⟨localEmptySimProtocol P, fun _ r ↦ r, ?_, ?_⟩
    · simp
    · intro G _ _ inp
      have hEmpty : ∀ v : V, G.neighborFinset v = ∅ := by
        intro v
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        have hne : v ≠ u := G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v u).mp hu)
        have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact hne (Subsingleton.elim v u)
      have hexec : ∀ r η,
          execBeepingWithNoise G (localEmptySimProtocol P) inp r η =
            execBroadcastCongest G P inp r := fun r η ↦
        execBeepingWithNoise_localEmptySimProtocol G hEmpty P inp r η
      constructor
      · have h1 : (1 : ℝ) - (n : ℝ) ^ (-2 : ℤ) = 0 := by
          rw [hn1, Nat.cast_one, one_zpow, sub_self]
        rw [h1]
        exact Finset.sum_nonneg fun _ _ ↦
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      · intro S
        rw [runNoisyBeeping_toOuterMeasure_toReal, runBroadcastCongest_toOuterMeasure_toReal]
        have huniv : ((beepingNoisePMF V 0 ε).toOuterMeasure Set.univ).toReal = 1 := by
          rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
          simp [beepingNoisePMF_apply]
        have hempty : ((beepingNoisePMF V 0 ε).toOuterMeasure ∅).toReal = 0 := by
          rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
          simp
        have hle : ((Cslib.Probability.PMF.uniformOfFintype (∀ v, P.Rand v)).toOuterMeasure
            {r | execBroadcastCongest G P inp r ∈ S}).toReal =
            ∑ r : ∀ v, P.Rand v,
              ((Cslib.Probability.PMF.uniformOfFintype (∀ v, P.Rand v)) r).toReal *
                ((beepingNoisePMF V 0 ε).toOuterMeasure
                  {η | execBeepingWithNoise G (localEmptySimProtocol P) inp r η ∈ S}).toReal := by
          rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp_rw [hexec r]
          by_cases hr : execBroadcastCongest G P inp r ∈ S
          · simp only [Set.mem_ofPred_eq, hr, ↓reduceIte, mul_one, Set.ofPred_true, huniv]
          · simp only [Set.mem_ofPred_eq, hr, ↓reduceIte, mul_zero, Set.ofPred_false, hempty]
        have hpos : (0 : ℝ) ≤ (n : ℝ) ^ (-2 : ℤ) := by positivity
        linarith
  -- Case 2: `n ≥ 2`, so `ℓ ≥ 1` and `bC > 0`.
  have hn2 : 2 ≤ n := by omega
  have hℓ1 : 1 ≤ ℓ := Nat.clog_pos (by omega) hn2
  have hcε_thresh : cEpsThreshold (ε : ℝ) ≤ cε := cEpsThreshold_le_simConst _ _ _
  have hcε108 : 108 ≤ cε := (le_cEpsThreshold_108 _).trans hcε_thresh
  have hcε_pos : 0 < cε := by omega
  let Δ' := min Δ (n - 1)
  have hΔ'n : Δ' + 1 ≤ n := by omega
  have hΔ'le : Δ' ≤ Δ := min_le_left _ _
  let aD := γ * ℓ
  let aC := cε * γ * ℓ
  let L := cε * aC
  let bC := cε ^ 2 * (Δ' + 1) * aC
  have hbC_pos : 0 < bC := by
    have haC_pos : 0 < aC := Nat.mul_pos (Nat.mul_pos hcε_pos (by omega)) hℓ1
    exact Nat.mul_pos (Nat.mul_pos (pow_pos hcε_pos 2) (Nat.succ_pos _)) haC_pos
  obtain ⟨C, hC⟩ := exists_beepCode (a := aC) (k := Δ' + 1) (c := cε) (Nat.succ_pos _) hcε_pos
  have hcD : 12 * (1 - 2 * (1 / 3 : ℝ)) ^ (-2 : ℤ) ≤ ((cε * cε : ℕ) : ℝ) := by
    have h1 : 12 * (1 - 2 * (1 / 3 : ℝ)) ^ (-2 : ℤ) = 108 := by norm_num
    rw [h1]
    have hnat : 108 ≤ cε * cε := by nlinarith
    exact_mod_cast hnat
  obtain ⟨D₀, hD₀⟩ := exists_distanceCode (a := aD) (cδ := cε * cε) (δ := 1 / 3)
    (by norm_num) hcD
  have hL_eq : cε * cε * aD = L := by simp only [L, aC, aD]; ring
  let D : BitString aD → BitString L := fun m i ↦ D₀ m (Fin.cast hL_eq.symm i)
  have hD : IsDistanceCode aD (1 / 3 : ℝ) L D := by
    refine isDistanceCode_of_forall fun m₁ m₂ hm ↦ ?_
    have h1 := hD₀.le_hammingDist hm
    have hdist_eq : hammingDist (D m₁) (D m₂) = hammingDist (D₀ m₁) (D₀ m₂) := by
      simp only [hammingDist, D]
      refine Finset.card_bij (fun i _ ↦ Fin.cast hL_eq.symm i) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h
        exact (Fin.cast_inj _).mp h
      · intro j hj
        refine ⟨Fin.cast hL_eq j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        simpa using (Finset.mem_filter.mp hj).2
    rw [hdist_eq, ← hL_eq]
    exact h1
  obtain ⟨dec, hdec⟩ := Cslib.BitString.exists_isNearestDecoder D
  let Q := beepSimProtocol hbC_pos P C D dec (ε : ℝ)
  refine ⟨Q, fun _ r ↦ r.1, ?_, ?_⟩
  · have h1 : Q.rounds = 2 * cε ^ 3 * γ * (Δ' + 1) * ℓ * P.rounds := by
      change P.rounds * (2 * bC) = _
      simp only [bC, aC]
      ring
    rw [h1]
    have hstep : 2 * cε ^ 3 * γ * (Δ' + 1) ≤ 2 * cε ^ 3 * γ * (Δ + 1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right hΔ'le 1)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hstep)
  · intro G _ hΔ inp
    have hΔ' : ∀ v : V, G.degree v ≤ Δ' := by
      intro v
      refine le_min (hΔ v) ?_
      have hlt := G.degree_lt_card_verts v
      omega
    let eR : (∀ v : V, Q.Rand v) ≃
        (∀ v : V, P.Rand v) × (∀ _ : V, Fin P.rounds → BitString aC) :=
      { toFun := fun r ↦ (fun v ↦ (r v).1, fun v ↦ (r v).2)
        invFun := fun q v ↦ (q.1 v, q.2 v)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let μBC := Cslib.Probability.PMF.uniformOfFintype (∀ v : V, P.Rand v)
    let μSim := Cslib.Probability.PMF.uniformOfFintype (∀ _ : V, Fin P.rounds → BitString aC)
    let μQ := Cslib.Probability.PMF.uniformOfFintype (∀ v : V, Q.Rand v)
    let μN := beepingNoisePMF V (P.rounds * (2 * bC)) ε
    have hcard_eR : (Fintype.card (∀ v : V, Q.Rand v) : ℝ) =
        (Fintype.card (∀ v : V, P.Rand v) : ℝ) *
          (Fintype.card (∀ _ : V, Fin P.rounds → BitString aC) : ℝ) := by
      rw [← Nat.cast_mul, ← Fintype.card_prod]
      exact_mod_cast Fintype.card_congr eR
    have hμQ_eq : ∀ rBC rSim,
        (μQ (eR.symm (rBC, rSim))).toReal = (μBC rBC).toReal * (μSim rSim).toReal := by
      intro rBC rSim
      simp only [μQ, μBC, μSim, Cslib.Probability.PMF.uniformOfFintype_apply,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_eR, mul_inv]
    have hfail_rBC : ∀ rBC : ∀ v, P.Rand v,
        ∑ rSim : ∀ _ : V, Fin P.rounds → BitString aC,
          (μSim rSim).toReal *
            (μN.toOuterMeasure {η | execBeepingWithNoise G Q inp (eR.symm (rBC, rSim)) η ≠
              execBroadcastCongest G P inp rBC}).toReal ≤
          (n : ℝ) ^ (-2 : ℤ) := by
      intro rBC
      let μJoint := μSim.bind fun rSim ↦ μN.map (rSim, ·)
      let Fail : Set ((∀ _ : V, Fin P.rounds → BitString aC) ×
          (Fin (P.rounds * (2 * bC)) → V → Bool)) :=
        {q | execBeepingWithNoise G Q inp (eR.symm (rBC, q.1)) q.2 ≠
          execBroadcastCongest G P inp rBC}
      have hbind : (μJoint.toOuterMeasure Fail).toReal =
          ∑ rSim : ∀ _ : V, Fin P.rounds → BitString aC,
            (μSim rSim).toReal *
              (μN.toOuterMeasure {η | execBeepingWithNoise G Q inp (eR.symm (rBC, rSim)) η ≠
                execBroadcastCongest G P inp rBC}).toReal := by
        rw [PMF.toOuterMeasure_bind_apply, tsum_fintype,
          ENNReal.toReal_sum fun rSim _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
        refine Finset.sum_congr rfl fun rSim _ ↦ ?_
        rw [ENNReal.toReal_mul, PMF.toOuterMeasure_map_apply]
        congr 2
      rw [← hbind]
      let BadRound (s : Fin P.rounds) :
          Set (((V → BitString aC) × (V → BitString bC)) × (V → BitString bC)) :=
        let m := fun u ↦ P.broadcast u s (execBroadcastCongestState G P inp rBC s.1 s.isLt.le u)
        {q | ¬ ∀ v : V,
          let Rtilde := phase1Decode C (ε : ℝ) L (phase1Noiseless G C q.1.1 v + q.1.2 v)
          let yTilde := phase2Noiseless G C D q.1.1 m v + q.2 v
          phase2Decode C dec Rtilde yTilde = (closedNeighborFinset G v).val.map m ∧
          phase2DecodeStrictNeighbors C dec Rtilde (q.1.1 v) yTilde =
            (G.neighborFinset v).val.map m}
      have hcover : Fail ⊆ ⋃ s ∈ (Finset.univ : Finset (Fin P.rounds)),
          roundSimProj s ⁻¹' BadRound s := by
        intro ⟨rSim, η⟩ hFail
        by_contra hnot
        exact hFail (execBeepingWithNoise_beepSimProtocol_eq hbC_pos G P C D dec (ε : ℝ)
          inp rBC rSim η fun s v ↦ by
            have hs : ¬ roundSimProj s (rSim, η) ∈ BadRound s := fun h ↦
              hnot (Set.mem_biUnion (Finset.mem_univ s) h)
            simp only [BadRound, Set.mem_ofPred_eq, not_not] at hs
            exact (hs v).2)
      calc (μJoint.toOuterMeasure Fail).toReal
          ≤ (μJoint.toOuterMeasure (⋃ s ∈ (Finset.univ : Finset (Fin P.rounds)),
              roundSimProj s ⁻¹' BadRound s)).toReal :=
            ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
              (μJoint.toOuterMeasure.mono hcover)
        _ ≤ ∑ s : Fin P.rounds,
              (μJoint.toOuterMeasure (roundSimProj s ⁻¹' BadRound s)).toReal :=
            Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le μJoint _ _
        _ = ∑ s : Fin P.rounds,
              ((fullRoundJointPMF V aC bC ε).toOuterMeasure (BadRound s)).toReal := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [← PMF.toOuterMeasure_map_apply, roundSimProj_map_eq_fullRoundJointPMF ε s]
        _ ≤ ∑ _s : Fin P.rounds, (n : ℝ) ^ ((γ : ℤ) + 6 - (cε * γ : ℤ)) := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            let m := fun u ↦ P.broadcast u s
              (execBroadcastCongestState G P inp rBC s.1 s.isLt.le u)
            have hlem := lem_decode G hε hΔ' hn hΔ'n hcε_thresh C hC D hD dec hdec m
            have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
              (fullRoundJointPMF V aC bC ε) (BadRound s)ᶜ
            have hcompl_eq : ((BadRound s)ᶜ)ᶜ = BadRound s := compl_compl _
            rw [hcompl_eq] at hcompl
            have heq : (BadRound s)ᶜ =
                {q | ∀ v : V,
                  let Rtilde := phase1Decode C (ε : ℝ) L (phase1Noiseless G C q.1.1 v + q.1.2 v)
                  let yTilde := phase2Noiseless G C D q.1.1 m v + q.2 v
                  phase2Decode C dec Rtilde yTilde = (closedNeighborFinset G v).val.map m ∧
                  phase2DecodeStrictNeighbors C dec Rtilde (q.1.1 v) yTilde =
                    (G.neighborFinset v).val.map m} := by
              ext q
              simp [BadRound, m]
            rw [heq] at hcompl
            linarith
        _ = (P.rounds : ℝ) * (n : ℝ) ^ ((γ : ℤ) + 6 - (cε * γ : ℤ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ d * (n : ℝ) ^ ((γ : ℤ) + 6 - (cε * γ : ℤ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast hT
        _ = (n : ℝ) ^ ((d : ℤ) + (γ : ℤ) + 6 - (cε * γ : ℤ)) := by
            have hn0 : (n : ℝ) ≠ 0 := by positivity
            rw [← zpow_natCast, ← zpow_add₀ hn0]
            congr 1
            omega
        _ ≤ (n : ℝ) ^ (-2 : ℤ) := by
            have hn1R : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
            have hle_cε : d + γ + 8 ≤ cε := le_max_right _ _
            have hcε_le_mul : cε ≤ cε * γ := Nat.le_mul_of_pos_right cε (by omega)
            refine zpow_le_zpow_right₀ hn1R ?_
            have : d + γ + 8 ≤ cε * γ := hle_cε.trans hcε_le_mul
            omega
    have hgood_rBC : ∀ rBC : ∀ v, P.Rand v,
        1 - (n : ℝ) ^ (-2 : ℤ) ≤
          ∑ rSim : ∀ _ : V, Fin P.rounds → BitString aC,
            (μSim rSim).toReal *
              (μN.toOuterMeasure {η | execBeepingWithNoise G Q inp (eR.symm (rBC, rSim)) η =
                execBroadcastCongest G P inp rBC}).toReal := by
      intro rBC
      have hadd :
          (∑ rSim : ∀ _ : V, Fin P.rounds → BitString aC,
            (μSim rSim).toReal *
              (μN.toOuterMeasure {η | execBeepingWithNoise G Q inp (eR.symm (rBC, rSim)) η =
                execBroadcastCongest G P inp rBC}).toReal) +
          (∑ rSim : ∀ _ : V, Fin P.rounds → BitString aC,
            (μSim rSim).toReal *
              (μN.toOuterMeasure {η | execBeepingWithNoise G Q inp (eR.symm (rBC, rSim)) η ≠
                execBroadcastCongest G P inp rBC}).toReal) = 1 := by
        rw [← Finset.sum_add_distrib]
        calc ∑ rSim : ∀ _ : V, Fin P.rounds → BitString aC,
              ((μSim rSim).toReal *
                (μN.toOuterMeasure {η | execBeepingWithNoise G Q inp (eR.symm (rBC, rSim)) η =
                  execBroadcastCongest G P inp rBC}).toReal +
               (μSim rSim).toReal *
                (μN.toOuterMeasure {η | execBeepingWithNoise G Q inp (eR.symm (rBC, rSim)) η ≠
                  execBroadcastCongest G P inp rBC}).toReal)
            = ∑ rSim : ∀ _ : V, Fin P.rounds → BitString aC, (μSim rSim).toReal := by
              refine Finset.sum_congr rfl fun rSim _ ↦ ?_
              rw [← mul_add]
              have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μN
                {η | execBeepingWithNoise G Q inp (eR.symm (rBC, rSim)) η =
                  execBroadcastCongest G P inp rBC}
              have hce : ({η | execBeepingWithNoise G Q inp (eR.symm (rBC, rSim)) η =
                  execBroadcastCongest G P inp rBC} : Set _)ᶜ =
                {η | execBeepingWithNoise G Q inp (eR.symm (rBC, rSim)) η ≠
                  execBroadcastCongest G P inp rBC} := rfl
              rw [hce] at hcomp
              rw [hcomp, mul_one]
          _ = 1 := Cslib.Probability.PMF.sum_toReal μSim
      linarith [hfail_rBC rBC]
    constructor
    · have hsum_eq :
          ∑ r : ∀ v, Q.Rand v,
            (μQ r).toReal * (μN.toOuterMeasure {η | execBeepingWithNoise G Q inp r η =
              execBroadcastCongest G P inp (fun v ↦ (r v).1)}).toReal =
          ∑ rBC : ∀ v, P.Rand v, (μBC rBC).toReal *
            ∑ rSim : ∀ _ : V, Fin P.rounds → BitString aC,
              (μSim rSim).toReal * (μN.toOuterMeasure {η |
                execBeepingWithNoise G Q inp (eR.symm (rBC, rSim)) η =
                  execBroadcastCongest G P inp rBC}).toReal := by
        rw [Fintype.sum_equiv eR
            (fun r ↦ (μQ r).toReal * (μN.toOuterMeasure {η | execBeepingWithNoise G Q inp r η =
              execBroadcastCongest G P inp (fun v ↦ (r v).1)}).toReal)
            (fun q ↦ (μQ (eR.symm q)).toReal *
              (μN.toOuterMeasure {η | execBeepingWithNoise G Q inp (eR.symm q) η =
                execBroadcastCongest G P inp q.1}).toReal)
            (fun r ↦ rfl)]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun rBC _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun rSim _ ↦ ?_
        rw [hμQ_eq, mul_assoc]
      dsimp only
      rw [hsum_eq]
      calc 1 - (n : ℝ) ^ (-2 : ℤ)
          = ∑ rBC : ∀ v, P.Rand v, (μBC rBC).toReal * (1 - (n : ℝ) ^ (-2 : ℤ)) := by
            rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal μBC, one_mul]
        _ ≤ ∑ rBC : ∀ v, P.Rand v, (μBC rBC).toReal *
              ∑ rSim : ∀ _ : V, Fin P.rounds → BitString aC,
                (μSim rSim).toReal * (μN.toOuterMeasure {η |
                  execBeepingWithNoise G Q inp (eR.symm (rBC, rSim)) η =
                    execBroadcastCongest G P inp rBC}).toReal :=
            Finset.sum_le_sum fun rBC _ ↦
              mul_le_mul_of_nonneg_left (hgood_rBC rBC) ENNReal.toReal_nonneg
    · intro S
      rw [runNoisyBeeping_toOuterMeasure_toReal, runBroadcastCongest_toOuterMeasure_toReal,
        Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      have hsum_eq :
          ∑ r : ∀ v, Q.Rand v,
            (μQ r).toReal * (μN.toOuterMeasure {η | execBeepingWithNoise G Q inp r η ∈ S}).toReal =
          ∑ rBC : ∀ v, P.Rand v, (μBC rBC).toReal *
            ∑ rSim : ∀ _ : V, Fin P.rounds → BitString aC,
              (μSim rSim).toReal * (μN.toOuterMeasure {η |
                execBeepingWithNoise G Q inp (eR.symm (rBC, rSim)) η ∈ S}).toReal := by
        rw [Fintype.sum_equiv eR
            (fun r ↦ (μQ r).toReal *
              (μN.toOuterMeasure {η | execBeepingWithNoise G Q inp r η ∈ S}).toReal)
            (fun q ↦ (μQ (eR.symm q)).toReal *
              (μN.toOuterMeasure {η | execBeepingWithNoise G Q inp (eR.symm q) η ∈ S}).toReal)
            (fun r ↦ rfl)]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun rBC _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun rSim _ ↦ ?_
        rw [hμQ_eq, mul_assoc]
      rw [hsum_eq]
      have hsub_term : ∀ rBC : ∀ v, P.Rand v,
          (if execBroadcastCongest G P inp rBC ∈ S then (1 : ℝ) else 0) - (n : ℝ) ^ (-2 : ℤ) ≤
            ∑ rSim : ∀ _ : V, Fin P.rounds → BitString aC,
              (μSim rSim).toReal * (μN.toOuterMeasure {η |
                execBeepingWithNoise G Q inp (eR.symm (rBC, rSim)) η ∈ S}).toReal := by
        intro rBC
        by_cases hS : execBroadcastCongest G P inp rBC ∈ S
        · simp only [hS, ↓reduceIte]
          refine (hgood_rBC rBC).trans (Finset.sum_le_sum fun rSim _ ↦ ?_)
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (μN.toOuterMeasure.mono fun η hη ↦ ?_)
          change execBeepingWithNoise G Q inp (eR.symm (rBC, rSim)) η ∈ S
          rwa [Set.mem_ofPred_eq.mp hη]
        · simp only [hS, ↓reduceIte, zero_sub]
          have hneg : -(n : ℝ) ^ (-2 : ℤ) ≤ 0 := neg_nonpos.mpr (by positivity)
          exact hneg.trans (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      calc (∑ rBC : ∀ v, P.Rand v, (μBC rBC).toReal *
              if execBroadcastCongest G P inp rBC ∈ S then (1 : ℝ) else 0) - (n : ℝ) ^ (-2 : ℤ)
          = ∑ rBC : ∀ v, P.Rand v, (μBC rBC).toReal *
              ((if execBroadcastCongest G P inp rBC ∈ S then (1 : ℝ) else 0) -
                (n : ℝ) ^ (-2 : ℤ)) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
              Cslib.Probability.PMF.sum_toReal μBC, one_mul]
        _ ≤ ∑ rBC : ∀ v, P.Rand v, (μBC rBC).toReal *
              ∑ rSim : ∀ _ : V, Fin P.rounds → BitString aC,
                (μSim rSim).toReal * (μN.toOuterMeasure {η |
                  execBeepingWithNoise G Q inp (eR.symm (rBC, rSim)) η ∈ S}).toReal :=
            Finset.sum_le_sum fun rBC _ ↦
              mul_le_mul_of_nonneg_left (hsub_term rBC) ENNReal.toReal_nonneg

end MainTheorem

/-! ### Non-Degenerate Joint-Hypothesis Witness -/

/-- Unconditional non-degenerate witness showing that the hypotheses of `thm_main` are jointly
satisfiable on the complete graph `K_3` (`n = 3`, `Δ = 2`, `ε = 1/4`, `γ = 1`, `d = 1`) for a
1-round `Broadcast CONGEST` protocol. -/
theorem exists_nondegenerate_simulation :
    ∃ (ε : I) (_ : (ε : ℝ) < 1 / 2)
      (P : BroadcastCongestProtocol.{0, 0, 0, 0, 0} (Fin 3)
        (1 * Nat.clog 2 (Fintype.card (Fin 3))) (fun _ ↦ Bool) (fun _ ↦ ℕ))
      (Q : BeepingProtocol.{0, 0, 0, 0, 0} (Fin 3) (fun _ ↦ Bool) (fun _ ↦ ℕ)),
      Q.rounds ≤ 2 * (simConst (ε : ℝ) 1 1) ^ 3 * 1 * (2 + 1) *
        Nat.clog 2 (Fintype.card (Fin 3)) * P.rounds ∧
      ∀ (inp : Fin 3 → Bool) (S : Set (Fin 3 → ℕ)),
        ((runBroadcastCongest (⊤ : SimpleGraph (Fin 3)) P inp).toOuterMeasure S).toReal -
            (Fintype.card (Fin 3) : ℝ) ^ (-2 : ℤ) ≤
          ((runNoisyBeeping (⊤ : SimpleGraph (Fin 3)) Q ε inp).toOuterMeasure S).toReal := by
  let ε : I := ⟨1 / 4, by norm_num, by norm_num⟩
  have hε : (ε : ℝ) < 1 / 2 := by norm_num [ε]
  let P : BroadcastCongestProtocol.{0, 0, 0, 0, 0} (Fin 3)
      (1 * Nat.clog 2 (Fintype.card (Fin 3))) (fun _ ↦ Bool) (fun _ ↦ ℕ) :=
    { State := fun _ ↦ ℕ
      Rand := fun _ ↦ Unit
      rounds := 1
      init := fun _ b _ ↦ b.toNat
      broadcast := fun _ _ st _ ↦ decide (st = 1)
      transition := fun _ _ st msgs ↦ st + msgs.card
      output := fun _ st ↦ st }
  have hT : P.rounds ≤ (Fintype.card (Fin 3)) ^ 1 := by simp [P]
  obtain ⟨Q, _, hrounds, hsim⟩ := thm_main (Δ := 2) (γ := 1) (d := 1) hε (by simp) le_rfl P hT
  refine ⟨ε, hε, P, Q, hrounds, fun inp S ↦ ?_⟩
  have hΔ : ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v ≤ 2 := by
    intro v
    have hlt := (⊤ : SimpleGraph (Fin 3)).degree_lt_card_verts v
    simp only [Fintype.card_fin] at hlt
    omega
  exact (hsim (⊤ : SimpleGraph (Fin 3)) hΔ inp).2 S

end Papers.arxiv_2303_15346
