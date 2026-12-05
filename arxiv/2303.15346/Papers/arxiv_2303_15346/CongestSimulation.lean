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

public import Papers.arxiv_2303_15346.Simulation
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simulation of CONGEST in Broadcast CONGEST and Noisy Beeping Models

This module formalizes the deterministic $O(T \Delta)$-round `CONGEST → Broadcast CONGEST`
simulation and the resulting $O(T \Delta^2 \log n)$-round noisy-beeping simulation Corollary of
Section 4 of Peter Davies, *"Optimal Message-Passing with Noisy Beeps"* (`arXiv:2303.15346`,
`main.tex:467-475`).

## Main definitions

* `packCongestMsg`: injective encoding of `(valid, src, dst, payload)` into a `Broadcast CONGEST`
  message.
* `CongestSimState`, `congestToBroadcastCongest`: deterministic $1 + T \Delta$-round
  `Broadcast CONGEST` simulation of any $T$-round `CONGEST` protocol on graphs of maximum degree at
  most $\Delta$.

## Main results

* `execBroadcastCongest_congestToBroadcastCongest`: deterministic exactness of the
  `CONGEST → Broadcast CONGEST` simulation.
* `cor_congest_sim`: **Corollary** (`main.tex:469`) — any $T \le n^d$-round `CONGEST` protocol
  with $\gamma \lceil \log_2 n \rceil$-bit messages ($\gamma \ge 1$) is simulated in the noisy
  beeping model in $O(T \Delta^2 \log n)$ rounds, producing the same output with probability at
  least $1 - n^{-2}$.
-/

public section

namespace Papers.arxiv_2303_15346

open Cslib Cslib.BitString Finset
open scoped BigOperators unitInterval

/-! ### Edgeless Local Simulation of CONGEST -/

section LocalEmptyCongest

/-- Local simulation of a `CONGEST` protocol assuming every node has empty neighborhood. -/
def execCongestEmpty {V : Type*} {msgLen : ℕ} {Input Output : V → Type*}
    (P : CongestProtocol V msgLen Input Output) (v : V) (inpV : Input v) (rV : P.Rand v) :
    (k : ℕ) → k ≤ P.rounds → P.State v
  | 0, _ => P.init v inpV rV
  | k + 1, hk => P.transition v ⟨k, hk⟩
      (execCongestEmpty P v inpV rV k (Nat.le_of_succ_le hk)) (fun _ ↦ none)

/-- Local state of a node running the deterministic `CONGEST → Broadcast CONGEST` simulation. -/
structure CongestSimState (V : Type*) (S : Type*) (msgLen : ℕ) where
  /-- Current simulated `CONGEST` local state. -/
  cState : S
  /-- Deterministic ordered list of neighbor vertices learned in Round 0. -/
  nbrs : List V
  /-- Buffer of incoming `CONGEST` messages collected during the current round's `Δ` subrounds. -/
  inbox : V → Option (BitString msgLen)

/-- Zero-round `Broadcast CONGEST` protocol simulating a `CONGEST` protocol on edgeless graphs. -/
abbrev localEmptyCongestSim {V : Type*} {msgLen msgLen' : ℕ} {Input Output : V → Type*}
    (P : CongestProtocol V msgLen Input Output) :
    BroadcastCongestProtocol V msgLen' Input Output :=
  { State := fun v ↦ CongestSimState V (P.State v) msgLen
    Rand := P.Rand
    rounds := 0
    init := fun v inpV rV ↦ ⟨execCongestEmpty P v inpV rV P.rounds le_rfl, [], fun _ ↦ none⟩
    broadcast := fun _ t _ ↦ Fin.elim0 t
    transition := fun _ t _ _ ↦ Fin.elim0 t
    output := fun v st ↦ P.output v st.cState }

theorem execBroadcastCongest_localEmptyCongestSim {V : Type*} [Fintype V] {msgLen msgLen' : ℕ}
    {Input Output : V → Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hEmpty : ∀ v u : V, ¬ G.Adj v u)
    (P : CongestProtocol V msgLen Input Output)
    (inp : ∀ v, Input v) (r : ∀ v, P.Rand v) :
    execBroadcastCongest G (localEmptyCongestSim (msgLen' := msgLen') P) inp r =
      execCongest G P inp r := by
  have hst : ∀ (k : ℕ) (hk : k ≤ P.rounds) (v : V),
      execCongestEmpty P v (inp v) (r v) k hk = execCongestState G P inp r k hk v := by
    intro k
    induction k with
    | zero =>
      intro _ v
      simp [execCongestEmpty]
    | succ k ih =>
      intro hk v
      simp only [execCongestEmpty, execCongestState_succ, congestStep_apply]
      rw [ih (Nat.le_of_succ_le hk) v]
      congr 1
      funext u
      exact (ite_eq_right fun h ↦ hEmpty v u h).symm
  funext v
  rw [execBroadcastCongest_apply, execCongest_apply]
  change P.output v
    (execBroadcastCongestState G (localEmptyCongestSim (msgLen' :=
      msgLen') P) inp r 0 le_rfl v).cState = _
  rw [execBroadcastCongestState_zero]
  exact congrArg (P.output v) (hst P.rounds le_rfl v)

end LocalEmptyCongest

/-! ### Deterministic CONGEST to Broadcast CONGEST Simulation (`main.tex:474`) -/

section CongestToBroadcastCongest

/-- Packs `(valid, src, dst, payload)` into an `mLen`-bit `Broadcast CONGEST` message using
`Cslib.BitString.indexBits` (`main.tex:474`). -/
noncomputable def packCongestMsg {V : Type*} [Fintype V] {msgLen mLen : ℕ}
    (valid : Bool) (src dst : V) (payload : BitString msgLen) : BitString mLen :=
  let idOf := Fintype.equivFin V
  let body := Fin.cons valid
    (Fin.append (indexBits (idOf src)) (Fin.append (indexBits (idOf dst)) payload))
  zeroExtend body

theorem packCongestMsg_injective {V : Type*} [Fintype V] {msgLen mLen : ℕ}
    (hm : 1 + (Nat.clog 2 (Fintype.card V) + (Nat.clog 2 (Fintype.card V) + msgLen)) ≤ mLen)
    {v₁ v₂ : Bool} {s₁ s₂ d₁ d₂ : V} {p₁ p₂ : BitString msgLen}
    (h : packCongestMsg (mLen := mLen) v₁ s₁ d₁ p₁ =
      packCongestMsg (mLen := mLen) v₂ s₂ d₂ p₂) :
    v₁ = v₂ ∧ s₁ = s₂ ∧ d₁ = d₂ ∧ p₁ = p₂ := by
  have hm' : (Nat.clog 2 (Fintype.card V) + (Nat.clog 2 (Fintype.card V) + msgLen)) + 1 ≤ mLen := by
    omega
  have hbody := zeroExtend_injective hm' h
  have hv : v₁ = v₂ := by
    have := congrFun hbody 0
    simpa using this
  have htail : Fin.append (indexBits (Fintype.equivFin V s₁))
      (Fin.append (indexBits (Fintype.equivFin V d₁)) p₁) =
    Fin.append (indexBits (Fintype.equivFin V s₂))
      (Fin.append (indexBits (Fintype.equivFin V d₂)) p₂) := by
    have := congrArg Fin.tail hbody
    simpa using this
  have hs : s₁ = s₂ := by
    have := congrArg fstBits htail
    simp only [fstBits_append] at this
    exact (Fintype.equivFin V).injective (indexBits_injective this)
  have hsnd := congrArg sndBits htail
  simp only [sndBits_append] at hsnd
  have hd : d₁ = d₂ := by
    have := congrArg fstBits hsnd
    simp only [fstBits_append] at this
    exact (Fintype.equivFin V).injective (indexBits_injective this)
  have hp : p₁ = p₂ := by
    have := congrArg sndBits hsnd
    simpa only [sndBits_append] using this
  exact ⟨hv, hs, hd, hp⟩

/-- Single-round broadcast function for the deterministic `CONGEST → Broadcast CONGEST`
simulation. -/
noncomputable def congestSimBroadcast {V : Type*} [Fintype V]
    {msgLen mLen : ℕ} {Input Output : V → Type*}
    (Δ : ℕ) (P : CongestProtocol V msgLen Input Output)
    (v : V) (t : Fin (1 + P.rounds * Δ))
    (st : CongestSimState V (P.State v) msgLen) : BitString mLen :=
  if h0 : t.1 = 0 then
    packCongestMsg true v v (fun _ : Fin msgLen ↦ false)
  else
    let s : Fin P.rounds :=
      ⟨(t.1 - 1) / Δ, Nat.div_lt_of_lt_mul (by
        have hlt := t.isLt
        rw [Nat.mul_comm Δ P.rounds]
        omega)⟩
    let k := (t.1 - 1) % Δ
    match st.nbrs[k]? with
    | some u => packCongestMsg true v u (P.send v s st.cState u)
    | none => packCongestMsg false v v (fun _ : Fin msgLen ↦ false)

/-- Single-round state transition for the deterministic `CONGEST → Broadcast CONGEST` simulation. -/
noncomputable def congestSimTransition {V : Type*} [Fintype V]
    {msgLen mLen : ℕ} {Input Output : V → Type*}
    (Δ : ℕ) (P : CongestProtocol V msgLen Input Output)
    (v : V) (t : Fin (1 + P.rounds * Δ))
    (st : CongestSimState V (P.State v) msgLen) (received : Multiset (BitString mLen)) :
    CongestSimState V (P.State v) msgLen := by
  classical
  exact if h0 : t.1 = 0 then
    let nbrList := ((List.finRange (Fintype.card V)).map (Fintype.equivFin V).symm).filter
      fun u ↦ decide (packCongestMsg (mLen := mLen) true u u (fun _ : Fin msgLen ↦ false) ∈
        received)
    { st with nbrs := nbrList }
  else
    let s : Fin P.rounds :=
      ⟨(t.1 - 1) / Δ, Nat.div_lt_of_lt_mul (by
        have hlt := t.isLt
        rw [Nat.mul_comm Δ P.rounds]
        omega)⟩
    let k := (t.1 - 1) % Δ
    let inbox' : V → Option (BitString msgLen) := fun u ↦
      if h : ∃ p : BitString msgLen, packCongestMsg (mLen := mLen) true u v p ∈ received then
        some (Classical.choose h)
      else
        st.inbox u
    if k + 1 < Δ then
      { st with inbox := inbox' }
    else
      { st with cState := P.transition v s st.cState inbox', inbox := fun _ ↦ none }

/-- Deterministic `1 + P.rounds * Δ`-round `Broadcast CONGEST` protocol simulating any `CONGEST`
protocol `P` on graphs of maximum degree at most `Δ > 0` (`main.tex:474`). -/
noncomputable abbrev congestToBroadcastCongest {V : Type*} [Fintype V]
    {msgLen mLen : ℕ} {Input Output : V → Type*}
    (Δ : ℕ) (P : CongestProtocol V msgLen Input Output) :
    BroadcastCongestProtocol V mLen Input Output :=
  { State := fun v ↦ CongestSimState V (P.State v) msgLen
    Rand := P.Rand
    rounds := 1 + P.rounds * Δ
    init := fun v inpV rV ↦ ⟨P.init v inpV rV, [], fun _ ↦ none⟩
    broadcast := congestSimBroadcast (mLen := mLen) Δ P
    transition := congestSimTransition (mLen := mLen) Δ P
    output := fun v st ↦ P.output v st.cState }

/-- Deterministic exactness of `congestToBroadcastCongest`: for every graph `G` with maximum degree
at most `Δ`, every input `inp`, and every randomness vector `r`, `congestToBroadcastCongest`
produces the exact same output as `P`. -/
theorem execBroadcastCongest_congestToBroadcastCongest {V : Type*} [Fintype V]
    {msgLen mLen : ℕ} {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ0 : 0 < Δ) (hΔ : ∀ v : V, G.degree v ≤ Δ)
    (hm : 1 + (Nat.clog 2 (Fintype.card V) + (Nat.clog 2 (Fintype.card V) + msgLen)) ≤ mLen)
    (P : CongestProtocol V msgLen Input Output)
    (inp : ∀ v, Input v) (r : ∀ v, P.Rand v) :
    execBroadcastCongest G (congestToBroadcastCongest (mLen := mLen) Δ P) inp r =
      execCongest G P inp r := by
  classical
  let B := congestToBroadcastCongest (mLen := mLen) Δ P
  let targetNbrs (v : V) : List V :=
    ((List.finRange (Fintype.card V)).map (Fintype.equivFin V).symm).filter
      fun u ↦ decide (G.Adj v u)
  have hmem_targetNbrs : ∀ v u : V, u ∈ targetNbrs v ↔ G.Adj v u := by
    intro v u
    simp only [targetNbrs, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
      decide_eq_true_eq, and_iff_right_iff_imp]
    intro _
    exact ⟨Fintype.equivFin V u, (Fintype.equivFin V).symm_apply_apply u⟩
  have hnodup_targetNbrs : ∀ v : V, (targetNbrs v).Nodup := by
    intro v
    exact ((List.nodup_finRange _).map (Fintype.equivFin V).symm.injective).filter _
  have hlen_targetNbrs : ∀ v : V, (targetNbrs v).length = G.degree v := by
    intro v
    have htoFinset : (targetNbrs v).toFinset = G.neighborFinset v := by
      ext u
      simp [List.mem_toFinset, hmem_targetNbrs, SimpleGraph.mem_neighborFinset]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← htoFinset,
      List.toFinset_card_of_nodup (hnodup_targetNbrs v)]
  -- Round 0 learns the exact neighbor list `targetNbrs v`.
  have hround0 : ∀ v : V,
      execBroadcastCongestState G B inp r 1 (Nat.le_add_right 1 _) v =
        ⟨P.init v (inp v) (r v), targetNbrs v, fun _ ↦ none⟩ := by
    intro v
    rw [execBroadcastCongestState_succ, broadcastCongestStep_apply]
    dsimp only [B, congestToBroadcastCongest, congestSimBroadcast, congestSimTransition]
    simp only [↓reduceDIte, execBroadcastCongestState_zero]
    congr 1
    refine List.filter_congr fun u _ ↦ ?_
    simp only [decide_eq_decide, Multiset.mem_map, Finset.mem_val,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨w, hw, hpack⟩
      obtain ⟨_, rfl, _, _⟩ := packCongestMsg_injective hm hpack
      exact hw
    · intro hu
      exact ⟨u, hu, rfl⟩
  -- Neighbor list is invariant for all rounds `k ≥ 1`.
  have hnbrs_inv : ∀ (k : ℕ) (hk : 1 + k ≤ B.rounds) (v : V),
      (execBroadcastCongestState G B inp r (1 + k) hk v).nbrs = targetNbrs v := by
    intro k
    induction k with
    | zero =>
      intro _ v
      rw [hround0 v]
    | succ k ih =>
      intro hk v
      have hrew : 1 + (k + 1) = (1 + k) + 1 := by omega
      have hk' : (1 + k) + 1 ≤ B.rounds := hrew ▸ hk
      have heq : execBroadcastCongestState G B inp r (1 + (k + 1)) hk =
          execBroadcastCongestState G B inp r ((1 + k) + 1) hk' := by congr 1
      rw [heq, execBroadcastCongestState_succ, broadcastCongestStep_apply]
      dsimp only [B, congestToBroadcastCongest, congestSimTransition]
      have hne0 : ¬ (1 + k = 0) := by omega
      simp only [hne0, ↓reduceDIte]
      split_ifs
      · exact ih (Nat.le_of_succ_le hk') v
      · exact ih (Nat.le_of_succ_le hk') v
  -- Main induction over simulated CONGEST rounds `t ≤ P.rounds`.
  have hmain : ∀ (t : ℕ) (ht : t ≤ P.rounds) (v : V),
      have hbt : 1 + t * Δ ≤ B.rounds := Nat.add_le_add_left (Nat.mul_le_mul_right Δ ht) 1
      (execBroadcastCongestState G B inp r (1 + t * Δ) hbt v).cState =
        execCongestState G P inp r t ht v ∧
      (execBroadcastCongestState G B inp r (1 + t * Δ) hbt v).inbox = fun _ ↦ none := by
    intro t
    induction t with
    | zero =>
      intro _ v
      simp only [Nat.zero_mul, add_zero, execCongestState_zero]
      rw [hround0 v]
      exact ⟨rfl, rfl⟩
    | succ t ih =>
      intro ht v
      let s : Fin P.rounds := ⟨t, ht⟩
      let stC := execCongestState G P inp r t s.isLt.le
      have hsub : ∀ (j : ℕ) (hj : j < Δ) (w : V),
          have hbj : 1 + t * Δ + j ≤ B.rounds := by
            have h1 : (t + 1) * Δ ≤ P.rounds * Δ := Nat.mul_le_mul_right Δ ht
            have := Nat.add_mul t 1 Δ
            change 1 + t * Δ + j ≤ 1 + P.rounds * Δ
            omega
          (execBroadcastCongestState G B inp r (1 + t * Δ + j) hbj w).cState = stC w ∧
          ∀ u : V, (execBroadcastCongestState G B inp r (1 + t * Δ + j) hbj w).inbox u =
            if (∃ i : ℕ, i < j ∧ (targetNbrs u)[i]? = some w) ∧ G.Adj w u then
              some (P.send u s (stC u) w)
            else none := by
        intro j
        induction j with
        | zero =>
          intro _ w
          refine ⟨(ih s.isLt.le w).1, fun u ↦ ?_⟩
          have h0 : (execBroadcastCongestState G B inp r (1 + t * Δ)
              (Nat.add_le_add_left (Nat.mul_le_mul_right Δ s.isLt.le) 1) w).inbox u = none :=
            congrFun (ih s.isLt.le w).2 u
          simpa using h0
        | succ j ihj =>
          intro hj w
          have hj_lt : j < Δ := Nat.lt_of_succ_lt hj
          have hbj : 1 + t * Δ + (j + 1) ≤ B.rounds := by
            have h1 : (t + 1) * Δ ≤ P.rounds * Δ := Nat.mul_le_mul_right Δ ht
            have := Nat.add_mul t 1 Δ
            change 1 + t * Δ + (j + 1) ≤ 1 + P.rounds * Δ
            omega
          have hstep : execBroadcastCongestState G B inp r (1 + t * Δ + (j + 1)) hbj w =
              broadcastCongestStep G B ⟨1 + t * Δ + j, hbj⟩
                (execBroadcastCongestState G B inp r (1 + t * Δ + j)
                  (Nat.le_of_succ_le hbj)) w :=
            congrFun (execBroadcastCongestState_succ G B inp r (1 + t * Δ + j) hbj) w
          have hdiv : (1 + t * Δ + j - 1) / Δ = t := by
            have h1 : 1 + t * Δ + j - 1 = t * Δ + j := by omega
            rw [h1, Nat.add_div_of_dvd_right (dvd_mul_left Δ t),
              Nat.mul_div_cancel _ hΔ0, Nat.div_eq_of_lt hj_lt, add_zero]
          have hmod : (1 + t * Δ + j - 1) % Δ = j := by
            have h1 : 1 + t * Δ + j - 1 = t * Δ + j := by omega
            rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj_lt]
          have hne0 : ¬ (1 + t * Δ + j = 0) := by omega
          have hs_eq : (⟨(1 + t * Δ + j - 1) / Δ,
              Nat.div_lt_of_lt_mul (by
                have hlt : 1 + t * Δ + j < 1 + P.rounds * Δ := hbj
                rw [Nat.mul_comm Δ P.rounds]
                omega)⟩ : Fin P.rounds) = s := Fin.ext hdiv
          have hbc : ∀ x : V,
              B.broadcast x ⟨1 + t * Δ + j, hbj⟩
                (execBroadcastCongestState G B inp r (1 + t * Δ + j) (Nat.le_of_succ_le hbj) x) =
                match (targetNbrs x)[j]? with
                | some dest => packCongestMsg (mLen := mLen) true x dest (P.send x s (stC x) dest)
                | none => packCongestMsg (mLen := mLen) false x x (fun _ : Fin msgLen ↦ false) := by
            intro x
            change congestSimBroadcast (mLen := mLen) Δ P x ⟨1 + t * Δ + j, hbj⟩ _ = _
            unfold congestSimBroadcast
            simp only [hne0, ↓reduceDIte, hmod]
            have hnbr : (execBroadcastCongestState G B inp r (1 + t * Δ + j)
                (Nat.le_of_succ_le hbj) x).nbrs = targetNbrs x := by
              have hrew' : 1 + t * Δ + j = 1 + (t * Δ + j) := by omega
              have hle' : 1 + (t * Δ + j) ≤ B.rounds := hrew' ▸ Nat.le_of_succ_le hbj
              have heq' : execBroadcastCongestState G B inp r (1 + t * Δ + j)
                  (Nat.le_of_succ_le hbj) =
                  execBroadcastCongestState G B inp r (1 + (t * Δ + j)) hle' := by congr 1
              rw [heq']
              exact hnbrs_inv (t * Δ + j) hle' x
            rw [hnbr, hs_eq, (ihj hj_lt x).1]
          dsimp only
          rw [hstep, broadcastCongestStep_apply]
          simp only [hbc]
          change (congestSimTransition (mLen := mLen) Δ P w ⟨1 + t * Δ + j, hbj⟩ _ _).cState = _ ∧
            ∀ u : V, (congestSimTransition (mLen :=
              mLen) Δ P w ⟨1 + t * Δ + j, hbj⟩ _ _).inbox u = _
          unfold congestSimTransition
          simp only [hne0, ↓reduceDIte, hmod, hj, ↓reduceIte]
          refine ⟨(ihj hj_lt w).1, fun u ↦ ?_⟩
          have harr : ∀ p : BitString msgLen,
              (packCongestMsg (mLen := mLen) true u w p ∈
                (G.neighborFinset w).val.map fun x ↦
                  match (targetNbrs x)[j]? with
                  | some dest =>
                      packCongestMsg (mLen := mLen) true x dest (P.send x s (stC x) dest)
                  | none => packCongestMsg (mLen := mLen) false x x (fun _ : Fin msgLen ↦ false)) ↔
                (G.Adj w u ∧ (targetNbrs u)[j]? = some w ∧ p = P.send u s (stC u) w) := by
            intro p
            simp only [Multiset.mem_map, Finset.mem_val, SimpleGraph.mem_neighborFinset]
            constructor
            · rintro ⟨x, hx, hpack⟩
              cases hxget : (targetNbrs x)[j]? with
              | none =>
                rw [hxget] at hpack
                obtain ⟨hvf, _, _, _⟩ := packCongestMsg_injective hm hpack
                exact absurd hvf Bool.false_ne_true
              | some dest =>
                rw [hxget] at hpack
                obtain ⟨_, rfl, rfl, hp⟩ := packCongestMsg_injective hm hpack
                exact ⟨hx, hxget, hp.symm⟩
            · rintro ⟨hadj, hget, rfl⟩
              exact ⟨u, hadj, by rw [hget]⟩
          by_cases hnow : G.Adj w u ∧ (targetNbrs u)[j]? = some w
          · have hex : ∃ p : BitString msgLen,
                packCongestMsg (mLen := mLen) true u w p ∈
                  (G.neighborFinset w).val.map fun x ↦
                    match (targetNbrs x)[j]? with
                    | some dest =>
                        packCongestMsg (mLen := mLen) true x dest (P.send x s (stC x) dest)
                    | none => packCongestMsg (mLen :=
                      mLen) false x x (fun _ : Fin msgLen ↦ false) :=
              ⟨P.send u s (stC u) w, (harr _).mpr ⟨hnow.1, hnow.2, rfl⟩⟩
            rw [dite_eq_left hex]
            have hch := ((harr (Classical.choose hex)).mp (Classical.choose_spec hex)).2.2
            have hcond : (∃ i : ℕ, i < j + 1 ∧ (targetNbrs u)[i]? = some w) ∧ G.Adj w u :=
              ⟨⟨j, Nat.lt_succ_self j, hnow.2⟩, hnow.1⟩
            rw [ite_eq_left hcond, hch]
          · have hnex : ¬ ∃ p : BitString msgLen,
                packCongestMsg (mLen := mLen) true u w p ∈
                  (G.neighborFinset w).val.map fun x ↦
                    match (targetNbrs x)[j]? with
                    | some dest =>
                        packCongestMsg (mLen := mLen) true x dest (P.send x s (stC x) dest)
                    | none => packCongestMsg (mLen :=
                      mLen) false x x (fun _ : Fin msgLen ↦ false) := by
              rintro ⟨p, hp⟩
              have := (harr p).mp hp
              exact hnow ⟨this.1, this.2.1⟩
            rw [dite_eq_right hnex, (ihj hj_lt w).2 u]
            have hiff : ((∃ i : ℕ, i < j ∧ (targetNbrs u)[i]? = some w) ∧ G.Adj w u) ↔
                ((∃ i : ℕ, i < j + 1 ∧ (targetNbrs u)[i]? = some w) ∧ G.Adj w u) := by
              constructor
              · rintro ⟨⟨i, hi, hget⟩, hadj⟩
                exact ⟨⟨i, Nat.lt_succ_of_lt hi, hget⟩, hadj⟩
              · rintro ⟨⟨i, hi, hget⟩, hadj⟩
                by_cases hij : i = j
                · subst hij; exact absurd ⟨hadj, hget⟩ hnow
                · exact ⟨⟨i, by omega, hget⟩, hadj⟩
            simp only [hiff]
      -- Final subround `j = Δ - 1` of round `t`.
      have hlast_eq : 1 + (t + 1) * Δ = 1 + t * Δ + (Δ - 1) + 1 := by
        have := Nat.add_mul t 1 Δ
        omega
      have hlt_prev : Δ - 1 < Δ := by omega
      have hbt : 1 + (t + 1) * Δ ≤ B.rounds :=
        Nat.add_le_add_left (Nat.mul_le_mul_right Δ ht) 1
      have hbj : 1 + t * Δ + (Δ - 1) + 1 ≤ B.rounds := hlast_eq ▸ hbt
      have hdiv : (1 + t * Δ + (Δ - 1) - 1) / Δ = t := by
        have h1 : 1 + t * Δ + (Δ - 1) - 1 = t * Δ + (Δ - 1) := by omega
        rw [h1, Nat.add_div_of_dvd_right (dvd_mul_left Δ t),
          Nat.mul_div_cancel _ hΔ0, Nat.div_eq_of_lt hlt_prev, add_zero]
      have hmod : (1 + t * Δ + (Δ - 1) - 1) % Δ = Δ - 1 := by
        have h1 : 1 + t * Δ + (Δ - 1) - 1 = t * Δ + (Δ - 1) := by omega
        rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt_prev]
      have hne0 : ¬ (1 + t * Δ + (Δ - 1) = 0) := by omega
      have hnotlt : ¬ (Δ - 1 + 1 < Δ) := by omega
      have hs_eq : (⟨(1 + t * Δ + (Δ - 1) - 1) / Δ,
          Nat.div_lt_of_lt_mul (by
            have hlt : 1 + t * Δ + (Δ - 1) < 1 + P.rounds * Δ := hbj
            rw [Nat.mul_comm Δ P.rounds]
            omega)⟩ : Fin P.rounds) = s := Fin.ext hdiv
      have hbc : ∀ x : V,
          B.broadcast x ⟨1 + t * Δ + (Δ - 1), hbj⟩
            (execBroadcastCongestState G B inp r (1 + t * Δ + (Δ - 1))
              (Nat.le_of_succ_le hbj) x) =
            match (targetNbrs x)[Δ - 1]? with
            | some dest => packCongestMsg (mLen := mLen) true x dest (P.send x s (stC x) dest)
            | none => packCongestMsg (mLen := mLen) false x x (fun _ : Fin msgLen ↦ false) := by
        intro x
        change congestSimBroadcast (mLen := mLen) Δ P x ⟨1 + t * Δ + (Δ - 1), hbj⟩ _ = _
        unfold congestSimBroadcast
        simp only [hne0, ↓reduceDIte, hmod]
        have hnbr : (execBroadcastCongestState G B inp r (1 + t * Δ + (Δ - 1))
            (Nat.le_of_succ_le hbj) x).nbrs = targetNbrs x := by
          have hrew' : 1 + t * Δ + (Δ - 1) = 1 + (t * Δ + (Δ - 1)) := by omega
          have hle' : 1 + (t * Δ + (Δ - 1)) ≤ B.rounds := hrew' ▸ Nat.le_of_succ_le hbj
          have heq' : execBroadcastCongestState G B inp r (1 + t * Δ + (Δ - 1))
              (Nat.le_of_succ_le hbj) =
              execBroadcastCongestState G B inp r (1 + (t * Δ + (Δ - 1))) hle' := by congr 1
          rw [heq']
          exact hnbrs_inv (t * Δ + (Δ - 1)) hle' x
        rw [hnbr, hs_eq, (hsub (Δ - 1) hlt_prev x).1]
      have hst_eq :
          execBroadcastCongestState G B inp r (1 + (t + 1) * Δ) hbt =
            execBroadcastCongestState G B inp r (1 + t * Δ + (Δ - 1) + 1) hbj := by
        congr 1
      dsimp only
      rw [hst_eq, execBroadcastCongestState_succ, broadcastCongestStep_apply]
      simp only [hbc]
      change (congestSimTransition (mLen := mLen) Δ P v ⟨1 + t * Δ + (Δ - 1), hbj⟩ _ _).cState = _ ∧
        (congestSimTransition (mLen := mLen) Δ P v ⟨1 + t * Δ + (Δ - 1), hbj⟩ _ _).inbox = _
      unfold congestSimTransition
      simp only [hne0, ↓reduceDIte, hmod, hnotlt, ↓reduceIte]
      rw [hs_eq, (hsub (Δ - 1) hlt_prev v).1, execCongestState_succ, congestStep_apply]
      refine ⟨?_, trivial⟩
      congr 1
      funext u
      have harr : ∀ p : BitString msgLen,
          (packCongestMsg (mLen := mLen) true u v p ∈
            (G.neighborFinset v).val.map fun x ↦
              match (targetNbrs x)[Δ - 1]? with
              | some dest =>
                  packCongestMsg (mLen := mLen) true x dest (P.send x s (stC x) dest)
              | none => packCongestMsg (mLen := mLen) false x x (fun _ : Fin msgLen ↦ false)) ↔
            (G.Adj v u ∧ (targetNbrs u)[Δ - 1]? = some v ∧ p = P.send u s (stC u) v) := by
        intro p
        simp only [Multiset.mem_map, Finset.mem_val, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨x, hx, hpack⟩
          cases hxget : (targetNbrs x)[Δ - 1]? with
          | none =>
            rw [hxget] at hpack
            obtain ⟨hvf, _, _, _⟩ := packCongestMsg_injective hm hpack
            exact absurd hvf Bool.false_ne_true
          | some dest =>
            rw [hxget] at hpack
            obtain ⟨_, rfl, rfl, hp⟩ := packCongestMsg_injective hm hpack
            exact ⟨hx, hxget, hp.symm⟩
        · rintro ⟨hadj, hget, rfl⟩
          exact ⟨u, hadj, by rw [hget]⟩
      by_cases hadj : G.Adj v u
      · rw [ite_eq_left hadj]
        have hmem_u : v ∈ targetNbrs u := (hmem_targetNbrs u v).mpr hadj.symm
        obtain ⟨i, hi_len, hget_i⟩ := List.getElem_of_mem hmem_u
        have hi_lt : i < Δ := hi_len.trans_le ((hlen_targetNbrs u).symm ▸ hΔ u)
        have hget_opt : (targetNbrs u)[i]? = some v := by
          rw [List.getElem?_eq_getElem hi_len, hget_i]
        by_cases hi_last : i = Δ - 1
        · subst hi_last
          have hex : ∃ p : BitString msgLen,
              packCongestMsg (mLen := mLen) true u v p ∈
                (G.neighborFinset v).val.map fun x ↦
                  match (targetNbrs x)[Δ - 1]? with
                  | some dest =>
                      packCongestMsg (mLen := mLen) true x dest (P.send x s (stC x) dest)
                  | none => packCongestMsg (mLen := mLen) false x x (fun _ : Fin msgLen ↦ false) :=
            ⟨P.send u s (stC u) v, (harr _).mpr ⟨hadj, hget_opt, rfl⟩⟩
          rw [dite_eq_left hex]
          have hch := ((harr (Classical.choose hex)).mp (Classical.choose_spec hex)).2.2
          rw [hch]
        · have hi_prev : i < Δ - 1 := by omega
          by_cases hex : ∃ p : BitString msgLen,
              packCongestMsg (mLen := mLen) true u v p ∈
                (G.neighborFinset v).val.map fun x ↦
                  match (targetNbrs x)[Δ - 1]? with
                  | some dest =>
                      packCongestMsg (mLen := mLen) true x dest (P.send x s (stC x) dest)
                  | none => packCongestMsg (mLen := mLen) false x x (fun _ : Fin msgLen ↦ false)
          · rw [dite_eq_left hex]
            have hch := ((harr (Classical.choose hex)).mp (Classical.choose_spec hex)).2.2
            rw [hch]
          · rw [dite_eq_right hex, (hsub (Δ - 1) hlt_prev v).2 u]
            exact ite_eq_left ⟨⟨i, hi_prev, hget_opt⟩, hadj⟩
      · rw [ite_eq_right hadj]
        have hnex : ¬ ∃ p : BitString msgLen,
            packCongestMsg (mLen := mLen) true u v p ∈
              (G.neighborFinset v).val.map fun x ↦
                match (targetNbrs x)[Δ - 1]? with
                | some dest =>
                    packCongestMsg (mLen := mLen) true x dest (P.send x s (stC x) dest)
                | none => packCongestMsg (mLen := mLen) false x x (fun _ : Fin msgLen ↦ false) := by
          rintro ⟨p, hp⟩
          exact hadj ((harr p).mp hp).1
        rw [dite_eq_right hnex, (hsub (Δ - 1) hlt_prev v).2 u]
        exact ite_eq_right (fun h ↦ hadj h.2)
  funext v
  rw [execBroadcastCongest_apply, execCongest_apply]
  exact congrArg (P.output v) (hmain P.rounds le_rfl v).1

/-- **Corollary** (`main.tex:469`): any $T \le n^d$-round `CONGEST` protocol `P` with
$\gamma \lceil \log_2 n \rceil$-bit messages ($\gamma \ge 1$) can be simulated in the noisy beeping
model (with flip rate $\varepsilon \in [0, 1/2)$) by an oblivious protocol `Q` running in
$O(T \Delta^2 \log n)$ rounds (explicitly at most
$2 c_\varepsilon'^3 (\gamma + 3) (\Delta + 1) \lceil \log_2 n \rceil (1 + T \Delta)$ rounds, and $0$
when $n = 1$ or $\Delta = 0$), producing the exact same output with probability at least $1 -
n^{-2}$
for every graph `G` of maximum degree at most `Δ` and every input `inp`. -/
theorem cor_congest_sim.{uV, uI, uO, uS, uR} {V : Type uV} [Fintype V] [DecidableEq V]
    {Input : V → Type uI} {Output : V → Type uO}
    {Δ γ d : ℕ} {ε : I} (hε : (ε : ℝ) < 1 / 2)
    (hn : 1 ≤ Fintype.card V) (hγ : 1 ≤ γ)
    (P : CongestProtocol.{uV, uI, uO, uS, uR} V (γ * Nat.clog 2 (Fintype.card V)) Input Output)
    (hT : P.rounds ≤ (Fintype.card V) ^ d) :
    ∃ (Q : BeepingProtocol.{uV, uI, uO, max uV uS, uR} V Input Output)
      (proj : ∀ v, Q.Rand v → P.Rand v),
      Q.rounds ≤ 2 * (simConst (ε : ℝ) (γ + 3) (d + 2)) ^ 3 * (γ + 3) * (Δ + 1) *
          Nat.clog 2 (Fintype.card V) * (1 + P.rounds * Δ) ∧
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v : V, G.degree v ≤ Δ) →
        ∀ (inp : ∀ v, Input v),
          1 - (Fintype.card V : ℝ) ^ (-2 : ℤ) ≤
            ∑ r : ∀ v, Q.Rand v,
              ((Cslib.Probability.PMF.uniformOfFintype (∀ v, Q.Rand v)) r).toReal *
                ((beepingNoisePMF V Q.rounds ε).toOuterMeasure
                  {η | execBeepingWithNoise G Q inp r η =
                    execCongest G P inp (fun v ↦ proj v (r v))}).toReal ∧
          ∀ S : Set (∀ v, Output v),
            ((runCongest G P inp).toOuterMeasure S).toReal -
                (Fintype.card V : ℝ) ^ (-2 : ℤ) ≤
              ((runNoisyBeeping G Q ε inp).toOuterMeasure S).toReal := by
  classical
  let n := Fintype.card V
  let ℓ := Nat.clog 2 n
  by_cases htriv : n = 1 ∨ Δ = 0
  · let B0 := localEmptyCongestSim (msgLen' := (γ + 3) * ℓ) P
    refine ⟨localEmptySimProtocol B0, fun _ r ↦ r, by simp, ?_⟩
    intro G _ hΔ inp
    have hNoAdj : ∀ v u : V, ¬ G.Adj v u := by
      intro v u hadj
      rcases htriv with hn1 | hΔ0
      · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact G.ne_of_adj hadj (Subsingleton.elim v u)
      · have hdeg := hΔ v
        rw [hΔ0, Nat.le_zero, ← SimpleGraph.card_neighborFinset_eq_degree,
          Finset.card_eq_zero] at hdeg
        have hmem : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr hadj
        rw [hdeg] at hmem
        exact Finset.notMem_empty u hmem
    have hEmpty : ∀ v : V, G.neighborFinset v = ∅ := by
      intro v
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      exact hNoAdj v u ((SimpleGraph.mem_neighborFinset G v u).mp hu)
    have hexec : ∀ r η,
        execBeepingWithNoise G (localEmptySimProtocol B0) inp r η = execCongest G P inp r := by
      intro r η
      rw [execBeepingWithNoise_localEmptySimProtocol G hEmpty B0 inp r η,
        execBroadcastCongest_localEmptyCongestSim G hNoAdj P inp r]
    have huniv : ((beepingNoisePMF V 0 ε).toOuterMeasure Set.univ).toReal = 1 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      simp [beepingNoisePMF_apply]
    have hempty : ((beepingNoisePMF V 0 ε).toOuterMeasure ∅).toReal = 0 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      simp
    constructor
    · have hsum1 : ∑ r : ∀ v, P.Rand v,
          ((Cslib.Probability.PMF.uniformOfFintype (∀ v, P.Rand v)) r).toReal *
            ((beepingNoisePMF V 0 ε).toOuterMeasure
              {η | execBeepingWithNoise G (localEmptySimProtocol B0) inp r η =
                execCongest G P inp r}).toReal = 1 := by
        have h1 : ∀ r : ∀ v, P.Rand v,
            ((beepingNoisePMF V 0 ε).toOuterMeasure
              {η | execBeepingWithNoise G (localEmptySimProtocol B0) inp r η =
                execCongest G P inp r}).toReal = 1 := by
          intro r
          simp_rw [hexec r]
          simp only [eq_self, Set.ofPred_true, huniv]
        simp_rw [h1, mul_one]
        exact Cslib.Probability.PMF.sum_toReal _
      have hpos : (0 : ℝ) ≤ (n : ℝ) ^ (-2 : ℤ) := by positivity
      linarith
    · intro S
      rw [runNoisyBeeping_toOuterMeasure_toReal, runCongest_toOuterMeasure_toReal,
        Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      have heq :
          (∑ r : ∀ v, P.Rand v,
            ((Cslib.Probability.PMF.uniformOfFintype (∀ v, P.Rand v)) r).toReal *
              if execCongest G P inp r ∈ S then (1 : ℝ) else 0) =
          ∑ r : ∀ v, P.Rand v,
            ((Cslib.Probability.PMF.uniformOfFintype (∀ v, P.Rand v)) r).toReal *
              ((beepingNoisePMF V 0 ε).toOuterMeasure
                {η | execBeepingWithNoise G (localEmptySimProtocol B0) inp r η ∈ S}).toReal := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp_rw [hexec r]
        by_cases hr : execCongest G P inp r ∈ S
        · simp only [hr, ↓reduceIte, mul_one, Set.ofPred_true, huniv]
        · simp only [hr, ↓reduceIte, mul_zero, Set.ofPred_false, hempty]
      simp only [Set.mem_ofPred_eq]
      have hpos : (0 : ℝ) ≤ (n : ℝ) ^ (-2 : ℤ) := by positivity
      linarith
  push Not at htriv
  obtain ⟨hn1, hΔ0_ne⟩ := htriv
  have hn2 : 2 ≤ n := by omega
  have hℓ1 : 1 ≤ ℓ := Nat.clog_pos (by omega) hn2
  have hΔ0 : 0 < Δ := by omega
  let Δ' := min Δ (n - 1)
  have hΔ'0 : 0 < Δ' := by omega
  have hΔ'le : Δ' ≤ Δ := min_le_left _ _
  have hm : 1 + (ℓ + (ℓ + γ * ℓ)) ≤ (γ + 3) * ℓ := by
    have : (γ + 3) * ℓ = γ * ℓ + 3 * ℓ := by ring
    omega
  let B := congestToBroadcastCongest (mLen := (γ + 3) * ℓ) Δ' P
  have hTB : B.rounds ≤ n ^ (d + 2) := by
    change 1 + P.rounds * Δ' ≤ n ^ (d + 2)
    have hΔ'n : Δ' ≤ n := by omega
    have h1 : P.rounds * Δ' ≤ n ^ d * n := Nat.mul_le_mul hT hΔ'n
    have h2 : n ^ (d + 2) = n ^ d * n * n := by ring
    have h3 : 1 ≤ n ^ d * n := Nat.mul_pos (pow_pos (by omega) d) (by omega)
    nlinarith
  obtain ⟨Q, proj, hrounds, hsim⟩ :=
    thm_main (Δ := Δ) (γ := γ + 3) (d := d + 2) hε hn (by omega) B hTB
  refine ⟨Q, proj, ?_, ?_⟩
  · have hB_le : B.rounds ≤ 1 + P.rounds * Δ :=
      Nat.add_le_add_left (Nat.mul_le_mul_left P.rounds hΔ'le) 1
    exact hrounds.trans (Nat.mul_le_mul_left _ hB_le)
  · intro G _ hΔ inp
    have hΔ' : ∀ v : V, G.degree v ≤ Δ' := by
      intro v
      refine le_min (hΔ v) ?_
      have hlt := G.degree_lt_card_verts v
      omega
    have hexec : ∀ r, execBroadcastCongest G B inp r = execCongest G P inp r := fun r ↦
      execBroadcastCongest_congestToBroadcastCongest G hΔ'0 hΔ' hm P inp r
    obtain ⟨h1, h2⟩ := hsim G hΔ inp
    refine ⟨?_, ?_⟩
    · simpa only [hexec] using h1
    · intro S
      have hrun_eq : ((runBroadcastCongest G B inp).toOuterMeasure S).toReal =
          ((runCongest G P inp).toOuterMeasure S).toReal := by
        rw [runBroadcastCongest_toOuterMeasure_toReal, runCongest_toOuterMeasure_toReal]
        simp_rw [hexec]
        rfl
      rw [← hrun_eq]
      exact h2 S

end CongestToBroadcastCongest

end Papers.arxiv_2303_15346
