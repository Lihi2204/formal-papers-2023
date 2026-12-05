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

public import Papers.arxiv_2303_15346.CongestSimulation
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simulation Overhead Lower Bounds via $B$-Bit Local Broadcast

This module formalizes Section 5 of Peter Davies, *"Optimal Message-Passing with Noisy Beeps"*
(`arXiv:2303.15346`, `main.tex:484-518`), establishing matching $\Omega(\Delta \log n)$ and
$\Omega(\Delta^2 \log n)$ lower bounds on the overhead of simulating `Broadcast CONGEST` and
`CONGEST` in the noiseless (and hence also noisy) beeping model.

It also formally documents and refutes the literal typographical error in the second sentence of
the Corollary at `main.tex:517` (which prints `\bcongest` where `\congest` is intended), using
Theorem `thm:main` (`thm_main`).

## Main definitions

* `completeBipartiteWithIsolated`, `leftPart`, `rightPart`: the $n$-vertex graph $K_{\Delta,\Delta}
  \sqcup \overline{K}_{n - 2\Delta}$ of maximum degree $\Delta$ (`main.tex:497`, also reused in
  `MaximalMatching.lean`).
* `LocalBroadcastInput`, `LocalBroadcastOutput`, `localBroadcastInput`, `localBroadcastExpected`,
  `IsLocalBroadcastSolution`: formal specification of the **$B$-Bit Local Broadcast** problem
  (`main.tex:488-490`).
* `localBroadcastCongestProtocol`, `localBroadcastBCongestProtocol`: deterministic upper-bound
  protocols in `CONGEST` and `Broadcast CONGEST` (`main.tex:508-514`).

## Main results

* `lem_localBroadcast_beeping_lower`: **Lemma** (`main.tex:492`) — $B$-Bit Local Broadcast requires
  $\Omega(\Delta^2 B)$ rounds in the noiseless (and noisy) beeping model to succeed with
  probability $> 2^{-\frac{1}{2}\Delta^2 B}$.
* `lem_localBroadcast_congest_upper`, `lem_localBroadcast_bcongest_upper`: **Lemma**
  (`main.tex:508`) — deterministic $O(\lceil B / \log n \rceil)$-round `CONGEST` and
  $O(\Delta \lceil B / \log n \rceil)$-round `Broadcast CONGEST` algorithms for $B$-Bit Local
  Broadcast.
* `cor_simulation_overhead_lower`: **Corollary** (`main.tex:516`, repaired) — $\Omega(\Delta \log
  n)$ simulation overhead for `Broadcast CONGEST` and $\Omega(\Delta^2 \log n)$ simulation
  overhead for `CONGEST`.
* `cor_bcongest_not_omega_delta_sq_log_n`: formal refutation of the misprinted second sentence at
  `main.tex:517` claiming $\Omega(\Delta^2 \log n)$ overhead for `Broadcast CONGEST`.
-/

public section

namespace Papers.arxiv_2303_15346

open Cslib Cslib.BitString Finset
open scoped BigOperators unitInterval

/-! ### Hard Graph Construction $K_{\Delta, \Delta} \sqcup \overline{K}_{n - 2\Delta}$ -/

section HardGraph

/-- Left part $L = \{0, \dots, \Delta - 1\}$ of $K_{\Delta, \Delta}$ inside `Fin n`. -/
def leftPart (n Δ : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ v.1 < Δ

/-- Right part $R = \{\Delta, \dots, 2\Delta - 1\}$ of $K_{\Delta, \Delta}$ inside `Fin n`. -/
def rightPart (n Δ : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ Δ ≤ v.1 ∧ v.1 < 2 * Δ

theorem mem_leftPart {n Δ : ℕ} {v : Fin n} :
    v ∈ leftPart n Δ ↔ v.1 < Δ := by
  simp [leftPart]

theorem mem_rightPart {n Δ : ℕ} {v : Fin n} :
    v ∈ rightPart n Δ ↔ Δ ≤ v.1 ∧ v.1 < 2 * Δ := by
  simp [rightPart]

theorem disjoint_leftPart_rightPart (n Δ : ℕ) :
    Disjoint (leftPart n Δ) (rightPart n Δ) := by
  rw [Finset.disjoint_left]
  intro v hvL hvR
  rw [mem_leftPart] at hvL
  rw [mem_rightPart] at hvR
  omega

theorem card_leftPart {n Δ : ℕ} (h : 2 * Δ ≤ n) :
    (leftPart n Δ).card = Δ := by
  have hbij : (leftPart n Δ).card = (Finset.univ : Finset (Fin Δ)).card := by
    refine Finset.card_bij (fun v hv ↦ ⟨v.1, mem_leftPart.mp hv⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro v₁ _ v₂ _ heq; exact Fin.ext (congrArg (fun x : Fin Δ ↦ x.1) heq)
    · intro i _
      exact ⟨⟨i.1, by omega⟩, mem_leftPart.mpr i.isLt, rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

theorem card_rightPart {n Δ : ℕ} (h : 2 * Δ ≤ n) :
    (rightPart n Δ).card = Δ := by
  have hbij : (rightPart n Δ).card = (Finset.univ : Finset (Fin Δ)).card := by
    refine Finset.card_bij (fun v hv ↦ ⟨v.1 - Δ, by
        have := mem_rightPart.mp hv
        omega⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 := mem_rightPart.mp hv₁
      have h2 := mem_rightPart.mp hv₂
      have hval : v₁.1 - Δ = v₂.1 - Δ := congrArg (fun x : Fin Δ ↦ x.1) heq
      exact Fin.ext (by omega)
    · intro i _
      refine ⟨⟨Δ + i.1, by omega⟩, mem_rightPart.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Complete bipartite graph $K_{\Delta, \Delta}$ on $\{0, \dots, 2\Delta - 1\}$ together with
$n - 2\Delta$ isolated vertices (`main.tex:497`). -/
def completeBipartiteWithIsolated (n Δ : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.1 < Δ ∧ Δ ≤ v.1 ∧ v.1 < 2 * Δ) ∨ (Δ ≤ u.1 ∧ u.1 < 2 * Δ ∧ v.1 < Δ)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h2, h3, h1⟩
    · exact Or.inl ⟨h3, h1, h2⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, _, h3⟩ <;> omega⟩

instance instDecidableRelCompleteBipartiteWithIsolated (n Δ : ℕ) :
    DecidableRel (completeBipartiteWithIsolated n Δ).Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.1 < Δ ∧ Δ ≤ v.1 ∧ v.1 < 2 * Δ) ∨
    (Δ ≤ u.1 ∧ u.1 < 2 * Δ ∧ v.1 < Δ)))

theorem completeBipartiteWithIsolated_adj_right {n Δ : ℕ} {u : Fin n}
    (hu : u ∈ rightPart n Δ) (w : Fin n) :
    (completeBipartiteWithIsolated n Δ).Adj u w ↔ w ∈ leftPart n Δ := by
  rw [mem_rightPart] at hu
  rw [mem_leftPart]
  change ((u.1 < Δ ∧ Δ ≤ w.1 ∧ w.1 < 2 * Δ) ∨ (Δ ≤ u.1 ∧ u.1 < 2 * Δ ∧ w.1 < Δ)) ↔ w.1 < Δ
  omega

theorem completeBipartiteWithIsolated_adj_left {n Δ : ℕ} {u : Fin n}
    (hu : u ∈ leftPart n Δ) (w : Fin n) :
    (completeBipartiteWithIsolated n Δ).Adj u w ↔ w ∈ rightPart n Δ := by
  rw [mem_leftPart] at hu
  rw [mem_rightPart]
  change ((u.1 < Δ ∧ Δ ≤ w.1 ∧ w.1 < 2 * Δ) ∨ (Δ ≤ u.1 ∧ u.1 < 2 * Δ ∧ w.1 < Δ)) ↔
    (Δ ≤ w.1 ∧ w.1 < 2 * Δ)
  omega

theorem completeBipartiteWithIsolated_degree_le {n Δ : ℕ} (h : 2 * Δ ≤ n) (v : Fin n) :
    (completeBipartiteWithIsolated n Δ).degree v ≤ Δ := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hvL : v ∈ leftPart n Δ
  · have heq : (completeBipartiteWithIsolated n Δ).neighborFinset v = rightPart n Δ := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, completeBipartiteWithIsolated_adj_left hvL]
    rw [heq, card_rightPart h]
  · by_cases hvR : v ∈ rightPart n Δ
    · have heq : (completeBipartiteWithIsolated n Δ).neighborFinset v = leftPart n Δ := by
        ext w
        rw [SimpleGraph.mem_neighborFinset, completeBipartiteWithIsolated_adj_right hvR]
      rw [heq, card_leftPart h]
    · have heq : (completeBipartiteWithIsolated n Δ).neighborFinset v = ∅ := by
        ext w
        rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.notMem_empty, iff_false]
        intro hadj
        rw [mem_leftPart] at hvL
        rw [mem_rightPart] at hvR
        rcases hadj with ⟨h1, _, _⟩ | ⟨h1, h2, _⟩
        · exact hvL h1
        · exact hvR ⟨h1, h2⟩
      rw [heq, Finset.card_empty]
      exact Nat.zero_le Δ

end HardGraph

/-! ### $B$-Bit Local Broadcast Problem (`main.tex:488-490`) -/

section LocalBroadcastSpec

/-- Input received by a node in **$B$-Bit Local Broadcast** (`main.tex:488-490`): the node's own
unique identifier in `Fin n` together with the set `{⟨ID_u, m_{v → u}⟩ : u ∈ N(v)}`. -/
abbrev LocalBroadcastInput (n B : ℕ) : Type :=
  Fin n × Finset (Fin n × BitString B)

/-- Output produced by a node in **$B$-Bit Local Broadcast** (`main.tex:488-490`): the set
`{⟨ID_u, m_{u → v}⟩ : u ∈ N(v)}` of incoming neighbor messages tagged by sender ID. -/
abbrev LocalBroadcastOutput (n B : ℕ) : Type :=
  Finset (Fin n × BitString B)

/-- Constructs the `B`-Bit Local Broadcast input at vertex `v` for graph `G`, unique ID assignment
`nodeID : V → Fin N`, and directed neighbor messages `msg`. -/
def localBroadcastInput {V : Type*} [Fintype V] {N B : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (nodeID : V → Fin N) (msg : V → V → BitString B) (v : V) :
    LocalBroadcastInput N B :=
  (nodeID v, (G.neighborFinset v).image fun u ↦ (nodeID u, msg v u))

/-- Expected `B`-Bit Local Broadcast output at vertex `v` (`main.tex:490`). -/
def localBroadcastExpected {V : Type*} [Fintype V] {N B : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (nodeID : V → Fin N) (msg : V → V → BitString B) (v : V) :
    LocalBroadcastOutput N B :=
  (G.neighborFinset v).image fun u ↦ (nodeID u, msg u v)

/-- Output vector `out` solves **$B$-Bit Local Broadcast** on `(G, nodeID, msg)`
(`main.tex:488-490`). -/
def IsLocalBroadcastSolution {V : Type*} [Fintype V] {N B : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (nodeID : V → Fin N) (msg : V → V → BitString B)
    (out : V → LocalBroadcastOutput N B) : Prop :=
  ∀ v : V, out v = localBroadcastExpected G nodeID msg v

end LocalBroadcastSpec

/-! ### Beeping Lower Bound for $B$-Bit Local Broadcast (`main.tex:492`) -/

section BeepingLowerBound

/-- **Lemma (`main.tex:492`)**: on the $n$-vertex maximum-degree-$\Delta$ graph
$K_{\Delta,\Delta} \sqcup \overline{K}_{n - 2\Delta}$ ($2\Delta \le n$), for every $T$-round
beeping protocol `P` and every noise rate $\varepsilon \in [0, 1]$ (in particular $\varepsilon = 0$,
the noiseless beeping model), there exists a $B$-Bit Local Broadcast instance on which `P` succeeds
with probability at most $2^{T - \Delta^2 B}$. -/
theorem lem_localBroadcast_beeping_lower_prob {n Δ B : ℕ} (h2Δ : 2 * Δ ≤ n) (ε : I)
    (P : BeepingProtocol (Fin n) (fun _ ↦ LocalBroadcastInput n B)
      (fun _ ↦ LocalBroadcastOutput n B)) :
    ∃ msg : Fin n → Fin n → BitString B,
      ((runNoisyBeeping (completeBipartiteWithIsolated n Δ) P ε
          (localBroadcastInput (completeBipartiteWithIsolated n Δ) id msg)).toOuterMeasure
        {out | IsLocalBroadcastSolution (completeBipartiteWithIsolated n Δ) id msg out}).toReal ≤
        (2 : ℝ) ^ ((P.rounds : ℤ) - (Δ ^ 2 * B : ℤ)) := by
  classical
  let G := completeBipartiteWithIsolated n Δ
  let L := leftPart n Δ
  let R := rightPart n Δ
  let ι := L → R → BitString B
  let msgOf : ι → Fin n → Fin n → BitString B := fun f u w ↦
    if hu : u ∈ L then if hw : w ∈ R then f ⟨u, hu⟩ ⟨w, hw⟩ else fun _ ↦ false
    else fun _ ↦ false
  let inp : ι → Fin n → LocalBroadcastInput n B := fun f v ↦
    localBroadcastInput G id (msgOf f) v
  let inpR : ∀ u : R, LocalBroadcastInput n B := fun u ↦
    (u.1, L.image fun w ↦ (w, fun _ ↦ false))
  have hinpR : ∀ (f : ι) (u : R), inp f u.1 = inpR u := by
    intro f u
    simp only [inp, inpR, localBroadcastInput, id_eq]
    congr 1
    have hnbr : G.neighborFinset u.1 = L := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      exact completeBipartiteWithIsolated_adj_right u.2 w
    rw [hnbr]
    refine Finset.image_congr fun w _ ↦ ?_
    have hu_notL : u.1 ∉ L :=
      Finset.disjoint_right.mp (disjoint_leftPart_rightPart n Δ) u.2
    simp only [msgOf, dite_eq_right hu_notL]
  let extract : (∀ u : R, LocalBroadcastOutput n B) → (L → R → Finset (BitString B)) :=
    fun outR w u ↦ ((outR u).filter fun p ↦ p.1 = w.1).image Prod.snd
  let target : ι → (L → R → Finset (BitString B)) := fun f w u ↦ {f w u}
  have htarget : Function.Injective target := by
    intro f₁ f₂ h
    funext w u
    have hsing : ({f₁ w u} : Finset (BitString B)) = {f₂ w u} :=
      congrFun (congrFun h w) u
    exact Finset.singleton_injective hsing
  have hLR : ∀ u ∈ R, ∀ w : Fin n, G.Adj u w ↔ w ∈ L := fun _ hu w ↦
    completeBipartiteWithIsolated_adj_right hu w
  obtain ⟨f, hf⟩ := exists_hard_instance_prob_le_two_pow_div G P ε L R hLR inp inpR hinpR
    extract target htarget
  refine ⟨msgOf f, ?_⟩
  have hsub : {out | IsLocalBroadcastSolution G id (msgOf f) out} ⊆
      {out | extract (fun u : R ↦ out u.1) = target f} := by
    intro out hout
    funext w u
    simp only [extract, target]
    rw [hout u.1, localBroadcastExpected]
    have hnbr : G.neighborFinset u.1 = L := by
      ext x
      rw [SimpleGraph.mem_neighborFinset]
      exact completeBipartiteWithIsolated_adj_right u.2 x
    rw [hnbr]
    ext b
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_singleton, id_eq]
    constructor
    · rintro ⟨⟨idX, b'⟩, ⟨⟨x, _, hpair⟩, hid⟩, rfl⟩
      have hxw : x = w.1 := (Prod.mk.inj hpair).1.trans hid
      have hb_eq : msgOf f x u.1 = b' := (Prod.mk.inj hpair).2
      rw [← hb_eq, hxw]
      simp [msgOf, w.2, u.2]
    · rintro rfl
      refine ⟨(w.1, f w u), ⟨⟨w.1, w.2, ?_⟩, rfl⟩, rfl⟩
      simp [msgOf, w.2, u.2]
  have hcard_ι : Fintype.card ι = 2 ^ (Δ ^ 2 * B) := by
    simp only [ι, L, R, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool, Fintype.card_fin,
      card_leftPart h2Δ, card_rightPart h2Δ]
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  calc ((runNoisyBeeping G P ε (inp f)).toOuterMeasure
        {out | IsLocalBroadcastSolution G id (msgOf f) out}).toReal
      ≤ ((runNoisyBeeping G P ε (inp f)).toOuterMeasure
          {out | extract (fun u : R ↦ out u.1) = target f}).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          ((runNoisyBeeping G P ε (inp f)).toOuterMeasure.mono hsub)
    _ ≤ (2 : ℝ) ^ P.rounds / (Fintype.card ι : ℝ) := hf
    _ = (2 : ℝ) ^ ((P.rounds : ℤ) - (Δ ^ 2 * B : ℤ)) := by
        rw [hcard_ι, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) P.rounds,
          ← zpow_natCast (2 : ℝ) (Δ ^ 2 * B), ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
        push_cast
        rfl

/-- **Lemma (`main.tex:492`, round lower bound form)**: any beeping protocol (even noiseless,
`ε = 0`, or noisy, `ε : I`) that solves $B$-Bit Local Broadcast on $K_{\Delta,\Delta} \sqcup
\overline{K}_{n - 2\Delta}$ ($2\Delta \le n$) on every input with probability strictly greater than
$2^{-\frac{1}{2}\Delta^2 B}$ must run for strictly more than $\frac{1}{2}\Delta^2 B$ rounds
($\Omega(\Delta^2 B)$). -/
theorem lem_localBroadcast_beeping_lower {n Δ B : ℕ} (h2Δ : 2 * Δ ≤ n) (ε : I)
    (P : BeepingProtocol (Fin n) (fun _ ↦ LocalBroadcastInput n B)
      (fun _ ↦ LocalBroadcastOutput n B))
    (hsucc : ∀ msg : Fin n → Fin n → BitString B,
      (2 : ℝ) ^ (-((Δ ^ 2 * B : ℝ) / 2)) <
        ((runNoisyBeeping (completeBipartiteWithIsolated n Δ) P ε
            (localBroadcastInput (completeBipartiteWithIsolated n Δ) id msg)).toOuterMeasure
          {out | IsLocalBroadcastSolution (completeBipartiteWithIsolated n Δ) id msg out}).toReal) :
    Δ ^ 2 * B < 2 * P.rounds := by
  obtain ⟨msg, hle⟩ := lem_localBroadcast_beeping_lower_prob h2Δ ε P
  have hlt := (hsucc msg).trans_le hle
  by_contra h
  push Not at h
  have hexp : (((P.rounds : ℤ) - (Δ ^ 2 * B : ℤ) : ℤ) : ℝ) ≤ -((Δ ^ 2 * B : ℝ) / 2) := by
    have hR : (2 : ℝ) * (P.rounds : ℝ) ≤ (Δ ^ 2 * B : ℝ) := by exact_mod_cast h
    push_cast
    linarith
  have hpow : (2 : ℝ) ^ ((P.rounds : ℤ) - (Δ ^ 2 * B : ℤ)) ≤
      (2 : ℝ) ^ (-((Δ ^ 2 * B : ℝ) / 2)) := by
    rw [← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  linarith

/-- Specialization of `lem_localBroadcast_beeping_lower` to the noiseless beeping model
(`ε = 0`). -/
theorem lem_localBroadcast_noiseless_beeping_lower {n Δ B : ℕ} (h2Δ : 2 * Δ ≤ n)
    (P : BeepingProtocol (Fin n) (fun _ ↦ LocalBroadcastInput n B)
      (fun _ ↦ LocalBroadcastOutput n B))
    (hsucc : ∀ msg : Fin n → Fin n → BitString B,
      (2 : ℝ) ^ (-((Δ ^ 2 * B : ℝ) / 2)) <
        ((runNoiselessBeeping (completeBipartiteWithIsolated n Δ) P
            (localBroadcastInput (completeBipartiteWithIsolated n Δ) id msg)).toOuterMeasure
          {out | IsLocalBroadcastSolution (completeBipartiteWithIsolated n Δ) id msg out}).toReal) :
    Δ ^ 2 * B < 2 * P.rounds := by
  refine lem_localBroadcast_beeping_lower h2Δ 0 P fun msg ↦ ?_
  rw [runNoisyBeeping_zero]
  exact hsucc msg

end BeepingLowerBound

/-! ### Deterministic Upper Bounds in CONGEST and Broadcast CONGEST (`main.tex:508`) -/

section UpperBounds

/-- Extracts the `c`-th chunk of `ℓ` bits from a `B`-bit string (zero-padded past `B`). -/
def bitChunk {B ℓ : ℕ} (c : ℕ) (m : BitString B) : BitString ℓ :=
  fun i ↦ if h : c * ℓ + i.1 < B then m ⟨c * ℓ + i.1, h⟩ else false

/-- Writes an `ℓ`-bit chunk `s` into positions `[c * ℓ, (c + 1) * ℓ) ∩ [0, B)` of `buf`. -/
def writeBitChunk {B ℓ : ℕ} (c : ℕ) (buf : BitString B) (s : BitString ℓ) : BitString B :=
  fun j ↦ if h : c * ℓ ≤ j.1 ∧ j.1 < c * ℓ + ℓ then s ⟨j.1 - c * ℓ, by omega⟩ else buf j

private theorem writeBitChunk_eq_of_mem {B ℓ : ℕ} {c : ℕ} {buf m : BitString B} {j : Fin B}
    (hc : c * ℓ ≤ j.1) (hc2 : j.1 < c * ℓ + ℓ) :
    writeBitChunk (ℓ := ℓ) c buf (bitChunk (ℓ := ℓ) c m) j = m j := by
  simp only [writeBitChunk, hc, hc2, and_self, ↓reduceDIte, bitChunk]
  have hlt : c * ℓ + (j.1 - c * ℓ) < B := by omega
  simp only [hlt, ↓reduceDIte]
  congr 1
  exact Fin.ext (by dsimp; omega)

private theorem writeBitChunk_eq_of_not_mem {B ℓ : ℕ} {c : ℕ} {buf : BitString B}
    {s : BitString ℓ} {j : Fin B} (h : ¬ (c * ℓ ≤ j.1 ∧ j.1 < c * ℓ + ℓ)) :
    writeBitChunk c buf s j = buf j := by
  simp only [writeBitChunk, dite_eq_right h]

/-- Number of `ℓ`-bit chunks needed to transmit `B` bits (`⌈B / ℓ⌉`). -/
def numChunks (B ℓ : ℕ) : ℕ :=
  (B + ℓ - 1) / ℓ

theorem le_numChunks_mul {B ℓ : ℕ} (hℓ : 0 < ℓ) :
    B ≤ numChunks B ℓ * ℓ := by
  unfold numChunks
  have h1 := Nat.div_add_mod (B + ℓ - 1) ℓ
  have h2 := Nat.mod_lt (B + ℓ - 1) hℓ
  rw [mul_comm] at h1
  omega

/-- Deterministic `CONGEST` round-`c` send function for $B$-Bit Local Broadcast (`main.tex:513`). -/
noncomputable def lbCongestSend {V : Type*} {N B ℓ : ℕ}
    (nodeID : V ≃ Fin N) (_v : V) (c : Fin (numChunks B ℓ))
    (st : LocalBroadcastInput N B × (V → BitString B)) (u : V) : BitString ℓ := by
  classical
  exact if h : ∃ m : BitString B, (nodeID u, m) ∈ st.1.2 then
    bitChunk c.1 (Classical.choose h)
  else
    fun _ ↦ false

/-- Deterministic `CONGEST` round-`c` transition for $B$-Bit Local Broadcast (`main.tex:513`). -/
def lbCongestTransition {V : Type*} {N B ℓ : ℕ}
    (_v : V) (c : Fin (numChunks B ℓ))
    (st : LocalBroadcastInput N B × (V → BitString B))
    (inbox : V → Option (BitString ℓ)) :
    LocalBroadcastInput N B × (V → BitString B) :=
  (st.1, fun u ↦ match inbox u with
    | some s => writeBitChunk c.1 (st.2 u) s
    | none => st.2 u)

/-- Deterministic `⌈B / log₂ N⌉`-round `CONGEST` protocol solving $B$-Bit Local Broadcast with
`Nat.clog 2 N`-bit messages (`main.tex:508-514`). -/
noncomputable abbrev localBroadcastCongestProtocol {V : Type*} {N : ℕ}
    (B : ℕ) (nodeID : V ≃ Fin N) :
    CongestProtocol V (Nat.clog 2 N)
      (fun _ ↦ LocalBroadcastInput N B)
      (fun _ ↦ LocalBroadcastOutput N B) :=
  { State := fun _ ↦ LocalBroadcastInput N B × (V → BitString B)
    Rand := fun _ ↦ Unit
    rounds := numChunks B (Nat.clog 2 N)
    init := fun _ inpV _ ↦ (inpV, fun _ _ ↦ false)
    send := lbCongestSend nodeID
    transition := lbCongestTransition
    output := fun _ st ↦ st.1.2.image fun p ↦ (p.1, st.2 (nodeID.symm p.1)) }

/-- **Lemma (`main.tex:508`, CONGEST upper bound)**: for $N \ge 2$ (`nodeID : V ≃ Fin N`), $B$-Bit
Local Broadcast is solved deterministically in $\lceil B / \lceil \log_2 N \rceil \rceil$ rounds of
`CONGEST` with $\lceil \log_2 N \rceil$-bit messages. -/
theorem lem_localBroadcast_congest_upper {V : Type*} [Fintype V] {N : ℕ}
    (hN : 2 ≤ N) (B : ℕ) (nodeID : V ≃ Fin N) :
    let P := localBroadcastCongestProtocol B nodeID
    P.rounds = numChunks B (Nat.clog 2 N) ∧
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (msg : V → V → BitString B) (r : ∀ v, P.Rand v),
      IsLocalBroadcastSolution G nodeID msg
        (execCongest G P (localBroadcastInput G nodeID msg) r) := by
  classical
  intro P
  refine ⟨rfl, fun G _ msg r ↦ ?_⟩
  let ℓ := Nat.clog 2 N
  have hℓ : 0 < ℓ := Nat.clog_pos (by omega) hN
  have hst : ∀ (k : ℕ) (hk : k ≤ numChunks B ℓ) (v : V),
      (execCongestState G P (localBroadcastInput G nodeID msg) r k hk v).1 =
        localBroadcastInput G nodeID msg v ∧
      ∀ (u : V), G.Adj v u → ∀ (j : Fin B), j.1 < k * ℓ →
        (execCongestState G P (localBroadcastInput G nodeID msg) r k hk v).2 u j = msg u v j := by
    intro k
    induction k with
    | zero =>
      intro _ v
      simp only [execCongestState_zero, Nat.zero_mul]
      exact ⟨rfl, fun _ _ j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk v
      have hk' : k ≤ numChunks B ℓ := Nat.le_of_succ_le hk
      rw [execCongestState_succ, congestStep_apply]
      change (lbCongestTransition v ⟨k, hk⟩ _ _).1 = _ ∧
        ∀ u, G.Adj v u → ∀ j : Fin B, j.1 < (k + 1) * ℓ →
          (lbCongestTransition v ⟨k, hk⟩ _ _).2 u j = msg u v j
      unfold lbCongestTransition
      refine ⟨(ih hk' v).1, fun u hadj j hj ↦ ?_⟩
      simp only [ite_eq_left hadj]
      have hsend : P.send u ⟨k, hk⟩
          (execCongestState G P (localBroadcastInput G nodeID msg) r k hk' u) v =
          bitChunk k (msg u v) := by
        change lbCongestSend nodeID u ⟨k, hk⟩ _ v = _
        unfold lbCongestSend
        rw [(ih hk' u).1]
        have hmem : ∀ m : BitString B,
            (nodeID v, m) ∈ (localBroadcastInput G nodeID msg u).2 ↔ m = msg u v := by
          intro m
          simp only [localBroadcastInput, Finset.mem_image, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨w, _, hpair⟩
            have hw : w = v := nodeID.injective (Prod.mk.inj hpair).1
            subst hw
            exact (Prod.mk.inj hpair).2.symm
          · rintro rfl
            exact ⟨v, hadj.symm, rfl⟩
        have hex : ∃ m : BitString B, (nodeID v, m) ∈ (localBroadcastInput G nodeID msg u).2 :=
          ⟨msg u v, (hmem _).mpr rfl⟩
        rw [dite_eq_left hex, (hmem (Classical.choose hex)).mp (Classical.choose_spec hex)]
      rw [hsend]
      by_cases hlow : k * ℓ ≤ j.1
      · have hhi : j.1 < k * ℓ + ℓ := by
          have := Nat.add_mul k 1 ℓ
          omega
        exact writeBitChunk_eq_of_mem hlow hhi
      · have hnot : ¬ (k * ℓ ≤ j.1 ∧ j.1 < k * ℓ + ℓ) := fun h ↦ hlow h.1
        rw [writeBitChunk_eq_of_not_mem hnot]
        exact (ih hk' v).2 u hadj j (by omega)
  intro v
  rw [execCongest_apply]
  change ((execCongestState G P (localBroadcastInput G nodeID msg) r _ le_rfl v).1.2).image
      (fun p ↦ (p.1, (execCongestState G P (localBroadcastInput G nodeID msg) r _ le_rfl v).2
        (nodeID.symm p.1))) = localBroadcastExpected G nodeID msg v
  have hfinal := hst (numChunks B ℓ) le_rfl v
  rw [hfinal.1, localBroadcastInput, localBroadcastExpected, Finset.image_image]
  refine Finset.image_congr fun u hu ↦ ?_
  have hadj : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  congr 1
  funext j
  exact hfinal.2 u hadj j (j.isLt.trans_le (le_numChunks_mul hℓ))

/-- Packs `(valid, srcID, dstID, chunk)` into a `4 * ℓ`-bit `Broadcast CONGEST` message. -/
def packLBChunk {n ℓ : ℕ} (valid : Bool) (src dst : Fin n) (chunk : BitString ℓ) :
    BitString (4 * ℓ) :=
  zeroExtend (Fin.cons valid (Fin.append (indexBits src) (Fin.append (indexBits dst) chunk)))

theorem packLBChunk_injective {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hlog : Nat.clog 2 n ≤ ℓ)
    {v₁ v₂ : Bool} {s₁ s₂ d₁ d₂ : Fin n} {c₁ c₂ : BitString ℓ}
    (h : packLBChunk (n := n) (ℓ := ℓ) v₁ s₁ d₁ c₁ = packLBChunk v₂ s₂ d₂ c₂) :
    v₁ = v₂ ∧ s₁ = s₂ ∧ d₁ = d₂ ∧ c₁ = c₂ := by
  have hle : (Nat.clog 2 n + (Nat.clog 2 n + ℓ)) + 1 ≤ 4 * ℓ := by omega
  have hbody := zeroExtend_injective hle h
  have hv : v₁ = v₂ := by
    have := congrFun hbody 0
    simpa using this
  have htail : Fin.append (indexBits s₁) (Fin.append (indexBits d₁) c₁) =
      Fin.append (indexBits s₂) (Fin.append (indexBits d₂) c₂) := by
    have := congrArg Fin.tail hbody
    simpa using this
  have hs : s₁ = s₂ := by
    have := congrArg fstBits htail
    simp only [fstBits_append] at this
    exact indexBits_injective this
  have hsnd := congrArg sndBits htail
  simp only [sndBits_append] at hsnd
  have hd : d₁ = d₂ := by
    have := congrArg fstBits hsnd
    simp only [fstBits_append] at this
    exact indexBits_injective this
  have hc : c₁ = c₂ := by
    have := congrArg sndBits hsnd
    simpa only [sndBits_append] using this
  exact ⟨hv, hs, hd, hc⟩

/-- Local state for the deterministic `Broadcast CONGEST` protocol solving $B$-Bit Local
Broadcast. -/
structure LBBroadState (N B : ℕ) where
  /-- Node's own input `(myID, set of outgoing pairs)`. -/
  input : LocalBroadcastInput N B
  /-- Deterministically ordered list of outgoing neighbor IDs. -/
  nbrIDs : List (Fin N)
  /-- Buffer of incoming `B`-bit messages indexed by sender ID. -/
  buf : Fin N → BitString B

/-- Round-`t` broadcast function for the deterministic `Broadcast CONGEST` Local Broadcast
protocol (`main.tex:513`). -/
noncomputable def lbBCongestBroadcast {V : Type*} {N B ℓ : ℕ}
    (Δ : ℕ) (_v : V) (t : Fin (Δ * numChunks B ℓ))
    (st : LBBroadState N B) : BitString (4 * ℓ) := by
  classical
  let k := t.1 / numChunks B ℓ
  let c := t.1 % numChunks B ℓ
  exact match st.nbrIDs[k]? with
    | some dstID =>
      if h : ∃ m : BitString B, (dstID, m) ∈ st.input.2 then
        packLBChunk true st.input.1 dstID (bitChunk c (Classical.choose h))
      else
        packLBChunk false st.input.1 st.input.1 (fun _ ↦ false)
    | none => packLBChunk false st.input.1 st.input.1 (fun _ ↦ false)

/-- Round-`t` transition function for the deterministic `Broadcast CONGEST` Local Broadcast
protocol (`main.tex:513`). -/
noncomputable def lbBCongestTransition {V : Type*} {N B ℓ : ℕ}
    (Δ : ℕ) (_v : V) (t : Fin (Δ * numChunks B ℓ))
    (st : LBBroadState N B) (received : Multiset (BitString (4 * ℓ))) :
    LBBroadState N B := by
  classical
  let c := t.1 % numChunks B ℓ
  exact { st with
    buf := fun srcID ↦
      if h : ∃ s : BitString ℓ,
          packLBChunk (n := N) (ℓ := ℓ) true srcID st.input.1 s ∈ received then
        writeBitChunk c (st.buf srcID) (Classical.choose h)
      else
        st.buf srcID }

/-- Deterministic `Δ * ⌈B / log₂ N⌉`-round `Broadcast CONGEST` protocol solving $B$-Bit Local
Broadcast with `4 * Nat.clog 2 N`-bit messages (`main.tex:508-514`). -/
noncomputable abbrev localBroadcastBCongestProtocol {V : Type*}
    (N Δ B : ℕ) :
    BroadcastCongestProtocol V (4 * Nat.clog 2 N)
      (fun _ ↦ LocalBroadcastInput N B)
      (fun _ ↦ LocalBroadcastOutput N B) :=
  { State := fun _ ↦ LBBroadState N B
    Rand := fun _ ↦ Unit
    rounds := Δ * numChunks B (Nat.clog 2 N)
    init := fun _ inpV _ ↦
      let ids := (List.finRange N).filter fun idU ↦
        decide (∃ m : BitString B, (idU, m) ∈ inpV.2)
      ⟨inpV, ids, fun _ _ ↦ false⟩
    broadcast := lbBCongestBroadcast Δ
    transition := lbBCongestTransition Δ
    output := fun _ st ↦ st.input.2.image fun p ↦ (p.1, st.buf p.1) }

/-- **Lemma (`main.tex:508`, Broadcast CONGEST upper bound)**: for $N \ge 2$ and $B \ge 1$, $B$-Bit
Local Broadcast is solved deterministically in $\Delta \lceil B / \lceil \log_2 N \rceil \rceil$
rounds of `Broadcast CONGEST` with $4 \lceil \log_2 N \rceil$-bit messages on every graph of
maximum degree at most $\Delta$ with unique node IDs `nodeID : V ≃ Fin N`. -/
theorem lem_localBroadcast_bcongest_upper {V : Type*} [Fintype V] {N : ℕ}
    (hN : 2 ≤ N) (Δ : ℕ) {B : ℕ} (hB : 1 ≤ B) :
    let P := localBroadcastBCongestProtocol (V := V) N Δ B
    P.rounds = Δ * numChunks B (Nat.clog 2 N) ∧
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v : V, G.degree v ≤ Δ) →
      ∀ (nodeID : V ≃ Fin N)
        (msg : V → V → BitString B) (r : ∀ v, P.Rand v),
      IsLocalBroadcastSolution G nodeID msg
        (execBroadcastCongest G P (localBroadcastInput G nodeID msg) r) := by
  classical
  intro P
  refine ⟨rfl, fun G _ hΔ nodeID msg r ↦ ?_⟩
  let ℓ := Nat.clog 2 N
  let C := numChunks B ℓ
  have hℓ : 1 ≤ ℓ := Nat.clog_pos (by omega) hN
  have hchunks : 0 < C := Nat.div_pos (by omega) (by omega)
  let targetIDs (v : V) : List (Fin N) :=
    (List.finRange N).filter fun idU ↦ decide (G.Adj v (nodeID.symm idU))
  have hmem_target : ∀ v : V, ∀ idU : Fin N,
      idU ∈ targetIDs v ↔ G.Adj v (nodeID.symm idU) := by
    intro v idU
    simp [targetIDs]
  have hnodup_target : ∀ v : V, (targetIDs v).Nodup := fun v ↦
    (List.nodup_finRange N).filter _
  have hlen_target : ∀ v : V, (targetIDs v).length = G.degree v := by
    intro v
    have htoFinset : (targetIDs v).toFinset = (G.neighborFinset v).image nodeID := by
      ext idU
      simp only [List.mem_toFinset, hmem_target, Finset.mem_image, SimpleGraph.mem_neighborFinset]
      constructor
      · intro hadj
        exact ⟨nodeID.symm idU, hadj, nodeID.apply_symm_apply idU⟩
      · rintro ⟨w, hw, rfl⟩
        simpa using hw
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective _ nodeID.injective, ← htoFinset,
      List.toFinset_card_of_nodup (hnodup_target v)]
  have hinit_ids : ∀ v : V,
      ((List.finRange N).filter fun idU ↦
        decide (∃ m : BitString B, (idU, m) ∈ (localBroadcastInput G nodeID msg v).2)) =
      targetIDs v := by
    intro v
    refine List.filter_congr fun idU _ ↦ ?_
    simp only [decide_eq_decide, localBroadcastInput, Finset.mem_image,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨m, u, hu, hpair⟩
      have hid : nodeID u = idU := (Prod.mk.inj hpair).1
      rw [← hid, Equiv.symm_apply_apply]
      exact hu
    · intro hadj
      exact ⟨msg v (nodeID.symm idU), nodeID.symm idU, hadj,
        Prod.ext (nodeID.apply_symm_apply idU) rfl⟩
  -- Main invariant over `t ≤ Δ * C` rounds.
  have hinv : ∀ (t : ℕ) (ht : t ≤ Δ * C) (v : V),
      (execBroadcastCongestState G P (localBroadcastInput G nodeID msg) r t ht v).input =
        localBroadcastInput G nodeID msg v ∧
      (execBroadcastCongestState G P (localBroadcastInput G nodeID msg) r t ht v).nbrIDs =
        targetIDs v ∧
      ∀ (u : V), G.Adj v u →
        ∀ (j : Fin B),
          (∃ i : ℕ, i < t ∧ (targetIDs u)[i / C]? = some (nodeID v) ∧
            (i % C) * ℓ ≤ j.1 ∧ j.1 < (i % C) * ℓ + ℓ) →
          (execBroadcastCongestState G P (localBroadcastInput G nodeID msg) r t ht v).buf
            (nodeID u) j = msg u v j := by
    intro t
    induction t with
    | zero =>
      intro _ v
      simp only [execBroadcastCongestState_zero]
      exact ⟨rfl, hinit_ids v, fun _ _ _ ⟨_, hi, _⟩ ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ t ih =>
      intro ht v
      have ht' : t ≤ Δ * C := Nat.le_of_succ_le ht
      have hbc : ∀ x : V,
          P.broadcast x ⟨t, ht⟩
            (execBroadcastCongestState G P (localBroadcastInput G nodeID msg) r t ht' x) =
            match (targetIDs x)[t / C]? with
            | some dstID =>
              packLBChunk (n := N) (ℓ := ℓ) true (nodeID x) dstID
                (bitChunk (t % C) (msg x (nodeID.symm dstID)))
            | none => packLBChunk false (nodeID x) (nodeID x) (fun _ ↦ false) := by
        intro x
        change lbBCongestBroadcast Δ x ⟨t, ht⟩ _ = _
        unfold lbBCongestBroadcast
        rw [(ih ht' x).1, (ih ht' x).2.1]
        dsimp only
        change (match (targetIDs x)[t / C]? with
          | some dstID =>
            if h : ∃ m : BitString B, (dstID, m) ∈ (localBroadcastInput G nodeID msg x).2 then
              packLBChunk true (localBroadcastInput G nodeID msg x).1 dstID
                (bitChunk (t % C) (Classical.choose h))
            else
              packLBChunk false (localBroadcastInput G nodeID msg x).1
                (localBroadcastInput G nodeID msg x).1 (fun _ ↦ false)
          | none =>
            packLBChunk false (localBroadcastInput G nodeID msg x).1
              (localBroadcastInput G nodeID msg x).1 (fun _ ↦ false)) = _
        cases hxget : (targetIDs x)[t / C]? with
        | none => rfl
        | some dstID =>
          have hmem_t : dstID ∈ targetIDs x := List.mem_of_getElem? hxget
          have hadj_x : G.Adj x (nodeID.symm dstID) := (hmem_target x dstID).mp hmem_t
          have hmem : ∀ m : BitString B,
              (dstID, m) ∈ (localBroadcastInput G nodeID msg x).2 ↔
                m = msg x (nodeID.symm dstID) := by
            intro m
            simp only [localBroadcastInput, Finset.mem_image, SimpleGraph.mem_neighborFinset]
            constructor
            · rintro ⟨w, _, hpair⟩
              have hw : w = nodeID.symm dstID :=
                nodeID.injective ((Prod.mk.inj hpair).1.trans (nodeID.apply_symm_apply dstID).symm)
              subst hw
              exact (Prod.mk.inj hpair).2.symm
            · rintro rfl
              exact ⟨nodeID.symm dstID, hadj_x, Prod.ext (nodeID.apply_symm_apply dstID) rfl⟩
          have hex : ∃ m : BitString B, (dstID, m) ∈ (localBroadcastInput G nodeID msg x).2 :=
            ⟨msg x (nodeID.symm dstID), (hmem _).mpr rfl⟩
          dsimp only
          rw [dite_eq_left hex, (hmem (Classical.choose hex)).mp (Classical.choose_spec hex)]
          rfl
      rw [execBroadcastCongestState_succ, broadcastCongestStep_apply]
      simp only [hbc]
      change (lbBCongestTransition Δ v ⟨t, ht⟩ _ _).input = _ ∧
        (lbBCongestTransition Δ v ⟨t, ht⟩ _ _).nbrIDs = _ ∧
        ∀ u, G.Adj v u → ∀ j : Fin B, _ →
          (lbBCongestTransition Δ v ⟨t, ht⟩ _ _).buf (nodeID u) j = msg u v j
      unfold lbBCongestTransition
      refine ⟨(ih ht' v).1, (ih ht' v).2.1, fun u hadj j ⟨i, hi_lt, hget_i, hlow_i, hhi_i⟩ ↦ ?_⟩
      dsimp only
      rw [(ih ht' v).1]
      have harr : ∀ s : BitString ℓ,
          (packLBChunk (n := N) (ℓ := ℓ) true (nodeID u)
            (localBroadcastInput G nodeID msg v).1 s ∈
            (G.neighborFinset v).val.map fun x ↦
              match (targetIDs x)[t / C]? with
              | some dstID =>
                packLBChunk (n := N) (ℓ := ℓ) true (nodeID x) dstID
                  (bitChunk (t % C) (msg x (nodeID.symm dstID)))
              | none => packLBChunk false (nodeID x) (nodeID x) (fun _ ↦ false)) ↔
            ((targetIDs u)[t / C]? = some (nodeID v) ∧ s = bitChunk (t % C) (msg u v)) := by
        intro s
        simp only [localBroadcastInput, Multiset.mem_map, Finset.mem_val,
          SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨x, _, hpack⟩
          cases hxget : (targetIDs x)[t / C]? with
          | none =>
            rw [hxget] at hpack
            obtain ⟨hvf, _, _, _⟩ := packLBChunk_injective hℓ le_rfl hpack
            exact absurd hvf Bool.false_ne_true
          | some dstID =>
            rw [hxget] at hpack
            obtain ⟨_, hs, hd, hc⟩ := packLBChunk_injective hℓ le_rfl hpack
            have hxu : x = u := nodeID.injective hs
            subst hxu
            subst hd
            simp only [Equiv.symm_apply_apply] at hc
            exact ⟨hxget, hc.symm⟩
        · rintro ⟨hget, rfl⟩
          exact ⟨u, hadj, by rw [hget]; simp⟩
      by_cases hnow : (targetIDs u)[t / C]? = some (nodeID v)
      · have hex : ∃ s : BitString ℓ,
            packLBChunk (n := N) (ℓ := ℓ) true (nodeID u)
              (localBroadcastInput G nodeID msg v).1 s ∈
              (G.neighborFinset v).val.map fun x ↦
                match (targetIDs x)[t / C]? with
                | some dstID =>
                  packLBChunk (n := N) (ℓ := ℓ) true (nodeID x) dstID
                    (bitChunk (t % C) (msg x (nodeID.symm dstID)))
                | none => packLBChunk false (nodeID x) (nodeID x) (fun _ ↦ false) :=
          ⟨bitChunk (t % C) (msg u v), (harr _).mpr ⟨hnow, rfl⟩⟩
        rw [dite_eq_left hex]
        have hch := ((harr (Classical.choose hex)).mp (Classical.choose_spec hex)).2
        rw [hch]
        by_cases hwin : (t % C) * ℓ ≤ j.1 ∧ j.1 < (t % C) * ℓ + ℓ
        · exact writeBitChunk_eq_of_mem hwin.1 hwin.2
        · rw [writeBitChunk_eq_of_not_mem hwin]
          have hit_ne : i ≠ t := by
            rintro rfl
            exact hwin ⟨hlow_i, hhi_i⟩
          exact (ih ht' v).2.2 u hadj j ⟨i, by omega, hget_i, hlow_i, hhi_i⟩
      · have hnex : ¬ ∃ s : BitString ℓ,
            packLBChunk (n := N) (ℓ := ℓ) true (nodeID u)
              (localBroadcastInput G nodeID msg v).1 s ∈
              (G.neighborFinset v).val.map fun x ↦
                match (targetIDs x)[t / C]? with
                | some dstID =>
                  packLBChunk (n := N) (ℓ := ℓ) true (nodeID x) dstID
                    (bitChunk (t % C) (msg x (nodeID.symm dstID)))
                | none => packLBChunk false (nodeID x) (nodeID x) (fun _ ↦ false) := by
          rintro ⟨s, hs⟩
          exact hnow ((harr s).mp hs).1
        rw [dite_eq_right hnex]
        have hit_ne : i ≠ t := by
          rintro rfl
          exact hnow hget_i
        exact (ih ht' v).2.2 u hadj j ⟨i, by omega, hget_i, hlow_i, hhi_i⟩
  intro v
  rw [execBroadcastCongest_apply]
  have hfinal := hinv (Δ * C) le_rfl v
  change ((execBroadcastCongestState G P (localBroadcastInput G nodeID msg) r
      _ le_rfl v).input.2).image
      (fun p ↦ (p.1, (execBroadcastCongestState G P (localBroadcastInput G nodeID msg) r
        _ le_rfl v).buf p.1)) = localBroadcastExpected G nodeID msg v
  rw [hfinal.1, localBroadcastInput, localBroadcastExpected, Finset.image_image]
  refine Finset.image_congr fun u hu ↦ ?_
  have hadj : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
  simp only [Function.comp_apply]
  congr 1
  funext j
  have hmem_u : nodeID v ∈ targetIDs u := (hmem_target u (nodeID v)).mpr (by simpa using hadj.symm)
  obtain ⟨k, hk_len, hk_get⟩ := List.getElem_of_mem hmem_u
  have hk_lt : k < Δ := hk_len.trans_le ((hlen_target u).symm ▸ hΔ u)
  let c := j.1 / ℓ
  have hc_lt : c < C := by
    have hjB : j.1 < C * ℓ := j.isLt.trans_le (le_numChunks_mul (by omega))
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hjB)
  let i := k * C + c
  have hi_lt : i < Δ * C := by
    have h1 : (k + 1) * C ≤ Δ * C := Nat.mul_le_mul_right C hk_lt
    have := Nat.add_mul k 1 C
    dsimp only [i]
    omega
  have hi_div : i / C = k := by
    dsimp only [i]
    rw [Nat.add_div_of_dvd_right (dvd_mul_left C k), Nat.mul_div_cancel _ hchunks,
      Nat.div_eq_of_lt hc_lt, add_zero]
  have hi_mod : i % C = c := by
    dsimp only [i]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc_lt]
  have hget_opt : (targetIDs u)[i / C]? = some (nodeID v) := by
    rw [hi_div, List.getElem?_eq_getElem hk_len, hk_get]
  have hlow : (i % C) * ℓ ≤ j.1 := by
    rw [hi_mod]
    exact Nat.div_mul_le_self j.1 ℓ
  have hhi : j.1 < (i % C) * ℓ + ℓ := by
    rw [hi_mod]
    dsimp only [c]
    have h1 := Nat.div_add_mod j.1 ℓ
    have h2 := Nat.mod_lt j.1 (by omega : 0 < ℓ)
    rw [mul_comm] at h1
    omega
  exact hfinal.2.2 u hadj j ⟨i, hi_lt, hget_opt, hlow, hhi⟩

end UpperBounds

/-! ### Simulation Overhead Corollaries & Refutation of `main.tex:517` Typo -/

section OverheadCorollaries

/-- **Corollary (`main.tex:516`, repaired)**: for any $n \ge 2$ and $1 \le \Delta \le n / 2$
(letting $\ell = \lceil \log_2 n \rceil \ge 1$):
1. There is a deterministic $\Delta$-round `Broadcast CONGEST` protocol (`4 ℓ`-bit messages) whose
   simulation on $K_{\Delta,\Delta} \sqcup \overline{K}_{n - 2\Delta}$ by any (noiseless or noisy)
   beeping protocol `Q` succeeding with probability $> 2^{-\frac{1}{2}\Delta^2 \ell}$ requires
   `2 * Q.rounds > (Δ * ℓ) * T_BC` — i.e., **$\Omega(\Delta \log n)$ overhead**.
2. There is a deterministic $1$-round `CONGEST` protocol (`ℓ`-bit messages) whose simulation on
   $K_{\Delta,\Delta} \sqcup \overline{K}_{n - 2\Delta}$ by any (noiseless or noisy) beeping
   protocol `Q` succeeding with probability $> 2^{-\frac{1}{2}\Delta^2 \ell}$ requires
   `2 * Q.rounds > (Δ^2 * ℓ) * T_C` — i.e., **$\Omega(\Delta^2 \log n)$ overhead**. -/
theorem cor_simulation_overhead_lower {n Δ : ℕ} (hn : 2 ≤ n) (h2Δ : 2 * Δ ≤ n) (ε : I) :
    let ℓ := Nat.clog 2 n
    let G := completeBipartiteWithIsolated n Δ
    (∃ P_BC : BroadcastCongestProtocol.{0, 0, 0, 0, 0} (Fin n) (4 * ℓ)
        (fun _ ↦ LocalBroadcastInput n ℓ) (fun _ ↦ LocalBroadcastOutput n ℓ),
      P_BC.rounds = Δ ∧
      (∀ (msg : Fin n → Fin n → BitString ℓ) (r : ∀ v, P_BC.Rand v),
        IsLocalBroadcastSolution G id msg
          (execBroadcastCongest G P_BC (localBroadcastInput G id msg) r)) ∧
      ∀ Q : BeepingProtocol (Fin n)
          (fun _ ↦ LocalBroadcastInput n ℓ) (fun _ ↦ LocalBroadcastOutput n ℓ),
        (∀ msg : Fin n → Fin n → BitString ℓ,
          (2 : ℝ) ^ (-((Δ ^ 2 * ℓ : ℝ) / 2)) <
            ((runNoisyBeeping G Q ε (localBroadcastInput G id msg)).toOuterMeasure
              {out | IsLocalBroadcastSolution G id msg out}).toReal) →
        (Δ * ℓ) * P_BC.rounds < 2 * Q.rounds) ∧
    (∃ P_C : CongestProtocol.{0, 0, 0, 0, 0} (Fin n) ℓ
        (fun _ ↦ LocalBroadcastInput n ℓ) (fun _ ↦ LocalBroadcastOutput n ℓ),
      P_C.rounds = 1 ∧
      (∀ (msg : Fin n → Fin n → BitString ℓ) (r : ∀ v, P_C.Rand v),
        IsLocalBroadcastSolution G id msg
          (execCongest G P_C (localBroadcastInput G id msg) r)) ∧
      ∀ Q : BeepingProtocol (Fin n)
          (fun _ ↦ LocalBroadcastInput n ℓ) (fun _ ↦ LocalBroadcastOutput n ℓ),
        (∀ msg : Fin n → Fin n → BitString ℓ,
          (2 : ℝ) ^ (-((Δ ^ 2 * ℓ : ℝ) / 2)) <
            ((runNoisyBeeping G Q ε (localBroadcastInput G id msg)).toOuterMeasure
              {out | IsLocalBroadcastSolution G id msg out}).toReal) →
        (Δ ^ 2 * ℓ) * P_C.rounds < 2 * Q.rounds) := by
  intro ℓ G
  have hℓ : 1 ≤ ℓ := Nat.clog_pos (by omega) hn
  have hchunks_eq : numChunks ℓ ℓ = 1 := by
    unfold numChunks
    have h1 : ℓ + ℓ - 1 = ℓ * 1 + (ℓ - 1) := by omega
    rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  constructor
  · have hup := lem_localBroadcast_bcongest_upper (V := Fin n) (N := n) hn Δ (B := ℓ) hℓ
    let P_BC := localBroadcastBCongestProtocol (V := Fin n) n Δ ℓ
    have hrounds : P_BC.rounds = Δ := by
      change Δ * numChunks ℓ ℓ = Δ
      rw [hchunks_eq, mul_one]
    refine ⟨P_BC, hrounds, fun msg r ↦ ?_, fun Q hQ ↦ ?_⟩
    · exact hup.2 G (completeBipartiteWithIsolated_degree_le h2Δ) (Equiv.refl (Fin n)) msg r
    · have hlow := lem_localBroadcast_beeping_lower h2Δ ε Q hQ
      rw [hrounds]
      have hmul : Δ * ℓ * Δ = Δ ^ 2 * ℓ := by ring
      omega
  · have hup := lem_localBroadcast_congest_upper (V := Fin n) (N := n) hn ℓ (Equiv.refl (Fin n))
    let P_C := localBroadcastCongestProtocol (V := Fin n) ℓ (Equiv.refl (Fin n))
    have hrounds : P_C.rounds = 1 := hchunks_eq
    refine ⟨P_C, hrounds, fun msg r ↦ hup.2 G msg r, fun Q hQ ↦ ?_⟩
    have hlow := lem_localBroadcast_beeping_lower h2Δ ε Q hQ
    rw [hrounds, mul_one]
    exact hlow

/-- Transports a `BroadcastCongestProtocol` across a definitional equality of message bit-lengths
while keeping `State`, `Rand`, and `rounds` definitionally unchanged. -/
private abbrev castBCongestMsgLen {V : Type*} {Input Output : V → Type*} {m₁ m₂ : ℕ}
    (h : m₁ = m₂) (P : BroadcastCongestProtocol V m₁ Input Output) :
    BroadcastCongestProtocol V m₂ Input Output :=
  { State := P.State
    Rand := P.Rand
    rounds := P.rounds
    init := P.init
    broadcast := fun v t st ↦ h ▸ P.broadcast v t st
    transition := fun v t st rec ↦ P.transition v t st (rec.map fun s ↦ h.symm ▸ s)
    output := P.output }

private theorem execBroadcastCongest_castBCongestMsgLen {V : Type*} [Fintype V]
    {Input Output : V → Type*} {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : BroadcastCongestProtocol V m₁ Input Output)
    (inp : ∀ v, Input v) (r : ∀ v, P.Rand v) :
    execBroadcastCongest G (castBCongestMsgLen h P) inp r =
      execBroadcastCongest G P inp r := by
  subst h
  have hst : ∀ (t : ℕ) (ht : t ≤ P.rounds),
      execBroadcastCongestState G (castBCongestMsgLen rfl P) inp r t ht =
        execBroadcastCongestState G P inp r t ht := by
    intro t
    induction t with
    | zero =>
      intro _
      funext v
      rw [execBroadcastCongestState_zero, execBroadcastCongestState_zero]
    | succ t ih =>
      intro ht
      funext v
      rw [execBroadcastCongestState_succ, execBroadcastCongestState_succ,
        broadcastCongestStep_apply, broadcastCongestStep_apply, ih (Nat.le_of_succ_le ht)]
      simp [castBCongestMsgLen]
  funext v
  rw [execBroadcastCongest_apply, execBroadcastCongest_apply, hst P.rounds le_rfl]

/-- **Refutation of the literal misprint in `main.tex:517`**: the second sentence of the
Corollary at `main.tex:517` literally states that *"Any simulation of `\bcongest` in the noiseless
(and noisy) beeping model has $\Omega(\Delta^2 \log n)$ overhead"* (a typographical slip for
`\congest`). By `thm_main`, for every constant `c > 0`, every noise rate `ε < 1/2`, and every
`(γ ≥ 1, d ≥ 1)`, there exist `n ≥ 2` and `Δ ≥ 1` (`2 Δ ≤ n`) such that **every** `T`-round
(`1 ≤ T ≤ n^d`) `Broadcast CONGEST` protocol with `γ ⌈log₂ n⌉`-bit messages admits a noisy-beeping
simulation achieving the same output with probability at least `1 - n^(-2)` in strictly fewer than
`c * Δ^2 * ⌈log₂ n⌉ * T` rounds, refuting any $\Omega(\Delta^2 \log n)$ universal lower bound on
`Broadcast CONGEST` simulation overhead. -/
theorem cor_bcongest_not_omega_delta_sq_log_n {ε : I} (hε : (ε : ℝ) < 1 / 2)
    {γ d : ℕ} (hγ : 1 ≤ γ) {c : ℝ} (hc : 0 < c) :
    ∃ (n Δ : ℕ), 2 ≤ n ∧ 1 ≤ Δ ∧ 2 * Δ ≤ n ∧
      ∀ {Input Output : Fin n → Type}
        (P : BroadcastCongestProtocol.{0, 0, 0, 0, 0} (Fin n) (γ * Nat.clog 2 n) Input Output),
        1 ≤ P.rounds → P.rounds ≤ n ^ d →
        ∃ (Q : BeepingProtocol.{0, 0, 0, 0, 0} (Fin n) Input Output)
          (proj : ∀ v, Q.Rand v → P.Rand v),
          (Q.rounds : ℝ) < c * (Δ : ℝ) ^ 2 * (Nat.clog 2 n : ℝ) * (P.rounds : ℝ) ∧
          ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
            (∀ v : Fin n, G.degree v ≤ Δ) →
            ∀ (inp : ∀ v, Input v),
              1 - (n : ℝ) ^ (-2 : ℤ) ≤
                ∑ r : ∀ v, Q.Rand v,
                  ((Cslib.Probability.PMF.uniformOfFintype (∀ v, Q.Rand v)) r).toReal *
                    ((beepingNoisePMF (Fin n) Q.rounds ε).toOuterMeasure
                      {η | execBeepingWithNoise G Q inp r η =
                        execBroadcastCongest G P inp (fun v ↦ proj v (r v))}).toReal := by
  let K : ℕ := 4 * (simConst (ε : ℝ) γ d) ^ 3 * γ
  let Δ : ℕ := Nat.ceil ((K : ℝ) / c) + 1
  let n : ℕ := 2 * Δ
  have hΔ1 : 1 ≤ Δ := by omega
  have hn2 : 2 ≤ n := by omega
  have hℓ1 : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by omega) hn2
  refine ⟨n, Δ, hn2, hΔ1, le_rfl, ?_⟩
  intro Input Output P hT1 hTd
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hmsg : γ * Nat.clog 2 n = γ * Nat.clog 2 (Fintype.card (Fin n)) := by rw [hcard]
  let P' := castBCongestMsgLen hmsg P
  obtain ⟨Q, proj, hrounds, hsim⟩ := thm_main (V := Fin n) (Δ := Δ) (γ := γ) (d := d)
    hε (by rw [hcard]; omega) hγ P' (by dsimp only [P', castBCongestMsgLen]; rw [hcard]; exact hTd)
  refine ⟨Q, proj, ?_, fun G _ hΔ inp ↦ ?_⟩
  · have hQ_le : Q.rounds ≤ K * Δ * Nat.clog 2 n * P.rounds := by
      have h1 : Q.rounds ≤
          2 * (simConst (ε : ℝ) γ d) ^ 3 * γ * (Δ + 1) * Nat.clog 2 n * P.rounds := by
        simpa [hcard, P', castBCongestMsgLen] using hrounds
      have h2 : 2 * (simConst (ε : ℝ) γ d) ^ 3 * γ * (Δ + 1) ≤ K * Δ := by
        have hΔ2 : Δ + 1 ≤ 2 * Δ := by omega
        have hK : K * Δ = 2 * (simConst (ε : ℝ) γ d) ^ 3 * γ * (2 * Δ) := by simp only [K]; ring
        rw [hK]
        exact Nat.mul_le_mul_left _ hΔ2
      exact h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2))
    have hQ_R : (Q.rounds : ℝ) ≤ (K : ℝ) * (Δ : ℝ) * (Nat.clog 2 n : ℝ) * (P.rounds : ℝ) := by
      exact_mod_cast hQ_le
    have hKc : (K : ℝ) < c * (Δ : ℝ) := by
      have hceil : (K : ℝ) / c ≤ (Nat.ceil ((K : ℝ) / c) : ℝ) := Nat.le_ceil _
      have hΔ_gt : (K : ℝ) / c < (Δ : ℝ) := by
        have : (Δ : ℝ) = (Nat.ceil ((K : ℝ) / c) : ℝ) + 1 := by
          simp only [Δ, Nat.cast_add, Nat.cast_one]
        linarith
      have hmul := (div_lt_iff₀ hc).mp hΔ_gt
      linarith
    have hpos_tail : (0 : ℝ) < (Δ : ℝ) * (Nat.clog 2 n : ℝ) * (P.rounds : ℝ) := by
      have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hℓ_pos : (0 : ℝ) < (Nat.clog 2 n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hT_pos : (0 : ℝ) < (P.rounds : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hstrict : (K : ℝ) * ((Δ : ℝ) * (Nat.clog 2 n : ℝ) * (P.rounds : ℝ)) <
        (c * (Δ : ℝ)) * ((Δ : ℝ) * (Nat.clog 2 n : ℝ) * (P.rounds : ℝ)) :=
      mul_lt_mul_of_pos_right hKc hpos_tail
    have hring1 : (K : ℝ) * ((Δ : ℝ) * (Nat.clog 2 n : ℝ) * (P.rounds : ℝ)) =
        (K : ℝ) * (Δ : ℝ) * (Nat.clog 2 n : ℝ) * (P.rounds : ℝ) := by ring
    have hring2 : (c * (Δ : ℝ)) * ((Δ : ℝ) * (Nat.clog 2 n : ℝ) * (P.rounds : ℝ)) =
        c * (Δ : ℝ) ^ 2 * (Nat.clog 2 n : ℝ) * (P.rounds : ℝ) := by ring
    linarith
  · have h := (hsim G hΔ inp).1
    simp only [P', execBroadcastCongest_castBCongestMsgLen] at h
    rw [hcard] at h
    exact h

/-- Non-degenerate joint-hypothesis witness for Section 5 on $K_{2, 2}$ (`n = 4`, `Δ = 2`,
`B = 2`), demonstrating that both upper-bound protocols solve a nontrivial `2`-Bit Local Broadcast
instance and that `cor_simulation_overhead_lower` applies with strictly positive bounds. -/
theorem exists_nondegenerate_localBroadcast :
    let G := completeBipartiteWithIsolated 4 2
    (∀ v : Fin 4, G.degree v ≤ 2) ∧
    (∃ u v : Fin 4, G.Adj u v) ∧
    (∀ msg : Fin 4 → Fin 4 → BitString 2,
      IsLocalBroadcastSolution G id msg
        (execCongest G (localBroadcastCongestProtocol (V := Fin 4) 2 (Equiv.refl (Fin 4)))
          (localBroadcastInput G id msg) (fun _ ↦ ()))) ∧
    (∀ msg : Fin 4 → Fin 4 → BitString 2,
      IsLocalBroadcastSolution G id msg
        (execBroadcastCongest G (localBroadcastBCongestProtocol (V := Fin 4) 4 2 2)
          (localBroadcastInput G id msg) (fun _ ↦ ()))) := by
  refine ⟨completeBipartiteWithIsolated_degree_le (by omega),
    ⟨⟨0, by omega⟩, ⟨2, by omega⟩, Or.inl ⟨by decide, by decide, by decide⟩⟩, ?_, ?_⟩
  · intro msg
    exact (lem_localBroadcast_congest_upper (V := Fin 4) (N := 4) (by omega) 2
      (Equiv.refl (Fin 4))).2 _ msg (fun _ ↦ ())
  · intro msg
    exact (lem_localBroadcast_bcongest_upper (V := Fin 4) (N := 4) (by omega) 2
      (B := 2) (by omega)).2 _ (completeBipartiteWithIsolated_degree_le (by omega))
      (Equiv.refl (Fin 4)) msg (fun _ ↦ ())

end OverheadCorollaries

end Papers.arxiv_2303_15346
