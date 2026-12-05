module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Jiang Zhu, "Communication-Efficient
   Distributed Graph Clustering and Sparsification under Duplication Models", arXiv:2302.09652,
   https://arxiv.org/abs/2302.09652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09652.Defs
public import Papers.arxiv_2302_09652.WeightedSpanners
public import Papers.arxiv_2302_09652.ResistanceAndBundles
public import Papers.arxiv_2302_09652.LightSparsifierStep
public import Papers.arxiv_2302_09652.SpectralSparsification
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.PMF.Event
public import Cslib.Probability.PMF

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distributed Spectral Sparsification in the Message-Passing Model (`thm:distributed`)

This module formalizes the coordinator message-passing half of **Theorem 3 (`thm:distributed`,
`main.tex:373, 582`)** of Chun Jiang Zhu (`arXiv:2302.09652`) under arbitrary edge duplication.

Every site decodes all prior round and peel spanners strictly from fixed offsets of its own private
`views j` (plus shared public coins `ω`), achieving worst-case communication cost
`T * t * ((2 * (numScales + 2 * T) + 1) * s * (mooreEdgeCap n k * edgeSlotBits n))` (`O~(n * s)`
bits for all `n, s`) while matching the sparsity and spectral approximation guarantees proved in
`SpectralSparsification.lean`.

## Main results

* `Papers.arxiv_2302_09652.thm_distributed_mp`
-/

public section

namespace Papers.arxiv_2302_09652

open Finset SimpleGraph Cslib.Probability
open scoped BigOperators

section MessagePassingAlgSS

/-- Pure sequential `t`-bundle output using `algSpannerOutput` (shared spec for MP peels). -/
noncomputable def tBundleMPOutput {n s : ℕ} (k numScales : ℕ) (w : Fin n → Fin n → ℝ)
    (D : DistributedGraph s (Fin n)) :
    (t : ℕ) → SimpleGraph (Fin n) → Fin t → SimpleGraph (Fin n)
  | 0, _ => Fin.elim0
  | t + 1, J_acc =>
      let J0 := algSpannerOutput k numScales w (fun j ↦ graphDiff (D j) J_acc)
      Fin.cons J0 (tBundleMPOutput k numScales w D t (J_acc ⊔ J0))

/-- Bit offset in every site's private view where the broadcast of peel `q` in round `r` starts. -/
def ssPeelOff (n M numScales' t r q : ℕ) : ℕ :=
  ((r * t + q + 1) * (numScales' + 1) - 1) * (M * edgeSlotBits n)

/-- Replay rounds `0, …, ℓ - 1` strictly from a site's private view `view` and shared coins `ω`
to recover `(seen_ℓ, pubW_ℓ, surv_ℓ)`. -/
noncomputable def decodeSSRoundState {n : ℕ} (M numScales' t T : ℕ)
    (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0)
    (ω : Fin T → Sym2 (Fin n) → Fin 4) (view : List Bool) :
    (ℓ : ℕ) → (ℓ ≤ T) → SimpleGraph (Fin n) × WeightedGraph (Fin n) × (Sym2 (Fin n) → Prop)
  | 0, _ => (⊥, WeightedGraph.zero, fun _ ↦ True)
  | r + 1, hle =>
      let st := decodeSSRoundState M numScales' t T w hw_nn hw_symm hw_self ω view r (by omega)
      let J_union := ⨆ q : Fin t,
        decodeGraphBits n M (sliceBits (ssPeelOff n M numScales' t r q.1) (M * edgeSlotBits n) view)
      let upd := updatePublicState w hw_nn hw_symm hw_self r st.1 st.2.1 J_union (ω ⟨r, by omega⟩)
      (upd.1, upd.2, fun e ↦ st.2.2 e ∧ ω ⟨r, by omega⟩ e = 0)

/-- Reconstruct the union `J_{ℓ, 0} ⊔ … ⊔ J_{ℓ, p - 1}` of already-peeled spanners in round `ℓ`
strictly from a site's private view `view`. -/
def decodeSSPeelAcc (n M numScales' t ℓ p : ℕ) (view : List Bool) : SimpleGraph (Fin n) :=
  ⨆ q : Fin p,
    decodeGraphBits n M (sliceBits (ssPeelOff n M numScales' t ℓ q.1) (M * edgeSlotBits n) view)

/-- One message-passing turn during round `ℓ`, peel `p`, scale `scaleIdx`, at site `j`:
the coordinator sends `H` (`M * edgeSlotBits n` bits) to site `j`; site `j` reconstructs
`(seen_ℓ, pubW_ℓ, surv_ℓ)` and `J_acc` strictly from its private `view` and shared coins `ω`,
updates `H` on its local residual graph, and sends back `encodeGraphBits n M H'`. -/
noncomputable def mpSSSiteTurn {n s : ℕ} (hs : 0 < s) (k M numScales' t T ℓ p scaleIdx : ℕ)
    (hℓ : ℓ ≤ T) (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0) (W_max : ℝ)
    (ω : Fin T → Sym2 (Fin n) → Fin 4) (j : Fin s) (H : SimpleGraph (Fin n)) :
    MessagePassingProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)) :=
  MessagePassingProtocol.coordSendList j (List.ofFn (encodeGraphBits n M H))
    (MessagePassingProtocol.siteSendBits j (M * edgeSlotBits n)
      (fun Gj view ↦
        let Hrec := decodeGraphBits n M (takeTailBits (M * edgeSlotBits n) view)
        let st := decodeSSRoundState M numScales' t T w hw_nn hw_symm hw_self ω view ℓ hℓ
        let Jacc := decodeSSPeelAcc n M numScales' t ℓ p view
        let res := roundResistance w W_max ℓ st.1 st.2.1
        let Glocal := graphDiff (siteRoundGraph hs st.1 st.2.1 st.2.2 j Gj) Jacc
        encodeGraphBits n M (siteScaleStep k res scaleIdx Hrec Glocal))
      (fun bits ↦ .output (decodeGraphBits n M bits)))

/-- Sequential schedule of message-passing site turns for peel `p` of round `ℓ`. -/
noncomputable def mpSSPeelSchedule {n s : ℕ} (hs : 0 < s) (k M numScales' t T ℓ p : ℕ)
    (hℓ : ℓ ≤ T) (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0) (W_max : ℝ)
    (ω : Fin T → Sym2 (Fin n) → Fin 4) :
    List (ℕ × Fin s) → SimpleGraph (Fin n) →
    MessagePassingProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n))
  | [], H => .output H
  | (scaleIdx, j) :: rest, H =>
      (mpSSSiteTurn hs k M numScales' t T ℓ p scaleIdx hℓ w hw_nn hw_symm hw_self W_max ω j H).bind
        fun H' ↦
          mpSSPeelSchedule hs k M numScales' t T ℓ p hℓ w hw_nn hw_symm hw_self W_max ω rest H'

/-- Loop running `remPeels` peels starting at peel index `p` inside round `ℓ`, broadcasting each
peeled spanner `J_{ℓ, p}` to all `s` sites. -/
noncomputable def mpSSRoundPeels {n s : ℕ} (hs : 0 < s) (k numScales' t T ℓ : ℕ)
    (hℓ : ℓ ≤ T) (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0) (W_max : ℝ)
    (ω : Fin T → Sym2 (Fin n) → Fin 4) :
    (remPeels : ℕ) → (p : ℕ) →
    MessagePassingProtocol s (fun _ ↦ SimpleGraph (Fin n)) (Fin remPeels → SimpleGraph (Fin n))
  | 0, _ => .output Fin.elim0
  | remPeels + 1, p =>
      (mpSSPeelSchedule hs k (mooreEdgeCap n k) numScales' t T ℓ p hℓ w hw_nn hw_symm hw_self
          W_max ω (spannerSchedule numScales' s) ⊥).bind fun J0 ↦
        (mpBroadcastGraph (mooreEdgeCap n k) J0 (List.finRange s)).bind fun _ ↦
          (mpSSRoundPeels hs k numScales' t T ℓ hℓ w hw_nn hw_symm hw_self W_max ω
            remPeels (p + 1)).map
            (fun rest : Fin remPeels → SimpleGraph (Fin n) ↦
              (Fin.cons J0 rest : Fin (remPeels + 1) → SimpleGraph (Fin n)))

/-- Outer `T`-round message-passing loop for `alg:ss`: each round executes `t` peels via
`mpSSRoundPeels` and updates the coordinator's public state `(seen, pubW)` with shared coins `ω`. -/
noncomputable def algSSMPLoop {n s : ℕ} (hs : 0 < s) (t k numScales T : ℕ)
    (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0) (W_max : ℝ)
    (ω : Fin T → Sym2 (Fin n) → Fin 4) :
    (rem : ℕ) → (ℓ : ℕ) → (ℓ + rem = T) → SimpleGraph (Fin n) → WeightedGraph (Fin n) →
    MessagePassingProtocol s (fun _ ↦ SimpleGraph (Fin n)) (WeightedGraph (Fin n))
  | 0, _, _, _, pubW => .output pubW
  | rem + 1, ℓ, hsum, seen, pubW =>
      (mpSSRoundPeels hs k (numScales + 2 * T) t T ℓ (by omega) w hw_nn hw_symm hw_self W_max ω
          t 0).bind fun J ↦
        let J_union := ⨆ i : Fin t, J i
        let upd := updatePublicState w hw_nn hw_symm hw_self ℓ seen pubW J_union (ω ⟨ℓ, by omega⟩)
        algSSMPLoop hs t k numScales T w hw_nn hw_symm hw_self W_max ω
          rem (ℓ + 1) (by omega) upd.1 upd.2

private lemma depth_mpSSSiteTurn_le {n s : ℕ} (hs : 0 < s) (k M numScales' t T ℓ p scaleIdx : ℕ)
    (hℓ : ℓ ≤ T) (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0) (W_max : ℝ)
    (ω : Fin T → Sym2 (Fin n) → Fin 4) (j : Fin s) (H : SimpleGraph (Fin n)) :
    (mpSSSiteTurn hs k M numScales' t T ℓ p scaleIdx hℓ w hw_nn hw_symm hw_self W_max ω j H).depth ≤
      2 * (M * edgeSlotBits n) := by
  simp only [mpSSSiteTurn, MessagePassingProtocol.depth_coordSendList, List.length_ofFn]
  have hsend := MessagePassingProtocol.depth_siteSendBits_le (s := s)
    (X := fun _ ↦ SimpleGraph (Fin n)) j (M * edgeSlotBits n)
    (fun Gj view ↦
      let st := decodeSSRoundState M numScales' t T w hw_nn hw_symm hw_self ω view ℓ hℓ
      let res := roundResistance w W_max ℓ st.1 st.2.1
      let Gj_r := siteRoundGraph hs st.1 st.2.1 st.2.2 j Gj
      let J_acc := decodeSSPeelAcc n M numScales' t ℓ p view
      let Hrec := decodeGraphBits n M (takeTailBits (M * edgeSlotBits n) view)
      encodeGraphBits n M (siteScaleStep k res scaleIdx Hrec (graphDiff Gj_r J_acc)))
    (fun bits ↦ .output (decodeGraphBits n M bits)) (d := 0) (fun _ ↦ le_rfl)
  dsimp only at hsend ⊢
  omega

private lemma depth_mpSSPeelSchedule_le {n s : ℕ} (hs : 0 < s) (k M numScales' t T ℓ p : ℕ)
    (hℓ : ℓ ≤ T) (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0) (W_max : ℝ)
    (ω : Fin T → Sym2 (Fin n) → Fin 4) :
    ∀ (sched : List (ℕ × Fin s)) (H : SimpleGraph (Fin n)),
      (mpSSPeelSchedule hs k M numScales' t T ℓ p hℓ w hw_nn hw_symm hw_self
        W_max ω sched H).depth ≤
        sched.length * (2 * (M * edgeSlotBits n))
  | [], _ => by simp [mpSSPeelSchedule, MessagePassingProtocol.depth]
  | (scaleIdx, j) :: rest, H => by
      simp only [mpSSPeelSchedule, List.length_cons]
      have h1 := MessagePassingProtocol.depth_bind_le
        (mpSSSiteTurn hs k M numScales' t T ℓ p scaleIdx hℓ w hw_nn hw_symm hw_self W_max ω j H)
        (fun H' ↦ mpSSPeelSchedule hs k M numScales' t T ℓ p hℓ w hw_nn hw_symm hw_self W_max ω
          rest H')
        (d := rest.length * (2 * (M * edgeSlotBits n)))
        (fun H' ↦ depth_mpSSPeelSchedule_le hs k M numScales' t T ℓ p hℓ w hw_nn hw_symm hw_self
          W_max ω rest H')
      have h2 := depth_mpSSSiteTurn_le hs k M numScales' t T ℓ p scaleIdx hℓ w hw_nn hw_symm
        hw_self W_max ω j H
      have hmul : (rest.length + 1) * (2 * (M * edgeSlotBits n)) =
          2 * (M * edgeSlotBits n) + rest.length * (2 * (M * edgeSlotBits n)) := by ring
      omega

private lemma depth_mpSSRoundPeels_le {n s : ℕ} (hs : 0 < s) (k numScales' t T ℓ : ℕ)
    (hℓ : ℓ ≤ T) (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0) (W_max : ℝ)
    (ω : Fin T → Sym2 (Fin n) → Fin 4) :
    ∀ (remPeels p : ℕ),
      (mpSSRoundPeels hs k numScales' t T ℓ hℓ w hw_nn hw_symm hw_self W_max ω remPeels p).depth ≤
        remPeels * ((2 * numScales' + 1) * s * (mooreEdgeCap n k * edgeSlotBits n))
  | 0, _ => by simp [mpSSRoundPeels, MessagePassingProtocol.depth]
  | remPeels + 1, p => by
      simp only [mpSSRoundPeels]
      set B := mooreEdgeCap n k * edgeSlotBits n
      have hstep : (mpSSPeelSchedule hs k (mooreEdgeCap n k) numScales' t T ℓ p hℓ w hw_nn hw_symm
          hw_self W_max ω (spannerSchedule numScales' s) ⊥).depth ≤
          (numScales' * s) * (2 * B) := by
        simpa [length_spannerSchedule] using depth_mpSSPeelSchedule_le hs k (mooreEdgeCap n k)
          numScales' t T ℓ p hℓ w hw_nn hw_symm hw_self W_max ω (spannerSchedule numScales' s) ⊥
      have htail : ∀ J0 : SimpleGraph (Fin n),
          ((mpBroadcastGraph (mooreEdgeCap n k) J0 (List.finRange s)).bind fun _ ↦
            (mpSSRoundPeels hs k numScales' t T ℓ hℓ w hw_nn hw_symm hw_self W_max ω
              remPeels (p + 1)).map
              (fun rest : Fin remPeels → SimpleGraph (Fin n) ↦
                (Fin.cons J0 rest : Fin (remPeels + 1) → SimpleGraph (Fin n)))).depth ≤
            s * B + remPeels * ((2 * numScales' + 1) * s * B) := by
        intro J0
        let f : (Fin remPeels → SimpleGraph (Fin n)) → Fin (remPeels + 1) → SimpleGraph (Fin n) :=
          fun rest ↦ Fin.cons J0 rest
        have h2 := MessagePassingProtocol.depth_bind_le
          (mpBroadcastGraph (mooreEdgeCap n k) J0 (List.finRange s))
          (fun _ ↦ (mpSSRoundPeels hs k numScales' t T ℓ hℓ w hw_nn hw_symm hw_self W_max ω
            remPeels (p + 1)).map f)
          (d := remPeels * ((2 * numScales' + 1) * s * B))
          (fun _ ↦ (MessagePassingProtocol.depth_map_le f _).trans
            (depth_mpSSRoundPeels_le hs k numScales' t T ℓ hℓ w hw_nn hw_symm hw_self W_max ω
              remPeels (p + 1)))
        rw [depth_mpBroadcastGraph, List.length_finRange] at h2
        exact h2
      have h1 := MessagePassingProtocol.depth_bind_le
        (mpSSPeelSchedule hs k (mooreEdgeCap n k) numScales' t T ℓ p hℓ w hw_nn hw_symm hw_self
          W_max ω (spannerSchedule numScales' s) ⊥)
        (fun J0 ↦ (mpBroadcastGraph (mooreEdgeCap n k) J0 (List.finRange s)).bind fun _ ↦
          (mpSSRoundPeels hs k numScales' t T ℓ hℓ w hw_nn hw_symm hw_self W_max ω
            remPeels (p + 1)).map
            (fun rest : Fin remPeels → SimpleGraph (Fin n) ↦
              (Fin.cons J0 rest : Fin (remPeels + 1) → SimpleGraph (Fin n))))
        (d := s * B + remPeels * ((2 * numScales' + 1) * s * B))
        htail
      have halg : (remPeels + 1) * ((2 * numScales' + 1) * s * B) =
          (numScales' * s) * (2 * B) + s * B + remPeels * ((2 * numScales' + 1) * s * B) := by
        ring
      omega

private lemma depth_algSSMPLoop_le {n s : ℕ} (hs : 0 < s) (t k numScales T : ℕ)
    (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0) (W_max : ℝ)
    (ω : Fin T → Sym2 (Fin n) → Fin 4) :
    ∀ (rem ℓ : ℕ) (hsum : ℓ + rem = T) (seen : SimpleGraph (Fin n)) (pubW : WeightedGraph (Fin n)),
      (algSSMPLoop hs t k numScales T w hw_nn hw_symm hw_self W_max ω rem ℓ hsum seen pubW).depth ≤
        rem * (t * ((2 * (numScales + 2 * T) + 1) * s * (mooreEdgeCap n k * edgeSlotBits n)))
  | 0, _, _, _, _ => by simp [algSSMPLoop, MessagePassingProtocol.depth]
  | rem + 1, ℓ, hsum, seen, pubW => by
      simp only [algSSMPLoop]
      set C := t * ((2 * (numScales + 2 * T) + 1) * s * (mooreEdgeCap n k * edgeSlotBits n))
      have h1 := MessagePassingProtocol.depth_bind_le
        (mpSSRoundPeels hs k (numScales + 2 * T) t T ℓ (by omega) w hw_nn hw_symm hw_self
          W_max ω t 0)
        (fun J ↦
          let J_union := ⨆ i : Fin t, J i
          let upd := updatePublicState w hw_nn hw_symm hw_self ℓ seen pubW J_union (ω ⟨ℓ, by omega⟩)
          algSSMPLoop hs t k numScales T w hw_nn hw_symm hw_self W_max ω rem (ℓ + 1) (by omega)
            upd.1 upd.2)
        (d := rem * C)
        (fun J ↦ depth_algSSMPLoop_le hs t k numScales T w hw_nn hw_symm hw_self W_max ω
          rem (ℓ + 1) (by omega) _ _)
      have h0 : (mpSSRoundPeels hs k (numScales + 2 * T) t T ℓ (by omega) w hw_nn hw_symm
          hw_self W_max ω t 0).depth ≤ C :=
        depth_mpSSRoundPeels_le hs k (numScales + 2 * T) t T ℓ (by omega) w hw_nn hw_symm
          hw_self W_max ω t 0
      calc _ ≤ (mpSSRoundPeels hs k (numScales + 2 * T) t T ℓ (by omega) w hw_nn hw_symm
              hw_self W_max ω t 0).depth + rem * C := h1
        _ ≤ C + rem * C := Nat.add_le_add_right h0 _
        _ = (rem + 1) * C := by ring

/-- View invariant at the start of peel `p` inside round `ℓ`: every site's view has exact length
`(ℓ * t + p) * (numScales' + 1) * (M * edgeSlotBits n)` and decodes `(seen, pubW, surv)` and
`J_acc` cleanly even after arbitrary future bits `ext` are appended. -/
private def ValidSSPeelViews {n s : ℕ} (M numScales' t T ℓ p : ℕ) (hℓ : ℓ ≤ T)
    (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0)
    (ω : Fin T → Sym2 (Fin n) → Fin 4)
    (seen : SimpleGraph (Fin n)) (pubW : WeightedGraph (Fin n)) (surv : Sym2 (Fin n) → Prop)
    (J_acc : SimpleGraph (Fin n)) (views : Fin s → List Bool) : Prop :=
  ∀ j : Fin s,
    (views j).length = (ℓ * t + p) * (numScales' + 1) * (M * edgeSlotBits n) ∧
    (∀ ext : List Bool,
      decodeSSRoundState M numScales' t T w hw_nn hw_symm hw_self ω (views j ++ ext) ℓ hℓ =
        (seen, pubW, surv)) ∧
    (∀ ext : List Bool,
      decodeSSPeelAcc n M numScales' t ℓ p (views j ++ ext) = J_acc)

private lemma run_mpSSPeelSchedule {n s : ℕ} (hs : 0 < s) (k numScales' t T ℓ p : ℕ)
    (hℓ : ℓ ≤ T) (hk : 1 ≤ k)
    (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0) (W_max : ℝ)
    (ω : Fin T → Sym2 (Fin n) → Fin 4) (D : DistributedGraph s (Fin n))
    (seen : SimpleGraph (Fin n)) (pubW : WeightedGraph (Fin n)) (surv : Sym2 (Fin n) → Prop)
    (J_acc : SimpleGraph (Fin n)) :
    ∀ (sched : List (ℕ × Fin s)) (H : SimpleGraph (Fin n)) (views : Fin s → List Bool)
      (views0 : Fin s → List Bool),
      ValidSSPeelViews (mooreEdgeCap n k) numScales' t T ℓ p hℓ w hw_nn hw_symm hw_self ω
        seen pubW surv J_acc views0 →
      (∀ j : Fin s, ∃ pref : List Bool, views j = views0 j ++ pref) →
      ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth →
      let P := mpSSPeelSchedule hs k (mooreEdgeCap n k) numScales' t T ℓ p hℓ w hw_nn hw_symm
        hw_self W_max ω sched H
      P.runWithViews D views =
        sched.foldl (fun acc ij ↦ siteScaleStep k (roundResistance w W_max ℓ seen pubW) ij.1 acc
          (graphDiff (siteRoundGraph hs seen pubW surv ij.2 (D ij.2)) J_acc)) H ∧
      ∀ j : Fin s, ∃ suf : List Bool, P.finalViews D views j = views j ++ suf ∧
        suf.length = (sched.countP fun ij ↦ ij.2 == j) * (mooreEdgeCap n k * edgeSlotBits n)
  | [], H, views, _, _, _, _ => by
      simp only [mpSSPeelSchedule, MessagePassingProtocol.runWithViews_output,
        MessagePassingProtocol.finalViews_output, List.foldl_nil, List.countP_nil, zero_mul]
      exact ⟨trivial, fun j ↦ ⟨[], by simp, rfl⟩⟩
  | (scaleIdx, i) :: rest, H, views, views0, hvalid0, hext, hHg => by
      classical
      set M := mooreEdgeCap n k
      set B := M * edgeSlotBits n
      set res := roundResistance w W_max ℓ seen pubW
      set H' := siteScaleStep k res scaleIdx H
        (graphDiff (siteRoundGraph hs seen pubW surv i (D i)) J_acc)
      have hH_card : H.edgeFinset.card ≤ M := card_edgeFinset_le_mooreEdgeCap hk H hHg
      have hH'_eg : ((2 * k + 1 : ℕ) : ℕ∞) ≤ H'.egirth :=
        egirth_siteScaleStep_ge (k := k) res scaleIdx H _ hHg
      have hH'_card : H'.edgeFinset.card ≤ M := card_edgeFinset_le_mooreEdgeCap hk H' hH'_eg
      obtain ⟨pref_i, hpref_i⟩ := hext i
      set views1 := fun j : Fin s ↦
        if j = i then views j ++ List.ofFn (encodeGraphBits n M H) else views j
      have hdec_st : decodeSSRoundState M numScales' t T w hw_nn hw_symm hw_self ω
          (views1 i) ℓ hℓ = (seen, pubW, surv) := by
        have hv : views1 i = views0 i ++ (pref_i ++ List.ofFn (encodeGraphBits n M H)) := by
          simp [views1, hpref_i, List.append_assoc]
        rw [hv]
        exact (hvalid0 i).2.1 _
      have hdec_acc : decodeSSPeelAcc n M numScales' t ℓ p (views1 i) = J_acc := by
        have hv : views1 i = views0 i ++ (pref_i ++ List.ofFn (encodeGraphBits n M H)) := by
          simp [views1, hpref_i, List.append_assoc]
        rw [hv]
        exact (hvalid0 i).2.2 _
      have hturn_run : (mpSSSiteTurn hs k M numScales' t T ℓ p scaleIdx hℓ w hw_nn hw_symm
          hw_self W_max ω i H).runWithViews D views = H' := by
        simp only [mpSSSiteTurn, MessagePassingProtocol.runWithViews_coordSendList,
          MessagePassingProtocol.runWithViews_siteSendBits,
          MessagePassingProtocol.runWithViews_output, ↓reduceIte]
        have htail :
            decodeGraphBits n M (takeTailBits B (views i ++ List.ofFn (encodeGraphBits n M H))) =
              H := by
          rw [takeTailBits_append_ofFn, decodeGraphBits_encodeGraphBits n M H hH_card]
        have hst' : decodeSSRoundState M numScales' t T w hw_nn hw_symm hw_self ω
            (views i ++ List.ofFn (encodeGraphBits n M H)) ℓ hℓ = (seen, pubW, surv) := by
          simpa [views1] using hdec_st
        have hacc' : decodeSSPeelAcc n M numScales' t ℓ p
            (views i ++ List.ofFn (encodeGraphBits n M H)) = J_acc := by
          simpa [views1] using hdec_acc
        rw [htail, hst', hacc', decodeGraphBits_encodeGraphBits n M H' hH'_card]
      have hturn_views : (mpSSSiteTurn hs k M numScales' t T ℓ p scaleIdx hℓ w hw_nn hw_symm
          hw_self W_max ω i H).finalViews D views = views1 := by
        simp only [mpSSSiteTurn, finalViews_coordSendList, finalViews_siteSendBits,
          MessagePassingProtocol.finalViews_output]
        rfl
      have hext1 : ∀ j : Fin s, ∃ pref : List Bool, views1 j = views0 j ++ pref := by
        intro j
        obtain ⟨pj, hpj⟩ := hext j
        by_cases hji : j = i
        · subst hji
          exact ⟨pj ++ List.ofFn (encodeGraphBits n M H), by simp [views1, hpj, List.append_assoc]⟩
        · exact ⟨pj, by simp [views1, hji, hpj]⟩
      have hih := run_mpSSPeelSchedule hs k numScales' t T ℓ p hℓ hk w hw_nn hw_symm hw_self
        W_max ω D seen pubW surv J_acc rest H' views1 views0 hvalid0 hext1 hH'_eg
      refine ⟨?_, fun j ↦ ?_⟩
      · simp only [mpSSPeelSchedule, MessagePassingProtocol.runWithViews_bind, hturn_run,
          hturn_views, List.foldl_cons]
        exact hih.1
      · simp only [mpSSPeelSchedule, finalViews_bind, hturn_run, hturn_views]
        obtain ⟨suf, hsuf_eq, hsuf_len⟩ := hih.2 j
        rw [hsuf_eq]
        by_cases hji : j = i
        · subst hji
          refine ⟨List.ofFn (encodeGraphBits n M H) ++ suf, by simp [views1, List.append_assoc], ?_⟩
          rw [List.length_append, List.length_ofFn, hsuf_len, List.countP_cons]
          simp [B]; ring
        · refine ⟨suf, by simp [views1, hji], ?_⟩
          have hbeq : (i == j) = false := beq_false_of_ne (Ne.symm hji)
          rw [hsuf_len, List.countP_cons]
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, add_zero]
          rfl

private lemma run_mpSSRoundPeels {n s : ℕ} (hs : 0 < s) (k numScales' t T ℓ : ℕ)
    (hℓ : ℓ ≤ T) (hk : 1 ≤ k)
    (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0) (W_max : ℝ)
    (ω : Fin T → Sym2 (Fin n) → Fin 4) (D : DistributedGraph s (Fin n))
    (seen : SimpleGraph (Fin n)) (pubW : WeightedGraph (Fin n)) (surv : Sym2 (Fin n) → Prop) :
    ∀ (remPeels p : ℕ) (J_acc : SimpleGraph (Fin n)) (views : Fin s → List Bool),
      ValidSSPeelViews (mooreEdgeCap n k) numScales' t T ℓ p hℓ w hw_nn hw_symm hw_self ω
        seen pubW surv J_acc views →
      let D_ℓ : DistributedGraph s (Fin n) := fun j ↦ siteRoundGraph hs seen pubW surv j (D j)
      let P := mpSSRoundPeels hs k numScales' t T ℓ hℓ w hw_nn hw_symm hw_self W_max ω remPeels p
      let J := tBundleMPOutput k numScales' (roundResistance w W_max ℓ seen pubW) D_ℓ remPeels J_acc
      P.runWithViews D views = J ∧
      ValidSSPeelViews (mooreEdgeCap n k) numScales' t T ℓ (p + remPeels) hℓ w hw_nn hw_symm
        hw_self ω seen pubW surv (J_acc ⊔ ⨆ q : Fin remPeels, J q) (P.finalViews D views) ∧
      (∀ (j : Fin s) (q : Fin remPeels) (ext : List Bool),
        decodeGraphBits n (mooreEdgeCap n k)
          (sliceBits (ssPeelOff n (mooreEdgeCap n k) numScales' t ℓ (p + q.1))
            (mooreEdgeCap n k * edgeSlotBits n) (P.finalViews D views j ++ ext)) = J q) ∧
      (∀ j : Fin s, ∃ suf : List Bool, P.finalViews D views j = views j ++ suf)
  | 0, p, J_acc, views, hvalid => by
      refine ⟨rfl, ?_, fun _ q _ ↦ q.elim0, fun j ↦ ⟨[], by simp [mpSSRoundPeels,
        MessagePassingProtocol.finalViews_output]⟩⟩
      simpa [mpSSRoundPeels, MessagePassingProtocol.finalViews_output] using hvalid
  | remPeels + 1, p, J_acc, views, hvalid => by
      classical
      set M := mooreEdgeCap n k
      set B := M * edgeSlotBits n
      set res := roundResistance w W_max ℓ seen pubW
      set D_ℓ : DistributedGraph s (Fin n) := fun j ↦ siteRoundGraph hs seen pubW surv j (D j)
      have hsched := run_mpSSPeelSchedule hs k numScales' t T ℓ p hℓ hk w hw_nn hw_symm hw_self
        W_max ω D seen pubW surv J_acc (spannerSchedule numScales' s) ⊥ views views hvalid
        (fun j ↦ ⟨[], by simp⟩) (by simp)
      set Psched := mpSSPeelSchedule hs k M numScales' t T ℓ p hℓ w hw_nn hw_symm hw_self W_max ω
        (spannerSchedule numScales' s) ⊥
      set J0 := algSpannerOutput k numScales' res (fun j ↦ graphDiff (D_ℓ j) J_acc)
      have hJ0_eq : Psched.runWithViews D views = J0 := by
        rw [hsched.1]
        exact foldl_spannerSchedule_eq res (fun j ↦ graphDiff (D_ℓ j) J_acc) ⊥
      have hJ0_eg : ((2 * k + 1 : ℕ) : ℕ∞) ≤ J0.egirth := by
        have hfold : ∀ (sch : List (ℕ × Fin s)) (H : SimpleGraph (Fin n)),
            ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth →
            ((2 * k + 1 : ℕ) : ℕ∞) ≤ (sch.foldl (fun acc ij ↦ siteScaleStep k res ij.1 acc
              (graphDiff (D_ℓ ij.2) J_acc)) H).egirth := by
          intro sch
          induction sch with
          | nil => intro H hH; exact hH
          | cons ij rest ihr =>
              intro H hH
              exact ihr _ (egirth_siteScaleStep_ge (k := k) res ij.1 H _ hH)
        dsimp only [J0]
        rw [← foldl_spannerSchedule_bot res (fun j ↦ graphDiff (D_ℓ j) J_acc)]
        exact hfold (spannerSchedule numScales' s) ⊥ (by simp)
      have hJ0_card : J0.edgeFinset.card ≤ M := card_edgeFinset_le_mooreEdgeCap hk J0 hJ0_eg
      set views1 := Psched.finalViews D views
      set views2 := (mpBroadcastGraph M J0 (List.finRange s)).finalViews D views1
      have hcount : ∀ j : Fin s,
          (spannerSchedule numScales' s).countP (fun ij ↦ ij.2 == j) = numScales' :=
        fun j ↦ countP_spannerSchedule_site numScales' s j
      have hv2_info : ∀ j : Fin s, ∃ suf1 : List Bool,
          views2 j = views j ++ suf1 ++ List.ofFn (encodeGraphBits n M J0) ∧
          (views j ++ suf1).length = ssPeelOff n M numScales' t ℓ p ∧
          (views2 j).length = (ℓ * t + (p + 1)) * (numScales' + 1) * B := by
        intro j
        obtain ⟨suf1, hsuf1_eq, hsuf1_len⟩ := hsched.2 j
        rw [hcount j] at hsuf1_len
        have hv2 : views2 j = views j ++ suf1 ++ List.ofFn (encodeGraphBits n M J0) := by
          have hbc := finalViews_mpBroadcastGraph M J0 D (List.finRange s) (List.nodup_finRange s)
            views1 j
          rw [show views1 j = views j ++ suf1 from hsuf1_eq] at hbc
          simpa only [views2, List.mem_finRange, ↓reduceIte] using hbc
        have hlen1 : (views j ++ suf1).length = ssPeelOff n M numScales' t ℓ p := by
          rw [List.length_append, (hvalid j).1, hsuf1_len]
          unfold ssPeelOff
          have hsub : (ℓ * t + p + 1) * (numScales' + 1) - 1 =
              (ℓ * t + p) * (numScales' + 1) + numScales' := by
            have h1 : (ℓ * t + p + 1) * (numScales' + 1) =
                (ℓ * t + p) * (numScales' + 1) + numScales' + 1 := by ring
            omega
          rw [hsub]; ring
        refine ⟨suf1, hv2, hlen1, ?_⟩
        rw [hv2, List.length_append, hlen1, List.length_ofFn]
        unfold ssPeelOff
        have hsub : (ℓ * t + p + 1) * (numScales' + 1) - 1 + 1 =
            (ℓ * t + (p + 1)) * (numScales' + 1) := by
          have hpos : 1 ≤ (ℓ * t + p + 1) * (numScales' + 1) :=
            Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          have hadd : (ℓ * t + p + 1) * (numScales' + 1) =
              (ℓ * t + (p + 1)) * (numScales' + 1) := by ring
          omega
        calc ((ℓ * t + p + 1) * (numScales' + 1) - 1) * B + B
            = (((ℓ * t + p + 1) * (numScales' + 1) - 1) + 1) * B := by ring
          _ = (ℓ * t + (p + 1)) * (numScales' + 1) * B := by rw [hsub]
      have hJ0_dec : ∀ j : Fin s, ∀ ext : List Bool,
          decodeGraphBits n M (sliceBits (ssPeelOff n M numScales' t ℓ p) B (views2 j ++ ext)) =
            J0 := by
        intro j ext
        obtain ⟨suf1, hv2, hlen1, _⟩ := hv2_info j
        rw [hv2, ← hlen1, sliceBits_append_left]
        · rw [sliceBits_append_exact, decodeGraphBits_encodeGraphBits n M J0 hJ0_card]
        · simp [List.length_append, List.length_ofFn]; omega
      have hvalid2 : ValidSSPeelViews M numScales' t T ℓ (p + 1) hℓ w hw_nn hw_symm hw_self ω
          seen pubW surv (J_acc ⊔ J0) views2 := by
        intro j
        obtain ⟨suf1, hv2, _, hlen2⟩ := hv2_info j
        refine ⟨hlen2, fun ext ↦ ?_, fun ext ↦ ?_⟩
        · have hrew : views2 j ++ ext =
              views j ++ (suf1 ++ List.ofFn (encodeGraphBits n M J0) ++ ext) := by
            rw [hv2]; simp [List.append_assoc]
          rw [hrew]; exact (hvalid j).2.1 _
        · unfold decodeSSPeelAcc
          have hiSup_succ : ∀ (f : Fin (p + 1) → SimpleGraph (Fin n)),
              (⨆ q : Fin (p + 1), f q) = (⨆ q : Fin p, f q.castSucc) ⊔ f (Fin.last p) := by
            intro f
            refine le_antisymm ?_ ?_
            · refine iSup_le fun q ↦ Fin.lastCases le_sup_right
                (fun q' ↦ (le_iSup (fun x : Fin p ↦ f x.castSucc) q').trans le_sup_left) q
            · refine sup_le (iSup_le fun q ↦ le_iSup f q.castSucc) (le_iSup f (Fin.last p))
          rw [hiSup_succ]
          have hprev : (⨆ q : Fin p, decodeGraphBits n M
              (sliceBits (ssPeelOff n M numScales' t ℓ q.castSucc.1) B (views2 j ++ ext))) =
              J_acc := by
            have hrew : views2 j ++ ext =
                views j ++ (suf1 ++ List.ofFn (encodeGraphBits n M J0) ++ ext) := by
              rw [hv2]; simp [List.append_assoc]
            rw [hrew]; exact (hvalid j).2.2 _
          simp only [Fin.val_last]
          rw [hprev, hJ0_dec j ext]
      have hih := run_mpSSRoundPeels hs k numScales' t T ℓ hℓ hk w hw_nn hw_symm hw_self W_max ω
        D seen pubW surv remPeels (p + 1) (J_acc ⊔ J0) views2 hvalid2
      set Prest := mpSSRoundPeels hs k numScales' t T ℓ hℓ w hw_nn hw_symm hw_self W_max ω
        remPeels (p + 1)
      have hfinal_eq :
          (mpSSRoundPeels hs k numScales' t T ℓ hℓ w hw_nn hw_symm hw_self W_max ω
            (remPeels + 1) p).finalViews D views = Prest.finalViews D views2 := by
        simp only [mpSSRoundPeels, finalViews_bind]
        have hJ0_eq' : (mpSSPeelSchedule hs k (mooreEdgeCap n k) numScales' t T ℓ p hℓ w hw_nn
            hw_symm hw_self W_max ω (spannerSchedule numScales' s) ⊥).runWithViews D views = J0 :=
          hJ0_eq
        rw [hJ0_eq', MessagePassingProtocol.finalViews_map]
      have hrun_eq :
          (mpSSRoundPeels hs k numScales' t T ℓ hℓ w hw_nn hw_symm hw_self W_max ω
            (remPeels + 1) p).runWithViews D views =
            tBundleMPOutput k numScales' res D_ℓ (remPeels + 1) J_acc := by
        simp only [mpSSRoundPeels, tBundleMPOutput, MessagePassingProtocol.runWithViews_bind]
        have hJ0_eq' : (mpSSPeelSchedule hs k (mooreEdgeCap n k) numScales' t T ℓ p hℓ w hw_nn
            hw_symm hw_self W_max ω (spannerSchedule numScales' s) ⊥).runWithViews D views = J0 :=
          hJ0_eq
        rw [hJ0_eq', MessagePassingProtocol.runWithViews_map]
        have hih1 : Prest.runWithViews D views2 =
            tBundleMPOutput k numScales' res D_ℓ remPeels (J_acc ⊔ J0) := hih.1
        rw [hih1]
      refine ⟨hrun_eq, ?_, ?_, ?_⟩
      · rw [hfinal_eq]
        have hp_eq : p + 1 + remPeels = p + (remPeels + 1) := by omega
        have hsup_eq : J_acc ⊔ J0 ⊔ ⨆ q : Fin remPeels,
            tBundleMPOutput k numScales' res D_ℓ remPeels (J_acc ⊔ J0) q =
            J_acc ⊔ ⨆ q : Fin (remPeels + 1),
              tBundleMPOutput k numScales' res D_ℓ (remPeels + 1) J_acc q := by
          have hiSup_cons : (⨆ q : Fin (remPeels + 1),
              tBundleMPOutput k numScales' res D_ℓ (remPeels + 1) J_acc q) =
              J0 ⊔ ⨆ q : Fin remPeels,
                tBundleMPOutput k numScales' res D_ℓ remPeels (J_acc ⊔ J0) q := by
            refine le_antisymm ?_ ?_
            · refine iSup_le fun q ↦ Fin.cases le_sup_left
                (fun q' ↦ (le_iSup (fun x : Fin remPeels ↦
                  tBundleMPOutput k numScales' res D_ℓ remPeels (J_acc ⊔ J0) x) q').trans
                  le_sup_right) q
            · refine sup_le (le_iSup (fun q : Fin (remPeels + 1) ↦
                tBundleMPOutput k numScales' res D_ℓ (remPeels + 1) J_acc q) 0)
                (iSup_le fun q' ↦ le_iSup (fun q : Fin (remPeels + 1) ↦
                  tBundleMPOutput k numScales' res D_ℓ (remPeels + 1) J_acc q) q'.succ)
          rw [hiSup_cons, sup_assoc]
        have hval := hih.2.1
        change ValidSSPeelViews M numScales' t T ℓ (p + 1 + remPeels) hℓ w hw_nn hw_symm hw_self ω
          seen pubW surv
          (J_acc ⊔ J0 ⊔ ⨆ q : Fin remPeels,
            tBundleMPOutput k numScales' res D_ℓ remPeels (J_acc ⊔ J0) q)
          (Prest.finalViews D views2) at hval
        rwa [hp_eq, hsup_eq] at hval
      · intro j q ext
        rw [hfinal_eq]
        obtain ⟨suf2, hsuf2⟩ := hih.2.2.2 j
        refine Fin.cases ?_ (fun q' ↦ ?_) q
        · simp only [Fin.val_zero, add_zero, tBundleMPOutput, Fin.cons_zero]
          rw [hsuf2, List.append_assoc]
          exact hJ0_dec j (suf2 ++ ext)
        · have hidx : p + q'.succ.1 = p + 1 + q'.1 := by simp; omega
          rw [hidx]
          simpa only [tBundleMPOutput, Fin.cons_succ] using hih.2.2.1 j q' ext
      · intro j
        rw [hfinal_eq]
        obtain ⟨suf1, hv2, _, _⟩ := hv2_info j
        obtain ⟨suf2, hsuf2⟩ := hih.2.2.2 j
        exact ⟨suf1 ++ List.ofFn (encodeGraphBits n M J0) ++ suf2,
          by rw [hsuf2, hv2]; simp [List.append_assoc]⟩

private lemma run_algSSMPLoop_eq {n s : ℕ} (hs : 0 < s) (t k numScales T : ℕ) (hk : 1 ≤ k)
    (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0) (W_max : ℝ)
    (ω : Fin T → Sym2 (Fin n) → Fin 4) (D : DistributedGraph s (Fin n)) :
    ∀ (rem ℓ : ℕ) (hsum : ℓ + rem = T) (seen : SimpleGraph (Fin n)) (pubW : WeightedGraph (Fin n))
      (surv : Sym2 (Fin n) → Prop) (views : Fin s → List Bool),
      ValidSSPeelViews (mooreEdgeCap n k) (numScales + 2 * T) t T ℓ 0 (by omega) w hw_nn hw_symm
        hw_self ω seen pubW surv ⊥ views →
      (algSSMPLoop hs t k numScales T w hw_nn hw_symm hw_self W_max ω rem ℓ hsum seen
          pubW).runWithViews D views =
        algSSOutcome w hw_nn hw_symm hw_self
          (fun r sn pw sv ↦
            tBundleMPOutput k (numScales + 2 * T) (roundResistance w W_max r sn pw)
              (fun j ↦ siteRoundGraph hs sn pw sv j (D j)) t ⊥)
          ω rem ℓ hsum seen pubW surv
  | 0, _, _, _, _, _, _, _ => by
      rw [algSSOutcome_zero]; rfl
  | rem + 1, ℓ, hsum, seen, pubW, surv, views, hvalid => by
      set M := mooreEdgeCap n k
      set numScales' := numScales + 2 * T
      have hpeels := run_mpSSRoundPeels hs k numScales' t T ℓ (by omega) hk w hw_nn hw_symm hw_self
        W_max ω D seen pubW surv t 0 ⊥ views hvalid
      set Ppeels := mpSSRoundPeels hs k numScales' t T ℓ (by omega) w hw_nn hw_symm hw_self W_max ω
        t 0
      set J := tBundleMPOutput k numScales' (roundResistance w W_max ℓ seen pubW)
        (fun j ↦ siteRoundGraph hs seen pubW surv j (D j)) t ⊥
      set J_union := ⨆ q : Fin t, J q
      set upd := updatePublicState w hw_nn hw_symm hw_self ℓ seen pubW J_union (ω ⟨ℓ, by omega⟩)
      set views' := Ppeels.finalViews D views
      have hvalid' : ValidSSPeelViews M numScales' t T (ℓ + 1) 0 (by omega) w hw_nn hw_symm
          hw_self ω upd.1 upd.2 (fun e ↦ surv e ∧ ω ⟨ℓ, by omega⟩ e = 0) ⊥ views' := by
        intro j
        obtain ⟨suf, hsuf⟩ := hpeels.2.2.2 j
        refine ⟨?_, fun ext ↦ ?_, fun ext ↦ ?_⟩
        · have hlen := (hpeels.2.1 j).1
          have hmul : (ℓ + 1) * t + 0 = ℓ * t + (0 + t) := by ring
          rw [hmul]; exact hlen
        · simp only [decodeSSRoundState]
          have hst_prev : decodeSSRoundState M numScales' t T w hw_nn hw_symm hw_self ω
              (views' j ++ ext) ℓ (by omega) = (seen, pubW, surv) := by
            have hv' : views' j = views j ++ suf := hsuf
            rw [hv', List.append_assoc]; exact (hvalid j).2.1 _
          have hJ_dec : (⨆ q : Fin t, decodeGraphBits n M (sliceBits (ssPeelOff n M numScales' t
              ℓ q.1) (M * edgeSlotBits n) (views' j ++ ext))) = J_union := by
            congr 1; funext q
            simpa using hpeels.2.2.1 j q ext
          rw [hst_prev, hJ_dec]
        · simp [decodeSSPeelAcc]
      rw [algSSOutcome_succ]
      simp only [algSSMPLoop, MessagePassingProtocol.runWithViews_bind]
      have hpeel_run : (mpSSRoundPeels hs k (numScales + 2 * T) t T ℓ (by omega) w hw_nn hw_symm
          hw_self W_max ω t 0).runWithViews D views = J := hpeels.1
      rw [hpeel_run]
      exact run_algSSMPLoop_eq hs t k numScales T hk w hw_nn hw_symm hw_self W_max ω D
        rem (ℓ + 1) (by omega) upd.1 upd.2 (fun e ↦ surv e ∧ ω ⟨ℓ, by omega⟩ e = 0) views' hvalid'

private lemma tBundleMPOutput_valid {n s t k numScales T : ℕ} (hs : 0 < s) (hk : 1 ≤ k)
    (w : Fin n → Fin n → ℝ) (hw_symm : ∀ u v, w u v = w v u) (W_max : ℝ)
    (D : DistributedGraph s (Fin n)) :
    ValidBundleOracle (k := k) (numScales := numScales) (T := T) hs w W_max D
      (fun r sn pw sv ↦
        tBundleMPOutput k (numScales + 2 * T) (roundResistance w W_max r sn pw)
          (fun j ↦ siteRoundGraph hs sn pw sv j (D j)) t ⊥) := by
  intro r sn pw sv
  dsimp only
  intro hres
  set D_r : DistributedGraph s (Fin n) := fun j ↦ siteRoundGraph hs sn pw sv j (D j)
  set res := roundResistance w W_max r sn pw
  have hres_symm : ∀ u v, res u v = res v u := roundResistance_symm hw_symm W_max r sn pw
  have haux : ∀ (m : ℕ) (J_acc : SimpleGraph (Fin n)),
      let J := tBundleMPOutput k (numScales + 2 * T) res D_r m J_acc
      (∀ i : Fin m, J i ≤ graphDiff D_r.unionGraph J_acc) ∧
      (∀ i j : Fin m, i ≠ j → Disjoint (J i) (J j)) ∧
      (∀ i : Fin m, ∀ [Fintype (J i).edgeSet], (J i).edgeFinset.card ≤ mooreEdgeCap n k) ∧
      (∀ u v : Fin n, D_r.unionGraph.Adj u v → ¬ J_acc.Adj u v →
        (∀ i : Fin m, ¬ (J i).Adj u v) →
        ∀ i : Fin m, (J i).Reachable u v ∧
          WeightedGraph.weightedDist (J i) res u v ≤ (4 * (k : ℝ) - 2) * res u v) := by
    intro m
    induction m with
    | zero =>
        intro J_acc
        exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ _ _ _ _ i ↦ i.elim0⟩
    | succ m ih =>
        intro J_acc
        set D0 : DistributedGraph s (Fin n) := fun j ↦ graphDiff (D_r j) J_acc
        have hD0_union : D0.unionGraph = graphDiff D_r.unionGraph J_acc :=
          unionGraph_graphDiff D_r J_acc
        have hD0_range : ∀ u v, D0.unionGraph.Adj u v →
            1 ≤ res u v ∧ res u v < (2 : ℝ) ^ (numScales + 2 * T) := by
          intro u v huv
          rw [hD0_union, graphDiff_adj] at huv
          exact hres u v huv.1
        have h0 := algSpannerOutput_correct hk res hres_symm D0 hD0_range
        set J0 := algSpannerOutput k (numScales + 2 * T) res D0
        have hJ0_le : J0 ≤ graphDiff D_r.unionGraph J_acc := by
          rw [← hD0_union]; exact h0.1.1
        have hih := ih (J_acc ⊔ J0)
        set rest := tBundleMPOutput k (numScales + 2 * T) res D_r m (J_acc ⊔ J0)
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i
          refine Fin.cases hJ0_le (fun i' ↦ ?_) i
          intro u v huv
          have hle := (graphDiff_adj _ _ u v).mp (hih.1 i' huv)
          exact (graphDiff_adj _ _ u v).mpr ⟨hle.1, fun h ↦ hle.2 (Or.inl h)⟩
        · intro i j
          refine Fin.cases ?_ (fun i' ↦ ?_) i
          · refine Fin.cases (fun h ↦ absurd rfl h) (fun j' _ ↦ ?_) j
            rw [disjoint_iff]; ext u v
            simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
            intro h1 h2
            exact ((graphDiff_adj _ _ u v).mp (hih.1 j' h2)).2 (Or.inr h1)
          · refine Fin.cases (fun _ ↦ ?_) (fun j' hne ↦ ?_) j
            · rw [disjoint_iff]; ext u v
              simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
              intro h1 h2
              exact ((graphDiff_adj _ _ u v).mp (hih.1 i' h1)).2 (Or.inr h2)
            · exact hih.2.1 i' j' fun heq ↦ hne (congrArg Fin.succ heq)
        · intro i
          refine Fin.cases
            (motive := fun x ↦ ∀ [Fintype (tBundleMPOutput k (numScales + 2 * T) res D_r
              (m + 1) J_acc x).edgeSet],
              (tBundleMPOutput k (numScales + 2 * T) res D_r (m + 1) J_acc x).edgeFinset.card ≤
                mooreEdgeCap n k)
            ?_ (fun i' ↦ ?_) i
          · intro inst
            exact @h0.2.2 inst
          · intro inst
            exact @hih.2.2.1 i' inst
        · intro u v huv hnotAcc hnotAll i
          refine Fin.cases ?_ (fun i' ↦ ?_) i
          · have huv0 : D0.unionGraph.Adj u v := by
              rw [hD0_union, graphDiff_adj]; exact ⟨huv, hnotAcc⟩
            obtain ⟨hr, hd⟩ := h0.1.2 u v huv0.reachable
            have hres_nn : ∀ x y, D0.unionGraph.Adj x y → 0 ≤ res x y := fun x y hxy ↦
              le_trans zero_le_one (hD0_range x y hxy).1
            have hdist_le : WeightedGraph.weightedDist D0.unionGraph res u v ≤ res u v := by
              let hwalk : D0.unionGraph.Walk u v := .cons huv0 .nil
              have hww : WeightedGraph.walkWeight res hwalk = res u v := by
                simp [hwalk, WeightedGraph.walkWeight_cons, WeightedGraph.walkWeight_nil]
              exact (WeightedGraph.weightedDist_le_walkWeight hres_nn hwalk).trans_eq hww
            have hk_nn : 0 ≤ 4 * (k : ℝ) - 2 := by
              have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              linarith
            exact ⟨hr, hd.trans (mul_le_mul_of_nonneg_left hdist_le hk_nn)⟩
          · have hnot0 : ¬ J0.Adj u v := hnotAll 0
            have hnotSup : ¬ (J_acc ⊔ J0).Adj u v := by simp [SimpleGraph.sup_adj, hnotAcc, hnot0]
            exact hih.2.2.2 u v huv hnotSup (fun q ↦ hnotAll q.succ) i'
  have h := haux t ⊥
  exact ⟨fun i ↦ (h.1 i).trans (graphDiff_le _ _), h.2.1, h.2.2.1,
    fun u v huv hnot i ↦ h.2.2.2 u v huv (by simp) hnot i⟩

/-- **Theorem 3 (`thm:distributed`, Coordinator Message-Passing Model, `main.tex:373/582`)**:
for any `s ≥ 1`, `n`, `t ≥ 1`, `k ≥ 1`, `T ≥ 1`, weight bounds `W_max > 0` and `numScales`, and
accuracy `ε ∈ (0, 1]`, there exists a view-faithful randomized coordinator message-passing protocol
`P` (working under arbitrary edge duplication) with worst-case communication cost
`P.cost ≤ T * (t * ((2 * (numScales + 2 * T) + 1) * s * (mooreEdgeCap n k * edgeSlotBits n)))`
(`O~(n * s)` bits for all `n, s` at `k = Nat.clog 2 n + 1`, `T = O(c log n)`,
`t = O((c + 2) * ε⁻² * T² * log² n)`) such that for every distributed graph `D` with weights in
`(W_max / 2^numScales, W_max]`:
1. Every output branch has at most `T * t * mooreEdgeCap n k` edges (`O~(n)`).
2. With probability at least
   `1 - (2 * T * n * exp (-(ε / (2 * T))² * t / (12 * (4 * k - 2))) + |E(G)| * (1 / 4)^T)`,
   `P` outputs a `(1 + ε)`-spectral sparsifier of `G`. -/
theorem thm_distributed_mp {n s t k numScales T : ℕ}
    (hs : 0 < s) (ht : 0 < t) (hk : 1 ≤ k) (hT : 1 ≤ T)
    (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0)
    {W_max ε : ℝ} (hW_pos : 0 < W_max) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ P : RandomizedMessagePassingProtocol s (fun _ ↦ SimpleGraph (Fin n)) (WeightedGraph (Fin n)),
      P.cost ≤ T * (t * ((2 * (numScales + 2 * T) + 1) * s *
        (mooreEdgeCap n k * edgeSlotBits n))) ∧
      (∀ D : DistributedGraph s (Fin n), ∀ r : Fin P.numCoins,
        (∀ u v, D.unionGraph.Adj u v → W_max / (2 : ℝ) ^ numScales < w u v ∧ w u v ≤ W_max) →
        ∀ [Fintype ((P.proto r).run D).supportGraph.edgeSet],
          ((P.proto r).run D).supportGraph.edgeFinset.card ≤ T * t * mooreEdgeCap n k) ∧
      (∀ D : DistributedGraph s (Fin n),
        (∀ u v, D.unionGraph.Adj u v → W_max / (2 : ℝ) ^ numScales < w u v ∧ w u v ≤ W_max) →
        let G := DistributedWeightedGraph.toWeightedGraph ⟨D, w, hw_nn, hw_symm, hw_self⟩
        ∀ [Fintype D.unionGraph.edgeSet],
          1 - (2 * (T : ℝ) * (n : ℝ) *
                Real.exp (-(ε / (2 * (T : ℝ))) ^ 2 * (t : ℝ) / (12 * (4 * (k : ℝ) - 2))) +
              (D.unionGraph.edgeFinset.card : ℝ) * (1 / 4 : ℝ) ^ T) ≤
            P.probSatisfies D (fun H ↦ IsSpectralSparsifier G H ε)) := by
  classical
  let Ω := Fin T → Sym2 (Fin n) → Fin 4
  let pT : PMF Ω := Cslib.Probability.PMF.pi (fun _ : Fin T ↦
    Cslib.Probability.PMF.pi (fun _ : Sym2 (Fin n) ↦ quarterCoinPMF))
  let eΩ : Ω ≃ Fin (Fintype.card Ω) := Fintype.equivFin Ω
  let P :
      RandomizedMessagePassingProtocol s (fun _ ↦ SimpleGraph (Fin n)) (WeightedGraph (Fin n)) :=
    { numCoins := Fintype.card Ω
      dist := pT.map eΩ
      proto := fun c ↦ algSSMPLoop hs t k numScales T w hw_nn hw_symm hw_self W_max (eΩ.symm c)
        T 0 (by omega) ⊥ WeightedGraph.zero }
  have hdist_eq : ∀ ω : Ω, (P.dist (eΩ ω)).toReal = (pT ω).toReal := fun ω ↦ by
    change ((pT.map eΩ) (eΩ ω)).toReal = (pT ω).toReal
    rw [PMF.map_apply]
    have hsum : (∑' a : Ω, if eΩ ω = eΩ a then pT a else 0) = pT ω := by
      rw [tsum_eq_single ω]
      · simp
      · intro a ha
        have hne : eΩ ω ≠ eΩ a := fun h ↦ ha (eΩ.injective h.symm)
        simp [hne]
    convert congrArg ENNReal.toReal hsum using 2
    exact tsum_congr fun a ↦ by split_ifs <;> rfl
  have hvalid0 : ∀ ω : Ω, ValidSSPeelViews (n := n) (s := s) (mooreEdgeCap n k)
      (numScales + 2 * T) t T 0 0 (Nat.zero_le T) w hw_nn hw_symm hw_self ω
      ⊥ WeightedGraph.zero (fun _ ↦ True) ⊥ (fun _ ↦ []) := by
    intro ω j
    exact ⟨by simp, fun _ ↦ rfl, fun _ ↦ by simp [decodeSSPeelAcc]⟩
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [P.cost_le_iff]
    intro c
    exact depth_algSSMPLoop_le hs t k numScales T w hw_nn hw_symm hw_self W_max (eΩ.symm c)
      T 0 (by omega) ⊥ WeightedGraph.zero
  · intro D c hrange inst
    have hrun : (P.proto c).run D =
        algSSOutcome w hw_nn hw_symm hw_self
          (fun r sn pw sv ↦
            tBundleMPOutput k (numScales + 2 * T) (roundResistance w W_max r sn pw)
              (fun j ↦ siteRoundGraph hs sn pw sv j (D j)) t ⊥)
          (eΩ.symm c) T 0 (by omega) ⊥ WeightedGraph.zero (fun _ ↦ True) :=
      run_algSSMPLoop_eq hs t k numScales T hk w hw_nn hw_symm hw_self W_max (eΩ.symm c)
        D T 0 (by omega) ⊥ WeightedGraph.zero (fun _ ↦ True) (fun _ ↦ []) (hvalid0 (eΩ.symm c))
    have hguar := algSSOutcome_guarantees hs ht hk hT w hw_nn hw_symm hw_self hW_pos hε0 hε1 D
      hrange _ (tBundleMPOutput_valid hs hk w hw_symm W_max D)
    have hcard_eq : ∀ {G₁ G₂ : WeightedGraph (Fin n)} (h : G₁ = G₂)
        (i₁ : Fintype G₁.supportGraph.edgeSet),
        (∀ [Fintype G₂.supportGraph.edgeSet],
          G₂.supportGraph.edgeFinset.card ≤ T * t * mooreEdgeCap n k) →
        @Finset.card _ (@SimpleGraph.edgeFinset _ G₁.supportGraph i₁) ≤
          T * t * mooreEdgeCap n k := by
      rintro G₁ G₂ rfl i₁ h; exact h
    exact hcard_eq hrun inst (hguar.1 (eΩ.symm c))
  · intro D hrange G _
    have hguar := algSSOutcome_guarantees hs ht hk hT w hw_nn hw_symm hw_self hW_pos hε0 hε1 D
      hrange _ (tBundleMPOutput_valid hs hk w hw_symm W_max D)
    have hfail : 1 - P.probSatisfies D (fun H ↦ IsSpectralSparsifier G H ε) ≤
        2 * (T : ℝ) * (n : ℝ) *
          Real.exp (-(ε / (2 * (T : ℝ))) ^ 2 * (t : ℝ) / (12 * (4 * (k : ℝ) - 2))) +
        (D.unionGraph.edgeFinset.card : ℝ) * (1 / 4 : ℝ) ^ T := by
      rw [P.one_sub_probSatisfies_eq, ← Equiv.sum_comp eΩ]
      have hrew : (∑ ω : Ω, if ¬ IsSpectralSparsifier G ((P.proto (eΩ ω)).run D) ε then
          (P.dist (eΩ ω)).toReal else 0) =
          (pT.toOuterMeasure {ω : Ω | ¬ IsSpectralSparsifier G (algSSOutcome w hw_nn hw_symm hw_self
            (fun r sn pw sv ↦
              tBundleMPOutput k (numScales + 2 * T) (roundResistance w W_max r sn pw)
                (fun j ↦ siteRoundGraph hs sn pw sv j (D j)) t ⊥)
            ω T 0 (by omega) ⊥ WeightedGraph.zero (fun _ ↦ True)) ε}).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [hdist_eq ω]
        have hrun : (P.proto (eΩ ω)).run D = algSSOutcome w hw_nn hw_symm hw_self
            (fun r sn pw sv ↦
              tBundleMPOutput k (numScales + 2 * T) (roundResistance w W_max r sn pw)
                (fun j ↦ siteRoundGraph hs sn pw sv j (D j)) t ⊥)
            ω T 0 (by omega) ⊥ WeightedGraph.zero (fun _ ↦ True) := by
          rw [MessagePassingProtocol.run_eq_runWithViews]
          dsimp only [P]
          rw [Equiv.symm_apply_apply]
          exact run_algSSMPLoop_eq hs t k numScales T hk w hw_nn hw_symm hw_self W_max ω D
            T 0 (by omega) ⊥ WeightedGraph.zero (fun _ ↦ True) (fun _ ↦ []) (hvalid0 ω)
        rw [hrun]
        split_ifs <;> simp_all
      have hcongr : (∑ i : Ω,
          @ite _ (¬ IsSpectralSparsifier G ((P.proto (eΩ i)).run D) ε)
            (Classical.propDecidable _) (P.dist (eΩ i)).toReal 0) =
          ∑ ω : Ω, if ¬ IsSpectralSparsifier G ((P.proto (eΩ ω)).run D) ε then
            (P.dist (eΩ ω)).toReal else 0 :=
        Finset.sum_congr rfl fun ω _ ↦ by
          by_cases h : IsSpectralSparsifier G ((P.proto (eΩ ω)).run D) ε <;> simp [h]
      rw [hcongr, hrew]
      exact hguar.2
    linarith

end MessagePassingAlgSS

end Papers.arxiv_2302_09652
