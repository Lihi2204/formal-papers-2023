module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Andrés López Martínez, Frits
   Spieksma, "Finding Diverse Minimum s-t Cuts", arXiv:2303.07290,
   https://arxiv.org/abs/2303.07290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07290.DisjointPathGraphDef
import Mathlib.Tactic.Linarith

/-!
# Augmented `s`–`t` Path Graph Phase A: Decoders and Forward BFS Invariants

Context matching (`PGCtxMatch`), memory decoders (`pgVertAt`, `pgDecodePath`,
`pgDecodeNonPathArcs`), and the Phase A forward BFS round specification (`pgPeelBfsLoop_spec`)
over unused saturated arcs `F \ U` for Lemma 4.10 (`main.tex:1022-1036`).

## Main definitions

* `Papers.arxiv_2303_07290.PGCtxMatch`: agreement between `PGCtx` and `(G, s, t)`.
* `Papers.arxiv_2303_07290.pgVertAt`, `pgDecodePath`, `pgDecodeNonPathArcs`: memory decoders.
* `Papers.arxiv_2303_07290.PGPeelBfsCore`: timestamped forward BFS tree invariant.

## Main results

* `Papers.arxiv_2303_07290.pgPeelBfsLoop_spec`: exact Phase A BFS termination, `qT - 1 ≤ m`,
  `≤ 12 * m + 3` memory ops, and unreachability closure certificate.
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Part 1: Context Matching and Memory Decoders -/

/-- Agreement between `PGCtx` fields and a digraph `(G, s, t)` on `Fin n`. -/
structure PGCtxMatch {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (c : PGCtx) : Prop where
  hn : c.n = n
  hm : c.m = (arcSet G).card
  hs : c.s = s.1
  ht : c.t = t.1
  hsat : 7 + 2 * n + 3 * (arcSet G).card ≤ c.satBase
  hscr : c.satBase + (arcSet G).card ≤ c.scratchBase

/-- Decode a vertex at `addr` into `Fin n` (defaulting to `s` if out of range). -/
def pgVertAt {n : ℕ} (s : Fin n) (mem : ℕ → ℕ) (addr : ℕ) : Fin n :=
  if h : mem addr < n then ⟨mem addr, h⟩ else s

theorem pgVertAt_eq {n : ℕ} (s : Fin n) {mem : ℕ → ℕ} {addr : ℕ} {v : Fin n}
    (h : mem addr = v.1) : pgVertAt s mem addr = v := by
  unfold pgVertAt
  rw [dite_eq_left (h ▸ v.2)]
  exact Fin.ext h

theorem pgVertAt_val_of_lt {n : ℕ} (s : Fin n) {mem : ℕ → ℕ} {addr : ℕ}
    (h : mem addr < n) : (pgVertAt s mem addr).1 = mem addr := by
  unfold pgVertAt
  rw [dite_eq_left h]

theorem pgVertAt_congr {n : ℕ} (s : Fin n) {mem₁ mem₂ : ℕ → ℕ} {addr : ℕ}
    (h : mem₁ addr = mem₂ addr) : pgVertAt s mem₁ addr = pgVertAt s mem₂ addr := by
  simp only [pgVertAt, h]

/-- Decode the `i`-th peeled path from `(pathOffBase, pathVertsBase)` (stored in reverse order
`t → ... → s` in `pathVerts[pathOff[i] .. pathOff[i+1] - 1]`). -/
def pgDecodePath {n : ℕ} (s : Fin n) (pathOffBase pathVertsBase : ℕ) (mem : ℕ → ℕ) (i : ℕ) :
    List (Fin n) :=
  let posS := mem (pathOffBase + i)
  let posE := mem (pathOffBase + (i + 1))
  ((List.range (posE - posS)).map fun k => pgVertAt s mem (pathVertsBase + (posS + k))).reverse

theorem pgDecodePath_length {n : ℕ} (s : Fin n) (pathOffBase pathVertsBase : ℕ)
    (mem : ℕ → ℕ) (i : ℕ) :
    (pgDecodePath s pathOffBase pathVertsBase mem i).length =
      mem (pathOffBase + (i + 1)) - mem (pathOffBase + i) := by
  simp [pgDecodePath]

theorem pgDecodePath_getElem {n : ℕ} (s : Fin n) (pathOffBase pathVertsBase : ℕ)
    (mem : ℕ → ℕ) (i kv : ℕ) (hkv : kv < (pgDecodePath s pathOffBase pathVertsBase mem i).length) :
    (pgDecodePath s pathOffBase pathVertsBase mem i)[kv]'hkv =
      pgVertAt s mem
        (pathVertsBase + (mem (pathOffBase + (i + 1)) - 1 - kv)) := by
  have hlen : kv < mem (pathOffBase + (i + 1)) - mem (pathOffBase + i) := by
    rwa [pgDecodePath_length] at hkv
  simp only [pgDecodePath, List.getElem_reverse, List.length_map, List.length_range,
    List.getElem_map, List.getElem_range]
  congr 1; omega

theorem pgDecodePath_congr {n : ℕ} (s : Fin n) (pathOffBase pathVertsBase : ℕ)
    {mem₁ mem₂ : ℕ → ℕ} {i : ℕ}
    (hoffS : mem₁ (pathOffBase + i) = mem₂ (pathOffBase + i))
    (hoffE : mem₁ (pathOffBase + (i + 1)) = mem₂ (pathOffBase + (i + 1)))
    (hverts : ∀ p, mem₁ (pathOffBase + i) ≤ p → p < mem₁ (pathOffBase + (i + 1)) →
      mem₁ (pathVertsBase + p) = mem₂ (pathVertsBase + p)) :
    pgDecodePath s pathOffBase pathVertsBase mem₁ i =
      pgDecodePath s pathOffBase pathVertsBase mem₂ i := by
  unfold pgDecodePath
  dsimp only
  rw [← hoffS, ← hoffE]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range] at hk
  exact pgVertAt_congr s (hverts _ (by omega) (by omega))

/-- Decode the `npCount` emitted non-path shortcut arcs from `(npSrcBase, npDstBase)`. -/
def pgDecodeNonPathArcs {n : ℕ} (s : Fin n) (npCount npSrcBase npDstBase : ℕ)
    (mem : ℕ → ℕ) : Finset (Fin n × Fin n) :=
  (Finset.range npCount).image fun k =>
    (pgVertAt s mem (npSrcBase + k), pgVertAt s mem (npDstBase + k))

theorem mem_pgDecodeNonPathArcs {n : ℕ} (s : Fin n) {npCount npSrcBase npDstBase : ℕ}
    {mem : ℕ → ℕ} {e : Fin n × Fin n} :
    e ∈ pgDecodeNonPathArcs s npCount npSrcBase npDstBase mem ↔
      ∃ k < npCount,
        (pgVertAt s mem (npSrcBase + k), pgVertAt s mem (npDstBase + k)) = e := by
  unfold pgDecodeNonPathArcs
  simp only [Finset.mem_image, Finset.mem_range]

theorem card_pgDecodeNonPathArcs_le {n : ℕ} (s : Fin n) (npCount npSrcBase npDstBase : ℕ)
    (mem : ℕ → ℕ) :
    (pgDecodeNonPathArcs s npCount npSrcBase npDstBase mem).card ≤ npCount := by
  unfold pgDecodeNonPathArcs
  exact Finset.card_image_le.trans (by rw [Finset.card_range])

/-! ### Part 2: Phase A Forward BFS Invariant and Specification -/

theorem pgFwdOff_le_m {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem : ℕ → ℕ} (hcsr : CSRValid G s t mem) {u : ℕ} (hu : u ≤ n) :
    mem (csrFwdOffBase + u) ≤ (arcSet G).card := by
  have h : ∀ k, u + k ≤ n → mem (csrFwdOffBase + u) ≤ mem (csrFwdOffBase + (u + k)) := by
    intro k; induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (by simpa [Nat.add_assoc] using hcsr.hfwd_mono (u + k) (by omega))
  have := h (n - u) (by omega)
  rwa [show u + (n - u) = n by omega, hcsr.hfwd_end] at this

theorem pgRevOff_le_m {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem : ℕ → ℕ} (hcsr : CSRValid G s t mem) {v : ℕ} (hv : v ≤ n) :
    mem (csrRevOffBase n + v) ≤ (arcSet G).card := by
  have h : ∀ k, v + k ≤ n → mem (csrRevOffBase n + v) ≤ mem (csrRevOffBase n + (v + k)) := by
    intro k; induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (by simpa [Nat.add_assoc] using hcsr.hrev_mono (v + k) (by omega))
  have := h (n - v) (by omega)
  rwa [show v + (n - v) = n by omega, hcsr.hrev_end] at this

/-- Reverse degree (in-degree) of vertex `u` in the CSR reverse-offset table. -/
def pgRevDeg (n : ℕ) (mem : ℕ → ℕ) (u : ℕ) : ℕ :=
  mem (csrRevOffBase n + (u + 1)) - mem (csrRevOffBase n + u)

theorem pgRevDeg_eq (n : ℕ) (mem : ℕ → ℕ) (u : ℕ) :
    pgRevDeg n mem u = mem (csrRevOffBase n + (u + 1)) - mem (csrRevOffBase n + u) := by
  unfold pgRevDeg; rfl

private def pgFwdDeg (mem : ℕ → ℕ) (u : ℕ) : ℕ :=
  mem (csrFwdOffBase + (u + 1)) - mem (csrFwdOffBase + u)

private theorem pgRevDeg_pos_of_arcDst {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem : ℕ → ℕ} (hcsr : CSRValid G s t mem) {e : ℕ}
    (hem : e < (arcSet G).card) :
    1 ≤ pgRevDeg n mem (mem (csrArcDstBase n (arcSet G).card + e)) := by
  have hv_lt : mem (csrArcDstBase n (arcSet G).card + e) < n := (hcsr.harc_lt e hem).2
  set v : Fin n := ⟨mem (csrArcDstBase n (arcSet G).card + e), hv_lt⟩
  obtain ⟨j, hjm, hj_eq⟩ := hcsr.hrevArc_surj e hem
  have hr := (hcsr.hrev_range v j hjm).mpr (by rw [hj_eq])
  dsimp only [v] at hr
  unfold pgRevDeg; omega

private theorem sum_pgFwdDeg_queue_le {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem : ℕ → ℕ} (hcsr : CSRValid G s t mem) {q : ℕ → ℕ} {qT : ℕ}
    (hq_lt : ∀ k < qT, q k < n)
    (hq_inj : ∀ k₁ k₂, k₁ < qT → k₂ < qT → q k₁ = q k₂ → k₁ = k₂) :
    ∑ k ∈ Finset.range qT, pgFwdDeg mem (q k) ≤ (arcSet G).card := by
  have hinj : Set.InjOn q (Finset.range qT : Set ℕ) := fun k₁ h₁ k₂ h₂ heq =>
    hq_inj k₁ k₂ (Finset.mem_range.mp h₁) (Finset.mem_range.mp h₂) heq
  have hsub : (Finset.range qT).image q ⊆ Finset.range n := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (hq_lt k (Finset.mem_range.mp hk))
  have hfwd : ∑ u ∈ Finset.range n, pgFwdDeg mem u ≤ (arcSet G).card := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact hcsr.sum_fwdDeg_le Finset.univ
  calc ∑ k ∈ Finset.range qT, pgFwdDeg mem (q k)
      = ∑ u ∈ (Finset.range qT).image q, pgFwdDeg mem u := (Finset.sum_image hinj).symm
    _ ≤ ∑ u ∈ Finset.range n, pgFwdDeg mem u := Finset.sum_le_sum_of_subset hsub
    _ ≤ (arcSet G).card := hfwd

theorem qT_sub_one_le_m {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem : ℕ → ℕ} (hcsr : CSRValid G s t mem) {q : ℕ → ℕ} {qT : ℕ}
    (hq_lt : ∀ k < qT, q k < n)
    (hq_inj : ∀ k₁ k₂, k₁ < qT → k₂ < qT → q k₁ = q k₂ → k₁ = k₂)
    (hq_deg : ∀ k, 1 ≤ k → k < qT → 1 ≤ pgRevDeg n mem (q k)) :
    qT - 1 ≤ (arcSet G).card := by
  have hinj : Set.InjOn q (Finset.range qT : Set ℕ) := fun k₁ h₁ k₂ h₂ heq =>
    hq_inj k₁ k₂ (Finset.mem_range.mp h₁) (Finset.mem_range.mp h₂) heq
  have hsub : (Finset.range qT).image q ⊆ Finset.range n := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (hq_lt k (Finset.mem_range.mp hk))
  have hrev : ∑ u ∈ Finset.range n, pgRevDeg n mem u ≤ (arcSet G).card := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact hcsr.sum_revDeg_le Finset.univ
  have h1 : qT - 1 = ∑ _k ∈ Finset.Ico 1 qT, 1 := by simp
  have h2 : ∑ _k ∈ Finset.Ico 1 qT, 1 ≤ ∑ k ∈ Finset.Ico 1 qT, pgRevDeg n mem (q k) :=
    Finset.sum_le_sum fun k hk => hq_deg k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
  have h3 : ∑ k ∈ Finset.Ico 1 qT, pgRevDeg n mem (q k) ≤
      ∑ k ∈ Finset.range qT, pgRevDeg n mem (q k) :=
    Finset.sum_le_sum_of_subset (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
  have h4 : ∑ k ∈ Finset.range qT, pgRevDeg n mem (q k) ≤ (arcSet G).card :=
    calc ∑ k ∈ Finset.range qT, pgRevDeg n mem (q k)
        = ∑ u ∈ (Finset.range qT).image q, pgRevDeg n mem u := (Finset.sum_image hinj).symm
      _ ≤ ∑ u ∈ Finset.range n, pgRevDeg n mem u := Finset.sum_le_sum_of_subset hsub
      _ ≤ (arcSet G).card := hrev
  omega

/-- Core Phase A BFS tree invariant on unused saturated arcs `F \ U`. -/
structure PGPeelBfsCore {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (c : PGCtx) (F U : Finset (Fin n × Fin n)) (round qT : ℕ)
    (mem : ℕ → ℕ) : Prop where
  hround : 1 ≤ round
  hcsr : CSRValid G s t mem
  hflow : hcsr.flowSet c.satBase = F
  hused : hcsr.flowSet (pgUsedBase c) = U
  hvis_le : ∀ v : Fin n, mem (pgVisBase c + v.1) ≤ round
  hqT_pos : 1 ≤ qT
  hqT_le : qT ≤ n
  hq0 : mem (pgQBase c + 0) = s.1
  hq_lt : ∀ k < qT, mem (pgQBase c + k) < n
  hq_inj : ∀ k₁ k₂, k₁ < qT → k₂ < qT →
    mem (pgQBase c + k₁) = mem (pgQBase c + k₂) → k₁ = k₂
  hq_deg : ∀ k, 1 ≤ k → k < qT → 1 ≤ pgRevDeg n mem (mem (pgQBase c + k))
  hq_iff : ∀ v : Fin n,
    mem (pgVisBase c + v.1) = round ↔ ∃ k < qT, mem (pgQBase c + k) = v.1
  hpar : ∀ k (hk : k < qT), 1 ≤ k →
    let v : Fin n := ⟨mem (pgQBase c + k), hq_lt k hk⟩
    ∃ kp, ∃ hkp : kp < k,
      mem (pgParVBase c + v.1) = mem (pgQBase c + kp) ∧
      ∃ he : mem (pgParEBase c + v.1) < (arcSet G).card,
        let u : Fin n := ⟨mem (pgQBase c + kp), hq_lt kp (lt_trans hkp hk)⟩
        hcsr.arcAt ⟨mem (pgParEBase c + v.1), he⟩ = (u, v) ∧
        (u, v) ∈ F ∧ (u, v) ∉ U

private theorem PGPeelBfsCore.qT_lt_of_unvisited {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : PGCtx} {F U : Finset (Fin n × Fin n)} {round qT : ℕ} {mem : ℕ → ℕ}
    (core : PGPeelBfsCore G s t c F U round qT mem) {v : Fin n}
    (hvis : mem (pgVisBase c + v.1) ≠ round) : qT < n := by
  have hnot : v.1 ∉ (Finset.range qT).image (fun k => mem (pgQBase c + k)) := by
    intro hmem
    obtain ⟨k, hk, hqk⟩ := Finset.mem_image.mp hmem
    exact hvis ((core.hq_iff v).mpr ⟨k, Finset.mem_range.mp hk, hqk⟩)
  have hsub : (Finset.range qT).image (fun k => mem (pgQBase c + k)) ⊂ Finset.range n := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨v.1, Finset.mem_range.mpr v.2, hnot⟩
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (core.hq_lt k (Finset.mem_range.mp hk))
  have hcard : ((Finset.range qT).image (fun k => mem (pgQBase c + k))).card = qT := by
    rw [Finset.card_image_of_injOn (fun k₁ h₁ k₂ h₂ heq =>
      core.hq_inj k₁ k₂ (Finset.mem_range.mp h₁) (Finset.mem_range.mp h₂) heq),
      Finset.card_range]
  have hlt := Finset.card_lt_card hsub
  rw [hcard, Finset.card_range] at hlt
  exact hlt

private theorem PGPeelBfsCore.push {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : PGCtx} (hcm : PGCtxMatch G s t c) {F U : Finset (Fin n × Fin n)}
    {round qH qT : ℕ} {mem : ℕ → ℕ} (core : PGPeelBfsCore G s t c F U round qT mem)
    (hqH_lt : qH < qT) {u v : Fin n} (hu_eq : mem (pgQBase c + qH) = u.1)
    (hvis : mem (pgVisBase c + v.1) ≠ round) (hdeg : 1 ≤ pgRevDeg n mem v.1)
    (e : Fin (arcSet G).card)
    (harc : core.hcsr.arcAt e = (u, v) ∧ (u, v) ∈ F ∧ (u, v) ∉ U) :
    let mem' :=
      Function.update
        (Function.update
          (Function.update
            (Function.update mem (pgVisBase c + v.1) round)
            (pgQBase c + qT) v.1)
          (pgParVBase c + v.1) u.1)
        (pgParEBase c + v.1) e.1
    ∃ core' : PGPeelBfsCore G s t c F U round (qT + 1) mem',
      (∀ a < pgVisBase c, mem' a = mem a) ∧
      (∀ idx : Fin (arcSet G).card, core'.hcsr.arcAt idx = core.hcsr.arcAt idx) ∧
      (∀ k < qT, mem' (pgQBase c + k) = mem (pgQBase c + k)) ∧
      (∀ w : Fin n, mem' (pgVisBase c + w.1) =
        if w = v then round else mem (pgVisBase c + w.1)) ∧
      (∀ w : Fin n, mem (pgVisBase c + w.1) = round → mem' (pgVisBase c + w.1) = round) := by
  dsimp only
  have hqT_lt : qT < n := core.qT_lt_of_unvisited hvis
  have hn := hcm.hn; have hm := hcm.hm; have hsat := hcm.hsat; have hscr := hcm.hscr
  set mem' :=
    Function.update
      (Function.update
        (Function.update
          (Function.update mem (pgVisBase c + v.1) round)
          (pgQBase c + qT) v.1)
        (pgParVBase c + v.1) u.1)
      (pgParEBase c + v.1) e.1
  have hpre : ∀ a < pgVisBase c, mem' a = mem a := fun a ha => by
    dsimp only [mem']; simp only [pgCtx_addrs] at ha ⊢
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hcsr' : CSRValid G s t mem' :=
    core.hcsr.of_mem_eq fun a _ ha2 => hpre a (by simp only [pgCtx_addrs]; omega)
  have harc_eq : ∀ idx : Fin (arcSet G).card, hcsr'.arcAt idx = core.hcsr.arcAt idx := fun idx => by
    apply Prod.ext <;> apply Fin.ext
    · exact hpre _ (by simp only [pgCtx_addrs, csrArc_addrs]; omega)
    · exact hpre _ (by simp only [pgCtx_addrs, csrArc_addrs]; omega)
  have hflow' : hcsr'.flowSet c.satBase = F :=
    (core.hcsr.flowSet_congr hcsr' c.satBase harc_eq
      fun idx hidx => hpre _ (by simp only [pgCtx_addrs]; omega)).trans core.hflow
  have hused' : hcsr'.flowSet (pgUsedBase c) = U :=
    (core.hcsr.flowSet_congr hcsr' (pgUsedBase c) harc_eq
      fun idx hidx => hpre _ (by simp only [pgCtx_addrs]; omega)).trans core.hused
  have hq_old : ∀ k < qT, mem' (pgQBase c + k) = mem (pgQBase c + k) := fun k hk => by
    dsimp only [mem']; simp only [pgCtx_addrs]
    have hv := v.2
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hq_new : mem' (pgQBase c + qT) = v.1 := by
    dsimp only [mem']; simp only [pgCtx_addrs]
    have hv := v.2
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  have hvis_eq : ∀ w : Fin n,
      mem' (pgVisBase c + w.1) = if w = v then round else mem (pgVisBase c + w.1) := fun w => by
    dsimp only [mem']; simp only [pgCtx_addrs]
    have hv := v.2; have hw := w.2
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    by_cases hwv : w = v
    · subst hwv; rw [ite_eq_left rfl, Function.update_self]
    · rw [ite_eq_right hwv, Function.update_of_ne (by intro h; exact hwv (Fin.ext (by omega)))]
  have hvis_pres : ∀ w : Fin n,
      mem (pgVisBase c + w.1) = round → mem' (pgVisBase c + w.1) = round := fun w hw => by
    rw [hvis_eq w]; split_ifs <;> [rfl; exact hw]
  have hparV_eq : ∀ w : Fin n,
      mem' (pgParVBase c + w.1) = if w = v then u.1 else mem (pgParVBase c + w.1) := fun w => by
    dsimp only [mem']; simp only [pgCtx_addrs]
    have hv := v.2; have hw := w.2
    rw [Function.update_of_ne (by omega)]
    by_cases hwv : w = v
    · subst hwv; rw [ite_eq_left rfl, Function.update_self]
    · rw [ite_eq_right hwv, Function.update_of_ne (by intro h; exact hwv (Fin.ext (by omega))),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hparE_eq : ∀ w : Fin n,
      mem' (pgParEBase c + w.1) = if w = v then e.1 else mem (pgParEBase c + w.1) := fun w => by
    dsimp only [mem']; simp only [pgCtx_addrs]
    have hv := v.2; have hw := w.2
    by_cases hwv : w = v
    · subst hwv; rw [ite_eq_left rfl, Function.update_self]
    · rw [ite_eq_right hwv, Function.update_of_ne (by intro h; exact hwv (Fin.ext (by omega))),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
  have hdeg_eq : ∀ w < n, pgRevDeg n mem' w = pgRevDeg n mem w := fun w hw => by
    unfold pgRevDeg
    rw [hpre _ (by simp only [pgCtx_addrs, csrRev_addrs]; omega),
      hpre _ (by simp only [pgCtx_addrs, csrRev_addrs]; omega)]
  have hne_old : ∀ k < qT, mem (pgQBase c + k) ≠ v.1 := fun k hk heq =>
    hvis ((core.hq_iff v).mpr ⟨k, hk, heq⟩)
  refine ⟨{ hround := core.hround
            hcsr := hcsr'
            hflow := hflow'
            hused := hused'
            hvis_le := fun w => by
              rw [hvis_eq w]; by_cases hwv : w = v
              · rw [ite_eq_left hwv]
              · rw [ite_eq_right hwv]; exact core.hvis_le w
            hqT_pos := by omega
            hqT_le := by omega
            hq0 := (hq_old 0 (by have := core.hqT_pos; omega)).trans core.hq0
            hq_lt := fun k hk => by
              by_cases hkq : k < qT
              · rw [hq_old k hkq]; exact core.hq_lt k hkq
              · have hk' : k = qT := by omega
                subst k; rw [hq_new]; exact v.2
            hq_inj := fun k₁ k₂ h₁ h₂ heq => by
              by_cases hk₁ : k₁ < qT <;> by_cases hk₂ : k₂ < qT
              · rw [hq_old k₁ hk₁, hq_old k₂ hk₂] at heq; exact core.hq_inj k₁ k₂ hk₁ hk₂ heq
              · have hk₂' : k₂ = qT := by omega
                subst k₂; rw [hq_old k₁ hk₁, hq_new] at heq
                exact absurd heq (hne_old k₁ hk₁)
              · have hk₁' : k₁ = qT := by omega
                subst k₁; rw [hq_new, hq_old k₂ hk₂] at heq
                exact absurd heq.symm (hne_old k₂ hk₂)
              · omega
            hq_deg := fun k hk1 hk => by
              by_cases hkq : k < qT
              · rw [hq_old k hkq, hdeg_eq _ (core.hq_lt k hkq)]; exact core.hq_deg k hk1 hkq
              · have hk' : k = qT := by omega
                subst k; rw [hq_new, hdeg_eq _ v.2]; exact hdeg
            hq_iff := fun w => by
              rw [hvis_eq w]
              by_cases hwv : w = v
              · subst hwv; simp only [↓reduceIte, true_iff]
                exact ⟨qT, Nat.lt_succ_self _, hq_new⟩
              · rw [ite_eq_right hwv, core.hq_iff w]
                constructor
                · rintro ⟨k, hk, hqk⟩; exact ⟨k, by omega, (hq_old k hk).trans hqk⟩
                · rintro ⟨k, hk, hqk⟩
                  by_cases hkq : k < qT
                  · rw [hq_old k hkq] at hqk; exact ⟨k, hkq, hqk⟩
                  · have hk' : k = qT := by omega
                    subst k; rw [hq_new] at hqk; exact absurd (Fin.ext hqk.symm) hwv
            hpar := fun k hk hk1 => by
              by_cases hkq : k < qT
              · set wk : Fin n := ⟨mem (pgQBase c + k), core.hq_lt k hkq⟩
                have hwk_ne : wk ≠ v := fun h => hne_old k hkq (congrArg Fin.val h)
                have hq_k : mem' (pgQBase c + k) = wk.1 := hq_old k hkq
                obtain ⟨kp, hkp_lt, hpV, he_old, hspec_old⟩ := core.hpar k hkq hk1
                have hq_kp : mem' (pgQBase c + kp) = mem (pgQBase c + kp) := hq_old kp (by omega)
                refine ⟨kp, hkp_lt, ?_, ?_, ?_⟩
                · dsimp only; rw [hq_k, hparV_eq wk, ite_eq_right hwk_ne, hq_kp]; exact hpV
                · dsimp only; rw [hq_k, hparE_eq wk, ite_eq_right hwk_ne]; exact he_old
                · dsimp only at hspec_old ⊢
                  have hwk_eq :
                      (⟨mem' (pgQBase c + k), by rw [hq_old k hkq]; exact core.hq_lt k hkq⟩ :
                        Fin n) = wk := Fin.ext hq_k
                  have hkp_eq :
                      (⟨mem' (pgQBase c + kp),
                        by rw [hq_old kp (by omega)]; exact core.hq_lt kp (by omega)⟩ : Fin n) =
                      ⟨mem (pgQBase c + kp), core.hq_lt kp (by omega)⟩ := Fin.ext hq_kp
                  have hpE' : mem' (pgParEBase c + mem' (pgQBase c + k)) =
                      mem (pgParEBase c + wk.1) := by
                    rw [hq_k, hparE_eq wk, ite_eq_right hwk_ne]
                  have harc_idx : hcsr'.arcAt ⟨mem' (pgParEBase c + mem' (pgQBase c + k)),
                      by rw [hpE']; exact he_old⟩ =
                      core.hcsr.arcAt ⟨mem (pgParEBase c + wk.1), he_old⟩ := by
                    rw [harc_eq]; congr 1; exact Fin.ext hpE'
                  rw [harc_idx, hwk_eq, hkp_eq]; exact hspec_old
              · have hk' : k = qT := by omega
                subst k
                have hq_qH : mem' (pgQBase c + qH) = u.1 := (hq_old qH hqH_lt).trans hu_eq
                refine ⟨qH, hqH_lt, ?_, ?_, ?_⟩
                · dsimp only; rw [hq_new, hparV_eq v, ite_eq_left rfl, hq_qH]
                · dsimp only; rw [hq_new, hparE_eq v, ite_eq_left rfl]; exact e.2
                · dsimp only
                  have hv_eq : (⟨mem' (pgQBase c + qT), by rw [hq_new]; exact v.2⟩ : Fin n) = v :=
                    Fin.ext hq_new
                  have hu_eq' :
                      (⟨mem' (pgQBase c + qH), by rw [hq_qH]; exact u.2⟩ : Fin n) = u :=
                    Fin.ext hq_qH
                  have hpE' : mem' (pgParEBase c + mem' (pgQBase c + qT)) = e.1 := by
                    rw [hq_new, hparE_eq v, ite_eq_left rfl]
                  have harc_idx : hcsr'.arcAt ⟨mem' (pgParEBase c + mem' (pgQBase c + qT)),
                      by rw [hpE']; exact e.2⟩ = core.hcsr.arcAt e := by
                    rw [harc_eq]; congr 1; exact Fin.ext hpE'
                  rw [harc_idx, hv_eq, hu_eq']; exact harc },
    hpre, harc_eq, hq_old, hvis_eq, hvis_pres⟩

private structure PGPeelFwdInv {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (c : PGCtx) (F U : Finset (Fin n × Fin n))
    (round qH eStart eEnd e qT : ℕ) (u : Fin n) (mem : ℕ → ℕ) : Prop where
  core : PGPeelBfsCore G s t c F U round qT mem
  hqH_lt : qH < qT
  hu_eq : mem (pgQBase c + qH) = u.1
  he_range : eStart ≤ e ∧ e ≤ eEnd ∧
    eStart = mem (csrFwdOffBase + u.1) ∧ eEnd = mem (csrFwdOffBase + (u.1 + 1))
  hpopped : ∀ k (hk : k < qH), ∀ v : Fin n,
    (⟨mem (pgQBase c + k), core.hq_lt k (by omega)⟩, v) ∈ F →
    (⟨mem (pgQBase c + k), core.hq_lt k (by omega)⟩, v) ∉ U →
    mem (pgVisBase c + v.1) = round
  hfwd_done : ∀ idx (hidx : idx < (arcSet G).card), eStart ≤ idx → idx < e →
    core.hcsr.arcAt ⟨idx, hidx⟩ ∈ F →
    core.hcsr.arcAt ⟨idx, hidx⟩ ∉ U →
    mem (pgVisBase c + (core.hcsr.arcAt ⟨idx, hidx⟩).2.1) = round

private structure PGPeelBfsInv {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (c : PGCtx) (F U : Finset (Fin n × Fin n))
    (round qH qT : ℕ) (mem : ℕ → ℕ) : Prop where
  core : PGPeelBfsCore G s t c F U round qT mem
  hqH_le : qH ≤ qT
  hpopped : ∀ k (hk : k < qH), ∀ v : Fin n,
    (⟨mem (pgQBase c + k), core.hq_lt k (by omega)⟩, v) ∈ F →
    (⟨mem (pgQBase c + k), core.hq_lt k (by omega)⟩, v) ∉ U →
    mem (pgVisBase c + v.1) = round

private theorem pgPeelFwdStep_preserves {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : PGCtx} (hcm : PGCtxMatch G s t c) {F U : Finset (Fin n × Fin n)}
    {round qH eStart eEnd e qT : ℕ} {u : Fin n} {st : Memory.State}
    (inv : PGPeelFwdInv G s t c F U round qH eStart eEnd e qT u st.mem) (he : e < eEnd) :
    let d := ((c, (round, eEnd)), (e, qT))
    let res := (Memory.spec 0).clientResult st (pgPeelFwdStep d)
    let st' := (Memory.spec 0).clientState st (pgPeelFwdStep d)
    res.1 = e + 1 ∧ qT ≤ res.2 ∧
    (∀ k < qT, st'.mem (pgQBase c + k) = st.mem (pgQBase c + k)) ∧
    PGPeelFwdInv G s t c F U round qH eStart eEnd (e + 1) res.2 u st'.mem := by
  dsimp only
  have hn := hcm.hn; have hm := hcm.hm; have hsat := hcm.hsat; have hscr := hcm.hscr
  have heE_le : eEnd ≤ (arcSet G).card := by
    rw [inv.he_range.2.2.2]; exact pgFwdOff_le_m inv.core.hcsr (by omega)
  have he_lt : e < (arcSet G).card := by omega
  have hsrc_u : st.mem (csrArcSrcBase n (arcSet G).card + e) = u.1 :=
    (inv.core.hcsr.hfwd_range u e he_lt).mp
      ⟨inv.he_range.2.2.1 ▸ inv.he_range.1, inv.he_range.2.2.2 ▸ he⟩
  have hv_lt : st.mem (csrArcDstBase n (arcSet G).card + e) < n :=
    (inv.core.hcsr.harc_lt e he_lt).2
  set v : Fin n := ⟨st.mem (csrArcDstBase n (arcSet G).card + e), hv_lt⟩
  have harc_uv : inv.core.hcsr.arcAt ⟨e, he_lt⟩ = (u, v) :=
    Prod.ext (Fin.ext hsrc_u) rfl
  have hmemF : (u, v) ∈ F ↔ st.mem (c.satBase + e) ≠ 0 := by
    have h := inv.core.hcsr.mem_flowSet_iff c.satBase ⟨e, he_lt⟩
    rwa [inv.core.hflow, harc_uv] at h
  have hmemU : (u, v) ∈ U ↔ st.mem (pgUsedBase c + e) ≠ 0 := by
    have h := inv.core.hcsr.mem_flowSet_iff (pgUsedBase c) ⟨e, he_lt⟩
    rwa [inv.core.hused, harc_uv] at h
  have hqH_lt := inv.hqH_lt
  have he_ge := inv.he_range.1
  have hu2 := u.2
  obtain ⟨hev_new, hev_seen, hev_used, hev_unsat⟩ :=
    pgPeelFwdStep_eval (c := c) (r := round) (eE := eEnd) (e := e) (qT := qT) (st := st)
  rw [hn, hm] at hev_new hev_seen
  by_cases hf : st.mem (c.satBase + e) ≠ 0
  · by_cases hused : st.mem (pgUsedBase c + e) = 0
    · by_cases hvis : st.mem (pgVisBase c + v.1) ≠ round
      · have hqT_lt : qT < n := inv.core.qT_lt_of_unvisited hvis
        have hsrc_lt : st.mem (csrArcSrcBase n (arcSet G).card + e) < n := by
          rw [hsrc_u]; exact u.2
        obtain ⟨hres_s, hst_s⟩ := hev_new hf hused hv_lt hvis hqT_lt hsrc_lt
        rw [hres_s, hst_s]
        dsimp only
        rw [hsrc_u]
        have hdeg : 1 ≤ pgRevDeg n st.mem v.1 := pgRevDeg_pos_of_arcDst inv.core.hcsr he_lt
        have hnotU : (u, v) ∉ U := fun h => by have := hmemU.mp h; omega
        obtain ⟨core', hpre, harc_eq, hq_old, hvis_eq, hvis_pres⟩ :=
          inv.core.push hcm inv.hqH_lt inv.hu_eq hvis hdeg ⟨e, he_lt⟩
            ⟨harc_uv, hmemF.mpr hf, hnotU⟩
        refine ⟨rfl, Nat.le_succ _, hq_old,
          ⟨core', by omega, (hq_old _ inv.hqH_lt).trans inv.hu_eq, ?_, ?_, ?_⟩⟩
        · exact ⟨by omega, by omega,
            inv.he_range.2.2.1.trans
              (hpre _ (by simp only [pgCtx_addrs, csrFwdOff_addr]; omega)).symm,
            inv.he_range.2.2.2.trans
              (hpre _ (by simp only [pgCtx_addrs, csrFwdOff_addr]; omega)).symm⟩
        · intro k hk w hwF hwU
          have hqk := hq_old k (by omega)
          have hfin : (⟨_, core'.hq_lt k (by omega)⟩ : Fin n) =
              ⟨st.mem (pgQBase c + k), inv.core.hq_lt k (by omega)⟩ := Fin.ext hqk
          rw [hfin] at hwF hwU
          exact hvis_pres w (inv.hpopped k hk w hwF hwU)
        · intro idx hidx hge hlt hF_i hU_i
          rw [harc_eq ⟨idx, hidx⟩] at hF_i hU_i ⊢
          by_cases hidx_e : idx < e
          · exact hvis_pres _ (inv.hfwd_done idx hidx hge hidx_e hF_i hU_i)
          · have hidx_eq : idx = e := by omega
            subst hidx_eq
            rw [harc_uv]; dsimp only; rw [hvis_eq v, ite_eq_left rfl]
      · have hvis_eq : st.mem (pgVisBase c + v.1) = round := not_ne_iff.mp hvis
        obtain ⟨hres_s, hst_s⟩ := hev_seen hf hused hv_lt hvis_eq
        rw [hres_s, hst_s]
        dsimp only
        refine ⟨rfl, le_rfl, fun _ _ => rfl,
          ⟨inv.core, inv.hqH_lt, inv.hu_eq, ⟨by omega, by omega, inv.he_range.2.2⟩,
            inv.hpopped, ?_⟩⟩
        intro idx hidx hge hlt hF_i hU_i
        by_cases hidx_e : idx < e
        · exact inv.hfwd_done idx hidx hge hidx_e hF_i hU_i
        · have hidx_eq : idx = e := by omega
          subst hidx_eq; rw [harc_uv]; exact hvis_eq
    · obtain ⟨hres_s, hst_s⟩ := hev_used hf hused
      rw [hres_s, hst_s]
      dsimp only
      refine ⟨rfl, le_rfl, fun _ _ => rfl,
        ⟨inv.core, inv.hqH_lt, inv.hu_eq, ⟨by omega, by omega, inv.he_range.2.2⟩,
          inv.hpopped, ?_⟩⟩
      intro idx hidx hge hlt hF_i hU_i
      by_cases hidx_e : idx < e
      · exact inv.hfwd_done idx hidx hge hidx_e hF_i hU_i
      · have hidx_eq : idx = e := by omega
        subst hidx_eq; rw [harc_uv] at hU_i; exact absurd (hmemU.mpr hused) hU_i
  · obtain ⟨hres_s, hst_s⟩ := hev_unsat (not_not.mp hf)
    rw [hres_s, hst_s]
    dsimp only
    refine ⟨rfl, le_rfl, fun _ _ => rfl,
      ⟨inv.core, inv.hqH_lt, inv.hu_eq, ⟨by omega, by omega, inv.he_range.2.2⟩,
        inv.hpopped, ?_⟩⟩
    intro idx hidx hge hlt hF_i hU_i
    by_cases hidx_e : idx < e
    · exact inv.hfwd_done idx hidx hge hidx_e hF_i hU_i
    · have hidx_eq : idx = e := by omega
      subst hidx_eq; rw [harc_uv] at hF_i; exact absurd (hmemF.mp hF_i) hf

private theorem pgPeelBfsStep_preserves {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : PGCtx} (hcm : PGCtxMatch G s t c) {F U : Finset (Fin n × Fin n)}
    {round qH qT : ℕ} {st : Memory.State}
    (inv : PGPeelBfsInv G s t c F U round qH qT st.mem) (hqH : qH < qT) :
    let d := ((c, round), (qH, qT))
    let res := (Memory.spec 0).clientResult st (pgPeelBfsStep d)
    let st' := (Memory.spec 0).clientState st (pgPeelBfsStep d)
    res.1 = qH + 1 ∧ qT ≤ res.2 ∧
    (∀ k < qT, st'.mem (pgQBase c + k) = st.mem (pgQBase c + k)) ∧
    memoryCost (pgPeelBfsStep d) st ≤ 3 + 9 * pgFwdDeg st.mem (st.mem (pgQBase c + qH)) ∧
    PGPeelBfsInv G s t c F U round (qH + 1) res.2 st'.mem := by
  dsimp only
  have hu_lt : st.mem (pgQBase c + qH) < n := inv.core.hq_lt qH hqH
  set u : Fin n := ⟨st.mem (pgQBase c + qH), hu_lt⟩
  set eS := st.mem (csrFwdOffBase + u.1)
  set eE := st.mem (csrFwdOffBase + (u.1 + 1))
  have heSE : eS ≤ eE := inv.core.hcsr.hfwd_mono u.1 u.2
  have heE_le : eE ≤ (arcSet G).card := pgFwdOff_le_m inv.core.hcsr (by omega)
  have hcond : eS ≤ eE ∧ eE ≤ c.m := ⟨heSE, hcm.hm ▸ heE_le⟩
  have hloop : ∀ (fuel : ℕ) (e q : ℕ) (s_in : Memory.State),
      eE - e ≤ fuel →
      PGPeelFwdInv G s t c F U round qH eS eE e q u s_in.mem →
      let prog := boundedWhile (fun d a => a.1 < d.2.2) pgPeelFwdStep (c, (round, eE)) fuel (e, q)
      let res := (Memory.spec 0).clientResult s_in prog
      let s_out := (Memory.spec 0).clientState s_in prog
      q ≤ res.2 ∧
      (∀ k < q, s_out.mem (pgQBase c + k) = s_in.mem (pgQBase c + k)) ∧
      PGPeelFwdInv G s t c F U round qH eS eE eE res.2 u s_out.mem := by
    intro fuel
    induction fuel with
    | zero =>
      intro e q s_in hle hinv
      dsimp only
      have heq : e = eE := by have := hinv.he_range.2.1; omega
      subst heq
      unfold boundedWhile; rw [clientResult_pure, clientState_pure]
      exact ⟨le_rfl, fun _ _ => rfl, hinv⟩
    | succ fuel ih =>
      intro e q s_in hle hinv
      dsimp only
      by_cases hlt : e < eE
      · have hstep_res : (Memory.spec 0).clientResult s_in
            (boundedWhile (fun d a => a.1 < d.2.2) pgPeelFwdStep (c, (round, eE)) (fuel + 1)
              (e, q)) =
            (Memory.spec 0).clientResult
              ((Memory.spec 0).clientState s_in (pgPeelFwdStep ((c, (round, eE)), (e, q))))
              (boundedWhile (fun d a => a.1 < d.2.2) pgPeelFwdStep (c, (round, eE)) fuel
                ((Memory.spec 0).clientResult s_in
                  (pgPeelFwdStep ((c, (round, eE)), (e, q))))) := by
          conv_lhs => unfold boundedWhile
          rw [ite_eq_left hlt, clientResult_bind]
        have hstep_st : (Memory.spec 0).clientState s_in
            (boundedWhile (fun d a => a.1 < d.2.2) pgPeelFwdStep (c, (round, eE)) (fuel + 1)
              (e, q)) =
            (Memory.spec 0).clientState
              ((Memory.spec 0).clientState s_in (pgPeelFwdStep ((c, (round, eE)), (e, q))))
              (boundedWhile (fun d a => a.1 < d.2.2) pgPeelFwdStep (c, (round, eE)) fuel
                ((Memory.spec 0).clientResult s_in
                  (pgPeelFwdStep ((c, (round, eE)), (e, q))))) := by
          conv_lhs => unfold boundedWhile
          rw [ite_eq_left hlt, clientState_bind]
        obtain ⟨h1, hq1, hqold1, hinv1⟩ := pgPeelFwdStep_preserves hcm hinv hlt
        set a1 := (Memory.spec 0).clientResult s_in (pgPeelFwdStep ((c, (round, eE)), (e, q)))
        set s1 := (Memory.spec 0).clientState s_in (pgPeelFwdStep ((c, (round, eE)), (e, q)))
        have ha1 : a1 = (e + 1, a1.2) := Prod.ext h1 rfl
        obtain ⟨hq2, hqold2, hinv2⟩ := ih (e + 1) a1.2 s1 (by omega) hinv1
        rw [hstep_res, hstep_st, ha1]
        exact ⟨hq1.trans hq2, fun k hk => (hqold2 k (by omega)).trans (hqold1 k hk), hinv2⟩
      · have heq : e = eE := by have := hinv.he_range.2.1; omega
        subst heq
        have hdone :
            (Memory.spec 0).clientResult s_in
              (boundedWhile (fun d a => a.1 < d.2.2) pgPeelFwdStep (c, (round, eE)) (fuel + 1)
                (eE, q)) = (eE, q) ∧
            (Memory.spec 0).clientState s_in
              (boundedWhile (fun d a => a.1 < d.2.2) pgPeelFwdStep (c, (round, eE)) (fuel + 1)
                (eE, q)) = s_in := by
          unfold boundedWhile; rw [ite_eq_right hlt, clientResult_pure, clientState_pure]
          exact ⟨rfl, rfl⟩
        rw [hdone.1, hdone.2]
        exact ⟨le_rfl, fun _ _ => rfl, hinv⟩
  have hinit : PGPeelFwdInv G s t c F U round qH eS eE eS qT u st.mem :=
    ⟨inv.core, hqH, rfl, ⟨le_rfl, heSE, rfl, rfl⟩, inv.hpopped, fun _ _ h1 h2 => by omega⟩
  obtain ⟨hq_le, hq_old, hfin⟩ := hloop eE eS qT st (by omega) hinit
  obtain ⟨hres_bfs, hst_bfs, hmc_bfs_eq⟩ :=
    pgPeelBfsStep_of_lt (c := c) (r := round) (qH := qH) (qT := qT) (st := st) (hcm.hn ▸ hu_lt)
  have hmc_step : memoryCost (pgPeelBfsStep ((c, round), (qH, qT))) st ≤
      3 + 9 * pgFwdDeg st.mem u.1 := by
    rw [hmc_bfs_eq]
    have hmc_l := memoryCost_pgPeelFwdLoop_le ((c, (round, eE)), (eS, qT)) st
    dsimp only [pgFwdDeg, u, eS, eE] at hmc_l ⊢; omega
  have hfwd_eq : pgPeelFwdLoop ((c, (round, eE)), (eS, qT)) =
      boundedWhile (fun d a => a.1 < d.2.2) pgPeelFwdStep (c, (round, eE)) eE (eS, qT) :=
    pgPeelFwdLoop_of_bounds hcond
  rw [hres_bfs, hst_bfs]
  dsimp only
  change (qH + 1, ((Memory.spec 0).clientResult st
      (pgPeelFwdLoop ((c, (round, eE)), (eS, qT)))).2).1 = qH + 1 ∧
    qT ≤ (qH + 1, ((Memory.spec 0).clientResult st
      (pgPeelFwdLoop ((c, (round, eE)), (eS, qT)))).2).2 ∧
    (∀ k < qT, ((Memory.spec 0).clientState st
      (pgPeelFwdLoop ((c, (round, eE)), (eS, qT)))).mem (pgQBase c + k) = st.mem (pgQBase c + k)) ∧
    memoryCost (pgPeelBfsStep ((c, round), (qH, qT))) st ≤
      3 + 9 * pgFwdDeg st.mem (st.mem (pgQBase c + qH)) ∧
    PGPeelBfsInv G s t c F U round (qH + 1)
      (qH + 1, ((Memory.spec 0).clientResult st
        (pgPeelFwdLoop ((c, (round, eE)), (eS, qT)))).2).2
      ((Memory.spec 0).clientState st (pgPeelFwdLoop ((c, (round, eE)), (eS, qT)))).mem
  rw [hfwd_eq]
  refine ⟨rfl, hq_le, hq_old, hmc_step, ⟨hfin.core, by have := hfin.hqH_lt; omega, ?_⟩⟩
  intro k hk v hF_kv hU_kv
  by_cases hkq : k < qH
  · exact hfin.hpopped k hkq v hF_kv hU_kv
  · have hk_eq : k = qH := by omega
    subst k
    have hu_eq' : (⟨_, hfin.core.hq_lt qH (by omega)⟩ : Fin n) = u := Fin.ext hfin.hu_eq
    rw [hu_eq'] at hF_kv hU_kv
    have hadj : G.Adj u v := mem_arcSet.mp (by
      have hsub := hfin.core.hcsr.flowSet_subset_arcSet c.satBase
      rw [hfin.core.hflow] at hsub
      exact hsub hF_kv)
    obtain ⟨idx, hidx, hsrc, hdst⟩ := hfin.core.hcsr.harc_surj u v hadj
    have hrange := (hfin.core.hcsr.hfwd_range u idx hidx).mpr hsrc
    rw [← hfin.he_range.2.2.1, ← hfin.he_range.2.2.2] at hrange
    have harc_idx : hfin.core.hcsr.arcAt ⟨idx, hidx⟩ = (u, v) :=
      Prod.ext (Fin.ext hsrc) (Fin.ext hdst)
    have hres := hfin.hfwd_done idx hidx hrange.1 hrange.2 (harc_idx ▸ hF_kv) (harc_idx ▸ hU_kv)
    rw [harc_idx] at hres; exact hres

/-- Phase A forward BFS round specification on unused saturated arcs `F \ U`. -/
theorem pgPeelBfsLoop_spec {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : PGCtx} (hcm : PGCtxMatch G s t c) {F U : Finset (Fin n × Fin n)}
    {round : ℕ} {st : Memory.State}
    (hround : 1 ≤ round)
    (hcsr : CSRValid G s t st.mem) (hflow : hcsr.flowSet c.satBase = F)
    (hused : hcsr.flowSet (pgUsedBase c) = U)
    (hvis_lt : ∀ v : Fin n, st.mem (pgVisBase c + v.1) < round) :
    let st0 : Memory.State :=
      ⟨Function.update (Function.update st.mem (pgVisBase c + s.1) round) (pgQBase c) s.1,
        st.frontier⟩
    let prog := boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, round) c.n (0, 1)
    let res := (Memory.spec 0).clientResult st0 prog
    let st1 := (Memory.spec 0).clientState st0 prog
    PGPeelBfsCore G s t c F U round res.2 st1.mem ∧
      res.2 - 1 ≤ (arcSet G).card ∧
      memoryCost prog st0 ≤ 12 * (arcSet G).card + 3 ∧
      (∀ a, (a < pgVisBase c ∨ c.scratchBase + 2 + c.m + 5 * c.n ≤ a) →
        st1.mem a = st.mem a) ∧
      (st1.mem (pgVisBase c + t.1) ≠ round →
        ∀ u v : Fin n, st1.mem (pgVisBase c + u.1) = round →
          (u, v) ∈ F → (u, v) ∉ U → st1.mem (pgVisBase c + v.1) = round) := by
  dsimp only
  have hn := hcm.hn; have hm := hcm.hm; have hsat := hcm.hsat; have hscr := hcm.hscr
  set st0 : Memory.State :=
    ⟨Function.update (Function.update st.mem (pgVisBase c + s.1) round) (pgQBase c) s.1,
      st.frontier⟩
  have hpre0 : ∀ a, (a < pgVisBase c ∨ c.scratchBase + 2 + c.m + 5 * c.n ≤ a) →
      st0.mem a = st.mem a := fun a ha => by
    dsimp only [st0]; simp only [pgCtx_addrs] at ha ⊢
    have hs := s.2
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hcsr0 : CSRValid G s t st0.mem :=
    hcsr.of_mem_eq fun a _ ha2 => hpre0 a (Or.inl (by simp only [pgCtx_addrs]; omega))
  have harc0 : ∀ idx : Fin (arcSet G).card, hcsr0.arcAt idx = hcsr.arcAt idx := fun idx => by
    apply Prod.ext <;> apply Fin.ext
    · exact hpre0 _ (Or.inl (by simp only [pgCtx_addrs, csrArc_addrs]; omega))
    · exact hpre0 _ (Or.inl (by simp only [pgCtx_addrs, csrArc_addrs]; omega))
  have hflow0 : hcsr0.flowSet c.satBase = F :=
    (hcsr.flowSet_congr hcsr0 c.satBase harc0
      fun idx hidx => hpre0 _ (Or.inl (by simp only [pgCtx_addrs]; omega))).trans hflow
  have hused0 : hcsr0.flowSet (pgUsedBase c) = U :=
    (hcsr.flowSet_congr hcsr0 (pgUsedBase c) harc0
      fun idx hidx => hpre0 _ (Or.inl (by simp only [pgCtx_addrs]; omega))).trans hused
  have hvis0 : ∀ v : Fin n, st0.mem (pgVisBase c + v.1) =
      if v = s then round else st.mem (pgVisBase c + v.1) := fun v => by
    dsimp only [st0]; simp only [pgCtx_addrs]
    have hs := s.2; have hv := v.2
    rw [Function.update_of_ne (by omega)]
    by_cases hvs : v = s
    · subst hvs; rw [ite_eq_left rfl, Function.update_self]
    · rw [ite_eq_right hvs, Function.update_of_ne (by intro h; exact hvs (Fin.ext (by omega)))]
  have hq0_eq : st0.mem (pgQBase c + 0) = s.1 := by
    dsimp only [st0]; rw [Nat.add_zero, Function.update_self]
  have hcore0 : PGPeelBfsCore G s t c F U round 1 st0.mem :=
    { hround := hround
      hcsr := hcsr0
      hflow := hflow0
      hused := hused0
      hvis_le := fun v => by
        rw [hvis0 v]; split_ifs
        · exact le_rfl
        · exact Nat.le_of_lt (hvis_lt v)
      hqT_pos := le_rfl
      hqT_le := Fin.pos s
      hq0 := hq0_eq
      hq_lt := fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0; rw [hq0_eq]; exact s.2
      hq_inj := fun k₁ k₂ h₁ h₂ _ => by omega
      hq_deg := fun k hk1 hk => by omega
      hq_iff := fun v => by
        rw [hvis0 v]
        by_cases hvs : v = s
        · subst hvs; simp only [↓reduceIte, true_iff]; exact ⟨0, Nat.zero_lt_one, hq0_eq⟩
        · rw [ite_eq_right hvs]
          constructor
          · intro h; exact absurd h (Nat.ne_of_lt (hvis_lt v))
          · rintro ⟨k, hk, hqk⟩
            have hk0 : k = 0 := by omega
            subst hk0
            rw [hq0_eq] at hqk; exact absurd (Fin.ext hqk.symm) hvs
      hpar := fun k hk hk1 => by omega }
  have hinv0 : PGPeelBfsInv G s t c F U round 0 1 st0.mem :=
    ⟨hcore0, Nat.zero_le _, fun k hk => by omega⟩
  have hloop : ∀ (fuel qH qT : ℕ) (s_in : Memory.State),
      n - qH ≤ fuel →
      PGPeelBfsInv G s t c F U round qH qT s_in.mem →
      let prog := boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, round) fuel (qH, qT)
      let res := (Memory.spec 0).clientResult s_in prog
      let s_out := (Memory.spec 0).clientState s_in prog
      qT ≤ res.2 ∧ res.1 = res.2 ∧
      (∀ k < qT, s_out.mem (pgQBase c + k) = s_in.mem (pgQBase c + k)) ∧
      memoryCost prog s_in ≤
        3 * (res.2 - qH) + 9 * ∑ k ∈ Finset.Ico qH res.2, pgFwdDeg s_in.mem
          (s_out.mem (pgQBase c + k)) ∧
      PGPeelBfsInv G s t c F U round res.2 res.2 s_out.mem := by
    intro fuel
    induction fuel with
    | zero =>
      intro qH qT s_in hle hinv
      dsimp only
      have hq : qH = qT := by have := hinv.hqH_le; have := hinv.core.hqT_le; omega
      subst hq
      unfold boundedWhile; rw [clientResult_pure, clientState_pure, memoryCost_pure]
      exact ⟨le_rfl, rfl, fun _ _ => rfl, Nat.zero_le _, hinv⟩
    | succ fuel ih =>
      intro qH qT s_in hle hinv
      dsimp only
      by_cases hlt : qH < qT
      · set a1 := (Memory.spec 0).clientResult s_in (pgPeelBfsStep ((c, round), (qH, qT)))
        set s1 := (Memory.spec 0).clientState s_in (pgPeelBfsStep ((c, round), (qH, qT)))
        have hstep_res : (Memory.spec 0).clientResult s_in
            (boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, round) (fuel + 1) (qH, qT)) =
            (Memory.spec 0).clientResult s1
              (boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, round) fuel a1) := by
          conv_lhs => unfold boundedWhile; rw [ite_eq_left hlt, clientResult_bind]
        have hstep_st : (Memory.spec 0).clientState s_in
            (boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, round) (fuel + 1) (qH, qT)) =
            (Memory.spec 0).clientState s1
              (boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, round) fuel a1) := by
          conv_lhs => unfold boundedWhile; rw [ite_eq_left hlt, clientState_bind]
        have hstep_mc : memoryCost
            (boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, round) (fuel + 1) (qH, qT))
              s_in =
            memoryCost (pgPeelBfsStep ((c, round), (qH, qT))) s_in +
            memoryCost (boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c,
              round) fuel a1) s1 := by
          conv_lhs => unfold boundedWhile; rw [ite_eq_left hlt, memoryCost_bind']
        obtain ⟨h1, hq1, hqold1, hmc1, hinv1⟩ := pgPeelBfsStep_preserves hcm hinv hlt
        have ha1 : a1 = (qH + 1, a1.2) := Prod.ext h1 rfl
        have hfuel' : n - (qH + 1) ≤ fuel := by have := hinv.core.hqT_le; omega
        obtain ⟨hq2, heq2, hqold2, hmc2, hinv2⟩ := ih (qH + 1) a1.2 s1 hfuel' hinv1
        rw [hstep_res, hstep_st, hstep_mc, ha1]
        set res2 := (Memory.spec 0).clientResult s1
          (boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, round) fuel (qH + 1, a1.2))
        set s2 := (Memory.spec 0).clientState s1
          (boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, round) fuel (qH + 1, a1.2))
        have hfwd_eq : ∀ u < n, pgFwdDeg s1.mem u = pgFwdDeg s_in.mem u := fun u hu => by
          unfold pgFwdDeg
          have hp1 := preservesAt_pgPeelBfsStep (c := c) (r := round) (qH := qH) (qT := qT)
            (a := csrFwdOffBase + (u + 1))
            (Or.inl (by simp only [pgCtx_addrs, csrFwdOff_addr]; omega)) s_in
          have hp2 := preservesAt_pgPeelBfsStep (c := c) (r := round) (qH := qH) (qT := qT)
            (a := csrFwdOffBase + u)
            (Or.inl (by simp only [pgCtx_addrs, csrFwdOff_addr]; omega)) s_in
          rw [hp1, hp2]
        have hsum_eq : ∑ k ∈ Finset.Ico (qH + 1) res2.2, pgFwdDeg s1.mem (s2.mem (pgQBase c + k)) =
            ∑ k ∈ Finset.Ico (qH + 1) res2.2, pgFwdDeg s_in.mem (s2.mem (pgQBase c + k)) :=
          Finset.sum_congr rfl fun k hk =>
            hfwd_eq _ (hinv2.core.hq_lt k (Finset.mem_Ico.mp hk).2)
        have hq1' : qT ≤ a1.2 := hq1
        have hq2' : a1.2 ≤ res2.2 := hq2
        have hq_qH : s2.mem (pgQBase c + qH) = s_in.mem (pgQBase c + qH) :=
          (hqold2 qH (by omega)).trans (hqold1 qH hlt)
        have hsum_split :
            ∑ k ∈ Finset.Ico qH res2.2, pgFwdDeg s_in.mem (s2.mem (pgQBase c + k)) =
            pgFwdDeg s_in.mem (s_in.mem (pgQBase c + qH)) +
              ∑ k ∈ Finset.Ico (qH + 1) res2.2, pgFwdDeg s_in.mem (s2.mem (pgQBase c + k)) := by
          rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : qH < res2.2), hq_qH]
        refine ⟨hq1'.trans hq2', heq2, fun k hk => (hqold2 k (by omega)).trans (hqold1 k hk), ?_,
          hinv2⟩
        change memoryCost (pgPeelBfsStep ((c, round), (qH, qT))) s_in +
            memoryCost
              (boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, round) fuel (qH + 1, a1.2))
              s1 ≤
          3 * (res2.2 - qH) +
            9 * ∑ k ∈ Finset.Ico qH res2.2, pgFwdDeg s_in.mem (s2.mem (pgQBase c + k))
        have hmc2' : memoryCost
              (boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, round) fuel (qH + 1, a1.2))
              s1 ≤
            3 * (res2.2 - (qH + 1)) +
              9 * ∑ k ∈ Finset.Ico (qH + 1) res2.2, pgFwdDeg s_in.mem (s2.mem (pgQBase c + k)) := by
          rw [← hsum_eq]; exact hmc2
        rw [hsum_split]
        omega
      · have heq : qH = qT := by have := hinv.hqH_le; omega
        subst heq
        have hdone :
            (Memory.spec 0).clientResult s_in
              (boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, round) (fuel + 1) (qH, qH)) =
              (qH, qH) ∧
            (Memory.spec 0).clientState s_in
              (boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, round) (fuel + 1) (qH, qH)) =
              s_in ∧
            memoryCost
              (boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, round) (fuel + 1) (qH, qH))
              s_in = 0 := by
          unfold boundedWhile
          rw [ite_eq_right hlt, clientResult_pure, clientState_pure, memoryCost_pure]
          exact ⟨rfl, rfl, rfl⟩
        rw [hdone.1, hdone.2.1, hdone.2.2]
        exact ⟨le_rfl, rfl, fun _ _ => rfl, Nat.zero_le _, hinv⟩
  obtain ⟨_, _, _, hmc_all, hfin⟩ := hloop c.n 0 1 st0 (by omega) hinv0
  set res := (Memory.spec 0).clientResult st0
    (boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, round) c.n (0, 1))
  set st1 := (Memory.spec 0).clientState st0
    (boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, round) c.n (0, 1))
  have hpres_all : ∀ a, (a < pgVisBase c ∨ c.scratchBase + 2 + c.m + 5 * c.n ≤ a) →
      st1.mem a = st.mem a := fun a ha =>
    (preservesAt_boundedWhile _ _ _ _ (fun _ => preservesAt_pgPeelBfsStep ha) _ _ st0).trans
      (hpre0 a ha)
  have hqT_le_m : res.2 - 1 ≤ (arcSet G).card :=
    qT_sub_one_le_m hfin.core.hcsr hfin.core.hq_lt hfin.core.hq_inj hfin.core.hq_deg
  have hsum_deg : ∑ k ∈ Finset.Ico 0 res.2, pgFwdDeg st0.mem (st1.mem (pgQBase c + k)) ≤
      (arcSet G).card := by
    have h1 : Finset.Ico 0 res.2 = Finset.range res.2 := by
      ext x; simp
    rw [h1]
    have h2 : ∑ k ∈ Finset.range res.2, pgFwdDeg st0.mem (st1.mem (pgQBase c + k)) =
        ∑ k ∈ Finset.range res.2, pgFwdDeg st1.mem (st1.mem (pgQBase c + k)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hlt := hfin.core.hq_lt k (Finset.mem_range.mp hk)
      unfold pgFwdDeg
      have hp1 := preservesAt_boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, round)
        (csrFwdOffBase + (st1.mem (pgQBase c + k) + 1))
        (fun _ => preservesAt_pgPeelBfsStep
          (Or.inl (by simp only [pgCtx_addrs, csrFwdOff_addr] at hlt ⊢; omega)))
        c.n (0, 1) st0
      have hp2 := preservesAt_boundedWhile (fun _ a => a.1 < a.2) pgPeelBfsStep (c, round)
        (csrFwdOffBase + st1.mem (pgQBase c + k))
        (fun _ => preservesAt_pgPeelBfsStep
          (Or.inl (by simp only [pgCtx_addrs, csrFwdOff_addr] at hlt ⊢; omega)))
        c.n (0, 1) st0
      rw [hp1, hp2]
    rw [h2]
    exact sum_pgFwdDeg_queue_le hfin.core.hcsr hfin.core.hq_lt hfin.core.hq_inj
  refine ⟨hfin.core, hqT_le_m, by omega, hpres_all, ?_⟩
  intro _ u v hu_vis hF_uv hU_uv
  obtain ⟨k, hk, hqk⟩ := (hfin.core.hq_iff u).mp hu_vis
  have hu_fin : (⟨st1.mem (pgQBase c + k), hfin.core.hq_lt k hk⟩ : Fin n) = u := Fin.ext hqk
  exact hfin.hpopped k hk v (hu_fin.symm ▸ hF_uv) (hu_fin.symm ▸ hU_uv)


end Papers.arxiv_2303_07290
