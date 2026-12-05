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

public import Papers.arxiv_2303_07290.DisjointAlgoCore
public import CslibFrontier.DataStructure.Memory.Spec
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup

/-!
# Compressed Sparse Row (CSR) Digraph Encoding for Section 4 Word-RAM Algorithms

Forward+reverse Compressed Sparse Row (CSR) Word-RAM input encodings (`encodeCSRDigraph`,
`encodeCSRWithFlow`) and abstract layout predicate `CSRValid` for Mark de Berg, Andrés López
Martínez, and Frits Spieksma, *"Finding Diverse Minimum s-t Cuts"* (`arXiv:2303.07290`).

## Main definitions

* `Papers.arxiv_2303_07290.encodeCSRDigraph`, `encodeCSRWithFlow`: `O(n + m)`-word forward and
  reverse CSR encodings of a digraph `G` on `Fin n` with terminals `s, t` (and optional `0/1` flow
  or path-arc indicator `F`).
* `Papers.arxiv_2303_07290.CSRValid`, `CSRValid.arcAt`, `CSRValid.flowSet`: abstract CSR memory
  predicate and decoded flow set.

## Main results

* `Papers.arxiv_2303_07290.csrValid_init_encodeCSRDigraph`,
  `Papers.arxiv_2303_07290.csrValid_init_encodeCSRWithFlow`: exact CSR memory initialization.
* `Papers.arxiv_2303_07290.CSRValid.sum_fwdDeg_le`,
  `Papers.arxiv_2303_07290.CSRValid.sum_revDeg_le`: degree-sum bounds (`≤ m`) for amortized
  `O(m)` Word-RAM traversal analysis.
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.DataStructure Cslib.WordRAM

section CSREncoding

/-- Outgoing neighbors of `u` in `G` as a sorted duplicate-free list. -/
@[expose] def outNbrs {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    List (Fin n) :=
  (List.finRange n).filter fun v => G.Adj u v

/-- Forward-ordered list of all directed arcs of `G` (sorted by tail `u`, then head `v`). -/
@[expose] def csrArcsList {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u => (outNbrs G u).map (u, ·)

/-- Forward CSR offset `fwdOff[u]` = number of arcs with tail `< u` (for `0 ≤ u ≤ n`). -/
@[expose] def csrFwdOff {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (u : ℕ) : ℕ :=
  ((List.finRange n).take u).foldl (fun acc x => acc + (outNbrs G x).length) 0

/-- Forward CSR offset array of length `n + 1`. -/
@[expose] def csrFwdOffList {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] : List ℕ :=
  (List.range (n + 1)).map (csrFwdOff G)

/-- Incoming arc indices of `v` in `csrArcsList G`. -/
@[expose] def inArcIdxs {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    List ℕ :=
  (List.range (csrArcsList G).length).filter fun e =>
    match (csrArcsList G)[e]? with
    | some p => p.2 = v
    | none => false

/-- Reverse CSR offset `revOff[v]` = number of arcs with head `< v` (for `0 ≤ v ≤ n`). -/
@[expose] def csrRevOff {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (v : ℕ) : ℕ :=
  ((List.finRange n).take v).foldl (fun acc x => acc + (inArcIdxs G x).length) 0

/-- Reverse CSR offset array of length `n + 1`. -/
@[expose] def csrRevOffList {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] : List ℕ :=
  (List.range (n + 1)).map (csrRevOff G)

/-- Reverse CSR arc-index permutation array of length `m`. -/
@[expose] def csrRevArcList {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] : List ℕ :=
  (List.finRange n).flatMap (inArcIdxs G)

/-- Source-vertex array `arcSrc[e]` for `e < m`. -/
@[expose] def csrArcSrcList {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] : List ℕ :=
  (csrArcsList G).map fun p => p.1.1

/-- Target-vertex array `arcDst[e]` for `e < m`. -/
@[expose] def csrArcDstList {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] : List ℕ :=
  (csrArcsList G).map fun p => p.2.1

/-- Flow-indicator array `sat[e] ∈ {0, 1}` for a subset `F ⊆ arcSet G`. -/
@[expose] def csrFlowFlagList {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (F : Finset (Fin n × Fin n)) : List ℕ :=
  (csrArcsList G).map fun p => if p ∈ F then 1 else 0

/-- Word-RAM CSR input encoding of a digraph `G` on `Fin n` with terminals `s, t`:
`[n, m, s, t] ++ fwdOff[0..n] ++ revOff[0..n] ++ revArc[0..m-1] ++ arcSrc[0..m-1] ++ arcDst[0..m-1]`
(length `2 * n + 3 * m + 6`). -/
@[expose] def encodeCSRDigraph {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) : List ℕ :=
  [n, (csrArcsList G).length, s.1, t.1] ++
    csrFwdOffList G ++ csrRevOffList G ++ csrRevArcList G ++
    csrArcSrcList G ++ csrArcDstList G

/-- Word-RAM CSR input encoding of a digraph `G` with terminals `s, t` and a precomputed `0/1`
flow (or path-arc indicator) `F`: appends `sat[0..m-1]` to `encodeCSRDigraph G s t`
(length `2 * n + 4 * m + 6`). -/
@[expose] def encodeCSRWithFlow {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (F : Finset (Fin n × Fin n)) : List ℕ :=
  encodeCSRDigraph G s t ++ csrFlowFlagList G F

/-- Base address of `fwdOff[0..n]` in `Memory.State.init` (1-indexed after length word `0`). -/
abbrev csrFwdOffBase : ℕ := 5

/-- Base address of `revOff[0..n]`. -/
abbrev csrRevOffBase (n : ℕ) : ℕ := 6 + n

/-- Base address of `revArc[0..m-1]`. -/
abbrev csrRevArcBase (n : ℕ) : ℕ := 7 + 2 * n

/-- Base address of `arcSrc[0..m-1]`. -/
abbrev csrArcSrcBase (n m : ℕ) : ℕ := 7 + 2 * n + m

/-- Base address of `arcDst[0..m-1]`. -/
abbrev csrArcDstBase (n m : ℕ) : ℕ := 7 + 2 * n + 2 * m

/-- Base address of `sat[0..m-1]` inside `encodeCSRWithFlow`. -/
abbrev csrInputSatBase (n m : ℕ) : ℕ := 7 + 2 * n + 3 * m

/-- Explicit base address of `fwdOff[0..n]` in the standard CSR Word-RAM layout. -/
theorem csrFwdOff_addr : csrFwdOffBase = 5 := rfl

/-- Explicit base addresses of `revOff[0..n]` and `revArc[0..m-1]` in the CSR layout. -/
theorem csrRev_addrs (n : ℕ) :
    csrRevOffBase n = 6 + n ∧ csrRevArcBase n = 7 + 2 * n :=
  ⟨rfl, rfl⟩

/-- Explicit base addresses of `arcSrc`, `arcDst`, and `sat` in the CSR layout. -/
theorem csrArc_addrs (n m : ℕ) :
    csrArcSrcBase n m = 7 + 2 * n + m ∧
    csrArcDstBase n m = 7 + 2 * n + 2 * m ∧
    csrInputSatBase n m = 7 + 2 * n + 3 * m :=
  ⟨rfl, rfl, rfl⟩

/-- Abstract memory predicate asserting that `mem` holds a valid CSR representation of `(G, s, t)`
with `m = (arcSet G).card` arcs at the standard addresses. -/
structure CSRValid {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (mem : ℕ → ℕ) : Prop where
  /-- Header `mem 1 = n`. -/
  h_n : mem 1 = n
  /-- Header `mem 2 = (arcSet G).card`. -/
  h_m : mem 2 = (arcSet G).card
  /-- Header `mem 3 = s.1`. -/
  h_s : mem 3 = s.1
  /-- Header `mem 4 = t.1`. -/
  h_t : mem 4 = t.1
  /-- `fwdOff[0] = 0`. -/
  hfwd_zero : mem csrFwdOffBase = 0
  /-- `fwdOff[n] = m`. -/
  hfwd_end : mem (csrFwdOffBase + n) = (arcSet G).card
  /-- `fwdOff` is monotone on `[0, n]`. -/
  hfwd_mono : ∀ u < n, mem (csrFwdOffBase + u) ≤ mem (csrFwdOffBase + (u + 1))
  /-- `revOff[0] = 0`. -/
  hrev_zero : mem (csrRevOffBase n) = 0
  /-- `revOff[n] = m`. -/
  hrev_end : mem (csrRevOffBase n + n) = (arcSet G).card
  /-- `revOff` is monotone on `[0, n]`. -/
  hrev_mono : ∀ v < n, mem (csrRevOffBase n + v) ≤ mem (csrRevOffBase n + (v + 1))
  /-- Every arc index `e < m` has valid endpoints `< n`. -/
  harc_lt : ∀ e < (arcSet G).card,
    mem (csrArcSrcBase n (arcSet G).card + e) < n ∧
    mem (csrArcDstBase n (arcSet G).card + e) < n
  /-- Every arc index `e < m` maps to an arc in `G`. -/
  harc_adj : ∀ e (he : e < (arcSet G).card),
    G.Adj ⟨mem (csrArcSrcBase n (arcSet G).card + e), (harc_lt e he).1⟩
      ⟨mem (csrArcDstBase n (arcSet G).card + e), (harc_lt e he).2⟩
  /-- Distinct arc indices map to distinct arcs of `G`. -/
  harc_inj : ∀ e₁ e₂, e₁ < (arcSet G).card → e₂ < (arcSet G).card →
    mem (csrArcSrcBase n (arcSet G).card + e₁) = mem (csrArcSrcBase n (arcSet G).card + e₂) →
    mem (csrArcDstBase n (arcSet G).card + e₁) = mem (csrArcDstBase n (arcSet G).card + e₂) →
    e₁ = e₂
  /-- Every arc `(u, v)` of `G` appears at some index `e < m`. -/
  harc_surj : ∀ u v : Fin n, G.Adj u v →
    ∃ e < (arcSet G).card,
      mem (csrArcSrcBase n (arcSet G).card + e) = u.1 ∧
      mem (csrArcDstBase n (arcSet G).card + e) = v.1
  /-- Forward range characterization: `e ∈ [fwdOff[u], fwdOff[u+1]) ↔ arcSrc[e] = u`. -/
  hfwd_range : ∀ (u : Fin n) (e : ℕ), e < (arcSet G).card →
    (mem (csrFwdOffBase + u.1) ≤ e ∧ e < mem (csrFwdOffBase + (u.1 + 1)) ↔
      mem (csrArcSrcBase n (arcSet G).card + e) = u.1)
  /-- Reverse arc indices are valid `< m`. -/
  hrevArc_lt : ∀ j < (arcSet G).card, mem (csrRevArcBase n + j) < (arcSet G).card
  /-- Reverse arc array is injective on `[0, m)`. -/
  hrevArc_inj : ∀ j₁ j₂, j₁ < (arcSet G).card → j₂ < (arcSet G).card →
    mem (csrRevArcBase n + j₁) = mem (csrRevArcBase n + j₂) → j₁ = j₂
  /-- Every arc `e < m` appears in `revArc[revOff[v] .. revOff[v+1])` where `v = arcDst[e]`. -/
  hrev_range : ∀ (v : Fin n) (j : ℕ), j < (arcSet G).card →
    (mem (csrRevOffBase n + v.1) ≤ j ∧ j < mem (csrRevOffBase n + (v.1 + 1)) ↔
      mem (csrArcDstBase n (arcSet G).card + mem (csrRevArcBase n + j)) = v.1)

/-- The arc `Fin n × Fin n` at CSR index `e < (arcSet G).card`. -/
@[expose] def CSRValid.arcAt {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem : ℕ → ℕ} (h : CSRValid G s t mem)
    (e : Fin (arcSet G).card) : Fin n × Fin n :=
  (⟨mem (csrArcSrcBase n (arcSet G).card + e.1), (h.harc_lt e.1 e.2).1⟩,
   ⟨mem (csrArcDstBase n (arcSet G).card + e.1), (h.harc_lt e.1 e.2).2⟩)

/-- Source-vertex coordinate `.val` of `h.arcAt e`. -/
theorem CSRValid.arcAt_fst_val {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem : ℕ → ℕ} (h : CSRValid G s t mem)
    (e : Fin (arcSet G).card) :
    (h.arcAt e).1.1 = mem (csrArcSrcBase n (arcSet G).card + e.1) := rfl

/-- Target-vertex coordinate `.val` of `h.arcAt e`. -/
theorem CSRValid.arcAt_snd_val {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem : ℕ → ℕ} (h : CSRValid G s t mem)
    (e : Fin (arcSet G).card) :
    (h.arcAt e).2.1 = mem (csrArcDstBase n (arcSet G).card + e.1) := rfl

/-- The arc subset `F ⊆ arcSet G` encoded by a `sat[0..m-1]` array at `satBase`
(`e` is in `F` iff `mem (satBase + e) ≠ 0`). -/
def CSRValid.flowSet {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem : ℕ → ℕ} (h : CSRValid G s t mem) (satBase : ℕ) :
    Finset (Fin n × Fin n) :=
  (Finset.univ.filter fun e : Fin (arcSet G).card => mem (satBase + e.1) ≠ 0).image h.arcAt

theorem CSRValid.mem_flowSet_iff {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem : ℕ → ℕ} (h : CSRValid G s t mem) (satBase : ℕ)
    (e : Fin (arcSet G).card) :
    h.arcAt e ∈ h.flowSet satBase ↔ mem (satBase + e.1) ≠ 0 := by
  unfold flowSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e', he', heq⟩
    have hidx : e' = e := Fin.ext (h.harc_inj e'.1 e.1 e'.2 e.2
      (congrArg (fun p => p.1.1) heq) (congrArg (fun p => p.2.1) heq))
    subst hidx
    exact (Finset.mem_filter.mp he').2
  · intro hne
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩

theorem CSRValid.flowSet_subset_arcSet {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem : ℕ → ℕ} (h : CSRValid G s t mem) (satBase : ℕ) :
    h.flowSet satBase ⊆ arcSet G := by
  intro p hp
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hp
  exact mem_arcSet.mpr (h.harc_adj e.1 e.2)

theorem CSRValid.flowSet_congr {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem₁ mem₂ : ℕ → ℕ} (h₁ : CSRValid G s t mem₁) (h₂ : CSRValid G s t mem₂)
    (satBase : ℕ)
    (harc : ∀ e : Fin (arcSet G).card, h₂.arcAt e = h₁.arcAt e)
    (hsat : ∀ e < (arcSet G).card, mem₂ (satBase + e) = mem₁ (satBase + e)) :
    h₂.flowSet satBase = h₁.flowSet satBase := by
  ext p
  simp only [CSRValid.flowSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨e, he, rfl⟩
  · exact ⟨e, by rwa [hsat e.1 e.2] at he, (harc e).symm⟩
  · exact ⟨e, by rwa [hsat e.1 e.2], harc e⟩

theorem CSRValid.flowSet_eq_empty {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem : ℕ → ℕ} (h : CSRValid G s t mem) (satBase : ℕ)
    (h0 : ∀ e < (arcSet G).card, mem (satBase + e) = 0) :
    h.flowSet satBase = ∅ := by
  ext p
  simp only [CSRValid.flowSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_exists, not_and]
  intro e he _
  exact he (h0 e.1 e.2)

/-- `CSRValid` is preserved whenever memory is unchanged on `[1, 7 + 2 * n + 3 * m)`. -/
theorem CSRValid.of_mem_eq {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem₁ mem₂ : ℕ → ℕ} (h : CSRValid G s t mem₁)
    (heq : ∀ a, 1 ≤ a → a < 7 + 2 * n + 3 * (arcSet G).card → mem₂ a = mem₁ a) :
    CSRValid G s t mem₂ := by
  set m := (arcSet G).card
  have h1 : mem₂ 1 = mem₁ 1 := heq 1 (by omega) (by omega)
  have h2 : mem₂ 2 = mem₁ 2 := heq 2 (by omega) (by omega)
  have h3 : mem₂ 3 = mem₁ 3 := heq 3 (by omega) (by omega)
  have h4 : mem₂ 4 = mem₁ 4 := heq 4 (by omega) (by omega)
  have hfo : ∀ u ≤ n, mem₂ (csrFwdOffBase + u) = mem₁ (csrFwdOffBase + u) := fun u hu =>
    heq _ (by unfold csrFwdOffBase; omega) (by unfold csrFwdOffBase; omega)
  have hro : ∀ v ≤ n, mem₂ (csrRevOffBase n + v) = mem₁ (csrRevOffBase n + v) := fun v hv =>
    heq _ (by unfold csrRevOffBase; omega) (by unfold csrRevOffBase; omega)
  have hra : ∀ j < m, mem₂ (csrRevArcBase n + j) = mem₁ (csrRevArcBase n + j) := fun j hj =>
    heq _ (by unfold csrRevArcBase; omega) (by unfold csrRevArcBase; omega)
  have has : ∀ e < m, mem₂ (csrArcSrcBase n m + e) = mem₁ (csrArcSrcBase n m + e) := fun e he =>
    heq _ (by unfold csrArcSrcBase; omega) (by unfold csrArcSrcBase; omega)
  have had : ∀ e < m, mem₂ (csrArcDstBase n m + e) = mem₁ (csrArcDstBase n m + e) := fun e he =>
    heq _ (by unfold csrArcDstBase; omega) (by unfold csrArcDstBase; omega)
  refine
    { h_n := h1.trans h.h_n
      h_m := h2.trans h.h_m
      h_s := h3.trans h.h_s
      h_t := h4.trans h.h_t
      hfwd_zero := (hfo 0 (Nat.zero_le _)).trans h.hfwd_zero
      hfwd_end := (hfo n le_rfl).trans h.hfwd_end
      hfwd_mono := fun u hu => by rw [hfo u hu.le, hfo (u + 1) hu]; exact h.hfwd_mono u hu
      hrev_zero := (hro 0 (Nat.zero_le _)).trans h.hrev_zero
      hrev_end := (hro n le_rfl).trans h.hrev_end
      hrev_mono := fun v hv => by rw [hro v hv.le, hro (v + 1) hv]; exact h.hrev_mono v hv
      harc_lt := fun e he => by rw [has e he, had e he]; exact h.harc_lt e he
      harc_adj := fun e he => by
        have hadj := h.harc_adj e he
        convert hadj using 1 <;> exact Fin.ext (by first | exact has e he | exact had e he)
      harc_inj := fun e₁ e₂ h₁ h₂ hs hd => by
        rw [has e₁ h₁, has e₂ h₂] at hs
        rw [had e₁ h₁, had e₂ h₂] at hd
        exact h.harc_inj e₁ e₂ h₁ h₂ hs hd
      harc_surj := fun u v hadj => by
        obtain ⟨e, he, hs, hd⟩ := h.harc_surj u v hadj
        exact ⟨e, he, (has e he).trans hs, (had e he).trans hd⟩
      hfwd_range := fun u e he => by
        rw [hfo u.1 u.2.le, hfo (u.1 + 1) u.2, has e he]
        exact h.hfwd_range u e he
      hrevArc_lt := fun j hj => by rw [hra j hj]; exact h.hrevArc_lt j hj
      hrevArc_inj := fun j₁ j₂ h₁ h₂ hq => by
        rw [hra j₁ h₁, hra j₂ h₂] at hq
        exact h.hrevArc_inj j₁ j₂ h₁ h₂ hq
      hrev_range := fun v j hj => by
        rw [hro v.1 v.2.le, hro (v.1 + 1) v.2, hra j hj, had _ (h.hrevArc_lt j hj)]
        exact h.hrev_range v j hj }

theorem CSRValid.flowSet_update_sat {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem : ℕ → ℕ} (h : CSRValid G s t mem) {satBase val : ℕ}
    (hsat : 7 + 2 * n + 3 * (arcSet G).card ≤ satBase)
    (e : Fin (arcSet G).card) :
    let mem' := Function.update mem (satBase + e.1) val
    let h' : CSRValid G s t mem' := h.of_mem_eq fun a _ ha => Function.update_of_ne (by omega) _ _
    h'.flowSet satBase =
      if val ≠ 0 then insert (h.arcAt e) (h.flowSet satBase)
      else (h.flowSet satBase).erase (h.arcAt e) := by
  intro mem' h'
  have harc : ∀ idx : Fin (arcSet G).card, h'.arcAt idx = h.arcAt idx := fun idx => by
    apply Prod.ext <;> apply Fin.ext
    · exact Function.update_of_ne (by unfold csrArcSrcBase; omega) _ _
    · exact Function.update_of_ne (by unfold csrArcDstBase; omega) _ _
  ext p
  by_cases hp : p ∈ arcSet G
  · obtain ⟨idx, hidx, hsrc, hdst⟩ := h.harc_surj p.1 p.2 (mem_arcSet.mp hp)
    have hp_eq : p = h.arcAt ⟨idx, hidx⟩ := Prod.ext (Fin.ext hsrc.symm) (Fin.ext hdst.symm)
    rw [hp_eq, ← harc ⟨idx, hidx⟩, h'.mem_flowSet_iff, harc ⟨idx, hidx⟩]
    by_cases hval : val ≠ 0
    · rw [ite_eq_left hval, Finset.mem_insert, h.mem_flowSet_iff]
      by_cases hidx_e : (⟨idx, hidx⟩ : Fin (arcSet G).card) = e
      · subst hidx_e
        simp [mem', hval]
      · have hne_nat : idx ≠ e.1 := fun hq => hidx_e (Fin.ext hq)
        have hne_arc : h.arcAt ⟨idx, hidx⟩ ≠ h.arcAt e := fun hq =>
          hne_nat (h.harc_inj idx e.1 hidx e.2 (congrArg (fun x => x.1.1) hq)
            (congrArg (fun x => x.2.1) hq))
        have hupd : mem' (satBase + idx) = mem (satBase + idx) :=
          Function.update_of_ne (by omega) _ _
        simp [hupd, hne_arc]
    · rw [ite_eq_right hval, Finset.mem_erase, h.mem_flowSet_iff]
      by_cases hidx_e : (⟨idx, hidx⟩ : Fin (arcSet G).card) = e
      · subst hidx_e
        simp [mem', hval]
      · have hne_nat : idx ≠ e.1 := fun hq => hidx_e (Fin.ext hq)
        have hne_arc : h.arcAt ⟨idx, hidx⟩ ≠ h.arcAt e := fun hq =>
          hne_nat (h.harc_inj idx e.1 hidx e.2 (congrArg (fun x => x.1.1) hq)
            (congrArg (fun x => x.2.1) hq))
        have hupd : mem' (satBase + idx) = mem (satBase + idx) :=
          Function.update_of_ne (by omega) _ _
        simp [hupd, hne_arc]
  · have hnot1 : p ∉ h'.flowSet satBase := fun hm => hp (h'.flowSet_subset_arcSet satBase hm)
    have hnot2 : p ∉ h.flowSet satBase := fun hm => hp (h.flowSet_subset_arcSet satBase hm)
    have hne : p ≠ h.arcAt e := fun hq => hp (hq ▸ mem_arcSet.mpr (h.harc_adj e.1 e.2))
    split_ifs <;> simp [hnot1, hnot2, hne]

/-- Every arc `e < m` appears at some unique position `j < m` in `revArc`. -/
theorem CSRValid.hrevArc_surj {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem : ℕ → ℕ} (h : CSRValid G s t mem) (e : ℕ) (he : e < (arcSet G).card) :
    ∃ j < (arcSet G).card, mem (csrRevArcBase n + j) = e := by
  set m := (arcSet G).card
  let f : Fin m → Fin m := fun j => ⟨mem (csrRevArcBase n + j.1), h.hrevArc_lt j.1 j.2⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ hq =>
    Fin.ext (h.hrevArc_inj j₁.1 j₂.1 j₁.2 j₂.2 (congrArg Fin.val hq))
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective hf_inj ⟨e, he⟩
  exact ⟨j.1, j.2, congrArg Fin.val hj⟩

/-- Sum of CSR forward degrees over any subset `S : Finset (Fin n)` is at most `m`. -/
theorem CSRValid.sum_fwdDeg_le {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem : ℕ → ℕ} (h : CSRValid G s t mem) (S : Finset (Fin n)) :
    ∑ u ∈ S, (mem (csrFwdOffBase + (u.1 + 1)) - mem (csrFwdOffBase + u.1)) ≤ (arcSet G).card := by
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u : Fin n =>
    mem (csrFwdOffBase + (u.1 + 1)) - mem (csrFwdOffBase + u.1))
    (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)
  refine hsub.trans ?_
  have htele : ∀ k ≤ n, (∑ i ∈ Finset.range k,
      (mem (csrFwdOffBase + (i + 1)) - mem (csrFwdOffBase + i))) =
      mem (csrFwdOffBase + k) - mem csrFwdOffBase := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ih (by omega)]
      have h1 : mem csrFwdOffBase ≤ mem (csrFwdOffBase + k) := by
        rw [h.hfwd_zero]; exact Nat.zero_le _
      have h2 := h.hfwd_mono k (by omega)
      omega
  have hsum_eq : (∑ u : Fin n, (mem (csrFwdOffBase + (u.1 + 1)) - mem (csrFwdOffBase + u.1))) =
      ∑ i ∈ Finset.range n, (mem (csrFwdOffBase + (i + 1)) - mem (csrFwdOffBase + i)) :=
    Fin.sum_univ_eq_sum_range (fun i => mem (csrFwdOffBase + (i + 1)) - mem (csrFwdOffBase + i)) n
  rw [hsum_eq, htele n le_rfl, h.hfwd_end, h.hfwd_zero, Nat.sub_zero]

/-- Sum of CSR reverse degrees over any subset `S : Finset (Fin n)` is at most `m`. -/
theorem CSRValid.sum_revDeg_le {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem : ℕ → ℕ} (h : CSRValid G s t mem) (S : Finset (Fin n)) :
    ∑ v ∈ S, (mem (csrRevOffBase n + (v.1 + 1)) - mem (csrRevOffBase n + v.1)) ≤
      (arcSet G).card := by
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun v : Fin n =>
    mem (csrRevOffBase n + (v.1 + 1)) - mem (csrRevOffBase n + v.1))
    (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)
  refine hsub.trans ?_
  have htele : ∀ k ≤ n, (∑ i ∈ Finset.range k,
      (mem (csrRevOffBase n + (i + 1)) - mem (csrRevOffBase n + i))) =
      mem (csrRevOffBase n + k) - mem (csrRevOffBase n) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ih (by omega)]
      have h1 : mem (csrRevOffBase n) ≤ mem (csrRevOffBase n + k) := by
        rw [h.hrev_zero]; exact Nat.zero_le _
      have h2 := h.hrev_mono k (by omega)
      omega
  have hsum_eq : (∑ v : Fin n,
      (mem (csrRevOffBase n + (v.1 + 1)) - mem (csrRevOffBase n + v.1))) =
      ∑ i ∈ Finset.range n, (mem (csrRevOffBase n + (i + 1)) - mem (csrRevOffBase n + i)) :=
    Fin.sum_univ_eq_sum_range
      (fun i => mem (csrRevOffBase n + (i + 1)) - mem (csrRevOffBase n + i)) n
  rw [hsum_eq, htele n le_rfl, h.hrev_end, h.hrev_zero, Nat.sub_zero]

/-! #### Exact CSR Encoding Correctness Lemmas -/

private theorem foldl_add_eq_sum {α : Type*} (f : α → ℕ) (l : List α) (acc : ℕ) :
    l.foldl (fun a x => a + f x) acc = acc + (l.map f).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private theorem mem_csrArcsList_iff {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (p : Fin n × Fin n) : p ∈ csrArcsList G ↔ G.Adj p.1 p.2 := by
  simp only [csrArcsList, outNbrs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨u, v, huv, rfl⟩; exact huv
  · intro h; exact ⟨p.1, p.2, h, rfl⟩

private theorem nodup_csrArcsList {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    (csrArcsList G).Nodup := by
  unfold csrArcsList
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => (List.nodup_finRange n).filter _ |>.map (fun a b h => congrArg Prod.snd h), ?_⟩
  refine (List.nodup_finRange n).pairwise_of_forall_ne fun u _ v _ huv => ?_
  intro p hp1 hp2
  simp only [List.mem_map] at hp1 hp2
  obtain ⟨_, _, rfl⟩ := hp1
  obtain ⟨_, _, h2⟩ := hp2
  exact huv (congrArg Prod.fst h2).symm

theorem length_csrArcsList {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    (csrArcsList G).length = (arcSet G).card := by
  have hset : (csrArcsList G).toFinset = arcSet G := by
    ext p; simp [mem_csrArcsList_iff, mem_arcSet]
  rw [← hset, List.toFinset_card_of_nodup (nodup_csrArcsList G)]

private theorem csrFwdOff_zero {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    csrFwdOff G 0 = 0 := by simp [csrFwdOff]

private theorem csrFwdOff_succ {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    {u : ℕ} (hu : u < n) :
    csrFwdOff G (u + 1) = csrFwdOff G u + (outNbrs G ⟨u, hu⟩).length := by
  unfold csrFwdOff
  rw [foldl_add_eq_sum, foldl_add_eq_sum]
  have htake : (List.finRange n).take (u + 1) = (List.finRange n).take u ++ [⟨u, hu⟩] := by
    rw [List.take_add_one]
    simp [hu]
  rw [htake, List.map_append, List.sum_append]
  simp

private theorem csrFwdOff_end {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    csrFwdOff G n = (csrArcsList G).length := by
  unfold csrFwdOff csrArcsList
  rw [foldl_add_eq_sum, List.take_of_length_le (by simp), Nat.zero_add, List.length_flatMap]
  congr 1
  simp

private theorem finRange_split {n : ℕ} (u : Fin n) :
    List.finRange n = (List.finRange n).take u.1 ++ [u] ++ (List.finRange n).drop (u.1 + 1) := by
  have h1 : (List.finRange n).take u.1 ++ (List.finRange n).drop u.1 = List.finRange n :=
    List.take_append_drop u.1 (List.finRange n)
  have h2 : (List.finRange n).drop u.1 = u :: (List.finRange n).drop (u.1 + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [u.2])]; simp
  rw [h2] at h1
  simpa [List.append_assoc] using h1.symm

private theorem csrFwdOff_getElem_fst {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) (e : ℕ) (he : e < (csrArcsList G).length) :
    (csrFwdOff G u.1 ≤ e ∧ e < csrFwdOff G (u.1 + 1)) ↔
      ((csrArcsList G)[e]'he).1 = u := by
  let L1 := ((List.finRange n).take u.1).flatMap fun x => (outNbrs G x).map (x, ·)
  let L2 := (outNbrs G u).map (u, ·)
  let L3 := ((List.finRange n).drop (u.1 + 1)).flatMap fun x => (outNbrs G x).map (x, ·)
  have hdecomp : csrArcsList G = L1 ++ L2 ++ L3 := by
    unfold csrArcsList
    conv_lhs => rw [finRange_split u]
    simp [L1, L2, L3, List.flatMap_append]
  have hlen1 : L1.length = csrFwdOff G u.1 := by
    simp only [L1, List.length_flatMap, csrFwdOff, foldl_add_eq_sum, Nat.zero_add]
    congr 1; simp
  have hlen2 : L2.length = (outNbrs G u).length := List.length_map _
  have hsucc : csrFwdOff G (u.1 + 1) = csrFwdOff G u.1 + (outNbrs G u).length := by
    simpa using csrFwdOff_succ G u.2
  have htot : (csrArcsList G).length = L1.length + L2.length + L3.length := by
    rw [hdecomp, List.length_append, List.length_append]
  have hget_decomp : ∀ (he' : e < (L1 ++ L2 ++ L3).length),
      (csrArcsList G)[e]'he = (L1 ++ L2 ++ L3)[e]'he' := fun _ => by simp [hdecomp]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hget : (csrArcsList G)[e]'he = L2[e - L1.length]'(by omega) := by
      rw [hget_decomp (by rw [← hdecomp]; exact he),
        List.getElem_append_left (by rw [List.length_append]; omega),
        List.getElem_append_right (by omega)]
    rw [hget]
    simp [L2]
  · intro heq
    by_contra hnot
    rcases (by omega : e < L1.length ∨ L1.length + L2.length ≤ e) with hlt | hge
    · have hmem : (csrArcsList G)[e]'he ∈ L1 := by
        have h1 : (csrArcsList G)[e]'he = L1[e]'hlt := by
          rw [hget_decomp (by rw [← hdecomp]; exact he),
            List.getElem_append_left (by rw [List.length_append]; omega),
            List.getElem_append_left hlt]
        rw [h1]; exact List.getElem_mem _
      simp only [L1, List.mem_flatMap, List.mem_map] at hmem
      obtain ⟨x, hx, _, _, hp⟩ := hmem
      have hxu : x = u := (congrArg Prod.fst hp).trans heq
      subst hxu
      obtain ⟨k, hk, hgetk⟩ := List.getElem_of_mem hx
      rw [List.length_take, List.length_finRange] at hk
      rw [List.getElem_take, List.getElem_finRange] at hgetk
      have := congrArg Fin.val hgetk; dsimp at this; omega
    · have hmem : (csrArcsList G)[e]'he ∈ L3 := by
        have h1 : (csrArcsList G)[e]'he = L3[e - (L1.length + L2.length)]'(by omega) := by
          rw [hget_decomp (by rw [← hdecomp]; exact he),
            List.getElem_append_right (by rw [List.length_append]; omega)]
          congr 1; rw [List.length_append]
        rw [h1]; exact List.getElem_mem _
      simp only [L3, List.mem_flatMap, List.mem_map] at hmem
      obtain ⟨x, hx, _, _, hp⟩ := hmem
      have hxu : x = u := (congrArg Prod.fst hp).trans heq
      subst hxu
      obtain ⟨k, hk, hgetk⟩ := List.getElem_of_mem hx
      rw [List.length_drop, List.length_finRange] at hk
      rw [List.getElem_drop, List.getElem_finRange] at hgetk
      have := congrArg Fin.val hgetk; dsimp at this; omega

private theorem mem_inArcIdxs_iff {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (e : ℕ) :
    e ∈ inArcIdxs G v ↔ ∃ he : e < (csrArcsList G).length, ((csrArcsList G)[e]'he).2 = v := by
  unfold inArcIdxs
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨he, hm⟩
    rw [List.getElem?_eq_getElem he] at hm
    exact ⟨he, of_decide_eq_true hm⟩
  · rintro ⟨he, hv⟩
    refine ⟨he, ?_⟩
    rw [List.getElem?_eq_getElem he]
    exact decide_eq_true hv

private theorem nodup_csrRevArcList {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    (csrRevArcList G).Nodup := by
  unfold csrRevArcList
  rw [List.nodup_flatMap]
  refine ⟨fun v _ => (List.nodup_range).filter _, ?_⟩
  refine (List.nodup_finRange n).pairwise_of_forall_ne fun v₁ _ v₂ _ hne => ?_
  intro e he1 he2
  obtain ⟨_, hv1⟩ := (mem_inArcIdxs_iff G v₁ e).mp he1
  obtain ⟨_, hv2⟩ := (mem_inArcIdxs_iff G v₂ e).mp he2
  exact hne (hv1.symm.trans hv2)

private theorem length_csrRevArcList {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    (csrRevArcList G).length = (csrArcsList G).length := by
  have hset : (csrRevArcList G).toFinset = (List.range (csrArcsList G).length).toFinset := by
    ext e
    simp only [csrRevArcList, List.mem_toFinset, List.mem_flatMap, List.mem_finRange, true_and,
      mem_inArcIdxs_iff, List.mem_range]
    constructor
    · rintro ⟨_, he, _⟩; exact he
    · intro he; exact ⟨((csrArcsList G)[e]'he).2, he, rfl⟩
  rw [← List.toFinset_card_of_nodup (nodup_csrRevArcList G), hset,
    List.toFinset_card_of_nodup List.nodup_range, List.length_range]

private theorem csrRevOff_zero {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    csrRevOff G 0 = 0 := by simp [csrRevOff]

private theorem csrRevOff_succ {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    {v : ℕ} (hv : v < n) :
    csrRevOff G (v + 1) = csrRevOff G v + (inArcIdxs G ⟨v, hv⟩).length := by
  unfold csrRevOff
  rw [foldl_add_eq_sum, foldl_add_eq_sum]
  have htake : (List.finRange n).take (v + 1) = (List.finRange n).take v ++ [⟨v, hv⟩] := by
    rw [List.take_add_one]; simp [hv]
  rw [htake, List.map_append, List.sum_append]; simp

private theorem csrRevOff_end {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    csrRevOff G n = (csrArcsList G).length := by
  rw [← length_csrRevArcList G]
  unfold csrRevOff csrRevArcList
  rw [foldl_add_eq_sum, List.take_of_length_le (by simp), Nat.zero_add, List.length_flatMap]

private theorem csrRevOff_getElem_snd {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (j : ℕ) (hj : j < (csrRevArcList G).length) :
    (csrRevOff G v.1 ≤ j ∧ j < csrRevOff G (v.1 + 1)) ↔
      ∃ he : (csrRevArcList G)[j]'hj < (csrArcsList G).length,
        ((csrArcsList G)[(csrRevArcList G)[j]'hj]'he).2 = v := by
  let L1 := ((List.finRange n).take v.1).flatMap (inArcIdxs G)
  let L2 := inArcIdxs G v
  let L3 := ((List.finRange n).drop (v.1 + 1)).flatMap (inArcIdxs G)
  have hdecomp : csrRevArcList G = L1 ++ L2 ++ L3 := by
    unfold csrRevArcList
    conv_lhs => rw [finRange_split v]
    simp [L1, L2, L3, List.flatMap_append]
  have hlen1 : L1.length = csrRevOff G v.1 := by
    simp only [L1, List.length_flatMap, csrRevOff, foldl_add_eq_sum, Nat.zero_add]
  have hsucc : csrRevOff G (v.1 + 1) = csrRevOff G v.1 + L2.length := by
    simpa [L2] using csrRevOff_succ G v.2
  have htot : (csrRevArcList G).length = L1.length + L2.length + L3.length := by
    rw [hdecomp, List.length_append, List.length_append]
  have hget_decomp : ∀ (hj' : j < (L1 ++ L2 ++ L3).length),
      (csrRevArcList G)[j]'hj = (L1 ++ L2 ++ L3)[j]'hj' := fun _ => by simp [hdecomp]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hmem : (csrRevArcList G)[j]'hj ∈ L2 := by
      have h1 : (csrRevArcList G)[j]'hj = L2[j - L1.length]'(by omega) := by
        rw [hget_decomp (by rw [← hdecomp]; exact hj),
          List.getElem_append_left (by rw [List.length_append]; omega),
          List.getElem_append_right (by omega)]
      rw [h1]; exact List.getElem_mem _
    exact (mem_inArcIdxs_iff G v _).mp hmem
  · rintro ⟨_, hv⟩
    by_contra hnot
    rcases (by omega : j < L1.length ∨ L1.length + L2.length ≤ j) with hlt | hge
    · have hmem : (csrRevArcList G)[j]'hj ∈ L1 := by
        have h1 : (csrRevArcList G)[j]'hj = L1[j]'hlt := by
          rw [hget_decomp (by rw [← hdecomp]; exact hj),
            List.getElem_append_left (by rw [List.length_append]; omega),
            List.getElem_append_left hlt]
        rw [h1]; exact List.getElem_mem _
      simp only [L1, List.mem_flatMap] at hmem
      obtain ⟨x, hx, hxe⟩ := hmem
      obtain ⟨_, hxv⟩ := (mem_inArcIdxs_iff G x _).mp hxe
      have hEq : x = v := hxv.symm.trans hv
      subst hEq
      obtain ⟨k, hk, hgetk⟩ := List.getElem_of_mem hx
      rw [List.length_take, List.length_finRange] at hk
      rw [List.getElem_take, List.getElem_finRange] at hgetk
      have := congrArg Fin.val hgetk; dsimp at this; omega
    · have hmem : (csrRevArcList G)[j]'hj ∈ L3 := by
        have h1 : (csrRevArcList G)[j]'hj = L3[j - (L1.length + L2.length)]'(by omega) := by
          rw [hget_decomp (by rw [← hdecomp]; exact hj),
            List.getElem_append_right (by rw [List.length_append]; omega)]
          congr 1; rw [List.length_append]
        rw [h1]; exact List.getElem_mem _
      simp only [L3, List.mem_flatMap] at hmem
      obtain ⟨x, hx, hxe⟩ := hmem
      obtain ⟨_, hxv⟩ := (mem_inArcIdxs_iff G x _).mp hxe
      have hEq : x = v := hxv.symm.trans hv
      subst hEq
      obtain ⟨k, hk, hgetk⟩ := List.getElem_of_mem hx
      rw [List.length_drop, List.length_finRange] at hk
      rw [List.getElem_drop, List.getElem_finRange] at hgetk
      have := congrArg Fin.val hgetk; dsimp at this; omega

/-- Length of `encodeCSRDigraph G s t`. -/
theorem length_encodeCSRDigraph {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) :
    (encodeCSRDigraph G s t).length = 2 * n + 3 * (arcSet G).card + 6 := by
  simp only [encodeCSRDigraph, csrFwdOffList, csrRevOffList, csrArcSrcList, csrArcDstList,
    List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range,
    length_csrRevArcList, length_csrArcsList]
  omega

/-- Length of `encodeCSRWithFlow G s t F`. -/
theorem length_encodeCSRWithFlow {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (F : Finset (Fin n × Fin n)) :
    (encodeCSRWithFlow G s t F).length = 2 * n + 4 * (arcSet G).card + 6 := by
  simp only [encodeCSRWithFlow, csrFlowFlagList, List.length_append, List.length_map,
    length_encodeCSRDigraph, length_csrArcsList]
  omega

/-- Every word in `encodeCSRDigraph G s t` is at most `2 * n + 3 * m + 6`. -/
theorem inputFits_encodeCSRDigraph {n w : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (hw : Fits w (2 * n + 3 * (arcSet G).card + 6)) :
    InputFits w (encodeCSRDigraph G s t) := by
  refine ⟨by rw [length_encodeCSRDigraph]; exact hw, ?_⟩
  intro x hx
  simp only [encodeCSRDigraph, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (((((h0 | hx) | hx) | hx) | hx) | hx)
  · rcases h0 with rfl | rfl | rfl | rfl
    · exact hw.of_le (by omega)
    · rw [length_csrArcsList]; exact hw.of_le (by omega)
    · exact hw.of_le (by have := s.2; omega)
    · exact hw.of_le (by have := t.2; omega)
  · simp only [csrFwdOffList, List.mem_map, List.mem_range] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    have hle : csrFwdOff G u ≤ (arcSet G).card := by
      rw [← length_csrArcsList, ← csrFwdOff_end]
      have hmono : ∀ a b, a ≤ b → b ≤ n → csrFwdOff G a ≤ csrFwdOff G b := by
        intro a b hab hb
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction d with
        | zero => exact le_rfl
        | succ d ih =>
          have h1 := ih (by omega) (by omega)
          have h2 := csrFwdOff_succ G (u := a + d) (by omega)
          rw [← Nat.add_assoc]; omega
      exact hmono u n (by omega) le_rfl
    exact hw.of_le (by omega)
  · simp only [csrRevOffList, List.mem_map, List.mem_range] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    have hle : csrRevOff G v ≤ (arcSet G).card := by
      rw [← length_csrArcsList, ← csrRevOff_end]
      have hmono : ∀ a b, a ≤ b → b ≤ n → csrRevOff G a ≤ csrRevOff G b := by
        intro a b hab hb
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction d with
        | zero => exact le_rfl
        | succ d ih =>
          have h1 := ih (by omega) (by omega)
          have h2 := csrRevOff_succ G (v := a + d) (by omega)
          rw [← Nat.add_assoc]; omega
      exact hmono v n (by omega) le_rfl
    exact hw.of_le (by omega)
  · simp only [csrRevArcList, List.mem_flatMap, List.mem_finRange, true_and,
      mem_inArcIdxs_iff] at hx
    obtain ⟨_, he, _⟩ := hx
    rw [length_csrArcsList] at he
    exact hw.of_le (by omega)
  · simp only [csrArcSrcList, List.mem_map] at hx
    obtain ⟨p, _, rfl⟩ := hx
    exact hw.of_le (by have := p.1.2; omega)
  · simp only [csrArcDstList, List.mem_map] at hx
    obtain ⟨p, _, rfl⟩ := hx
    exact hw.of_le (by have := p.2.2; omega)

/-- Every word in `encodeCSRWithFlow G s t F` fits whenever `2 * n + 4 * m + 6` fits. -/
theorem inputFits_encodeCSRWithFlow {n w : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (F : Finset (Fin n × Fin n))
    (hw : Fits w (2 * n + 4 * (arcSet G).card + 6)) :
    InputFits w (encodeCSRWithFlow G s t F) := by
  refine ⟨by rw [length_encodeCSRWithFlow]; exact hw, ?_⟩
  intro x hx
  simp only [encodeCSRWithFlow, List.mem_append] at hx
  rcases hx with hx | hx
  · exact (inputFits_encodeCSRDigraph G s t (hw.of_le (by omega))).2 x hx
  · simp only [csrFlowFlagList, List.mem_map] at hx
    obtain ⟨_, _, rfl⟩ := hx
    split_ifs <;> exact hw.of_le (by omega)

/-- Lookup in `Memory.State.init l` at `i + 1` agrees with `l[i]` for `i < l.length`. -/
private theorem init_mem_eq_getElem {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    (Memory.State.init l).mem (i + 1) = l[i]'hi := by
  change (if i + 1 = 0 then l.length else l.getD (i + 1 - 1) 0) = l[i]'hi
  simp [hi]

/-- Memory above `l.length` is identically `0` in `Memory.State.init l`. -/
theorem init_mem_eq_zero_of_ge {l : List ℕ} {a : ℕ} (ha : l.length + 1 ≤ a) :
    (Memory.State.init l).mem a = 0 := by
  change (if a = 0 then l.length else l.getD (a - 1) 0) = 0
  have hne : a ≠ 0 := by omega
  simp only [hne, ↓reduceIte, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_none (by omega)]
  rfl

private theorem encodeCSRDigraph_getElem_lookup {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) :
    let L := encodeCSRDigraph G s t
    let m := (arcSet G).card
    L[0]'(by rw [length_encodeCSRDigraph]; omega) = n ∧
    L[1]'(by rw [length_encodeCSRDigraph]; omega) = m ∧
    L[2]'(by rw [length_encodeCSRDigraph]; omega) = s.1 ∧
    L[3]'(by rw [length_encodeCSRDigraph]; omega) = t.1 ∧
    (∀ u (hu : u ≤ n), L[4 + u]'(by rw [length_encodeCSRDigraph]; omega) = csrFwdOff G u) ∧
    (∀ v (hv : v ≤ n), L[5 + n + v]'(by rw [length_encodeCSRDigraph]; omega) = csrRevOff G v) ∧
    (∀ j (hj : j < m),
      L[6 + 2 * n + j]'(by rw [length_encodeCSRDigraph]; omega) =
        (csrRevArcList G)[j]'(by rw [length_csrRevArcList, length_csrArcsList]; exact hj)) ∧
    (∀ e (he : e < m),
      L[6 + 2 * n + m + e]'(by rw [length_encodeCSRDigraph]; omega) =
        ((csrArcsList G)[e]'(by rw [length_csrArcsList]; exact he)).1.1) ∧
    (∀ e (he : e < m),
      L[6 + 2 * n + 2 * m + e]'(by rw [length_encodeCSRDigraph]; omega) =
        ((csrArcsList G)[e]'(by rw [length_csrArcsList]; exact he)).2.1) := by
  set m := (arcSet G).card
  have hm : (csrArcsList G).length = m := length_csrArcsList G
  have hmr : (csrRevArcList G).length = m := (length_csrRevArcList G).trans hm
  have hlf : (csrFwdOffList G).length = n + 1 := by simp [csrFwdOffList]
  have hlr : (csrRevOffList G).length = n + 1 := by simp [csrRevOffList]
  have hls : (csrArcSrcList G).length = m := by simp [csrArcSrcList, hm]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [encodeCSRDigraph]
  · simp [encodeCSRDigraph, hm, m]
  · simp [encodeCSRDigraph]
  · simp [encodeCSRDigraph]
  · intro u hu
    simp only [encodeCSRDigraph]
    rw [List.getElem_append_left (by simp [hlf, hlr, hmr, hls]; omega),
      List.getElem_append_left (by simp [hlf, hlr, hmr]; omega),
      List.getElem_append_left (by simp [hlf, hlr]; omega),
      List.getElem_append_left (by simp [hlf]; omega),
      List.getElem_append_right (by simp)]
    simp [csrFwdOffList, show 4 + u - 4 = u by omega]
  · intro v hv
    simp only [encodeCSRDigraph]
    rw [List.getElem_append_left (by simp [hlf, hlr, hmr, hls]; omega),
      List.getElem_append_left (by simp [hlf, hlr, hmr]; omega),
      List.getElem_append_left (by simp [hlf, hlr]; omega),
      List.getElem_append_right (by simp [hlf]; omega)]
    simp only [csrRevOffList, List.getElem_map, List.getElem_range]
    congr 1; simp [hlf]; omega
  · intro j hj
    simp only [encodeCSRDigraph]
    rw [List.getElem_append_left (by simp [hlf, hlr, hmr, hls]; omega),
      List.getElem_append_left (by simp [hlf, hlr, hmr]; omega),
      List.getElem_append_right (by simp [hlf, hlr]; omega)]
    congr 1; simp [hlf, hlr]; omega
  · intro e he
    simp only [encodeCSRDigraph]
    rw [List.getElem_append_left (by simp [hlf, hlr, hmr, hls]; omega),
      List.getElem_append_right (by simp [hlf, hlr, hmr]; omega)]
    simp only [csrArcSrcList, List.getElem_map]
    have hidx : 6 + 2 * n + m + e -
        (([n, (csrArcsList G).length, s.1, t.1] ++ csrFwdOffList G ++ csrRevOffList G) ++
          csrRevArcList G).length = e := by
      simp [hlf, hlr, hmr]; omega
    have hp : (csrArcsList G)[6 + 2 * n + m + e -
        (([n, (csrArcsList G).length, s.1, t.1] ++ csrFwdOffList G ++ csrRevOffList G) ++
          csrRevArcList G).length]'(by simp [hlf, hlr, hmr, hm]; omega) =
        (csrArcsList G)[e]'(by omega) := by
      have hq := congrArg (fun k => (csrArcsList G)[k]?) hidx
      rw [List.getElem?_eq_getElem (by simp [hlf, hlr, hmr, hm]; omega),
        List.getElem?_eq_getElem (by omega), Option.some.injEq] at hq
      exact hq
    exact congrArg (fun p : Fin n × Fin n => p.1.1) hp
  · intro e he
    simp only [encodeCSRDigraph]
    rw [List.getElem_append_right (by simp [hlf, hlr, hmr, hls]; omega)]
    simp only [csrArcDstList, List.getElem_map]
    have hidx : 6 + 2 * n + 2 * m + e -
        ((([n, (csrArcsList G).length, s.1, t.1] ++ csrFwdOffList G ++ csrRevOffList G) ++
          csrRevArcList G) ++ csrArcSrcList G).length = e := by
      simp [hlf, hlr, hmr, hls]; omega
    have hp : (csrArcsList G)[6 + 2 * n + 2 * m + e -
        ((([n, (csrArcsList G).length, s.1, t.1] ++ csrFwdOffList G ++ csrRevOffList G) ++
          csrRevArcList G) ++ csrArcSrcList G).length]'(by simp [hlf, hlr, hmr, hls, hm]; omega) =
        (csrArcsList G)[e]'(by omega) := by
      have hq := congrArg (fun k => (csrArcsList G)[k]?) hidx
      rw [List.getElem?_eq_getElem (by simp [hlf, hlr, hmr, hls, hm]; omega),
        List.getElem?_eq_getElem (by omega), Option.some.injEq] at hq
      exact hq
    exact congrArg (fun p : Fin n × Fin n => p.2.1) hp

/-- `Memory.State.init (encodeCSRDigraph G s t)` satisfies `CSRValid G s t`. -/
theorem csrValid_init_encodeCSRDigraph {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) :
    CSRValid G s t (Memory.State.init (encodeCSRDigraph G s t)).mem := by
  set L := encodeCSRDigraph G s t
  set m := (arcSet G).card
  have hm : (csrArcsList G).length = m := length_csrArcsList G
  have hmr : (csrRevArcList G).length = m := (length_csrRevArcList G).trans hm
  obtain ⟨h0, h1, h2, h3, hfo, hro, hra, has, had⟩ := encodeCSRDigraph_getElem_lookup G s t
  have hm1 : (Memory.State.init L).mem 1 = n := (init_mem_eq_getElem (i := 0) (by
    rw [length_encodeCSRDigraph]; omega)).trans h0
  have hm2 : (Memory.State.init L).mem 2 = m := (init_mem_eq_getElem (i := 1) (by
    rw [length_encodeCSRDigraph]; omega)).trans h1
  have hm3 : (Memory.State.init L).mem 3 = s.1 := (init_mem_eq_getElem (i := 2) (by
    rw [length_encodeCSRDigraph]; omega)).trans h2
  have hm4 : (Memory.State.init L).mem 4 = t.1 := (init_mem_eq_getElem (i := 3) (by
    rw [length_encodeCSRDigraph]; omega)).trans h3
  have hmfo : ∀ u ≤ n, (Memory.State.init L).mem (csrFwdOffBase + u) = csrFwdOff G u :=
    fun u hu => by
      have hidx : csrFwdOffBase + u = (4 + u) + 1 := by unfold csrFwdOffBase; omega
      rw [hidx, init_mem_eq_getElem (by rw [length_encodeCSRDigraph]; omega)]
      exact hfo u hu
  have hmro : ∀ v ≤ n, (Memory.State.init L).mem (csrRevOffBase n + v) = csrRevOff G v :=
    fun v hv => by
      have hidx : csrRevOffBase n + v = (5 + n + v) + 1 := by unfold csrRevOffBase; omega
      rw [hidx, init_mem_eq_getElem (by rw [length_encodeCSRDigraph]; omega)]
      exact hro v hv
  have hmra : ∀ j (hj : j < m), (Memory.State.init L).mem (csrRevArcBase n + j) =
      (csrRevArcList G)[j]'(by omega) := fun j hj => by
    have hidx : csrRevArcBase n + j = (6 + 2 * n + j) + 1 := by unfold csrRevArcBase; omega
    rw [hidx, init_mem_eq_getElem (by rw [length_encodeCSRDigraph]; omega)]
    exact hra j hj
  have hmas : ∀ e (he : e < m), (Memory.State.init L).mem (csrArcSrcBase n m + e) =
      ((csrArcsList G)[e]'(by omega)).1.1 := fun e he => by
    have hidx : csrArcSrcBase n m + e = (6 + 2 * n + m + e) + 1 := by unfold csrArcSrcBase; omega
    rw [hidx, init_mem_eq_getElem (by rw [length_encodeCSRDigraph]; omega)]
    exact has e he
  have hmad : ∀ e (he : e < m), (Memory.State.init L).mem (csrArcDstBase n m + e) =
      ((csrArcsList G)[e]'(by omega)).2.1 := fun e he => by
    have hidx : csrArcDstBase n m + e = (6 + 2 * n + 2 * m + e) + 1 := by
      unfold csrArcDstBase; omega
    rw [hidx, init_mem_eq_getElem (by rw [length_encodeCSRDigraph]; omega)]
    exact had e he
  refine
    { h_n := hm1
      h_m := hm2
      h_s := hm3
      h_t := hm4
      hfwd_zero := (hmfo 0 (Nat.zero_le _)).trans (csrFwdOff_zero G)
      hfwd_end := (hmfo n le_rfl).trans ((csrFwdOff_end G).trans hm)
      hfwd_mono := fun u hu => by
        rw [hmfo u hu.le, hmfo (u + 1) hu, csrFwdOff_succ G hu]; omega
      hrev_zero := (hmro 0 (Nat.zero_le _)).trans (csrRevOff_zero G)
      hrev_end := (hmro n le_rfl).trans ((csrRevOff_end G).trans hm)
      hrev_mono := fun v hv => by
        rw [hmro v hv.le, hmro (v + 1) hv, csrRevOff_succ G hv]; omega
      harc_lt := fun e he => by
        rw [hmas e he, hmad e he]
        exact ⟨((csrArcsList G)[e]'(by omega)).1.2, ((csrArcsList G)[e]'(by omega)).2.2⟩
      harc_adj := fun e he => by
        have hmem : (csrArcsList G)[e]'(by omega) ∈ csrArcsList G := List.getElem_mem _
        have hadj := (mem_csrArcsList_iff G _).mp hmem
        convert hadj using 1 <;> exact Fin.ext (by first | exact hmas e he | exact hmad e he)
      harc_inj := fun e₁ e₂ h₁ h₂ hs hd => by
        rw [hmas e₁ h₁, hmas e₂ h₂] at hs
        rw [hmad e₁ h₁, hmad e₂ h₂] at hd
        have hp : (csrArcsList G)[e₁]'(by omega) = (csrArcsList G)[e₂]'(by omega) :=
          Prod.ext (Fin.ext hs) (Fin.ext hd)
        exact (List.Nodup.getElem_inj_iff (nodup_csrArcsList G)).mp hp
      harc_surj := fun u v hadj => by
        have hmem : (u, v) ∈ csrArcsList G := (mem_csrArcsList_iff G (u, v)).mpr hadj
        obtain ⟨e, he, hget⟩ := List.getElem_of_mem hmem
        have hem : e < m := by omega
        refine ⟨e, hem, ?_, ?_⟩
        · rw [hmas e hem, hget]
        · rw [hmad e hem, hget]
      hfwd_range := fun u e he => by
        rw [hmfo u.1 u.2.le, hmfo (u.1 + 1) u.2, hmas e he,
          csrFwdOff_getElem_fst G u e (by omega)]
        exact ⟨fun h => congrArg Fin.val h, Fin.ext⟩
      hrevArc_lt := fun j hj => by
        rw [hmra j hj]
        set x := (csrRevArcList G)[j]'(by omega)
        have hmem : x ∈ csrRevArcList G := List.getElem_mem _
        simp only [csrRevArcList, List.mem_flatMap, List.mem_finRange, true_and,
          mem_inArcIdxs_iff] at hmem
        obtain ⟨_, he, _⟩ := hmem
        omega
      hrevArc_inj := fun j₁ j₂ h₁ h₂ hq => by
        rw [hmra j₁ h₁, hmra j₂ h₂] at hq
        exact (List.Nodup.getElem_inj_iff (nodup_csrRevArcList G)).mp hq
      hrev_range := fun v j hj => by
        rw [hmro v.1 v.2.le, hmro (v.1 + 1) v.2, hmra j hj]
        have hlt : (csrRevArcList G)[j]'(by omega) < m := by
          set x := (csrRevArcList G)[j]'(by omega)
          have hmem : x ∈ csrRevArcList G := List.getElem_mem _
          simp only [csrRevArcList, List.mem_flatMap, List.mem_finRange, true_and,
            mem_inArcIdxs_iff] at hmem
          obtain ⟨_, he, _⟩ := hmem
          omega
        rw [hmad _ hlt, csrRevOff_getElem_snd G v j (by omega)]
        exact ⟨fun ⟨_, h⟩ => congrArg Fin.val h, fun h => ⟨by omega, Fin.ext h⟩⟩ }

/-- `Memory.State.init (encodeCSRWithFlow G s t F)` satisfies `CSRValid G s t` and encodes `F` at
`csrInputSatBase n (arcSet G).card` (whenever `F ⊆ arcSet G`). -/
theorem csrValid_init_encodeCSRWithFlow {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) {F : Finset (Fin n × Fin n)} (hF_sub : F ⊆ arcSet G) :
    ∃ h : CSRValid G s t (Memory.State.init (encodeCSRWithFlow G s t F)).mem,
      h.flowSet (csrInputSatBase n (arcSet G).card) = F ∧
      ∀ e < (arcSet G).card,
        (Memory.State.init (encodeCSRWithFlow G s t F)).mem
          (csrInputSatBase n (arcSet G).card + e) ≤ 1 := by
  set L0 := encodeCSRDigraph G s t
  set L := encodeCSRWithFlow G s t F
  set m := (arcSet G).card
  have hlen0 : L0.length = 2 * n + 3 * m + 6 := length_encodeCSRDigraph G s t
  have hm : (csrArcsList G).length = m := length_csrArcsList G
  have hprefix : ∀ a, 1 ≤ a → a < 7 + 2 * n + 3 * m →
      (Memory.State.init L).mem a = (Memory.State.init L0).mem a := by
    intro a ha1 ha2
    have hidx : a = (a - 1) + 1 := by omega
    rw [hidx, init_mem_eq_getElem (by rw [length_encodeCSRWithFlow]; omega),
      init_mem_eq_getElem (by rw [length_encodeCSRDigraph]; omega)]
    exact List.getElem_append_left (by rw [hlen0]; omega)
  have hcsr : CSRValid G s t (Memory.State.init L).mem :=
    (csrValid_init_encodeCSRDigraph G s t).of_mem_eq hprefix
  have hsat : ∀ e (he : e < m),
      (Memory.State.init L).mem (csrInputSatBase n m + e) =
        if (csrArcsList G)[e]'(by omega) ∈ F then 1 else 0 := by
    intro e he
    have hidx : csrInputSatBase n m + e = (L0.length + e) + 1 := by
      unfold csrInputSatBase; omega
    rw [hidx, init_mem_eq_getElem (by rw [length_encodeCSRWithFlow]; omega)]
    change (L0 ++ csrFlowFlagList G F)[L0.length + e]'(by
      rw [List.length_append, csrFlowFlagList, List.length_map, hm]; omega) = _
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [csrFlowFlagList, List.getElem_map, Nat.add_sub_cancel_left]
  have harc : ∀ e : Fin m, hcsr.arcAt e = (csrArcsList G)[e.1]'(by omega) := by
    intro e
    obtain ⟨_, _, _, _, _, _, _, has, had⟩ := encodeCSRDigraph_getElem_lookup G s t
    have hsrc : (Memory.State.init L).mem (csrArcSrcBase n m + e.1) =
        ((csrArcsList G)[e.1]'(by omega)).1.1 := by
      rw [hprefix _ (by unfold csrArcSrcBase; omega) (by unfold csrArcSrcBase; omega)]
      have hidx : csrArcSrcBase n m + e.1 = (6 + 2 * n + m + e.1) + 1 := by
        unfold csrArcSrcBase; omega
      rw [hidx, init_mem_eq_getElem (by rw [length_encodeCSRDigraph]; omega)]
      exact has e.1 e.2
    have hdst : (Memory.State.init L).mem (csrArcDstBase n m + e.1) =
        ((csrArcsList G)[e.1]'(by omega)).2.1 := by
      rw [hprefix _ (by unfold csrArcDstBase; omega) (by unfold csrArcDstBase; omega)]
      have hidx : csrArcDstBase n m + e.1 = (6 + 2 * n + 2 * m + e.1) + 1 := by
        unfold csrArcDstBase; omega
      rw [hidx, init_mem_eq_getElem (by rw [length_encodeCSRDigraph]; omega)]
      exact had e.1 e.2
    exact Prod.ext (Fin.ext hsrc) (Fin.ext hdst)
  refine ⟨hcsr, ?_, fun e he => by rw [hsat e he]; split_ifs <;> omega⟩
  ext p
  constructor
  · intro hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    have hne := (Finset.mem_filter.mp he).2
    rw [hsat e.1 e.2] at hne
    rw [harc e]
    by_contra hnot; simp [hnot] at hne
  · intro hp
    have hadj : G.Adj p.1 p.2 := mem_arcSet.mp (hF_sub hp)
    have hmem : p ∈ csrArcsList G := (mem_csrArcsList_iff G p).mpr hadj
    obtain ⟨e, he, hget⟩ := List.getElem_of_mem hmem
    have he' : e < m := hm ▸ he
    have hp_eq : p = hcsr.arcAt ⟨e, he'⟩ := by rw [harc ⟨e, he'⟩, hget]
    rw [hp_eq, hcsr.mem_flowSet_iff, hsat e he', hget]
    simp [hp]

end CSREncoding

end Papers.arxiv_2303_07290
