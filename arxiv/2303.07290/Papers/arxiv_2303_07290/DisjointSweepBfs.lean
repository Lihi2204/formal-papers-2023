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

public import Papers.arxiv_2303_07290.DisjointSweepDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Inner BFS Invariant and Amortized Potential for the Sweeping Algorithm

Establishes the shared CSR/layer/queue/candidate memory core (`SweepMemCore`), the amortized
degree-accounting potential (`sweepPot`), and the inner residual-closure BFS loop specification
(`sweepBfsLoop_spec`) for `sweepProg` (`DisjointSweepDef.lean`), used in `DisjointSweepProg.lean`
to prove Claim 4.3 and Corollary 4.11 of Mark de Berg, Andrés López Martínez, and Frits Spieksma,
*"Finding Diverse Minimum s-t Cuts"* (`arXiv:2303.07290`).

## Main definitions

* `Papers.arxiv_2303_07290.SweepCtxMatch`: layout agreement between `SweepCtx` and `(G, s, t)`.
* `Papers.arxiv_2303_07290.sweepPot`, `sweepSeedSet`, `SweepMemCore`, `SweepBfsInv`.

## Main results

* `Papers.arxiv_2303_07290.sweepBfsLoop_spec`: inner BFS loop closes the marked vertex set to
  `sweepVertSetFlow G F s (round - 1)` and drops `sweepPot` by at least `memoryCost + 2`.
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Part 1: Sweeping Layout Match, Potential Function, and Shared Memory Core -/

/-- Agreement between a `SweepCtx` and a digraph `(G, s, t)` on `Fin n`. -/
structure SweepCtxMatch {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (c : SweepCtx) : Prop where
  /-- `c.n = n`. -/
  hn : c.n = n
  /-- `c.m = (arcSet G).card`. -/
  hm : c.m = (arcSet G).card
  /-- `c.s = s.1`. -/
  hs : c.s = s.1
  /-- `c.t = t.1`. -/
  ht : c.t = t.1
  /-- `sat` array starts after the CSR encoding. -/
  hsat : 7 + 2 * n + 3 * (arcSet G).card ≤ c.satBase
  /-- `layer` array starts after `sat`. -/
  hls : c.satBase + (arcSet G).card ≤ c.layerBase
  /-- `q` starts immediately after `layer`. -/
  hq : c.qBase = c.layerBase + n
  /-- `cand` starts immediately after `q`. -/
  hc : c.candBase = c.layerBase + 2 * n + 1

/-- Set of vertex indices already popped from `q[0 .. qH)`. -/
def sweepPoppedNat (c : SweepCtx) (qH : ℕ) (mem : ℕ → ℕ) : Finset ℕ :=
  (Finset.range qH).image fun k => mem (c.qBase + k)

/-- Combined CSR forward + reverse degree of vertex index `u`. -/
def sweepDeg (c : SweepCtx) (mem : ℕ → ℕ) (u : ℕ) : ℕ :=
  (mem (csrFwdOffBase + (u + 1)) - mem (csrFwdOffBase + u)) +
  (mem (csrRevOffBase c.n + (u + 1)) - mem (csrRevOffBase c.n + u))

/-- Remaining unpopped total CSR degree potential. -/
def sweepRemDegPot (c : SweepCtx) (qH : ℕ) (mem : ℕ → ℕ) : ℕ :=
  ∑ u ∈ (Finset.range c.n) \ sweepPoppedNat c qH mem, sweepDeg c mem u

/-- Amortized `O(m + 1)` potential for `sweepProg`. -/
def sweepPot (c : SweepCtx) (qH cH : ℕ) (mem : ℕ → ℕ) : ℕ :=
  13 * sweepRemDegPot c qH mem + (if qH = 0 then 7 else 0) + 5 * (c.m - cH)

theorem sweepPot_eq (c : SweepCtx) (qH cH : ℕ) (mem : ℕ → ℕ) :
    sweepPot c qH cH mem =
      13 * sweepRemDegPot c qH mem + (if qH = 0 then 7 else 0) + 5 * (c.m - cH) := by rfl

theorem sweepPoppedNat_congr {c : SweepCtx} {qH : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : ∀ k < qH, mem₁ (c.qBase + k) = mem₂ (c.qBase + k)) :
    sweepPoppedNat c qH mem₁ = sweepPoppedNat c qH mem₂ := by
  ext x
  simp only [sweepPoppedNat, Finset.mem_image, Finset.mem_range]
  constructor <;> rintro ⟨k, hk, rfl⟩
  · exact ⟨k, hk, (h k hk).symm⟩
  · exact ⟨k, hk, h k hk⟩

theorem sweepRemDegPot_congr {c : SweepCtx} {qH : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (hq : ∀ k < qH, mem₁ (c.qBase + k) = mem₂ (c.qBase + k))
    (hcsr : ∀ a, 1 ≤ a → a < 7 + 2 * c.n → mem₁ a = mem₂ a) :
    sweepRemDegPot c qH mem₁ = sweepRemDegPot c qH mem₂ := by
  unfold sweepRemDegPot
  rw [sweepPoppedNat_congr hq]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hun : u < c.n := Finset.mem_range.mp (Finset.mem_sdiff.mp hu).1
  unfold sweepDeg
  rw [hcsr _ (by simp only [csrFwdOff_addr]; omega) (by simp only [csrFwdOff_addr]; omega),
    hcsr _ (by simp only [csrFwdOff_addr]; omega) (by simp only [csrFwdOff_addr]; omega),
    hcsr _ (by simp only [csrRev_addrs]; omega) (by simp only [csrRev_addrs]; omega),
    hcsr _ (by simp only [csrRev_addrs]; omega) (by simp only [csrRev_addrs]; omega)]

theorem sweepRemDegPot_zero_le {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : SweepCtx} (hcm : SweepCtxMatch G s t c) {mem : ℕ → ℕ}
    (hcsr : CSRValid G s t mem) :
    sweepRemDegPot c 0 mem ≤ 2 * c.m := by
  unfold sweepRemDegPot sweepPoppedNat
  simp only [Finset.range_zero, Finset.image_empty, Finset.sdiff_empty, sweepDeg,
    Finset.sum_add_distrib, hcm.hn, hcm.hm]
  have h1 : (∑ u ∈ Finset.range n, (mem (csrFwdOffBase + (u + 1)) - mem (csrFwdOffBase + u))) ≤
      (arcSet G).card := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun u => mem (csrFwdOffBase + (u + 1)) - mem (csrFwdOffBase + u)) n]
    exact hcsr.sum_fwdDeg_le Finset.univ
  have h2 : (∑ u ∈ Finset.range n,
      (mem (csrRevOffBase n + (u + 1)) - mem (csrRevOffBase n + u))) ≤ (arcSet G).card := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun u => mem (csrRevOffBase n + (u + 1)) - mem (csrRevOffBase n + u)) n]
    exact hcsr.sum_revDeg_le Finset.univ
  omega

theorem sweepRemDegPot_succ {c : SweepCtx} {qH : ℕ} {mem : ℕ → ℕ}
    (hu_lt : mem (c.qBase + qH) < c.n)
    (hu_new : ∀ k < qH, mem (c.qBase + k) ≠ mem (c.qBase + qH)) :
    sweepRemDegPot c qH mem =
      sweepDeg c mem (mem (c.qBase + qH)) + sweepRemDegPot c (qH + 1) mem := by
  set u := mem (c.qBase + qH)
  have hmem : u ∈ (Finset.range c.n) \ sweepPoppedNat c qH mem := by
    rw [Finset.mem_sdiff, Finset.mem_range, sweepPoppedNat, Finset.mem_image]
    refine ⟨hu_lt, ?_⟩
    rintro ⟨k, hk, heq⟩
    exact hu_new k (Finset.mem_range.mp hk) heq
  have hpop : sweepPoppedNat c (qH + 1) mem = insert u (sweepPoppedNat c qH mem) := by
    unfold sweepPoppedNat; rw [Finset.range_add_one, Finset.image_insert]
  have hsdiff : (Finset.range c.n) \ sweepPoppedNat c (qH + 1) mem =
      ((Finset.range c.n) \ sweepPoppedNat c qH mem).erase u := by
    rw [hpop]; ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
  unfold sweepRemDegPot; rw [hsdiff, Finset.add_sum_erase _ _ hmem]

theorem deg_pos_of_arcSrc {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : SweepCtx} {mem : ℕ → ℕ}
    (hcsr : CSRValid G s t mem) {e : ℕ} (he : e < (arcSet G).card) :
    1 ≤ sweepDeg c mem (mem (csrArcSrcBase n (arcSet G).card + e)) := by
  let u : Fin n := ⟨mem (csrArcSrcBase n (arcSet G).card + e), (hcsr.harc_lt e he).1⟩
  have hr := (hcsr.hfwd_range u e he).mpr rfl
  dsimp only [u] at hr
  unfold sweepDeg; omega

theorem deg_pos_of_arcDst {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : SweepCtx} (hcm : SweepCtxMatch G s t c) {mem : ℕ → ℕ}
    (hcsr : CSRValid G s t mem) {e : ℕ} (he : e < (arcSet G).card) :
    1 ≤ sweepDeg c mem (mem (csrArcDstBase n (arcSet G).card + e)) := by
  let v : Fin n := ⟨mem (csrArcDstBase n (arcSet G).card + e), (hcsr.harc_lt e he).2⟩
  obtain ⟨j, hj, hje⟩ := hcsr.hrevArc_surj e he
  have hr := (hcsr.hrev_range v j hj).mpr (by rw [hje])
  dsimp only [v] at hr
  unfold sweepDeg; rw [hcm.hn]; omega

theorem csr_fwdOff_mono_le {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem : ℕ → ℕ} (hcsr : CSRValid G s t mem) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    mem (csrFwdOffBase + a) ≤ mem (csrFwdOffBase + b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have := hcsr.hfwd_mono (a + d) (by omega)
    have h1 := ih (by omega) (by omega)
    have h2 : a + (d + 1) = (a + d) + 1 := by omega
    rw [h2]; omega

theorem csr_revOff_mono_le {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {mem : ℕ → ℕ} (hcsr : CSRValid G s t mem) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    mem (csrRevOffBase n + a) ≤ mem (csrRevOffBase n + b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have := hcsr.hrev_mono (a + d) (by omega)
    have h1 := ih (by omega) (by omega)
    have h2 : a + (d + 1) = (a + d) + 1 := by omega
    rw [h2]; omega

/-- Seed vertex set for round `round ≥ 1`: `{s}` at round `1`, and
`V_{r-2} ∪ {v | ∃ u ∈ V_{r-2}, (u, v) ∈ F}` at round `r ≥ 2`. -/
noncomputable def sweepSeedSet {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (F : Finset (Fin n × Fin n)) (s : Fin n) (round : ℕ) : Finset (Fin n) :=
  if round ≤ 1 then {s}
  else
    let prev := sweepVertSetFlow G F s (round - 2)
    prev ∪ (F.filter fun e => e.1 ∈ prev).image Prod.snd

theorem sweepSeedSet_one {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (F : Finset (Fin n × Fin n)) (s : Fin n) :
    sweepSeedSet G F s 1 = {s} := by
  simp [sweepSeedSet]

theorem sweepSeedSet_succ_succ {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (F : Finset (Fin n × Fin n)) (s : Fin n) (r : ℕ) :
    sweepSeedSet G F s (r + 2) =
      sweepVertSetFlow G F s r ∪
        (F.filter fun e => e.1 ∈ sweepVertSetFlow G F s r).image Prod.snd := by
  have hnot : ¬ (r + 2 ≤ 1) := by omega
  simp only [sweepSeedSet, hnot, ↓reduceIte, Nat.add_sub_cancel]

theorem resClosureFlow_sweepSeedSet {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {F : Finset (Fin n × Fin n)} (hF_sub : F ⊆ arcSet G) (s : Fin n) {round : ℕ}
    (hr : 1 ≤ round) :
    resClosureFlow G F (sweepSeedSet G F s round) = sweepVertSetFlow G F s (round - 1) := by
  cases round with
  | zero => omega
  | succ r =>
    cases r with
    | zero =>
      rw [sweepSeedSet_one]; exact (sweepVertSetFlow_zero G F s).symm
    | succ r =>
      have hsub : r + 1 + 1 - 1 = r + 1 := by omega
      rw [hsub, sweepSeedSet_succ_succ, sweepVertSetFlow_succ,
        ← union_image_outArcs_eq_union_flow_heads hF_sub
          (fun _ hu _ hrel => sweepVertSetFlow_closed G F s r hu hrel)]

theorem sweepVertSetFlow_card_ge {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} (hst : s ≠ t) (hlam : 0 < minCutSize G s t)
    {F : Finset (Fin n × Fin n)} (hF : IsMaxUnitFlow G s t F) :
    ∀ i ≤ sweepLenFlow G hst hlam hF, i + 1 ≤ (sweepVertSetFlow G F s i).card := by
  intro i
  induction i with
  | zero => intro _; exact Finset.one_le_card.mpr ⟨s, source_mem_sweepVertSetFlow G F s 0⟩
  | succ i ih =>
    intro hi
    have hlt : i < sweepLenFlow G hst hlam hF := by omega
    have hprev := ih hlt.le
    have ht_not := target_not_mem_sweepVertSetFlow_of_lt G hst hlam hF hlt
    have hminV : (unitNetwork G s t).IsMinCut (sweepVertSetFlow G F s i) :=
      (isMinCut_iff_resRelFlow_closed hF (source_mem_sweepVertSetFlow G F s i) ht_not).mpr
        (fun _ hu _ hrel => sweepVertSetFlow_closed G F s i hu hrel)
    have hmin : IsMinSTCut G s t (G.outArcs (sweepVertSetFlow G F s i)) :=
      (isMinSTCut_outArcs_iff_isMinCut.mpr hminV).1
    obtain ⟨⟨u, v⟩, huv⟩ := Finset.card_pos.mp (by rw [hmin.card_eq_minCutSize]; exact hlam)
    have hmem_out := Digraph.mem_outArcs.mp huv
    have hv_in : v ∈ sweepVertSetFlow G F s (i + 1) := by
      rw [sweepVertSetFlow_succ]
      exact subset_resClosureFlow G F _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩))
    have hlt_card := Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset
        (sweepVertSetFlow_mono G F s (show i ≤ i + 1 by omega))).mpr
        ⟨v, hv_in, hmem_out.2.1⟩)
    omega

theorem sweepLenFlow_lt_card {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} (hst : s ≠ t) (hlam : 0 < minCutSize G s t)
    {F : Finset (Fin n × Fin n)} (hF : IsMaxUnitFlow G s t F) :
    sweepLenFlow G hst hlam hF < n := by
  have h1 := sweepVertSetFlow_card_ge hst hlam hF (sweepLenFlow G hst hlam hF) le_rfl
  have h2 : (sweepVertSetFlow G F s (sweepLenFlow G hst hlam hF)).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ
      (sweepVertSetFlow G F s (sweepLenFlow G hst hlam hF))
  omega

/-- Shared memory invariant for the CSR, `layer`, `q`, and `cand` arrays during all sweeping
subroutines (`capRound = round` during BFS, `capRound = round + 1` during candidate advance). -/
structure SweepMemCore {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (c : SweepCtx) (F : Finset (Fin n × Fin n))
    (capRound qT cT : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Current layer-value cap is positive (`≥ 1`). -/
  hcap : 1 ≤ capRound
  /-- Valid CSR digraph representation. -/
  hcsr : CSRValid G s t mem
  /-- Decoded flow set at `c.satBase` equals `F`. -/
  hflow : hcsr.flowSet c.satBase = F
  /-- Queue tail bound `qT ≤ n`. -/
  hqT_le : qT ≤ n
  /-- Candidate queue tail bound `cT ≤ m`. -/
  hcT_le : cT ≤ (arcSet G).card
  /-- All queued entries are valid vertices `< n`. -/
  hq_lt : ∀ k < qT, mem (c.qBase + k) < n
  /-- Queue entries are pairwise distinct. -/
  hq_inj : ∀ k₁ k₂, k₁ < qT → k₂ < qT → mem (c.qBase + k₁) = mem (c.qBase + k₂) → k₁ = k₂
  /-- Non-initial queued vertices have positive CSR degree. -/
  hq_deg : ∀ k, 0 < k → k < qT → 1 ≤ sweepDeg c mem (mem (c.qBase + k))
  /-- Marked vertices are precisely the entries of `q[0 .. qT)`. -/
  hq_iff : ∀ v : Fin n, 0 < mem (c.layerBase + v.1) ↔ ∃ k < qT, mem (c.qBase + k) = v.1
  /-- All layer entries are bounded by `capRound`. -/
  hlayer_le : ∀ v : Fin n, mem (c.layerBase + v.1) ≤ capRound
  /-- Completed layers `i + 1 < capRound` match `sweepVertSetFlow G F s i`. -/
  hprev : ∀ i, i + 1 < capRound → ∀ v : Fin n,
    v ∈ sweepVertSetFlow G F s i ↔
      (0 < mem (c.layerBase + v.1) ∧ mem (c.layerBase + v.1) ≤ i + 1)
  /-- All marked vertices lie in `sweepVertSetFlow G F s (capRound - 1)`. -/
  hmarked_sub : ∀ v : Fin n, 0 < mem (c.layerBase + v.1) →
    v ∈ sweepVertSetFlow G F s (capRound - 1)
  /-- All candidate entries are valid arc indices `< m`. -/
  hcand_lt : ∀ k < cT, mem (c.candBase + k) < (arcSet G).card
  /-- Candidate entries are pairwise distinct. -/
  hcand_inj : ∀ k₁ k₂, k₁ < cT → k₂ < cT →
    mem (c.candBase + k₁) = mem (c.candBase + k₂) → k₁ = k₂

theorem SweepMemCore.qT_lt_of_unmarked {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : SweepCtx} {F : Finset (Fin n × Fin n)} {capRound qT cT : ℕ}
    {mem : ℕ → ℕ} (core : SweepMemCore G s t c F capRound qT cT mem)
    {v : Fin n} (hv0 : mem (c.layerBase + v.1) = 0) : qT < n := by
  let S : Finset (Fin n) := (Finset.range qT).attach.image fun k =>
    ⟨mem (c.qBase + k.1), core.hq_lt k.1 (Finset.mem_range.mp k.2)⟩
  have hv_not : v ∉ S := by
    intro hm
    simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hm
    obtain ⟨k, hk, heq⟩ := hm
    have := (core.hq_iff v).mpr ⟨k, Finset.mem_range.mp hk, congrArg Fin.val heq⟩; omega
  have hcard : S.card = qT := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Subtype.ext (core.hq_inj a.1 b.1 (Finset.mem_range.mp a.2)
        (Finset.mem_range.mp b.2) (congrArg Fin.val hab))
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ S, fun h => hv_not (h.symm ▸ Finset.mem_univ v)⟩)
  rw [hcard, Finset.card_fin] at hlt; exact hlt

theorem SweepMemCore.cT_lt_of_fresh {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : SweepCtx} {F : Finset (Fin n × Fin n)} {capRound qT cT : ℕ}
    {mem : ℕ → ℕ} (core : SweepMemCore G s t c F capRound qT cT mem)
    (e : Fin (arcSet G).card) (hfresh : ∀ k < cT, mem (c.candBase + k) ≠ e.1) :
    cT < (arcSet G).card := by
  let S : Finset (Fin (arcSet G).card) := (Finset.range cT).attach.image fun k =>
    ⟨mem (c.candBase + k.1), core.hcand_lt k.1 (Finset.mem_range.mp k.2)⟩
  have he_not : e ∉ S := by
    intro hm
    simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hm
    obtain ⟨k, hk, heq⟩ := hm
    exact hfresh k (Finset.mem_range.mp hk) (congrArg Fin.val heq)
  have hcard : S.card = cT := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Subtype.ext (core.hcand_inj a.1 b.1 (Finset.mem_range.mp a.2)
        (Finset.mem_range.mp b.2) (congrArg Fin.val hab))
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ S, fun h => he_not (h.symm ▸ Finset.mem_univ e)⟩)
  rw [hcard, Finset.card_fin] at hlt; exact hlt

theorem SweepMemCore.push_vertex {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : SweepCtx} (hcm : SweepCtxMatch G s t c) {F : Finset (Fin n × Fin n)}
    {capRound qT cT : ℕ} {mem : ℕ → ℕ}
    (core : SweepMemCore G s t c F capRound qT cT mem)
    {v : Fin n} (hv0 : mem (c.layerBase + v.1) = 0)
    (hv_in : v ∈ sweepVertSetFlow G F s (capRound - 1))
    (hv_deg : 1 ≤ sweepDeg c mem v.1) :
    let mem' := Function.update (Function.update mem (c.layerBase + v.1) capRound)
      (c.qBase + qT) v.1
    ∃ core' : SweepMemCore G s t c F capRound (qT + 1) cT mem',
      (∀ a < c.layerBase, mem' a = mem a) ∧
      (∀ e : Fin (arcSet G).card, core'.hcsr.arcAt e = core.hcsr.arcAt e) ∧
      (∀ k < qT, mem' (c.qBase + k) = mem (c.qBase + k)) ∧
      mem' (c.qBase + qT) = v.1 ∧
      (∀ k < cT, mem' (c.candBase + k) = mem (c.candBase + k)) ∧
      (∀ w : Fin n, mem' (c.layerBase + w.1) =
        if w = v then capRound else mem (c.layerBase + w.1)) ∧
      (∀ w : Fin n, 0 < mem (c.layerBase + w.1) →
        mem' (c.layerBase + w.1) = mem (c.layerBase + w.1)) := by
  have hqT_lt : qT < n := core.qT_lt_of_unmarked hv0
  set m := (arcSet G).card
  set mem' := Function.update (Function.update mem (c.layerBase + v.1) capRound)
    (c.qBase + qT) v.1
  have hpre : ∀ a < c.layerBase, mem' a = mem a := fun a ha => by
    change Function.update (Function.update mem (c.layerBase + v.1) capRound) (c.qBase + qT) v.1 a =
      mem a
    rw [Function.update_of_ne (by have := hcm.hq; omega), Function.update_of_ne (by omega)]
  have hcsr' : CSRValid G s t mem' :=
    core.hcsr.of_mem_eq fun a ha1 ha2 => hpre a (by have := hcm.hsat; have := hcm.hls; omega)
  have harc_eq : ∀ e : Fin m, hcsr'.arcAt e = core.hcsr.arcAt e := fun e => by
    apply Prod.ext <;> apply Fin.ext
    · exact hpre _ (by simp only [csrArc_addrs]; have := hcm.hsat; have := hcm.hls; omega)
    · exact hpre _ (by simp only [csrArc_addrs]; have := hcm.hsat; have := hcm.hls; omega)
  have hflow' : hcsr'.flowSet c.satBase = F :=
    (core.hcsr.flowSet_congr hcsr' c.satBase harc_eq
      fun e he => hpre _ (by have := hcm.hls; omega)).trans core.hflow
  have hq_old : ∀ k < qT, mem' (c.qBase + k) = mem (c.qBase + k) := fun k hk => by
    change Function.update (Function.update mem (c.layerBase + v.1) capRound) (c.qBase + qT) v.1
      (c.qBase + k) = mem (c.qBase + k)
    rw [Function.update_of_ne (by omega),
      Function.update_of_ne (by have := hcm.hq; have := v.2; omega)]
  have hq_new : mem' (c.qBase + qT) = v.1 := Function.update_self _ _ _
  have hcand_old : ∀ k < cT, mem' (c.candBase + k) = mem (c.candBase + k) := fun k hk => by
    change Function.update (Function.update mem (c.layerBase + v.1) capRound) (c.qBase + qT) v.1
      (c.candBase + k) = mem (c.candBase + k)
    rw [Function.update_of_ne (by have := hcm.hq; have := hcm.hc; omega),
      Function.update_of_ne (by have := hcm.hc; have := v.2; omega)]
  have hlay_eq : ∀ w : Fin n, mem' (c.layerBase + w.1) =
      if w = v then capRound else mem (c.layerBase + w.1) := fun w => by
    change Function.update (Function.update mem (c.layerBase + v.1) capRound) (c.qBase + qT) v.1
      (c.layerBase + w.1) = _
    rw [Function.update_of_ne (by have := hcm.hq; have := w.2; omega)]
    by_cases hwv : w = v
    · subst hwv; simp
    · have hne : c.layerBase + w.1 ≠ c.layerBase + v.1 := fun h => hwv (Fin.ext (by omega))
      rw [Function.update_of_ne hne, ite_eq_right hwv]
  have hlay_pres : ∀ w : Fin n, 0 < mem (c.layerBase + w.1) →
      mem' (c.layerBase + w.1) = mem (c.layerBase + w.1) := fun w hw => by
    rw [hlay_eq w]; have hwv : w ≠ v := fun h => by subst h; omega
    rw [ite_eq_right hwv]
  have hdeg_eq : ∀ u < n, sweepDeg c mem' u = sweepDeg c mem u := fun u hu => by
    unfold sweepDeg
    have hhn := hcm.hn; have hhs := hcm.hsat; have hhl := hcm.hls
    rw [hpre _ (by rw [csrFwdOff_addr]; omega), hpre _ (by rw [csrFwdOff_addr]; omega),
      hpre _ (by simp only [csrRev_addrs]; omega), hpre _ (by simp only [csrRev_addrs]; omega)]
  refine ⟨⟨core.hcap, hcsr', hflow', by omega, core.hcT_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hpre, harc_eq, hq_old, hq_new, hcand_old, hlay_eq, hlay_pres⟩
  · intro k hk
    by_cases hkq : k < qT
    · rw [hq_old k hkq]; exact core.hq_lt k hkq
    · have hk' : k = qT := by omega
      subst hk'; rw [hq_new]; exact v.2
  · intro k₁ k₂ h₁ h₂ heq
    by_cases hk1 : k₁ < qT <;> by_cases hk2 : k₂ < qT
    · rw [hq_old k₁ hk1, hq_old k₂ hk2] at heq; exact core.hq_inj k₁ k₂ hk1 hk2 heq
    · have hk2' : k₂ = qT := by omega
      subst hk2'; rw [hq_old k₁ hk1, hq_new] at heq
      have := (core.hq_iff v).mpr ⟨k₁, hk1, heq⟩; omega
    · have hk1' : k₁ = qT := by omega
      subst hk1'; rw [hq_new, hq_old k₂ hk2] at heq
      have := (core.hq_iff v).mpr ⟨k₂, hk2, heq.symm⟩; omega
    · omega
  · intro k hk0 hk
    by_cases hkq : k < qT
    · rw [hq_old k hkq, hdeg_eq _ (core.hq_lt k hkq)]; exact core.hq_deg k hk0 hkq
    · have hk' : k = qT := by omega
      subst hk'; rw [hq_new, hdeg_eq _ v.2]; exact hv_deg
  · intro w
    rw [hlay_eq w]
    constructor
    · intro hpos
      by_cases hwv : w = v
      · exact ⟨qT, Nat.lt_succ_self _, by rw [hq_new, hwv]⟩
      · rw [ite_eq_right hwv] at hpos
        obtain ⟨k, hk, heq⟩ := (core.hq_iff w).mp hpos
        exact ⟨k, by omega, by rw [hq_old k hk, heq]⟩
    · rintro ⟨k, hk, heq⟩
      by_cases hkq : k < qT
      · rw [hq_old k hkq] at heq
        have hpos := (core.hq_iff w).mpr ⟨k, hkq, heq⟩
        by_cases hwv : w = v
        · rw [ite_eq_left hwv]; have := core.hcap; omega
        · rw [ite_eq_right hwv]; exact hpos
      · have hk' : k = qT := by omega
        subst hk'; rw [hq_new] at heq
        have hwv : w = v := Fin.ext heq.symm
        rw [ite_eq_left hwv]; have := core.hcap; omega
  · intro w; rw [hlay_eq w]; split_ifs
    · exact le_rfl
    · exact core.hlayer_le w
  · intro i hi w
    rw [hlay_eq w]
    by_cases hwv : w = v
    · subst hwv; rw [ite_eq_left rfl]
      exact ⟨fun hmem => by have := (core.hprev i hi w).mp hmem; omega, fun h => by omega⟩
    · rw [ite_eq_right hwv]; exact core.hprev i hi w
  · intro w hw
    rw [hlay_eq w] at hw
    by_cases hwv : w = v
    · subst hwv; exact hv_in
    · rw [ite_eq_right hwv] at hw; exact core.hmarked_sub w hw
  · intro k hk; rw [hcand_old k hk]; exact core.hcand_lt k hk
  · intro k₁ k₂ h₁ h₂ heq
    rw [hcand_old k₁ h₁, hcand_old k₂ h₂] at heq; exact core.hcand_inj k₁ k₂ h₁ h₂ heq

theorem SweepMemCore.push_cand {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : SweepCtx} (hcm : SweepCtxMatch G s t c) {F : Finset (Fin n × Fin n)}
    {capRound qT cT : ℕ} {mem : ℕ → ℕ}
    (core : SweepMemCore G s t c F capRound qT cT mem)
    (e : Fin (arcSet G).card) (hfresh : ∀ k < cT, mem (c.candBase + k) ≠ e.1) :
    let mem' := Function.update mem (c.candBase + cT) e.1
    ∃ core' : SweepMemCore G s t c F capRound qT (cT + 1) mem',
      (∀ a < c.candBase, mem' a = mem a) ∧
      (∀ idx : Fin (arcSet G).card, core'.hcsr.arcAt idx = core.hcsr.arcAt idx) ∧
      (∀ k < qT, mem' (c.qBase + k) = mem (c.qBase + k)) ∧
      (∀ w : Fin n, mem' (c.layerBase + w.1) = mem (c.layerBase + w.1)) ∧
      (∀ k < cT, mem' (c.candBase + k) = mem (c.candBase + k)) ∧
      mem' (c.candBase + cT) = e.1 := by
  dsimp only
  have hcT_lt : cT < (arcSet G).card := core.cT_lt_of_fresh e hfresh
  set mem' := Function.update mem (c.candBase + cT) e.1
  have hpre : ∀ a < c.candBase, mem' a = mem a := fun a ha => Function.update_of_ne (by omega) _ _
  have hcsr' : CSRValid G s t mem' :=
    core.hcsr.of_mem_eq fun a ha1 ha2 => hpre a
      (by have := hcm.hsat; have := hcm.hls; have := hcm.hc; omega)
  have harc_eq : ∀ idx : Fin (arcSet G).card, hcsr'.arcAt idx = core.hcsr.arcAt idx := fun idx => by
    have hsat := hcm.hsat; have hls := hcm.hls; have hc := hcm.hc
    apply Prod.ext <;> apply Fin.ext
    · exact hpre _ (by simp only [csrArc_addrs]; omega)
    · exact hpre _ (by simp only [csrArc_addrs]; omega)
  have hflow' : hcsr'.flowSet c.satBase = F :=
    (core.hcsr.flowSet_congr hcsr' c.satBase harc_eq
      fun idx hidx => hpre _ (by have := hcm.hls; have := hcm.hc; omega)).trans core.hflow
  have hq_old : ∀ k < qT, mem' (c.qBase + k) = mem (c.qBase + k) := fun k hk =>
    hpre _ (by have := hcm.hq; have := hcm.hc; have := core.hqT_le; omega)
  have hlay_old : ∀ w : Fin n, mem' (c.layerBase + w.1) = mem (c.layerBase + w.1) := fun w =>
    hpre _ (by have := hcm.hc; have := w.2; omega)
  have hcand_old : ∀ k < cT, mem' (c.candBase + k) = mem (c.candBase + k) := fun k hk =>
    Function.update_of_ne (by omega) _ _
  have hcand_new : mem' (c.candBase + cT) = e.1 := Function.update_self _ _ _
  have hdeg_eq : ∀ w < n, sweepDeg c mem' w = sweepDeg c mem w := fun w hw => by
    have hsat := hcm.hsat; have hls := hcm.hls; have hc := hcm.hc; have hn := hcm.hn
    unfold sweepDeg
    rw [hpre _ (by simp only [csrFwdOff_addr]; omega),
      hpre _ (by simp only [csrFwdOff_addr]; omega),
      hpre _ (by simp only [csrRev_addrs]; omega),
      hpre _ (by simp only [csrRev_addrs]; omega)]
  refine ⟨⟨core.hcap, hcsr', hflow', core.hqT_le, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hpre, harc_eq, hq_old, hlay_old, hcand_old, hcand_new⟩
  · intro k hk; rw [hq_old k hk]; exact core.hq_lt k hk
  · intro k₁ k₂ h₁ h₂ heq; rw [hq_old k₁ h₁, hq_old k₂ h₂] at heq; exact core.hq_inj k₁ k₂ h₁ h₂ heq
  · intro k hk0 hk; rw [hq_old k hk, hdeg_eq _ (core.hq_lt k hk)]; exact core.hq_deg k hk0 hk
  · intro w; rw [hlay_old w, core.hq_iff w]
    exact ⟨fun ⟨k, hk, h⟩ => ⟨k, hk, (hq_old k hk).trans h⟩,
      fun ⟨k, hk, h⟩ => ⟨k, hk, (hq_old k hk).symm.trans h⟩⟩
  · intro w; rw [hlay_old w]; exact core.hlayer_le w
  · intro i hi w; rw [hlay_old w]; exact core.hprev i hi w
  · intro w hw; rw [hlay_old w] at hw; exact core.hmarked_sub w hw
  · intro k hk
    by_cases hkc : k < cT
    · rw [hcand_old k hkc]; exact core.hcand_lt k hkc
    · have hk' : k = cT := by omega
      subst hk'; rw [hcand_new]; exact e.2
  · intro k₁ k₂ h₁ h₂ heq
    by_cases hk1 : k₁ < cT <;> by_cases hk2 : k₂ < cT
    · rw [hcand_old k₁ hk1, hcand_old k₂ hk2] at heq; exact core.hcand_inj k₁ k₂ hk1 hk2 heq
    · have hk2' : k₂ = cT := by omega
      subst hk2'; rw [hcand_old k₁ hk1, hcand_new] at heq; exact absurd heq (hfresh k₁ hk1)
    · have hk1' : k₁ = cT := by omega
      subst hk1'; rw [hcand_new, hcand_old k₂ hk2] at heq; exact absurd heq.symm (hfresh k₂ hk2)
    · omega

/-! ### Part 2: Inner Forward, Reverse, and BFS Loop Specifications -/

/-- Full BFS loop invariant maintained throughout round `round ≥ 1` of `sweepProg`. -/
structure SweepBfsInv {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (c : SweepCtx) (F : Finset (Fin n × Fin n))
    (round qH qT cH cT : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Shared CSR/layer/queue/candidate core invariant. -/
  core : SweepMemCore G s t c F round qT cT mem
  /-- Queue head bound `qH ≤ qT`. -/
  hqH_le : qH ≤ qT
  /-- Candidate head bound `cH ≤ cT`. -/
  hcH_le : cH ≤ cT
  /-- Every seed vertex of round `round` is already marked. -/
  hseed_sub : ∀ v : Fin n, v ∈ sweepSeedSet G F s round → 0 < mem (c.layerBase + v.1)
  /-- Every popped vertex `q[0..qH)` has all its residual neighbors marked. -/
  hpopped : ∀ k (hk : k < qH), ∀ v : Fin n,
    resRelFlow G F ⟨mem (c.qBase + k), core.hq_lt k (by omega)⟩ v → 0 < mem (c.layerBase + v.1)
  /-- `cand[0..cT)` holds precisely the saturated arcs leaving `q[0..qH)`. -/
  hcand_iff : ∀ e : Fin (arcSet G).card,
    (∃ k < cT, mem (c.candBase + k) = e.1) ↔
      (core.hcsr.arcAt e ∈ F ∧ ∃ k < qH, mem (c.qBase + k) = (core.hcsr.arcAt e).1.1)
  /-- Already-scanned candidate arcs `cand[0..cH)` have marked destinations. -/
  hcand_done : ∀ k < cH, ∀ (he : mem (c.candBase + k) < (arcSet G).card),
    0 < mem (c.layerBase + (core.hcsr.arcAt ⟨mem (c.candBase + k), he⟩).2.1)

private structure SweepFwdInv {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (c : SweepCtx) (F : Finset (Fin n × Fin n))
    (round qH eStart eEnd e qT cH cT : ℕ) (u : Fin n) (mem : ℕ → ℕ) : Prop where
  core : SweepMemCore G s t c F round qT cT mem
  hqH_lt : qH < qT
  hu_eq : mem (c.qBase + qH) = u.1
  hcH_le : cH ≤ cT
  he_range : eStart ≤ e ∧ e ≤ eEnd ∧ eStart = mem (csrFwdOffBase + u.1) ∧
    eEnd = mem (csrFwdOffBase + (u.1 + 1))
  hseed_sub : ∀ v : Fin n, v ∈ sweepSeedSet G F s round → 0 < mem (c.layerBase + v.1)
  hpopped : ∀ k (hk : k < qH), ∀ v : Fin n,
    resRelFlow G F ⟨mem (c.qBase + k), core.hq_lt k (by omega)⟩ v → 0 < mem (c.layerBase + v.1)
  hfwd_unsat : ∀ idx (hidx : idx < (arcSet G).card), eStart ≤ idx → idx < e →
    core.hcsr.arcAt ⟨idx, hidx⟩ ∉ F → 0 < mem (c.layerBase + (core.hcsr.arcAt ⟨idx, hidx⟩).2.1)
  hcand_iff : ∀ idx : Fin (arcSet G).card,
    (∃ k < cT, mem (c.candBase + k) = idx.1) ↔
      (core.hcsr.arcAt idx ∈ F ∧
        ((∃ k < qH, mem (c.qBase + k) = (core.hcsr.arcAt idx).1.1) ∨
         (eStart ≤ idx.1 ∧ idx.1 < e)))
  hcand_done : ∀ k < cH, ∀ (he : mem (c.candBase + k) < (arcSet G).card),
    0 < mem (c.layerBase + (core.hcsr.arcAt ⟨mem (c.candBase + k), he⟩).2.1)

private structure SweepRevInv {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (s t : Fin n) (c : SweepCtx) (F : Finset (Fin n × Fin n))
    (round qH jStart jEnd j qT cH cT : ℕ) (u : Fin n) (mem : ℕ → ℕ) : Prop where
  core : SweepMemCore G s t c F round qT cT mem
  hqH_lt : qH < qT
  hu_eq : mem (c.qBase + qH) = u.1
  hcH_le : cH ≤ cT
  hj_range : jStart ≤ j ∧ j ≤ jEnd ∧ jStart = mem (csrRevOffBase n + u.1) ∧
    jEnd = mem (csrRevOffBase n + (u.1 + 1))
  hseed_sub : ∀ v : Fin n, v ∈ sweepSeedSet G F s round → 0 < mem (c.layerBase + v.1)
  hpopped : ∀ k (hk : k < qH), ∀ v : Fin n,
    resRelFlow G F ⟨mem (c.qBase + k), core.hq_lt k (by omega)⟩ v → 0 < mem (c.layerBase + v.1)
  hfwd_done : ∀ v : Fin n, G.Adj u v → (u, v) ∉ F → 0 < mem (c.layerBase + v.1)
  hrev_sat : ∀ jj, jj < (arcSet G).card → jStart ≤ jj → jj < j →
    ∀ (he : mem (csrRevArcBase n + jj) < (arcSet G).card),
      core.hcsr.arcAt ⟨mem (csrRevArcBase n + jj), he⟩ ∈ F →
      0 < mem (c.layerBase + (core.hcsr.arcAt ⟨mem (csrRevArcBase n + jj), he⟩).1.1)
  hcand_iff : ∀ idx : Fin (arcSet G).card,
    (∃ k < cT, mem (c.candBase + k) = idx.1) ↔
      (core.hcsr.arcAt idx ∈ F ∧ ∃ k < qH + 1, mem (c.qBase + k) = (core.hcsr.arcAt idx).1.1)
  hcand_done : ∀ k < cH, ∀ (he : mem (c.candBase + k) < (arcSet G).card),
    0 < mem (c.layerBase + (core.hcsr.arcAt ⟨mem (c.candBase + k), he⟩).2.1)

private theorem sweepFwdStep_preserves {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : SweepCtx} (hcm : SweepCtxMatch G s t c) {F : Finset (Fin n × Fin n)}
    {round qH eStart eEnd e qT cH cT : ℕ} {u : Fin n} {st : Memory.State}
    (inv : SweepFwdInv G s t c F round qH eStart eEnd e qT cH cT u st.mem) (he_lt : e < eEnd) :
    let d := ((c, (round, eEnd)), (e, (qT, cT)))
    let res := (Memory.spec 0).clientResult st (sweepFwdStep d)
    let st' := (Memory.spec 0).clientState st (sweepFwdStep d)
    res.1 = e + 1 ∧ qT ≤ res.2.1 ∧
    SweepFwdInv G s t c F round qH eStart eEnd (e + 1) res.2.1 cH res.2.2 u st'.mem ∧
    (∀ k < qT, st'.mem (c.qBase + k) = st.mem (c.qBase + k)) := by
  dsimp only
  set m := (arcSet G).card
  have heE_le : eEnd ≤ m :=
    (inv.he_range.2.2.2 ▸ csr_fwdOff_mono_le inv.core.hcsr u.2 le_rfl).trans
      (by rw [inv.core.hcsr.hfwd_end])
  have hem : e < m := by omega
  have hsrc_e : st.mem (csrArcSrcBase n m + e) = u.1 :=
    (inv.core.hcsr.hfwd_range u e hem).mp
      ⟨inv.he_range.2.2.1 ▸ inv.he_range.1, inv.he_range.2.2.2 ▸ he_lt⟩
  have hdst_lt : st.mem (csrArcDstBase n m + e) < n := (inv.core.hcsr.harc_lt e hem).2
  set v : Fin n := ⟨st.mem (csrArcDstBase n m + e), hdst_lt⟩
  have harc_e : inv.core.hcsr.arcAt ⟨e, hem⟩ = (u, v) := Prod.ext (Fin.ext hsrc_e) rfl
  have hadj_uv : G.Adj u v := by
    have h1 := inv.core.hcsr.harc_adj e hem
    have hsrc' : (⟨st.mem (csrArcSrcBase n m + e), (inv.core.hcsr.harc_lt e hem).1⟩ : Fin n) = u :=
      Fin.ext hsrc_e
    rwa [hsrc'] at h1
  have hu_in : u ∈ sweepVertSetFlow G F s (round - 1) :=
    inv.core.hmarked_sub u ((inv.core.hq_iff u).mpr ⟨qH, inv.hqH_lt, inv.hu_eq⟩)
  have hm : c.m = m := hcm.hm
  obtain ⟨hev_new, hev_seen, hev_sat⟩ :=
    sweepFwdStep_eval (c := c) (r := round) (eE := eEnd) (e := e) (qT := qT) (cT := cT) (st := st)
  rw [hcm.hn, hm] at hev_new hev_seen
  rw [hm] at hev_sat
  have hmemF : inv.core.hcsr.arcAt ⟨e, hem⟩ ∈ F ↔ st.mem (c.satBase + e) ≠ 0 := by
    have hf := inv.core.hflow
    simpa [hf] using inv.core.hcsr.mem_flowSet_iff c.satBase ⟨e, hem⟩
  by_cases hsat0 : st.mem (c.satBase + e) = 0
  · have he_notF : inv.core.hcsr.arcAt ⟨e, hem⟩ ∉ F := hmemF.not.mpr (not_not.mpr hsat0)
    have hv_in : v ∈ sweepVertSetFlow G F s (round - 1) :=
      sweepVertSetFlow_closed G F s (round - 1) hu_in
        (resRelFlow_iff.mpr (Or.inl ⟨hadj_uv, harc_e ▸ he_notF⟩))
    by_cases hlv0 : st.mem (c.layerBase + st.mem (csrArcDstBase n m + e)) = 0
    · have hqT_lt : qT < n := inv.core.qT_lt_of_unmarked (v := v) hlv0
      obtain ⟨hres_s, hst_s⟩ := hev_new hsat0 hdst_lt hlv0 hqT_lt
      rw [hres_s, hst_s]
      dsimp only
      obtain ⟨core', hpre, harc_eq, hq_old, _, hcand_old, hlay_eq, hlay_pres⟩ :=
        inv.core.push_vertex hcm (v := v) hlv0 hv_in (deg_pos_of_arcDst hcm inv.core.hcsr hem)
      have hsat := hcm.hsat; have hls := hcm.hls
      refine ⟨rfl, Nat.le_succ _, ?_, hq_old⟩
      refine
        { core := core'
          hqH_lt := by have := inv.hqH_lt; omega
          hu_eq := (hq_old qH inv.hqH_lt).trans inv.hu_eq
          hcH_le := inv.hcH_le
          he_range := ⟨by have := inv.he_range.1; omega, by omega,
            inv.he_range.2.2.1.trans (hpre _ (by rw [csrFwdOff_addr]; have := u.2; omega)).symm,
            inv.he_range.2.2.2.trans (hpre _ (by rw [csrFwdOff_addr]; have := u.2; omega)).symm⟩
          hseed_sub := fun w hw => by have h0 := inv.hseed_sub w hw; rw [hlay_pres w h0]; exact h0
          hpopped := fun k hk w hr => by
            have hqk := hq_old k (by have := inv.hqH_lt; omega)
            have hpos := inv.hpopped k hk w (by convert hr using 1; exact Fin.ext hqk.symm)
            rw [hlay_pres w hpos]; exact hpos
          hfwd_unsat := fun idx hidx hge hlt hnotF => by
            rw [harc_eq ⟨idx, hidx⟩] at hnotF ⊢
            by_cases hidx_lt : idx < e
            · have hpos := inv.hfwd_unsat idx hidx hge hidx_lt hnotF
              rw [hlay_pres _ hpos]; exact hpos
            · have hidx_eq : idx = e := by omega
              subst hidx_eq
              have hdst_eq : (inv.core.hcsr.arcAt ⟨idx, hidx⟩).2 = v := congrArg Prod.snd harc_e
              rw [hdst_eq, hlay_eq v, ite_eq_left rfl]; exact core'.hcap
          hcand_iff := fun idx => by
            rw [harc_eq idx]
            have hiff := inv.hcand_iff idx
            constructor
            · rintro ⟨k, hk, heq⟩
              rw [hcand_old k hk] at heq
              obtain ⟨hF, hor⟩ := hiff.mp ⟨k, hk, heq⟩
              refine ⟨hF, hor.imp (fun ⟨j, hj, hqj⟩ =>
                ⟨j, hj, (hq_old j (by have := inv.hqH_lt; omega)).trans hqj⟩)
                (fun ⟨a, b⟩ => ⟨a, by omega⟩)⟩
            · rintro ⟨hF, hor⟩
              have hor' : (∃ j < qH, st.mem (c.qBase + j) = (inv.core.hcsr.arcAt idx).1.1) ∨
                  (eStart ≤ idx.1 ∧ idx.1 < e) := by
                rcases hor with ⟨j, hj, hqj⟩ | ⟨a, b⟩
                · exact Or.inl ⟨j, hj, by rwa [hq_old j (by have := inv.hqH_lt; omega)] at hqj⟩
                · by_cases hlt : idx.1 < e
                  · exact Or.inr ⟨a, hlt⟩
                  · have hidx_eq : idx = ⟨e, hem⟩ := Fin.ext (by dsimp only; omega)
                    subst hidx_eq; exact absurd hF he_notF
              obtain ⟨k, hk, heq⟩ := hiff.mpr ⟨hF, hor'⟩
              exact ⟨k, hk, (hcand_old k hk).trans heq⟩
          hcand_done := fun k hk he' => by
            have hck := hcand_old k (by have := inv.hcH_le; omega)
            have he'' : st.mem (c.candBase + k) < m := hck ▸ he'
            have hpos := inv.hcand_done k hk he''
            have hdst_eq : (core'.hcsr.arcAt ⟨_, he'⟩).2 =
                (inv.core.hcsr.arcAt ⟨st.mem (c.candBase + k), he''⟩).2 := by
              rw [harc_eq]; congr 2; exact Fin.ext hck
            rw [hdst_eq, hlay_pres _ hpos]; exact hpos }
    · have hv_pos : 0 < st.mem (c.layerBase + v.1) := Nat.pos_of_ne_zero hlv0
      obtain ⟨hres_s, hst_s⟩ := hev_seen hsat0 hdst_lt hlv0
      rw [hres_s, hst_s]
      dsimp only
      refine ⟨rfl, le_rfl, ?_, fun _ _ => rfl⟩
      refine
        { inv with
          he_range := ⟨by have := inv.he_range.1; omega, by omega, inv.he_range.2.2.1,
            inv.he_range.2.2.2⟩
          hfwd_unsat := fun idx hidx hge hlt hnotF => by
            by_cases hidx_lt : idx < e
            · exact inv.hfwd_unsat idx hidx hge hidx_lt hnotF
            · have hidx_eq : idx = e := by omega
              subst hidx_eq
              have hdst_eq : (inv.core.hcsr.arcAt ⟨idx, hidx⟩).2 = v := congrArg Prod.snd harc_e
              rw [hdst_eq]; exact hv_pos
          hcand_iff := fun idx => by
            rw [inv.hcand_iff idx]
            refine ⟨fun ⟨hF, hor⟩ => ⟨hF, hor.imp id fun ⟨a, b⟩ => ⟨a, by omega⟩⟩, ?_⟩
            rintro ⟨hF, h1 | ⟨a, b⟩⟩
            · exact ⟨hF, Or.inl h1⟩
            · by_cases hlt : idx.1 < e
              · exact ⟨hF, Or.inr ⟨a, hlt⟩⟩
              · have hidx_eq : idx = ⟨e, hem⟩ := Fin.ext (by dsimp only; omega)
                subst hidx_eq; exact absurd hF he_notF }
  · have he_inF : inv.core.hcsr.arcAt ⟨e, hem⟩ ∈ F := hmemF.mpr hsat0
    have he_fresh : ∀ k < cT, st.mem (c.candBase + k) ≠ e := by
      intro k hk heq
      obtain ⟨_, ⟨j, hj, hqj⟩ | ⟨_, hlt⟩⟩ := (inv.hcand_iff ⟨e, hem⟩).mp ⟨k, hk, heq⟩
      · have hsrc_eq : (inv.core.hcsr.arcAt ⟨e, hem⟩).1.1 = u.1 := hsrc_e
        rw [hsrc_eq, ← inv.hu_eq] at hqj
        have := inv.core.hq_inj j qH (by have := inv.hqH_lt; omega) inv.hqH_lt hqj; omega
      · dsimp only at hlt; omega
    have hcT_lt : cT < m := inv.core.cT_lt_of_fresh ⟨e, hem⟩ he_fresh
    obtain ⟨hres_s, hst_s⟩ := hev_sat hsat0 hcT_lt
    rw [hres_s, hst_s]
    dsimp only
    obtain ⟨core', hpre, harc_eq, hq_old, hlay_old, hcand_old, hcand_new⟩ :=
      inv.core.push_cand hcm ⟨e, hem⟩ he_fresh
    have hsat := hcm.hsat; have hls := hcm.hls; have hc := hcm.hc
    refine ⟨rfl, le_rfl, ?_, hq_old⟩
    refine
      { core := core'
        hqH_lt := inv.hqH_lt
        hu_eq := (hq_old qH inv.hqH_lt).trans inv.hu_eq
        hcH_le := by have := inv.hcH_le; omega
        he_range := ⟨by have := inv.he_range.1; omega, by omega,
          inv.he_range.2.2.1.trans (hpre _ (by rw [csrFwdOff_addr]; have := u.2; omega)).symm,
          inv.he_range.2.2.2.trans (hpre _ (by rw [csrFwdOff_addr]; have := u.2; omega)).symm⟩
        hseed_sub := fun w hw => by rw [hlay_old w]; exact inv.hseed_sub w hw
        hpopped := fun k hk w hr => by
          have hqk := hq_old k (by have := inv.hqH_lt; omega)
          rw [hlay_old w]; exact inv.hpopped k hk w (by convert hr using 1; exact Fin.ext hqk.symm)
        hfwd_unsat := fun idx hidx hge hlt hnotF => by
          rw [harc_eq ⟨idx, hidx⟩] at hnotF ⊢; rw [hlay_old]
          by_cases hidx_lt : idx < e
          · exact inv.hfwd_unsat idx hidx hge hidx_lt hnotF
          · have hidx_eq : idx = e := by omega
            subst hidx_eq; exact absurd he_inF hnotF
        hcand_iff := fun idx => by
          rw [harc_eq idx]
          have hiff := inv.hcand_iff idx
          constructor
          · rintro ⟨k, hk, heq⟩
            by_cases hkc : k < cT
            · rw [hcand_old k hkc] at heq
              obtain ⟨hF, hor⟩ := hiff.mp ⟨k, hkc, heq⟩
              refine ⟨hF, hor.imp (fun ⟨j, hj, hqj⟩ =>
                ⟨j, hj, (hq_old j (by have := inv.hqH_lt; omega)).trans hqj⟩)
                (fun ⟨a, b⟩ => ⟨a, by omega⟩)⟩
            · have hk' : k = cT := by omega
              subst hk'; rw [hcand_new] at heq
              have hidx_eq : idx = ⟨e, hem⟩ := Fin.ext heq.symm
              subst hidx_eq; exact ⟨he_inF, Or.inr ⟨inv.he_range.1, Nat.lt_succ_self _⟩⟩
          · rintro ⟨hF, ⟨j, hj, hqj⟩ | ⟨a, b⟩⟩
            · rw [hq_old j (by have := inv.hqH_lt; omega)] at hqj
              obtain ⟨k, hk, heq⟩ := hiff.mpr ⟨hF, Or.inl ⟨j, hj, hqj⟩⟩
              exact ⟨k, by omega, (hcand_old k hk).trans heq⟩
            · by_cases hlt : idx.1 < e
              · obtain ⟨k, hk, heq⟩ := hiff.mpr ⟨hF, Or.inr ⟨a, hlt⟩⟩
                exact ⟨k, by omega, (hcand_old k hk).trans heq⟩
              · have hidx_eq : idx.1 = e := by omega
                exact ⟨cT, Nat.lt_succ_self _, hcand_new.trans hidx_eq.symm⟩
        hcand_done := fun k hk he' => by
          have hck := hcand_old k (by have := inv.hcH_le; omega)
          have he'' : st.mem (c.candBase + k) < m := hck ▸ he'
          have hdst_eq : (core'.hcsr.arcAt ⟨_, he'⟩).2 =
              (inv.core.hcsr.arcAt ⟨st.mem (c.candBase + k), he''⟩).2 := by
            rw [harc_eq]; congr 2; exact Fin.ext hck
          rw [hdst_eq, hlay_old]; exact inv.hcand_done k hk he'' }

private theorem sweepRevStep_preserves {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : SweepCtx} (hcm : SweepCtxMatch G s t c) {F : Finset (Fin n × Fin n)}
    {round qH jStart jEnd j qT cH cT : ℕ} {u : Fin n} {st : Memory.State}
    (inv : SweepRevInv G s t c F round qH jStart jEnd j qT cH cT u st.mem) (hj_lt : j < jEnd) :
    let d := ((c, (round, jEnd)), (j, qT))
    let res := (Memory.spec 0).clientResult st (sweepRevStep d)
    let st' := (Memory.spec 0).clientState st (sweepRevStep d)
    res.1 = j + 1 ∧ qT ≤ res.2 ∧
    SweepRevInv G s t c F round qH jStart jEnd (j + 1) res.2 cH cT u st'.mem ∧
    (∀ k < qT, st'.mem (c.qBase + k) = st.mem (c.qBase + k)) := by
  dsimp only
  set m := (arcSet G).card
  have hjE_le : jEnd ≤ m :=
    (inv.hj_range.2.2.2 ▸ csr_revOff_mono_le inv.core.hcsr u.2 le_rfl).trans
      (by rw [inv.core.hcsr.hrev_end])
  have hjm : j < m := by omega
  set e := st.mem (csrRevArcBase n + j)
  have hem : e < m := inv.core.hcsr.hrevArc_lt j hjm
  have hdst_e : st.mem (csrArcDstBase n m + e) = u.1 :=
    (inv.core.hcsr.hrev_range u j hjm).mp
      ⟨inv.hj_range.2.2.1 ▸ inv.hj_range.1, inv.hj_range.2.2.2 ▸ hj_lt⟩
  have hsrc_lt : st.mem (csrArcSrcBase n m + e) < n := (inv.core.hcsr.harc_lt e hem).1
  set w : Fin n := ⟨st.mem (csrArcSrcBase n m + e), hsrc_lt⟩
  have harc_e : inv.core.hcsr.arcAt ⟨e, hem⟩ = (w, u) := Prod.ext rfl (Fin.ext hdst_e)
  have hu_in : u ∈ sweepVertSetFlow G F s (round - 1) :=
    inv.core.hmarked_sub u ((inv.core.hq_iff u).mpr ⟨qH, inv.hqH_lt, inv.hu_eq⟩)
  have hm : c.m = m := hcm.hm
  obtain ⟨hev_new, hev_seen, hev_unsat⟩ :=
    sweepRevStep_eval (c := c) (r := round) (jE := jEnd) (j := j) (qT := qT) (st := st)
      (by rw [hcm.hn, hm]; exact hem)
  rw [hcm.hn, hm] at hev_new hev_seen
  rw [hcm.hn] at hev_unsat
  have hmemF : inv.core.hcsr.arcAt ⟨e, hem⟩ ∈ F ↔ st.mem (c.satBase + e) ≠ 0 := by
    have hf := inv.core.hflow
    simpa [hf] using inv.core.hcsr.mem_flowSet_iff c.satBase ⟨e, hem⟩
  by_cases hsat : st.mem (c.satBase + e) ≠ 0
  · have he_inF : inv.core.hcsr.arcAt ⟨e, hem⟩ ∈ F := hmemF.mpr hsat
    have hw_in : w ∈ sweepVertSetFlow G F s (round - 1) :=
      sweepVertSetFlow_closed G F s (round - 1) hu_in
        (resRelFlow_iff.mpr (Or.inr (harc_e ▸ he_inF)))
    by_cases hlw0 : st.mem (c.layerBase + st.mem (csrArcSrcBase n m + e)) = 0
    · have hqT_lt : qT < n := inv.core.qT_lt_of_unmarked (v := w) hlw0
      obtain ⟨hres_s, hst_s⟩ := hev_new hsat hsrc_lt hlw0 hqT_lt
      rw [hres_s, hst_s]
      dsimp only
      obtain ⟨core', hpre, harc_eq, hq_old, _, hcand_old, hlay_eq, hlay_pres⟩ :=
        inv.core.push_vertex hcm (v := w) hlw0 hw_in (deg_pos_of_arcSrc inv.core.hcsr hem)
      have hsat' := hcm.hsat; have hls := hcm.hls
      refine ⟨rfl, Nat.le_succ _, ?_, hq_old⟩
      refine
        { core := core'
          hqH_lt := by have := inv.hqH_lt; omega
          hu_eq := (hq_old qH inv.hqH_lt).trans inv.hu_eq
          hcH_le := inv.hcH_le
          hj_range := ⟨by have := inv.hj_range.1; omega, by omega,
            inv.hj_range.2.2.1.trans (hpre _ (by rw [(csrRev_addrs n).1]; have := u.2; omega)).symm,
            inv.hj_range.2.2.2.trans (hpre _ (by rw [(csrRev_addrs n).1]; have := u.2; omega)).symm⟩
          hseed_sub := fun z hz => by have h0 := inv.hseed_sub z hz; rw [hlay_pres z h0]; exact h0
          hpopped := fun k hk z hr => by
            have hqk := hq_old k (by have := inv.hqH_lt; omega)
            have hpos := inv.hpopped k hk z (by convert hr using 1; exact Fin.ext hqk.symm)
            rw [hlay_pres z hpos]; exact hpos
          hfwd_done := fun z hadj hnotF => by
            have hpos := inv.hfwd_done z hadj hnotF; rw [hlay_pres z hpos]; exact hpos
          hrev_sat := fun jj hjj hge hlt he' hF => by
            have hrev_eq := hpre (csrRevArcBase n + jj) (by simp only [csrRev_addrs]; omega)
            have he'' : st.mem (csrRevArcBase n + jj) < m := hrev_eq ▸ he'
            have harc' : core'.hcsr.arcAt ⟨_, he'⟩ =
                inv.core.hcsr.arcAt ⟨st.mem (csrRevArcBase n + jj), he''⟩ := by
              rw [harc_eq]; congr 1; exact Fin.ext hrev_eq
            rw [harc'] at hF ⊢
            by_cases hjj_lt : jj < j
            · have hpos := inv.hrev_sat jj hjj hge hjj_lt he'' hF
              rw [hlay_pres _ hpos]; exact hpos
            · have hjj_eq : jj = j := by omega
              subst hjj_eq
              have hsrc_eq : (inv.core.hcsr.arcAt ⟨st.mem (csrRevArcBase n + jj), he''⟩).1 = w :=
                congrArg Prod.fst harc_e
              rw [hsrc_eq, hlay_eq w, ite_eq_left rfl]; exact core'.hcap
          hcand_iff := fun idx => by
            rw [harc_eq idx]
            have hiff := inv.hcand_iff idx
            constructor
            · rintro ⟨k, hk, heq⟩
              rw [hcand_old k hk] at heq
              obtain ⟨hF, r, hr, hqr⟩ := hiff.mp ⟨k, hk, heq⟩
              exact ⟨hF, r, hr, (hq_old r (by have := inv.hqH_lt; omega)).trans hqr⟩
            · rintro ⟨hF, r, hr, hqr⟩
              rw [hq_old r (by have := inv.hqH_lt; omega)] at hqr
              obtain ⟨k, hk, heq⟩ := hiff.mpr ⟨hF, r, hr, hqr⟩
              exact ⟨k, hk, (hcand_old k hk).trans heq⟩
          hcand_done := fun k hk he' => by
            have hck := hcand_old k (by have := inv.hcH_le; omega)
            have he'' : st.mem (c.candBase + k) < m := hck ▸ he'
            have hpos := inv.hcand_done k hk he''
            have hdst_eq : (core'.hcsr.arcAt ⟨_, he'⟩).2 =
                (inv.core.hcsr.arcAt ⟨st.mem (c.candBase + k), he''⟩).2 := by
              rw [harc_eq]; congr 2; exact Fin.ext hck
            rw [hdst_eq, hlay_pres _ hpos]; exact hpos }
    · have hw_pos : 0 < st.mem (c.layerBase + w.1) := Nat.pos_of_ne_zero hlw0
      obtain ⟨hres_s, hst_s⟩ := hev_seen hsat hsrc_lt hlw0
      rw [hres_s, hst_s]
      dsimp only
      refine ⟨rfl, le_rfl, ?_, fun _ _ => rfl⟩
      refine
        { inv with
          hj_range := ⟨by have := inv.hj_range.1; omega, by omega, inv.hj_range.2.2.1,
            inv.hj_range.2.2.2⟩
          hrev_sat := fun jj hjj hge hlt he' hF => by
            by_cases hjj_lt : jj < j
            · exact inv.hrev_sat jj hjj hge hjj_lt he' hF
            · have hjj_eq : jj = j := by omega
              subst hjj_eq
              have hsrc_eq : (inv.core.hcsr.arcAt ⟨st.mem (csrRevArcBase n + jj), he'⟩).1 = w :=
                congrArg Prod.fst harc_e
              rw [hsrc_eq]; exact hw_pos }
  · obtain ⟨hres_s, hst_s⟩ := hev_unsat (not_not.mp hsat)
    rw [hres_s, hst_s]
    dsimp only
    have he_notF : inv.core.hcsr.arcAt ⟨e, hem⟩ ∉ F := hmemF.not.mpr hsat
    refine ⟨rfl, le_rfl, ?_, fun _ _ => rfl⟩
    refine
      { inv with
        hj_range := ⟨by have := inv.hj_range.1; omega, by omega, inv.hj_range.2.2.1,
          inv.hj_range.2.2.2⟩
        hrev_sat := fun jj hjj hge hlt he' hF => by
          by_cases hjj_lt : jj < j
          · exact inv.hrev_sat jj hjj hge hjj_lt he' hF
          · have hjj_eq : jj = j := by omega
            subst hjj_eq; exact absurd hF he_notF }

/-- Generic exit theorem for a countdown `boundedWhile` loop (`idx x < bound d`). -/
theorem boundedWhile_range_exit {δ σ : Type}
    (idx : σ → ℕ) (bound : δ → ℕ)
    (body : δ × σ → Memory.Prog σ) (d : δ) (I : σ → Memory.State → Prop)
    (hstep : ∀ a s, I a s → idx a < bound d →
      idx ((Memory.spec 0).clientResult s (body (d, a))) = idx a + 1 ∧
      I ((Memory.spec 0).clientResult s (body (d, a)))
        ((Memory.spec 0).clientState s (body (d, a))))
    (fuel : ℕ) (a : σ) (s : Memory.State) (hi : I a s) (hfuel : bound d - idx a ≤ fuel) :
    let res := (Memory.spec 0).clientResult s
      (boundedWhile (fun d x => idx x < bound d) body d fuel a)
    let s' := (Memory.spec 0).clientState s
      (boundedWhile (fun d x => idx x < bound d) body d fuel a)
    ¬ idx res < bound d ∧ I res s' := by
  induction fuel generalizing a s with
  | zero =>
    unfold boundedWhile; rw [clientResult_pure, clientState_pure]; exact ⟨by omega, hi⟩
  | succ fuel ih =>
    unfold boundedWhile
    split_ifs with hg
    · rw [clientResult_bind, clientState_bind]
      obtain ⟨hinc, hi'⟩ := hstep a s hi hg
      exact ih _ _ hi' (by omega)
    · rw [clientResult_pure, clientState_pure]; exact ⟨hg, hi⟩

/-- Full `sweepBfsStep` specification: preserves `SweepBfsInv`, increments `qH` by `1`, and drops
the amortized potential by at least `memoryCost + 2`. -/
private theorem sweepBfsStep_spec {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : SweepCtx} (hcm : SweepCtxMatch G s t c) {F : Finset (Fin n × Fin n)}
    {round qH qT cH cT : ℕ} {st : Memory.State}
    (inv : SweepBfsInv G s t c F round qH qT cH cT st.mem) (hqH_lt : qH < qT) :
    let d := ((c, round), (qH, (qT, cT)))
    let res := (Memory.spec 0).clientResult st (sweepBfsStep d)
    let st' := (Memory.spec 0).clientState st (sweepBfsStep d)
    res.1 = qH + 1 ∧
    SweepBfsInv G s t c F round (qH + 1) res.2.1 cH res.2.2 st'.mem ∧
    memoryCost (sweepBfsStep d) st + 2 + sweepPot c (qH + 1) cH st'.mem ≤
      sweepPot c qH cH st.mem := by
  set m := (arcSet G).card
  set u : Fin n := ⟨st.mem (c.qBase + qH), inv.core.hq_lt qH hqH_lt⟩
  set eS := st.mem (csrFwdOffBase + u.1)
  set eE := st.mem (csrFwdOffBase + (u.1 + 1))
  set jS := st.mem (csrRevOffBase n + u.1)
  set jE := st.mem (csrRevOffBase n + (u.1 + 1))
  have heS_le_eE : eS ≤ eE := inv.core.hcsr.hfwd_mono u.1 u.2
  have heE_le_m : eE ≤ m :=
    (csr_fwdOff_mono_le inv.core.hcsr u.2 le_rfl).trans (by rw [inv.core.hcsr.hfwd_end])
  have hjS_le_jE : jS ≤ jE := inv.core.hcsr.hrev_mono u.1 u.2
  have hjE_le_m : jE ≤ m :=
    (csr_revOff_mono_le inv.core.hcsr u.2 le_rfl).trans (by rw [inv.core.hcsr.hrev_end])
  have hfwd0 : SweepFwdInv G s t c F round qH eS eE eS qT cH cT u st.mem :=
    { core := inv.core
      hqH_lt := hqH_lt
      hu_eq := rfl
      hcH_le := inv.hcH_le
      he_range := ⟨le_rfl, heS_le_eE, rfl, rfl⟩
      hseed_sub := inv.hseed_sub
      hpopped := inv.hpopped
      hfwd_unsat := fun _ _ h1 h2 _ => by omega
      hcand_iff := fun idx => by
        rw [inv.hcand_iff idx]
        exact ⟨fun ⟨hF, h⟩ => ⟨hF, Or.inl h⟩,
          fun ⟨hF, hor⟩ => hor.elim (fun h => ⟨hF, h⟩) fun ⟨h1, h2⟩ => by omega⟩
      hcand_done := inv.hcand_done }
  set fwdProg := sweepFwdLoop ((c, (round, eE)), (eS, (qT, cT)))
  set r1 := (Memory.spec 0).clientResult st fwdProg
  set st1 := (Memory.spec 0).clientState st fwdProg
  have hfwd_exit : r1.1 = eE ∧
      SweepFwdInv G s t c F round qH eS eE eE r1.2.1 cH r1.2.2 u st1.mem ∧
      (∀ k < qT, st1.mem (c.qBase + k) = st.mem (c.qBase + k)) := by
    have hrun := boundedWhile_range_exit Prod.fst (fun p : SweepCtx × (ℕ × ℕ) => p.2.2)
      sweepFwdStep (c, (round, eE))
      (fun a s' => SweepFwdInv G s t c F round qH eS eE a.1 a.2.1 cH a.2.2 u s'.mem ∧
        qT ≤ a.2.1 ∧ ∀ k < qT, s'.mem (c.qBase + k) = st.mem (c.qBase + k))
      (fun a s' ⟨ha_inv, hqT_a, hq_pres⟩ hlt => by
        rcases a with ⟨e0, ⟨q0, c0⟩⟩
        obtain ⟨hinc, hq_le, ha', hq_p⟩ := sweepFwdStep_preserves hcm ha_inv hlt
        exact ⟨hinc, hinc ▸ ha', hqT_a.trans hq_le,
          fun k hk => (hq_p k (by omega)).trans (hq_pres k hk)⟩)
      eE (eS, (qT, cT)) st ⟨hfwd0, le_rfl, fun _ _ => rfl⟩ (Nat.sub_le eE eS)
    have hcond : eS ≤ eE ∧ eE ≤ c.m := ⟨heS_le_eE, hcm.hm ▸ heE_le_m⟩
    have hres_eq : r1 = (Memory.spec 0).clientResult st
        (boundedWhile (fun d x => x.1 < d.2.2) sweepFwdStep (c, (round, eE)) eE
          (eS, (qT, cT))) := by
      dsimp only [r1, fwdProg]; rw [sweepFwdLoop_of_bounds hcond]
    have hst_eq : st1 = (Memory.spec 0).clientState st
        (boundedWhile (fun d x => x.1 < d.2.2) sweepFwdStep (c, (round, eE)) eE
          (eS, (qT, cT))) := by
      dsimp only [st1, fwdProg]; rw [sweepFwdLoop_of_bounds hcond]
    rw [hres_eq, hst_eq]
    have heq := le_antisymm hrun.2.1.he_range.2.1 (Nat.le_of_not_lt hrun.1)
    have hfin := hrun.2.1
    rw [heq] at hfin
    exact ⟨heq, hfin, hrun.2.2.2⟩
  obtain ⟨_, hfwd_end, hq_pres1⟩ := hfwd_exit
  have hpre1 : ∀ a < c.layerBase, st1.mem a = st.mem a := fun a ha =>
    preservesAt_sweepFwdLoop ⟨hcm.hn ▸ hcm.hq, hcm.hn ▸ hcm.hc⟩ (Or.inl ha) st
  have hjS1 : st1.mem (csrRevOffBase n + u.1) = jS :=
    hpre1 _ (by simp only [csrRev_addrs]; have := u.2; have := hcm.hsat; have := hcm.hls; omega)
  have hjE1 : st1.mem (csrRevOffBase n + (u.1 + 1)) = jE :=
    hpre1 _ (by simp only [csrRev_addrs]; have := u.2; have := hcm.hsat; have := hcm.hls; omega)
  have hrev0 : SweepRevInv G s t c F round qH jS jE jS r1.2.1 cH r1.2.2 u st1.mem :=
    { core := hfwd_end.core
      hqH_lt := hfwd_end.hqH_lt
      hu_eq := hfwd_end.hu_eq
      hcH_le := hfwd_end.hcH_le
      hj_range := ⟨le_rfl, hjS_le_jE, hjS1.symm, hjE1.symm⟩
      hseed_sub := hfwd_end.hseed_sub
      hpopped := hfwd_end.hpopped
      hfwd_done := fun v hadj hnotF => by
        obtain ⟨idx, hidx, hsrc, hdst⟩ := hfwd_end.core.hcsr.harc_surj u v hadj
        have hrange := (hfwd_end.core.hcsr.hfwd_range u idx hidx).mpr hsrc
        rw [← hfwd_end.he_range.2.2.1, ← hfwd_end.he_range.2.2.2] at hrange
        have harc_uv : hfwd_end.core.hcsr.arcAt ⟨idx, hidx⟩ = (u, v) :=
          Prod.ext (Fin.ext hsrc) (Fin.ext hdst)
        simpa [harc_uv] using hfwd_end.hfwd_unsat idx hidx hrange.1 hrange.2 (harc_uv ▸ hnotF)
      hrev_sat := fun _ _ h1 h2 _ _ => by omega
      hcand_iff := fun idx => by
        rw [hfwd_end.hcand_iff idx]
        constructor
        · rintro ⟨hF, ⟨k, hk, hqk⟩ | ⟨h1, h2⟩⟩
          · exact ⟨hF, k, by omega, hqk⟩
          · have hsrc := (hfwd_end.core.hcsr.hfwd_range u idx.1 idx.2).mp
              ⟨hfwd_end.he_range.2.2.1 ▸ h1, hfwd_end.he_range.2.2.2 ▸ h2⟩
            exact ⟨hF, qH, Nat.lt_succ_self _, hfwd_end.hu_eq.trans hsrc.symm⟩
        · rintro ⟨hF, k, hk, hqk⟩
          by_cases hkl : k < qH
          · exact ⟨hF, Or.inl ⟨k, hkl, hqk⟩⟩
          · have hk' : k = qH := by omega
            subst hk'; rw [hfwd_end.hu_eq] at hqk
            have hr := (hfwd_end.core.hcsr.hfwd_range u idx.1 idx.2).mpr hqk.symm
            exact ⟨hF, Or.inr ⟨hfwd_end.he_range.2.2.1.symm ▸ hr.1,
              hfwd_end.he_range.2.2.2.symm ▸ hr.2⟩⟩
      hcand_done := hfwd_end.hcand_done }
  set revProg := sweepRevLoop ((c, (round, jE)), (jS, r1.2.1))
  set r2 := (Memory.spec 0).clientResult st1 revProg
  set st2 := (Memory.spec 0).clientState st1 revProg
  have hrev_exit : r2.1 = jE ∧
      SweepRevInv G s t c F round qH jS jE jE r2.2 cH r1.2.2 u st2.mem ∧
      (∀ k < r1.2.1, st2.mem (c.qBase + k) = st1.mem (c.qBase + k)) := by
    have hrun := boundedWhile_range_exit Prod.fst (fun p : SweepCtx × (ℕ × ℕ) => p.2.2)
      sweepRevStep (c, (round, jE))
      (fun a s' => SweepRevInv G s t c F round qH jS jE a.1 a.2 cH r1.2.2 u s'.mem ∧
        r1.2.1 ≤ a.2 ∧ ∀ k < r1.2.1, s'.mem (c.qBase + k) = st1.mem (c.qBase + k))
      (fun a s' ⟨ha_inv, hqT_a, hq_pres⟩ hlt => by
        rcases a with ⟨j0, q0⟩
        obtain ⟨hinc, hq_le, ha', hq_p⟩ := sweepRevStep_preserves hcm ha_inv hlt
        exact ⟨hinc, hinc ▸ ha', hqT_a.trans hq_le,
          fun k hk => (hq_p k (by omega)).trans (hq_pres k hk)⟩)
      jE (jS, r1.2.1) st1 ⟨hrev0, le_rfl, fun _ _ => rfl⟩ (Nat.sub_le jE jS)
    have hcond : jS ≤ jE ∧ jE ≤ c.m := ⟨hjS_le_jE, hcm.hm ▸ hjE_le_m⟩
    have hres_eq : r2 = (Memory.spec 0).clientResult st1
        (boundedWhile (fun d x => x.1 < d.2.2) sweepRevStep (c, (round, jE)) jE (jS, r1.2.1)) := by
      dsimp only [r2, revProg]; rw [sweepRevLoop_of_bounds hcond]
    have hst_eq : st2 = (Memory.spec 0).clientState st1
        (boundedWhile (fun d x => x.1 < d.2.2) sweepRevStep (c, (round, jE)) jE (jS, r1.2.1)) := by
      dsimp only [st2, revProg]; rw [sweepRevLoop_of_bounds hcond]
    rw [hres_eq, hst_eq]
    have heq := le_antisymm hrun.2.1.hj_range.2.1 (Nat.le_of_not_lt hrun.1)
    have hfin := hrun.2.1
    rw [heq] at hfin
    exact ⟨heq, hfin, hrun.2.2.2⟩
  obtain ⟨_, hrev_end, hq_pres2⟩ := hrev_exit
  have hpre2 : ∀ a < c.layerBase, st2.mem a = st1.mem a := fun a ha =>
    preservesAt_sweepRevLoop (hcm.hn ▸ hcm.hq) (Or.inl ha) st1
  obtain ⟨hst_raw, hres_raw, hcost_raw⟩ :=
    sweepBfsStep_of_lt (c := c) (r := round) (qH := qH) (qT := qT) (cT := cT) (st := st)
      (hcm.hn ▸ u.2)
  rw [hcm.hn] at hst_raw hres_raw hcost_raw
  have hst_step : (Memory.spec 0).clientState st (sweepBfsStep ((c, round), (qH, (qT, cT)))) =
      st2 := by
    rw [hst_raw]; change (Memory.spec 0).clientState st1 (sweepRevLoop ((c, (round,
      st1.mem (csrRevOffBase n + (u.1 + 1)))), (st1.mem (csrRevOffBase n + u.1), r1.2.1))) = st2
    rw [hjS1, hjE1]
  have hres_step : (Memory.spec 0).clientResult st (sweepBfsStep ((c, round), (qH, (qT, cT)))) =
      (qH + 1, (r2.2, r1.2.2)) := by
    rw [hres_raw]
    change (qH + 1, (((Memory.spec 0).clientResult st1 (sweepRevLoop
      ((c, (round, st1.mem (csrRevOffBase n + (u.1 + 1)))),
       (st1.mem (csrRevOffBase n + u.1), r1.2.1)))).2, r1.2.2)) = _
    rw [hjS1, hjE1]
  have hinv' : SweepBfsInv G s t c F round (qH + 1) r2.2 cH r1.2.2 st2.mem :=
    { core := hrev_end.core
      hqH_le := hrev_end.hqH_lt
      hcH_le := hrev_end.hcH_le
      hseed_sub := hrev_end.hseed_sub
      hpopped := fun k hk v hrel => by
        by_cases hkl : k < qH
        · exact hrev_end.hpopped k hkl v hrel
        · have hk' : k = qH := by omega
          subst hk'
          have hveq : (⟨st2.mem (c.qBase + k), hrev_end.core.hq_lt k
              (by have := hrev_end.hqH_lt; omega)⟩ : Fin n) = u :=
            Fin.ext hrev_end.hu_eq
          rw [hveq, resRelFlow_iff] at hrel
          rcases hrel with ⟨hadj, hnotF⟩ | hinF
          · exact hrev_end.hfwd_done v hadj hnotF
          · have hadj : G.Adj v u := mem_arcSet.mp (by
              have := hrev_end.core.hcsr.flowSet_subset_arcSet c.satBase
              rw [hrev_end.core.hflow] at this; exact this hinF)
            obtain ⟨idx, hidx, hsrc, hdst⟩ := hrev_end.core.hcsr.harc_surj v u hadj
            obtain ⟨jj, hjj, hrev_jj⟩ := hrev_end.core.hcsr.hrevArc_surj idx hidx
            have hrange := (hrev_end.core.hcsr.hrev_range u jj hjj).mpr (by rw [hrev_jj, hdst])
            rw [← hrev_end.hj_range.2.2.1, ← hrev_end.hj_range.2.2.2] at hrange
            have he' : st2.mem (csrRevArcBase n + jj) < m := hrev_jj.symm ▸ hidx
            have harc_vu : hrev_end.core.hcsr.arcAt ⟨st2.mem (csrRevArcBase n + jj), he'⟩ =
                (v, u) := by
              apply Prod.ext <;> apply Fin.ext
              · rw [CSRValid.arcAt_fst_val]; dsimp only; rw [hrev_jj, hsrc]
              · rw [CSRValid.arcAt_snd_val]; dsimp only; rw [hrev_jj, hdst]
            simpa [harc_vu] using hrev_end.hrev_sat jj hjj hrange.1 hrange.2 he' (harc_vu ▸ hinF)
      hcand_iff := hrev_end.hcand_iff
      hcand_done := hrev_end.hcand_done }
  have hcost : memoryCost (sweepBfsStep ((c, round), (qH, (qT, cT)))) st ≤
      5 + 5 * (eE - eS) + 6 * (jE - jS) := by
    rw [hcost_raw]
    have hc1 : memoryCost fwdProg st ≤ 5 * (eE - eS) :=
      memoryCost_sweepFwdLoop_le ((c, (round, eE)), (eS, (qT, cT))) st
    have hc2 : memoryCost revProg st1 ≤ 6 * (jE - jS) :=
      memoryCost_sweepRevLoop_le ((c, (round, jE)), (jS, r1.2.1)) st1
    change 5 + memoryCost fwdProg st +
      memoryCost (sweepRevLoop ((c, (round, st1.mem (csrRevOffBase n + (u.1 + 1)))),
        (st1.mem (csrRevOffBase n + u.1), r1.2.1))) st1 ≤ _
    rw [hjS1, hjE1]
    change 5 + memoryCost fwdProg st + memoryCost revProg st1 ≤ _
    omega
  have hpot_eq : sweepRemDegPot c (qH + 1) st2.mem = sweepRemDegPot c (qH + 1) st.mem :=
    sweepRemDegPot_congr
      (fun k hk => (hq_pres2 k (by have := hfwd_end.hqH_lt; omega)).trans (hq_pres1 k (by omega)))
      (fun a ha1 ha2 =>
        (hpre2 a (by have := hcm.hn; have := hcm.hsat; have := hcm.hls; omega)).trans
          (hpre1 a (by have := hcm.hn; have := hcm.hsat; have := hcm.hls; omega)))
  have hdrop := sweepRemDegPot_succ (c := c) (qH := qH) (mem := st.mem) (hcm.hn ▸ u.2)
    (fun k hk heq => by have := inv.core.hq_inj k qH (by omega) hqH_lt heq; omega)
  have hdeg_eq : sweepDeg c st.mem (st.mem (c.qBase + qH)) = (eE - eS) + (jE - jS) := by
    unfold sweepDeg; rw [hcm.hn]
  have hpot_le : memoryCost (sweepBfsStep ((c, round), (qH, (qT, cT)))) st + 2 +
      sweepPot c (qH + 1) cH st2.mem ≤ sweepPot c qH cH st.mem := by
    unfold sweepPot; rw [hpot_eq, hdrop, hdeg_eq]
    by_cases hq0 : qH = 0
    · simp only [hq0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hcost ⊢
      have : 5 + 5 * (eE - eS) + 6 * (jE - jS) + 2 ≤ 13 * ((eE - eS) + (jE - jS)) + 7 := by omega
      omega
    · have hdeg1 : 1 ≤ (eE - eS) + (jE - jS) := by
        rw [← hdeg_eq]; exact inv.core.hq_deg qH (by omega) hqH_lt
      simp only [hq0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have : 5 + 5 * (eE - eS) + 6 * (jE - jS) + 2 ≤ 13 * ((eE - eS) + (jE - jS)) := by omega
      omega
  dsimp only
  rw [hres_step, hst_step]
  exact ⟨rfl, hinv', hpot_le⟩

/-- Full inner BFS loop specification: closes the marked set to `sweepVertSetFlow G F s (round - 1)`
and drops `sweepPot` by at least `memoryCost + 2` whenever `qH < qT` on entry. -/
theorem sweepBfsLoop_spec {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {s t : Fin n} {c : SweepCtx} (hcm : SweepCtxMatch G s t c) {F : Finset (Fin n × Fin n)}
    (hF_sub : F ⊆ arcSet G) {round qH qT cH cT : ℕ} {st : Memory.State}
    (inv : SweepBfsInv G s t c F round qH qT cH cT st.mem) (hqH_lt : qH < qT) :
    let prog := boundedWhile (fun _ a => a.1 < a.2.1) sweepBfsStep (c, round) c.n (qH, (qT, cT))
    let res := (Memory.spec 0).clientResult st prog
    let st' := (Memory.spec 0).clientState st prog
    res.1 = res.2.1 ∧
    SweepBfsInv G s t c F round res.1 res.2.1 cH res.2.2 st'.mem ∧
    (∀ v : Fin n, 0 < st'.mem (c.layerBase + v.1) ↔ v ∈ sweepVertSetFlow G F s (round - 1)) ∧
    memoryCost prog st + 2 + sweepPot c res.1 cH st'.mem ≤ sweepPot c qH cH st.mem := by
  have hgen : ∀ (fuel : ℕ) (a : ℕ × (ℕ × ℕ)) (s0 : Memory.State),
      SweepBfsInv G s t c F round a.1 a.2.1 cH a.2.2 s0.mem → n - a.1 ≤ fuel →
      let prog := boundedWhile (fun _ x => x.1 < x.2.1) sweepBfsStep (c, round) fuel a
      let res := (Memory.spec 0).clientResult s0 prog
      let s1 := (Memory.spec 0).clientState s0 prog
      res.1 = res.2.1 ∧
      SweepBfsInv G s t c F round res.1 res.2.1 cH res.2.2 s1.mem ∧
      memoryCost prog s0 + (if a.1 < a.2.1 then 2 else 0) + sweepPot c res.1 cH s1.mem ≤
        sweepPot c a.1 cH s0.mem := by
    intro fuel
    induction fuel with
    | zero =>
      intro a s0 ha hfuel
      have h1 := ha.core.hqT_le; have h2 := ha.hqH_le
      dsimp only
      unfold boundedWhile; rw [clientResult_pure, clientState_pure, memoryCost_pure]
      have hnot : ¬ a.1 < a.2.1 := by omega
      simp only [hnot, ↓reduceIte]; exact ⟨by omega, ha, by omega⟩
    | succ fuel ih =>
      intro ⟨qH0, ⟨qT0, cT0⟩⟩ s0 ha hfuel
      dsimp only at ha hfuel ⊢
      unfold boundedWhile
      split_ifs with hlt
      · rw [clientResult_bind, clientState_bind, memoryCost_bind']
        obtain ⟨hinc, ha', hdrop⟩ := sweepBfsStep_spec hcm ha hlt
        set a1 := (Memory.spec 0).clientResult s0 (sweepBfsStep ((c, round), (qH0, (qT0, cT0))))
        set s1 := (Memory.spec 0).clientState s0 (sweepBfsStep ((c, round), (qH0, (qT0, cT0))))
        obtain ⟨heq, ha_end, hcost_tail⟩ := ih a1 s1 (hinc ▸ ha') (by omega)
        rw [hinc] at hcost_tail; exact ⟨heq, ha_end, by omega⟩
      · rw [clientResult_pure, clientState_pure, memoryCost_pure]
        dsimp only at hlt ⊢
        have h2 := ha.hqH_le; exact ⟨by omega, ha, by omega⟩
  obtain ⟨heq, hinv_end, hcost⟩ := hgen c.n (qH, (qT, cT)) st inv (by rw [hcm.hn]; omega)
  simp only [hqH_lt, ↓reduceIte] at hcost
  set prog := boundedWhile (fun _ a => a.1 < a.2.1) sweepBfsStep (c, round) c.n (qH, (qT, cT))
  set res := (Memory.spec 0).clientResult st prog
  set st' := (Memory.spec 0).clientState st prog
  have hmarked : ∀ v : Fin n, 0 < st'.mem (c.layerBase + v.1) ↔
      v ∈ sweepVertSetFlow G F s (round - 1) := fun v => by
    constructor
    · exact hinv_end.core.hmarked_sub v
    · intro hv
      rw [← resClosureFlow_sweepSeedSet hF_sub s hinv_end.core.hcap] at hv
      let M : Finset (Fin n) := Finset.univ.filter fun w => 0 < st'.mem (c.layerBase + w.1)
      have hsub : resClosureFlow G F (sweepSeedSet G F s round) ⊆ M :=
        resClosureFlow_subset_of_closed
          (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv_end.hseed_sub w hw⟩)
          (fun u hu w hr => by
            obtain ⟨k, hk, hqk⟩ := (hinv_end.core.hq_iff u).mp (Finset.mem_filter.mp hu).2
            have hpos := hinv_end.hpopped k (heq.symm ▸ hk) w
              (by convert hr using 1; exact Fin.ext hqk)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
      exact (Finset.mem_filter.mp (hsub hv)).2
  exact ⟨heq, hinv_end, hmarked, hcost⟩

end Papers.arxiv_2303_07290
