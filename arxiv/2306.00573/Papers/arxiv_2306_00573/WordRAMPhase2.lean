module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Maneth, Helmut Seidl, "Checking
   in Polynomial Time whether or not a Regular Tree Language is Deterministic Top-Down",
   arXiv:2306.00573, https://arxiv.org/abs/2306.00573. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00573.WordRAMPhase1
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Correctness and Time Bound for Word-RAM Phase 2 (BFS Queue & Conflict Seeds)

Defines the parallel BFS queue and visited-table invariant `QueueInv`, verifies the `enqueueCode`
subroutine, and proves the exact `Cslib.WordRAM.ExecWithin` specification for `phase2Seed`,
which enqueues all conflict seeds `ConflictSeed S` (`T₀`) in `O(m² (a + 1))` Word-RAM instructions.

## Main definitions

* `Papers.arxiv_2306_00573.QueueInv`: invariant linking the visited array `vis` and the parallel
  BFS queue arrays `qA, qB, qC`.

## Main results

* `Papers.arxiv_2306_00573.enqueueCode_spec`: enqueuing an in-bounds `ConflictClosure` triple
  maintains `QueueInv` in `≤ 34` instructions.
* `Papers.arxiv_2306_00573.phase2Seed_spec`: Phase 2 enqueues all triples of `ConflictSeed S`.
-/

public section

namespace Papers.arxiv_2306_00573

open Cslib.WordRAM WordRAMReg

/-! ### Phase 2 structured Word-RAM code -/

/-- Enqueue `(rCandA, rCandB, rCandC)` into `(vis, qA, qB, qC)` if not yet visited. -/
@[expose] def enqueueCode : Code .standard 36 := ram[
  rTmp1 ← rCandA * rN;
  rTmp1 ← rTmp1 + rCandB;
  rTmp1 ← rTmp1 * rN1;
  rTmp1 ← rTmp1 + rCandC;
  rTmp1 ← rVisBase + rTmp1;
  rTmp2 ← *rTmp1;
  if rTmp2 = rZero then [
    *rTmp1 ← rOne;
    rTmp2 ← rQABase + rQTail;
    *rTmp2 ← rCandA;
    rTmp2 ← rQBBase + rQTail;
    *rTmp2 ← rCandB;
    rTmp2 ← rQCBase + rQTail;
    *rTmp2 ← rCandC;
    rQTail ← rQTail + rOne
  ] else [
    rTmp2 ← rTmp2
  ]
]

/-- Innermost `(j)` loop body for Phase 2 (`ConflictSeed` `T₀`). -/
@[expose] def seedPosBody : Code .standard 36 := ram[
  rTmp1 ← rOffS + rThree;
  rTmp1 ← rTmp1 + rJ;
  rTmp2 ← *rTmp1;
  rTmp1 ← rCur * rA;
  rTmp1 ← rTmp1 + rJ;
  rTmp1 ← rTmp1 * rN;
  rTmp1 ← rTmp1 + rTmp2;
  rTmp1 ← rRepBase + rTmp1;
  rCandC ← *rTmp1;
  ⟪enqueueCode⟫;
  rJ ← rJ + rOne
]

/-- Middle `(s)` loop body for Phase 2. -/
@[expose] def seedPairBody : Code .standard 36 := ram[
  rTmp1 ← rActBase + rS;
  rTmp2 ← *rTmp1;
  if rTmp2 = rOne then [
    rTmp1 ← rOffBase + rS;
    rOffS ← *rTmp1;
    rTmp1 ← *rOffR;
    rTmp2 ← *rOffS;
    if rTmp1 = rTmp2 then [
      rTmp1 ← rOffR + rTwo;
      rCandA ← *rTmp1;
      rTmp1 ← rOffS + rTwo;
      rCandB ← *rTmp1;
      rJ ← #0;
      while rJ < rArity do [ ⟪seedPosBody⟫ ]
    ] else [
      rTmp1 ← rTmp1
    ]
  ] else [
    rTmp1 ← rTmp1
  ];
  rS ← rS + rOne
]

/-- Outer `(r)` loop body for Phase 2. -/
@[expose] def seedOuterBody : Code .standard 36 := ram[
  rTmp1 ← rActBase + rCur;
  rTmp2 ← *rTmp1;
  if rTmp2 = rOne then [
    rTmp1 ← rOffBase + rCur;
    rOffR ← *rTmp1;
    rTmp1 ← rOffR + rOne;
    rArity ← *rTmp1;
    if rArity < rTwo then [
      rTmp1 ← rTmp1
    ] else [
      rS ← #0;
      while rS < rM do [ ⟪seedPairBody⟫ ]
    ]
  ] else [
    rTmp1 ← rTmp1
  ];
  rCur ← rCur + rOne
]

/-- **Phase 2**: Seed the BFS queue and visited table with all triples in `ConflictSeed` (`T₀`). -/
@[expose] def phase2Seed : Code .standard 36 := ram[
  rQHead ← #0;
  rQTail ← #0;
  rCur ← #0;
  while rCur < rM do [ ⟪seedOuterBody⟫ ]
]

/-! ### Queue and visited-table invariant for Phases 2–4 -/

/-- Invariant on the visited table `vis[0 .. N - 1]` and parallel BFS queue arrays
`qA, qB, qC[0 .. rQTail - 1]`. -/
structure QueueInv (S : SparseDBA) (y : Data 36) : Prop where
  /-- Queue head never exceeds tail. -/
  head_le_tail : y.regs rQHead ≤ y.regs rQTail
  /-- Queue tail never exceeds `N = n * n * (n + 1)`. -/
  tail_le : y.regs rQTail ≤ S.tripleCount
  /-- Every queued triple satisfies `q < n, q' < n, q'' ≤ n`. -/
  entry_bounds : ∀ idx < y.regs rQTail,
    y.mem (S.qABase + idx) < S.numStates ∧
    y.mem (S.qBBase + idx) < S.numStates ∧
    y.mem (S.qCBase + idx) ≤ S.numStates
  /-- Every queued triple lies in `ConflictClosure S`. -/
  entry_closure : ∀ idx < y.regs rQTail,
    S.ConflictClosure (y.mem (S.qABase + idx)) (y.mem (S.qBBase + idx)) (y.mem (S.qCBase + idx))
  /-- Queued triples have pairwise distinct flattened indices. -/
  entry_nodup : ∀ idx₁ < y.regs rQTail, ∀ idx₂ < y.regs rQTail,
    S.tripleIdx (y.mem (S.qABase + idx₁)) (y.mem (S.qBBase + idx₁)) (y.mem (S.qCBase + idx₁)) =
    S.tripleIdx (y.mem (S.qABase + idx₂)) (y.mem (S.qBBase + idx₂)) (y.mem (S.qCBase + idx₂)) →
    idx₁ = idx₂
  /-- `vis` holds `0` or `1` on every valid triple index. -/
  vis_le_one : ∀ q < S.numStates, ∀ q' < S.numStates, ∀ q'' ≤ S.numStates,
    y.mem (S.visBase + S.tripleIdx q q' q'') ≤ 1
  /-- `vis[tripleIdx q q' q''] = 1` iff `(q, q', q'')` appears in the queue. -/
  vis_iff : ∀ q < S.numStates, ∀ q' < S.numStates, ∀ q'' ≤ S.numStates,
    y.mem (S.visBase + S.tripleIdx q q' q'') = 1 ↔
      ∃ idx < y.regs rQTail,
        y.mem (S.qABase + idx) = q ∧
        y.mem (S.qBBase + idx) = q' ∧
        y.mem (S.qCBase + idx) = q''

/-- Whenever an unvisited valid triple exists, `y.regs rQTail < S.tripleCount`. -/
private theorem QueueInv.tail_lt_of_unvisited {S : SparseDBA} {y : Data 36} (hq : QueueInv S y)
    {q q' q'' : ℕ} (hq1 : q < S.numStates) (hq2 : q' < S.numStates) (hq3 : q'' ≤ S.numStates)
    (hunvis : y.mem (S.visBase + S.tripleIdx q q' q'') = 0) :
    y.regs rQTail < S.tripleCount := by
  let f : Fin (y.regs rQTail) → Fin S.tripleCount := fun i =>
    have hb := hq.entry_bounds i.val i.isLt
    ⟨S.tripleIdx (y.mem (S.qABase + i.val)) (y.mem (S.qBBase + i.val))
      (y.mem (S.qCBase + i.val)), S.tripleIdx_lt hb.1 hb.2.1 hb.2.2⟩
  have hfinj : Function.Injective f := fun i₁ i₂ heq =>
    Fin.ext (hq.entry_nodup i₁.val i₁.isLt i₂.val i₂.isLt (congrArg Fin.val heq))
  let target : Fin S.tripleCount := ⟨S.tripleIdx q q' q'', S.tripleIdx_lt hq1 hq2 hq3⟩
  have hnotmem : target ∉ Finset.univ.image f := by
    intro hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    have hb := hq.entry_bounds i.val i.isLt
    obtain ⟨e1, e2, e3⟩ := S.tripleIdx_inj hb.2.1 hq2 hb.2.2 hq3 (congrArg Fin.val hi)
    have h1 := (hq.vis_iff q hq1 q' hq2 q'' hq3).mpr ⟨i.val, i.isLt, e1, e2, e3⟩
    omega
  have hssub : Finset.univ.image f ⊂ (Finset.univ : Finset (Fin S.tripleCount)) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun heq => hnotmem (heq ▸ Finset.mem_univ target)⟩
  have hlt := Finset.card_lt_card hssub
  rw [Finset.card_image_of_injective _ hfinj] at hlt
  have h1 : (Finset.univ : Finset (Fin (y.regs rQTail))).card = y.regs rQTail :=
    Fintype.card_fin _
  have h2 : (Finset.univ : Finset (Fin S.tripleCount)).card = S.tripleCount :=
    Fintype.card_fin _
  omega

/-- Preserving registers `rQHead`, `rQTail`, and memory `≥ S.visBase` preserves `QueueInv`. -/
theorem QueueInv.of_eq {S : SparseDBA} {y y' : Data 36} (hq : QueueInv S y)
    (hh : y'.regs rQHead = y.regs rQHead) (ht : y'.regs rQTail = y.regs rQTail)
    (hm : ∀ a, S.visBase ≤ a → y'.mem a = y.mem a) : QueueInv S y' where
  head_le_tail := hh ▸ ht ▸ hq.head_le_tail
  tail_le := ht ▸ hq.tail_le
  entry_bounds idx hidx := by
    rw [ht] at hidx
    rw [hm _ (by simp only [SparseDBA.qABase_eq_visBase_add]; omega),
      hm _ (by simp only [SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add]; omega),
      hm _ (by simp only [SparseDBA.qCBase_eq_qBBase_add, SparseDBA.qBBase_eq_qABase_add,
        SparseDBA.qABase_eq_visBase_add]; omega)]
    exact hq.entry_bounds idx hidx
  entry_closure idx hidx := by
    rw [ht] at hidx
    rw [hm _ (by simp only [SparseDBA.qABase_eq_visBase_add]; omega),
      hm _ (by simp only [SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add]; omega),
      hm _ (by simp only [SparseDBA.qCBase_eq_qBBase_add, SparseDBA.qBBase_eq_qABase_add,
        SparseDBA.qABase_eq_visBase_add]; omega)]
    exact hq.entry_closure idx hidx
  entry_nodup idx₁ h1 idx₂ h2 heq := by
    rw [ht] at h1 h2
    rw [hm _ (by simp only [SparseDBA.qABase_eq_visBase_add]; omega),
      hm _ (by simp only [SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add]; omega),
      hm _ (by simp only [SparseDBA.qCBase_eq_qBBase_add, SparseDBA.qBBase_eq_qABase_add,
        SparseDBA.qABase_eq_visBase_add]; omega),
      hm _ (by simp only [SparseDBA.qABase_eq_visBase_add]; omega),
      hm _ (by simp only [SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add]; omega),
      hm _ (by simp only [SparseDBA.qCBase_eq_qBBase_add, SparseDBA.qBBase_eq_qABase_add,
        SparseDBA.qABase_eq_visBase_add]; omega)] at heq
    exact hq.entry_nodup idx₁ h1 idx₂ h2 heq
  vis_le_one q hq1 q' hq2 q'' hq3 := by
    rw [hm _ (by omega)]; exact hq.vis_le_one q hq1 q' hq2 q'' hq3
  vis_iff q hq1 q' hq2 q'' hq3 := by
    rw [hm _ (by omega), hq.vis_iff q hq1 q' hq2 q'' hq3, ht]
    constructor <;> rintro ⟨idx, hidx, e1, e2, e3⟩ <;> refine ⟨idx, hidx, ?_, ?_, ?_⟩
    · rwa [hm _ (by simp only [SparseDBA.qABase_eq_visBase_add]; omega)]
    · rwa [hm _ (by simp only [SparseDBA.qBBase_eq_qABase_add,
      SparseDBA.qABase_eq_visBase_add]; omega)]
    · rwa [hm _ (by simp only [SparseDBA.qCBase_eq_qBBase_add, SparseDBA.qBBase_eq_qABase_add,
      SparseDBA.qABase_eq_visBase_add]; omega)]
    · rwa [hm _ (by simp only [SparseDBA.qABase_eq_visBase_add]; omega)] at e1
    · rwa [hm _ (by simp only [SparseDBA.qBBase_eq_qABase_add,
      SparseDBA.qABase_eq_visBase_add]; omega)] at e2
    · rwa [hm _ (by simp only [SparseDBA.qCBase_eq_qBBase_add, SparseDBA.qBBase_eq_qABase_add,
      SparseDBA.qABase_eq_visBase_add]; omega)] at e3

/-- **Enqueue subroutine specification**: inserts `(rCandA, rCandB, rCandC)` into
`(vis, qA, qB, qC)` within `18` instructions if unvisited, preserving `BaseRegs`, all memory
`< S.visBase`, all existing queue entries, `QueueInv`, and monotonicity of `vis`. -/
theorem enqueueCode_spec (S : SparseDBA) {w : ℕ} (hw : logWidth 6 S.inputSize ≤ w)
    {x : Data 36} (hb : BaseRegs S x) (hq : QueueInv S x)
    (ha : x.regs rCandA < S.numStates) (hb' : x.regs rCandB < S.numStates)
    (hc' : x.regs rCandC ≤ S.numStates)
    (hcl : S.ConflictClosure (x.regs rCandA) (x.regs rCandB) (x.regs rCandC)) :
    ∃ y, ExecWithin w enqueueCode x y 18 ∧
      BaseRegs S y ∧ QueueInv S y ∧
      (∀ i, i ≠ rTmp1 → i ≠ rTmp2 → i ≠ rQTail → y.regs i = x.regs i) ∧
      x.regs rQTail ≤ y.regs rQTail ∧
      (∀ a < S.visBase, y.mem a = x.mem a) ∧
      (∀ idx < x.regs rQTail,
        y.mem (S.qABase + idx) = x.mem (S.qABase + idx) ∧
        y.mem (S.qBBase + idx) = x.mem (S.qBBase + idx) ∧
        y.mem (S.qCBase + idx) = x.mem (S.qCBase + idx)) ∧
      (∀ q < S.numStates, ∀ q' < S.numStates, ∀ q'' ≤ S.numStates,
        x.mem (S.visBase + S.tripleIdx q q' q'') = 1 →
        y.mem (S.visBase + S.tripleIdx q q' q'') = 1) ∧
      y.mem (S.visBase + S.tripleIdx (x.regs rCandA) (x.regs rCandB) (x.regs rCandC)) = 1 := by
  have hfit : ∀ v ≤ S.finalFrontier, Fits w v := fun _ hv => S.fits_of_le_finalFrontier hw hv
  set a := x.regs rCandA with ha_def
  set b := x.regs rCandB with hb_def
  set c := x.regs rCandC with hc_def
  set t := x.regs rQTail with ht_def
  have hidx_lt : S.tripleIdx a b c < S.tripleCount := S.tripleIdx_lt ha hb' hc'
  have han : a * S.numStates + b ≤ S.finalFrontier := by
    have h1 : a * S.numStates + b ≤ (a * S.numStates + b) * (S.numStates + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    simp only [SparseDBA.tripleIdx_eq_add] at hidx_lt
    simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
      SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
      SparseDBA.visBase_eq_repBase_add]; omega
  have hvis_addr : S.visBase + ((a * S.numStates + b) * (S.numStates + 1) + c) ≤
      S.finalFrontier := by
    simp only [SparseDBA.tripleIdx_eq_add] at hidx_lt
    simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
      SparseDBA.qBBase_eq_qABase_add,
      SparseDBA.qABase_eq_visBase_add]; omega
  refine WP.exists_execWithin ?_
  unfold enqueueCode
  wram_exec [hb.n_eq, hb.n1_eq, hb.vis_eq, hb.zero_eq, hb.one_eq, hb.qA_eq, hb.qB_eq, hb.qC_eq,
    ← ha_def, ← hb_def, ← hc_def, ← ht_def,
    fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
  · -- Unvisited branch (`vis[idx] = 0`)
    have ht_lt : t < S.tripleCount := hq.tail_lt_of_unvisited ha hb' hc' hc
    have hqA_addr : S.qABase + t < S.qBBase := by simp only [SparseDBA.qBBase_eq_qABase_add]; omega
    have hqB_addr : S.qBBase + t < S.qCBase := by simp only [SparseDBA.qCBase_eq_qBBase_add]; omega
    have hqC_addr : S.qCBase + t < S.finalFrontier := by
      simp only [SparseDBA.finalFrontier_eq_qCBase_add]; omega
    have hv_addr : S.visBase + S.tripleIdx a b c < S.qABase := by
      simp only [SparseDBA.qABase_eq_visBase_add]; omega
    have htail_le : t + 1 ≤ S.tripleCount := ht_lt
    -- Helper: addresses of the 4 writes are mutually distinct
    have hne_vA : S.visBase + S.tripleIdx a b c ≠ S.qABase + t := by omega
    have hne_vB : S.visBase + S.tripleIdx a b c ≠ S.qBBase + t := by
      simp only [SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add] at *; omega
    have hne_vC : S.visBase + S.tripleIdx a b c ≠ S.qCBase + t := by
      simp only [SparseDBA.qCBase_eq_qBBase_add, SparseDBA.qBBase_eq_qABase_add,
        SparseDBA.qABase_eq_visBase_add] at *; omega
    have hne_AB : S.qABase + t ≠ S.qBBase + t := by
      simp only [SparseDBA.qBBase_eq_qABase_add]; omega
    have hne_AC : S.qABase + t ≠ S.qCBase + t := by
      simp only [SparseDBA.qCBase_eq_qBBase_add, SparseDBA.qBBase_eq_qABase_add]; omega
    have hne_BC : S.qBBase + t ≠ S.qCBase + t := by
      simp only [SparseDBA.qCBase_eq_qBBase_add]; omega
    let m' : ℕ → ℕ :=
      Function.update (Function.update (Function.update (Function.update x.mem
        (S.visBase + ((a * S.numStates + b) * (S.numStates + 1) + c)) 1)
        (S.qABase + t) a) (S.qBBase + t) b) (S.qCBase + t) c
    have hmem_pres : ∀ addr < S.visBase, m' addr = x.mem addr := by
      intro addr haddr
      simp only [m']
      rw [Function.update_of_ne (by
        simp only [SparseDBA.qCBase_eq_qBBase_add, SparseDBA.qBBase_eq_qABase_add,
          SparseDBA.qABase_eq_visBase_add]; omega),
        Function.update_of_ne (by simp only [SparseDBA.qBBase_eq_qABase_add,
          SparseDBA.qABase_eq_visBase_add]; omega),
        Function.update_of_ne (by simp only [SparseDBA.qABase_eq_visBase_add]; omega),
        Function.update_of_ne (by omega)]
    have hmem_old : ∀ idx < t,
        m' (S.qABase + idx) = x.mem (S.qABase + idx) ∧
        m' (S.qBBase + idx) = x.mem (S.qBBase + idx) ∧
        m' (S.qCBase + idx) = x.mem (S.qCBase + idx) := by
      intro idx hidx
      simp only [m']
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by simp only [SparseDBA.qCBase_eq_qBBase_add,
        SparseDBA.qBBase_eq_qABase_add]; omega),
          Function.update_of_ne (by simp only [SparseDBA.qBBase_eq_qABase_add]; omega),
          Function.update_of_ne (by omega),
          Function.update_of_ne (by
            simp only [SparseDBA.qABase_eq_visBase_add,
              SparseDBA.tripleIdx_eq_add] at hv_addr ⊢; omega)]
      · rw [Function.update_of_ne (by simp only [SparseDBA.qCBase_eq_qBBase_add]; omega),
          Function.update_of_ne (by omega),
          Function.update_of_ne (by simp only [SparseDBA.qBBase_eq_qABase_add]; omega),
          Function.update_of_ne (by
            simp only [SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
              SparseDBA.tripleIdx_eq_add] at hv_addr ⊢
            omega)]
      · rw [Function.update_of_ne (by omega),
          Function.update_of_ne (by simp only [SparseDBA.qCBase_eq_qBBase_add]; omega),
          Function.update_of_ne (by simp only [SparseDBA.qCBase_eq_qBBase_add,
            SparseDBA.qBBase_eq_qABase_add]; omega),
          Function.update_of_ne (by
            simp only [SparseDBA.qCBase_eq_qBBase_add, SparseDBA.qBBase_eq_qABase_add,
              SparseDBA.qABase_eq_visBase_add,
              SparseDBA.tripleIdx_eq_add] at hv_addr ⊢; omega)]
    have hmem_new : m' (S.qABase + t) = a ∧ m' (S.qBBase + t) = b ∧ m' (S.qCBase + t) = c := by
      simp only [m']
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.update_of_ne hne_AC, Function.update_of_ne hne_AB, Function.update_self]
      · rw [Function.update_of_ne hne_BC, Function.update_self]
      · rw [Function.update_self]
    have hmem_vis : ∀ q < S.numStates, ∀ q' < S.numStates, ∀ q'' ≤ S.numStates,
        m' (S.visBase + S.tripleIdx q q' q'') =
        if S.tripleIdx q q' q'' = S.tripleIdx a b c then 1
        else x.mem (S.visBase + S.tripleIdx q q' q'') := by
      intro q hq1 q' hq2 q'' hq3
      have hlt_q := S.tripleIdx_lt hq1 hq2 hq3
      simp only [m']
      rw [Function.update_of_ne (by
        simp only [SparseDBA.qCBase_eq_qBBase_add, SparseDBA.qBBase_eq_qABase_add,
          SparseDBA.qABase_eq_visBase_add]; omega),
        Function.update_of_ne (by simp only [SparseDBA.qBBase_eq_qABase_add,
          SparseDBA.qABase_eq_visBase_add]; omega),
        Function.update_of_ne (by simp only [SparseDBA.qABase_eq_visBase_add]; omega)]
      by_cases heq : S.tripleIdx q q' q'' = S.tripleIdx a b c
      · simp only [heq, ↓reduceIte]
        have hEq : S.visBase + S.tripleIdx a b c =
            S.visBase + ((a * S.numStates + b) * (S.numStates + 1) + c) := rfl
        rw [hEq, Function.update_self]
      · simp only [heq, ↓reduceIte]
        exact Function.update_of_ne (by simp only [SparseDBA.tripleIdx_eq_add] at heq ⊢; omega) _ _
    refine ⟨hb.of_regs_eq (fun i hi => by
        have h1 : i ≠ rQTail := fun h => absurd (h ▸ hi) (by decide)
        have h2 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
        have h3 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
        wram_simp [h1, h2, h3]),
      ?_, fun i h1 h2 h3 => by wram_simp [h1, h2, h3], by wram_simp; omega, ?_, ?_, ?_, ?_⟩
    · -- `QueueInv`
      refine ⟨by wram_simp; have := hq.head_le_tail; omega, by wram_simp; exact htail_le,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro idx hidx
        wram_simp at hidx
        change m' (S.qABase + idx) < S.numStates ∧ m' (S.qBBase + idx) < S.numStates ∧
          m' (S.qCBase + idx) ≤ S.numStates
        by_cases hlt' : idx < t
        · obtain ⟨e1, e2, e3⟩ := hmem_old idx hlt'
          simpa [e1, e2, e3] using hq.entry_bounds idx hlt'
        · have heq : idx = t := by omega
          subst heq
          simpa [hmem_new.1, hmem_new.2.1, hmem_new.2.2] using And.intro ha (And.intro hb' hc')
      · intro idx hidx
        wram_simp at hidx
        change S.ConflictClosure (m' (S.qABase + idx)) (m' (S.qBBase + idx)) (m' (S.qCBase + idx))
        by_cases hlt' : idx < t
        · obtain ⟨e1, e2, e3⟩ := hmem_old idx hlt'
          simpa [e1, e2, e3] using hq.entry_closure idx hlt'
        · have heq : idx = t := by omega
          subst heq
          simpa [hmem_new.1, hmem_new.2.1, hmem_new.2.2] using hcl
      · intro idx₁ h1 idx₂ h2 heq
        wram_simp at h1 h2
        change S.tripleIdx (m' (S.qABase + idx₁)) (m' (S.qBBase + idx₁)) (m' (S.qCBase + idx₁)) =
          S.tripleIdx (m' (S.qABase + idx₂)) (m' (S.qBBase + idx₂)) (m' (S.qCBase + idx₂)) at heq
        by_cases h1lt : idx₁ < t <;> by_cases h2lt : idx₂ < t
        · obtain ⟨a1, b1, c1⟩ := hmem_old idx₁ h1lt
          obtain ⟨a2, b2, c2⟩ := hmem_old idx₂ h2lt
          exact hq.entry_nodup idx₁ h1lt idx₂ h2lt (by simpa [a1, b1, c1, a2, b2, c2] using heq)
        · have heq2 : idx₂ = t := by omega
          subst heq2
          obtain ⟨a1, b1, c1⟩ := hmem_old idx₁ h1lt
          rw [a1, b1, c1, hmem_new.1, hmem_new.2.1, hmem_new.2.2] at heq
          have hb1 := hq.entry_bounds idx₁ h1lt
          obtain ⟨e1, e2, e3⟩ := S.tripleIdx_inj hb1.2.1 hb' hb1.2.2 hc' heq
          have hv1 := (hq.vis_iff a ha b hb' c hc').mpr ⟨idx₁, h1lt, e1, e2, e3⟩
          simp only [SparseDBA.tripleIdx_eq_add] at hv1
          omega
        · have heq1 : idx₁ = t := by omega
          subst heq1
          obtain ⟨a2, b2, c2⟩ := hmem_old idx₂ h2lt
          rw [hmem_new.1, hmem_new.2.1, hmem_new.2.2, a2, b2, c2] at heq
          have hb2 := hq.entry_bounds idx₂ h2lt
          obtain ⟨e1, e2, e3⟩ := S.tripleIdx_inj hb' hb2.2.1 hc' hb2.2.2 heq
          have hv1 := (hq.vis_iff a ha b hb' c hc').mpr ⟨idx₂, h2lt, e1.symm, e2.symm, e3.symm⟩
          simp only [SparseDBA.tripleIdx_eq_add] at hv1
          omega
        · omega
      · intro q hq1 q' hq2 q'' hq3
        change m' (S.visBase + S.tripleIdx q q' q'') ≤ 1
        rw [hmem_vis q hq1 q' hq2 q'' hq3]
        split_ifs
        · exact le_rfl
        · exact hq.vis_le_one q hq1 q' hq2 q'' hq3
      · intro q hq1 q' hq2 q'' hq3
        wram_simp
        change m' (S.visBase + S.tripleIdx q q' q'') = 1 ↔
          ∃ idx < t + 1, m' (S.qABase + idx) = q ∧ m' (S.qBBase + idx) = q' ∧
            m' (S.qCBase + idx) = q''
        rw [hmem_vis q hq1 q' hq2 q'' hq3]
        by_cases heq : S.tripleIdx q q' q'' = S.tripleIdx a b c
        · simp only [heq, ↓reduceIte]
          obtain ⟨rfl, rfl, rfl⟩ := S.tripleIdx_inj hq2 hb' hq3 hc' heq
          exact ⟨fun _ => ⟨t, by omega, hmem_new.1, hmem_new.2.1, hmem_new.2.2⟩, fun _ => trivial⟩
        · simp only [heq, ↓reduceIte, hq.vis_iff q hq1 q' hq2 q'' hq3]
          constructor
          · rintro ⟨idx, hidx, e1, e2, e3⟩
            obtain ⟨a1, b1, c1⟩ := hmem_old idx hidx
            exact ⟨idx, by omega, a1.trans e1, b1.trans e2, c1.trans e3⟩
          · rintro ⟨idx, hidx, e1, e2, e3⟩
            by_cases hlt' : idx < t
            · obtain ⟨a1, b1, c1⟩ := hmem_old idx hlt'
              exact ⟨idx, hlt', a1.symm.trans e1, b1.symm.trans e2, c1.symm.trans e3⟩
            · have heqt : idx = t := by omega
              subst heqt
              rw [hmem_new.1] at e1; rw [hmem_new.2.1] at e2; rw [hmem_new.2.2] at e3
              exact False.elim (heq (by rw [e1, e2, e3]))
    · intro addr haddr; exact hmem_pres addr haddr
    · intro idx hidx; exact hmem_old idx hidx
    · intro q hq1 q' hq2 q'' hq3 hx1
      change m' (S.visBase + S.tripleIdx q q' q'') = 1
      rw [hmem_vis q hq1 q' hq2 q'' hq3]
      split_ifs
      · rfl
      · exact hx1
    · change m' (S.visBase + S.tripleIdx a b c) = 1
      rw [hmem_vis a ha b hb' c hc']; simp only [↓reduceIte]
  · -- Already visited branch (`vis[idx] ≠ 0`, hence `= 1`)
    have hone : x.mem (S.visBase + S.tripleIdx a b c) = 1 := by
      have hle := hq.vis_le_one a ha b hb' c hc'
      simp only [SparseDBA.tripleIdx_eq_add] at hle ⊢
      omega
    refine ⟨hb.of_regs_eq (fun i hi => by
        have h1 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
        have h2 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
        wram_simp [h1, h2]),
      hq.of_eq (by wram_simp) (by wram_simp) (fun _ _ => rfl),
      fun i h1 h2 _ => by wram_simp [h1, h2], le_rfl,
      fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
      fun _ _ _ _ _ _ h => h, hone⟩
  all_goals (
    apply hfit
    have ht_lt : t < S.tripleCount := hq.tail_lt_of_unvisited ha hb' hc' ‹_›
    simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
      SparseDBA.qBBase_eq_qABase_add,
      SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add] at *
    omega)

/-! ### Phase 2: Seeding `ConflictSeed` (`T₀`) -/

/-- **Phase 2 specification**: populates the BFS queue and visited table with all seed triples in
`ConflictSeed S` (`T₀`), in `O(m² (a + 1))` steps. -/
theorem phase2Seed_spec (S : SparseDBA) {w : ℕ} (hw : logWidth 6 S.inputSize ≤ w)
    {x : Data 36} (hb : BaseRegs S x) (hin : InputMem S x.mem) (hoff : OffsetMem S x.mem)
    (hact : ActiveMem S x.mem) (hrep : ReplaceMem S x.mem) (hvis0 : ZeroVis S x.mem) :
    ∃ y, ExecWithin w phase2Seed x y
        (S.transitions.length *
          (S.transitions.length * (S.maxTransArity * 30 + 24) + 18) + 8) ∧
      BaseRegs S y ∧ InputMem S y.mem ∧ OffsetMem S y.mem ∧
      ActiveMem S y.mem ∧ ReplaceMem S y.mem ∧ QueueInv S y ∧
      y.regs rQHead = 0 ∧
      (∀ q q' q'', S.ConflictSeed q q' q'' →
        q < S.numStates ∧ q' < S.numStates ∧ q'' ≤ S.numStates ∧
        y.mem (S.visBase + S.tripleIdx q q' q'') = 1) := by
  have hfit : ∀ v ≤ S.finalFrontier, Fits w v := fun _ hv => S.fits_of_le_finalFrontier hw hv
  -- Helper: a seed predicate restricted to pairs `(r', s')` already scanned
  let SeedUpTo (rLim : ℕ) (q q' q'' : ℕ) : Prop :=
    ∃ (r s : ℕ) (_ : r < rLim) (hr : r < S.transitions.length) (hs : s < S.transitions.length),
      S.isActive S.transitions[r] = true ∧ S.isActive S.transitions[s] = true ∧
      S.transitions[r].sym = S.transitions[s].sym ∧ 2 ≤ S.transitions[r].lhs.length ∧
      ∃ (j : ℕ) (_ : j < S.transitions[r].lhs.length) (_ : j < S.transitions[s].lhs.length),
        q = S.transitions[r].rhs ∧ q' = S.transitions[s].rhs ∧
        q'' = S.replaceState r j S.transitions[s].lhs[j]
  refine WP.exists_execWithin ?_
  unfold phase2Seed
  wram_exec [fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
  refine WP.name fun x0 hx0 => ?_
  have hx0_mem : x0.mem = x.mem := by rw [hx0]; rfl
  let POut (rLim : ℕ) (z : Data 36) : Prop :=
    BaseRegs S z ∧ QueueInv S z ∧ z.regs rQHead = 0 ∧
    (∀ a < S.visBase, z.mem a = x.mem a) ∧
    (∀ q q' q'', SeedUpTo rLim q q' q'' →
      z.mem (S.visBase + S.tripleIdx q q' q'') = 1)
  obtain ⟨y, hy, hPy, _⟩ := ExecWithin.loop_count
    (w := w) (B := .standard) (body := seedOuterBody) (x := x0)
    (index := rCur) (limit := rM) (N := S.transitions.length)
    (T := S.transitions.length * (S.maxTransArity * 30 + 24) + 16) POut
    (fun z hz => hz.1.m_eq)
    (fun z hz hrlt => by
      obtain ⟨hzb, hzq, hzh0, hzpre, hzseed⟩ := hz
      set r := z.regs rCur with hr_def
      have hzin : InputMem S z.mem := hin.of_eq_below fun a ha =>
        hzpre a (by
          simp only [SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
            SparseDBA.actBase_eq_reachBase_add,
          SparseDBA.reachBase_eq_offBase_add, SparseDBA.offBase_eq_length_add]; omega)
      have hzoff : OffsetMem S z.mem := hoff.of_eq_on fun a _ ha =>
        hzpre a (by simp only [SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
          SparseDBA.actBase_eq_reachBase_add]; omega)
      have hzact : ActiveMem S z.mem := hact.of_eq_on fun a _ ha =>
        hzpre a (by simp only [SparseDBA.visBase_eq_repBase_add]; omega)
      have hzrep : ReplaceMem S z.mem := fun r' hr' ha' j' hj' q' hq' => by
        rw [hzpre _ (by
          have := S.repIdx_lt hr' (Nat.lt_of_lt_of_le hj'
            (S.lhs_length_le_maxTransArity (List.getElem_mem hr'))) hq'
          simp only [SparseDBA.visBase_eq_repBase_add]; omega)]
        exact hrep r' hr' ha' j' hj' q' hq'
      have hwfr := S.wf_transitions _ (List.getElem_mem hrlt)
      have hlen_le : S.transitions[r].lhs.length ≤ S.maxTransArity :=
        S.lhs_length_le_maxTransArity (List.getElem_mem hrlt)
      have haddr_act : S.actBase + r ≤ S.finalFrontier := by
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
          SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
          SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add]; omega
      have haddr_off : S.offBase + r ≤ S.finalFrontier := by
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
          SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
          SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
          SparseDBA.actBase_eq_reachBase_add, SparseDBA.reachBase_eq_offBase_add]; omega
      have haddr_tr : S.transOffset r + 2 ≤ S.finalFrontier := by
        have := S.transOffset_add_le hrlt
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
          SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
          SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
          SparseDBA.actBase_eq_reachBase_add, SparseDBA.reachBase_eq_offBase_add,
          SparseDBA.offBase_eq_length_add]; omega
      have hr1_le : r + 1 ≤ S.finalFrontier := by
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
          SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
          SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
          SparseDBA.actBase_eq_reachBase_add, SparseDBA.reachBase_eq_offBase_add]; omega
      refine WP.exists_execWithin ?_
      unfold seedOuterBody
      wram_exec [hzb.act_eq, hzb.one_eq, hzb.off_eq, hzb.two_eq, ← hr_def, hzact r hrlt,
        hzoff r hrlt, hzin.arity hrlt, fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
      · -- `active[r] = 1` and `k[r] < 2`
        have hk_lt2 : S.transitions[r].lhs.length < 2 := ‹_›
        refine ⟨⟨hzb.of_regs_eq (fun i hi => by
            have h1 : i ≠ rCur := fun h => absurd (h ▸ hi) (by decide)
            have h2 : i ≠ rArity := fun h => absurd (h ▸ hi) (by decide)
            have h3 : i ≠ rOffR := fun h => absurd (h ▸ hi) (by decide)
            have h4 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
            have h5 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
            wram_simp [h1, h2, h3, h4, h5]),
          hzq.of_eq (by wram_simp) (by wram_simp) (fun _ _ => rfl),
          by wram_simp [hzh0], hzpre,
          fun q q' q'' ⟨r', s', hr'lt, hr'm, hs'm, h1, h2, h3, h4, rest⟩ => by
            by_cases hr'r : r' = r
            · subst hr'r; omega
            · exact hzseed q q' q'' ⟨r', s', by omega, hr'm, hs'm, h1, h2, h3, h4, rest⟩⟩,
          by wram_simp⟩
      · -- `active[r] = 1` and `2 ≤ k[r]`
        have hact_eq : (S.isActive S.transitions[r]).toNat = 1 := ‹_›
        have hk_ge2 : ¬ S.transitions[r].lhs.length < 2 := ‹_›
        have hact_r : S.isActive S.transitions[r] = true := by
          cases h : S.isActive S.transitions[r] <;> simp [h] at hact_eq; rfl
        have hk2 : 2 ≤ S.transitions[r].lhs.length := by omega
        refine WP.name fun z1 hz1 => ?_
        have hb1 : BaseRegs S z1 := hzb.of_regs_eq fun i hi => by
          rw [hz1]
          have h1 : i ≠ rS := fun h => absurd (h ▸ hi) (by decide)
          have h2 : i ≠ rArity := fun h => absurd (h ▸ hi) (by decide)
          have h3 : i ≠ rOffR := fun h => absurd (h ▸ hi) (by decide)
          have h4 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
          have h5 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
          wram_simp [h1, h2, h3, h4, h5]
        have hmem1 : z1.mem = z.mem := by rw [hz1]; rfl
        let PSeedS (sLim : ℕ) (u : Data 36) : Prop :=
          BaseRegs S u ∧ QueueInv S u ∧ u.regs rQHead = 0 ∧
          u.regs rCur = r ∧ u.regs rOffR = S.transOffset r ∧
          u.regs rArity = S.transitions[r].lhs.length ∧
          (∀ a < S.visBase, u.mem a = x.mem a) ∧
          (∀ q q' q'', SeedUpTo r q q' q'' →
            u.mem (S.visBase + S.tripleIdx q q' q'') = 1) ∧
          (∀ s' (hs' : s' < sLim), ∀ hs'm : s' < S.transitions.length,
            S.isActive S.transitions[s'] = true →
            S.transitions[r].sym = S.transitions[s'].sym →
            ∀ j (hj : j < S.transitions[r].lhs.length) (hjs : j < S.transitions[s'].lhs.length),
              u.mem (S.visBase + S.tripleIdx S.transitions[r].rhs S.transitions[s'].rhs
                (S.replaceState r j S.transitions[s'].lhs[j])) = 1)
        obtain ⟨z2, hz2, hPz2, _⟩ := ExecWithin.loop_count
          (w := w) (B := .standard) (body := seedPairBody) (x := z1)
          (index := rS) (limit := rM) (N := S.transitions.length)
          (T := S.maxTransArity * 30 + 22) PSeedS
          (fun u hu => hu.1.m_eq)
          (fun u hu hslt => by
            obtain ⟨hub, huq, huh0, hur, huoff, huar, hupre, huseed_prev, huseed_s⟩ := hu
            set s := u.regs rS with hs_def
            have huin : InputMem S u.mem := hin.of_eq_below fun a ha =>
              hupre a (by
                simp only [SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
                  SparseDBA.actBase_eq_reachBase_add,
                SparseDBA.reachBase_eq_offBase_add, SparseDBA.offBase_eq_length_add]; omega)
            have huoffM : OffsetMem S u.mem := hoff.of_eq_on fun a _ ha =>
              hupre a (by
                simp only [SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
                SparseDBA.actBase_eq_reachBase_add]; omega)
            have huactM : ActiveMem S u.mem := hact.of_eq_on fun a _ ha =>
              hupre a (by simp only [SparseDBA.visBase_eq_repBase_add]; omega)
            have hwfs := S.wf_transitions _ (List.getElem_mem hslt)
            have haddr_actS : S.actBase + s ≤ S.finalFrontier := by
              simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
                SparseDBA.qBBase_eq_qABase_add,
                SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add,
                SparseDBA.repBase_eq_actBase_add]; omega
            have haddr_offS : S.offBase + s ≤ S.finalFrontier := by
              simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
                SparseDBA.qBBase_eq_qABase_add,
                SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add,
                SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add,
                SparseDBA.reachBase_eq_offBase_add]; omega
            have haddr_trS : S.transOffset s + 2 ≤ S.finalFrontier := by
              have := S.transOffset_add_le hslt
              simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
                SparseDBA.qBBase_eq_qABase_add,
                SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add,
                SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add,
                SparseDBA.reachBase_eq_offBase_add, SparseDBA.offBase_eq_length_add]; omega
            have hs1_le : s + 1 ≤ S.finalFrontier := by
              simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
                SparseDBA.qBBase_eq_qABase_add,
                SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add,
                SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add,
                SparseDBA.reachBase_eq_offBase_add]; omega
            refine WP.exists_execWithin ?_
            unfold seedPairBody
            wram_exec [hub.act_eq, hub.one_eq, hub.off_eq, hub.two_eq, ← hs_def, huactM s hslt,
              huoffM s hslt, huoff, huin.sym hrlt, huin.sym hslt, huin.rhs hrlt, huin.rhs hslt,
              fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
            · -- `active[s] = 1` and `sym[r] = sym[s]`
              have hact_s_eq : (S.isActive S.transitions[s]).toNat = 1 := ‹_›
              have hsym_eq : S.transitions[r].sym = S.transitions[s].sym := ‹_›
              have hact_s : S.isActive S.transitions[s] = true := by
                cases h : S.isActive S.transitions[s] <;> simp [h] at hact_s_eq; rfl
              have hlen_sr : S.transitions[s].lhs.length = S.transitions[r].lhs.length := by
                rw [hwfs.2.1, hwfr.2.1]
                have hopt := congrArg (fun k => S.arities[k]?) hsym_eq.symm
                simp only [List.getElem?_eq_getElem hwfs.1, List.getElem?_eq_getElem hwfr.1,
                  Option.some.injEq] at hopt
                exact hopt
              refine WP.name fun u1 hu1 => ?_
              have hbu1 : BaseRegs S u1 := hub.of_regs_eq fun i hi => by
                rw [hu1]
                have h1 : i ≠ rJ := fun h => absurd (h ▸ hi) (by decide)
                have h2 : i ≠ rCandA := fun h => absurd (h ▸ hi) (by decide)
                have h3 : i ≠ rCandB := fun h => absurd (h ▸ hi) (by decide)
                have h4 : i ≠ rOffS := fun h => absurd (h ▸ hi) (by decide)
                have h5 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
                have h6 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
                wram_simp [h1, h2, h3, h4, h5, h6]
              have hmem_u1 : u1.mem = u.mem := by rw [hu1]; rfl
              let PSeedJ (jLim : ℕ) (v : Data 36) : Prop :=
                BaseRegs S v ∧ QueueInv S v ∧ v.regs rQHead = 0 ∧
                v.regs rCur = r ∧ v.regs rS = s ∧ v.regs rOffR = S.transOffset r ∧
                v.regs rOffS = S.transOffset s ∧ v.regs rArity = S.transitions[r].lhs.length ∧
                v.regs rCandA = S.transitions[r].rhs ∧ v.regs rCandB = S.transitions[s].rhs ∧
                (∀ a < S.visBase, v.mem a = x.mem a) ∧
                (∀ q q' q'', SeedUpTo r q q' q'' →
                  v.mem (S.visBase + S.tripleIdx q q' q'') = 1) ∧
                (∀ s' (hs' : s' < s), ∀ hs'm : s' < S.transitions.length,
                  S.isActive S.transitions[s'] = true →
                  S.transitions[r].sym = S.transitions[s'].sym →
                  ∀ j (hj : j < S.transitions[r].lhs.length)
                    (hjs : j < S.transitions[s'].lhs.length),
                    v.mem (S.visBase + S.tripleIdx S.transitions[r].rhs S.transitions[s'].rhs
                      (S.replaceState r j S.transitions[s'].lhs[j])) = 1) ∧
                (∀ j (hj : j < jLim), ∀ hjr : j < S.transitions[r].lhs.length,
                  ∀ hjs : j < S.transitions[s].lhs.length,
                    v.mem (S.visBase + S.tripleIdx S.transitions[r].rhs S.transitions[s].rhs
                      (S.replaceState r j S.transitions[s].lhs[j])) = 1)
              obtain ⟨u2, hu2, hPu2, _⟩ := ExecWithin.loop_count
                (w := w) (B := .standard) (body := seedPosBody) (x := u1)
                (index := rJ) (limit := rArity) (N := S.transitions[r].lhs.length)
                (T := 28) PSeedJ
                (fun v hv => hv.2.2.2.2.2.2.2.1)
                (fun v hv hjlt => by
                  obtain ⟨hvb, hvq, hvh0, hvr, hvs, hvoffR, hvoffS, hvar, hvcA, hvcB,
                    hvpre, hvseed_r, hvseed_s, hvseed_j⟩ := hv
                  set j := v.regs rJ with hj_def
                  have hjs : j < S.transitions[s].lhs.length := hlen_sr ▸ hjlt
                  have hvin : InputMem S v.mem := hin.of_eq_below fun a ha =>
                    hvpre a (by
                      simp only [SparseDBA.visBase_eq_repBase_add,
                        SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add,
                      SparseDBA.reachBase_eq_offBase_add, SparseDBA.offBase_eq_length_add]; omega)
                  have hvrep : ReplaceMem S v.mem := fun r' hr' ha' j' hj' q' hq' => by
                    rw [hvpre _ (by
                      have := S.repIdx_lt hr' (Nat.lt_of_lt_of_le hj'
                        (S.lhs_length_le_maxTransArity (List.getElem_mem hr'))) hq'
                      simp only [SparseDBA.visBase_eq_repBase_add]; omega)]
                    exact hrep r' hr' ha' j' hj' q' hq'
                  have hqs_lt : S.transitions[s].lhs[j] < S.numStates :=
                    hwfs.2.2.1 _ (List.getElem_mem hjs)
                  have hj_a : j < S.maxTransArity := Nat.lt_of_lt_of_le hjlt hlen_le
                  have hidx_lt : S.repIdx r j S.transitions[s].lhs[j] < S.repSize :=
                    S.repIdx_lt hrlt hj_a hqs_lt
                  have haddr_lhsS : S.transOffset s + 3 + j ≤ S.finalFrontier := by
                    have := S.transOffset_add_le hslt
                    simp only [SparseDBA.finalFrontier_eq_qCBase_add,
                      SparseDBA.qCBase_eq_qBBase_add, SparseDBA.qBBase_eq_qABase_add,
                      SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add,
                      SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add,
                      SparseDBA.reachBase_eq_offBase_add, SparseDBA.offBase_eq_length_add]; omega
                  have hra_j : r * S.maxTransArity + j ≤ S.finalFrontier := by
                    have h1 : (r * S.maxTransArity + j) * S.numStates ≤ S.repSize := by
                      simp only [SparseDBA.repIdx_eq_add] at hidx_lt; omega
                    have h2 : r * S.maxTransArity + j ≤
                        (r * S.maxTransArity + j) * S.numStates :=
                      Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt hqs_lt)
                    simp only [SparseDBA.finalFrontier_eq_qCBase_add,
                      SparseDBA.qCBase_eq_qBBase_add, SparseDBA.qBBase_eq_qABase_add,
                      SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add]; omega
                  have hrep_addr : S.repBase + ((r * S.maxTransArity + j) * S.numStates +
                      S.transitions[s].lhs[j]) ≤ S.finalFrontier := by
                    simp only [SparseDBA.repIdx_eq_add] at hidx_lt
                    simp only [SparseDBA.finalFrontier_eq_qCBase_add,
                      SparseDBA.qCBase_eq_qBBase_add, SparseDBA.qBBase_eq_qABase_add,
                      SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add]; omega
                  have hj1_le : j + 1 ≤ S.finalFrontier := by omega
                  have hrep_val : v.mem (S.repBase + ((r * S.maxTransArity + j) * S.numStates +
                      S.transitions[s].lhs[j])) =
                      S.replaceState r j S.transitions[s].lhs[j] :=
                    hvrep r hrlt hact_r j hjlt _ hqs_lt
                  refine WP.exists_execWithin ?_
                  unfold seedPosBody
                  wram_exec [hvb.three_eq, hvb.a_eq, hvb.n_eq, hvb.rep_eq, hvoffS, hvr, ← hj_def,
                    hvin.lhs hslt hjs, hrep_val,
                    fun u (hu : u ≤ S.finalFrontier) => hfit u hu]
                  refine WP.name fun v1 hv1 => ?_
                  have hbv1 : BaseRegs S v1 := hvb.of_regs_eq fun i hi => by
                    rw [hv1]
                    have h1 : i ≠ rCandC := fun h => absurd (h ▸ hi) (by decide)
                    have h2 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
                    have h3 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
                    wram_simp [h1, h2, h3]
                  have hqv1 : QueueInv S v1 := hvq.of_eq (by rw [hv1]; wram_simp)
                    (by rw [hv1]; wram_simp) (fun _ _ => by rw [hv1]; rfl)
                  have hcl : S.ConflictClosure (v1.regs rCandA) (v1.regs rCandB)
                      (v1.regs rCandC) := by
                    rw [hv1]; wram_simp [hvcA, hvcB]
                    exact SparseDBA.ConflictClosure.seed ⟨r, s, hrlt, hslt, hact_r, hact_s,
                      hsym_eq, hk2, j, hjlt, hjs, rfl, rfl, rfl⟩
                  obtain ⟨v2, hv2, hbv2, hqv2, hpres2, _, hpre2, _, hmono2, Hvis_new⟩ :=
                    enqueueCode_spec S hw hbv1 hqv1
                      (by rw [hv1]; wram_simp [hvcA]; exact hwfr.2.2.2)
                      (by rw [hv1]; wram_simp [hvcB]; exact hwfs.2.2.2)
                      (by rw [hv1]; wram_simp; exact S.replaceState_le r j _) hcl
                  refine WP.of_execWithin hv2 ?_
                  have hv2_J : v2.regs rJ = j :=
                    (hpres2 rJ (by decide) (by decide) (by decide)).trans
                      (by rw [hv1]; wram_simp [← hj_def])
                  wram_exec [hbv2.one_eq, hv2_J,
                    fun u (hu : u ≤ S.finalFrontier) => hfit u hu]
                  have hv1_mem : v1.mem = v.mem := by rw [hv1]; rfl
                  refine ⟨⟨hbv2.of_regs_eq (fun i hi => by
                        rw [Data.set_regs_of_ne (fun h => absurd (h ▸ hi) (by decide))]),
                      hqv2.of_eq (by wram_simp) (by wram_simp) (fun _ _ => rfl),
                      by wram_simp [hpres2 rQHead (by decide) (by decide) (by decide), hv1, hvh0],
                      by wram_simp [hpres2 rCur (by decide) (by decide) (by decide), hv1, hvr],
                      by wram_simp [hpres2 rS (by decide) (by decide) (by decide), hv1, hvs],
                      by wram_simp [hpres2 rOffR (by decide) (by decide) (by decide),
                        hv1, hvoffR],
                      by wram_simp [hpres2 rOffS (by decide) (by decide) (by decide),
                        hv1, hvoffS],
                      by wram_simp [hpres2 rArity (by decide) (by decide) (by decide), hv1, hvar],
                      by wram_simp [hpres2 rCandA (by decide) (by decide) (by decide), hv1, hvcA],
                      by wram_simp [hpres2 rCandB (by decide) (by decide) (by decide), hv1, hvcB],
                      fun a ha => (hpre2 a ha).trans (hv1_mem ▸ hvpre a ha),
                      fun q q' q'' hseed' => by
                        have ⟨r', s', _, hr'm, hs'm, _, _, _, _, j', _, _, hq1, hq2, hq3⟩ := hseed'
                        subst hq1; subst hq2; subst hq3
                        exact hmono2 _ (S.wf_transitions _ (List.getElem_mem hr'm)).2.2.2 _
                          (S.wf_transitions _ (List.getElem_mem hs'm)).2.2.2 _
                          (S.replaceState_le r' j' _) (hv1_mem ▸ hvseed_r _ _ _ hseed'),
                      fun s' hs' hs'm hact' hsym' j' hj' hjs' =>
                        hmono2 _ hwfr.2.2.2 _ (S.wf_transitions _ (List.getElem_mem hs'm)).2.2.2 _
                          (S.replaceState_le r j' _)
                          (hv1_mem ▸ hvseed_s s' hs' hs'm hact' hsym' j' hj' hjs'),
                      fun j' hj' hj'r hj's => by
                        by_cases hjj : j' = j
                        · subst hjj
                          have Hvis_new' : v2.mem (S.visBase + S.tripleIdx S.transitions[r].rhs
                              S.transitions[s].rhs (S.replaceState r j S.transitions[s].lhs[j])) =
                              1 := by
                            rw [hv1] at Hvis_new
                            wram_simp [hvcA, hvcB] at Hvis_new
                            exact Hvis_new
                          exact Hvis_new'
                        · exact hmono2 _ hwfr.2.2.2 _ hwfs.2.2.2 _ (S.replaceState_le r j' _)
                            (hv1_mem ▸ hvseed_j j' (by omega) hj'r hj's)⟩, by wram_simp⟩)
                (by rw [hu1]; wram_simp; exact Nat.zero_le _)
                ⟨hbu1, huq.of_eq (by rw [hu1]; wram_simp) (by rw [hu1]; wram_simp)
                  (fun _ _ => by rw [hu1]; rfl),
                  by rw [hu1]; wram_simp [huh0], by rw [hu1]; wram_simp [hur],
                  by rw [hu1]; wram_simp [← hs_def], by rw [hu1]; wram_simp [huoff],
                  by rw [hu1]; wram_simp, by rw [hu1]; wram_simp [huar],
                  by rw [hu1]; wram_simp, by rw [hu1]; wram_simp,
                  by rw [hmem_u1]; exact hupre,
                  by rw [hmem_u1]; exact huseed_prev,
                  by rw [hmem_u1]; exact huseed_s,
                  fun _ h => by rw [hu1] at h; wram_simp at h⟩
              refine WP.of_execWithin hu2 ?_
              obtain ⟨hbu2, hqu2, hh02, hr2, hs2, hoffR2, _, har2, _, _, hpre2, hseed_r2,
                hseed_s2, hseed_j2⟩ := hPu2
              wram_exec [hbu2.one_eq, hs2, fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
              refine ⟨⟨hbu2.of_regs_eq (fun i hi => by
                    rw [Data.set_regs_of_ne (fun h => absurd (h ▸ hi) (by decide))]),
                  hqu2.of_eq (by wram_simp) (by wram_simp) (fun _ _ => rfl),
                  by wram_simp [hh02], by wram_simp [hr2], by wram_simp [hoffR2],
                  by wram_simp [har2], hpre2, hseed_r2,
                  fun s' hs' hs'm hact' hsym' j hj hjs => by
                    by_cases hs's : s' = s
                    · subst hs's; exact hseed_j2 j hj hj hjs
                    · exact hseed_s2 s' (by omega) hs'm hact' hsym' j hj hjs⟩, by wram_simp⟩
            · -- `active[s] = 1`, `sym[r] ≠ sym[s]`
              have hsym_ne : S.transitions[r].sym ≠ S.transitions[s].sym := ‹_›
              refine ⟨⟨hub.of_regs_eq (fun i hi => by
                  have h1 : i ≠ rS := fun h => absurd (h ▸ hi) (by decide)
                  have h2 : i ≠ rOffS := fun h => absurd (h ▸ hi) (by decide)
                  have h3 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
                  have h4 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
                  wram_simp [h1, h2, h3, h4]),
                huq.of_eq (by wram_simp) (by wram_simp) (fun _ _ => rfl),
                by wram_simp [huh0], by wram_simp [hur], by wram_simp [huoff], by wram_simp [huar],
                hupre, huseed_prev,
                fun s' hs' hs'm hact' hsym' j hj hjs => by
                  by_cases hs's : s' = s
                  · subst hs's; exact False.elim (hsym_ne hsym')
                  · exact huseed_s s' (by omega) hs'm hact' hsym' j hj hjs⟩, by wram_simp⟩
            · -- `active[s] ≠ 1`
              have hact_ne : (S.isActive S.transitions[s]).toNat ≠ 1 := ‹_›
              have hact_f : S.isActive S.transitions[s] = false := by
                cases h : S.isActive S.transitions[s] <;> simp [h] at hact_ne ⊢
              refine ⟨⟨hub.of_regs_eq (fun i hi => by
                  have h1 : i ≠ rS := fun h => absurd (h ▸ hi) (by decide)
                  have h2 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
                  have h3 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
                  wram_simp [h1, h2, h3]),
                huq.of_eq (by wram_simp) (by wram_simp) (fun _ _ => rfl),
                by wram_simp [huh0], by wram_simp [hur], by wram_simp [huoff], by wram_simp [huar],
                hupre, huseed_prev,
                fun s' hs' hs'm hact' hsym' j hj hjs => by
                  by_cases hs's : s' = s
                  · subst hs's; rw [hact_f] at hact'; cases hact'
                  · exact huseed_s s' (by omega) hs'm hact' hsym' j hj hjs⟩, by wram_simp⟩)
          (by rw [hz1]; wram_simp; exact Nat.zero_le _)
          ⟨hb1, hzq.of_eq (by rw [hz1]; wram_simp) (by rw [hz1]; wram_simp)
            (fun _ _ => by rw [hz1]; rfl),
            by rw [hz1]; wram_simp [hzh0], by rw [hz1]; wram_simp [← hr_def],
            by rw [hz1]; wram_simp, by rw [hz1]; wram_simp, by rw [hmem1]; exact hzpre,
            by rw [hmem1]; exact hzseed, fun _ h => by rw [hz1] at h; wram_simp at h⟩
        refine WP.of_execWithin hz2 ?_
        obtain ⟨hb2, hq2, hh02, hr2, _, _, hpre2, hseed_prev2, hseed_s2⟩ := hPz2
        wram_exec [hb2.one_eq, hr2, fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
        refine ⟨?_, ⟨hb2.of_regs_eq (fun i hi => by
              rw [Data.set_regs_of_ne (fun h => absurd (h ▸ hi) (by decide))]),
            hq2.of_eq (by wram_simp) (by wram_simp) (fun _ _ => rfl),
            by wram_simp [hh02], hpre2,
            fun q q' q'' h => by
              rcases h with ⟨r', s', hr'lt, hr'm, hs'm, h1, h2, h3, h4, j, hj, hjs, rfl, rfl, rfl⟩
              by_cases hr'r : r' = r
              · subst hr'r; exact hseed_s2 s' hs'm hs'm h2 h3 j hj hjs
              · exact hseed_prev2 _ _ _ ⟨r', s', by omega, hr'm, hs'm, h1, h2, h3, h4,
                  j, hj, hjs, rfl, rfl, rfl⟩⟩, by wram_simp⟩
        rw [hz1]; wram_simp
        simp only [Nat.add_assoc, show 22 + 2 = 24 by rfl]
        omega
      · -- `active[r] ≠ 1`
        have hact_ne : (S.isActive S.transitions[r]).toNat ≠ 1 := ‹_›
        have hact_f : S.isActive S.transitions[r] = false := by
          cases h : S.isActive S.transitions[r] <;> simp [h] at hact_ne ⊢
        refine ⟨⟨hzb.of_regs_eq (fun i hi => by
            have h1 : i ≠ rCur := fun h => absurd (h ▸ hi) (by decide)
            have h2 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
            have h3 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
            wram_simp [h1, h2, h3]),
          hzq.of_eq (by wram_simp) (by wram_simp) (fun _ _ => rfl),
          by wram_simp [hzh0], hzpre,
          fun q q' q'' ⟨r', s', hr'lt, hr'm, hs'm, h1, h2, h3, h4, rest⟩ => by
            by_cases hr'r : r' = r
            · subst hr'r; rw [hact_f] at h1; cases h1
            · exact hzseed q q' q'' ⟨r', s', by omega, hr'm, hs'm, h1, h2, h3, h4, rest⟩⟩,
          by wram_simp⟩)
    (by rw [hx0]; wram_simp; exact Nat.zero_le _)
    ⟨hb.of_regs_eq (fun i hi => by
        rw [hx0]
        have h1 : i ≠ rCur := fun h => absurd (h ▸ hi) (by decide)
        have h2 : i ≠ rQTail := fun h => absurd (h ▸ hi) (by decide)
        have h3 : i ≠ rQHead := fun h => absurd (h ▸ hi) (by decide)
        wram_simp [h1, h2, h3]),
      ⟨by rw [hx0]; wram_simp, by rw [hx0]; wram_simp; exact Nat.zero_le _,
        fun _ h => by rw [hx0] at h; wram_simp at h,
        fun _ h => by rw [hx0] at h; wram_simp at h,
        fun _ h => by rw [hx0] at h; wram_simp at h,
        fun q hq1 q' hq2 q'' hq3 => by
          rw [hx0_mem, hvis0 _ (S.tripleIdx_lt hq1 hq2 hq3)]; exact Nat.zero_le _,
        fun q hq1 q' hq2 q'' hq3 => by
          rw [hx0_mem, hvis0 _ (S.tripleIdx_lt hq1 hq2 hq3)]
          exact ⟨fun h => by omega, fun ⟨_, h, _⟩ => by rw [hx0] at h; wram_simp at h⟩⟩,
      by rw [hx0]; wram_simp, fun _ _ => by rw [hx0_mem],
      fun _ _ _ ⟨_, _, h, _⟩ => by rw [hx0] at h; wram_simp at h⟩
  refine WP.of_execWithin hy ?_
  obtain ⟨hby, hqy, hh0y, hprey, hseedy⟩ := hPy
  refine ⟨?_, hby,
    hin.of_eq_below (fun a ha => hprey a (by
      simp only [SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
      SparseDBA.actBase_eq_reachBase_add, SparseDBA.reachBase_eq_offBase_add,
      SparseDBA.offBase_eq_length_add]; omega)),
    hoff.of_eq_on (fun a _ ha => hprey a (by
      simp only [SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
      SparseDBA.actBase_eq_reachBase_add]; omega)),
    hact.of_eq_on (fun a _ ha => hprey a (by simp only [SparseDBA.visBase_eq_repBase_add]; omega)),
    fun r hr ha j hj q' hq' => by
      rw [hprey _ (by
        have := S.repIdx_lt hr (Nat.lt_of_lt_of_le hj
          (S.lhs_length_le_maxTransArity (List.getElem_mem hr))) hq'
        simp only [SparseDBA.visBase_eq_repBase_add]; omega)]
      exact hrep r hr ha j hj q' hq',
    hqy, hh0y,
    fun q q' q'' hseed => by
      have hb_cl := S.conflictClosure_bounds (SparseDBA.ConflictClosure.seed hseed)
      obtain ⟨r, s, hr, hs, h1, h2, h3, h4, j, hj, hjs, rfl, rfl, rfl⟩ := hseed
      exact ⟨hb_cl.1, hb_cl.2.1, hb_cl.2.2.1,
        hseedy _ _ _ ⟨r, s, hr, hr, hs, h1, h2, h3, h4, j, hj, hjs, rfl, rfl, rfl⟩⟩⟩
  rw [hx0]
  wram_simp
  simp only [Nat.add_assoc, show 16 + 2 = 18 by rfl]
  omega


end Papers.arxiv_2306_00573
