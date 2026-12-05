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

public import Papers.arxiv_2306_00573.WordRAMPhase2
public import Papers.arxiv_2306_00573.Examples
public import CslibFrontier.Computability.WordRAM.Compile
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.Turing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic

/-!
# Verification of Theorem 2: Polynomial-Time Word-RAM & Turing-Machine Decidability

Completes the verification of `dtdDecider` (Phases 3 and 4) and establishes **Theorem 2**
(`main.tex:727-783`) of Sebastian Maneth and Helmut Seidl, *"Checking in Polynomial Time whether
or not a Regular Tree Language is Deterministic Top-Down"* (`arXiv:2306.00573`):

* Exact Word-RAM correctness and instruction bound `O((n + 1)³ (m + 1) (a + 1) + (m + 1)² (a + 1))`
  (`⊆ O(n³ m² a) ⊆ O(|A|⁶)`),
* `Cslib.WordRAM.UniformDecidableInTimeLogWord .standard` and
  `Cslib.WordRAM.UniformPolynomialTime .standard`,
* Multi-tape Turing-machine complexity class membership
  `{S : SparseDBA | IsDeterministicTopDown S.toDBA.language} ∈ Cslib.Complexity.P encSparseDBA`,
* Concrete non-vacuity witnesses (`pairSparseDBA`, `exSparseDBA`) matching the paper's examples.

## Main results

* `Papers.arxiv_2306_00573.phase3BFS_spec`, `Papers.arxiv_2306_00573.phase4Check_spec`:
  Phases 3 (BFS closure `T`) and 4 (accepting-state conflict scan).
* `Papers.arxiv_2306_00573.dtdDecider_answers`: exact Word-RAM correctness and time bound.
* `Papers.arxiv_2306_00573.dtdTimeBound_le_paper_bound`,
  `Papers.arxiv_2306_00573.dtdTimeBound_le_poly`: comparison with the paper's `O(n³ m² a)` and
  polynomial `O(|A|⁵) ⊆ O(|A|⁶)` bounds.
* `Papers.arxiv_2306_00573.decidesInTime_isDeterministicTopDown`,
  `Papers.arxiv_2306_00573.uniformPolynomialTime_isDeterministicTopDown`,
  `Papers.arxiv_2306_00573.isDeterministicTopDown_mem_P`: **Theorem 2** (`main.tex:727-730`).
-/

public section

namespace Papers.arxiv_2306_00573

open Cslib.WordRAM WordRAMReg

/-! ### Phases 3–4 and complete structured Word-RAM decider -/

/-- Innermost `(j)` loop body expanding a popped BFS triple `(rCurQ, rCurQ', rCurQ'')`. -/
@[expose] def bfsPosBody : Code .standard 36 := ram[
  rTmp1 ← rOffR + rThree;
  rTmp1 ← rTmp1 + rJ;
  rTmp2 ← *rTmp1;
  if rTmp2 = rCurQ then [
    rTmp1 ← rCur * rA;
    rTmp1 ← rTmp1 + rJ;
    rTmp1 ← rTmp1 * rN;
    rTmp1 ← rTmp1 + rCurQ';
    rTmp1 ← rRepBase + rTmp1;
    rCandB ← *rTmp1;
    if rCandB < rN then [
      rTmp1 ← rOffR + rTwo;
      rCandA ← *rTmp1;
      if rCurQ'' < rN then [
        rTmp1 ← rCur * rA;
        rTmp1 ← rTmp1 + rJ;
        rTmp1 ← rTmp1 * rN;
        rTmp1 ← rTmp1 + rCurQ'';
        rTmp1 ← rRepBase + rTmp1;
        rCandC ← *rTmp1
      ] else [
        rCandC ← rN
      ];
      ⟪enqueueCode⟫
    ] else [
      rTmp1 ← rTmp1
    ]
  ] else [
    rTmp1 ← rTmp1
  ];
  rJ ← rJ + rOne
]

/-- Middle `(r)` loop body of one BFS pop step. -/
@[expose] def bfsTransBody : Code .standard 36 := ram[
  rTmp1 ← rActBase + rCur;
  rTmp2 ← *rTmp1;
  if rTmp2 = rOne then [
    rTmp1 ← rOffBase + rCur;
    rOffR ← *rTmp1;
    rTmp1 ← rOffR + rOne;
    rArity ← *rTmp1;
    rJ ← #0;
    while rJ < rArity do [ ⟪bfsPosBody⟫ ]
  ] else [
    rTmp1 ← rTmp1
  ];
  rCur ← rCur + rOne
]

/-- Outer BFS loop body popping one triple from the queue and expanding all `ConflictStep` edges. -/
@[expose] def bfsPopBody : Code .standard 36 := ram[
  rTmp1 ← rQABase + rQHead;
  rCurQ ← *rTmp1;
  rTmp1 ← rQBBase + rQHead;
  rCurQ' ← *rTmp1;
  rTmp1 ← rQCBase + rQHead;
  rCurQ'' ← *rTmp1;
  rQHead ← rQHead + rOne;
  rCur ← #0;
  while rCur < rM do [ ⟪bfsTransBody⟫ ]
]

/-- **Phase 3**: BFS closure of `T₀` under `ConflictStep`, producing `ConflictClosure` (`T`). -/
@[expose] def phase3BFS : Code .standard 36 := ram[
  while rQHead < rQTail do [ ⟪bfsPopBody⟫ ]
]

/-- Loop body of Phase 4 checking whether queue entry `rCur` lies in `F × F × (Q_comp \ F)`. -/
@[expose] def checkConflictBody : Code .standard 36 := ram[
  rTmp1 ← rQABase + rCur;
  rCurQ ← *rTmp1;
  rTmp1 ← rQBBase + rCur;
  rCurQ' ← *rTmp1;
  rTmp1 ← rQCBase + rCur;
  rCurQ'' ← *rTmp1;
  rTmp1 ← rFour + rCurQ;
  rTmp2 ← *rTmp1;
  if rTmp2 = rOne then [
    rTmp1 ← rFour + rCurQ';
    rTmp2 ← *rTmp1;
    if rTmp2 = rOne then [
      if rCurQ'' = rN then [
        rAns ← #0
      ] else [
        rTmp1 ← rFour + rCurQ'';
        rTmp2 ← *rTmp1;
        if rTmp2 = rZero then [
          rAns ← #0
        ] else [
          rTmp1 ← rTmp1
        ]
      ]
    ] else [
      rTmp1 ← rTmp1
    ]
  ] else [
    rTmp1 ← rTmp1
  ];
  rCur ← rCur + rOne
]

/-- **Phase 4**: Scan all triples in `T` to decide whether `T ∩ (F × F × (Q_comp \ F)) = ∅`. -/
@[expose] def phase4Check : Code .standard 36 := ram[
  rAns ← #1;
  rCur ← #0;
  while rCur < rQTail do [ ⟪checkConflictBody⟫ ]
]

/-- Complete structured Word-RAM decider for deterministic top-down recognizability of a
`SparseDBA` (`main.tex:727-783`). Leaves `1` in `rAns` iff `L(S.toDBA)` is deterministic
top-down, and `0` otherwise. -/
@[expose] def dtdDecider : Code .standard 36 := ram[
  ⟪phase0Alloc⟫;
  ⟪phase0ReachAndActive⟫;
  ⟪phase1Replace⟫;
  ⟪phase2Seed⟫;
  ⟪phase3BFS⟫;
  ⟪phase4Check⟫
]

/-! ### Phase 3: BFS closure `ConflictClosure` (`T`) -/

/-- BFS loop invariant across iterations of `phase3BFS`. -/
private structure BFSInv (S : SparseDBA) (x0 y : Data 36) : Prop where
  base : BaseRegs S y
  queue : QueueInv S y
  pre_mem : ∀ a < S.visBase, y.mem a = x0.mem a
  seeds : ∀ q q' q'', S.ConflictSeed q q' q'' →
    q < S.numStates ∧ q' < S.numStates ∧ q'' ≤ S.numStates ∧
    y.mem (S.visBase + S.tripleIdx q q' q'') = 1
  expanded : ∀ idx < y.regs rQHead, ∀ q₁ q'₁ q''₁,
    S.ConflictStep (y.mem (S.qABase + idx)) (y.mem (S.qBBase + idx)) (y.mem (S.qCBase + idx))
      q₁ q'₁ q''₁ →
    y.mem (S.visBase + S.tripleIdx q₁ q'₁ q''₁) = 1

/-- **Phase 3 specification**: runs the BFS loop until `rQHead = rQTail`, computing the exact
inductive set `ConflictClosure S` in `O(n² (n + 1) (m (a + 1) + 1))` steps. -/
theorem phase3BFS_spec (S : SparseDBA) {w : ℕ} (hw : logWidth 6 S.inputSize ≤ w)
    {x : Data 36} (hb : BaseRegs S x) (hin : InputMem S x.mem) (hoff : OffsetMem S x.mem)
    (hact : ActiveMem S x.mem) (hrep : ReplaceMem S x.mem) (hq : QueueInv S x)
    (hh0 : x.regs rQHead = 0)
    (hseeds : ∀ q q' q'', S.ConflictSeed q q' q'' →
      q < S.numStates ∧ q' < S.numStates ∧ q'' ≤ S.numStates ∧
      x.mem (S.visBase + S.tripleIdx q q' q'') = 1) :
    ∃ y, ExecWithin w phase3BFS x y
        (S.tripleCount * (S.transitions.length * (S.maxTransArity * 48 + 20) + 18) + 2) ∧
      BaseRegs S y ∧ InputMem S y.mem ∧ QueueInv S y ∧
      (∀ q q' q'', (q < S.numStates ∧ q' < S.numStates ∧ q'' ≤ S.numStates ∧
        y.mem (S.visBase + S.tripleIdx q q' q'') = 1) ↔ S.ConflictClosure q q' q'') := by
  have hfit : ∀ v ≤ S.finalFrontier, Fits w v := fun _ hv => S.fits_of_le_finalFrontier hw hv
  have hI0 : BFSInv S x x := ⟨hb, hq, fun _ _ => rfl, hseeds, fun _ h => by omega⟩
  obtain ⟨y, hy, hIy, hstop⟩ := ExecWithin.loop_invariant
    (w := w) (B := .standard) (cond := .lt rQHead rQTail) (body := bfsPopBody) (x := x)
    (BFSInv S x) (fun z => S.tripleCount - z.regs rQHead)
    (T := S.transitions.length * (S.maxTransArity * 48 + 20) + 16)
    (fun z hz hcond => by
      have hhead_lt_tail : z.regs rQHead < z.regs rQTail := hcond
      set head := z.regs rQHead with hhead_def
      have hhead_lt_N : head < S.tripleCount :=
        Nat.lt_of_lt_of_le hhead_lt_tail hz.queue.tail_le
      set q := z.mem (S.qABase + head) with hq_def
      set q' := z.mem (S.qBBase + head) with hq'_def
      set q'' := z.mem (S.qCBase + head) with hq''_def
      have hqb := hz.queue.entry_bounds head hhead_lt_tail
      have hqcl : S.ConflictClosure q q' q'' := hz.queue.entry_closure head hhead_lt_tail
      have hqA_addr : S.qABase + head ≤ S.finalFrontier := by
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
          SparseDBA.qBBase_eq_qABase_add]; omega
      have hqB_addr : S.qBBase + head ≤ S.finalFrontier := by
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add]; omega
      have hqC_addr : S.qCBase + head ≤ S.finalFrontier := by
        simp only [SparseDBA.finalFrontier_eq_qCBase_add]; omega
      have hh1_le : head + 1 ≤ S.finalFrontier := by
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
          SparseDBA.qBBase_eq_qABase_add,
          SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add]; omega
      refine WP.exists_execWithin ?_
      unfold bfsPopBody
      wram_exec [hz.base.qA_eq, hz.base.qB_eq, hz.base.qC_eq, hz.base.one_eq, ← hhead_def,
        ← hq_def, ← hq'_def, ← hq''_def,
        fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
      refine WP.name fun z1 hz1 => ?_
      have hbz1 : BaseRegs S z1 := hz.base.of_regs_eq fun i hi => by
        rw [hz1]
        have h1 : i ≠ rCur := fun h => absurd (h ▸ hi) (by decide)
        have h2 : i ≠ rQHead := fun h => absurd (h ▸ hi) (by decide)
        have h3 : i ≠ rCurQ := fun h => absurd (h ▸ hi) (by decide)
        have h4 : i ≠ rCurQ' := fun h => absurd (h ▸ hi) (by decide)
        have h5 : i ≠ rCurQ'' := fun h => absurd (h ▸ hi) (by decide)
        have h6 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
        wram_simp [h1, h2, h3, h4, h5, h6]
      have hmem_z1 : z1.mem = z.mem := by rw [hz1]; rfl
      have hqz1 : QueueInv S z1 :=
        { head_le_tail := by rw [hz1]; wram_simp; omega
          tail_le := by rw [hz1]; wram_simp; exact hz.queue.tail_le
          entry_bounds := fun idx hidx => by
            rw [hz1] at hidx ⊢; wram_simp at hidx ⊢; exact hz.queue.entry_bounds idx hidx
          entry_closure := fun idx hidx => by
            rw [hz1] at hidx ⊢; wram_simp at hidx ⊢; exact hz.queue.entry_closure idx hidx
          entry_nodup := fun i1 h1 i2 h2 heq => by
            rw [hz1] at h1 h2 heq; wram_simp at h1 h2 heq
            exact hz.queue.entry_nodup i1 h1 i2 h2 heq
          vis_le_one := fun a ha b hb' c hc => by
            rw [hmem_z1]; exact hz.queue.vis_le_one a ha b hb' c hc
          vis_iff := fun a ha b hb' c hc => by
            rw [hz1]; wram_simp; exact hz.queue.vis_iff a ha b hb' c hc }
      let PTrans (rLim : ℕ) (u : Data 36) : Prop :=
        BaseRegs S u ∧ QueueInv S u ∧ u.regs rQHead = head + 1 ∧
        u.regs rCurQ = q ∧ u.regs rCurQ' = q' ∧ u.regs rCurQ'' = q'' ∧
        (u.mem (S.qABase + head) = q ∧ u.mem (S.qBBase + head) = q' ∧
          u.mem (S.qCBase + head) = q'') ∧
        (∀ a < S.visBase, u.mem a = x.mem a) ∧
        (∀ a b c, S.ConflictSeed a b c →
          a < S.numStates ∧ b < S.numStates ∧ c ≤ S.numStates ∧
          u.mem (S.visBase + S.tripleIdx a b c) = 1) ∧
        (∀ idx < head, ∀ q₁ q'₁ q''₁,
          S.ConflictStep (u.mem (S.qABase + idx)) (u.mem (S.qBBase + idx))
            (u.mem (S.qCBase + idx)) q₁ q'₁ q''₁ →
          u.mem (S.visBase + S.tripleIdx q₁ q'₁ q''₁) = 1) ∧
        (∀ r' (hr' : r' < rLim), ∀ hr'm : r' < S.transitions.length,
          S.isActive S.transitions[r'] = true →
          ∀ j (hj : j < S.transitions[r'].lhs.length),
            S.transitions[r'].lhs[j] = q →
            S.replaceState r' j q' < S.numStates →
            u.mem (S.visBase + S.tripleIdx S.transitions[r'].rhs (S.replaceState r' j q')
              (if q'' < S.numStates then S.replaceState r' j q'' else S.numStates)) = 1)
      obtain ⟨z2, hz2, hPz2, _⟩ := ExecWithin.loop_count
        (w := w) (B := .standard) (body := bfsTransBody) (x := z1)
        (index := rCur) (limit := rM) (N := S.transitions.length)
        (T := S.maxTransArity * 48 + 18) PTrans
          (fun u hu => hu.1.m_eq)
          (fun u hu hrlt => by
            obtain ⟨hub, huq, huh, huQ, huQ', huQ'', huhead_mem, hupre, huseed, huexp, hur_done⟩ :=
              hu
            set r := u.regs rCur with hr_def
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
            have hwfr := S.wf_transitions _ (List.getElem_mem hrlt)
            have hlen_le : S.transitions[r].lhs.length ≤ S.maxTransArity :=
              S.lhs_length_le_maxTransArity (List.getElem_mem hrlt)
            have haddr_act : S.actBase + r ≤ S.finalFrontier := by
              simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
                SparseDBA.qBBase_eq_qABase_add,
                SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add,
                SparseDBA.repBase_eq_actBase_add]; omega
            have haddr_off : S.offBase + r ≤ S.finalFrontier := by
              simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
                SparseDBA.qBBase_eq_qABase_add,
                SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add,
                SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add,
                SparseDBA.reachBase_eq_offBase_add]; omega
            have haddr_tr : S.transOffset r + 2 ≤ S.finalFrontier := by
              have := S.transOffset_add_le hrlt
              simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
                SparseDBA.qBBase_eq_qABase_add,
                SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add,
                SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add,
                SparseDBA.reachBase_eq_offBase_add, SparseDBA.offBase_eq_length_add]; omega
            have hr1_le : r + 1 ≤ S.finalFrontier := by
              simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
                SparseDBA.qBBase_eq_qABase_add,
                SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add,
                SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add,
                SparseDBA.reachBase_eq_offBase_add]; omega
            refine WP.exists_execWithin ?_
            unfold bfsTransBody
            wram_exec [hub.act_eq, hub.one_eq, hub.off_eq, ← hr_def, huactM r hrlt, huoffM r hrlt,
              huin.arity hrlt, fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
            · -- `active[r] = 1`
              have hact_eq : (S.isActive S.transitions[r]).toNat = 1 := ‹_›
              have hact_r : S.isActive S.transitions[r] = true := by
                cases h : S.isActive S.transitions[r] <;> simp [h] at hact_eq; rfl
              refine WP.name fun u1 hu1 => ?_
              have hbu1 : BaseRegs S u1 := hub.of_regs_eq fun i hi => by
                rw [hu1]
                have h1 : i ≠ rJ := fun h => absurd (h ▸ hi) (by decide)
                have h2 : i ≠ rArity := fun h => absurd (h ▸ hi) (by decide)
                have h3 : i ≠ rOffR := fun h => absurd (h ▸ hi) (by decide)
                have h4 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
                have h5 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
                wram_simp [h1, h2, h3, h4, h5]
              have hmem_u1 : u1.mem = u.mem := by rw [hu1]; rfl
              let PPos (jLim : ℕ) (v : Data 36) : Prop :=
                BaseRegs S v ∧ QueueInv S v ∧ v.regs rQHead = head + 1 ∧
                v.regs rCur = r ∧ v.regs rOffR = S.transOffset r ∧
                v.regs rArity = S.transitions[r].lhs.length ∧
                v.regs rCurQ = q ∧ v.regs rCurQ' = q' ∧ v.regs rCurQ'' = q'' ∧
                (v.mem (S.qABase + head) = q ∧ v.mem (S.qBBase + head) = q' ∧
                  v.mem (S.qCBase + head) = q'') ∧
                (∀ a < S.visBase, v.mem a = x.mem a) ∧
                (∀ a b c, S.ConflictSeed a b c →
                  a < S.numStates ∧ b < S.numStates ∧ c ≤ S.numStates ∧
                  v.mem (S.visBase + S.tripleIdx a b c) = 1) ∧
                (∀ idx < head, ∀ q₁ q'₁ q''₁,
                  S.ConflictStep (v.mem (S.qABase + idx)) (v.mem (S.qBBase + idx))
                    (v.mem (S.qCBase + idx)) q₁ q'₁ q''₁ →
                  v.mem (S.visBase + S.tripleIdx q₁ q'₁ q''₁) = 1) ∧
                (∀ r' (hr' : r' < r), ∀ hr'm : r' < S.transitions.length,
                  S.isActive S.transitions[r'] = true →
                  ∀ j (hj : j < S.transitions[r'].lhs.length),
                    S.transitions[r'].lhs[j] = q →
                    S.replaceState r' j q' < S.numStates →
                    v.mem (S.visBase + S.tripleIdx S.transitions[r'].rhs (S.replaceState r' j q')
                      (if q'' < S.numStates then S.replaceState r' j q'' else S.numStates)) = 1) ∧
                (∀ j (hj : j < jLim), ∀ hjr : j < S.transitions[r].lhs.length,
                  S.transitions[r].lhs[j] = q →
                  S.replaceState r j q' < S.numStates →
                  v.mem (S.visBase + S.tripleIdx S.transitions[r].rhs (S.replaceState r j q')
                    (if q'' < S.numStates then S.replaceState r j q'' else S.numStates)) = 1)
              obtain ⟨u2, hu2, hPu2, _⟩ := ExecWithin.loop_count
                (w := w) (B := .standard) (body := bfsPosBody) (x := u1)
                (index := rJ) (limit := rArity) (N := S.transitions[r].lhs.length)
                (T := 46) PPos
                (fun v hv => hv.2.2.2.2.2.1)
                (fun v hv hjlt => by
                  obtain ⟨hvb, hvq, hvh, hvr, hvoffR, hvar, hvQ, hvQ', hvQ'', hvhead_mem,
                    hvpre, hvseed, hvexp, hvr_done, hvj_done⟩ := hv
                  set j := v.regs rJ with hj_def
                  have hvin : InputMem S v.mem := hin.of_eq_below fun a ha =>
                    hvpre a (by
                      simp only [SparseDBA.visBase_eq_repBase_add,
                        SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add,
                      SparseDBA.reachBase_eq_offBase_add, SparseDBA.offBase_eq_length_add]; omega)
                  have hvrep : ReplaceMem S v.mem := fun r' hr' ha' j' hj' q0 hq0 => by
                    rw [hvpre _ (by
                      have := S.repIdx_lt hr' (Nat.lt_of_lt_of_le hj'
                        (S.lhs_length_le_maxTransArity (List.getElem_mem hr'))) hq0
                      simp only [SparseDBA.visBase_eq_repBase_add]; omega)]
                    exact hrep r' hr' ha' j' hj' q0 hq0
                  have hj_a : j < S.maxTransArity := Nat.lt_of_lt_of_le hjlt hlen_le
                  have hidx'_lt : S.repIdx r j q' < S.repSize := S.repIdx_lt hrlt hj_a hqb.2.1
                  have haddr_lhs : S.transOffset r + 3 + j ≤ S.finalFrontier := by
                    have := S.transOffset_add_le hrlt
                    simp only [SparseDBA.finalFrontier_eq_qCBase_add,
                      SparseDBA.qCBase_eq_qBBase_add, SparseDBA.qBBase_eq_qABase_add,
                      SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add,
                      SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add,
                      SparseDBA.reachBase_eq_offBase_add, SparseDBA.offBase_eq_length_add]; omega
                  have hra_j : r * S.maxTransArity + j ≤ S.finalFrontier := by
                    have h1 : (r * S.maxTransArity + j) * S.numStates ≤ S.repSize := by
                      simp only [SparseDBA.repIdx_eq_add] at hidx'_lt; omega
                    have h2 : r * S.maxTransArity + j ≤
                        (r * S.maxTransArity + j) * S.numStates :=
                      Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt hqb.2.1)
                    simp only [SparseDBA.finalFrontier_eq_qCBase_add,
                      SparseDBA.qCBase_eq_qBBase_add, SparseDBA.qBBase_eq_qABase_add,
                      SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add]; omega
                  have hrep'_addr : S.repBase + ((r * S.maxTransArity + j) * S.numStates + q') ≤
                      S.finalFrontier := by
                    simp only [SparseDBA.repIdx_eq_add] at hidx'_lt
                    simp only [SparseDBA.finalFrontier_eq_qCBase_add,
                      SparseDBA.qCBase_eq_qBBase_add, SparseDBA.qBBase_eq_qABase_add,
                      SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add]; omega
                  have hj1_le : j + 1 ≤ S.finalFrontier := by omega
                  have hrep'_val : v.mem (S.repBase + ((r * S.maxTransArity + j) * S.numStates +
                      q')) = S.replaceState r j q' :=
                    hvrep r hrlt hact_r j hjlt q' hqb.2.1
                  -- Helper to close post-enqueue goals cleanly for both `q'' < n` and `q'' = n`
                  have hfinish_enq : ∀ (v1 : Data 36),
                      S.transitions[r].lhs[j] = q → S.replaceState r j q' < S.numStates →
                      BaseRegs S v1 → QueueInv S v1 → v1.mem = v.mem →
                      v1.regs rQHead = head + 1 → v1.regs rCur = r →
                      v1.regs rOffR = S.transOffset r →
                      v1.regs rArity = S.transitions[r].lhs.length →
                      v1.regs rCurQ = q → v1.regs rCurQ' = q' → v1.regs rCurQ'' = q'' →
                      v1.regs rJ = j →
                      v1.regs rCandA = S.transitions[r].rhs →
                      v1.regs rCandB = S.replaceState r j q' →
                      v1.regs rCandC = (if q'' < S.numStates then S.replaceState r j q''
                        else S.numStates) →
                      WP w enqueueCode v1 (fun v2 t2 =>
                        WP w (Code.op (Op.bin BinOp.add rJ rJ rOne)) v2
                          (fun z' t3 => t2 ≤ 18 ∧ t3 ≤ 1 ∧ PPos (j + 1) z' ∧
                            z'.regs rJ = j + 1)) := by
                    intro v1 hlhs_eq hq'1_lt hbv1 hqv1 hmv1 hv1h hv1r hv1off hv1ar hv1Q hv1Q' hv1Q''
                      hv1J hv1cA hv1cB hv1cC
                    have hstep : S.ConflictStep q q' q'' (v1.regs rCandA) (v1.regs rCandB)
                        (v1.regs rCandC) :=
                      ⟨r, hrlt, j, hjlt, hact_r, hlhs_eq, hv1cA, hv1cB, hv1cB ▸ hq'1_lt, hv1cC⟩
                    have hcl_new : S.ConflictClosure (v1.regs rCandA) (v1.regs rCandB)
                        (v1.regs rCandC) := SparseDBA.ConflictClosure.step hqcl hstep
                    have hcC_le : v1.regs rCandC ≤ S.numStates := by
                      rw [hv1cC]; split_ifs
                      · exact S.replaceState_le r j q''
                      · exact le_rfl
                    obtain ⟨v2, hv2, hbv2, hqv2, hpres2, _, hpre2, hold2, hmono2, Hvis_new⟩ :=
                      enqueueCode_spec S hw hbv1 hqv1 (hv1cA ▸ hwfr.2.2.2) (hv1cB ▸ hq'1_lt)
                        hcC_le hcl_new
                    refine WP.of_execWithin hv2 ?_
                    have hv2J : v2.regs rJ = j :=
                      (hpres2 rJ (by decide) (by decide) (by decide)).trans hv1J
                    wram_exec [hbv2.one_eq, hv2J,
                      fun u (hu : u ≤ S.finalFrontier) => hfit u hu]
                    have hhead_lt_v1t : head < v1.regs rQTail := by
                      have := hqv1.head_le_tail; omega
                    obtain ⟨ehA, ehB, ehC⟩ := hold2 head hhead_lt_v1t
                    refine ⟨le_rfl, ⟨hbv2.of_regs_eq (fun i hi => by
                          rw [Data.set_regs_of_ne (fun h => absurd (h ▸ hi) (by decide))]),
                        hqv2.of_eq (by wram_simp) (by wram_simp) (fun _ _ => rfl),
                        by wram_simp [hpres2 rQHead (by decide) (by decide) (by decide), hv1h],
                        by wram_simp [hpres2 rCur (by decide) (by decide) (by decide), hv1r],
                        by wram_simp [hpres2 rOffR (by decide) (by decide) (by decide), hv1off],
                        by wram_simp [hpres2 rArity (by decide) (by decide) (by decide), hv1ar],
                        by wram_simp [hpres2 rCurQ (by decide) (by decide) (by decide), hv1Q],
                        by wram_simp [hpres2 rCurQ' (by decide) (by decide) (by decide), hv1Q'],
                        by wram_simp [hpres2 rCurQ'' (by decide) (by decide) (by decide), hv1Q''],
                        ⟨ehA.trans (hmv1 ▸ hvhead_mem.1), ehB.trans (hmv1 ▸ hvhead_mem.2.1),
                          ehC.trans (hmv1 ▸ hvhead_mem.2.2)⟩,
                        fun a ha => (hpre2 a ha).trans (hmv1 ▸ hvpre a ha),
                        fun a b c hs' => by
                          obtain ⟨h1, h2, h3, h4⟩ := hvseed a b c hs'
                          exact ⟨h1, h2, h3, hmono2 a h1 b h2 c h3 (hmv1 ▸ h4)⟩,
                        fun idx hidx q₁ q'₁ q''₁ hst => by
                          have hidx_tail : idx < v1.regs rQTail := by
                            have := hqv1.head_le_tail; omega
                          obtain ⟨eA, eB, eC⟩ := hold2 idx hidx_tail
                          wram_simp at hst
                          rw [eA, eB, eC, hmv1] at hst
                          have hcl_idx := hqv1.entry_closure idx hidx_tail
                          rw [hmv1] at hcl_idx
                          have hb_new := S.conflictClosure_bounds
                            (SparseDBA.ConflictClosure.step hcl_idx hst)
                          exact hmono2 q₁ hb_new.1 q'₁ hb_new.2.1 q''₁ hb_new.2.2.1
                            (hmv1 ▸ hvexp idx hidx q₁ q'₁ q''₁ hst),
                        fun r' hr' hr'm hact' j' hj' hlhs' hq'lt => by
                          have hle'' : (if q'' < S.numStates then S.replaceState r' j' q''
                              else S.numStates) ≤ S.numStates := by
                            split_ifs
                            · exact S.replaceState_le r' j' q''
                            · exact le_rfl
                          exact hmono2 _ (S.wf_transitions _ (List.getElem_mem hr'm)).2.2.2 _ hq'lt
                            _ hle'' (hmv1 ▸ hvr_done r' hr' hr'm hact' j' hj' hlhs' hq'lt),
                        fun j' hj' hj'r hlhs' hq'lt => by
                          by_cases hjj : j' = j
                          · subst hjj; simpa [hv1cA, hv1cB, hv1cC] using Hvis_new
                          · have hle'' : (if q'' < S.numStates then S.replaceState r j' q''
                                else S.numStates) ≤ S.numStates := by
                              split_ifs
                              · exact S.replaceState_le r j' q''
                              · exact le_rfl
                            exact hmono2 _ hwfr.2.2.2 _ hq'lt _ hle''
                              (hmv1 ▸ hvj_done j' (by omega) hj'r hlhs' hq'lt)⟩,
                      by wram_simp⟩
                  refine WP.exists_execWithin ?_
                  unfold bfsPosBody
                  wram_exec [hvb.three_eq, hvb.a_eq, hvb.n_eq, hvb.rep_eq, hvb.two_eq, hvb.one_eq,
                    hvoffR, hvr, hvQ, hvQ', hvQ'', ← hj_def, hvin.lhs hrlt hjlt, hrep'_val,
                    hvin.rhs hrlt, fun u (hu : u ≤ S.finalFrontier) => hfit u hu]
                  · -- `lhs[r][j] = q`, `q'₁ < n`, `q'' < n`
                    have hlhs_eq : S.transitions[r].lhs[j] = q := ‹_›
                    have hq'1_lt : S.replaceState r j q' < S.numStates := ‹_›
                    have hq''_lt : q'' < S.numStates := ‹_›
                    have hrep''_val : v.mem (S.repBase + ((r * S.maxTransArity + j) * S.numStates +
                        q'')) = S.replaceState r j q'' := hvrep r hrlt hact_r j hjlt q'' hq''_lt
                    have hidx''_lt : S.repIdx r j q'' < S.repSize :=
                      S.repIdx_lt hrlt hj_a hq''_lt
                    have hrep''_addr : S.repBase + ((r * S.maxTransArity + j) * S.numStates +
                        q'') ≤ S.finalFrontier := by
                      simp only [SparseDBA.repIdx_eq_add] at hidx''_lt
                      simp only [SparseDBA.finalFrontier_eq_qCBase_add,
                        SparseDBA.qCBase_eq_qBBase_add, SparseDBA.qBBase_eq_qABase_add,
                        SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add]; omega
                    refine WP.name fun v1 hv1 => ?_
                    have hrun := hfinish_enq v1 hlhs_eq hq'1_lt
                      (hvb.of_regs_eq fun i hi => by
                        rw [hv1]
                        have h1 : i ≠ rCandA := fun h => absurd (h ▸ hi) (by decide)
                        have h2 : i ≠ rCandB := fun h => absurd (h ▸ hi) (by decide)
                        have h3 : i ≠ rCandC := fun h => absurd (h ▸ hi) (by decide)
                        have h4 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
                        have h5 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
                        wram_simp [h1, h2, h3, h4, h5])
                      (hvq.of_eq (by rw [hv1]; wram_simp) (by rw [hv1]; wram_simp)
                        (fun _ _ => by rw [hv1]; rfl))
                      (by rw [hv1]; rfl) (by rw [hv1]; wram_simp [hvh])
                      (by rw [hv1]; wram_simp [hvr]) (by rw [hv1]; wram_simp [hvoffR])
                      (by rw [hv1]; wram_simp [hvar]) (by rw [hv1]; wram_simp [hvQ])
                      (by rw [hv1]; wram_simp [hvQ']) (by rw [hv1]; wram_simp [hvQ''])
                      (by rw [hv1]; wram_simp [← hj_def]) (by rw [hv1]; wram_simp)
                      (by rw [hv1]; wram_simp) (by rw [hv1]; wram_simp [hrep''_val, hq''_lt])
                    exact hrun.mono fun _ _ h => h.mono fun _ _ ⟨h2, h3, hP', hJ'⟩ =>
                      ⟨by omega, hP', hJ'⟩
                  · -- `lhs[r][j] = q`, `q'₁ < n`, `¬ q'' < n`
                    have hlhs_eq : S.transitions[r].lhs[j] = q := ‹_›
                    have hq'1_lt : S.replaceState r j q' < S.numStates := ‹_›
                    have hq''_ge : ¬ q'' < S.numStates := ‹_›
                    refine WP.name fun v1 hv1 => ?_
                    have hrun := hfinish_enq v1 hlhs_eq hq'1_lt
                      (hvb.of_regs_eq fun i hi => by
                        rw [hv1]
                        have h1 : i ≠ rCandA := fun h => absurd (h ▸ hi) (by decide)
                        have h2 : i ≠ rCandB := fun h => absurd (h ▸ hi) (by decide)
                        have h3 : i ≠ rCandC := fun h => absurd (h ▸ hi) (by decide)
                        have h4 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
                        have h5 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
                        wram_simp [h1, h2, h3, h4, h5])
                      (hvq.of_eq (by rw [hv1]; wram_simp) (by rw [hv1]; wram_simp)
                        (fun _ _ => by rw [hv1]; rfl))
                      (by rw [hv1]; rfl) (by rw [hv1]; wram_simp [hvh])
                      (by rw [hv1]; wram_simp [hvr]) (by rw [hv1]; wram_simp [hvoffR])
                      (by rw [hv1]; wram_simp [hvar]) (by rw [hv1]; wram_simp [hvQ])
                      (by rw [hv1]; wram_simp [hvQ']) (by rw [hv1]; wram_simp [hvQ''])
                      (by rw [hv1]; wram_simp [← hj_def]) (by rw [hv1]; wram_simp)
                      (by rw [hv1]; wram_simp) (by rw [hv1]; wram_simp [hq''_ge])
                    exact hrun.mono fun _ _ h => h.mono fun _ _ ⟨h2, h3, hP', hJ'⟩ =>
                      ⟨by omega, hP', hJ'⟩
                  · -- `lhs[r][j] = q`, `¬ q'₁ < n`
                    have hq'1_ge : ¬ S.replaceState r j q' < S.numStates := ‹_›
                    refine ⟨⟨hvb.of_regs_eq (fun i hi => by
                        have h1 : i ≠ rJ := fun h => absurd (h ▸ hi) (by decide)
                        have h2 : i ≠ rCandB := fun h => absurd (h ▸ hi) (by decide)
                        have h3 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
                        have h4 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
                        wram_simp [h1, h2, h3, h4]),
                      hvq.of_eq (by wram_simp) (by wram_simp) (fun _ _ => rfl),
                      by wram_simp [hvh], by wram_simp [hvr], by wram_simp [hvoffR],
                      by wram_simp [hvar], by wram_simp [hvQ], by wram_simp [hvQ'],
                      by wram_simp [hvQ''], hvhead_mem, hvpre, hvseed, hvexp, hvr_done,
                      fun j' hj' hj'r hlhs' hq'lt => by
                        by_cases hjj : j' = j
                        · subst hjj; omega
                        · exact hvj_done j' (by omega) hj'r hlhs' hq'lt⟩, by wram_simp⟩
                  · -- `lhs[r][j] ≠ q`
                    have hlhs_ne : S.transitions[r].lhs[j] ≠ q := ‹_›
                    refine ⟨⟨hvb.of_regs_eq (fun i hi => by
                        have h1 : i ≠ rJ := fun h => absurd (h ▸ hi) (by decide)
                        have h2 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
                        have h3 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
                        wram_simp [h1, h2, h3]),
                      hvq.of_eq (by wram_simp) (by wram_simp) (fun _ _ => rfl),
                      by wram_simp [hvh], by wram_simp [hvr], by wram_simp [hvoffR],
                      by wram_simp [hvar], by wram_simp [hvQ], by wram_simp [hvQ'],
                      by wram_simp [hvQ''], hvhead_mem, hvpre, hvseed, hvexp, hvr_done,
                      fun j' hj' hj'r hlhs' hq'lt => by
                        by_cases hjj : j' = j
                        · subst hjj; exact False.elim (hlhs_ne hlhs')
                        · exact hvj_done j' (by omega) hj'r hlhs' hq'lt⟩, by wram_simp⟩
                  all_goals (
                    apply hfit
                    have hidx'' := S.repIdx_lt hrlt hj_a ‹q'' < S.numStates›
                    simp only [SparseDBA.repIdx_eq_add, SparseDBA.finalFrontier_eq_qCBase_add,
                      SparseDBA.qCBase_eq_qBBase_add,
                      SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
                      SparseDBA.visBase_eq_repBase_add] at hidx'' ⊢
                    omega))
                (by rw [hu1]; wram_simp; exact Nat.zero_le _)
                ⟨hbu1, huq.of_eq (by rw [hu1]; wram_simp) (by rw [hu1]; wram_simp)
                  (fun _ _ => by rw [hu1]; rfl),
                  by rw [hu1]; wram_simp [huh], by rw [hu1]; wram_simp [← hr_def],
                  by rw [hu1]; wram_simp, by rw [hu1]; wram_simp, by rw [hu1]; wram_simp [huQ],
                  by rw [hu1]; wram_simp [huQ'], by rw [hu1]; wram_simp [huQ''],
                  by rw [hmem_u1]; exact huhead_mem,
                  by rw [hmem_u1]; exact hupre, by rw [hmem_u1]; exact huseed,
                  by rw [hmem_u1]; exact huexp, by rw [hmem_u1]; exact hur_done,
                  fun _ h => by rw [hu1] at h; wram_simp at h⟩
              refine WP.of_execWithin hu2 ?_
              obtain ⟨hbu2, hqu2, hh2, hr2, _, _, hQ2, hQ'2, hQ''2, hhead_mem2, hpre2, hseed2,
                hexp2, hr_done2, hj_done2⟩ := hPu2
              wram_exec [hbu2.one_eq, hr2, fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
              refine ⟨⟨hbu2.of_regs_eq (fun i hi => by
                    rw [Data.set_regs_of_ne (fun h => absurd (h ▸ hi) (by decide))]),
                  hqu2.of_eq (by wram_simp) (by wram_simp) (fun _ _ => rfl),
                  by wram_simp [hh2], by wram_simp [hQ2], by wram_simp [hQ'2], by wram_simp [hQ''2],
                  hhead_mem2, hpre2, hseed2, hexp2,
                  fun r' hr' hr'm hact' j hj hlhs' hq'lt => by
                    by_cases hr'r : r' = r
                    · subst hr'r; exact hj_done2 j hj hj hlhs' hq'lt
                    · exact hr_done2 r' (by omega) hr'm hact' j hj hlhs' hq'lt⟩, by wram_simp⟩
            · -- `active[r] ≠ 1`
              have hact_ne : (S.isActive S.transitions[r]).toNat ≠ 1 := ‹_›
              have hact_f : S.isActive S.transitions[r] = false := by
                cases h : S.isActive S.transitions[r] <;> simp [h] at hact_ne ⊢
              refine ⟨⟨hub.of_regs_eq (fun i hi => by
                  have h1 : i ≠ rCur := fun h => absurd (h ▸ hi) (by decide)
                  have h2 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
                  have h3 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
                  wram_simp [h1, h2, h3]),
                huq.of_eq (by wram_simp) (by wram_simp) (fun _ _ => rfl),
                by wram_simp [huh], by wram_simp [huQ], by wram_simp [huQ'], by wram_simp [huQ''],
                huhead_mem, hupre, huseed, huexp,
                fun r' hr' hr'm hact' j hj hlhs' hq'lt => by
                  by_cases hr'r : r' = r
                  · subst hr'r; rw [hact_f] at hact'; cases hact'
                  · exact hur_done r' (by omega) hr'm hact' j hj hlhs' hq'lt⟩, by wram_simp⟩)
          (by rw [hz1]; wram_simp; exact Nat.zero_le _)
          ⟨hbz1, hqz1, by rw [hz1]; wram_simp, by rw [hz1]; wram_simp, by rw [hz1]; wram_simp,
            by rw [hz1]; wram_simp, ⟨by rw [hmem_z1], by rw [hmem_z1], by rw [hmem_z1]⟩,
            by rw [hmem_z1]; exact hz.pre_mem,
            by rw [hmem_z1]; exact hz.seeds, by rw [hmem_z1]; exact hz.expanded,
            fun _ h => by rw [hz1] at h; wram_simp at h⟩
      refine WP.of_execWithin hz2 ?_
      obtain ⟨hb2, hq2, hh2, _, _, _, hhead_mem2, hpre2, hseed2, hexp2, hr_all2⟩ := hPz2
      refine ⟨?_, ⟨hb2, hq2, hpre2, hseed2, ?_⟩, ?_⟩
      · rw [hz1]; wram_simp; simp only [Nat.add_assoc, show 18 + 2 = 20 by rfl]; omega
      · intro idx hidx q₁ q'₁ q''₁ hst
        rw [hh2] at hidx
        by_cases hlt' : idx < head
        · exact hexp2 idx hlt' q₁ q'₁ q''₁ hst
        · have heq : idx = head := by omega
          subst heq
          rw [hhead_mem2.1, hhead_mem2.2.1, hhead_mem2.2.2] at hst
          obtain ⟨r', hr', j, hj, hact', hlhs', rfl, rfl, hq'1_lt, rfl⟩ := hst
          exact hr_all2 r' hr' hr' hact' j hj hlhs' hq'1_lt
      · rw [hh2]; omega)
    hI0
  have hhead_eq_tail : y.regs rQHead = y.regs rQTail := by
    have h1 := hIy.queue.head_le_tail
    simp only [Cond.holds_lt] at hstop
    omega
  refine ⟨y, hy.mono (by rw [hh0, Nat.sub_zero]), hIy.base,
    hin.of_eq_below (fun a ha => hIy.pre_mem a (by
      simp only [SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
      SparseDBA.actBase_eq_reachBase_add, SparseDBA.reachBase_eq_offBase_add,
      SparseDBA.offBase_eq_length_add]; omega)),
    hIy.queue, ?_⟩
  have hiff := S.bfs_eq_conflictClosure
    (fun q q' q'' => q < S.numStates ∧ q' < S.numStates ∧ q'' ≤ S.numStates ∧
      y.mem (S.visBase + S.tripleIdx q q' q'') = 1)
    (fun q q' q'' ⟨h1, h2, h3, hv⟩ => by
      obtain ⟨idx, hidx, e1, e2, e3⟩ := (hIy.queue.vis_iff q h1 q' h2 q'' h3).mp hv
      simpa [e1, e2, e3] using hIy.queue.entry_closure idx hidx)
    (fun q q' q'' hs => hIy.seeds q q' q'' hs)
    (fun q q' q'' q₁ q'₁ q''₁ ⟨h1, h2, h3, hv⟩ hst => by
      obtain ⟨idx, hidx, e1, e2, e3⟩ := (hIy.queue.vis_iff q h1 q' h2 q'' h3).mp hv
      have hcl_idx := hIy.queue.entry_closure idx hidx
      rw [e1, e2, e3] at hcl_idx
      have hb_new := S.conflictClosure_bounds (SparseDBA.ConflictClosure.step hcl_idx hst)
      exact ⟨hb_new.1, hb_new.2.1, hb_new.2.2.1,
        hIy.expanded idx (hhead_eq_tail ▸ hidx) q₁ q'₁ q''₁ (by simpa [e1, e2, e3] using hst)⟩)
  exact hiff

/-! ### Phase 4: Conflict scan (`F × F × (Q_comp \ F)`) -/

/-- **Phase 4 specification**: scans `queue[0 .. rQTail - 1]` and sets `rAns = 0` iff some
triple lies in `F × F × (Q_comp \ F)`, otherwise leaves `rAns = 1`. -/
theorem phase4Check_spec (S : SparseDBA) {w : ℕ} (hw : logWidth 6 S.inputSize ≤ w)
    {x : Data 36} (hb : BaseRegs S x) (hin : InputMem S x.mem) (hq : QueueInv S x)
    (hvis_cl : ∀ q q' q'', (q < S.numStates ∧ q' < S.numStates ∧ q'' ≤ S.numStates ∧
      x.mem (S.visBase + S.tripleIdx q q' q'') = 1) ↔ S.ConflictClosure q q' q'') :
    ∃ y, ExecWithin w phase4Check x y (S.tripleCount * 24 + 6) ∧
      y.regs rAns ≤ 1 ∧ (y.regs rAns = 1 ↔ IsDeterministicTopDown S.toDBA.language) := by
  have hfit : ∀ v ≤ S.finalFrontier, Fits w v := fun _ hv => S.fits_of_le_finalFrontier hw hv
  have h1_le : 1 ≤ S.finalFrontier := by
    have hL : 3 ≤ S.wordEncode.length := by rw [S.length_wordEncode]; omega
    simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
      SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
      SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
      SparseDBA.actBase_eq_reachBase_add, SparseDBA.reachBase_eq_offBase_add,
      SparseDBA.offBase_eq_length_add]; omega
  let IsBad (a b c : ℕ) : Prop :=
    S.isFinal a = true ∧ S.isFinal b = true ∧ (c = S.numStates ∨ S.isFinal c = false)
  refine WP.exists_execWithin ?_
  unfold phase4Check
  wram_exec [fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
  refine WP.name fun x0 hx0 => ?_
  have hx0_mem : x0.mem = x.mem := by rw [hx0]; rfl
  let PChk (k : ℕ) (z : Data 36) : Prop :=
    BaseRegs S z ∧ z.mem = x.mem ∧ z.regs rQTail = x.regs rQTail ∧
    z.regs rAns ≤ 1 ∧
    (z.regs rAns = 1 ↔ ∀ idx < k,
      ¬ IsBad (x.mem (S.qABase + idx)) (x.mem (S.qBBase + idx)) (x.mem (S.qCBase + idx)))
  obtain ⟨y, hy, hPy, _⟩ := ExecWithin.loop_count
    (w := w) (B := .standard) (body := checkConflictBody) (x := x0)
    (index := rCur) (limit := rQTail) (N := x.regs rQTail) (T := 22) PChk
    (fun z hz => hz.2.2.1)
    (fun z hz hlt => by
      obtain ⟨hzb, hzm, hzt, hza_le, hza_iff⟩ := hz
      set idx := z.regs rCur with hidx_def
      have hidx_lt : idx < x.regs rQTail := hlt
      have hidx_N : idx < S.tripleCount := Nat.lt_of_lt_of_le hidx_lt hq.tail_le
      have hqb := hq.entry_bounds idx hidx_lt
      set q := x.mem (S.qABase + idx) with hq_def
      set q' := x.mem (S.qBBase + idx) with hq'_def
      set q'' := x.mem (S.qCBase + idx) with hq''_def
      have hqA_addr : S.qABase + idx ≤ S.finalFrontier := by
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
          SparseDBA.qBBase_eq_qABase_add]; omega
      have hqB_addr : S.qBBase + idx ≤ S.finalFrontier := by
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add]; omega
      have hqC_addr : S.qCBase + idx ≤ S.finalFrontier := by
        simp only [SparseDBA.finalFrontier_eq_qCBase_add]; omega
      have hfA_addr : 4 + q ≤ S.finalFrontier := by
        have hL : 3 + S.numStates ≤ S.wordEncode.length := by rw [S.length_wordEncode]; omega
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
          SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
          SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
          SparseDBA.actBase_eq_reachBase_add, SparseDBA.reachBase_eq_offBase_add,
          SparseDBA.offBase_eq_length_add]; omega
      have hfB_addr : 4 + q' ≤ S.finalFrontier := by
        have hL : 3 + S.numStates ≤ S.wordEncode.length := by rw [S.length_wordEncode]; omega
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
          SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
          SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
          SparseDBA.actBase_eq_reachBase_add, SparseDBA.reachBase_eq_offBase_add,
          SparseDBA.offBase_eq_length_add]; omega
      have hidx1_le : idx + 1 ≤ S.finalFrontier := by
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
          SparseDBA.qBBase_eq_qABase_add,
          SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add]; omega
      have hfq : z.mem (4 + q) = (S.isFinal q).toNat := by rw [hzm]; exact hin.final hqb.1
      have hfq' : z.mem (4 + q') = (S.isFinal q').toNat := by rw [hzm]; exact hin.final hqb.2.1
      refine WP.exists_execWithin ?_
      unfold checkConflictBody
      wram_exec [hzb.qA_eq, hzb.qB_eq, hzb.qC_eq, hzb.four_eq, hzb.one_eq, hzb.zero_eq,
        hzb.n_eq, ← hidx_def, hzm, ← hq_def, ← hq'_def, ← hq''_def, hfq, hfq',
        fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
      · -- `final[q] = 1`, `final[q'] = 1`, `q'' = n` → `rAns := 0`
        have hf1 : (S.isFinal q).toNat = 1 := ‹_›
        have hf2 : (S.isFinal q').toNat = 1 := ‹_›
        have hq''n : q'' = S.numStates := ‹_›
        have hbad : IsBad q q' q'' := by
          refine ⟨?_, ?_, Or.inl hq''n⟩
          · cases h : S.isFinal q <;> simp [h] at hf1; rfl
          · cases h : S.isFinal q' <;> simp [h] at hf2; rfl
        refine ⟨⟨hzb.of_regs_eq (fun i hi => by
            have h1 : i ≠ rCur := fun h => absurd (h ▸ hi) (by decide)
            have h2 : i ≠ rAns := fun h => absurd (h ▸ hi) (by decide)
            have h3 : i ≠ rCurQ := fun h => absurd (h ▸ hi) (by decide)
            have h4 : i ≠ rCurQ' := fun h => absurd (h ▸ hi) (by decide)
            have h5 : i ≠ rCurQ'' := fun h => absurd (h ▸ hi) (by decide)
            have h6 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
            have h7 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
            wram_simp [h1, h2, h3, h4, h5, h6, h7]),
          hzm, by wram_simp [hzt], by wram_simp,
          by
            wram_simp
            exact ⟨fun h => False.elim (by cases h), fun h => False.elim (h idx (by omega) hbad)⟩⟩,
          by wram_simp⟩
      · -- `final[q] = 1`, `final[q'] = 1`, `q'' < n`, `final[q''] = 0` → `rAns := 0`
        have hf1 : (S.isFinal q).toNat = 1 := ‹_›
        have hf2 : (S.isFinal q').toNat = 1 := ‹_›
        have hq''_ne : q'' ≠ S.numStates := ‹_›
        have hf3 : x.mem (4 + q'') = 0 := ‹_›
        have hq''_lt : q'' < S.numStates := by have := hqb.2.2; omega
        have hfq'' : x.mem (4 + q'') = (S.isFinal q'').toNat := hin.final hq''_lt
        rw [hfq''] at hf3
        have hbad : IsBad q q' q'' := by
          refine ⟨?_, ?_, Or.inr ?_⟩
          · cases h : S.isFinal q <;> simp [h] at hf1; rfl
          · cases h : S.isFinal q' <;> simp [h] at hf2; rfl
          · cases h : S.isFinal q'' <;> simp [h] at hf3; rfl
        refine ⟨⟨hzb.of_regs_eq (fun i hi => by
            have h1 : i ≠ rCur := fun h => absurd (h ▸ hi) (by decide)
            have h2 : i ≠ rAns := fun h => absurd (h ▸ hi) (by decide)
            have h3 : i ≠ rCurQ := fun h => absurd (h ▸ hi) (by decide)
            have h4 : i ≠ rCurQ' := fun h => absurd (h ▸ hi) (by decide)
            have h5 : i ≠ rCurQ'' := fun h => absurd (h ▸ hi) (by decide)
            have h6 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
            have h7 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
            wram_simp [h1, h2, h3, h4, h5, h6, h7]),
          hzm, by wram_simp [hzt], by wram_simp,
          by
            wram_simp
            exact ⟨fun h => False.elim (by cases h), fun h => False.elim (h idx (by omega) hbad)⟩⟩,
          by wram_simp⟩
      · -- `final[q] = 1`, `final[q'] = 1`, `q'' < n`, `final[q''] ≠ 0` → not bad
        have hq''_ne : q'' ≠ S.numStates := ‹_›
        have hf3 : x.mem (4 + q'') ≠ 0 := ‹_›
        have hq''_lt : q'' < S.numStates := by have := hqb.2.2; omega
        have hfq'' : x.mem (4 + q'') = (S.isFinal q'').toNat := hin.final hq''_lt
        rw [hfq''] at hf3
        have hnotbad : ¬ IsBad q q' q'' := by
          rintro ⟨_, _, h | hf⟩
          · exact hq''_ne h
          · rw [hf] at hf3; exact hf3 rfl
        refine ⟨⟨hzb.of_regs_eq (fun i hi => by
            have h1 : i ≠ rCur := fun h => absurd (h ▸ hi) (by decide)
            have h2 : i ≠ rCurQ := fun h => absurd (h ▸ hi) (by decide)
            have h3 : i ≠ rCurQ' := fun h => absurd (h ▸ hi) (by decide)
            have h4 : i ≠ rCurQ'' := fun h => absurd (h ▸ hi) (by decide)
            have h5 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
            have h6 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
            wram_simp [h1, h2, h3, h4, h5, h6]),
          hzm, by wram_simp [hzt], by wram_simp [hza_le],
          by
            wram_simp [hza_iff]
            exact ⟨fun h i hi => by
              by_cases hii : i = idx
              · subst hii; exact hnotbad
              · exact h i (by omega), fun h i hi => h i (by omega)⟩⟩, by wram_simp⟩
      · -- `final[q] = 1`, `final[q'] ≠ 1` → not bad
        have hf2 : (S.isFinal q').toNat ≠ 1 := ‹_›
        have hnotbad : ¬ IsBad q q' q'' := by
          rintro ⟨_, h2, _⟩; rw [h2] at hf2; exact hf2 rfl
        refine ⟨⟨hzb.of_regs_eq (fun i hi => by
            have h1 : i ≠ rCur := fun h => absurd (h ▸ hi) (by decide)
            have h2 : i ≠ rCurQ := fun h => absurd (h ▸ hi) (by decide)
            have h3 : i ≠ rCurQ' := fun h => absurd (h ▸ hi) (by decide)
            have h4 : i ≠ rCurQ'' := fun h => absurd (h ▸ hi) (by decide)
            have h5 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
            have h6 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
            wram_simp [h1, h2, h3, h4, h5, h6]),
          hzm, by wram_simp [hzt], by wram_simp [hza_le],
          by
            wram_simp [hza_iff]
            exact ⟨fun h i hi => by
              by_cases hii : i = idx
              · subst hii; exact hnotbad
              · exact h i (by omega), fun h i hi => h i (by omega)⟩⟩, by wram_simp⟩
      · -- `final[q] ≠ 1` → not bad
        have hf1 : (S.isFinal q).toNat ≠ 1 := ‹_›
        have hnotbad : ¬ IsBad q q' q'' := by
          rintro ⟨h1, _, _⟩; rw [h1] at hf1; exact hf1 rfl
        refine ⟨⟨hzb.of_regs_eq (fun i hi => by
            have h1 : i ≠ rCur := fun h => absurd (h ▸ hi) (by decide)
            have h2 : i ≠ rCurQ := fun h => absurd (h ▸ hi) (by decide)
            have h3 : i ≠ rCurQ' := fun h => absurd (h ▸ hi) (by decide)
            have h4 : i ≠ rCurQ'' := fun h => absurd (h ▸ hi) (by decide)
            have h5 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
            have h6 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
            wram_simp [h1, h2, h3, h4, h5, h6]),
          hzm, by wram_simp [hzt], by wram_simp [hza_le],
          by
            wram_simp [hza_iff]
            exact ⟨fun h i hi => by
              by_cases hii : i = idx
              · subst hii; exact hnotbad
              · exact h i (by omega), fun h i hi => h i (by omega)⟩⟩, by wram_simp⟩
      · apply hfit
        have hL : 3 + S.numStates ≤ S.wordEncode.length := by rw [S.length_wordEncode]; omega
        have := hqb.2.2
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
          SparseDBA.qBBase_eq_qABase_add,
          SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add,
          SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add,
          SparseDBA.reachBase_eq_offBase_add, SparseDBA.offBase_eq_length_add]; omega)
    (by rw [hx0]; wram_simp; exact Nat.zero_le _)
    ⟨hb.of_regs_eq (fun i hi => by
        rw [hx0]
        have h1 : i ≠ rCur := fun h => absurd (h ▸ hi) (by decide)
        have h2 : i ≠ rAns := fun h => absurd (h ▸ hi) (by decide)
        wram_simp [h1, h2]),
      hx0_mem, by rw [hx0]; wram_simp, by rw [hx0]; wram_simp,
      by rw [hx0]; wram_simp; exact ⟨fun _ _ h => h.elim, fun _ => trivial⟩⟩
  refine WP.of_execWithin hy ?_
  obtain ⟨_, _, _, hya_le, hya_iff⟩ := hPy
  refine ⟨?_, hya_le, ?_⟩
  · rw [hx0]; wram_simp
    have := Nat.mul_le_mul_right 24 hq.tail_le
    omega
  · rw [hya_iff, S.isDeterministicTopDown_iff_no_conflictClosure]
    constructor
    · rintro hno ⟨q, q', q'', hcl, hq1, hq2, hq3, hfq, hfq', hnotf⟩
      have hv1 := ((hvis_cl q q' q'').mpr hcl).2.2.2
      obtain ⟨idx, hidx, e1, e2, e3⟩ := (hq.vis_iff q hq1 q' hq2 q'' hq3).mp hv1
      exact hno idx hidx (by simpa [IsBad, e1, e2, e3] using And.intro hfq (And.intro hfq' hnotf))
    · intro hno idx hidx hbad
      apply hno
      have hqb := hq.entry_bounds idx hidx
      exact ⟨_, _, _, hq.entry_closure idx hidx, hqb.1, hqb.2.1, hqb.2.2, hbad.1, hbad.2.1,
        hbad.2.2⟩

/-! ### Theorem 2: Combined Word-RAM and Turing-Machine Polynomial-Time Decidability -/

/-- Explicit step-count upper bound for `dtdDecider` on `S : SparseDBA`. -/
def dtdTimeBound (S : SparseDBA) : ℕ :=
  let n := S.numStates
  let m := S.transitions.length
  let a := S.maxTransArity
  let N := S.tripleCount
  let M := S.repSize
  (16 * N + 4 * M + 17 * m + 4 * n + 100) +
  (n * (m * (11 * a + 20) + 6) + m * (11 * a + 16) + 8) +
  (5 * M + m * (12 * a + 18) + m * (m * (14 * a + 32) + 16) + 20) +
  (m * (m * (a * 30 + 24) + 18) + 8) +
  (N * (m * (a * 48 + 20) + 18) + 2) +
  (N * 24 + 6)

/-- **Combined Word-RAM correctness and time bound**: at every word size
`w ≥ logWidth 6 S.inputSize`, `dtdDecider` halts with `1` in `rAns` iff `L(S.toDBA)` is
deterministic top-down, within `dtdTimeBound S` instructions. -/
theorem dtdDecider_answers (S : SparseDBA) {w : ℕ} (hw : logWidth 6 S.inputSize ≤ w) :
    dtdDecider.Answers rAns w S.wordEncode (IsDeterministicTopDown S.toDBA.language)
      (dtdTimeBound S) := by
  obtain ⟨y0, hy0, hb0, hin0, hoff0, hrch0, hvis0⟩ := phase0Alloc_spec S hw
  obtain ⟨y1, hy1, hb1, hin1, hoff1, _, hact1, hvis1⟩ :=
    phase0ReachAndActive_spec S hw hb0 hin0 hoff0 hrch0 hvis0
  obtain ⟨y2, hy2, hb2, hin2, hoff2, hact2, hrep2, hvis2⟩ :=
    phase1Replace_spec S hw hb1 hin1 hoff1 hact1 hvis1
  obtain ⟨y3, hy3, hb3, hin3, hoff3, hact3, hrep3, hq3, hh03, hseeds3⟩ :=
    phase2Seed_spec S hw hb2 hin2 hoff2 hact2 hrep2 hvis2
  obtain ⟨y4, hy4, hb4, hin4, hq4, hvis4⟩ :=
    phase3BFS_spec S hw hb3 hin3 hoff3 hact3 hrep3 hq3 hh03 hseeds3
  obtain ⟨y5, hy5, hans_le, hans_iff⟩ := phase4Check_spec S hw hb4 hin4 hq4 hvis4
  refine ⟨y5, ?_, hans_le, hans_iff⟩
  unfold dtdDecider dtdTimeBound
  refine (hy0.seq (hy1.seq (hy2.seq (hy3.seq (hy4.seq hy5))))).mono ?_
  dsimp only
  omega

/-- Comparison with the paper's `O(n³ m² a)` bound (`main.tex:745`): `dtdTimeBound S + 1` is at
most `512 * (n + 1)³ (m + 1)² (a + 1)` (using the paper's full `S.maxArity`). -/
theorem dtdTimeBound_le_paper_bound (S : SparseDBA) :
    dtdTimeBound S + 1 ≤
      512 * ((S.numStates + 1) ^ 3 * (S.transitions.length + 1) ^ 2 * (S.maxArity + 1)) := by
  have ha : S.maxTransArity ≤ S.maxArity := S.maxTransArity_le_maxArity
  set n := S.numStates
  set m := S.transitions.length
  set a := S.maxTransArity
  set A := S.maxArity
  set B := (n + 1) ^ 3 * (m + 1) ^ 2 * (A + 1)
  have h1 : 1 ≤ B := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n))
    (Nat.pow_pos (Nat.succ_pos m))) (Nat.succ_pos A)
  have hn1 : n + 1 ≤ (n + 1) ^ 3 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos n) (show 1 ≤ 3 by decide)
  have hm1 : m + 1 ≤ (m + 1) ^ 2 := by nlinarith
  have hnn : n * n * (n + 1) ≤ (n + 1) ^ 3 := by nlinarith
  have hB_n3 : (n + 1) ^ 3 ≤ B := by
    have : 1 ≤ (m + 1) ^ 2 * (A + 1) :=
      Nat.mul_pos (Nat.pow_pos (Nat.succ_pos m)) (Nat.succ_pos A)
    simpa [B, mul_assoc] using this
  have hB_m2A : (m + 1) ^ 2 * (A + 1) ≤ B := by
    have : 1 ≤ (n + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos n)
    simpa [B, mul_assoc] using this
  have hB_nmA : (n + 1) * (m + 1) * (A + 1) ≤ B :=
    (Nat.mul_le_mul (Nat.mul_le_mul hn1 hm1) le_rfl)
  have hB_n3mA : (n + 1) ^ 3 * (m + 1) * (A + 1) ≤ B :=
    (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hm1) le_rfl)
  have hN : n * n * (n + 1) ≤ B := hnn.trans hB_n3
  have hM : m * a * n ≤ B := by
    calc m * a * n = n * m * a := by ring
      _ ≤ (n + 1) * (m + 1) * (A + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ ≤ B := hB_nmA
  have hma : m * a ≤ B := by
    calc m * a = 1 * m * a := by ring
      _ ≤ (n + 1) * (m + 1) * (A + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ ≤ B := hB_nmA
  have hnm : n * m ≤ B := by
    calc n * m = n * m * 1 := by ring
      _ ≤ (n + 1) * (m + 1) * (A + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ ≤ B := hB_nmA
  have hm2a : m * m * a ≤ B := by
    calc m * m * a ≤ (m + 1) ^ 2 * (A + 1) := by nlinarith
      _ ≤ B := hB_m2A
  have hm2 : m * m ≤ B := by
    calc m * m ≤ (m + 1) ^ 2 * (A + 1) := by nlinarith
      _ ≤ B := hB_m2A
  have hN_ma : n * n * (n + 1) * (m * (a * 48 + 20) + 18) ≤ 68 * B := by
    have hma' : m * (a * 48 + 20) + 18 ≤ 68 * ((m + 1) * (A + 1)) := by nlinarith
    calc n * n * (n + 1) * (m * (a * 48 + 20) + 18)
        ≤ (n + 1) ^ 3 * (68 * ((m + 1) * (A + 1))) := Nat.mul_le_mul hnn hma'
      _ = 68 * ((n + 1) ^ 3 * (m + 1) * (A + 1)) := by ring
      _ ≤ 68 * B := Nat.mul_le_mul_left 68 hB_n3mA
  have hm_le : m ≤ B := by
    calc m ≤ (m + 1) ^ 2 * (A + 1) := by nlinarith
      _ ≤ B := hB_m2A
  have hn_le : n ≤ B := (by omega : n ≤ n + 1).trans (hn1.trans hB_n3)
  have hnm_a : n * (m * (11 * a + 20) + 6) ≤ 37 * B := by nlinarith
  change (16 * (n * n * (n + 1)) + 4 * (m * a * n) + 17 * m + 4 * n + 100) +
    (n * (m * (11 * a + 20) + 6) + m * (11 * a + 16) + 8) +
    (5 * (m * a * n) + m * (12 * a + 18) + m * (m * (14 * a + 32) + 16) + 20) +
    (m * (m * (a * 30 + 24) + 18) + 8) +
    (n * n * (n + 1) * (m * (a * 48 + 20) + 18) + 2) +
    (n * n * (n + 1) * 24 + 6) + 1 ≤ 512 * B
  linarith

/-- Comparison with `O(n³ m² a)` for positive parameters (`n ≥ 1, m ≥ 1, a ≥ 1`, `main.tex:745`). -/
theorem dtdTimeBound_le_paper_bound_pos (S : SparseDBA)
    (hn : 1 ≤ S.numStates) (hm : 1 ≤ S.transitions.length) (ha : 1 ≤ S.maxArity) :
    dtdTimeBound S + 1 ≤
      32768 * (S.numStates ^ 3 * S.transitions.length ^ 2 * S.maxArity) := by
  have h1 := dtdTimeBound_le_paper_bound S
  have hn' : (S.numStates + 1) ^ 3 ≤ 8 * S.numStates ^ 3 := by
    have : S.numStates + 1 ≤ 2 * S.numStates := by omega
    calc (S.numStates + 1) ^ 3 ≤ (2 * S.numStates) ^ 3 := Nat.pow_le_pow_left this 3
      _ = 8 * S.numStates ^ 3 := by ring
  have hm' : (S.transitions.length + 1) ^ 2 ≤ 4 * S.transitions.length ^ 2 := by
    have : S.transitions.length + 1 ≤ 2 * S.transitions.length := by omega
    calc (S.transitions.length + 1) ^ 2 ≤ (2 * S.transitions.length) ^ 2 :=
          Nat.pow_le_pow_left this 2
      _ = 4 * S.transitions.length ^ 2 := by ring
  have ha' : S.maxArity + 1 ≤ 2 * S.maxArity := by omega
  have hprod : (S.numStates + 1) ^ 3 * (S.transitions.length + 1) ^ 2 * (S.maxArity + 1) ≤
      64 * (S.numStates ^ 3 * S.transitions.length ^ 2 * S.maxArity) := by
    calc (S.numStates + 1) ^ 3 * (S.transitions.length + 1) ^ 2 * (S.maxArity + 1)
        ≤ (8 * S.numStates ^ 3) * (4 * S.transitions.length ^ 2) * (2 * S.maxArity) :=
          Nat.mul_le_mul (Nat.mul_le_mul hn' hm') ha'
      _ = 64 * (S.numStates ^ 3 * S.transitions.length ^ 2 * S.maxArity) := by ring
  omega

/-- Polynomial bound `O((inputSize + 1)⁵)` (tighter than the paper's `O(|A|⁶)`, `main.tex:730`). -/
theorem dtdTimeBound_le_poly (S : SparseDBA) :
    dtdTimeBound S + 1 ≤ 256 * (S.inputSize + 1) ^ 5 := by
  have hn : S.numStates ≤ S.inputSize := S.numStates_le_inputSize
  have hm : S.transitions.length ≤ S.inputSize := S.transitions_length_le_inputSize
  have ha : S.maxTransArity ≤ S.inputSize := S.maxTransArity_le_inputSize
  set s := S.inputSize
  have h1 : S.numStates * S.numStates * (S.numStates + 1) ≤ (s + 1) ^ 3 := by
    have hnn : S.numStates * S.numStates ≤ (s + 1) * (s + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    calc S.numStates * S.numStates * (S.numStates + 1)
        ≤ (s + 1) * (s + 1) * (s + 1) := Nat.mul_le_mul hnn (by omega)
      _ = (s + 1) ^ 3 := by ring
  have h2 : S.transitions.length * S.maxTransArity * S.numStates ≤ (s + 1) ^ 3 := by
    calc S.transitions.length * S.maxTransArity * S.numStates
        ≤ (s + 1) * (s + 1) * (s + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ = (s + 1) ^ 3 := by ring
  have h3 : S.transitions.length * (S.maxTransArity * 48 + 20) + 18 ≤ 68 * (s + 1) ^ 2 := by
    nlinarith
  have h4 : S.tripleCount * (S.transitions.length * (S.maxTransArity * 48 + 20) + 18) ≤
      68 * (s + 1) ^ 5 := by
    simp only [SparseDBA.tripleCount_eq_mul]
    calc S.numStates * S.numStates * (S.numStates + 1) *
          (S.transitions.length * (S.maxTransArity * 48 + 20) + 18)
        ≤ (s + 1) ^ 3 * (68 * (s + 1) ^ 2) := Nat.mul_le_mul h1 h3
      _ = 68 * (s + 1) ^ 5 := by ring
  have h5 : (s + 1) ^ 3 ≤ (s + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos s) (by decide)
  have h6 : (s + 1) ^ 2 ≤ (s + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos s) (by decide)
  have h7 : s + 1 ≤ (s + 1) ^ 5 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos s) (show 1 ≤ 5 by decide)
  have h8 : 1 ≤ (s + 1) ^ 5 := Nat.one_le_pow _ _ (Nat.succ_pos s)
  simp only [dtdTimeBound, SparseDBA.tripleCount_eq_mul, SparseDBA.repSize_eq_mul] at h4 ⊢
  nlinarith

/-- **Theorem 2 (Word RAM, exact parameterized bound)** (`main.tex:727-783`):
the compiled program `dtdDecider.program rAns` decides deterministic top-down recognizability
of `S.toDBA.language` within `dtdTimeBound S + 1` instructions (including `halt`) at every word
size `w ≥ logWidth 6 S.inputSize`. -/
theorem decidesInTime_isDeterministicTopDown :
    (dtdDecider.program rAns).DecidesInTime (fun _ (S : SparseDBA) => S.wordEncode)
      {S : SparseDBA | IsDeterministicTopDown S.toDBA.language}
      (fun S _ => dtdTimeBound S + 1)
      (fun S w => logWidth 6 S.inputSize ≤ w) :=
  dtdDecider.decidesInTime_program rAns fun S _ hw _ => dtdDecider_answers S hw

/-- **Theorem 2 (Word RAM, uniform polynomial time)** (`main.tex:727-730`):
checking whether a regular tree language given by a DBA is deterministic top-down is uniformly
in polynomial time on the Word RAM (`Cslib.WordRAM.UniformPolynomialTime`). -/
theorem uniformPolynomialTime_isDeterministicTopDown :
    UniformPolynomialTime .standard
      {S : SparseDBA | IsDeterministicTopDown S.toDBA.language}
      (fun _ (S : SparseDBA) => S.wordEncode)
      SparseDBA.inputSize := by
  refine ⟨fun k => 256 * (k + 1) ^ 5,
    Cslib.polynomiallyBounded_iff_le.mpr ⟨256, 5, fun _ => le_rfl⟩,
    6, by decide, 36, dtdDecider.program rAns, ?_,
    InputAdmissible.of_width (fun S => logWidth 6 S.inputSize) (fun _ => le_rfl)
      (fun S => S.inputFits_wordEncode le_rfl)⟩
  exact decidesInTime_isDeterministicTopDown.mono (fun S _ => dtdTimeBound_le_poly S)
    (fun _ _ h => h)

/-- **Theorem 2 (Multi-Tape Turing Machine `P`)** (`main.tex:727-730`):
the decision problem `{S : SparseDBA | IsDeterministicTopDown S.toDBA.language}` belongs to
`Cslib.Complexity.P SparseDBA.encSparseDBA`. -/
theorem isDeterministicTopDown_mem_P :
    {S : SparseDBA | IsDeterministicTopDown S.toDBA.language} ∈
      Cslib.Complexity.P SparseDBA.encSparseDBA := by
  classical
  have hdec : (dtdDecider.program rAns).DecidesInTime (fun _ (S : SparseDBA) => S.wordEncode)
      {S : SparseDBA | IsDeterministicTopDown S.toDBA.language}
      (fun S _ => 256 * (S.inputSize + 1) ^ 5)
      (fun S w => logWidth 6 S.inputSize ≤ w) :=
    decidesInTime_isDeterministicTopDown.mono (fun S _ => dtdTimeBound_le_poly S)
      (fun _ _ h => h)
  have hcomp := hdec.computesInTime
  have hpair : Turing.MultiTapeTM.ComputableInPolyTime
      (fun S : SparseDBA => (S.wordEncode, S.arities))
      SparseDBA.encSparseDBA
      (Turing.MultiTapeTM.encPair
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat)
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat)) :=
    Turing.MultiTapeTM.ComputableInPolyTime.of_eq fun _ => rfl
  have hencode : Turing.MultiTapeTM.ComputableInPolyTime SparseDBA.wordEncode
      SparseDBA.encSparseDBA
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat)
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat)).comp hpair
  have hsize : Turing.MultiTapeTM.PolyBounded
      (fun S : SparseDBA => (SparseDBA.encSparseDBA S).length) SparseDBA.inputSize :=
    Turing.MultiTapeTM.PolyBounded.of_forall_le 1 1 fun S => by
      have := S.inputSize_le_length_encSparseDBA
      simp only [pow_one, one_mul]; omega
  have hT : Cslib.PolynomiallyBounded (fun k => 256 * (k + 1) ^ 5) :=
    Cslib.polynomiallyBounded_iff_le.mpr ⟨256, 5, fun _ => le_rfl⟩
  have htmNat : Turing.MultiTapeTM.ComputableInPolyTime
      (fun S : SparseDBA => if S ∈ {S : SparseDBA | IsDeterministicTopDown S.toDBA.language}
        then 1 else 0)
      SparseDBA.encSparseDBA Turing.MultiTapeTM.encNat :=
    hcomp.turingComputableInPolyTime Cslib.WordRAM.checkedOp_polyTime hT hsize hencode
  have htmBool := htmNat.decide_eq' (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  rw [Cslib.Complexity.mem_P]
  refine ⟨_, htmBool, fun S => ?_⟩
  by_cases h : S ∈ {S : SparseDBA | IsDeterministicTopDown S.toDBA.language} <;> simp [h]

/-! ### Concrete non-vacuity witnesses for `SparseDBA` and `dtdDecider` -/

/-- `SparseDBA` encoding of the introduction non-DTA example `L = {f(a, b), f(b, a)}`.
Symbols: `0 = a` (arity 0), `1 = b` (arity 0), `2 = f` (arity 2).
States: `0 = qa`, `1 = qb`, `2 = qf` (final). -/
def pairSparseDBA : SparseDBA where
  numStates := 3
  arities := [0, 0, 2]
  final := [false, false, true]
  transitions := [
    ⟨0, [], 0⟩,
    ⟨1, [], 1⟩,
    ⟨2, [0, 1], 2⟩,
    ⟨2, [1, 0], 2⟩
  ]
  final_length := rfl
  wf_transitions := by decide
  deterministic := by decide

/-- `pairSparseDBA` is NOT deterministic top-down (witnessing negative instances of Theorem 2). -/
theorem pairSparseDBA_not_isDeterministicTopDown :
    ¬ IsDeterministicTopDown pairSparseDBA.toDBA.language := by
  rw [pairSparseDBA.isDeterministicTopDown_iff_no_conflictClosure, not_not]
  refine ⟨2, 2, 3, ?_, by decide, by decide, by decide, rfl, rfl, Or.inl rfl⟩
  apply SparseDBA.ConflictClosure.seed
  refine ⟨2, 3, by decide, by decide, by decide, by decide, rfl, by decide,
    0, by decide, by decide, rfl, rfl, by decide⟩

/-- `SparseDBA` encoding of Christof Löding's Example 1 (`main.tex:587-641`).
Symbols: `0 = a` (arity 0), `1 = b` (arity 0), `2 = g` (arity 1), `3 = f` (arity 2).
States: `0 = qa`, `1 = qb`, `2 = q` (final), `3 = pab` (final), `4 = pba` (final),
`5 = p` (final), `6 = p'`. -/
def exSparseDBA : SparseDBA where
  numStates := 7
  arities := [0, 0, 1, 2]
  final := [false, false, true, true, true, true, false]
  transitions := [
    ⟨0, [], 0⟩,
    ⟨1, [], 1⟩,
    ⟨3, [0, 0], 2⟩,
    ⟨3, [1, 1], 2⟩,
    ⟨3, [0, 1], 3⟩,
    ⟨3, [1, 0], 4⟩,
    ⟨2, [3], 5⟩,
    ⟨2, [4], 6⟩,
    ⟨2, [5], 6⟩,
    ⟨2, [6], 5⟩
  ]
  final_length := rfl
  wf_transitions := by decide
  deterministic := by decide

/-- `exSparseDBA` IS deterministic top-down (witnessing positive instances of Theorem 2). -/
theorem exSparseDBA_isDeterministicTopDown :
    IsDeterministicTopDown exSparseDBA.toDBA.language := by
  rw [exSparseDBA.isDeterministicTopDown_iff_no_conflictClosure]
  let good : ℕ → ℕ → ℕ → Bool := fun q q' q'' =>
    (q == q' && q'' == q) ||
    ((q == 2 || q' == 2 || q != q') &&
      2 ≤ q && q ≤ 4 && 2 ≤ q' && q' ≤ 4 && 2 ≤ q'' && q'' ≤ 4) ||
    (q == 5 && q' == 6) || (q == 6 && q' == 5)
  have hseed_good : ∀ (r s : Fin 10) (j : Fin 2),
      exSparseDBA.transitions[r.val].sym = exSparseDBA.transitions[s.val].sym →
      2 ≤ exSparseDBA.transitions[r.val].lhs.length →
      ∀ (hjs : j.val < exSparseDBA.transitions[s.val].lhs.length),
      good exSparseDBA.transitions[r.val].rhs exSparseDBA.transitions[s.val].rhs
        (exSparseDBA.replaceState r.val j.val exSparseDBA.transitions[s.val].lhs[j.val]) =
        true := by decide
  have hstep_good : ∀ (r : Fin 10) (j : Fin 2)
      (hj : j.val < exSparseDBA.transitions[r.val].lhs.length) (q' : Fin 7) (q'' : Fin 8),
      good exSparseDBA.transitions[r.val].lhs[j.val] q'.val q''.val = true →
      exSparseDBA.replaceState r.val j.val q'.val < 7 →
      good exSparseDBA.transitions[r.val].rhs (exSparseDBA.replaceState r.val j.val q'.val)
        (if q''.val < 7 then exSparseDBA.replaceState r.val j.val q''.val else 7) = true := by
    decide
  have hlen2 : ∀ t ∈ exSparseDBA.transitions, t.lhs.length ≤ 2 := by decide
  have hinv : ∀ q q' q'', exSparseDBA.ConflictClosure q q' q'' → good q q' q'' = true := by
    intro q q' q'' hcl
    induction hcl with
    | seed hs =>
      obtain ⟨r, s, hr, hs', _, _, hsym, hk2, j, hj, hjs, rfl, rfl, rfl⟩ := hs
      have hj2 : j < 2 := Nat.lt_of_lt_of_le hj (hlen2 _ (List.getElem_mem hr))
      exact hseed_good ⟨r, hr⟩ ⟨s, hs'⟩ ⟨j, hj2⟩ hsym hk2 hjs
    | step hprev hst ih =>
      obtain ⟨r, hr, j, hj, _, hlhs, rfl, rfl, hq'1_lt, rfl⟩ := hst
      have hb := exSparseDBA.conflictClosure_bounds hprev
      have hj2 : j < 2 := Nat.lt_of_lt_of_le hj (hlen2 _ (List.getElem_mem hr))
      exact hstep_good ⟨r, hr⟩ ⟨j, hj2⟩ hj ⟨_, hb.2.1⟩ ⟨_, Nat.lt_succ_of_le hb.2.2.1⟩
        (by simpa [hlhs] using ih) hq'1_lt
  have hno_bad : ∀ (q q' : Fin 7) (q'' : Fin 8),
      good q.val q'.val q''.val = true →
      exSparseDBA.isFinal q.val = true → exSparseDBA.isFinal q'.val = true →
      q''.val ≠ 7 ∧ exSparseDBA.isFinal q''.val = true := by decide
  rintro ⟨q, q', q'', hcl, hq1, hq2, hq3, hfq, hfq', hnotf⟩
  have ⟨hne, hf''⟩ := hno_bad ⟨q, hq1⟩ ⟨q', hq2⟩ ⟨q'', Nat.lt_succ_of_le hq3⟩
    (hinv q q' q'' hcl) hfq hfq'
  rcases hnotf with h | h
  · exact hne h
  · rw [hf''] at h; cases h

end Papers.arxiv_2306_00573
