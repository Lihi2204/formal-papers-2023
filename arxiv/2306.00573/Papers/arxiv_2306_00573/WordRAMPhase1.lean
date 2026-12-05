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

public import Papers.arxiv_2306_00573.WordRAMPhase0
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Correctness and Time Bound for Word-RAM Phase 1 (Replacement Table)

Proves the exact `Cslib.WordRAM.ExecWithin` specification for `phase1Replace` of `dtdDecider`,
computing the one-position state-replacement table `replace[r, j, q'] = S.replaceState r j q'`
for every active transition `r`, child position `j`, and state `q'` in `O(m a n + m² (a + 1))`
Word-RAM instructions.

## Main results

* `Papers.arxiv_2306_00573.phase1Replace_spec`: Phase 1 populates `ReplaceMem` while preserving
  `BaseRegs`, `InputMem`, `OffsetMem`, `ActiveMem`, and `ZeroVis`.
-/

public section

namespace Papers.arxiv_2306_00573

open Cslib.WordRAM WordRAMReg

/-! ### Phase 1 structured Word-RAM code -/

/-- Inner loop body setting the diagonal entry `replace[r, j, lhs[r][j]] := rhs[r]`. -/
@[expose] def diagInnerBody : Code .standard 36 := ram[
  rTmp1 ← rOffR + rThree;
  rTmp1 ← rTmp1 + rJ;
  rTmp2 ← *rTmp1;
  rTmp1 ← rCur * rA;
  rTmp1 ← rTmp1 + rJ;
  rTmp1 ← rTmp1 * rN;
  rTmp1 ← rTmp1 + rTmp2;
  rTmp1 ← rRepBase + rTmp1;
  *rTmp1 ← rCurQ;
  rJ ← rJ + rOne
]

/-- Outer loop body for the diagonal pass of Phase 1. -/
@[expose] def diagOuterBody : Code .standard 36 := ram[
  rTmp1 ← rActBase + rCur;
  rTmp2 ← *rTmp1;
  if rTmp2 = rOne then [
    rTmp1 ← rOffBase + rCur;
    rOffR ← *rTmp1;
    rTmp1 ← rOffR + rOne;
    rArity ← *rTmp1;
    rTmp1 ← rOffR + rTwo;
    rCurQ ← *rTmp1;
    rJ ← #0;
    while rJ < rArity do [ ⟪diagInnerBody⟫ ]
  ] else [
    rTmp1 ← rTmp1
  ];
  rCur ← rCur + rOne
]

/-- Inner loop body comparing `lhs[r][j]` and `lhs[s][j]`, tracking differences. -/
@[expose] def diffScanBody : Code .standard 36 := ram[
  rTmp1 ← rOffR + rThree;
  rTmp1 ← rTmp1 + rJ;
  rCandA ← *rTmp1;
  rTmp1 ← rOffS + rThree;
  rTmp1 ← rTmp1 + rJ;
  rCandB ← *rTmp1;
  if rCandA = rCandB then [
    rTmp1 ← rTmp1
  ] else [
    rCurQ ← rCurQ + rOne;
    rCurQ' ← rJ;
    rCurQ'' ← rCandB
  ];
  rJ ← rJ + rOne
]

/-- Inner `(s)` loop body of the off-diagonal pass of Phase 1. -/
@[expose] def offDiagInnerBody : Code .standard 36 := ram[
  rTmp1 ← rActBase + rS;
  rTmp2 ← *rTmp1;
  if rTmp2 = rOne then [
    rTmp1 ← rOffBase + rS;
    rOffS ← *rTmp1;
    rTmp1 ← *rOffR;
    rTmp2 ← *rOffS;
    if rTmp1 = rTmp2 then [
      rCurQ ← #0;
      rCurQ' ← #0;
      rCurQ'' ← #0;
      rJ ← #0;
      while rJ < rArity do [ ⟪diffScanBody⟫ ];
      if rCurQ = rOne then [
        rTmp1 ← rOffS + rTwo;
        rCandC ← *rTmp1;
        rTmp1 ← rCur * rA;
        rTmp1 ← rTmp1 + rCurQ';
        rTmp1 ← rTmp1 * rN;
        rTmp1 ← rTmp1 + rCurQ'';
        rTmp1 ← rRepBase + rTmp1;
        *rTmp1 ← rCandC
      ] else [
        rTmp1 ← rTmp1
      ]
    ] else [
      rTmp1 ← rTmp1
    ]
  ] else [
    rTmp1 ← rTmp1
  ];
  rS ← rS + rOne
]

/-- Outer `(r)` loop body of the off-diagonal pass of Phase 1. -/
@[expose] def offDiagOuterBody : Code .standard 36 := ram[
  rTmp1 ← rActBase + rCur;
  rTmp2 ← *rTmp1;
  if rTmp2 = rOne then [
    rTmp1 ← rOffBase + rCur;
    rOffR ← *rTmp1;
    rTmp1 ← rOffR + rOne;
    rArity ← *rTmp1;
    rS ← #0;
    while rS < rM do [ ⟪offDiagInnerBody⟫ ]
  ] else [
    rTmp1 ← rTmp1
  ];
  rCur ← rCur + rOne
]

/-- **Phase 1**: Construct the exact 1-position replacement table `replace[r, j, q']` in
`O(m a n + m² (a + 1))` time. -/
@[expose] def phase1Replace : Code .standard 36 := ram[
  rCnt ← rM * rA;
  rCnt ← rCnt * rN;
  ⟪fillConst rRepBase rCnt rN rOne rJ rTmp1⟫;
  rCur ← #0;
  while rCur < rM do [ ⟪diagOuterBody⟫ ];
  rCur ← #0;
  while rCur < rM do [ ⟪offDiagOuterBody⟫ ]
]

/-! ### Phase 1: One-position replacement table `replace[r, j, q']` -/

/-- Exact 3-case invariant for the 1-difference scan loop `diffScanBody`. -/
private def DiffScanInv (l₁ l₂ : List ℕ) (k c pos val : ℕ) : Prop :=
  c ≤ k ∧
  (c = 0 → ∀ i (hi : i < k), ∀ h1 : i < l₁.length, ∀ h2 : i < l₂.length, l₁[i] = l₂[i]) ∧
  (c = 1 → ∃ hp1 : pos < l₁.length, ∃ hp2 : pos < l₂.length,
    pos < k ∧ l₁[pos] ≠ l₂[pos] ∧ val = l₂[pos] ∧
    ∀ i (hi : i < k), i ≠ pos → ∀ h1 : i < l₁.length, ∀ h2 : i < l₂.length, l₁[i] = l₂[i]) ∧
  (2 ≤ c → ∃ i₁ i₂, ∃ h1a : i₁ < l₁.length, ∃ h1b : i₁ < l₂.length,
    ∃ h2a : i₂ < l₁.length, ∃ h2b : i₂ < l₂.length,
    i₁ < k ∧ i₂ < k ∧ i₁ ≠ i₂ ∧ l₁[i₁] ≠ l₂[i₁] ∧ l₁[i₂] ≠ l₂[i₂])

private theorem diffScan_loop_spec (S : SparseDBA) {w r s : ℕ}
    (hw : logWidth 6 S.inputSize ≤ w) (hr : r < S.transitions.length)
    (hs : s < S.transitions.length)
    (hlen : S.transitions[s].lhs.length = S.transitions[r].lhs.length)
    {x : Data 36} (hb : BaseRegs S x) (hin : InputMem S x.mem)
    (hoffR : x.regs rOffR = S.transOffset r) (hoffS : x.regs rOffS = S.transOffset s)
    (har : x.regs rArity = S.transitions[r].lhs.length)
    (hJ0 : x.regs rJ = 0) (hc0 : x.regs rCurQ = 0) :
    ∃ y, ExecWithin w (.loop (.lt rJ rArity) diffScanBody) x y
        (S.transitions[r].lhs.length * 14 + 2) ∧
      y.mem = x.mem ∧
      (∀ i, i ≠ rJ → i ≠ rCurQ → i ≠ rCurQ' → i ≠ rCurQ'' →
        i ≠ rCandA → i ≠ rCandB → i ≠ rTmp1 → y.regs i = x.regs i) ∧
      DiffScanInv S.transitions[r].lhs S.transitions[s].lhs
        S.transitions[r].lhs.length (y.regs rCurQ) (y.regs rCurQ') (y.regs rCurQ'') := by
  have hfit : ∀ v ≤ S.finalFrontier, Fits w v := fun _ hv => S.fits_of_le_finalFrontier hw hv
  let l₁ := S.transitions[r].lhs
  let l₂ := S.transitions[s].lhs
  let P (k : ℕ) (z : Data 36) : Prop :=
    z.mem = x.mem ∧
    (∀ i, i ≠ rJ → i ≠ rCurQ → i ≠ rCurQ' → i ≠ rCurQ'' →
      i ≠ rCandA → i ≠ rCandB → i ≠ rTmp1 → z.regs i = x.regs i) ∧
    DiffScanInv l₁ l₂ k (z.regs rCurQ) (z.regs rCurQ') (z.regs rCurQ'')
  obtain ⟨y, hy, hPy, _⟩ := ExecWithin.loop_count
    (w := w) (B := .standard) (body := diffScanBody) (x := x)
    (index := rJ) (limit := rArity) (N := S.transitions[r].lhs.length) (T := 12) P
    (fun z hz => (hz.2.1 rArity (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans har)
    (fun z hz hlt => by
      obtain ⟨hmem, hpres, hle_c, hc0_inv, hc1_inv, hc2_inv⟩ := hz
      set j := z.regs rJ with hj_def
      have hj_s : j < l₂.length := by rw [hlen]; exact hlt
      have hz_offR : z.regs rOffR = S.transOffset r :=
        (hpres rOffR (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hoffR
      have hz_offS : z.regs rOffS = S.transOffset s :=
        (hpres rOffS (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hoffS
      have hz_three : z.regs rThree = 3 :=
        (hpres rThree (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hb.three_eq
      have hz_one : z.regs rOne = 1 :=
        (hpres rOne (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hb.one_eq
      have hlhsR : z.mem (S.transOffset r + 3 + j) = l₁[j] := by rw [hmem]; exact hin.lhs hr hlt
      have hlhsS : z.mem (S.transOffset s + 3 + j) = l₂[j] := by rw [hmem]; exact hin.lhs hs hj_s
      have haddrR : S.transOffset r + 3 + j ≤ S.finalFrontier := by
        have := S.transOffset_add_le hr
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
          SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
          SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
          SparseDBA.actBase_eq_reachBase_add, SparseDBA.reachBase_eq_offBase_add,
          SparseDBA.offBase_eq_length_add]; omega
      have haddrS : S.transOffset s + 3 + j ≤ S.finalFrontier := by
        have := S.transOffset_add_le hs
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
          SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
          SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
          SparseDBA.actBase_eq_reachBase_add, SparseDBA.reachBase_eq_offBase_add,
          SparseDBA.offBase_eq_length_add]; omega
      have hj1_le : j + 1 ≤ S.finalFrontier := by
        have := S.transOffset_add_le hr
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
          SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
          SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
          SparseDBA.actBase_eq_reachBase_add, SparseDBA.reachBase_eq_offBase_add,
          SparseDBA.offBase_eq_length_add]; omega
      refine WP.exists_execWithin ?_
      unfold diffScanBody
      wram_exec [hz_offR, hz_offS, hz_three, hz_one, ← hj_def, hlhsR, hlhsS,
        fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
      · -- `l₁[j] = l₂[j]`
        refine ⟨⟨hmem, fun i h1 h2 h3 h4 h5 h6 h7 => by
            wram_simp [h1, h2, h3, h4, h5, h6, h7, hpres],
          ⟨by wram_simp; omega,
            fun h0 i hi h1 h2 => by
              wram_simp at h0
              by_cases hij : i = j
              · subst hij; exact hc
              · exact hc0_inv h0 i (by omega) h1 h2,
            fun h1 => by
              wram_simp at h1 ⊢
              obtain ⟨hp1, hp2, hpk, hne, hval, hoth⟩ := hc1_inv h1
              refine ⟨hp1, hp2, by omega, hne, hval, fun i hi hip h1' h2' => ?_⟩
              by_cases hij : i = j
              · subst hij; exact hc
              · exact hoth i (by omega) hip h1' h2',
            fun h2 => by
              wram_simp at h2
              obtain ⟨i₁, i₂, h1a, h1b, h2a, h2b, hi1, hi2, hne, hd1, hd2⟩ := hc2_inv h2
              exact ⟨i₁, i₂, h1a, h1b, h2a, h2b, by omega, by omega, hne, hd1, hd2⟩⟩⟩,
          by wram_simp⟩
      · -- `l₁[j] ≠ l₂[j]`
        refine ⟨⟨hmem, fun i h1 h2 h3 h4 h5 h6 h7 => by
            wram_simp [h1, h2, h3, h4, h5, h6, h7, hpres],
          ⟨by wram_simp; omega,
            fun h0 => by wram_simp at h0,
            fun h1 => by
              wram_simp at h1 ⊢
              have h0 : z.regs rCurQ = 0 := by omega
              refine ⟨hlt, hj_s, by omega, hc, fun i hi hij h1' h2' =>
                hc0_inv h0 i (by omega) h1' h2'⟩,
            fun h2 => by
              wram_simp at h2
              by_cases h1 : z.regs rCurQ = 1
              · obtain ⟨hp1, hp2, hpk, hne_p, _, _⟩ := hc1_inv h1
                exact ⟨z.regs rCurQ', j, hp1, hp2, hlt, hj_s, by omega, by omega, by omega,
                  hne_p, hc⟩
              · obtain ⟨i₁, i₂, h1a, h1b, h2a, h2b, hi1, hi2, hne', hd1, hd2⟩ :=
                  hc2_inv (by omega)
                exact ⟨i₁, i₂, h1a, h1b, h2a, h2b, by omega, by omega, hne', hd1, hd2⟩⟩⟩,
          by wram_simp⟩)
    (by rw [hJ0]; exact Nat.zero_le _)
    ⟨rfl, fun _ _ _ _ _ _ _ _ => rfl,
      ⟨by omega, fun _ _ h => by omega, fun h => by omega, fun h => by omega⟩⟩
  exact ⟨y, hy.mono (by rw [hJ0, Nat.sub_zero]), hPy.1, hPy.2.1, hPy.2.2⟩

/-- **Phase 1 specification**: constructs the exact 1-position replacement table `replace[r, j, q']`
in `O(m a n + m² (a + 1))` instructions while preserving input, offsets, active flags, and
zeroed `vis`. -/
theorem phase1Replace_spec (S : SparseDBA) {w : ℕ} (hw : logWidth 6 S.inputSize ≤ w)
    {x : Data 36} (hb : BaseRegs S x) (hin : InputMem S x.mem) (hoff : OffsetMem S x.mem)
    (hact : ActiveMem S x.mem) (hvis : ZeroVis S x.mem) :
    ∃ y, ExecWithin w phase1Replace x y
        (5 * S.repSize + S.transitions.length * (12 * S.maxTransArity + 18) +
          S.transitions.length * (S.transitions.length * (14 * S.maxTransArity + 32) + 16) + 20) ∧
      BaseRegs S y ∧ InputMem S y.mem ∧ OffsetMem S y.mem ∧
      ActiveMem S y.mem ∧ ReplaceMem S y.mem ∧ ZeroVis S y.mem := by
  have hfit : ∀ v ≤ S.finalFrontier, Fits w v := fun _ hv => S.fits_of_le_finalFrontier hw hv
  have hma_le : S.transitions.length * S.maxTransArity ≤ S.finalFrontier := by
    rcases Nat.eq_zero_or_pos S.numStates with hn0 | hnpos
    · have hm0 : S.transitions.length = 0 := by
        cases ht : S.transitions with
        | nil => rfl
        | cons t tl =>
          have := (S.wf_transitions t (by rw [ht]; exact List.mem_cons_self ..)).2.2.2; omega
      rw [hm0, Nat.zero_mul]; exact Nat.zero_le _
    · calc S.transitions.length * S.maxTransArity
          ≤ S.repSize := Nat.le_mul_of_pos_right _ hnpos
        _ ≤ S.finalFrontier := by
            simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
              SparseDBA.qBBase_eq_qABase_add,
              SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add]; omega
  have hrep_mul_le : S.transitions.length * S.maxTransArity * S.numStates ≤ S.finalFrontier := by
    simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
      SparseDBA.qBBase_eq_qABase_add,
      SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add,
      SparseDBA.repSize_eq_mul]; omega
  refine WP.exists_execWithin ?_
  unfold phase1Replace
  wram_exec [hb.m_eq, hb.a_eq, hb.n_eq, fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
  -- Step 1: `fillConst` initializes `replace[0 .. repSize - 1]` to `n`
  refine WP.name fun x0 hx0 => ?_
  have hx0_mem : x0.mem = x.mem := by rw [hx0]; rfl
  obtain ⟨y0, hy0, hpres0, _, hmem0⟩ := fillConst_exec (w := w) (x := x0)
    (base := rRepBase) (len := rCnt) (val := rN) (one := rOne) (idx := rJ) (addr := rTmp1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by rw [hx0]; wram_simp [hb.one_eq])
    (hfit _ (by rw [hx0]; wram_simp [hb.rep_eq, SparseDBA.visBase_eq_repBase_add,
      SparseDBA.finalFrontier_eq_qCBase_add,
      SparseDBA.qCBase_eq_qBBase_add, SparseDBA.qBBase_eq_qABase_add,
      SparseDBA.qABase_eq_visBase_add, SparseDBA.repSize_eq_mul]; omega))
    (hfit _ (by rw [hx0]; wram_simp [SparseDBA.repSize_eq_mul,
      SparseDBA.finalFrontier_eq_qCBase_add,
      SparseDBA.qCBase_eq_qBBase_add, SparseDBA.qBBase_eq_qABase_add,
      SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add]; omega))
  refine WP.of_execWithin hy0.within ?_
  have hb0 : BaseRegs S y0 := hb.of_regs_eq fun i hi => by
    have hcn : i ≠ rCnt := fun h => absurd (h ▸ hi) (by decide)
    rw [hpres0 i (fun h => absurd (h ▸ hi) (by decide)) (fun h => absurd (h ▸ hi) (by decide)),
      hx0, Data.set_regs_of_ne hcn, Data.set_regs_of_ne hcn]
  have hmem0' : y0.mem = fill x.mem S.repBase S.repSize S.numStates := by
    rw [hmem0, hx0_mem]; rw [hx0]; wram_simp [hb.rep_eq, hb.n_eq, SparseDBA.repSize_eq_mul]
  have hin0 : InputMem S y0.mem := hin.of_eq_below fun a ha => by
    rw [hmem0', fill_of_not_owns (by
      simp only [Block.Owns, SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add,
      SparseDBA.reachBase_eq_offBase_add, SparseDBA.offBase_eq_length_add]; omega)]
  have hoff0 : OffsetMem S y0.mem := hoff.of_eq_on fun a _ ha => by
    rw [hmem0', fill_of_not_owns (by
      simp only [Block.Owns, SparseDBA.repBase_eq_actBase_add,
      SparseDBA.actBase_eq_reachBase_add]; omega)]
  have hact0 : ActiveMem S y0.mem := hact.of_eq_on fun a _ ha => by
    rw [hmem0', fill_of_not_owns (by simp only [Block.Owns]; omega)]
  have hvis0 : ZeroVis S y0.mem := hvis.of_eq_on fun a ha _ => by
    rw [hmem0', fill_of_not_owns (by simp only [Block.Owns,
      SparseDBA.visBase_eq_repBase_add] at ha ⊢; omega)]
  have hrep0 : ∀ r < S.transitions.length, ∀ j < S.maxTransArity, ∀ q' < S.numStates,
      y0.mem (S.repBase + S.repIdx r j q') = S.numStates := fun r hr j hj q' hq' => by
    rw [hmem0']
    exact fill_of_owns ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (S.repIdx_lt hr hj hq') _⟩
  wram_exec [fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
  refine WP.name fun y0' hy0' => ?_
  have hy0'_mem : y0'.mem = y0.mem := by rw [hy0']; rfl
  -- Step 2: Diagonal pass (`r = 0 .. m - 1`)
  let PDiag (k : ℕ) (z : Data 36) : Prop :=
    BaseRegs S z ∧
    (∀ a, ¬(S.repBase ≤ a ∧ a < S.visBase) → z.mem a = y0.mem a) ∧
    (∀ r (hr : r < S.transitions.length), ∀ j (hj : j < S.transitions[r].lhs.length),
      ∀ q' < S.numStates,
        z.mem (S.repBase + S.repIdx r j q') =
          if r < k ∧ S.isActive S.transitions[r] = true ∧ q' = S.transitions[r].lhs[j]
          then S.transitions[r].rhs else S.numStates)
  obtain ⟨y1, hy1, hP1, _⟩ := ExecWithin.loop_count
    (w := w) (B := .standard) (body := diagOuterBody) (x := y0')
    (index := rCur) (limit := rM) (N := S.transitions.length)
    (T := 12 * S.maxTransArity + 16) PDiag
    (fun z hz => hz.1.m_eq)
    (fun z hz hlt => by
      obtain ⟨hzb, hzout, hzrep⟩ := hz
      set r := z.regs rCur with hr_def
      have hzin : InputMem S z.mem := hin0.of_eq_below fun a ha =>
        hzout a (by
          simp only [SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add,
            SparseDBA.reachBase_eq_offBase_add,
          SparseDBA.offBase_eq_length_add]; omega)
      have hzoff : OffsetMem S z.mem := hoff0.of_eq_on fun a _ ha =>
        hzout a (by simp only [SparseDBA.repBase_eq_actBase_add,
          SparseDBA.actBase_eq_reachBase_add]; omega)
      have hzact : ActiveMem S z.mem := hact0.of_eq_on fun a _ ha => hzout a (by omega)
      have hwf := S.wf_transitions _ (List.getElem_mem hlt)
      have hlen_le : S.transitions[r].lhs.length ≤ S.maxTransArity :=
        S.lhs_length_le_maxTransArity (List.getElem_mem hlt)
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
        have := S.transOffset_add_le hlt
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
      unfold diagOuterBody
      wram_exec [hzb.act_eq, hzb.one_eq, hzb.off_eq, hzb.two_eq, ← hr_def, hzact r hlt,
        hzoff r hlt, hzin.arity hlt, hzin.rhs hlt,
        fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
      · -- `active[r] = 1`
        have hact_r : S.isActive S.transitions[r] = true := by
          cases h : S.isActive S.transitions[r] <;> simp [h] at hc; rfl
        refine WP.name fun z1 hz1 => ?_
        have hb1 : BaseRegs S z1 := hzb.of_regs_eq fun i hi => by
          rw [hz1]
          have h1 : i ≠ rJ := fun h => absurd (h ▸ hi) (by decide)
          have h2 : i ≠ rCurQ := fun h => absurd (h ▸ hi) (by decide)
          have h3 : i ≠ rArity := fun h => absurd (h ▸ hi) (by decide)
          have h4 : i ≠ rOffR := fun h => absurd (h ▸ hi) (by decide)
          have h5 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
          have h6 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
          wram_simp [h1, h2, h3, h4, h5, h6]
        have hmem1 : z1.mem = z.mem := by rw [hz1]; rfl
        let PIn (j : ℕ) (u : Data 36) : Prop :=
          BaseRegs S u ∧ u.regs rCur = r ∧ u.regs rOffR = S.transOffset r ∧
          u.regs rArity = S.transitions[r].lhs.length ∧ u.regs rCurQ = S.transitions[r].rhs ∧
          (∀ a, ¬(S.repBase ≤ a ∧ a < S.visBase) → u.mem a = y0.mem a) ∧
          (∀ r' (hr' : r' < S.transitions.length), ∀ j' (hj' : j' < S.transitions[r'].lhs.length),
            ∀ q' < S.numStates,
              u.mem (S.repBase + S.repIdx r' j' q') =
                if (r' < r ∨ (r' = r ∧ j' < j)) ∧ S.isActive S.transitions[r'] = true ∧
                    q' = S.transitions[r'].lhs[j']
                then S.transitions[r'].rhs else S.numStates)
        obtain ⟨z2, hz2, hPz2, _⟩ := ExecWithin.loop_count
          (w := w) (B := .standard) (body := diagInnerBody) (x := z1)
          (index := rJ) (limit := rArity) (N := S.transitions[r].lhs.length) (T := 10) PIn
          (fun u hu => hu.2.2.2.1)
          (fun u hu hjlt => by
            obtain ⟨hub, hur, huoff, huar, hurhs, huout, hurep⟩ := hu
            set j := u.regs rJ with hj_def
            have huin : InputMem S u.mem := hin0.of_eq_below fun a ha =>
              huout a (by
                simp only [SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add,
                  SparseDBA.reachBase_eq_offBase_add,
                SparseDBA.offBase_eq_length_add]; omega)
            have hqj_lt : S.transitions[r].lhs[j] < S.numStates :=
              hwf.2.2.1 _ (List.getElem_mem hjlt)
            have hj_a : j < S.maxTransArity := Nat.lt_of_lt_of_le hjlt hlen_le
            have hidx_lt : S.repIdx r j S.transitions[r].lhs[j] < S.repSize :=
              S.repIdx_lt hlt hj_a hqj_lt
            have haddr1 : S.transOffset r + 3 + j ≤ S.finalFrontier := by
              have := S.transOffset_add_le hlt
              simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
                SparseDBA.qBBase_eq_qABase_add,
                SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add,
                SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add,
                SparseDBA.reachBase_eq_offBase_add, SparseDBA.offBase_eq_length_add]; omega
            have hra_j : r * S.maxTransArity + j ≤ S.finalFrontier := by
              have h1 : (r * S.maxTransArity + j) * S.numStates ≤ S.repSize := by
                have := hidx_lt; simp only [SparseDBA.repIdx_eq_add] at this; omega
              have hnpos : 0 < S.numStates := Nat.zero_lt_of_lt hqj_lt
              have h2 : r * S.maxTransArity + j ≤ (r * S.maxTransArity + j) * S.numStates :=
                Nat.le_mul_of_pos_right _ hnpos
              simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
                SparseDBA.qBBase_eq_qABase_add,
                SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add]; omega
            have hrep_addr : S.repBase + ((r * S.maxTransArity + j) * S.numStates +
                S.transitions[r].lhs[j]) ≤ S.finalFrontier := by
              simp only [SparseDBA.repIdx_eq_add] at hidx_lt
              simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
                SparseDBA.qBBase_eq_qABase_add,
                SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add]; omega
            have hrep_off_le : (r * S.maxTransArity + j) * S.numStates +
                S.transitions[r].lhs[j] ≤ S.finalFrontier := by omega
            have hj1_le : j + 1 ≤ S.finalFrontier := by omega
            refine WP.exists_execWithin ?_
            unfold diagInnerBody
            wram_exec [hub.three_eq, hub.a_eq, hub.n_eq, hub.rep_eq, hub.one_eq,
              huoff, hur, hurhs, ← hj_def, huin.lhs hlt hjlt,
              fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
            refine ⟨⟨hub.of_regs_eq (fun i hi => by
                  have h1 : i ≠ rJ := fun h => absurd (h ▸ hi) (by decide)
                  have h2 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
                  have h3 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
                  wram_simp [h1, h2, h3]),
                by wram_simp [hur], by wram_simp [huoff], by wram_simp [huar],
                by wram_simp [hurhs],
                fun a ha => by
                  wram_simp [Data.write_mem_of_ne (show a ≠
                    S.repBase + ((r * S.maxTransArity + j) * S.numStates +
                      S.transitions[r].lhs[j]) by
                    simp only [SparseDBA.visBase_eq_repBase_add] at ha
                    simp only [SparseDBA.repIdx_eq_add] at hidx_lt; omega)]
                  exact huout a ha,
                fun r' hr' j' hj' q' hq' => by
                  have hj'_a : j' < S.maxTransArity :=
                    Nat.lt_of_lt_of_le hj' (S.lhs_length_le_maxTransArity (List.getElem_mem hr'))
                  by_cases heq_idx : S.repIdx r' j' q' = S.repIdx r j S.transitions[r].lhs[j]
                  · obtain ⟨rfl, rfl, rfl⟩ := S.repIdx_inj hj'_a hj_a hq' hqj_lt heq_idx
                    have haddr_eq : S.repBase + S.repIdx r j S.transitions[r].lhs[j] =
                        S.repBase + ((r * S.maxTransArity + j) * S.numStates +
                          S.transitions[r].lhs[j]) := rfl
                    rw [haddr_eq]; wram_simp; simp [hact_r]
                  · wram_simp [Data.write_mem_of_ne (show S.repBase + S.repIdx r' j' q' ≠
                      S.repBase + ((r * S.maxTransArity + j) * S.numStates +
                        S.transitions[r].lhs[j]) by
                      simp only [SparseDBA.repIdx_eq_add] at heq_idx ⊢; omega)]
                    rw [hurep r' hr' j' hj' q' hq']
                    have hnot_new : ¬(r' = r ∧ j' = j ∧ q' = S.transitions[r].lhs[j]) := by
                      rintro ⟨rfl, rfl, rfl⟩; exact heq_idx rfl
                    by_cases hcond1 : (r' < r ∨ (r' = r ∧ j' < j)) ∧
                        S.isActive S.transitions[r'] = true ∧ q' = S.transitions[r'].lhs[j']
                    · have hcond2 : (r' < r ∨ (r' = r ∧ j' < j + 1)) ∧
                          S.isActive S.transitions[r'] = true ∧
                          q' = S.transitions[r'].lhs[j'] :=
                        ⟨by rcases hcond1.1 with h | ⟨rfl, h⟩
                            · exact Or.inl h
                            · exact Or.inr ⟨rfl, by omega⟩, hcond1.2⟩
                      simp only [hcond1, hcond2]
                    · have hnot2 : ¬((r' < r ∨ (r' = r ∧ j' < j + 1)) ∧
                          S.isActive S.transitions[r'] = true ∧
                          q' = S.transitions[r'].lhs[j']) := by
                        intro hcond2
                        apply hcond1
                        refine ⟨?_, hcond2.2⟩
                        rcases hcond2.1 with h | ⟨rfl, h⟩
                        · exact Or.inl h
                        · by_cases hjj : j' = j
                          · subst hjj; exact False.elim (hnot_new ⟨rfl, rfl, hcond2.2.2⟩)
                          · exact Or.inr ⟨rfl, by omega⟩
                      simp only [hcond1, hnot2, ↓reduceIte]⟩,
              by wram_simp⟩)
          (by rw [hz1]; wram_simp; exact Nat.zero_le _)
          ⟨hb1, by rw [hz1]; wram_simp [← hr_def], by rw [hz1]; wram_simp, by rw [hz1]; wram_simp,
            by rw [hz1]; wram_simp, by rw [hmem1]; exact hzout,
            fun r' hr' j' hj' q' hq' => by
              rw [hmem1, hzrep r' hr' j' hj' q' hq']
              rw [hz1]; wram_simp; simp only [and_false, or_false]⟩
        refine WP.of_execWithin hz2 ?_
        obtain ⟨hb2, hr2, _, _, _, hout2, hrep2⟩ := hPz2
        wram_exec [hb2.one_eq, hr2, fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
        refine ⟨⟨hb2.of_regs_eq (fun i hi => by
              rw [Data.set_regs_of_ne (fun h => absurd (h ▸ hi) (by decide))]),
            hout2,
            fun r' hr' j' hj' q' hq' => by
              wram_simp [hrep2 r' hr' j' hj' q' hq']
              by_cases hlt' : r' < r
              · simp [hlt', show r' < r + 1 by omega]
              · by_cases heq : r' = r
                · subst heq; simp [hj', hact_r]
                · simp [hlt', heq, show ¬r' < r + 1 by omega]⟩, by wram_simp⟩
      · -- `active[r] ≠ 1`
        have hact_f : S.isActive S.transitions[r] = false := by
          cases h : S.isActive S.transitions[r] <;> simp [h] at hc ⊢
        refine ⟨⟨hzb.of_regs_eq (fun i hi => by
            have h1 : i ≠ rCur := fun h => absurd (h ▸ hi) (by decide)
            have h2 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
            have h3 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
            wram_simp [h1, h2, h3]),
          hzout,
          fun r' hr' j' hj' q' hq' => by
            wram_simp [hzrep r' hr' j' hj' q' hq']
            by_cases hlt' : r' < r
            · simp [hlt', show r' < r + 1 by omega]
            · by_cases heq : r' = r
              · subst heq; simp [hact_f]
              · simp [hlt', show ¬r' < r + 1 by omega]⟩, by wram_simp⟩)
    (by rw [hy0']; wram_simp; exact Nat.zero_le _)
    ⟨hb0.of_regs_eq (fun i hi => by
        rw [hy0', Data.set_regs_of_ne (fun h => absurd (h ▸ hi) (by decide))]),
      fun _ _ => by rw [hy0'_mem],
      fun r hr j hj q' hq' => by
        rw [hy0'_mem, hy0']; wram_simp
        exact hrep0 r hr j (Nat.lt_of_lt_of_le hj
          (S.lhs_length_le_maxTransArity (List.getElem_mem hr))) q' hq'⟩
  refine WP.of_execWithin hy1 ?_
  obtain ⟨hb1, hout1, hrep1⟩ := hP1
  wram_exec [fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
  refine WP.name fun y1' hy1' => ?_
  have hy1'_mem : y1'.mem = y1.mem := by rw [hy1']; rfl
  -- Step 3: Off-diagonal 1-difference pass (`r = 0 .. m - 1`, `s = 0 .. m - 1`)
  let POff (k : ℕ) (z : Data 36) : Prop :=
    BaseRegs S z ∧
    (∀ a, ¬(S.repBase ≤ a ∧ a < S.visBase) → z.mem a = y0.mem a) ∧
    (∀ r (hr : r < S.transitions.length), S.isActive S.transitions[r] = true →
      ∀ j (hj : j < S.transitions[r].lhs.length), ∀ q' < S.numStates,
        z.mem (S.repBase + S.repIdx r j q') =
          if r < k then S.replaceState r j q'
          else if q' = S.transitions[r].lhs[j] then S.transitions[r].rhs else S.numStates)
  obtain ⟨y2, hy2, hP2, _⟩ := ExecWithin.loop_count
    (w := w) (B := .standard) (body := offDiagOuterBody) (x := y1')
    (index := rCur) (limit := rM) (N := S.transitions.length)
    (T := S.transitions.length * (14 * S.maxTransArity + 32) + 14) POff
    (fun z hz => hz.1.m_eq)
    (fun z hz hlt => by
      obtain ⟨hzb, hzout, hzrep⟩ := hz
      set r := z.regs rCur with hr_def
      have hzin : InputMem S z.mem := hin0.of_eq_below fun a ha =>
        hzout a (by
          simp only [SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add,
            SparseDBA.reachBase_eq_offBase_add,
          SparseDBA.offBase_eq_length_add]; omega)
      have hzoff : OffsetMem S z.mem := hoff0.of_eq_on fun a _ ha =>
        hzout a (by simp only [SparseDBA.repBase_eq_actBase_add,
          SparseDBA.actBase_eq_reachBase_add]; omega)
      have hzact : ActiveMem S z.mem := hact0.of_eq_on fun a _ ha => hzout a (by omega)
      have hwfr := S.wf_transitions _ (List.getElem_mem hlt)
      have hlen_le : S.transitions[r].lhs.length ≤ S.maxTransArity :=
        S.lhs_length_le_maxTransArity (List.getElem_mem hlt)
      have haddr_act : S.actBase + r ≤ S.finalFrontier := by
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
          SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
          SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add]; omega
      have haddr_off : S.offBase + r ≤ S.finalFrontier := by
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
          SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
          SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
          SparseDBA.actBase_eq_reachBase_add, SparseDBA.reachBase_eq_offBase_add]; omega
      have haddr_tr : S.transOffset r + 1 ≤ S.finalFrontier := by
        have := S.transOffset_add_le hlt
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
      unfold offDiagOuterBody
      wram_exec [hzb.act_eq, hzb.one_eq, hzb.off_eq, ← hr_def, hzact r hlt, hzoff r hlt,
        hzin.arity hlt, fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
      · -- `active[r] = 1`
        have hact_r : S.isActive S.transitions[r] = true := by
          cases h : S.isActive S.transitions[r] <;> simp [h] at hc; rfl
        refine WP.name fun z1 hz1 => ?_
        have hb1' : BaseRegs S z1 := hzb.of_regs_eq fun i hi => by
          rw [hz1]
          have h1 : i ≠ rS := fun h => absurd (h ▸ hi) (by decide)
          have h2 : i ≠ rArity := fun h => absurd (h ▸ hi) (by decide)
          have h3 : i ≠ rOffR := fun h => absurd (h ▸ hi) (by decide)
          have h4 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
          have h5 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
          wram_simp [h1, h2, h3, h4, h5]
        have hmem1 : z1.mem = z.mem := by rw [hz1]; rfl
        let PInS (kS : ℕ) (u : Data 36) : Prop :=
          BaseRegs S u ∧ u.regs rCur = r ∧ u.regs rOffR = S.transOffset r ∧
          u.regs rArity = S.transitions[r].lhs.length ∧
          (∀ a, ¬(S.repBase ≤ a ∧ a < S.visBase) → u.mem a = y0.mem a) ∧
          (∀ r' (hr' : r' < S.transitions.length), S.isActive S.transitions[r'] = true →
            ∀ j (hj : j < S.transitions[r'].lhs.length), ∀ q' < S.numStates,
              r' ≠ r → u.mem (S.repBase + S.repIdx r' j q') =
                if r' < r then S.replaceState r' j q'
                else if q' = S.transitions[r'].lhs[j] then S.transitions[r'].rhs
                else S.numStates) ∧
          (∀ j (hj : j < S.transitions[r].lhs.length), ∀ q' < S.numStates,
            (q' = S.transitions[r].lhs[j] →
              u.mem (S.repBase + S.repIdx r j q') = S.transitions[r].rhs) ∧
            (q' ≠ S.transitions[r].lhs[j] →
              ((∃ s' < kS, ∃ hs' : s' < S.transitions.length,
                  S.isActive S.transitions[s'] = true ∧
                  S.transitions[s'].sym = S.transitions[r].sym ∧
                  S.transitions[s'].lhs = S.transitions[r].lhs.set j q') →
                u.mem (S.repBase + S.repIdx r j q') = S.replaceState r j q') ∧
              ((¬ ∃ s' < kS, ∃ hs' : s' < S.transitions.length,
                  S.isActive S.transitions[s'] = true ∧
                  S.transitions[s'].sym = S.transitions[r].sym ∧
                  S.transitions[s'].lhs = S.transitions[r].lhs.set j q') →
                u.mem (S.repBase + S.repIdx r j q') = S.numStates)))
        obtain ⟨z2, hz2, hPz2, _⟩ := ExecWithin.loop_count
          (w := w) (B := .standard) (body := offDiagInnerBody) (x := z1)
          (index := rS) (limit := rM) (N := S.transitions.length)
          (T := 14 * S.maxTransArity + 30) PInS
          (fun u hu => hu.1.m_eq)
          (fun u hu hslt => by
            obtain ⟨hub, hur, huoff, huar, huout, huoth, hur_inv⟩ := hu
            set s := u.regs rS with hs_def
            have huin : InputMem S u.mem := hin0.of_eq_below fun a ha =>
              huout a (by
                simp only [SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add,
                  SparseDBA.reachBase_eq_offBase_add,
                SparseDBA.offBase_eq_length_add]; omega)
            have huoffM : OffsetMem S u.mem := hoff0.of_eq_on fun a _ ha =>
              huout a (by simp only [SparseDBA.repBase_eq_actBase_add,
                SparseDBA.actBase_eq_reachBase_add]; omega)
            have huactM : ActiveMem S u.mem := hact0.of_eq_on fun a _ ha => huout a (by omega)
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
            have hs1_le : s + 1 ≤ S.finalFrontier := by
              simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
                SparseDBA.qBBase_eq_qABase_add,
                SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add,
                SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add,
                SparseDBA.reachBase_eq_offBase_add]; omega
            -- Helper for preserving `PInS (s + 1)` when `s` does not contribute a 1-diff update
            have hno_update : ∀ (hs_no : ¬(S.isActive S.transitions[s] = true ∧
                S.transitions[s].sym = S.transitions[r].sym ∧
                ∃ j, ∃ hj : j < S.transitions[r].lhs.length, ∃ q' < S.numStates,
                  q' ≠ S.transitions[r].lhs[j] ∧
                  S.transitions[s].lhs = S.transitions[r].lhs.set j q')),
                ∀ j (hj : j < S.transitions[r].lhs.length), ∀ q' < S.numStates,
                  (q' = S.transitions[r].lhs[j] →
                    u.mem (S.repBase + S.repIdx r j q') = S.transitions[r].rhs) ∧
                  (q' ≠ S.transitions[r].lhs[j] →
                    ((∃ s' < s + 1, ∃ hs' : s' < S.transitions.length,
                        S.isActive S.transitions[s'] = true ∧
                        S.transitions[s'].sym = S.transitions[r].sym ∧
                        S.transitions[s'].lhs = S.transitions[r].lhs.set j q') →
                      u.mem (S.repBase + S.repIdx r j q') = S.replaceState r j q') ∧
                    ((¬ ∃ s' < s + 1, ∃ hs' : s' < S.transitions.length,
                        S.isActive S.transitions[s'] = true ∧
                        S.transitions[s'].sym = S.transitions[r].sym ∧
                        S.transitions[s'].lhs = S.transitions[r].lhs.set j q') →
                      u.mem (S.repBase + S.repIdx r j q') = S.numStates)) := by
              intro hs_no j hj q' hq'
              refine ⟨(hur_inv j hj q' hq').1, fun hne => ⟨?_, ?_⟩⟩
              · rintro ⟨s', hs'_lt, hs'_m, hs'_act, hs'_sym, hs'_lhs⟩
                by_cases hs's : s' = s
                · subst hs's
                  exact False.elim (hs_no ⟨hs'_act, hs'_sym, j, hj, q', hq', hne, hs'_lhs⟩)
                · exact (hur_inv j hj q' hq').2 hne |>.1
                    ⟨s', by omega, hs'_m, hs'_act, hs'_sym, hs'_lhs⟩
              · intro hnone
                exact (hur_inv j hj q' hq').2 hne |>.2 fun ⟨s', hs'_lt, rest⟩ =>
                  hnone ⟨s', by omega, rest⟩
            refine WP.exists_execWithin ?_
            unfold offDiagInnerBody
            wram_exec [hub.act_eq, hub.one_eq, hub.off_eq, ← hs_def, huactM s hslt,
              huoffM s hslt, huoff, huin.sym hlt, huin.sym hslt,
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
                have h2 : i ≠ rCurQ := fun h => absurd (h ▸ hi) (by decide)
                have h3 : i ≠ rCurQ' := fun h => absurd (h ▸ hi) (by decide)
                have h4 : i ≠ rCurQ'' := fun h => absurd (h ▸ hi) (by decide)
                have h5 : i ≠ rOffS := fun h => absurd (h ▸ hi) (by decide)
                have h6 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
                have h7 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
                wram_simp [h1, h2, h3, h4, h5, h6, h7]
              have hmem_u1 : u1.mem = u.mem := by rw [hu1]; rfl
              obtain ⟨u2, hu2, hmem_u2, hpres_u2, hdiff⟩ :=
                diffScan_loop_spec S hw hlt hslt hlen_sr hbu1 (hmem_u1 ▸ huin)
                  (by rw [hu1]; wram_simp [huoff]) (by rw [hu1]; wram_simp)
                  (by rw [hu1]; wram_simp [huar]) (by rw [hu1]; wram_simp)
                  (by rw [hu1]; wram_simp)
              refine WP.of_execWithin hu2 ?_
              have hmem_u2' : u2.mem = u.mem := hmem_u2.trans hmem_u1
              have hbu2 : BaseRegs S u2 := hbu1.of_regs_eq fun i hi =>
                hpres_u2 i (fun h => absurd (h ▸ hi) (by decide))
                  (fun h => absurd (h ▸ hi) (by decide)) (fun h => absurd (h ▸ hi) (by decide))
                  (fun h => absurd (h ▸ hi) (by decide)) (fun h => absurd (h ▸ hi) (by decide))
                  (fun h => absurd (h ▸ hi) (by decide)) (fun h => absurd (h ▸ hi) (by decide))
              have hu2_cur : u2.regs rCur = r :=
                (hpres_u2 rCur (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide)).trans (by rw [hu1]; wram_simp [hur])
              have hu2_s : u2.regs rS = s :=
                (hpres_u2 rS (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide)).trans (by rw [hu1]; wram_simp [← hs_def])
              have hu2_offR : u2.regs rOffR = S.transOffset r :=
                (hpres_u2 rOffR (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide)).trans (by rw [hu1]; wram_simp [huoff])
              have hu2_offS : u2.regs rOffS = S.transOffset s :=
                (hpres_u2 rOffS (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide)).trans (by rw [hu1]; wram_simp)
              have hu2_ar : u2.regs rArity = S.transitions[r].lhs.length :=
                (hpres_u2 rArity (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide)).trans (by rw [hu1]; wram_simp [huar])
              have hu2_rhsS : u2.mem (S.transOffset s + 2) = S.transitions[s].rhs := by
                rw [hmem_u2']; exact huin.rhs hslt
              have haddr_trS : S.transOffset s + 2 ≤ S.finalFrontier := by
                have := S.transOffset_add_le hslt
                simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
                  SparseDBA.qBBase_eq_qABase_add,
                  SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add,
                  SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add,
                  SparseDBA.reachBase_eq_offBase_add, SparseDBA.offBase_eq_length_add]; omega
              -- Branch on `u2.regs rCurQ = 1`
              wram_exec [hbu2.one_eq, hbu2.two_eq, hbu2.a_eq, hbu2.n_eq, hbu2.rep_eq,
                hu2_cur, hu2_s, hu2_offS, hu2_rhsS,
                fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
              · -- `diffCount = 1`: unique difference at `(pos, val)`
                have hc1 : u2.regs rCurQ = 1 := ‹_›
                obtain ⟨hp1, hp2, _, hne_p, hval_p, hoth_p⟩ := hdiff.2.2.1 hc1
                set pos := u2.regs rCurQ'
                set val := u2.regs rCurQ''
                have hval_lt : val < S.numStates := by
                  rw [hval_p]; exact hwfs.2.2.1 _ (List.getElem_mem hp2)
                have hpos_a : pos < S.maxTransArity := Nat.lt_of_lt_of_le hp1 hlen_le
                have hidx_lt : S.repIdx r pos val < S.repSize := S.repIdx_lt hlt hpos_a hval_lt
                have hlhs_set : S.transitions[s].lhs = S.transitions[r].lhs.set pos val := by
                  rw [SparseDBA.lhs_eq_set_iff_unique_diff hp1 hlen_sr
                    (by rw [hval_p]; exact hne_p.symm)]
                  exact ⟨hval_p.symm, fun l hl hlp => (hoth_p l hl hlp hl (hlen_sr ▸ hl)).symm⟩
                have hrep_eq : S.replaceState r pos val = S.transitions[s].rhs :=
                  (S.replaceState_eq_of_lt hlt hact_r hp1 hval_lt hwfs.2.2.2).mpr
                    ⟨S.transitions[s], List.getElem_mem hslt, hact_s, hsym_eq.symm, hlhs_set, rfl⟩
                refine ⟨⟨hbu2.of_regs_eq (fun i hi => by
                      have h1 : i ≠ rS := fun h => absurd (h ▸ hi) (by decide)
                      have h2 : i ≠ rCandC := fun h => absurd (h ▸ hi) (by decide)
                      have h3 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
                      wram_simp [h1, h2, h3]),
                    by wram_simp [hu2_cur], by wram_simp [hu2_offR], by wram_simp [hu2_ar],
                    fun a ha => by
                      wram_simp [Data.write_mem_of_ne (show a ≠
                        S.repBase + ((r * S.maxTransArity + pos) * S.numStates + val) by
                        simp only [SparseDBA.visBase_eq_repBase_add] at ha
                        simp only [SparseDBA.repIdx_eq_add] at hidx_lt; omega), hmem_u2']
                      exact huout a ha,
                    fun r' hr' hact' j' hj' q' hq' hr'ne => by
                      have hj'_a : j' < S.maxTransArity :=
                        Nat.lt_of_lt_of_le hj'
                          (S.lhs_length_le_maxTransArity (List.getElem_mem hr'))
                      have hne_idx : S.repIdx r' j' q' ≠ S.repIdx r pos val := fun heq =>
                        hr'ne (S.repIdx_inj hj'_a hpos_a hq' hval_lt heq).1
                      wram_simp [Data.write_mem_of_ne (show S.repBase + S.repIdx r' j' q' ≠
                        S.repBase + ((r * S.maxTransArity + pos) * S.numStates + val) by
                        simp only [SparseDBA.repIdx_eq_add] at hne_idx ⊢; omega), hmem_u2']
                      exact huoth r' hr' hact' j' hj' q' hq' hr'ne,
                    fun j' hj' q' hq' => by
                      have hj'_a : j' < S.maxTransArity := Nat.lt_of_lt_of_le hj' hlen_le
                      refine ⟨fun hq_eq => ?_, fun hq_ne => ?_⟩
                      · have hne_idx : S.repIdx r j' q' ≠ S.repIdx r pos val := fun heq => by
                          obtain ⟨_, rfl, rfl⟩ := S.repIdx_inj hj'_a hpos_a hq' hval_lt heq
                          exact hne_p (hq_eq.symm.trans hval_p)
                        wram_simp [Data.write_mem_of_ne (show S.repBase + S.repIdx r j' q' ≠
                          S.repBase + ((r * S.maxTransArity + pos) * S.numStates + val) by
                          simp only [SparseDBA.repIdx_eq_add] at hne_idx ⊢; omega), hmem_u2']
                        exact (hur_inv j' hj' q' hq').1 hq_eq
                      · by_cases heq_idx : S.repIdx r j' q' = S.repIdx r pos val
                        · obtain ⟨_, rfl, rfl⟩ := S.repIdx_inj hj'_a hpos_a hq' hval_lt heq_idx
                          have haddr_eq : S.repBase + S.repIdx r pos val =
                              S.repBase + ((r * S.maxTransArity + pos) * S.numStates + val) := rfl
                          rw [haddr_eq]; wram_simp
                          refine ⟨fun _ => hrep_eq.symm, fun hno => False.elim (hno
                            ⟨s, by omega, hslt, hact_s, hsym_eq.symm, hlhs_set⟩)⟩
                        · wram_simp [Data.write_mem_of_ne (show S.repBase + S.repIdx r j' q' ≠
                            S.repBase + ((r * S.maxTransArity + pos) * S.numStates + val) by
                            simp only [SparseDBA.repIdx_eq_add] at heq_idx ⊢; omega), hmem_u2']
                          refine ⟨fun ⟨s', hs'lt, hs'm, hs'act, hs'sym, hs'lhs⟩ => ?_,
                            fun hno => (hur_inv j' hj' q' hq').2 hq_ne |>.2
                              fun ⟨s', hs'lt, rest⟩ => hno ⟨s', by omega, rest⟩⟩
                          by_cases hs's : s' = s
                          · subst hs's
                            have hset_eq : S.transitions[r].lhs.set j' q' =
                                S.transitions[r].lhs.set pos val := hs'lhs.symm.trans hlhs_set
                            by_cases hj'p : j' = pos
                            · subst hj'p
                              have hqv : q' = val := by
                                simpa [hj'] using congrArg (fun l => l[pos]?) hset_eq
                              exact False.elim (heq_idx (by rw [hqv]))
                            · have hbad : q' = S.transitions[r].lhs[j'] := by
                                simpa [hj', List.getElem_set_ne (Ne.symm hj'p)] using
                                  congrArg (fun l => l[j']?) hset_eq
                              exact False.elim (hq_ne hbad)
                          · exact (hur_inv j' hj' q' hq').2 hq_ne |>.1
                              ⟨s', by omega, hs'm, hs'act, hs'sym, hs'lhs⟩⟩,
                  by wram_simp⟩
              · -- `diffCount ≠ 1` (`0` or `≥ 2`)
                have hc_ne1 : u2.regs rCurQ ≠ 1 := ‹_›
                have hs_no : ¬(S.isActive S.transitions[s] = true ∧
                    S.transitions[s].sym = S.transitions[r].sym ∧
                    ∃ j, ∃ hj : j < S.transitions[r].lhs.length, ∃ q' < S.numStates,
                      q' ≠ S.transitions[r].lhs[j] ∧
                      S.transitions[s].lhs = S.transitions[r].lhs.set j q') := by
                  rintro ⟨_, _, j, hj, q', _, hne_q, hset⟩
                  obtain ⟨hat, hoth⟩ :=
                    (SparseDBA.lhs_eq_set_iff_unique_diff hj hlen_sr hne_q).mp hset
                  by_cases hc0 : u2.regs rCurQ = 0
                  · have := hdiff.2.1 hc0 j hj hj (hlen_sr ▸ hj)
                    exact hne_q (hat.symm.trans this.symm)
                  · obtain ⟨i₁, i₂, h1a, h1b, h2a, h2b, hi1, hi2, hne12, hd1, hd2⟩ :=
                      hdiff.2.2.2 (by omega)
                    by_cases h1j : i₁ = j
                    · have h2j : i₂ ≠ j := by omega
                      exact hd2 (hoth i₂ hi2 h2j).symm
                    · exact hd1 (hoth i₁ hi1 h1j).symm
                refine ⟨⟨hbu2.of_regs_eq (fun i hi => by
                      have h1 : i ≠ rS := fun h => absurd (h ▸ hi) (by decide)
                      have h2 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
                      wram_simp [h1, h2]),
                    by wram_simp [hu2_cur], by wram_simp [hu2_offR], by wram_simp [hu2_ar],
                    by wram_simp [hmem_u2']; exact huout,
                    by wram_simp [hmem_u2']; exact huoth,
                    by wram_simp [hmem_u2']; exact hno_update hs_no⟩, by wram_simp⟩
              all_goals (
                apply hfit
                obtain ⟨hp1, hp2, _, _, hval_p, _⟩ := hdiff.2.2.1 ‹_›
                have hval_lt : u2.regs rCurQ'' < S.numStates := by
                  rw [hval_p]; exact hwfs.2.2.1 _ (List.getElem_mem hp2)
                have hidx := S.repIdx_lt hlt (Nat.lt_of_lt_of_le hp1 hlen_le) hval_lt
                have hnpos : 0 < S.numStates := Nat.zero_lt_of_lt hval_lt
                have hle_mul : r * S.maxTransArity + u2.regs rCurQ' ≤
                    (r * S.maxTransArity + u2.regs rCurQ') * S.numStates :=
                  Nat.le_mul_of_pos_right _ hnpos
                simp only [SparseDBA.repIdx_eq_add, SparseDBA.finalFrontier_eq_qCBase_add,
                  SparseDBA.qCBase_eq_qBBase_add,
                  SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
                  SparseDBA.visBase_eq_repBase_add] at hidx ⊢
                omega)
            · -- `active[s] = 1`, `sym[r] ≠ sym[s]`
              have hsym_ne : S.transitions[r].sym ≠ S.transitions[s].sym := ‹_›
              refine ⟨⟨hub.of_regs_eq (fun i hi => by
                  have h1 : i ≠ rS := fun h => absurd (h ▸ hi) (by decide)
                  have h2 : i ≠ rOffS := fun h => absurd (h ▸ hi) (by decide)
                  have h3 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
                  have h4 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
                  wram_simp [h1, h2, h3, h4]),
                by wram_simp [hur], by wram_simp [huoff], by wram_simp [huar],
                huout, huoth,
                hno_update (fun h => hsym_ne h.2.1.symm)⟩, by wram_simp⟩
            · -- `active[s] ≠ 1`
              have hact_f : S.isActive S.transitions[s] = false := by
                cases h : S.isActive S.transitions[s] <;> simp [h] at hc ⊢
              refine ⟨⟨hub.of_regs_eq (fun i hi => by
                  have h1 : i ≠ rS := fun h => absurd (h ▸ hi) (by decide)
                  have h2 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
                  have h3 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
                  wram_simp [h1, h2, h3]),
                by wram_simp [hur], by wram_simp [huoff], by wram_simp [huar],
                huout, huoth,
                hno_update (fun h => by rw [hact_f] at h; cases h.1)⟩, by wram_simp⟩)
          (by rw [hz1]; wram_simp; exact Nat.zero_le _)
          ⟨hb1', by rw [hz1]; wram_simp [← hr_def], by rw [hz1]; wram_simp, by rw [hz1]; wram_simp,
            by rw [hmem1]; exact hzout,
            fun r' hr' hact' j hj q' hq' hr'ne => by
              rw [hmem1, hzrep r' hr' hact' j hj q' hq'],
            fun j hj q' hq' => by
              rw [hmem1, hzrep r hlt hact_r j hj q' hq']
              simp only [Nat.lt_irrefl, ↓reduceIte]
              refine ⟨fun heq => by simp [heq], fun hne => ⟨fun ⟨_, h0, _⟩ => by
                rw [hz1] at h0; wram_simp at h0, fun _ => by simp [hne]⟩⟩⟩
        refine WP.of_execWithin hz2 ?_
        obtain ⟨hb2, hr2, _, _, hout2, hoth2, hr_fin⟩ := hPz2
        wram_exec [hb2.one_eq, hr2, fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
        refine ⟨?_, ⟨hb2.of_regs_eq (fun i hi => by
              rw [Data.set_regs_of_ne (fun h => absurd (h ▸ hi) (by decide))]),
            hout2,
            fun r' hr' hact' j hj q' hq' => by
              by_cases hr'r : r' = r
              · subst hr'r
                simp only [Nat.lt_succ_self, ↓reduceIte]
                by_cases hq_eq : q' = S.transitions[r].lhs[j]
                · subst hq_eq
                  wram_simp [(hr_fin j hj _ hq').1 rfl, S.replaceState_self hr' hact' hj]
                · by_cases hex : ∃ ts ∈ S.transitions, S.isActive ts = true ∧
                      ts.sym = S.transitions[r].sym ∧ ts.lhs = S.transitions[r].lhs.set j q'
                  · obtain ⟨ts, hts_mem, hts_act, hts_sym, hts_lhs⟩ := hex
                    obtain ⟨sIdx, hsIdx, rfl⟩ := List.mem_iff_getElem.mp hts_mem
                    wram_simp [(hr_fin j hj q' hq').2 hq_eq |>.1
                      ⟨sIdx, hsIdx, hsIdx, hts_act, hts_sym, hts_lhs⟩]
                  · have htrap : S.replaceState r j q' = S.numStates :=
                      (S.replaceState_eq_trap_iff hr' hact' hj hq').mpr
                        fun ts hmem hts_act hts_sym hts_lhs =>
                          hex ⟨ts, hmem, hts_act, hts_sym, hts_lhs⟩
                    rw [htrap]
                    wram_simp [(hr_fin j hj q' hq').2 hq_eq |>.2
                      fun ⟨sIdx, _, hsIdx, h1, h2, h3⟩ =>
                        hex ⟨S.transitions[sIdx], List.getElem_mem hsIdx, h1, h2, h3⟩]
              · wram_simp [hoth2 r' hr' hact' j hj q' hq' hr'r]
                by_cases hlt' : r' < r
                · simp [hlt', show r' < r + 1 by omega]
                · simp [hlt', show ¬r' < r + 1 by omega]⟩, by wram_simp⟩
        rw [hz1]; wram_simp
        simp only [Nat.add_assoc, show 30 + 2 = 32 by rfl]
        omega
      · -- `active[r] ≠ 1`
        have hact_f : S.isActive S.transitions[r] = false := by
          cases h : S.isActive S.transitions[r] <;> simp [h] at hc ⊢
        refine ⟨⟨hzb.of_regs_eq (fun i hi => by
            have h1 : i ≠ rCur := fun h => absurd (h ▸ hi) (by decide)
            have h2 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
            have h3 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
            wram_simp [h1, h2, h3]),
          hzout,
          fun r' hr' hact' j hj q' hq' => by
            wram_simp [hzrep r' hr' hact' j hj q' hq']
            have hne : r' ≠ r := by intro h; subst h; rw [hact_f] at hact'; cases hact'
            by_cases hlt' : r' < r
            · simp [hlt', show r' < r + 1 by omega]
            · simp [hlt', show ¬r' < r + 1 by omega]⟩, by wram_simp⟩)
    (by rw [hy1']; wram_simp; exact Nat.zero_le _)
    ⟨hb1.of_regs_eq (fun i hi => by
        rw [hy1', Data.set_regs_of_ne (fun h => absurd (h ▸ hi) (by decide))]),
      by rw [hy1'_mem]; exact hout1,
      fun r hr hact_r j hj q' hq' => by
        rw [hy1'_mem, hy1']; wram_simp
        simpa [hr, hact_r] using hrep1 r hr j hj q' hq'⟩
  refine WP.of_execWithin hy2 ?_
  obtain ⟨hb2, hout2, hrep2⟩ := hP2
  refine ⟨?_, hb2,
    hin0.of_eq_below (fun a ha => hout2 a (by
      simp only [SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add,
      SparseDBA.reachBase_eq_offBase_add, SparseDBA.offBase_eq_length_add]; omega)),
    hoff0.of_eq_on (fun a _ ha => hout2 a (by
      simp only [SparseDBA.repBase_eq_actBase_add,
      SparseDBA.actBase_eq_reachBase_add]; omega)),
    hact0.of_eq_on (fun a _ ha => hout2 a (by omega)),
    fun r hr hact_r j hj q' hq' => by simpa [hr] using hrep2 r hr hact_r j hj q' hq',
    hvis0.of_eq_on (fun a ha _ => hout2 a (by omega))⟩
  rw [hx0, hy0', hy1']
  wram_simp [SparseDBA.repSize_eq_mul]
  simp only [Nat.add_assoc, show 16 + 2 = 18 by rfl, show 14 + 2 = 16 by rfl]
  omega

end Papers.arxiv_2306_00573
