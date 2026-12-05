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

public import Papers.arxiv_2306_00573.WordRAMProgram
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Correctness and Time Bounds for Word-RAM Phase 0 (Allocation, Reachability & Activity)

Proves exact `Cslib.WordRAM.ExecWithin` specifications for `phase0Alloc` and
`phase0ReachAndActive` of `dtdDecider`, establishing the read-only base-register invariant, the
transition offset table (`OffsetMem`), exact bottom-up reachability (`ReachMem`), and active
transition flags (`ActiveMem`) while keeping the input and visited-triple regions intact.

## Main definitions

* `Papers.arxiv_2306_00573.BaseRegs`, `InputMem`, `OffsetMem`, `ReachMem`, `ActiveMem`,
  `ReplaceMem`, `ZeroVis`: modular memory and register invariants across phases of `dtdDecider`.

## Main results

* `Papers.arxiv_2306_00573.phase0Alloc_spec`: Phase 0A allocates all 8 working arrays and fills
  `offset[0 .. m - 1]`.
* `Papers.arxiv_2306_00573.phase0ReachAndActive_spec`: Phase 0B computes exact bottom-up
  reachability in `n` in-place sweeps and populates `active[0 .. m - 1]`.
-/

public section

namespace Papers.arxiv_2306_00573

open Cslib.WordRAM WordRAMReg

/-! ### Phase 0 structured Word-RAM code -/

/-- **Phase 0A**: Load constants and `[n, m, a]`, allocate all 8 working arrays sequentially via
`alloc`, and compute the transition record offset table `offset[0 .. m - 1]`. -/
@[expose] def phase0Alloc : Code .standard 36 := ram[
  rZero ← #0;
  rOne ← #1;
  rTwo ← #2;
  rThree ← #3;
  rFour ← #4;
  rN ← *rOne;
  rM ← *rTwo;
  rA ← *rThree;
  rN1 ← rN + rOne;
  rFront ← *rZero;
  rFront ← rFront + rOne;
  rCnt ← rM;
  ⟪alloc rFront rCnt rOffBase rCur rZero rOne⟫;
  rCnt ← rN;
  ⟪alloc rFront rCnt rReachBase rCur rZero rOne⟫;
  rCnt ← rM;
  ⟪alloc rFront rCnt rActBase rCur rZero rOne⟫;
  rCnt ← rM * rA;
  rCnt ← rCnt * rN;
  ⟪alloc rFront rCnt rRepBase rCur rZero rOne⟫;
  rCnt ← rN * rN;
  rCnt ← rCnt * rN1;
  ⟪alloc rFront rCnt rVisBase rCur rZero rOne⟫;
  ⟪alloc rFront rCnt rQABase rCur rZero rOne⟫;
  ⟪alloc rFront rCnt rQBBase rCur rZero rOne⟫;
  ⟪alloc rFront rCnt rQCBase rCur rZero rOne⟫;
  rOffR ← rFour + rN;
  rCur ← #0;
  while rCur < rM do [
    rTmp1 ← rOffBase + rCur;
    *rTmp1 ← rOffR;
    rTmp1 ← rOffR + rOne;
    rArity ← *rTmp1;
    rOffR ← rOffR + rThree;
    rOffR ← rOffR + rArity;
    rCur ← rCur + rOne
  ]
]

/-- Inner loop body testing whether `reach[lhs[r][j]] = 1`, clearing `rCurQ` on `0`. -/
@[expose] def checkLhsReachBody : Code .standard 36 := ram[
  rTmp1 ← rOffR + rThree;
  rTmp1 ← rTmp1 + rJ;
  rTmp2 ← *rTmp1;
  rTmp1 ← rReachBase + rTmp2;
  rTmp2 ← *rTmp1;
  if rTmp2 = rZero then [ rCurQ ← #0 ] else [ rTmp1 ← rTmp1 ];
  rJ ← rJ + rOne
]

/-- Single transition step in one reachability sweep round. -/
@[expose] def reachSweepBody : Code .standard 36 := ram[
  rTmp1 ← rOffBase + rCur;
  rOffR ← *rTmp1;
  rTmp1 ← rOffR + rOne;
  rArity ← *rTmp1;
  rCurQ ← #1;
  rJ ← #0;
  while rJ < rArity do [ ⟪checkLhsReachBody⟫ ];
  if rCurQ = rOne then [
    rTmp1 ← rOffR + rTwo;
    rTmp2 ← *rTmp1;
    rTmp1 ← rReachBase + rTmp2;
    *rTmp1 ← rOne
  ] else [
    rTmp1 ← rTmp1
  ];
  rCur ← rCur + rOne
]

/-- Single transition step computing `active[r]`. -/
@[expose] def activeBody : Code .standard 36 := ram[
  rTmp1 ← rOffBase + rCur;
  rOffR ← *rTmp1;
  rTmp1 ← rOffR + rOne;
  rArity ← *rTmp1;
  rCurQ ← #1;
  rJ ← #0;
  while rJ < rArity do [ ⟪checkLhsReachBody⟫ ];
  rTmp1 ← rActBase + rCur;
  *rTmp1 ← rCurQ;
  rCur ← rCur + rOne
]

/-- **Phase 0B**: Compute bottom-up reachability in `n` in-place sweeps and populate `active[m]`. -/
@[expose] def phase0ReachAndActive : Code .standard 36 := ram[
  rCnt ← #0;
  while rCnt < rN do [
    rCur ← #0;
    while rCur < rM do [ ⟪reachSweepBody⟫ ];
    rCnt ← rCnt + rOne
  ];
  rCur ← #0;
  while rCur < rM do [ ⟪activeBody⟫ ]
]

/-! ### Shared register and memory invariants -/

/-- The 17 permanent read-only registers (constants `0..4`, dimensions `n, m, a, n + 1`, and the
8 allocated array base addresses) hold their exact values. -/
structure BaseRegs (S : SparseDBA) (y : Data 36) : Prop where
  /-- `rZero = 0`. -/
  zero_eq : y.regs rZero = 0
  /-- `rOne = 1`. -/
  one_eq : y.regs rOne = 1
  /-- `rTwo = 2`. -/
  two_eq : y.regs rTwo = 2
  /-- `rThree = 3`. -/
  three_eq : y.regs rThree = 3
  /-- `rFour = 4`. -/
  four_eq : y.regs rFour = 4
  /-- `rN = S.numStates`. -/
  n_eq : y.regs rN = S.numStates
  /-- `rM = S.transitions.length`. -/
  m_eq : y.regs rM = S.transitions.length
  /-- `rA = S.maxTransArity`. -/
  a_eq : y.regs rA = S.maxTransArity
  /-- `rN1 = S.numStates + 1`. -/
  n1_eq : y.regs rN1 = S.numStates + 1
  /-- `rOffBase = S.offBase`. -/
  off_eq : y.regs rOffBase = S.offBase
  /-- `rReachBase = S.reachBase`. -/
  reach_eq : y.regs rReachBase = S.reachBase
  /-- `rActBase = S.actBase`. -/
  act_eq : y.regs rActBase = S.actBase
  /-- `rRepBase = S.repBase`. -/
  rep_eq : y.regs rRepBase = S.repBase
  /-- `rVisBase = S.visBase`. -/
  vis_eq : y.regs rVisBase = S.visBase
  /-- `rQABase = S.qABase`. -/
  qA_eq : y.regs rQABase = S.qABase
  /-- `rQBBase = S.qBBase`. -/
  qB_eq : y.regs rQBBase = S.qBBase
  /-- `rQCBase = S.qCBase`. -/
  qC_eq : y.regs rQCBase = S.qCBase

/-- Preserving registers `0 .. 16` preserves `BaseRegs`. -/
theorem BaseRegs.of_regs_eq {S : SparseDBA} {y y' : Data 36} (h : BaseRegs S y)
    (heq : ∀ i : Fin 36, i.val ≤ 16 → y'.regs i = y.regs i) : BaseRegs S y' where
  zero_eq := (heq rZero (by decide)).trans h.zero_eq
  one_eq := (heq rOne (by decide)).trans h.one_eq
  two_eq := (heq rTwo (by decide)).trans h.two_eq
  three_eq := (heq rThree (by decide)).trans h.three_eq
  four_eq := (heq rFour (by decide)).trans h.four_eq
  n_eq := (heq rN (by decide)).trans h.n_eq
  m_eq := (heq rM (by decide)).trans h.m_eq
  a_eq := (heq rA (by decide)).trans h.a_eq
  n1_eq := (heq rN1 (by decide)).trans h.n1_eq
  off_eq := (heq rOffBase (by decide)).trans h.off_eq
  reach_eq := (heq rReachBase (by decide)).trans h.reach_eq
  act_eq := (heq rActBase (by decide)).trans h.act_eq
  rep_eq := (heq rRepBase (by decide)).trans h.rep_eq
  vis_eq := (heq rVisBase (by decide)).trans h.vis_eq
  qA_eq := (heq rQABase (by decide)).trans h.qA_eq
  qB_eq := (heq rQBBase (by decide)).trans h.qB_eq
  qC_eq := (heq rQCBase (by decide)).trans h.qC_eq

/-- Input memory cells `0 .. (wordEncode S).length` match `Data.init (wordEncode S)`. -/
@[expose] def InputMem (S : SparseDBA) (m : ℕ → ℕ) : Prop :=
  ∀ a ≤ (S.wordEncode).length, m a = (Data.init (r := 36) S.wordEncode).mem a

/-- Transition offset array `offset[0 .. m - 1]` holds `S.transOffset r`. -/
@[expose] def OffsetMem (S : SparseDBA) (m : ℕ → ℕ) : Prop :=
  ∀ r < S.transitions.length, m (S.offBase + r) = S.transOffset r

/-- Reachability array `reach[0 .. n - 1]` matches `S.reachIter S.numStates`. -/
@[expose] def ReachMem (S : SparseDBA) (m : ℕ → ℕ) : Prop :=
  ∀ q < S.numStates, m (S.reachBase + q) = (S.reachIter S.numStates q).toNat

/-- Active-transition array `active[0 .. m - 1]` matches `S.isActive`. -/
@[expose] def ActiveMem (S : SparseDBA) (m : ℕ → ℕ) : Prop :=
  ∀ r (hr : r < S.transitions.length), m (S.actBase + r) = (S.isActive S.transitions[r]).toNat

/-- Replacement table `replace[r, j, q']` matches `S.replaceState r j q'` on active transitions. -/
@[expose] def ReplaceMem (S : SparseDBA) (m : ℕ → ℕ) : Prop :=
  ∀ r (hr : r < S.transitions.length), S.isActive S.transitions[r] = true →
    ∀ j (_ : j < S.transitions[r].lhs.length), ∀ q' < S.numStates,
      m (S.repBase + S.repIdx r j q') = S.replaceState r j q'

/-- Visited-triple array `vis[0 .. N - 1]` is all zeros. -/
@[expose] def ZeroVis (S : SparseDBA) (m : ℕ → ℕ) : Prop :=
  ∀ i < S.tripleCount, m (S.visBase + i) = 0

/-! ### Accessor and memory-frame lemmas -/

theorem InputMem.final {S : SparseDBA} {m : ℕ → ℕ} (h : InputMem S m) {q : ℕ}
    (hq : q < S.numStates) : m (4 + q) = (S.isFinal q).toNat := by
  have hle : 4 + q ≤ S.wordEncode.length := by rw [S.length_wordEncode]; omega
  rw [h _ hle]
  exact S.init_mem_wordEncode.2.2.2.2.1 q hq

theorem InputMem.sym {S : SparseDBA} {m : ℕ → ℕ} (h : InputMem S m) {r : ℕ}
    (hr : r < S.transitions.length) : m (S.transOffset r) = S.transitions[r].sym := by
  have hle : S.transOffset r ≤ S.wordEncode.length := by
    have := S.transOffset_add_le hr; omega
  rw [h _ hle]
  exact (S.init_mem_wordEncode.2.2.2.2.2 r hr).1

theorem InputMem.arity {S : SparseDBA} {m : ℕ → ℕ} (h : InputMem S m) {r : ℕ}
    (hr : r < S.transitions.length) :
    m (S.transOffset r + 1) = S.transitions[r].lhs.length := by
  have hle : S.transOffset r + 1 ≤ S.wordEncode.length := by
    have := S.transOffset_add_le hr; omega
  rw [h _ hle]
  exact (S.init_mem_wordEncode.2.2.2.2.2 r hr).2.1

theorem InputMem.rhs {S : SparseDBA} {m : ℕ → ℕ} (h : InputMem S m) {r : ℕ}
    (hr : r < S.transitions.length) : m (S.transOffset r + 2) = S.transitions[r].rhs := by
  have hle : S.transOffset r + 2 ≤ S.wordEncode.length := by
    have := S.transOffset_add_le hr; omega
  rw [h _ hle]
  exact (S.init_mem_wordEncode.2.2.2.2.2 r hr).2.2.1

theorem InputMem.lhs {S : SparseDBA} {m : ℕ → ℕ} (h : InputMem S m) {r : ℕ}
    (hr : r < S.transitions.length) {j : ℕ} (hj : j < S.transitions[r].lhs.length) :
    m (S.transOffset r + 3 + j) = S.transitions[r].lhs[j] := by
  have hle : S.transOffset r + 3 + j ≤ S.wordEncode.length := by
    have := S.transOffset_add_le hr; omega
  rw [h _ hle]
  exact (S.init_mem_wordEncode.2.2.2.2.2 r hr).2.2.2 j hj

theorem InputMem.of_eq_below {S : SparseDBA} {m₁ m₂ : ℕ → ℕ} (h : InputMem S m₁)
    (heq : ∀ a ≤ S.wordEncode.length, m₂ a = m₁ a) : InputMem S m₂ :=
  fun a ha => (heq a ha).trans (h a ha)

theorem OffsetMem.of_eq_on {S : SparseDBA} {m₁ m₂ : ℕ → ℕ} (h : OffsetMem S m₁)
    (heq : ∀ a, S.offBase ≤ a → a < S.reachBase → m₂ a = m₁ a) : OffsetMem S m₂ :=
  fun r hr => (heq (S.offBase + r) (by omega) (by simp only [SparseDBA.reachBase_eq_offBase_add]
                                                  omega)).trans
    (h r hr)

theorem ActiveMem.of_eq_on {S : SparseDBA} {m₁ m₂ : ℕ → ℕ} (h : ActiveMem S m₁)
    (heq : ∀ a, S.actBase ≤ a → a < S.repBase → m₂ a = m₁ a) : ActiveMem S m₂ :=
  fun r hr => (heq (S.actBase + r) (by omega) (by simp only [SparseDBA.repBase_eq_actBase_add]
                                                  omega)).trans
    (h r hr)

theorem ZeroVis.of_eq_on {S : SparseDBA} {m₁ m₂ : ℕ → ℕ} (h : ZeroVis S m₁)
    (heq : ∀ a, S.visBase ≤ a → a < S.qABase → m₂ a = m₁ a) : ZeroVis S m₂ :=
  fun i hi => (heq (S.visBase + i) (by omega) (by simp only [SparseDBA.qABase_eq_visBase_add]
                                                  omega)).trans
    (h i hi)

theorem InputMem.update_of_ge {S : SparseDBA} {m : ℕ → ℕ} (h : InputMem S m) {a v : ℕ}
    (ha : S.offBase ≤ a) : InputMem S (Function.update m a v) :=
  h.of_eq_below fun b hb =>
    Function.update_of_ne (by simp only [SparseDBA.offBase_eq_length_add] at ha; omega) v m

theorem OffsetMem.update_of_ge {S : SparseDBA} {m : ℕ → ℕ} (h : OffsetMem S m) {a v : ℕ}
    (ha : S.reachBase ≤ a) : OffsetMem S (Function.update m a v) :=
  h.of_eq_on fun b _ hb => Function.update_of_ne (by omega) v m

theorem ActiveMem.update_of_ge {S : SparseDBA} {m : ℕ → ℕ} (h : ActiveMem S m) {a v : ℕ}
    (ha : S.repBase ≤ a) : ActiveMem S (Function.update m a v) :=
  h.of_eq_on fun b _ hb => Function.update_of_ne (by omega) v m

theorem ZeroVis.update_of_lt {S : SparseDBA} {m : ℕ → ℕ} (h : ZeroVis S m) {a v : ℕ}
    (ha : a < S.visBase) : ZeroVis S (Function.update m a v) :=
  h.of_eq_on fun b hb _ => Function.update_of_ne (by omega) v m

/-! ### Phase 0A: Allocation and transition offsets -/

/-- Reusable wrapper around `alloc_exec` preventing deep nested `Function.update` terms. -/
private theorem alloc_step {w f k : ℕ} {result : Fin 36} {x : Data 36}
    (hd : [rFront, rCnt, result, rCur, rZero, rOne].Nodup)
    (hf : x.regs rFront = f) (hk : x.regs rCnt = k)
    (h1 : Fits w 1) (hfk : Fits w (f + k)) :
    ∃ y, ExecWithin w (alloc rFront rCnt result rCur rZero rOne) x y (4 * k + 7) ∧
      y.regs result = f ∧ y.regs rFront = f + k ∧ y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      (∀ i, i ≠ rFront → i ≠ result → i ≠ rCur → i ≠ rZero → i ≠ rOne → y.regs i = x.regs i) ∧
      y.mem = clear x.mem f k := by
  have he := alloc_exec (w := w) (frontier := rFront) (count := rCnt) (result := result)
    (cur := rCur) (zero := rZero) (one := rOne) hd h1 (by rw [hf, hk]; exact hfk)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨_, hfr, hfu, hfz, hfo⟩, _, ⟨hru, hrz, hro⟩, ⟨huz, huo⟩, hzo, -⟩ := hd
  refine ⟨_, he.within.mono (by rw [hk]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Function.update_of_ne hru, Function.update_of_ne (Ne.symm hfr), hf]
  · simp [Function.update_of_ne hfu, hf, hk]
  · simp [Function.update_of_ne (Ne.symm huz), Function.update_of_ne (Ne.symm hfz),
      Function.update_of_ne (Ne.symm hrz)]
  · simp [Function.update_of_ne (Ne.symm huo), Function.update_of_ne (Ne.symm hfo),
      Function.update_of_ne (Ne.symm hro)]
  · intro i h1' h2' h3' h4' h5'
    simp [Function.update_of_ne h3', Function.update_of_ne h1', Function.update_of_ne h2',
      Function.update_of_ne h5', Function.update_of_ne h4']
  · simp [hf, hk]

private theorem clear_eq_of_lt {m : ℕ → ℕ} {b k a : ℕ} (h : a < b) :
    clear m b k a = m a :=
  clear_of_not_owns (by simp only [Block.Owns]; omega)

private theorem clear_eq_zero_of_mem {m : ℕ → ℕ} {b k a : ℕ} (h1 : b ≤ a) (h2 : a < b + k) :
    clear m b k a = 0 :=
  clear_of_owns ⟨h1, h2⟩

/-- **Phase 0A specification**: starting from `Data.init S.wordEncode`, `phase0Alloc` executes
within `16 * N + 4 * M + 17 * m + 4 * n + 100` instructions, sets all 17 base registers, keeps
input memory intact, fills `offset[0 .. m - 1]`, and leaves `reach[0 .. n - 1]` and
`vis[0 .. N - 1]` zeroed. -/
theorem phase0Alloc_spec (S : SparseDBA) {w : ℕ} (hw : logWidth 6 S.inputSize ≤ w) :
    ∃ y, ExecWithin w phase0Alloc (.init S.wordEncode) y
        (16 * S.tripleCount + 4 * S.repSize + 17 * S.transitions.length + 4 * S.numStates + 100) ∧
      BaseRegs S y ∧ InputMem S y.mem ∧ OffsetMem S y.mem ∧
      (∀ q < S.numStates, y.mem (S.reachBase + q) = 0) ∧ ZeroVis S y.mem := by
  have hfit : ∀ v ≤ S.finalFrontier, Fits w v := fun _ hv => S.fits_of_le_finalFrontier hw hv
  have hle_all : (S.wordEncode.length + 1 ≤ S.finalFrontier) ∧
      (S.offBase ≤ S.finalFrontier) ∧ (S.reachBase ≤ S.finalFrontier) ∧
      (S.actBase ≤ S.finalFrontier) ∧ (S.repBase ≤ S.finalFrontier) ∧
      (S.visBase ≤ S.finalFrontier) ∧ (S.qABase ≤ S.finalFrontier) ∧
      (S.qBBase ≤ S.finalFrontier) ∧ (S.qCBase ≤ S.finalFrontier) ∧
      (S.numStates + 1 ≤ S.finalFrontier) ∧ (S.transitions.length ≤ S.finalFrontier) ∧
      (S.maxTransArity ≤ S.finalFrontier) ∧ (4 ≤ S.finalFrontier) ∧
      (S.transitions.length * S.maxTransArity ≤ S.finalFrontier) ∧
      (S.numStates * S.numStates ≤ S.finalFrontier) ∧
      (S.repSize ≤ S.finalFrontier) ∧ (S.tripleCount ≤ S.finalFrontier) := by
    have hL : 3 + S.numStates ≤ S.wordEncode.length := by rw [S.length_wordEncode]; omega
    have h1 : S.transitions.length * S.maxTransArity ≤ S.repSize ∨ S.numStates = 0 := by
      rcases Nat.eq_zero_or_pos S.numStates with hn0 | hnpos
      · exact Or.inr hn0
      · left; simp only [SparseDBA.repSize_eq_mul]; exact Nat.le_mul_of_pos_right _ hnpos
    have hma_le : S.transitions.length * S.maxTransArity ≤
        S.wordEncode.length + S.repSize + 4 * S.tripleCount := by
      rcases h1 with hle | hn0
      · omega
      · have hm0 : S.transitions.length = 0 := by
          cases ht : S.transitions with
          | nil => rfl
          | cons t tl =>
            have hwf := S.wf_transitions t (by rw [ht]; exact List.mem_cons_self ..)
            omega
        rw [hm0, Nat.zero_mul]; omega
    have hnn_le : S.numStates * S.numStates ≤ S.tripleCount := by
      simp only [SparseDBA.tripleCount_eq_mul]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
      SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
      SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
      SparseDBA.actBase_eq_reachBase_add, SparseDBA.reachBase_eq_offBase_add,
      SparseDBA.offBase_eq_length_add] at hma_le ⊢
    have htrans_le : S.transitions.length ≤ S.wordEncode.length := by
      have := S.transitions_length_le_automatonSize
      have := S.automatonSize_le_length_wordEncode
      omega
    have ha_le : S.maxTransArity ≤ S.wordEncode.length := by
      have := S.maxTransArity_le_automatonSize
      have := S.automatonSize_le_length_wordEncode
      omega
    omega
  obtain ⟨hL1_le, hoff_le, hrch_le, hact_le, hrep_le, hvis_le, hqA_le, hqB_le, hqC_le,
    hn1_le, hm_le, ha_le, h4_le, hma_le, hnn_le, hrepS_le, htrC_le⟩ := hle_all
  have hrep_mul_le : S.transitions.length * S.maxTransArity * S.numStates ≤ S.finalFrontier :=
    hrepS_le
  have htr_mul_le : S.numStates * S.numStates * (S.numStates + 1) ≤ S.finalFrontier := htrC_le
  have h1fit : Fits w 1 := hfit 1 (by omega)
  have hinit := S.init_mem_wordEncode
  refine WP.exists_execWithin ?_
  unfold phase0Alloc
  wram_exec [Data.init_regs, hinit.1, hinit.2.1, hinit.2.2.1, hinit.2.2.2.1,
    fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
  -- Alloc 1: offset[m]
  refine WP.name fun x0 hx0 => ?_
  have hx0_mem : x0.mem = (Data.init (r := 36) S.wordEncode).mem := by rw [hx0]; rfl
  obtain ⟨y1, hy1, hy1_off, hy1_fr, hy1_z, hy1_o, hy1_pres, hy1_mem⟩ :=
    alloc_step (w := w) (f := S.offBase) (k := S.transitions.length) (result := rOffBase)
      (x := x0) (by decide) (by rw [hx0]; wram_simp [SparseDBA.offBase_eq_length_add])
      (by rw [hx0]; wram_simp) h1fit (hfit _ hrch_le)
  refine WP.of_execWithin hy1 ?_
  have hy1_n : y1.regs rN = S.numStates := by
    rw [hy1_pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx0]; wram_simp
  have hy1_m : y1.regs rM = S.transitions.length := by
    rw [hy1_pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx0]; wram_simp
  have hy1_a : y1.regs rA = S.maxTransArity := by
    rw [hy1_pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx0]; wram_simp
  have hy1_n1 : y1.regs rN1 = S.numStates + 1 := by
    rw [hy1_pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx0]; wram_simp
  wram_exec [hy1_n]
  refine WP.name fun x1 hx1 => ?_
  have hx1_mem : x1.mem = y1.mem := by rw [hx1]; rfl
  -- Alloc 2: reach[n]
  obtain ⟨y2, hy2, hy2_rch, hy2_fr, hy2_z, hy2_o, hy2_pres, hy2_mem⟩ :=
    alloc_step (w := w) (f := S.reachBase) (k := S.numStates) (result := rReachBase)
      (x := x1) (by decide) (by rw [hx1]; wram_simp [hy1_fr]; rfl)
      (by rw [hx1]; wram_simp) h1fit (hfit _ hact_le)
  refine WP.of_execWithin hy2 ?_
  have hy2_m : y2.regs rM = S.transitions.length := by
    rw [hy2_pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx1]
    wram_simp [hy1_m]
  wram_exec [hy2_m]
  refine WP.name fun x2 hx2 => ?_
  have hx2_mem : x2.mem = y2.mem := by rw [hx2]; rfl
  -- Alloc 3: active[m]
  obtain ⟨y3, hy3, hy3_act, hy3_fr, hy3_z, hy3_o, hy3_pres, hy3_mem⟩ :=
    alloc_step (w := w) (f := S.actBase) (k := S.transitions.length) (result := rActBase)
      (x := x2) (by decide) (by rw [hx2]; wram_simp [hy2_fr]; rfl)
      (by rw [hx2]; wram_simp) h1fit (hfit _ hrep_le)
  refine WP.of_execWithin hy3 ?_
  have p13 : ∀ i : Fin 36, i ≠ rFront → i ≠ rReachBase → i ≠ rActBase →
      i ≠ rCur → i ≠ rZero → i ≠ rOne → i ≠ rCnt → y3.regs i = y1.regs i := by
    intro i h1' h2' h3' h4' h5' h6' h7'
    rw [hy3_pres i h1' h3' h4' h5' h6', hx2, Data.set_regs_of_ne h7',
      hy2_pres i h1' h2' h4' h5' h6', hx1, Data.set_regs_of_ne h7']
  have hy3_n : y3.regs rN = S.numStates := by
    rw [p13 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hy1_n
  have hy3_m : y3.regs rM = S.transitions.length := by
    rw [p13 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hy1_m
  have hy3_a : y3.regs rA = S.maxTransArity := by
    rw [p13 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hy1_a
  wram_exec [hy3_m, hy3_a, hy3_n, fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
  refine WP.name fun x3 hx3 => ?_
  have hx3_mem : x3.mem = y3.mem := by rw [hx3]; rfl
  -- Alloc 4: replace[m * a * n]
  obtain ⟨y4, hy4, hy4_rep, hy4_fr, hy4_z, hy4_o, hy4_pres, hy4_mem⟩ :=
    alloc_step (w := w) (f := S.repBase) (k := S.repSize) (result := rRepBase)
      (x := x3) (by decide) (by rw [hx3]; wram_simp [hy3_fr]; rfl)
      (by rw [hx3]; wram_simp [SparseDBA.repSize_eq_mul]) h1fit (hfit _ hvis_le)
  refine WP.of_execWithin hy4 ?_
  have hy4_n : y4.regs rN = S.numStates := by
    rw [hy4_pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx3]
    wram_simp [hy3_n]
  have hy4_n1 : y4.regs rN1 = S.numStates + 1 := by
    rw [hy4_pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx3]
    wram_simp
    rw [p13 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hy1_n1
  wram_exec [hy4_n, hy4_n1, fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
  refine WP.name fun x4 hx4 => ?_
  have hx4_mem : x4.mem = y4.mem := by rw [hx4]; rfl
  -- Alloc 5: vis[N]
  obtain ⟨y5, hy5, hy5_vis, hy5_fr, hy5_z, hy5_o, hy5_pres, hy5_mem⟩ :=
    alloc_step (w := w) (f := S.visBase) (k := S.tripleCount) (result := rVisBase)
      (x := x4) (by decide) (by rw [hx4]; wram_simp [hy4_fr]; rfl)
      (by rw [hx4]; wram_simp [SparseDBA.tripleCount_eq_mul]) h1fit (hfit _ hqA_le)
  refine WP.of_execWithin hy5 ?_
  have h5_cnt : y5.regs rCnt = S.tripleCount := by
    rw [hy5_pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx4]
    wram_simp [SparseDBA.tripleCount_eq_mul]
  -- Alloc 6: qA[N]
  obtain ⟨y6, hy6, hy6_qA, hy6_fr, hy6_z, hy6_o, hy6_pres, hy6_mem⟩ :=
    alloc_step (w := w) (f := S.qABase) (k := S.tripleCount) (result := rQABase)
      (x := y5) (by decide) hy5_fr h5_cnt h1fit (hfit _ hqB_le)
  refine WP.seq (WP.of_execWithin hy6 ?_)
  have h6_cnt : y6.regs rCnt = S.tripleCount := by
    rw [hy6_pres _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h5_cnt
  -- Alloc 7: qB[N]
  obtain ⟨y7, hy7, hy7_qB, hy7_fr, hy7_z, hy7_o, hy7_pres, hy7_mem⟩ :=
    alloc_step (w := w) (f := S.qBBase) (k := S.tripleCount) (result := rQBBase)
      (x := y6) (by decide) hy6_fr h6_cnt h1fit (hfit _ hqC_le)
  refine WP.seq (WP.of_execWithin hy7 ?_)
  have h7_cnt : y7.regs rCnt = S.tripleCount := by
    rw [hy7_pres _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h6_cnt
  -- Alloc 8: qC[N]
  obtain ⟨y8, hy8, hy8_qC, _, hy8_z, hy8_o, hy8_pres, hy8_mem⟩ :=
    alloc_step (w := w) (f := S.qCBase) (k := S.tripleCount) (result := rQCBase)
      (x := y7) (by decide) hy7_fr h7_cnt h1fit (hfit _ le_rfl)
  refine WP.seq (WP.of_execWithin hy8 ?_)
  have hbase8 : BaseRegs S y8 := by
    have p58 : ∀ i : Fin 36, i ≠ rFront → i ≠ rVisBase → i ≠ rQABase → i ≠ rQBBase →
        i ≠ rQCBase → i ≠ rCur → i ≠ rZero → i ≠ rOne → i ≠ rCnt → y8.regs i = y4.regs i := by
      intro i h1' h2' h3' h4' h5' h6' h7' h8' h9'
      rw [hy8_pres i h1' h5' h6' h7' h8', hy7_pres i h1' h4' h6' h7' h8',
        hy6_pres i h1' h3' h6' h7' h8', hy5_pres i h1' h2' h6' h7' h8', hx4]
      wram_simp [h9']
    have p18 : ∀ i : Fin 36, i.val ≤ 9 → i ≠ rZero → i ≠ rOne → y8.regs i = y1.regs i := by
      intro i hi h0 h1
      have hfr : i ≠ rFront := fun h => absurd (h ▸ hi) (by decide)
      have hcu : i ≠ rCur := fun h => absurd (h ▸ hi) (by decide)
      have hcn : i ≠ rCnt := fun h => absurd (h ▸ hi) (by decide)
      rw [p58 i hfr (fun h => absurd (h ▸ hi) (by decide)) (fun h => absurd (h ▸ hi) (by decide))
        (fun h => absurd (h ▸ hi) (by decide)) (fun h => absurd (h ▸ hi) (by decide))
        hcu h0 h1 hcn,
        hy4_pres i hfr (fun h => absurd (h ▸ hi) (by decide)) hcu h0 h1, hx3,
        Data.set_regs_of_ne hcn, Data.set_regs_of_ne hcn,
        p13 i hfr (fun h => absurd (h ▸ hi) (by decide)) (fun h => absurd (h ▸ hi) (by decide))
          hcu h0 h1 hcn]
    refine ⟨hy8_z, hy8_o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hy8_qC⟩
    · rw [p18 _ (by decide) (by decide) (by decide),
        hy1_pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx0]; wram_simp
    · rw [p18 _ (by decide) (by decide) (by decide),
        hy1_pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx0]; wram_simp
    · rw [p18 _ (by decide) (by decide) (by decide),
        hy1_pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx0]; wram_simp
    · rw [p18 _ (by decide) (by decide) (by decide)]; exact hy1_n
    · rw [p18 _ (by decide) (by decide) (by decide)]; exact hy1_m
    · rw [p18 _ (by decide) (by decide) (by decide)]; exact hy1_a
    · rw [p18 _ (by decide) (by decide) (by decide)]; exact hy1_n1
    · rw [p18 _ (by decide) (by decide) (by decide)]; exact hy1_off
    · rw [p58 _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide),
        hy4_pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx3,
        Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
        hy3_pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx2,
        Data.set_regs_of_ne (by decide)]
      exact hy2_rch
    · rw [p58 _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide),
        hy4_pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx3,
        Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide)]
      exact hy3_act
    · rw [p58 _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]
      exact hy4_rep
    · rw [hy8_pres _ (by decide) (by decide) (by decide) (by decide) (by decide),
        hy7_pres _ (by decide) (by decide) (by decide) (by decide) (by decide),
        hy6_pres _ (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hy5_vis
    · rw [hy8_pres _ (by decide) (by decide) (by decide) (by decide) (by decide),
        hy7_pres _ (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hy6_qA
    · rw [hy8_pres _ (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hy7_qB
  have hin8 : InputMem S y8.mem := by
    intro a ha
    rw [hy8_mem, clear_eq_of_lt (by
      simp only [SparseDBA.qCBase_eq_qBBase_add, SparseDBA.qBBase_eq_qABase_add,
        SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add,
        SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add,
        SparseDBA.reachBase_eq_offBase_add, SparseDBA.offBase_eq_length_add]; omega),
      hy7_mem, clear_eq_of_lt (by
        simp only [SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
        SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
        SparseDBA.actBase_eq_reachBase_add, SparseDBA.reachBase_eq_offBase_add,
        SparseDBA.offBase_eq_length_add]; omega),
      hy6_mem, clear_eq_of_lt (by
        simp only [SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add,
        SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add,
        SparseDBA.reachBase_eq_offBase_add, SparseDBA.offBase_eq_length_add]; omega),
      hy5_mem, clear_eq_of_lt (by
        simp only [SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
        SparseDBA.actBase_eq_reachBase_add, SparseDBA.reachBase_eq_offBase_add,
        SparseDBA.offBase_eq_length_add]; omega),
      hx4_mem, hy4_mem, clear_eq_of_lt (by
        simp only [SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add,
        SparseDBA.reachBase_eq_offBase_add, SparseDBA.offBase_eq_length_add]; omega),
      hx3_mem, hy3_mem, clear_eq_of_lt (by
        simp only [SparseDBA.actBase_eq_reachBase_add, SparseDBA.reachBase_eq_offBase_add,
        SparseDBA.offBase_eq_length_add]; omega),
      hx2_mem, hy2_mem, clear_eq_of_lt (by
        simp only [SparseDBA.reachBase_eq_offBase_add, SparseDBA.offBase_eq_length_add]; omega),
      hx1_mem, hy1_mem, clear_eq_of_lt (by simp only [SparseDBA.offBase_eq_length_add]; omega),
        hx0_mem]
  have hrch8 : ∀ q < S.numStates, y8.mem (S.reachBase + q) = 0 := by
    intro q hq
    rw [hy8_mem, clear_eq_of_lt (by
      simp only [SparseDBA.qCBase_eq_qBBase_add, SparseDBA.qBBase_eq_qABase_add,
        SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add,
        SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add]; omega),
      hy7_mem, clear_eq_of_lt (by
        simp only [SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
        SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
        SparseDBA.actBase_eq_reachBase_add]; omega),
      hy6_mem, clear_eq_of_lt (by
        simp only [SparseDBA.qABase_eq_visBase_add, SparseDBA.visBase_eq_repBase_add,
        SparseDBA.repBase_eq_actBase_add, SparseDBA.actBase_eq_reachBase_add]; omega),
      hy5_mem, clear_eq_of_lt (by
        simp only [SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
        SparseDBA.actBase_eq_reachBase_add]; omega),
      hx4_mem, hy4_mem, clear_eq_of_lt (by simp only [SparseDBA.repBase_eq_actBase_add,
        SparseDBA.actBase_eq_reachBase_add]; omega),
      hx3_mem, hy3_mem, clear_eq_of_lt (by simp only [SparseDBA.actBase_eq_reachBase_add]; omega),
      hx2_mem, hy2_mem, clear_eq_zero_of_mem (by omega) (by omega)]
  have hvis8 : ZeroVis S y8.mem := by
    intro i hi
    rw [hy8_mem, clear_eq_of_lt (by
      simp only [SparseDBA.qCBase_eq_qBBase_add, SparseDBA.qBBase_eq_qABase_add,
        SparseDBA.qABase_eq_visBase_add]; omega),
      hy7_mem, clear_eq_of_lt (by simp only [SparseDBA.qBBase_eq_qABase_add,
        SparseDBA.qABase_eq_visBase_add]; omega),
      hy6_mem, clear_eq_of_lt (by simp only [SparseDBA.qABase_eq_visBase_add]; omega),
      hy5_mem, clear_eq_zero_of_mem (by omega) (by omega)]
  have h4n_le : 4 + S.numStates ≤ S.finalFrontier := by
    have hL : 3 + S.numStates ≤ S.wordEncode.length := by rw [S.length_wordEncode]; omega
    omega
  wram_exec [hbase8.four_eq, hbase8.n_eq, fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
  refine WP.name fun x8 hx8 => ?_
  have hx8_mem : x8.mem = y8.mem := by rw [hx8]; rfl
  -- Offset loop via `ExecWithin.loop_count`
  let POff (r : ℕ) (z : Data 36) : Prop :=
    BaseRegs S z ∧ InputMem S z.mem ∧
    z.regs rOffR = S.transOffset r ∧
    (∀ i < r, z.mem (S.offBase + i) = S.transOffset i) ∧
    (∀ q < S.numStates, z.mem (S.reachBase + q) = 0) ∧
    ZeroVis S z.mem
  obtain ⟨yEnd, hyEnd, hPEnd, _⟩ := ExecWithin.loop_count
    (w := w) (B := .standard) (x := x8)
    (body := ram[
      rTmp1 ← rOffBase + rCur;
      *rTmp1 ← rOffR;
      rTmp1 ← rOffR + rOne;
      rArity ← *rTmp1;
      rOffR ← rOffR + rThree;
      rOffR ← rOffR + rArity;
      rCur ← rCur + rOne
    ])
    (index := rCur) (limit := rM) (N := S.transitions.length) (T := 7) POff
    (fun z hz => hz.1.m_eq)
    (fun z hz hlt => by
      obtain ⟨hb, hin, hoffR, hoffPref, hrch, hvis⟩ := hz
      set r := z.regs rCur with hr_def
      have htr_arity : z.mem (S.transOffset r + 1) = S.transitions[r].lhs.length := hin.arity hlt
      have hstep_le : S.transOffset r + 3 + S.transitions[r].lhs.length ≤ S.finalFrontier := by
        have := S.transOffset_add_le hlt
        simp only [SparseDBA.offBase_eq_length_add] at hoff_le; omega
      have hoffr_le : S.offBase + r ≤ S.finalFrontier := by
        simp only [SparseDBA.reachBase_eq_offBase_add] at hrch_le; omega
      have hr1_le : r + 1 ≤ S.finalFrontier := by omega
      have hne_tr : S.transOffset r + 1 ≠ S.offBase + r := by
        have := S.transOffset_add_le hlt; simp only [SparseDBA.offBase_eq_length_add]; omega
      refine WP.exists_execWithin ?_
      wram_exec [hb.off_eq, hb.one_eq, hb.three_eq, hoffR, ← hr_def, htr_arity,
        fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
      refine ⟨⟨hb.of_regs_eq (fun i hi => by
            have h1 : i ≠ rCur := fun h => absurd (h ▸ hi) (by decide)
            have h2 : i ≠ rOffR := fun h => absurd (h ▸ hi) (by decide)
            have h3 : i ≠ rArity := fun h => absurd (h ▸ hi) (by decide)
            have h4 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
            wram_simp [h1, h2, h3, h4]),
          hin.update_of_ge (by omega),
          by wram_simp [Data.write_mem_of_ne hne_tr, htr_arity, S.transOffset_succ hlt],
          fun i hi => by
            by_cases hir : i = r
            · subst hir; wram_simp
            · wram_simp [Data.write_mem_of_ne (show S.offBase + i ≠ S.offBase + r by omega)]
              exact hoffPref i (by omega),
          fun q hq => by
            wram_simp [Data.write_mem_of_ne (show S.reachBase + q ≠ S.offBase + r by
              simp only [SparseDBA.reachBase_eq_offBase_add]; omega)]
            exact hrch q hq,
          hvis.update_of_lt (by
            simp only [SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
            SparseDBA.actBase_eq_reachBase_add, SparseDBA.reachBase_eq_offBase_add]; omega)⟩,
        by wram_simp⟩)
    (by rw [hx8]; wram_simp; exact Nat.zero_le _)
    ⟨hbase8.of_regs_eq (fun i hi => by
        rw [hx8]
        have h1 : i ≠ rCur := fun h => absurd (h ▸ hi) (by decide)
        have h2 : i ≠ rOffR := fun h => absurd (h ▸ hi) (by decide)
        wram_simp [h1, h2]),
      hx8_mem ▸ hin8, by rw [hx8]; wram_simp [S.transOffset_zero],
      fun _ h => by rw [hx8] at h; wram_simp at h, hx8_mem ▸ hrch8, hx8_mem ▸ hvis8⟩
  refine WP.of_execWithin hyEnd ?_
  refine ⟨?_, hPEnd.1, hPEnd.2.1, hPEnd.2.2.2.1, hPEnd.2.2.2.2.1, hPEnd.2.2.2.2.2⟩
  rw [hx8]; wram_simp
  omega

/-! ### Phase 0B: Bottom-up reachability and active transition flags -/

private theorem wordEncode_succ_le_finalFrontier (S : SparseDBA) :
    S.wordEncode.length + 1 ≤ S.finalFrontier := by
  simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
    SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
    SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
    SparseDBA.actBase_eq_reachBase_add, SparseDBA.reachBase_eq_offBase_add,
    SparseDBA.offBase_eq_length_add]
  omega

/-- Exact specification of the inner loop `while rJ < rArity do [ checkLhsReachBody ]`:
reads `reach[lhs[r][j]]` for `j = 0 .. k[r] - 1` without modifying memory, leaving `rCurQ = 1`
iff every LHS state has `reach[p] ≠ 0`, and `rCurQ = 0` otherwise. -/
private theorem checkLhsReach_loop_spec (S : SparseDBA) {w r : ℕ}
    (hw : logWidth 6 S.inputSize ≤ w) (hr : r < S.transitions.length) {x : Data 36}
    (hb : BaseRegs S x) (hin : InputMem S x.mem)
    (hoffR : x.regs rOffR = S.transOffset r) (har : x.regs rArity = S.transitions[r].lhs.length)
    (hJ0 : x.regs rJ = 0) (hQ1 : x.regs rCurQ = 1)
    (hrch01 : ∀ q < S.numStates, x.mem (S.reachBase + q) ≤ 1) :
    ∃ y, ExecWithin w (.loop (.lt rJ rArity) checkLhsReachBody) x y
        (S.transitions[r].lhs.length * 11 + 2) ∧
      y.mem = x.mem ∧
      (∀ i, i ≠ rJ → i ≠ rCurQ → i ≠ rTmp1 → i ≠ rTmp2 → y.regs i = x.regs i) ∧
      y.regs rCurQ = if (∀ j : Fin S.transitions[r].lhs.length,
          x.mem (S.reachBase + S.transitions[r].lhs[j.val]) = 1) then 1 else 0 := by
  have hfit : ∀ v ≤ S.finalFrontier, Fits w v := fun _ hv => S.fits_of_le_finalFrontier hw hv
  have hwf := S.wf_transitions _ (List.getElem_mem hr)
  let P (k : ℕ) (z : Data 36) : Prop :=
    z.mem = x.mem ∧
    (∀ i, i ≠ rJ → i ≠ rCurQ → i ≠ rTmp1 → i ≠ rTmp2 → z.regs i = x.regs i) ∧
    z.regs rCurQ = if (∀ j : Fin S.transitions[r].lhs.length, j.val < k →
        x.mem (S.reachBase + S.transitions[r].lhs[j.val]) = 1) then 1 else 0
  obtain ⟨y, hy, hPy, _⟩ := ExecWithin.loop_count
    (w := w) (B := .standard) (body := checkLhsReachBody) (x := x)
    (index := rJ) (limit := rArity) (N := S.transitions[r].lhs.length) (T := 9) P
    (fun z hz => (hz.2.1 rArity (by decide) (by decide) (by decide) (by decide)).trans har)
    (fun z hz hlt => by
      obtain ⟨hmem, hpres, hcurQ⟩ := hz
      set j := z.regs rJ with hj_def
      have hz_offR : z.regs rOffR = S.transOffset r :=
        (hpres rOffR (by decide) (by decide) (by decide) (by decide)).trans hoffR
      have hz_three : z.regs rThree = 3 :=
        (hpres rThree (by decide) (by decide) (by decide) (by decide)).trans hb.three_eq
      have hz_one : z.regs rOne = 1 :=
        (hpres rOne (by decide) (by decide) (by decide) (by decide)).trans hb.one_eq
      have hz_zero : z.regs rZero = 0 :=
        (hpres rZero (by decide) (by decide) (by decide) (by decide)).trans hb.zero_eq
      have hz_rch : z.regs rReachBase = S.reachBase :=
        (hpres rReachBase (by decide) (by decide) (by decide) (by decide)).trans hb.reach_eq
      have hlhs : z.mem (S.transOffset r + 3 + j) = S.transitions[r].lhs[j] := by
        rw [hmem]; exact hin.lhs hr hlt
      have hqj_lt : S.transitions[r].lhs[j] < S.numStates := hwf.2.2.1 _ (List.getElem_mem hlt)
      have haddr1 : S.transOffset r + 3 + j ≤ S.finalFrontier := by
        have := S.transOffset_add_le hr
        have := wordEncode_succ_le_finalFrontier S
        omega
      have haddr2 : S.reachBase + S.transitions[r].lhs[j] ≤ S.finalFrontier := by
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
          SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
          SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
          SparseDBA.actBase_eq_reachBase_add]; omega
      have hj1_le : j + 1 ≤ S.finalFrontier := by
        have := S.transOffset_add_le hr
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
          SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
          SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
          SparseDBA.actBase_eq_reachBase_add, SparseDBA.reachBase_eq_offBase_add,
          SparseDBA.offBase_eq_length_add]; omega
      refine WP.exists_execWithin ?_
      unfold checkLhsReachBody
      wram_exec [hz_offR, hz_three, hz_one, hz_zero, hz_rch, ← hj_def, hlhs,
        fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
      · -- branch: `z.mem (reachBase + lhs[j]) = 0`
        have hzero' : x.mem (S.reachBase + S.transitions[r].lhs[j]) = 0 := by rwa [← hmem]
        refine ⟨⟨hmem, fun i h1 h2 h3 h4 => by wram_simp [h1, h2, h3, h4, hpres], ?_⟩,
          by wram_simp⟩
        wram_simp
        have hnot : ¬ ∀ i : Fin S.transitions[r].lhs.length, i.val ≤ j →
            x.mem (S.reachBase + S.transitions[r].lhs[i.val]) = 1 := by
          intro hall
          have h1 := hall ⟨j, hlt⟩ le_rfl
          rw [hzero'] at h1
          omega
        simp [hnot]
      · -- branch: `z.mem (reachBase + lhs[j]) ≠ 0`, so `= 1`
        have hone : x.mem (S.reachBase + S.transitions[r].lhs[j]) = 1 := by
          have := hrch01 _ hqj_lt
          rw [hmem] at hc
          omega
        refine ⟨⟨hmem, fun i h1 h2 h3 h4 => by wram_simp [h1, h2, h3, h4, hpres], ?_⟩,
          by wram_simp⟩
        wram_simp [hcurQ]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2; intro i hi
          by_cases hij : i.val = j
          · simp only [hij]; exact hone
          · exact h1 i (by omega)
        · exfalso; exact h1 fun i hi => h2 i (by omega)
        · rfl)
    (by rw [hJ0]; exact Nat.zero_le _)
    ⟨rfl, fun _ _ _ _ _ => rfl, by simp [hQ1, hJ0]⟩
  refine ⟨y, hy.mono (by rw [hJ0, Nat.sub_zero]), hPy.1, hPy.2.1, ?_⟩
  rw [hPy.2.2]
  simp only [Fin.isLt, forall_const]

/-- Soundness invariant on the `reach[0 .. n - 1]` array during Phase 0B. -/
private def ReachSound (S : SparseDBA) (m : ℕ → ℕ) : Prop :=
  ∀ q (hq : q < S.numStates),
    m (S.reachBase + q) ≤ 1 ∧ (m (S.reachBase + q) = 1 → S.toDBA.Reachable ⟨q, hq⟩)

/-- One full sweep `r = 0 .. m - 1` of `reachSweepBody`. -/
private theorem reachSweep_loop_spec (S : SparseDBA) {w : ℕ}
    (hw : logWidth 6 S.inputSize ≤ w) {x : Data 36}
    (hb : BaseRegs S x) (hin : InputMem S x.mem) (hoff : OffsetMem S x.mem)
    (hcur0 : x.regs rCur = 0) (hsound : ReachSound S x.mem) :
    ∃ y, ExecWithin w (.loop (.lt rCur rM) reachSweepBody) x y
        (S.transitions.length * (11 * S.maxTransArity + 20) + 2) ∧
      BaseRegs S y ∧ y.regs rCnt = x.regs rCnt ∧
      ReachSound S y.mem ∧
      (∀ q < S.numStates, x.mem (S.reachBase + q) = 1 → y.mem (S.reachBase + q) = 1) ∧
      (∀ r (hr : r < S.transitions.length),
        (∀ p ∈ S.transitions[r].lhs, x.mem (S.reachBase + p) = 1) →
        y.mem (S.reachBase + S.transitions[r].rhs) = 1) ∧
      (∀ a, ¬(S.reachBase ≤ a ∧ a < S.actBase) → y.mem a = x.mem a) := by
  have hfit : ∀ v ≤ S.finalFrontier, Fits w v := fun _ hv => S.fits_of_le_finalFrontier hw hv
  let P (k : ℕ) (z : Data 36) : Prop :=
    BaseRegs S z ∧ z.regs rCnt = x.regs rCnt ∧ ReachSound S z.mem ∧
    (∀ q < S.numStates, x.mem (S.reachBase + q) = 1 → z.mem (S.reachBase + q) = 1) ∧
    (∀ r (hr : r < k), ∀ hrm : r < S.transitions.length,
      (∀ p ∈ S.transitions[r].lhs, x.mem (S.reachBase + p) = 1) →
      z.mem (S.reachBase + S.transitions[r].rhs) = 1) ∧
    (∀ a, ¬(S.reachBase ≤ a ∧ a < S.actBase) → z.mem a = x.mem a)
  obtain ⟨y, hy, hPy, _⟩ := ExecWithin.loop_count
    (w := w) (B := .standard) (body := reachSweepBody) (x := x)
    (index := rCur) (limit := rM) (N := S.transitions.length)
    (T := 11 * S.maxTransArity + 18) P
    (fun z hz => hz.1.m_eq)
    (fun z hz hlt => by
      obtain ⟨hzb, hzcnt, hzsound, hzmono, hzstep, hzout⟩ := hz
      set r := z.regs rCur with hr_def
      have hzin : InputMem S z.mem :=
        hin.of_eq_below fun a ha => hzout a (by
          simp only [SparseDBA.reachBase_eq_offBase_add,
          SparseDBA.offBase_eq_length_add]; omega)
      have hzoff : OffsetMem S z.mem :=
        hoff.of_eq_on fun a _ ha => hzout a (by omega)
      have hwf := S.wf_transitions _ (List.getElem_mem hlt)
      have hlen_le : S.transitions[r].lhs.length ≤ S.maxTransArity :=
        S.lhs_length_le_maxTransArity (List.getElem_mem hlt)
      have haddr_off : S.offBase + r ≤ S.finalFrontier := by
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
          SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
          SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
          SparseDBA.actBase_eq_reachBase_add, SparseDBA.reachBase_eq_offBase_add]; omega
      have haddr_tr : S.transOffset r + 2 ≤ S.finalFrontier := by
        have := S.transOffset_add_le hlt
        have := wordEncode_succ_le_finalFrontier S
        omega
      have haddr_rhs : S.reachBase + S.transitions[r].rhs ≤ S.finalFrontier := by
        have := hwf.2.2.2
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
          SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
          SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
          SparseDBA.actBase_eq_reachBase_add]; omega
      have hr1_le : r + 1 ≤ S.finalFrontier := by
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
          SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
          SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
          SparseDBA.actBase_eq_reachBase_add, SparseDBA.reachBase_eq_offBase_add]; omega
      refine WP.exists_execWithin ?_
      unfold reachSweepBody
      wram_exec [hzb.off_eq, hzb.one_eq, ← hr_def, hzoff r hlt, hzin.arity hlt,
        fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
      refine WP.name fun z1 hz1 => ?_
      have hb1 : BaseRegs S z1 := hzb.of_regs_eq fun i hi => by
        rw [hz1]
        have h1 : i ≠ rJ := fun h => absurd (h ▸ hi) (by decide)
        have h2 : i ≠ rCurQ := fun h => absurd (h ▸ hi) (by decide)
        have h3 : i ≠ rArity := fun h => absurd (h ▸ hi) (by decide)
        have h4 : i ≠ rOffR := fun h => absurd (h ▸ hi) (by decide)
        have h5 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
        wram_simp [h1, h2, h3, h4, h5]
      have hmem1 : z1.mem = z.mem := by rw [hz1]; rfl
      obtain ⟨z2, hz2, hmem2, hpres2, hQ2⟩ := checkLhsReach_loop_spec S hw hlt hb1
        (by rw [hmem1]; exact hzin) (by rw [hz1]; wram_simp) (by rw [hz1]; wram_simp)
        (by rw [hz1]; wram_simp) (by rw [hz1]; wram_simp)
        (fun q hq => by rw [hmem1]; exact (hzsound q hq).1)
      refine WP.of_execWithin hz2 ?_
      have hmem2' : z2.mem = z.mem := hmem2.trans hmem1
      have hb2 : BaseRegs S z2 := hb1.of_regs_eq fun i hi =>
        hpres2 i (fun h => absurd (h ▸ hi) (by decide)) (fun h => absurd (h ▸ hi) (by decide))
          (fun h => absurd (h ▸ hi) (by decide)) (fun h => absurd (h ▸ hi) (by decide))
      have hz2_offR : z2.regs rOffR = S.transOffset r := by
        rw [hpres2 rOffR (by decide) (by decide) (by decide) (by decide), hz1]; wram_simp
      have hz2_cur : z2.regs rCur = r := by
        rw [hpres2 rCur (by decide) (by decide) (by decide) (by decide), hz1]; wram_simp [← hr_def]
      have hz2_cnt : z2.regs rCnt = x.regs rCnt := by
        rw [hpres2 rCnt (by decide) (by decide) (by decide) (by decide), hz1]
        wram_simp [hzcnt]
      have hz2_rhs : z2.mem (S.transOffset r + 2) = S.transitions[r].rhs := by
        rw [hmem2']; exact hzin.rhs hlt
      wram_exec [hb2.one_eq, hb2.two_eq, hb2.reach_eq, hz2_offR, hz2_cur, hz2_rhs, hQ2,
        fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
      · -- `rCurQ = 1`: all LHS states are already marked `1`, so mark `rhs` as `1`
        have hall : ∀ j : Fin S.transitions[r].lhs.length,
            z.mem (S.reachBase + S.transitions[r].lhs[j.val]) = 1 := by
          by_contra hnot
          have hnot1 : ¬ ∀ j : Fin S.transitions[r].lhs.length,
              z1.mem (S.reachBase + S.transitions[r].lhs[j.val]) = 1 := by
            simpa [hmem1] using hnot
          simp only [hnot1, ↓reduceIte] at hc
          omega
        have hrhs_reach : S.toDBA.Reachable ⟨S.transitions[r].rhs, hwf.2.2.2⟩ := by
          have hact : S.isActive S.transitions[r] = true := by
            rw [S.isActive_iff]
            intro p hp
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
            have hp_lt := hwf.2.2.1 _ hp
            exact (S.reachIter_iff_reachable ⟨_, hp_lt⟩).mpr ((hzsound _ hp_lt).2 (hall ⟨j, hj⟩))
          exact (S.reachIter_iff_reachable _).mp
            (S.isActive_rhs_reachable (List.getElem_mem hlt) hact)
        refine ⟨⟨hb2.of_regs_eq (fun i hi => by
            have h1 : i ≠ rCur := fun h => absurd (h ▸ hi) (by decide)
            have h2 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
            have h3 : i ≠ rTmp2 := fun h => absurd (h ▸ hi) (by decide)
            wram_simp [h1, h2, h3]),
          by wram_simp [hz2_cnt],
          fun q hq => by
            by_cases hqr : q = S.transitions[r].rhs
            · subst hqr; wram_simp; exact fun _ => hrhs_reach
            · wram_simp [Data.write_mem_of_ne (show S.reachBase + q ≠
                S.reachBase + S.transitions[r].rhs by omega), hmem2']
              exact hzsound q hq,
          fun q hq hx1 => by
            by_cases hqr : q = S.transitions[r].rhs
            · subst hqr; wram_simp
            · wram_simp [Data.write_mem_of_ne (show S.reachBase + q ≠
                S.reachBase + S.transitions[r].rhs by omega), hmem2']
              exact hzmono q hq hx1,
          fun r' hr' hr'm hall_x => by
            by_cases hr'r : r' = r
            · subst hr'r; wram_simp
            · by_cases hqr : S.transitions[r'].rhs = S.transitions[r].rhs
              · rw [hqr]; wram_simp
              · wram_simp [Data.write_mem_of_ne (show S.reachBase + S.transitions[r'].rhs ≠
                  S.reachBase + S.transitions[r].rhs by omega), hmem2']
                exact hzstep r' (by omega) hr'm hall_x,
          fun a ha => by
            wram_simp [Data.write_mem_of_ne (show a ≠ S.reachBase + S.transitions[r].rhs by
              have := hwf.2.2.2; simp only [SparseDBA.actBase_eq_reachBase_add] at ha; omega),
                hmem2']
            exact hzout a ha⟩, by wram_simp⟩
      · -- `rCurQ ≠ 1`: some LHS state is `0`, so memory unchanged
        have hnot_all : ¬ ∀ j : Fin S.transitions[r].lhs.length,
            z.mem (S.reachBase + S.transitions[r].lhs[j.val]) = 1 := by
          intro hall
          have hall1 : ∀ j : Fin S.transitions[r].lhs.length,
              z1.mem (S.reachBase + S.transitions[r].lhs[j.val]) = 1 := by
            simpa [hmem1] using hall
          simp [hall1] at hc
        refine ⟨⟨hb2.of_regs_eq (fun i hi => by
            have h1 : i ≠ rCur := fun h => absurd (h ▸ hi) (by decide)
            have h2 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
            wram_simp [h1, h2]),
          by wram_simp [hz2_cnt],
          by wram_simp [hmem2']; exact hzsound,
          by intro q hq hx1; wram_simp [hmem2']; exact hzmono q hq hx1,
          fun r' hr' hr'm hall_x => by
            by_cases hr'r : r' = r
            · subst hr'r
              exfalso
              apply hnot_all
              intro j
              exact hzmono _ (hwf.2.2.1 _ (List.getElem_mem j.isLt))
                (hall_x _ (List.getElem_mem j.isLt))
            · wram_simp [hmem2']; exact hzstep r' (by omega) hr'm hall_x,
          fun a ha => by wram_simp [hmem2']; exact hzout a ha⟩, by wram_simp⟩)
    (by rw [hcur0]; exact Nat.zero_le _)
    ⟨hb, rfl, hsound, fun _ _ h => h, fun _ h => by omega, fun _ _ => rfl⟩
  refine ⟨y, hy.mono (by rw [hcur0, Nat.sub_zero]), hPy.1, hPy.2.1, hPy.2.2.1,
    hPy.2.2.2.1, fun r hr => hPy.2.2.2.2.1 r hr hr, hPy.2.2.2.2.2⟩

/-- **Phase 0B specification**: computes exact bottom-up reachability in `n` sweeps and populates
`active[0 .. m - 1]`. -/
theorem phase0ReachAndActive_spec (S : SparseDBA) {w : ℕ} (hw : logWidth 6 S.inputSize ≤ w)
    {x : Data 36} (hb : BaseRegs S x) (hin : InputMem S x.mem) (hoff : OffsetMem S x.mem)
    (hrch0 : ∀ q < S.numStates, x.mem (S.reachBase + q) = 0) (hvis : ZeroVis S x.mem) :
    ∃ y, ExecWithin w phase0ReachAndActive x y
        (S.numStates * (S.transitions.length * (11 * S.maxTransArity + 20) + 6) +
          S.transitions.length * (11 * S.maxTransArity + 16) + 8) ∧
      BaseRegs S y ∧ InputMem S y.mem ∧ OffsetMem S y.mem ∧
      ReachMem S y.mem ∧ ActiveMem S y.mem ∧ ZeroVis S y.mem := by
  have hfit : ∀ v ≤ S.finalFrontier, Fits w v := fun _ hv => S.fits_of_le_finalFrontier hw hv
  have h1fit : Fits w 1 := hfit 1 (by
    have hL : 3 ≤ S.wordEncode.length := by rw [S.length_wordEncode]; omega
    have := wordEncode_succ_le_finalFrontier S
    omega)
  refine WP.exists_execWithin ?_
  unfold phase0ReachAndActive
  wram_exec [fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
  refine WP.name fun x0 hx0 => ?_
  have hx0_mem : x0.mem = x.mem := by rw [hx0]; rfl
  -- Outer loop: `n` rounds of `reachSweep_loop_spec`
  let PRound (d : ℕ) (z : Data 36) : Prop :=
    BaseRegs S z ∧ ReachSound S z.mem ∧
    (∀ q, S.reachIter d q = true → q < S.numStates ∧ z.mem (S.reachBase + q) = 1) ∧
    (∀ a, ¬(S.reachBase ≤ a ∧ a < S.actBase) → z.mem a = x.mem a)
  obtain ⟨y1, hy1, hP1, _⟩ := ExecWithin.loop_count
    (w := w) (B := .standard) (x := x0)
    (body := ram[
      rCur ← #0;
      while rCur < rM do [ ⟪reachSweepBody⟫ ];
      rCnt ← rCnt + rOne
    ])
    (index := rCnt) (limit := rN) (N := S.numStates)
    (T := S.transitions.length * (11 * S.maxTransArity + 20) + 4) PRound
    (fun z hz => hz.1.n_eq)
    (fun z hz hlt => by
      obtain ⟨hzb, hzsound, hzge, hzout⟩ := hz
      set d := z.regs rCnt with hd_def
      have hzin : InputMem S z.mem :=
        hin.of_eq_below fun a ha => hzout a (by
          simp only [SparseDBA.reachBase_eq_offBase_add,
          SparseDBA.offBase_eq_length_add]; omega)
      have hzoff : OffsetMem S z.mem := hoff.of_eq_on fun a _ ha => hzout a (by omega)
      refine WP.exists_execWithin ?_
      wram_exec [fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
      refine WP.name fun z1 hz1 => ?_
      have hb1 : BaseRegs S z1 := hzb.of_regs_eq fun i hi => by
        rw [hz1, Data.set_regs_of_ne (fun h => absurd (h ▸ hi) (by decide))]
      have hmem1 : z1.mem = z.mem := by rw [hz1]; rfl
      obtain ⟨z2, hz2, hb2, hcnt2, hsound2, hmono2, hstep2, hout2⟩ :=
        reachSweep_loop_spec S hw hb1 (hmem1 ▸ hzin) (hmem1 ▸ hzoff) (by rw [hz1]; wram_simp)
          (hmem1 ▸ hzsound)
      refine WP.of_execWithin hz2 ?_
      have hcnt2' : z2.regs rCnt = d := hcnt2.trans (by rw [hz1]; wram_simp [← hd_def])
      have hd1_le : d + 1 ≤ S.finalFrontier := by
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
          SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
          SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
          SparseDBA.actBase_eq_reachBase_add]; omega
      wram_exec [hb2.one_eq, hcnt2', fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
      refine ⟨⟨hb2.of_regs_eq (fun i hi => by
            rw [Data.set_regs_of_ne (fun h => absurd (h ▸ hi) (by decide))]),
          hsound2,
          fun q hq => by
            rw [S.reachIter_succ_iff] at hq
            rcases hq with hprev | ⟨t, hmem, hrhs, hlhs⟩
            · obtain ⟨hqlt, hq1⟩ := hzge q hprev
              exact ⟨hqlt, hmono2 q hqlt (by rw [hmem1]; exact hq1)⟩
            · obtain ⟨rIdx, hrIdx, rfl⟩ := List.mem_iff_getElem.mp hmem
              subst hrhs
              refine ⟨(S.wf_transitions _ hmem).2.2.2, hstep2 rIdx hrIdx ?_⟩
              intro p hp
              rw [hmem1]
              exact (hzge p (hlhs p hp)).2,
          fun a ha => (hout2 a ha).trans (hmem1 ▸ hzout a ha)⟩, by wram_simp⟩)
    (by rw [hx0]; wram_simp; exact Nat.zero_le _)
    ⟨hb.of_regs_eq (fun i hi => by
        rw [hx0, Data.set_regs_of_ne (fun h => absurd (h ▸ hi) (by decide))]),
      fun q hq => ⟨by rw [hx0_mem, hrch0 q hq]; omega,
        fun h => by rw [hx0_mem, hrch0 q hq] at h; omega⟩,
      (fun q hq => by rw [hx0] at hq; wram_simp at hq; rw [S.reachIter_zero] at hq; cases hq),
      fun _ _ => by rw [hx0_mem]⟩
  refine WP.of_execWithin hy1 ?_
  obtain ⟨hb1, hsound1, hge1, hout1⟩ := hP1
  have hrch1 : ReachMem S y1.mem := by
    intro q hq
    cases h : S.reachIter S.numStates q with
    | true => exact (hge1 q h).2
    | false =>
      have hle := (hsound1 q hq).1
      by_contra hne
      have h1 : y1.mem (S.reachBase + q) = 1 := by simp only [Bool.toNat_false] at hne; omega
      have hreach := (hsound1 q hq).2 h1
      have htrue := (S.reachIter_iff_reachable ⟨q, hq⟩).mpr hreach
      rw [h] at htrue; cases htrue
  have hin1 : InputMem S y1.mem :=
    hin.of_eq_below fun a ha => hout1 a (by
      simp only [SparseDBA.reachBase_eq_offBase_add,
      SparseDBA.offBase_eq_length_add]; omega)
  have hoff1 : OffsetMem S y1.mem := hoff.of_eq_on fun a _ ha => hout1 a (by omega)
  have hvis1 : ZeroVis S y1.mem :=
    hvis.of_eq_on fun a ha _ => hout1 a (by
      simp only [SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
      SparseDBA.actBase_eq_reachBase_add] at ha ⊢; omega)
  wram_exec [fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
  refine WP.name fun y1' hy1' => ?_
  have hy1'_mem : y1'.mem = y1.mem := by rw [hy1']; rfl
  -- Active loop: `r = 0 .. m - 1`
  let PAct (k : ℕ) (z : Data 36) : Prop :=
    BaseRegs S z ∧
    (∀ r (hr : r < k), ∀ hrm : r < S.transitions.length,
      z.mem (S.actBase + r) = (S.isActive S.transitions[r]).toNat) ∧
    (∀ a, ¬(S.actBase ≤ a ∧ a < S.repBase) → z.mem a = y1.mem a)
  obtain ⟨y2, hy2, hP2, _⟩ := ExecWithin.loop_count
    (w := w) (B := .standard) (body := activeBody) (x := y1')
    (index := rCur) (limit := rM) (N := S.transitions.length)
    (T := 11 * S.maxTransArity + 14) PAct
    (fun z hz => hz.1.m_eq)
    (fun z hz hlt => by
      obtain ⟨hzb, hzact, hzout⟩ := hz
      set r := z.regs rCur with hr_def
      have hzin : InputMem S z.mem :=
        hin1.of_eq_below fun a ha => hzout a (by
          simp only [SparseDBA.actBase_eq_reachBase_add,
          SparseDBA.reachBase_eq_offBase_add, SparseDBA.offBase_eq_length_add]; omega)
      have hzoff : OffsetMem S z.mem :=
        hoff1.of_eq_on fun a _ ha => hzout a (by simp only [SparseDBA.actBase_eq_reachBase_add]
                                                 omega)
      have hzrch : ReachMem S z.mem := fun q hq =>
        (hzout (S.reachBase + q) (by simp only [SparseDBA.actBase_eq_reachBase_add]
                                     omega)).trans (hrch1 q hq)
      have hlen_le : S.transitions[r].lhs.length ≤ S.maxTransArity :=
        S.lhs_length_le_maxTransArity (List.getElem_mem hlt)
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
      have haddr_act : S.actBase + r ≤ S.finalFrontier := by
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
          SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
          SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add]; omega
      have hr1_le : r + 1 ≤ S.finalFrontier := by
        simp only [SparseDBA.finalFrontier_eq_qCBase_add, SparseDBA.qCBase_eq_qBBase_add,
          SparseDBA.qBBase_eq_qABase_add, SparseDBA.qABase_eq_visBase_add,
          SparseDBA.visBase_eq_repBase_add, SparseDBA.repBase_eq_actBase_add,
          SparseDBA.actBase_eq_reachBase_add, SparseDBA.reachBase_eq_offBase_add]; omega
      refine WP.exists_execWithin ?_
      unfold activeBody
      wram_exec [hzb.off_eq, hzb.one_eq, ← hr_def, hzoff r hlt, hzin.arity hlt,
        fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
      refine WP.name fun z1 hz1 => ?_
      have hb1' : BaseRegs S z1 := hzb.of_regs_eq fun i hi => by
        rw [hz1]
        have h1 : i ≠ rJ := fun h => absurd (h ▸ hi) (by decide)
        have h2 : i ≠ rCurQ := fun h => absurd (h ▸ hi) (by decide)
        have h3 : i ≠ rArity := fun h => absurd (h ▸ hi) (by decide)
        have h4 : i ≠ rOffR := fun h => absurd (h ▸ hi) (by decide)
        have h5 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
        wram_simp [h1, h2, h3, h4, h5]
      have hmem1 : z1.mem = z.mem := by rw [hz1]; rfl
      obtain ⟨z2, hz2, hmem2, hpres2, hQ2⟩ := checkLhsReach_loop_spec S hw hlt hb1'
        (by rw [hmem1]; exact hzin) (by rw [hz1]; wram_simp) (by rw [hz1]; wram_simp)
        (by rw [hz1]; wram_simp) (by rw [hz1]; wram_simp)
        (fun q hq => by rw [hmem1, hzrch q hq]; cases S.reachIter S.numStates q <;> decide)
      refine WP.of_execWithin hz2 ?_
      have hmem2' : z2.mem = z.mem := hmem2.trans hmem1
      have hb2' : BaseRegs S z2 := hb1'.of_regs_eq fun i hi =>
        hpres2 i (fun h => absurd (h ▸ hi) (by decide)) (fun h => absurd (h ▸ hi) (by decide))
          (fun h => absurd (h ▸ hi) (by decide)) (fun h => absurd (h ▸ hi) (by decide))
      have hz2_cur : z2.regs rCur = r := by
        rw [hpres2 rCur (by decide) (by decide) (by decide) (by decide), hz1]; wram_simp [← hr_def]
      have hQ_eq : z2.regs rCurQ = (S.isActive S.transitions[r]).toNat := by
        rw [hQ2]
        have hwf := S.wf_transitions _ (List.getElem_mem hlt)
        cases hact : S.isActive S.transitions[r] with
        | true =>
          have hall : ∀ j : Fin S.transitions[r].lhs.length,
              z1.mem (S.reachBase + S.transitions[r].lhs[j.val]) = 1 := by
            intro j
            rw [hmem1, hzrch _ (hwf.2.2.1 _ (List.getElem_mem j.isLt))]
            rw [(S.isActive_iff _).mp hact _ (List.getElem_mem j.isLt)]
            rfl
          simp [hall]
        | false =>
          have hnot : ¬ ∀ j : Fin S.transitions[r].lhs.length,
              z1.mem (S.reachBase + S.transitions[r].lhs[j.val]) = 1 := by
            intro hall
            have hact' : S.isActive S.transitions[r] = true := by
              rw [S.isActive_iff]
              intro p hp
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
              have h1 := hall ⟨j, hj⟩
              rw [hmem1, hzrch _ (hwf.2.2.1 _ hp)] at h1
              cases hri : S.reachIter S.numStates S.transitions[r].lhs[j] with
              | true => rfl
              | false => rw [hri] at h1; cases h1
            rw [hact] at hact'; cases hact'
          simp [hnot]
      wram_exec [hb2'.act_eq, hb2'.one_eq, hz2_cur, hQ_eq,
        fun v (hv : v ≤ S.finalFrontier) => hfit v hv]
      refine ⟨⟨hb2'.of_regs_eq (fun i hi => by
            have h1 : i ≠ rCur := fun h => absurd (h ▸ hi) (by decide)
            have h2 : i ≠ rTmp1 := fun h => absurd (h ▸ hi) (by decide)
            wram_simp [h1, h2]),
          fun r' hr' hr'm => by
            by_cases hr'r : r' = r
            · subst hr'r; wram_simp
            · wram_simp [Data.write_mem_of_ne (show S.actBase + r' ≠ S.actBase + r by omega),
                hmem2']
              exact hzact r' (by omega) hr'm,
          fun a ha => by
            wram_simp [Data.write_mem_of_ne (show a ≠ S.actBase + r by
              simp only [SparseDBA.repBase_eq_actBase_add] at ha; omega), hmem2']
            exact hzout a ha⟩, by wram_simp⟩)
    (by rw [hy1']; wram_simp; exact Nat.zero_le _)
    ⟨hb1.of_regs_eq (fun i hi => by
        rw [hy1', Data.set_regs_of_ne (fun h => absurd (h ▸ hi) (by decide))]),
      fun _ h => by rw [hy1'] at h; wram_simp at h, fun _ _ => by rw [hy1'_mem]⟩
  refine WP.of_execWithin hy2 ?_
  obtain ⟨hb2, hact2, hout2⟩ := hP2
  refine ⟨?_, hb2,
    hin1.of_eq_below (fun a ha => hout2 a (by
      simp only [SparseDBA.actBase_eq_reachBase_add, SparseDBA.reachBase_eq_offBase_add,
      SparseDBA.offBase_eq_length_add]; omega)),
    hoff1.of_eq_on (fun a _ ha => hout2 a (by simp only [SparseDBA.actBase_eq_reachBase_add]
                                              omega)),
    fun q hq => (hout2 (S.reachBase + q) (by simp only [SparseDBA.actBase_eq_reachBase_add]
                                             omega)).trans
      (hrch1 q hq),
    fun r hr => hact2 r hr hr,
    hvis1.of_eq_on (fun a ha _ => hout2 a (by
      simp only [SparseDBA.visBase_eq_repBase_add,
      SparseDBA.repBase_eq_actBase_add] at ha ⊢; omega))⟩
  rw [hx0, hy1']
  wram_simp
  simp only [Nat.add_assoc, show 4 + 2 = 6 by rfl, show 14 + 2 = 16 by rfl]
  omega

end Papers.arxiv_2306_00573
