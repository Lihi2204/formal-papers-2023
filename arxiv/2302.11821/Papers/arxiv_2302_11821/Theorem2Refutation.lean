module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijie Han, Sanjeev Saxena, "Storage in
   Computational Geometry", arXiv:2302.11821, https://arxiv.org/abs/2302.11821. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11821.Theorem2Transcendence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 2 Refutation: Constant-Storage Point Location Impossibility (`arXiv:2302.11821`)

This module proves a refutation of the constant-storage planar point-location claim of
Theorem 2 (`main.tex:464-465`, Section 5) of Yijie Han and Sanjeev Saxena, *Storage in
Computational Geometry* (`arXiv:2302.11821`).

Not only does Section 5's proof strictly depend on the refuted real-number packing of
Sections 2–3 (Theorem 1), the constant-storage point-location claim is itself irreparably
false in both upstream `Cslib.GenericRAM.Algebraic.real` and `realAlgebraicFloorModel` (exact
real arithmetic + unit-cost `floor` + unbounded `ℕ` words and bitwise operations, with
arbitrary finite query time):

For any `c < n`, there exists a genuine `2 * (n + 1)`-triangle planar subdivision
`T : StripTriangulation n` of `[0, 1]^2` (whose `n` vertical split coordinates
`0 < x₀ < ... < x_{n-1} < 1` are algebraically independent over `ℚ`) such that no memory
storing at most `c` distinct real numbers (plus arbitrary `ℕ` words in all remaining cells)
allows any finite-time `realAlgebraicFloorModel` or `Cslib.GenericRAM.Algebraic.real` program
to answer point-location queries correctly on `[0, 1]^2`.

## Main results

* `stripTriangulation_nonempty`: non-vacuity witness for `StripTriangulation n` for all `n`.
* `pointQueryRegs`, `SolvesPointLocationAlgFloor`, and `SolvesPointLocationAlg`: query-register
  encoding and exact planar point-location specifications on `StripTriangulation n`.
* `theorem2_constant_storage_refuted_algebraicFloorRAM` and
  `theorem2_constant_storage_refuted_algebraicRealRAM`: refutations of constant-storage
  planar point location (`main.tex:464-465`) in `realAlgebraicFloorModel` and upstream
  `Cslib.GenericRAM.Algebraic.real`.
* `pointLocation_linear_storage_nonvacuous`: standing-hypothesis non-vacuity witness showing
  that when `c = 1 = n`, a concrete 17-instruction `Cslib.GenericRAM.Algebraic.real` program
  solves planar point location on every `StripTriangulation 1` for all query points in
  `[0, 1]^2`.
-/

public section

namespace Papers.arxiv_2302_11821

open Cslib.GenericRAM

/-! ### Non-vacuity of `StripTriangulation` and point-location specifications -/

/-- Unconditional non-vacuity witness: `StripTriangulation n` is inhabited for every `n : ℕ`. -/
theorem stripTriangulation_nonempty (n : ℕ) : Nonempty (StripTriangulation n) := by
  refine ⟨{
    xs := fun i ↦ (i.1 + 1 : ℝ) / (n + 1 : ℝ)
    strictMono := by
      intro i j hij
      have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hlt : (i.1 + 1 : ℝ) < (j.1 + 1 : ℝ) := by exact_mod_cast Nat.succ_lt_succ hij
      exact div_lt_div_of_pos_right hlt hpos
    mem_Ioo := by
      intro i
      have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      refine ⟨div_pos (by positivity) hpos, (div_lt_one hpos).mpr ?_⟩
      exact_mod_cast Nat.succ_lt_succ i.isLt
  }⟩

/-- Standard initial register file placing query point `(p 0, p 1)` in registers `0` and `1`
and word `0` in all remaining registers (for `r ≥ 2`). -/
def pointQueryRegs {r : ℕ} (hr : 2 ≤ r) (p : EuclideanSpace ℝ (Fin 2)) : Fin r → ℕ ⊕ ℝ :=
  fun i ↦
    if i = ⟨0, by omega⟩ then .inr (p 0)
    else if i = ⟨1, by omega⟩ then .inr (p 1)
    else .inl 0

/-- Predicate asserting that `prog` solves planar point location on `T : StripTriangulation n`
in `realAlgebraicFloorModel` using stored memory `mem` with at most `c` real numbers: for every
query point `p ∈ [0, 1]^2`, `prog` halts with a valid face index `idx : Fin (2 * (n + 1))`
such that `p ∈ T.triangle idx`. -/
def SolvesPointLocationAlgFloor {n r : ℕ} (hr : 2 ≤ r) (c : ℕ)
    (prog : Program realAlgebraicFloorModel r) (T : StripTriangulation n) : Prop :=
  ∃ mem : ℕ → ℕ ⊕ ℝ, HasRealStorageBound c mem ∧
    ∀ p : EuclideanSpace ℝ (Fin 2),
      0 ≤ p 0 → p 0 ≤ 1 → 0 ≤ p 1 → p 1 ≤ 1 →
      ∃ (idx : Fin (2 * (n + 1))) (steps : ℕ),
        p ∈ T.triangle idx ∧
        Executes () prog ⟨0, ⟨pointQueryRegs hr p, mem⟩⟩ (.inl idx.1) steps

/-- Predicate asserting that `prog` solves planar point location on `T : StripTriangulation n`
in upstream `Cslib.GenericRAM.Algebraic.real` using stored memory `mem` with at most `c` real
numbers (for some word width `w`). -/
def SolvesPointLocationAlg {n r : ℕ} (hr : 2 ≤ r) (c : ℕ)
    (prog : Program Cslib.GenericRAM.Algebraic.real r) (T : StripTriangulation n) : Prop :=
  ∃ (w : ℕ) (mem : ℕ → ℕ ⊕ ℝ), HasRealStorageBound c mem ∧
    ∀ p : EuclideanSpace ℝ (Fin 2),
      0 ≤ p 0 → p 0 ≤ 1 → 0 ≤ p 1 → p 1 ≤ 1 →
      ∃ (idx : Fin (2 * (n + 1))) (steps : ℕ),
        p ∈ T.triangle idx ∧
        Executes w prog ⟨0, ⟨pointQueryRegs hr p, mem⟩⟩ (.inl idx.1) steps

/-! ### Main refutations of Theorem 2 (`main.tex:464-465`) -/

/-- **Refutation of Theorem 2 (`main.tex:464-465`) in `realAlgebraicFloorModel`**:
for any `c < n` and any finite-time `realAlgebraicFloorModel` query program (allowing unit-cost
`floor`, arbitrary `ℕ` words in memory, and bitwise word operations), there exists a genuine
`2 * (n + 1)`-triangle planar subdivision `T : StripTriangulation n` of `[0, 1]^2` that cannot
be answered using at most `c` real numbers of real storage. -/
theorem theorem2_constant_storage_refuted_algebraicFloorRAM {c n r : ℕ} (hcn : c < n)
    (hr : 2 ≤ r) (prog : Program realAlgebraicFloorModel r) :
    ∃ T : StripTriangulation n, ¬ SolvesPointLocationAlgFloor hr c prog T := by
  obtain ⟨xs, hind, hmono, hioo⟩ := exists_algebraicIndependent_strictMono_Ioo n
  let T : StripTriangulation n := ⟨xs, hmono, hioo⟩
  refine ⟨T, ?_⟩
  rintro ⟨mem, hbound, hsolves⟩
  obtain ⟨z, hz⟩ := (hasRealStorageBound_iff c mem).mp hbound
  obtain ⟨i, htrans⟩ := exists_transcendental_over_adjoin_of_lt hcn hind z
  set S : Subalgebra ℚ ℝ := Algebra.adjoin ℚ (Set.range z)
  let idxL : Fin (2 * (n + 1)) := ⟨2 * i.1, by omega⟩
  let idxR : Fin (2 * (n + 1)) := ⟨2 * i.1 + 3, by omega⟩
  have hmem_sym : ∀ a, ∃ sv : SymVal S, ∀ t, sv.eval t = mem a := by
    intro a
    cases hma : mem a with
    | inl wn => exact ⟨.word wn, fun _ ↦ SymVal.eval_word wn _⟩
    | inr val =>
      obtain ⟨j, rfl⟩ := hz a val hma
      exact ⟨.rat (SymRatFunc.constMk ⟨z j, Algebra.subset_adjoin ⟨j, rfl⟩⟩),
        fun _ ↦ by simp⟩
  choose symMem hsymMem using hmem_sym
  let symRegs : Fin r → SymVal S := fun j ↦
    if j.1 = 0 then .rat (SymRatFunc.varX S)
    else if j.1 = 1 then .rat (SymRatFunc.constMk (algebraMap ℚ S (1 / 2 : ℚ)))
    else .word 0
  let st₀ : SymState S r := ⟨0, symRegs, symMem⟩
  have hst₀_eval : ∀ t : ℝ, st₀.eval t = ⟨0, ⟨pointQueryRegs hr (mkPt2 t (1 / 2)), mem⟩⟩ := by
    intro t
    ext j
    · simp [st₀]
    · simp only [SymState.eval_regs]
      dsimp [st₀, symRegs, pointQueryRegs]
      by_cases h0 : j.1 = 0
      · have hj0 : j = ⟨0, by omega⟩ := Fin.ext h0
        simp [hj0]
      · have hj0 : j ≠ ⟨0, by omega⟩ := fun h ↦ h0 (congrArg Fin.val h)
        by_cases h1 : j.1 = 1
        · have hj1 : j = ⟨1, by omega⟩ := Fin.ext h1
          simp [hj1]
        · have hj1 : j ≠ ⟨1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
          simp [h0, hj0, h1, hj1]
    · simp only [SymState.eval_mem]
      exact hsymMem j t
  -- Query `prog` at the transcendental vertical-edge point `(xs i, 1 / 2) ∈ [0, 1]^2`.
  have hx_mem : xs i ∈ Set.Ioo (0 : ℝ) 1 := hioo i
  obtain ⟨idx₀, steps₀, _, hexec₀⟩ :=
    hsolves (mkPt2 (xs i) (1 / 2)) (by simpa using le_of_lt hx_mem.1)
      (by simpa using le_of_lt hx_mem.2) (by simp) (by simp; norm_num)
  rw [← hst₀_eval (xs i)] at hexec₀
  have hloc := executes_realAlgebraicFloor_locally_constant htrans prog st₀ idx₀.1 steps₀ hexec₀
  obtain ⟨ε, hε_pos, hball⟩ := Metric.eventually_nhds_iff.mp hloc
  have hb_prev_lt : T.boundary ⟨i.1, by omega⟩ < xs i := by
    have h := T.boundary_strictMono
      (Fin.mk_lt_mk.mpr (by omega) : (⟨i.1, by omega⟩ : Fin (n + 2)) < ⟨i.1 + 1, by omega⟩)
    simpa [T, StripTriangulation.boundary_succ_castSucc] using h
  have hb_next_gt : xs i < T.boundary ⟨i.1 + 2, by omega⟩ := by
    have h := T.boundary_strictMono
      (Fin.mk_lt_mk.mpr (by omega) : (⟨i.1 + 1, by omega⟩ : Fin (n + 2)) < ⟨i.1 + 2, by omega⟩)
    simpa [T, StripTriangulation.boundary_succ_castSucc] using h
  let δ : ℝ := min (ε / 2) (min ((xs i - T.boundary ⟨i.1, by omega⟩) / 4)
    ((T.boundary ⟨i.1 + 2, by omega⟩ - xs i) / 4))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_left : δ ≤ (xs i - T.boundary ⟨i.1, by omega⟩) / 4 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_right : δ ≤ (T.boundary ⟨i.1 + 2, by omega⟩ - xs i) / 4 :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  -- Left test point `tL = xs i - δ` lies strictly in face `idxL = 2 * i`.
  let tL : ℝ := xs i - δ
  have htL_dist : dist tL (xs i) < ε := by
    rw [Real.dist_eq, show tL - xs i = -δ by dsimp [tL]; ring, abs_neg, abs_of_pos hδ_pos]
    exact hδ_lt_ε
  have hexecL : Executes () prog ⟨0, ⟨pointQueryRegs hr (mkPt2 tL (1 / 2)), mem⟩⟩
      (.inl idx₀.1) steps₀ := by
    rw [← hst₀_eval tL]
    exact hball htL_dist
  have htL_in_idxL : T.InStrictFace idxL (mkPt2 tL (1 / 2)) := by
    rw [StripTriangulation.inStrictFace_iff]; dsimp [idxL]
    have hdivL : (2 * i.1) / 2 = i.1 := by omega
    have hmodL : (2 * i.1) % 2 = 0 := by omega
    simp only [hmodL, ↓reduceIte, mkPt2_zero, mkPt2_one]
    have hb0 : T.boundary ⟨(2 * i.1) / 2, by omega⟩ = T.boundary ⟨i.1, by omega⟩ := by
      congr 1; exact Fin.ext hdivL
    have hb1 : T.boundary ⟨(2 * i.1) / 2 + 1, by omega⟩ = xs i := by
      have : (⟨(2 * i.1) / 2 + 1, by omega⟩ : Fin (n + 2)) = ⟨i.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [this]; exact T.boundary_succ_castSucc i
    rw [hb0, hb1]
    refine ⟨by dsimp [tL]; linarith, by dsimp [tL]; linarith, by norm_num, by norm_num, ?_⟩
    dsimp [tL]; linarith
  have htL_box : 0 ≤ tL ∧ tL ≤ 1 := by
    have hb0_ge : 0 ≤ T.boundary ⟨i.1, by omega⟩ := by
      rw [← T.boundary_zero]
      exact T.boundary_strictMono.monotone (Fin.zero_le _)
    exact ⟨by dsimp [tL]; linarith, by dsimp [tL]; linarith [hx_mem.2]⟩
  obtain ⟨idxL', stepsL', hmemL', hexecL'⟩ :=
    hsolves (mkPt2 tL (1 / 2)) (by simpa using htL_box.1) (by simpa using htL_box.2)
      (by simp) (by simp; norm_num)
  have hL_eq : idx₀ = idxL := by
    have hval := (hexecL.unique hexecL').1
    have hidx_eq : idx₀ = idxL' := Fin.ext (Sum.inl.inj hval)
    rw [hidx_eq]
    exact T.eq_of_inStrictFace_of_mem_triangle htL_in_idxL hmemL'
  -- Right test point `tR = xs i + δ` lies strictly in face `idxR = 2 * i + 3`.
  let tR : ℝ := xs i + δ
  have htR_dist : dist tR (xs i) < ε := by
    rw [Real.dist_eq, show tR - xs i = δ by dsimp [tR]; ring, abs_of_pos hδ_pos]
    exact hδ_lt_ε
  have hexecR : Executes () prog ⟨0, ⟨pointQueryRegs hr (mkPt2 tR (1 / 2)), mem⟩⟩
      (.inl idx₀.1) steps₀ := by
    rw [← hst₀_eval tR]
    exact hball htR_dist
  have htR_in_idxR : T.InStrictFace idxR (mkPt2 tR (1 / 2)) := by
    rw [StripTriangulation.inStrictFace_iff]; dsimp [idxR]
    have hdivR : (2 * i.1 + 3) / 2 = i.1 + 1 := by omega
    have hmodR : (2 * i.1 + 3) % 2 ≠ 0 := by omega
    simp only [hmodR, ↓reduceIte, mkPt2_zero, mkPt2_one]
    have hb0 : T.boundary ⟨(2 * i.1 + 3) / 2, by omega⟩ = xs i := by
      have : (⟨(2 * i.1 + 3) / 2, by omega⟩ : Fin (n + 2)) = ⟨i.1 + 1, by omega⟩ :=
        Fin.ext hdivR
      rw [this]; exact T.boundary_succ_castSucc i
    have hb1 : T.boundary ⟨(2 * i.1 + 3) / 2 + 1, by omega⟩ = T.boundary ⟨i.1 + 2, by omega⟩ := by
      congr 1; exact Fin.ext (by dsimp; omega)
    rw [hb0, hb1]
    refine ⟨by dsimp [tR]; linarith, by dsimp [tR]; linarith, by norm_num, by norm_num, ?_⟩
    dsimp [tR]; linarith
  have htR_box : 0 ≤ tR ∧ tR ≤ 1 := by
    have hb2_le : T.boundary ⟨i.1 + 2, by omega⟩ ≤ 1 := by
      rw [← T.boundary_last]
      exact T.boundary_strictMono.monotone (Fin.le_last _)
    exact ⟨by dsimp [tR]; linarith [hx_mem.1], by dsimp [tR]; linarith⟩
  obtain ⟨idxR', stepsR', hmemR', hexecR'⟩ :=
    hsolves (mkPt2 tR (1 / 2)) (by simpa using htR_box.1) (by simpa using htR_box.2)
      (by simp) (by simp; norm_num)
  have hR_eq : idx₀ = idxR := by
    have hval := (hexecR.unique hexecR').1
    have hidx_eq : idx₀ = idxR' := Fin.ext (Sum.inl.inj hval)
    rw [hidx_eq]
    exact T.eq_of_inStrictFace_of_mem_triangle htR_in_idxR hmemR'
  have hcontra : idxL = idxR := hL_eq.symm.trans hR_eq
  have hval_eq := congrArg Fin.val hcontra
  dsimp [idxL, idxR] at hval_eq
  omega

/-! ### Exact embedding of `Cslib.GenericRAM.Algebraic.real` into `realAlgebraicFloorModel` -/

private def embedAlgOp : Cslib.GenericRAM.Algebraic.Operation → AlgFloorOp
  | .wordAdd => .wordAdd
  | .wordSub => .wordSub
  | .wordMul => .wordMul
  | .wordDiv => .wordDiv
  | .wordMod => .wordMod
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .neg => .neg
  | .toField => .toReal

private theorem embedAlgOp_arity (op : Cslib.GenericRAM.Algebraic.Operation) :
    (embedAlgOp op).arity = op.arity := by
  cases op <;> rfl

private noncomputable def embedAlgInstr {r : ℕ} :
    Instr Cslib.GenericRAM.Algebraic.real r → Instr realAlgebraicFloorModel r
  | .op (.const d k) => .op (.const d k)
  | .op (.copy d s) => .op (.copy d s)
  | .op (.alu f d args) =>
    .op (.alu (embedAlgOp f) d (fun i ↦ args (Fin.cast (embedAlgOp_arity f) i)))
  | .op (.load d a) => .op (.load d a)
  | .op (.store a s) => .op (.store a s)
  | .jump t => .jump t
  | .branch (.test f args) t => .branch (.test f args) t
  | .halt i => .halt i

private noncomputable def embedAlgProg {r : ℕ} (p : Program Cslib.GenericRAM.Algebraic.real r) :
    Program realAlgebraicFloorModel r :=
  p.map embedAlgInstr

private noncomputable def embedAlgData {r : ℕ} (d : Data Cslib.GenericRAM.Algebraic.real r) :
    Data realAlgebraicFloorModel r :=
  ⟨d.regs, d.mem⟩

private noncomputable def embedAlgState {r : ℕ} (s : State Cslib.GenericRAM.Algebraic.real r) :
    State realAlgebraicFloorModel r :=
  ⟨s.pc, embedAlgData s.data⟩

private theorem evalAlgFloorOp_embed (op : Cslib.GenericRAM.Algebraic.Operation)
    (xs : Fin op.arity → ℕ ⊕ ℝ) :
    evalAlgFloorOp (embedAlgOp op) (fun i ↦ xs (Fin.cast (embedAlgOp_arity op) i)) =
      Cslib.GenericRAM.Algebraic.evalOp (K := ℝ) op xs := by
  cases op with
  | wordAdd =>
    simp only [embedAlgOp, evalAlgFloorOp_wordAdd, Cslib.GenericRAM.Algebraic.evalOp]
    cases h0 : xs 0 <;> cases h1 : xs 1 <;> simp [h0, h1]
  | wordSub =>
    simp only [embedAlgOp, evalAlgFloorOp_wordSub, Cslib.GenericRAM.Algebraic.evalOp]
    cases h0 : xs 0 <;> cases h1 : xs 1 <;> simp [h0, h1]
  | wordMul =>
    simp only [embedAlgOp, evalAlgFloorOp_wordMul, Cslib.GenericRAM.Algebraic.evalOp]
    cases h0 : xs 0 <;> cases h1 : xs 1 <;> simp [h0, h1]
  | wordDiv =>
    simp only [embedAlgOp, evalAlgFloorOp_wordDiv, Cslib.GenericRAM.Algebraic.evalOp]
    cases h0 : xs 0 <;> cases h1 : xs 1 <;> simp [h0, h1]
  | wordMod =>
    simp only [embedAlgOp, evalAlgFloorOp_wordMod, Cslib.GenericRAM.Algebraic.evalOp]
    cases h0 : xs 0 <;> cases h1 : xs 1 <;> simp [h0, h1]
  | add =>
    simp only [embedAlgOp, evalAlgFloorOp_add, Cslib.GenericRAM.Algebraic.evalOp]
    cases h0 : xs 0 <;> cases h1 : xs 1 <;> simp [h0, h1]
  | sub =>
    simp only [embedAlgOp, evalAlgFloorOp_sub, Cslib.GenericRAM.Algebraic.evalOp]
    cases h0 : xs 0 <;> cases h1 : xs 1 <;> simp [h0, h1]
  | mul =>
    simp only [embedAlgOp, evalAlgFloorOp_mul, Cslib.GenericRAM.Algebraic.evalOp]
    cases h0 : xs 0 <;> cases h1 : xs 1 <;> simp [h0, h1]
  | div =>
    simp only [embedAlgOp, evalAlgFloorOp_div, Cslib.GenericRAM.Algebraic.evalOp]
    cases h0 : xs 0 <;> cases h1 : xs 1 <;> simp [h0, h1]
  | neg =>
    simp only [embedAlgOp, evalAlgFloorOp_neg, Cslib.GenericRAM.Algebraic.evalOp]
    cases h0 : xs 0 <;> simp [h0]
  | toField =>
    simp only [embedAlgOp, evalAlgFloorOp_toReal, Cslib.GenericRAM.Algebraic.evalOp]
    cases h0 : xs 0 <;> simp [h0]

private theorem step_embedAlgProg {r w : ℕ} (p : Program Cslib.GenericRAM.Algebraic.real r)
    (s : State Cslib.GenericRAM.Algebraic.real r) :
    (∀ t, step w p s = .next t →
      step () (embedAlgProg p) (embedAlgState s) = .next (embedAlgState t)) ∧
    (∀ v, step w p s = .halt v →
      step () (embedAlgProg p) (embedAlgState s) = .halt v) := by
  constructor
  · intro t hstep
    dsimp [step] at hstep ⊢
    split_ifs at hstep
    cases hget : p[s.pc]? with
    | none => simp [hget] at hstep
    | some instr =>
      have hget' : (embedAlgProg p)[(embedAlgState s).pc]? = some (embedAlgInstr instr) := by
        simp [embedAlgProg, embedAlgState, hget]
      rw [hget] at hstep
      rw [hget']
      cases instr with
      | op o =>
        cases hopt : o.eval w s.data with
        | none => simp [hopt] at hstep
        | some d' =>
          simp only [hopt, Outcome.continue] at hstep
          split_ifs at hstep
          cases hstep
          have hopt' : (match embedAlgInstr (.op o) with
              | .op o' => o'.eval () (embedAlgData s.data) | _ => none) =
              some (embedAlgData d') := by
            cases o with
            | const d k =>
              simp only [Op.eval, Option.bind_eq_some_iff] at hopt
              obtain ⟨v, hv, hput⟩ := hopt
              simp only [Data.put] at hput; split_ifs at hput; cases hput
              simp [embedAlgInstr, Op.eval, hv, Data.put, embedAlgData, Data.set]
            | copy d src =>
              simp only [Op.eval, Data.move] at hopt; split_ifs at hopt; cases hopt
              simp [embedAlgInstr, Op.eval, Data.move, embedAlgData, Data.set]
            | alu f d args =>
              simp only [Op.eval, Option.bind_eq_some_iff] at hopt
              obtain ⟨v, hv, hput⟩ := hopt
              simp only [Data.put] at hput; split_ifs at hput; cases hput
              dsimp [Cslib.GenericRAM.Algebraic.real, Cslib.GenericRAM.Algebraic.model] at hv
              split_ifs at hv
              simp only [embedAlgInstr, Op.eval, Option.bind_eq_some_iff, Data.put, ↓reduceIte,
                Option.some.injEq]
              refine ⟨v, ?_, rfl⟩
              have harg :
                  ((embedAlgData s.data).regs ∘ fun i ↦ args (Fin.cast (embedAlgOp_arity f) i)) =
                    fun i ↦ (s.data.regs ∘ args) (Fin.cast (embedAlgOp_arity f) i) := rfl
              rw [harg, evalAlgFloorOp_embed]
              exact hv
            | load d a =>
              simp only [Op.eval, Option.bind_eq_some_iff] at hopt
              obtain ⟨addr, haddr, hmove⟩ := hopt
              simp only [Data.move] at hmove; split_ifs at hmove; cases hmove
              dsimp [Cslib.GenericRAM.Algebraic.real, Cslib.GenericRAM.Algebraic.model,
                Cslib.GenericRAM.Algebraic.address] at haddr
              cases ha : s.data.regs a with
              | inr _ => simp [ha] at haddr
              | inl an =>
                simp only [ha] at haddr; split_ifs at haddr; cases haddr
                simp [embedAlgInstr, Op.eval, ha, Data.move, embedAlgData, Data.set]
            | store a src =>
              simp only [Op.eval, Option.bind_eq_some_iff] at hopt
              obtain ⟨addr, haddr, hwr⟩ := hopt
              split_ifs at hwr; cases hwr
              dsimp [Cslib.GenericRAM.Algebraic.real, Cslib.GenericRAM.Algebraic.model,
                Cslib.GenericRAM.Algebraic.address] at haddr
              cases ha : s.data.regs a with
              | inr _ => simp [ha] at haddr
              | inl an =>
                simp only [ha] at haddr; split_ifs at haddr; cases haddr
                simp [embedAlgInstr, Op.eval, ha, embedAlgData, Data.write]
          cases o <;> simp_all [embedAlgInstr, Outcome.continue, embedAlgState]
      | jump target =>
        simp only [Outcome.continue] at hstep; split_ifs at hstep; cases hstep
        simp [embedAlgInstr, Outcome.continue, embedAlgState]
      | branch c target =>
        cases c with
        | test tf args =>
          cases hopt : Cond.eval w (.test tf args) s.data with
          | none => simp [hopt] at hstep
          | some b =>
            simp only [hopt, Outcome.continue] at hstep
            split_ifs at hstep with hb <;> cases hstep
            · dsimp [Cond.eval, Cslib.GenericRAM.Algebraic.real,
                Cslib.GenericRAM.Algebraic.model] at hopt
              split_ifs at hopt
              simp [embedAlgInstr, Cond.eval, hopt, hb, Outcome.continue, embedAlgState,
                embedAlgData]
            · dsimp [Cond.eval, Cslib.GenericRAM.Algebraic.real,
                Cslib.GenericRAM.Algebraic.model] at hopt
              split_ifs at hopt
              simp [embedAlgInstr, Cond.eval, hopt, hb, Outcome.continue, embedAlgState,
                embedAlgData]
      | halt _ =>
        dsimp only at hstep
        split_ifs at hstep
  · intro v hstep
    dsimp [step] at hstep ⊢
    split_ifs at hstep
    cases hget : p[s.pc]? with
    | none => simp [hget] at hstep
    | some instr =>
      have hget' : (embedAlgProg p)[(embedAlgState s).pc]? = some (embedAlgInstr instr) := by
        simp [embedAlgProg, embedAlgState, hget]
      rw [hget] at hstep
      rw [hget']
      cases instr with
      | op o =>
        cases hopt : o.eval w s.data
        · simp [hopt] at hstep
        · simp only [hopt, Outcome.continue] at hstep; split_ifs at hstep
      | jump _ => simp only [Outcome.continue] at hstep; split_ifs at hstep
      | branch c _ =>
        cases hopt : c.eval w s.data
        · simp [hopt] at hstep
        · simp only [hopt, Outcome.continue] at hstep; split_ifs at hstep
      | halt i =>
        dsimp only at hstep
        split_ifs at hstep; cases hstep
        simp [embedAlgInstr, embedAlgState, embedAlgData]

private theorem executes_embedAlgProg {r w : ℕ} {p : Program Cslib.GenericRAM.Algebraic.real r}
    {s : State Cslib.GenericRAM.Algebraic.real r} {v : ℕ ⊕ ℝ} {steps : ℕ}
    (h : Executes w p s v steps) :
    Executes () (embedAlgProg p) (embedAlgState s) v steps := by
  obtain ⟨u, m, hruns, hhalt, rfl⟩ := h
  refine ⟨embedAlgState u, m, ?_, (step_embedAlgProg p u).2 v hhalt, rfl⟩
  induction hruns using Relation.RelatesInSteps.head_induction_on with
  | hrefl => exact .refl _
  | hhead hstep _ ih => exact ih.head _ _ _ _ ((step_embedAlgProg p _).1 _ hstep)

/-- **Refutation of Theorem 2 (`main.tex:464-465`) in upstream
`Cslib.GenericRAM.Algebraic.real`**: for any `c < n` and any algebraic Real RAM query program,
there exists a genuine `2 * (n + 1)`-triangle planar subdivision `T : StripTriangulation n`
that cannot be answered using at most `c` real numbers of real storage. -/
theorem theorem2_constant_storage_refuted_algebraicRealRAM {c n r : ℕ} (hcn : c < n)
    (hr : 2 ≤ r) (prog : Program Cslib.GenericRAM.Algebraic.real r) :
    ∃ T : StripTriangulation n, ¬ SolvesPointLocationAlg hr c prog T := by
  obtain ⟨T, hnot⟩ := theorem2_constant_storage_refuted_algebraicFloorRAM hcn hr (embedAlgProg prog)
  refine ⟨T, ?_⟩
  rintro ⟨w, mem, hbound, hsolves⟩
  apply hnot
  refine ⟨mem, hbound, fun p hx0 hx1 hy0 hy1 ↦ ?_⟩
  obtain ⟨idx, steps, hmem, hexec⟩ := hsolves p hx0 hx1 hy0 hy1
  exact ⟨idx, steps, hmem, executes_embedAlgProg hexec⟩

/-! ### Standing-hypothesis non-vacuity witness (`c = n = 1` succeeds in `Algebraic.real`) -/

/-- Explicit 17-instruction `Cslib.GenericRAM.Algebraic.real` point-location program for
`StripTriangulation 1`, reading the single stored split coordinate `x₀ = mem[0]`. -/
def strip1PointLocationProg : Program Cslib.GenericRAM.Algebraic.real 6 :=
  [ .op (.load 2 2),                                    -- 0: r2 := mem[0] = x₀
    .branch (.test .lt ![0, 2]) 11,                     -- 1: if x < x₀ goto 11
    .op (.const 3 (.rational 1)),                       -- 2: r3 := 1
    .op (.alu .sub 3 ![3, 2]),                          -- 3: r3 := 1 - x₀
    .op (.alu .mul 3 ![1, 3]),                          -- 4: r3 := y * (1 - x₀)
    .op (.alu .sub 4 ![0, 2]),                          -- 5: r4 := x - x₀
    .branch (.test .lt ![3, 4]) 9,                      -- 6: if y*(1-x₀) < x-x₀ goto 9
    .op (.const 5 (.word 3)),                           -- 7: r5 := 3
    .halt 5,                                            -- 8: halt 3
    .op (.const 5 (.word 2)),                           -- 9: r5 := 2
    .halt 5,                                            -- 10: halt 2
    .op (.alu .mul 3 ![1, 2]),                          -- 11: r3 := y * x₀
    .branch (.test .lt ![3, 0]) 15,                     -- 12: if y * x₀ < x goto 15
    .op (.const 5 (.word 1)),                           -- 13: r5 := 1
    .halt 5,                                            -- 14: halt 1
    .op (.const 5 (.word 0)),                           -- 15: r5 := 0
    .halt 5 ]                                           -- 16: halt 0

/-- Standing-hypothesis non-vacuity witness for Theorem 2's point-location framework:
when `c = 1 = n`, `strip1PointLocationProg` solves planar point location on EVERY
`T : StripTriangulation 1` for every query point `p ∈ [0, 1]^2` in upstream
`Cslib.GenericRAM.Algebraic.real`. -/
theorem pointLocation_linear_storage_nonvacuous (T : StripTriangulation 1) :
    SolvesPointLocationAlg (by omega : 2 ≤ 6) 1 strip1PointLocationProg T := by
  let x₀ : ℝ := T.xs 0
  let mem : ℕ → ℕ ⊕ ℝ := fun a ↦ if a = 0 then .inr x₀ else .inl 0
  refine ⟨5, mem, ?_, ?_⟩
  · rw [hasRealStorageBound_iff]
    refine ⟨fun _ ↦ x₀, fun a r hr ↦ ?_⟩
    dsimp [mem] at hr
    split_ifs at hr
    cases hr
    exact ⟨0, rfl⟩
  · intro p hx0 hx1 hy0 hy1
    have hx₀_mem : x₀ ∈ Set.Ioo (0 : ℝ) 1 := T.mem_Ioo 0
    have hb0 : T.boundary 0 = 0 := T.boundary_zero
    have hb1 : T.boundary 1 = x₀ := T.boundary_succ_castSucc 0
    have hb2 : T.boundary 2 = 1 := T.boundary_last
    let x := p 0
    let y := p 1
    have hstep0 :
        Next (5 : ℕ) strip1PointLocationProg ⟨0, ⟨pointQueryRegs (by omega) p, mem⟩⟩
          ⟨1, ⟨![.inr x, .inr y, .inr x₀, .inl 0, .inl 0, .inl 0], mem⟩⟩ := by
      dsimp [Next, step]
      rw [show strip1PointLocationProg[0]? = some (.op (.load 2 2)) from rfl]
      dsimp [Op.eval, Data.move, Data.set, Cslib.GenericRAM.Algebraic.real,
        Cslib.GenericRAM.Algebraic.model, Cslib.GenericRAM.Algebraic.admissible,
        Cslib.GenericRAM.Algebraic.address, Outcome.continue, pointQueryRegs, mem]
      congr 3
      funext j; fin_cases j <;> rfl
    by_cases hlt : x < x₀
    · -- Left strip `[0, x₀]`
      have hstep1 :
          Next (5 : ℕ) strip1PointLocationProg
            ⟨1, ⟨![.inr x, .inr y, .inr x₀, .inl 0, .inl 0, .inl 0], mem⟩⟩
            ⟨11, ⟨![.inr x, .inr y, .inr x₀, .inl 0, .inl 0, .inl 0], mem⟩⟩ := by
        dsimp [Next, step]
        rw [show strip1PointLocationProg[1]? = some (.branch (.test .lt ![0, 2]) 11) from rfl]
        dsimp [Cond.eval, Cslib.GenericRAM.Algebraic.real, Cslib.GenericRAM.Algebraic.model,
          Cslib.GenericRAM.Algebraic.evalTest, Cslib.GenericRAM.Algebraic.admissible,
          Outcome.continue]
        simp [hlt]
      have hstep11 :
          Next (5 : ℕ) strip1PointLocationProg
            ⟨11, ⟨![.inr x, .inr y, .inr x₀, .inl 0, .inl 0, .inl 0], mem⟩⟩
            ⟨12, ⟨![.inr x, .inr y, .inr x₀, .inr (y * x₀), .inl 0, .inl 0], mem⟩⟩ := by
        dsimp [Next, step]
        rw [show strip1PointLocationProg[11]? = some (.op (.alu .mul 3 ![1, 2])) from rfl]
        dsimp [Op.eval, Cslib.GenericRAM.Algebraic.real, Cslib.GenericRAM.Algebraic.model]
        rw [ite_eq_left (by intro i; fin_cases i <;> rfl)]
        dsimp [Cslib.GenericRAM.Algebraic.evalOp, Data.put, Data.set,
          Cslib.GenericRAM.Algebraic.admissible, Outcome.continue]
        congr 3
        funext j; fin_cases j <;> rfl
      by_cases hdiag : y * x₀ < x
      · -- Face 0 (lower-right of `[0, x₀]`)
        refine ⟨0, 6, ?_, ?_⟩
        · exact T.mem_triangle_of_closed_bounds 0
            (by simpa [hb0] using hx0) (by simpa [hb1] using le_of_lt hlt) hy0 hy1
            (by simp [hb0, hb1]; linarith)
        · have hstep12 :
              Next (5 : ℕ) strip1PointLocationProg
                ⟨12, ⟨![.inr x, .inr y, .inr x₀, .inr (y * x₀), .inl 0, .inl 0], mem⟩⟩
                ⟨15, ⟨![.inr x, .inr y, .inr x₀, .inr (y * x₀), .inl 0, .inl 0], mem⟩⟩ := by
            dsimp [Next, step]
            rw [show strip1PointLocationProg[12]? = some (.branch (.test .lt ![3, 0]) 15) from rfl]
            dsimp [Cond.eval, Cslib.GenericRAM.Algebraic.real, Cslib.GenericRAM.Algebraic.model,
              Cslib.GenericRAM.Algebraic.evalTest, Cslib.GenericRAM.Algebraic.admissible,
              Outcome.continue]
            simp [hdiag]
          have hstep15 :
              Next (5 : ℕ) strip1PointLocationProg
                ⟨15, ⟨![.inr x, .inr y, .inr x₀, .inr (y * x₀), .inl 0, .inl 0], mem⟩⟩
                ⟨16, ⟨![.inr x, .inr y, .inr x₀, .inr (y * x₀), .inl 0, .inl 0], mem⟩⟩ := by
            dsimp [Next, step]
            rw [show strip1PointLocationProg[15]? = some (.op (.const 5 (.word 0))) from rfl]
            dsimp [Op.eval, Data.put, Data.set, Cslib.GenericRAM.Algebraic.real,
              Cslib.GenericRAM.Algebraic.model, Cslib.GenericRAM.Algebraic.constant,
              Cslib.GenericRAM.Algebraic.admissible, Outcome.continue]
            congr 3
            funext j; fin_cases j <;> rfl
          have hhalt16 :
              step (5 : ℕ) strip1PointLocationProg
                ⟨16, ⟨![.inr x, .inr y, .inr x₀, .inr (y * x₀), .inl 0, .inl 0], mem⟩⟩ =
                .halt (.inl 0) := by
            rfl
          exact ((((Executes.halt hhalt16).head hstep15).head hstep12).head hstep11).head hstep1
            |>.head hstep0
      · -- Face 1 (upper-left of `[0, x₀]`)
        refine ⟨1, 6, ?_, ?_⟩
        · exact T.mem_triangle_of_closed_bounds 1
            (by simpa [hb0] using hx0) (by simpa [hb1] using le_of_lt hlt) hy0 hy1
            (by simp [hb0, hb1]; linarith)
        · have hstep12 :
              Next (5 : ℕ) strip1PointLocationProg
                ⟨12, ⟨![.inr x, .inr y, .inr x₀, .inr (y * x₀), .inl 0, .inl 0], mem⟩⟩
                ⟨13, ⟨![.inr x, .inr y, .inr x₀, .inr (y * x₀), .inl 0, .inl 0], mem⟩⟩ := by
            dsimp [Next, step]
            rw [show strip1PointLocationProg[12]? = some (.branch (.test .lt ![3, 0]) 15) from rfl]
            dsimp [Cond.eval, Cslib.GenericRAM.Algebraic.real, Cslib.GenericRAM.Algebraic.model,
              Cslib.GenericRAM.Algebraic.evalTest, Cslib.GenericRAM.Algebraic.admissible,
              Outcome.continue]
            simp [hdiag]
          have hstep13 :
              Next (5 : ℕ) strip1PointLocationProg
                ⟨13, ⟨![.inr x, .inr y, .inr x₀, .inr (y * x₀), .inl 0, .inl 0], mem⟩⟩
                ⟨14, ⟨![.inr x, .inr y, .inr x₀, .inr (y * x₀), .inl 0, .inl 1], mem⟩⟩ := by
            dsimp [Next, step]
            rw [show strip1PointLocationProg[13]? = some (.op (.const 5 (.word 1))) from rfl]
            dsimp [Op.eval, Data.put, Data.set, Cslib.GenericRAM.Algebraic.real,
              Cslib.GenericRAM.Algebraic.model, Cslib.GenericRAM.Algebraic.constant,
              Cslib.GenericRAM.Algebraic.admissible, Outcome.continue]
            congr 3
            funext j; fin_cases j <;> rfl
          have hhalt14 :
              step (5 : ℕ) strip1PointLocationProg
                ⟨14, ⟨![.inr x, .inr y, .inr x₀, .inr (y * x₀), .inl 0, .inl 1], mem⟩⟩ =
                .halt (.inl 1) := by
            rfl
          exact ((((Executes.halt hhalt14).head hstep13).head hstep12).head hstep11).head hstep1
            |>.head hstep0
    · -- Right strip `[x₀, 1]`
      push Not at hlt
      have hstep1 :
          Next (5 : ℕ) strip1PointLocationProg
            ⟨1, ⟨![.inr x, .inr y, .inr x₀, .inl 0, .inl 0, .inl 0], mem⟩⟩
            ⟨2, ⟨![.inr x, .inr y, .inr x₀, .inl 0, .inl 0, .inl 0], mem⟩⟩ := by
        dsimp [Next, step]
        rw [show strip1PointLocationProg[1]? = some (.branch (.test .lt ![0, 2]) 11) from rfl]
        dsimp [Cond.eval, Cslib.GenericRAM.Algebraic.real, Cslib.GenericRAM.Algebraic.model,
          Cslib.GenericRAM.Algebraic.evalTest, Cslib.GenericRAM.Algebraic.admissible,
          Outcome.continue]
        simp [not_lt_of_ge hlt]
      have hstep2 :
          Next (5 : ℕ) strip1PointLocationProg
            ⟨2, ⟨![.inr x, .inr y, .inr x₀, .inl 0, .inl 0, .inl 0], mem⟩⟩
            ⟨3, ⟨![.inr x, .inr y, .inr x₀, .inr 1, .inl 0, .inl 0], mem⟩⟩ := by
        dsimp [Next, step]
        rw [show strip1PointLocationProg[2]? = some (.op (.const 3 (.rational 1))) from rfl]
        dsimp [Op.eval, Cslib.GenericRAM.Algebraic.real, Cslib.GenericRAM.Algebraic.model,
          Cslib.GenericRAM.Algebraic.constant]
        simp only [Nat.cast_one, one_ne_zero, ↓reduceIte, Int.cast_one, div_one, Option.bind_some]
        dsimp [Data.put, Data.set, Cslib.GenericRAM.Algebraic.admissible, Outcome.continue]
        congr 3
        funext j; fin_cases j <;> rfl
      have hstep3 :
          Next (5 : ℕ) strip1PointLocationProg
            ⟨3, ⟨![.inr x, .inr y, .inr x₀, .inr 1, .inl 0, .inl 0], mem⟩⟩
            ⟨4, ⟨![.inr x, .inr y, .inr x₀, .inr (1 - x₀), .inl 0, .inl 0], mem⟩⟩ := by
        dsimp [Next, step]
        rw [show strip1PointLocationProg[3]? = some (.op (.alu .sub 3 ![3, 2])) from rfl]
        dsimp [Op.eval, Cslib.GenericRAM.Algebraic.real, Cslib.GenericRAM.Algebraic.model]
        rw [ite_eq_left (by intro i; fin_cases i <;> rfl)]
        dsimp [Cslib.GenericRAM.Algebraic.evalOp, Data.put, Data.set,
          Cslib.GenericRAM.Algebraic.admissible, Outcome.continue]
        congr 3
        funext j; fin_cases j <;> rfl
      have hstep4 :
          Next (5 : ℕ) strip1PointLocationProg
            ⟨4, ⟨![.inr x, .inr y, .inr x₀, .inr (1 - x₀), .inl 0, .inl 0], mem⟩⟩
            ⟨5, ⟨![.inr x, .inr y, .inr x₀, .inr (y * (1 - x₀)), .inl 0, .inl 0], mem⟩⟩ := by
        dsimp [Next, step]
        rw [show strip1PointLocationProg[4]? = some (.op (.alu .mul 3 ![1, 3])) from rfl]
        dsimp [Op.eval, Cslib.GenericRAM.Algebraic.real, Cslib.GenericRAM.Algebraic.model]
        rw [ite_eq_left (by intro i; fin_cases i <;> rfl)]
        dsimp [Cslib.GenericRAM.Algebraic.evalOp, Data.put, Data.set,
          Cslib.GenericRAM.Algebraic.admissible, Outcome.continue]
        congr 3
        funext j; fin_cases j <;> rfl
      have hstep5 :
          Next (5 : ℕ) strip1PointLocationProg
            ⟨5, ⟨![.inr x, .inr y, .inr x₀, .inr (y * (1 - x₀)), .inl 0, .inl 0], mem⟩⟩
            ⟨6, ⟨![.inr x, .inr y, .inr x₀, .inr (y * (1 - x₀)), .inr (x - x₀), .inl 0], mem⟩⟩ := by
        dsimp [Next, step]
        rw [show strip1PointLocationProg[5]? = some (.op (.alu .sub 4 ![0, 2])) from rfl]
        dsimp [Op.eval, Cslib.GenericRAM.Algebraic.real, Cslib.GenericRAM.Algebraic.model]
        rw [ite_eq_left (by intro i; fin_cases i <;> rfl)]
        dsimp [Cslib.GenericRAM.Algebraic.evalOp, Data.put, Data.set,
          Cslib.GenericRAM.Algebraic.admissible, Outcome.continue]
        congr 3
        funext j; fin_cases j <;> rfl
      by_cases hdiag : y * (1 - x₀) < x - x₀
      · -- Face 2 (lower-right of `[x₀, 1]`)
        refine ⟨2, 9, ?_, ?_⟩
        · exact T.mem_triangle_of_closed_bounds 2
            (by simpa [hb1] using hlt) (by simpa [hb2] using hx1) hy0 hy1
            (by simp [hb1, hb2]; linarith)
        · have hstep6 :
              Next (5 : ℕ) strip1PointLocationProg
                ⟨6, ⟨![.inr x, .inr y, .inr x₀, .inr (y * (1 - x₀)), .inr (x - x₀), .inl 0], mem⟩⟩
                ⟨9, ⟨![.inr x, .inr y, .inr x₀, .inr (y * (1 - x₀)), .inr (x -
                  x₀), .inl 0], mem⟩⟩ := by
            dsimp [Next, step]
            rw [show strip1PointLocationProg[6]? = some (.branch (.test .lt ![3, 4]) 9) from rfl]
            dsimp [Cond.eval, Cslib.GenericRAM.Algebraic.real, Cslib.GenericRAM.Algebraic.model,
              Cslib.GenericRAM.Algebraic.evalTest, Cslib.GenericRAM.Algebraic.admissible,
              Outcome.continue]
            simp [hdiag]
          have hstep9 :
              Next (5 : ℕ) strip1PointLocationProg
                ⟨9, ⟨![.inr x, .inr y, .inr x₀, .inr (y * (1 - x₀)), .inr (x - x₀), .inl 0], mem⟩⟩
                ⟨10, ⟨![.inr x, .inr y, .inr x₀, .inr (y * (1 - x₀)), .inr (x -
                  x₀), .inl 2], mem⟩⟩ := by
            dsimp [Next, step]
            rw [show strip1PointLocationProg[9]? = some (.op (.const 5 (.word 2))) from rfl]
            dsimp [Op.eval, Data.put, Data.set, Cslib.GenericRAM.Algebraic.real,
              Cslib.GenericRAM.Algebraic.model, Cslib.GenericRAM.Algebraic.constant,
              Cslib.GenericRAM.Algebraic.admissible, Outcome.continue]
            congr 3
            funext j; fin_cases j <;> rfl
          have hhalt10 :
              step (5 : ℕ) strip1PointLocationProg
                ⟨10, ⟨![.inr x, .inr y, .inr x₀, .inr (y * (1 - x₀)), .inr (x -
                  x₀), .inl 2], mem⟩⟩ =
                .halt (.inl 2) := by
            rfl
          exact (((((((Executes.halt hhalt10).head hstep9).head hstep6).head hstep5).head hstep4)
            |>.head hstep3).head hstep2).head hstep1 |>.head hstep0
      · -- Face 3 (upper-left of `[x₀, 1]`)
        refine ⟨3, 9, ?_, ?_⟩
        · exact T.mem_triangle_of_closed_bounds 3
            (by simpa [hb1] using hlt) (by simpa [hb2] using hx1) hy0 hy1
            (by simp [hb1, hb2]; linarith)
        · have hstep6 :
              Next (5 : ℕ) strip1PointLocationProg
                ⟨6, ⟨![.inr x, .inr y, .inr x₀, .inr (y * (1 - x₀)), .inr (x - x₀), .inl 0], mem⟩⟩
                ⟨7, ⟨![.inr x, .inr y, .inr x₀, .inr (y * (1 - x₀)), .inr (x -
                  x₀), .inl 0], mem⟩⟩ := by
            dsimp [Next, step]
            rw [show strip1PointLocationProg[6]? = some (.branch (.test .lt ![3, 4]) 9) from rfl]
            dsimp [Cond.eval, Cslib.GenericRAM.Algebraic.real, Cslib.GenericRAM.Algebraic.model,
              Cslib.GenericRAM.Algebraic.evalTest, Cslib.GenericRAM.Algebraic.admissible,
              Outcome.continue]
            simp [hdiag]
          have hstep7 :
              Next (5 : ℕ) strip1PointLocationProg
                ⟨7, ⟨![.inr x, .inr y, .inr x₀, .inr (y * (1 - x₀)), .inr (x - x₀), .inl 0], mem⟩⟩
                ⟨8, ⟨![.inr x, .inr y, .inr x₀, .inr (y * (1 - x₀)), .inr (x -
                  x₀), .inl 3], mem⟩⟩ := by
            dsimp [Next, step]
            rw [show strip1PointLocationProg[7]? = some (.op (.const 5 (.word 3))) from rfl]
            dsimp [Op.eval, Data.put, Data.set, Cslib.GenericRAM.Algebraic.real,
              Cslib.GenericRAM.Algebraic.model, Cslib.GenericRAM.Algebraic.constant,
              Cslib.GenericRAM.Algebraic.admissible, Outcome.continue]
            congr 3
            funext j; fin_cases j <;> rfl
          have hhalt8 :
              step (5 : ℕ) strip1PointLocationProg
                ⟨8, ⟨![.inr x, .inr y, .inr x₀, .inr (y * (1 - x₀)), .inr (x - x₀), .inl 3], mem⟩⟩ =
                .halt (.inl 3) := by
            rfl
          exact (((((((Executes.halt hhalt8).head hstep7).head hstep6).head hstep5).head hstep4)
            |>.head hstep3).head hstep2).head hstep1 |>.head hstep0

end Papers.arxiv_2302_11821
