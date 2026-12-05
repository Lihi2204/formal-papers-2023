module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yajing Liu, Christina M Cole, Chris
   Peterson, Michael Kirby, "ReLU Neural Networks, Polyhedral Decompositions, and Persistent
   Homology", arXiv:2306.17418, https://arxiv.org/abs/2306.17418v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17418.Defs

/-!
# Interior Bit-Vector Consistency, Boundary Characterizations, and Section 2 Discrepancies

Formalizes the interior bit-vector invariance, separation across distinct activation polyhedra,
closure recovery for full-dimensional activation fibers, general-depth boundary zero pre-activation
theorems, the sharp 1-hidden-layer boundary characterization, and the three Section 2 discrepancy
counterexamples from Liu–Cole–Peterson–Kirby (`arXiv:2306.17418v1`,
`arXiv.tex`).

## Main declarations

- **Interior consistency & fiber closures**: `ReluFFNN.mem_interior_polyhedron_iff`,
  `ReluFFNN.bitVec_eq_of_mem_interior_polyhedron`,
  `ReluFFNN.polyhedron_bitVec_eq_of_mem_interior_polyhedron`,
  `ReluFFNN.bitVec_ne_of_mem_interior_polyhedron`,
  `ReluFFNN.bitVec_eq_self_of_mem_interior_polyhedron`, `ReluFFNN.interior_bitVecFiber_eq`,
  `ReluFFNN.closure_bitVecFiber_eq_polyhedron`.
- **Boundary characterizations**:
  `ReluFFNN.exists_preActivation_eq_zero_of_mem_frontier_polyhedron`,
  `ReluFFNN.exists_preActivation_eq_zero_of_mem_inter_polyhedron`,
  `ReluFFNN.exists_preActivation_eq_zero_of_mem_inter_polyhedron_of_ne`,
  `ReluFFNN.exists_preActivation_eq_zero_iff_mem_frontier_inter`,
  `ReluFFNN.exists_preActivation_eq_zero_iff_mem_iUnion_frontier`.
- **Section 2 discrepancy counterexamples**: `exists_activationFiber_not_isConvexPolyhedron`,
  `exists_ne_bitVec_eq_fullDim_polyhedron`, `exists_preActivation_eq_zero_mem_interior_polyhedron`.

## Source correspondence

- Section 2.2 (`\label{subsec:bitvec}`, `arXiv.tex` line 202): `ReluFFNN.interior_bitVecFiber_eq`,
  `ReluFFNN.closure_bitVecFiber_eq_polyhedron`, `exists_activationFiber_not_isConvexPolyhedron`.
- Section 2.3 summary bullets 5, 6, and 8 (`arXiv.tex` lines 312–315):
  `ReluFFNN.bitVec_eq_of_mem_interior_polyhedron`,
  `ReluFFNN.bitVec_ne_of_mem_interior_polyhedron`,
  `ReluFFNN.bitVec_eq_self_of_mem_interior_polyhedron`,
  `ReluFFNN.exists_preActivation_eq_zero_of_mem_frontier_polyhedron`,
  `ReluFFNN.exists_preActivation_eq_zero_iff_mem_frontier_inter`,
  `exists_ne_bitVec_eq_fullDim_polyhedron`,
  `exists_preActivation_eq_zero_mem_interior_polyhedron`.

## Formalization notes

Three statement discrepancies in Section 2 of `arXiv:2306.17418v1` are resolved here with explicit
counterexamples on genuine `ReluFFNN` carriers and sharp repaired theorems (see
`Papers/arxiv_2306_17418/README.md`):
1. Strict activation fibers `{x' | s(x') = s(x)}` need not be closed
   (`exists_activationFiber_not_isConvexPolyhedron`); closed polyhedra `Ax ≤ c` recover the closures
   of full-dimensional realized fibers (`ReluFFNN.closure_bitVecFiber_eq_polyhedron`).
2. For `L ≥ 2`, distinct unattained binary patterns can define the same full-dimensional polyhedron
   (`exists_ne_bitVec_eq_fullDim_polyhedron`); uniqueness holds on `Set.range N.bitVec`
   (`ReluFFNN.bitVec_eq_self_of_mem_interior_polyhedron`) and across distinct polyhedra
   (`ReluFFNN.bitVec_ne_of_mem_interior_polyhedron`).
3. Every polyhedron boundary point has a zero pre-activation, and for `L = 1` with nonzero hidden
   weight rows the converse holds (`ReluFFNN.exists_preActivation_eq_zero_iff_mem_frontier_inter`),
   whereas for `L ≥ 2` zero pre-activations can occur strictly inside `interior (N.polyhedron s)`
   (`exists_preActivation_eq_zero_mem_interior_polyhedron`).
-/

public section

noncomputable section
open Set Filter Topology Matrix
open scoped BigOperators

namespace Papers.arxiv_2306_17418

/-! ### 1. Half-Space Interior Helpers -/

private lemma continuous_dotProduct_const {d : ℕ} (w : Fin d → ℝ) :
    Continuous fun x : Fin d → ℝ ↦ w ⬝ᵥ x := by simp only [dotProduct]; fun_prop

private lemma dotProduct_self_pos_of_ne_zero {d : ℕ} {w : Fin d → ℝ} (hw : w ≠ 0) :
    0 < w ⬝ᵥ w := by
  have ⟨k, hk⟩ : ∃ k : Fin d, w k ≠ 0 := by
    by_contra hall; push Not at hall; exact hw (funext hall)
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (w j))
    ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩

private lemma mem_interior_halfspaceInter_iff_forall_ne_zero_lt {ι : Type*} [Finite ι] {d : ℕ}
    {a : ι → Fin d → ℝ} {b : ι → ℝ} {x : Fin d → ℝ} :
    x ∈ interior (Optimization.LatticeFree.halfspaceInter a b) ↔
      x ∈ Optimization.LatticeFree.halfspaceInter a b ∧ ∀ i, a i ≠ 0 → a i ⬝ᵥ x < b i := by
  refine ⟨fun hx ↦ ⟨interior_subset hx, fun i hai ↦ ?_⟩, fun ⟨hx, hlt⟩ ↦ ?_⟩
  · refine lt_of_le_of_ne (Optimization.LatticeFree.mem_halfspaceInter_iff.mp
      (interior_subset hx) i) fun heq ↦ ?_
    have hcont : Continuous fun t : ℝ ↦ x + t • a i :=
      continuous_const.add (continuous_id.smul continuous_const)
    have htend : Tendsto (fun t : ℝ ↦ x + t • a i) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      simpa [zero_smul, add_zero] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨t, ht_pos, ht_mem⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      (htend.eventually (mem_interior_iff_mem_nhds.mp hx))).exists
    have hle := Optimization.LatticeFree.mem_halfspaceInter_iff.mp ht_mem i
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, heq] at hle
    nlinarith [mem_Ioi.mp ht_pos, dotProduct_self_pos_of_ne_zero hai]
  · let U : Set (Fin d → ℝ) := ⋂ i : {i : ι // a i ≠ 0}, {z | a i.1 ⬝ᵥ z < b i.1}
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
      isOpen_lt (continuous_dotProduct_const (a i.1)) continuous_const
    refine interior_maximal (fun z hz ↦ Optimization.LatticeFree.mem_halfspaceInter_iff.mpr
      fun i ↦ ?_) hU_open (mem_iInter.mpr fun i ↦ hlt i.1 i.2)
    by_cases hai : a i = 0
    · simpa [hai] using Optimization.LatticeFree.mem_halfspaceInter_iff.mp hx i
    · exact (mem_iInter.mp hz ⟨i, hai⟩).le

private lemma exists_forall_dotProduct_ne_zero {ι : Type*} [Finite ι] {d : ℕ}
    {w : ι → Fin d → ℝ} (hw : ∀ i, w i ≠ 0) : ∃ v : Fin d → ℝ, ∀ i, w i ⬝ᵥ v ≠ 0 := by
  classical
  let _ := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ v : Fin d → ℝ, ∀ i ∈ s, w i ⬝ᵥ v ≠ 0 by
    obtain ⟨v, hv⟩ := this Finset.univ; exact ⟨v, fun i ↦ hv i (Finset.mem_univ i)⟩
  intro s; induction s using Finset.induction with
  | empty => exact ⟨0, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | insert k s _ ih =>
    obtain ⟨v, hv⟩ := ih; by_cases hkv : w k ⬝ᵥ v ≠ 0
    · exact ⟨v, fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ hkv) (hv i)⟩
    · push Not at hkv
      let bad : Finset ℝ := insert 0 (s.image fun i ↦ -(w i ⬝ᵥ v) / (w i ⬝ᵥ w k))
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
      have ht0 : t ≠ 0 := fun h0 ↦ ht (h0 ▸ Finset.mem_insert_self 0 _)
      refine ⟨v + t • w k, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hkv, zero_add]
        exact mul_ne_zero ht0 (dotProduct_self_pos_of_ne_zero (hw i)).ne'
      · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; intro hsum
        have hwk_ne : w i ⬝ᵥ w k ≠ 0 := fun h0 ↦ hv i his (by linarith [mul_zero t, h0 ▸ hsum])
        have hteq : t = -(w i ⬝ᵥ v) / (w i ⬝ᵥ w k) := by rw [eq_div_iff hwk_ne]; linarith
        exact ht (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, his, hteq.symm⟩))

/-! ### 2. Interior Consistency and General-Depth Boundary Characterizations -/

namespace ReluFFNN

section InteriorAndBoundary
variable {L : ℕ} (N : ReluFFNN L)

/-- `x ∈ interior (N.polyhedron s)` iff `x ∈ N.polyhedron s` and every nonzero constraint row is
strictly satisfied at `x`. -/
theorem mem_interior_polyhedron_iff {s : N.HiddenNode → Bool} {x : Fin N.inputDim → ℝ} :
    x ∈ interior (N.polyhedron s) ↔ x ∈ N.polyhedron s ∧
      ∀ p : N.HiddenNode, N.constraintRow s p ≠ 0 →
        N.constraintRow s p ⬝ᵥ x < N.constraintRHS s p := by
  rw [polyhedron_def]; exact mem_interior_halfspaceInter_iff_forall_ne_zero_lt

private lemma bitVec_eq_or_effective_zero_of_mem_interior {s : N.HiddenNode → Bool}
    {x : Fin N.inputDim → ℝ} (hx : x ∈ interior (N.polyhedron s)) (p : N.HiddenNode) :
    N.bitVec x p = s p ∨ (s p = true ∧ N.effectiveHiddenWeight s p.1 p.2 = 0 ∧
      N.effectiveHiddenBias s p.1 p.2 = 0) := by
  obtain ⟨hxP, hlt⟩ := N.mem_interior_polyhedron_iff.mp hx
  have hpre := N.preActivation_apply_of_mem_polyhedron hxP p.1 p.2
  by_cases hw : N.effectiveHiddenWeight s p.1 p.2 = 0
  · have hle := (N.mem_polyhedron_iff.mp hxP) p
    rw [constraintRow_dotProduct_le_iff, hw, zero_dotProduct, zero_add] at hle
    rw [hw, zero_dotProduct, zero_add] at hpre
    cases hs : s p
    · rw [hs, signOfBit_false, one_mul] at hle
      exact Or.inl (N.bitVec_eq_false_iff.mpr (hpre ▸ hle))
    · rw [hs, signOfBit_true, neg_mul, one_mul, neg_nonpos] at hle
      by_cases hb : 0 < N.effectiveHiddenBias s p.1 p.2
      · exact Or.inl (N.bitVec_eq_true_iff.mpr (hpre ▸ hb))
      · exact Or.inr ⟨rfl, hw, le_antisymm (not_lt.mp hb) hle⟩
  · have hstrict := hlt p (N.constraintRow_ne_zero_iff.mpr hw)
    rw [constraintRow_dotProduct_lt_iff, ← hpre, signOfBit_mul_neg_iff] at hstrict
    cases hs : s p
    · rw [hs] at hstrict; exact Or.inl (N.bitVec_eq_false_iff.mpr (by simpa using hstrict.le))
    · rw [hs] at hstrict; exact Or.inl (N.bitVec_eq_true_iff.mpr (by simpa using hstrict))

/-- Any two points in `interior (N.polyhedron s)` have identical binary activation vectors. -/
theorem bitVec_eq_of_mem_interior_polyhedron {s : N.HiddenNode → Bool}
    {x y : Fin N.inputDim → ℝ} (hx : x ∈ interior (N.polyhedron s))
    (hy : y ∈ interior (N.polyhedron s)) : N.bitVec x = N.bitVec y := by
  have hzero_bit : ∀ {z : Fin N.inputDim → ℝ} {p : N.HiddenNode}, z ∈ interior (N.polyhedron s) →
      N.effectiveHiddenWeight s p.1 p.2 = 0 → N.effectiveHiddenBias s p.1 p.2 = 0 →
      N.bitVec z p = false := by
    intro z p hz hw hb
    have hprez := N.preActivation_apply_of_mem_polyhedron (interior_subset hz) p.1 p.2
    rw [hw, hb, zero_dotProduct, add_zero] at hprez
    exact N.bitVec_eq_false_iff.mpr hprez.le
  ext p; rcases N.bitVec_eq_or_effective_zero_of_mem_interior hx p with hx_eq | ⟨_, hw, hb⟩
  · rcases N.bitVec_eq_or_effective_zero_of_mem_interior hy p with hy_eq | ⟨_, hw, hb⟩
    · exact hx_eq.trans hy_eq.symm
    · exact (hzero_bit hx hw hb).trans (hzero_bit hy hw hb).symm
  · exact (hzero_bit hx hw hb).trans (hzero_bit hy hw hb).symm

private lemma effectivePrefix_bitVec_eq_of_mem_interior {s : N.HiddenNode → Bool}
    {x : Fin N.inputDim → ℝ} (hx : x ∈ interior (N.polyhedron s)) (k : Fin (L + 1)) :
    N.effectivePrefixWeight (N.bitVec x) k = N.effectivePrefixWeight s k ∧
      N.effectivePrefixBias (N.bitVec x) k = N.effectivePrefixBias s k := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    have hHW : N.effectiveHiddenWeight (N.bitVec x) i = N.effectiveHiddenWeight s i := by
      rw [effectiveHiddenWeight_def, effectiveHiddenWeight_def, ih.1]
    have hHB : N.effectiveHiddenBias (N.bitVec x) i = N.effectiveHiddenBias s i := by
      rw [effectiveHiddenBias_def, effectiveHiddenBias_def, ih.2]
    refine ⟨?_, ?_⟩
    · ext j r; rw [effectivePrefixWeight_succ, effectivePrefixWeight_succ, hHW,
        Matrix.diagonal_mul, Matrix.diagonal_mul]
      rcases N.bitVec_eq_or_effective_zero_of_mem_interior hx ⟨i, j⟩ with heq | ⟨_, hw, _⟩
      · rw [heq]
      · simp [congrFun hw r]
    · ext j; rw [effectivePrefixBias_succ, effectivePrefixBias_succ, hHB,
        Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
      rcases N.bitVec_eq_or_effective_zero_of_mem_interior hx ⟨i, j⟩ with heq | ⟨_, _, hb⟩
      · rw [heq]
      · simp [hb]

/-- For every `x ∈ interior (N.polyhedron s)`, `N.polyhedron (N.bitVec x) = N.polyhedron s`. -/
theorem polyhedron_bitVec_eq_of_mem_interior_polyhedron {s : N.HiddenNode → Bool}
    {x : Fin N.inputDim → ℝ} (hx : x ∈ interior (N.polyhedron s)) :
    N.polyhedron (N.bitVec x) = N.polyhedron s := by
  have hRow : N.constraintRow (N.bitVec x) = N.constraintRow s := by
    ext p r; rw [constraintRow_def, constraintRow_def, effectiveHiddenWeight_def,
      effectiveHiddenWeight_def, (N.effectivePrefix_bitVec_eq_of_mem_interior hx p.1.castSucc).1]
    rcases N.bitVec_eq_or_effective_zero_of_mem_interior hx p with heq | ⟨_, hw, _⟩
    · rw [heq]
    · rw [← effectiveHiddenWeight_def]; simp [congrFun hw r]
  have hRHS : N.constraintRHS (N.bitVec x) = N.constraintRHS s := by
    ext p; rw [constraintRHS_def, constraintRHS_def, effectiveHiddenBias_def,
      effectiveHiddenBias_def, (N.effectivePrefix_bitVec_eq_of_mem_interior hx p.1.castSucc).2]
    rcases N.bitVec_eq_or_effective_zero_of_mem_interior hx p with heq | ⟨_, _, hb⟩
    · rw [heq]
    · rw [← effectiveHiddenBias_def]; simp [hb]
  rw [polyhedron_def, polyhedron_def, hRow, hRHS]

/-- Points in the interiors of distinct activation polyhedra have distinct binary vectors. -/
theorem bitVec_ne_of_mem_interior_polyhedron {s₁ s₂ : N.HiddenNode → Bool}
    (hP : N.polyhedron s₁ ≠ N.polyhedron s₂) {x y : Fin N.inputDim → ℝ}
    (hx : x ∈ interior (N.polyhedron s₁)) (hy : y ∈ interior (N.polyhedron s₂)) :
    N.bitVec x ≠ N.bitVec y := fun heq ↦
  hP <| (N.polyhedron_bitVec_eq_of_mem_interior_polyhedron hx).symm.trans <|
    (congrArg N.polyhedron heq).trans (N.polyhedron_bitVec_eq_of_mem_interior_polyhedron hy)

/-- If `s ∈ Set.range N.bitVec`, then every `x ∈ interior (N.polyhedron s)` satisfies
`N.bitVec x = s`. -/
theorem bitVec_eq_self_of_mem_interior_polyhedron {s : N.HiddenNode → Bool}
    (hs : s ∈ Set.range N.bitVec) {x : Fin N.inputDim → ℝ}
    (hx : x ∈ interior (N.polyhedron s)) : N.bitVec x = s := by
  obtain ⟨y, rfl⟩ := hs; ext p
  rcases N.bitVec_eq_or_effective_zero_of_mem_interior hx p with heq | ⟨htrue, hw, hb⟩
  · exact heq
  · have hprey := N.preActivation_apply_of_mem_polyhedron (N.mem_polyhedron_bitVec y) p.1 p.2
    rw [hw, hb, zero_dotProduct, add_zero] at hprey
    exact False.elim (Bool.false_ne_true ((N.bitVec_eq_false_iff.mpr hprey.le).symm.trans htrue))

/-- For `s ∈ Set.range N.bitVec`, `interior {x | N.bitVec x = s} = interior (N.polyhedron s)`. -/
theorem interior_bitVecFiber_eq {s : N.HiddenNode → Bool} (hs : s ∈ Set.range N.bitVec) :
    interior {x : Fin N.inputDim → ℝ | N.bitVec x = s} = interior (N.polyhedron s) :=
  Subset.antisymm (interior_mono fun _ hx ↦ N.mem_polyhedron_of_bitVec_eq hx)
    (interior_maximal (fun _ hx ↦ N.bitVec_eq_self_of_mem_interior_polyhedron hs hx)
      isOpen_interior)

/-- For `s ∈ Set.range N.bitVec` with `(interior (N.polyhedron s)).Nonempty`, the closure of the
strict activation fiber `{x | N.bitVec x = s}` equals `N.polyhedron s`. -/
theorem closure_bitVecFiber_eq_polyhedron {s : N.HiddenNode → Bool}
    (hs : s ∈ Set.range N.bitVec) (hint : (interior (N.polyhedron s)).Nonempty) :
    closure {x : Fin N.inputDim → ℝ | N.bitVec x = s} = N.polyhedron s := by
  refine Subset.antisymm
    (closure_minimal (fun _ hx ↦ N.mem_polyhedron_of_bitVec_eq hx) (N.isClosed_polyhedron s)) ?_
  calc N.polyhedron s
      = closure (N.polyhedron s) := (N.isClosed_polyhedron s).closure_eq.symm
    _ = closure (interior (N.polyhedron s)) :=
        (N.convex_polyhedron s).closure_interior_eq_closure_of_nonempty_interior hint |>.symm
    _ = closure (interior {x | N.bitVec x = s}) := by rw [N.interior_bitVecFiber_eq hs]
    _ ⊆ closure {x | N.bitVec x = s} := closure_mono interior_subset

/-- Every point on `frontier (N.polyhedron s)` has pre-activation `0` at some hidden node. -/
theorem exists_preActivation_eq_zero_of_mem_frontier_polyhedron {s : N.HiddenNode → Bool}
    {x : Fin N.inputDim → ℝ} (hx : x ∈ frontier (N.polyhedron s)) :
    ∃ (i : Fin L) (j : Fin (N.hiddenWidth i)), N.preActivation i x j = 0 := by
  rw [frontier, (N.isClosed_polyhedron s).closure_eq] at hx
  obtain ⟨hxP, hxnot⟩ := hx; rw [N.mem_interior_polyhedron_iff] at hxnot; push Not at hxnot
  obtain ⟨⟨i, j⟩, _, hge⟩ := hxnot hxP
  have heq : N.constraintRow s ⟨i, j⟩ ⬝ᵥ x = N.constraintRHS s ⟨i, j⟩ :=
    le_antisymm ((N.mem_polyhedron_iff.mp hxP) ⟨i, j⟩) hge
  have hpre := N.preActivation_apply_of_mem_polyhedron hxP i j
  rw [constraintRow_def, constraintRHS_def, smul_dotProduct, smul_eq_mul] at heq
  have hmul : signOfBit (s ⟨i, j⟩) *
      (N.effectiveHiddenWeight s i j ⬝ᵥ x + N.effectiveHiddenBias s i j) = 0 := by linarith
  exact ⟨i, j, hpre.trans ((mul_eq_zero.mp hmul).resolve_left (signOfBit_ne_zero _))⟩

/-- Every point in `N.polyhedron s₁ ∩ N.polyhedron s₂` for `s₁ ≠ s₂` has pre-activation `0` at
some hidden node. -/
theorem exists_preActivation_eq_zero_of_mem_inter_polyhedron {s₁ s₂ : N.HiddenNode → Bool}
    (hs : s₁ ≠ s₂) {x : Fin N.inputDim → ℝ} (hx : x ∈ N.polyhedron s₁ ∩ N.polyhedron s₂) :
    ∃ (i : Fin L) (j : Fin (N.hiddenWidth i)), N.preActivation i x j = 0 := by
  have ⟨⟨i, j⟩, hij⟩ : ∃ p : N.HiddenNode, s₁ p ≠ s₂ p := by
    by_contra hall; push Not at hall; exact hs (funext hall)
  have hpre₁ := N.preActivation_apply_of_mem_polyhedron hx.1 i j
  have hpre₂ := N.preActivation_apply_of_mem_polyhedron hx.2 i j
  have h₁ := (N.mem_polyhedron_iff.mp hx.1) ⟨i, j⟩
  have h₂ := (N.mem_polyhedron_iff.mp hx.2) ⟨i, j⟩
  rw [constraintRow_dotProduct_le_iff, ← hpre₁] at h₁
  rw [constraintRow_dotProduct_le_iff, ← hpre₂] at h₂
  refine ⟨i, j, ?_⟩; cases hs₁ : s₁ ⟨i, j⟩ <;> cases hs₂ : s₂ ⟨i, j⟩
  · exact False.elim (hij (hs₁.trans hs₂.symm))
  · rw [hs₁, signOfBit_false, one_mul] at h₁
    rw [hs₂, signOfBit_true, neg_mul, one_mul] at h₂; linarith
  · rw [hs₁, signOfBit_true, neg_mul, one_mul] at h₁
    rw [hs₂, signOfBit_false, one_mul] at h₂; linarith
  · exact False.elim (hij (hs₁.trans hs₂.symm))

/-- Specialization of `exists_preActivation_eq_zero_of_mem_inter_polyhedron` to distinct polyhedra.
-/
theorem exists_preActivation_eq_zero_of_mem_inter_polyhedron_of_ne {s₁ s₂ : N.HiddenNode → Bool}
    (hP : N.polyhedron s₁ ≠ N.polyhedron s₂) {x : Fin N.inputDim → ℝ}
    (hx : x ∈ N.polyhedron s₁ ∩ N.polyhedron s₂) :
    ∃ (i : Fin L) (j : Fin (N.hiddenWidth i)), N.preActivation i x j = 0 :=
  N.exists_preActivation_eq_zero_of_mem_inter_polyhedron (fun h ↦ hP (congrArg N.polyhedron h)) hx
end InteriorAndBoundary

/-! ### 3. Sharp 1-Hidden-Layer Boundary Equivalence -/

section SingleHiddenLayerBoundary

private lemma mem_interior_polyhedron_bitVec_of_preActivation_ne_zero (N : ReluFFNN 1)
    {z : Fin N.inputDim → ℝ} (hz : ∀ j, N.preActivation 0 z j ≠ 0) :
    z ∈ interior (N.polyhedron (N.bitVec z)) := by
  refine N.mem_interior_polyhedron_iff.mpr ⟨N.mem_polyhedron_bitVec z, ?_⟩
  rintro ⟨i, j⟩ _
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [constraintRow_dotProduct_lt_iff, effectiveHiddenWeight_zero, effectiveHiddenBias_zero,
    signOfBit_mul_neg_iff, ← N.preActivation_zero_apply z j]
  cases hb : N.bitVec z ⟨0, j⟩
  · exact lt_of_le_of_ne (N.bitVec_eq_false_iff.mp hb) (hz j)
  · exact N.bitVec_eq_true_iff.mp hb

private lemma mem_polyhedron_bitVec_of_same_strict_sign (N : ReluFFNN 1)
    {x z : Fin N.inputDim → ℝ} (hsame : ∀ j, N.preActivation 0 x j ≠ 0 →
      (0 < N.preActivation 0 x j → 0 < N.preActivation 0 z j) ∧
      (N.preActivation 0 x j < 0 → N.preActivation 0 z j < 0)) :
    x ∈ N.polyhedron (N.bitVec z) := by
  rw [mem_polyhedron_iff]; rintro ⟨i, j⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [constraintRow_dotProduct_le_iff, effectiveHiddenWeight_zero, effectiveHiddenBias_zero,
    signOfBit_mul_nonpos_iff, ← N.preActivation_zero_apply x j]
  by_cases h0 : N.preActivation 0 x j = 0
  · rw [h0]; cases N.bitVec z ⟨0, j⟩ <;> exact le_rfl
  · rcases lt_or_gt_of_ne h0 with hn | hp
    · rw [N.bitVec_mk_eq_false_iff.mpr ((hsame j h0).2 hn).le]; exact hn.le
    · rw [N.bitVec_mk_eq_true_iff.mpr ((hsame j h0).1 hp)]; exact hp.le

/-- Sharp boundary characterization for 1-hidden-layer ReLU networks with nonzero hidden weight
rows: `∃ j, N.preActivation 0 x j = 0` iff `x` lies in the intersection of the boundaries of two
distinct full-dimensional activation polyhedra. -/
theorem exists_preActivation_eq_zero_iff_mem_frontier_inter (N : ReluFFNN 1)
    (hw : ∀ j : Fin (N.hiddenWidth 0), N.hiddenWeight 0 j ≠ 0) (x : Fin N.inputDim → ℝ) :
    (∃ j : Fin (N.hiddenWidth 0), N.preActivation 0 x j = 0) ↔
      ∃ s₁ s₂ : N.HiddenNode → Bool, N.polyhedron s₁ ≠ N.polyhedron s₂ ∧
        (interior (N.polyhedron s₁)).Nonempty ∧ (interior (N.polyhedron s₂)).Nonempty ∧
        x ∈ frontier (N.polyhedron s₁) ∩ frontier (N.polyhedron s₂) := by
  refine ⟨fun ⟨j₀, hj₀⟩ ↦ ?_, fun ⟨s₁, _, _, _, _, hx⟩ ↦ ?_⟩
  · classical
    let w : Fin (N.hiddenWidth 0) → Fin N.inputDim → ℝ := N.hiddenWeight 0
    obtain ⟨v, hv⟩ := exists_forall_dotProduct_ne_zero (w := w) hw
    let stepBound : Fin (N.hiddenWidth 0) → ℝ := fun j ↦
      if N.preActivation 0 x j = 0 then 1 else |N.preActivation 0 x j| / (2 * |w j ⬝ᵥ v|)
    have hstep_pos : ∀ j, 0 < stepBound j := fun j ↦ by
      dsimp only [stepBound]; split_ifs with h0
      · exact zero_lt_one
      · exact div_pos (abs_pos.mpr h0) (mul_pos two_pos (abs_pos.mpr (hv j)))
    let ε : ℝ := Finset.univ.inf' ⟨j₀, Finset.mem_univ j₀⟩ stepBound
    have hε_pos : 0 < ε :=
      (Finset.lt_inf'_iff ⟨j₀, Finset.mem_univ j₀⟩).mpr fun j _ ↦ hstep_pos j
    have hε_le : ∀ j, ε ≤ stepBound j := fun j ↦ Finset.inf'_le stepBound (Finset.mem_univ j)
    let x₁ : Fin N.inputDim → ℝ := x + ε • v; let x₂ : Fin N.inputDim → ℝ := x - ε • v
    have hpre₁ : ∀ j, N.preActivation 0 x₁ j = N.preActivation 0 x j + ε * (w j ⬝ᵥ v) := fun j ↦ by
      rw [N.preActivation_zero_apply x₁ j, N.preActivation_zero_apply x j]
      change w j ⬝ᵥ (x + ε • v) + N.hiddenBias 0 j = (w j ⬝ᵥ x + N.hiddenBias 0 j) + ε * (w j ⬝ᵥ v)
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    have hpre₂ : ∀ j, N.preActivation 0 x₂ j = N.preActivation 0 x j - ε * (w j ⬝ᵥ v) := fun j ↦ by
      rw [N.preActivation_zero_apply x₂ j, N.preActivation_zero_apply x j]
      change w j ⬝ᵥ (x - ε • v) + N.hiddenBias 0 j = (w j ⬝ᵥ x + N.hiddenBias 0 j) - ε * (w j ⬝ᵥ v)
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
    have hsame : ∀ j, N.preActivation 0 x j ≠ 0 →
        (0 < N.preActivation 0 x j → 0 < N.preActivation 0 x₁ j ∧ 0 < N.preActivation 0 x₂ j) ∧
        (N.preActivation 0 x j < 0 →
          N.preActivation 0 x₁ j < 0 ∧ N.preActivation 0 x₂ j < 0) := by
      intro j h0; have hle := hε_le j; dsimp only [stepBound] at hle; split_ifs at hle with h0'
      · exact False.elim (h0 h0')
      · have hpos : 0 < 2 * |w j ⬝ᵥ v| := mul_pos two_pos (abs_pos.mpr (hv j))
        have h1 : ε * (2 * |w j ⬝ᵥ v|) ≤ |N.preActivation 0 x j| := (le_div_iff₀ hpos).mp hle
        have hprod : |ε * (w j ⬝ᵥ v)| < |N.preActivation 0 x j| := by
          rw [abs_mul, abs_of_pos hε_pos]; nlinarith [mul_pos hε_pos (abs_pos.mpr (hv j))]
        obtain ⟨hl, hr⟩ := abs_lt.mp hprod; rw [hpre₁ j, hpre₂ j]
        refine ⟨fun hp ↦ ?_, fun hn ↦ ?_⟩
        · rw [abs_of_pos hp] at hl hr; exact ⟨by linarith, by linarith⟩
        · rw [abs_of_neg hn] at hl hr; exact ⟨by linarith, by linarith⟩
    have hx₁_int : x₁ ∈ interior (N.polyhedron (N.bitVec x₁)) :=
      mem_interior_polyhedron_bitVec_of_preActivation_ne_zero N fun j ↦ by
        by_cases h0 : N.preActivation 0 x j = 0
        · rw [hpre₁ j, h0, zero_add]; exact mul_ne_zero hε_pos.ne' (hv j)
        · exact (lt_or_gt_of_ne h0).elim (fun hn ↦ ((hsame j h0).2 hn).1.ne)
            (fun hp ↦ ((hsame j h0).1 hp).1.ne')
    have hx₂_int : x₂ ∈ interior (N.polyhedron (N.bitVec x₂)) :=
      mem_interior_polyhedron_bitVec_of_preActivation_ne_zero N fun j ↦ by
        by_cases h0 : N.preActivation 0 x j = 0
        · rw [hpre₂ j, h0, zero_sub]; exact neg_ne_zero.mpr (mul_ne_zero hε_pos.ne' (hv j))
        · exact (lt_or_gt_of_ne h0).elim (fun hn ↦ ((hsame j h0).2 hn).2.ne)
            (fun hp ↦ ((hsame j h0).1 hp).2.ne')
    have hbit_ne : N.bitVec x₁ ≠ N.bitVec x₂ := by
      intro heq
      have hd₁ : N.preActivation 0 x₁ j₀ = ε * (w j₀ ⬝ᵥ v) := by rw [hpre₁ j₀, hj₀, zero_add]
      have hd₂ : N.preActivation 0 x₂ j₀ = -(ε * (w j₀ ⬝ᵥ v)) := by rw [hpre₂ j₀, hj₀, zero_sub]
      have hb_eq := congrFun heq ⟨0, j₀⟩
      rcases lt_or_gt_of_ne (mul_ne_zero hε_pos.ne' (hv j₀)) with hn | hp
      · exact Bool.false_ne_true ((N.bitVec_mk_eq_false_iff.mpr (hd₁ ▸ hn.le)).symm.trans
          (hb_eq.trans (N.bitVec_mk_eq_true_iff.mpr (hd₂ ▸ neg_pos.mpr hn))))
      · exact Bool.false_ne_true ((N.bitVec_mk_eq_false_iff.mpr
          (hd₂ ▸ (neg_neg_of_pos hp).le)).symm.trans
          (hb_eq.symm.trans (N.bitVec_mk_eq_true_iff.mpr (hd₁ ▸ hp))))
    have hP_ne : N.polyhedron (N.bitVec x₁) ≠ N.polyhedron (N.bitVec x₂) := fun hPeq ↦
      hbit_ne (N.bitVec_eq_of_mem_interior_polyhedron hx₁_int (hPeq ▸ hx₂_int))
    have hx_not_int : ∀ s : N.HiddenNode → Bool, x ∉ interior (N.polyhedron s) := by
      intro s hxint
      have hstrict := (N.mem_interior_polyhedron_iff.mp hxint).2 ⟨0, j₀⟩
        (N.constraintRow_ne_zero_iff.mpr (by simpa using hw j₀))
      rw [constraintRow_dotProduct_lt_iff, effectiveHiddenWeight_zero, effectiveHiddenBias_zero,
        ← N.preActivation_zero_apply x j₀, hj₀, mul_zero] at hstrict
      exact lt_irrefl 0 hstrict
    refine ⟨N.bitVec x₁, N.bitVec x₂, hP_ne, ⟨x₁, hx₁_int⟩, ⟨x₂, hx₂_int⟩, ?_, ?_⟩
    · rw [frontier, (N.isClosed_polyhedron _).closure_eq]
      exact ⟨mem_polyhedron_bitVec_of_same_strict_sign N fun j h0 ↦
        ⟨fun hp ↦ ((hsame j h0).1 hp).1, fun hn ↦ ((hsame j h0).2 hn).1⟩, hx_not_int _⟩
    · rw [frontier, (N.isClosed_polyhedron _).closure_eq]
      exact ⟨mem_polyhedron_bitVec_of_same_strict_sign N fun j h0 ↦
        ⟨fun hp ↦ ((hsame j h0).1 hp).2, fun hn ↦ ((hsame j h0).2 hn).2⟩, hx_not_int _⟩
  · obtain ⟨i, j, hij⟩ := N.exists_preActivation_eq_zero_of_mem_frontier_polyhedron hx.1
    obtain rfl : i = 0 := Subsingleton.elim i 0; exact ⟨j, hij⟩

/-- Single-union boundary form of `exists_preActivation_eq_zero_iff_mem_frontier_inter`. -/
theorem exists_preActivation_eq_zero_iff_mem_iUnion_frontier (N : ReluFFNN 1)
    (hw : ∀ j : Fin (N.hiddenWidth 0), N.hiddenWeight 0 j ≠ 0) (x : Fin N.inputDim → ℝ) :
    (∃ j : Fin (N.hiddenWidth 0), N.preActivation 0 x j = 0) ↔
      x ∈ ⋃ s : N.HiddenNode → Bool, frontier (N.polyhedron s) := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨s₁, _, _, _, _, hx₁, _⟩ :=
      (exists_preActivation_eq_zero_iff_mem_frontier_inter N hw x).mp h
    exact Set.mem_iUnion.mpr ⟨s₁, hx₁⟩
  · obtain ⟨s, hxs⟩ := Set.mem_iUnion.mp hx
    obtain ⟨i, j, hij⟩ := N.exists_preActivation_eq_zero_of_mem_frontier_polyhedron hxs
    obtain rfl : i = 0 := Subsingleton.elim i 0; exact ⟨j, hij⟩
end SingleHiddenLayerBoundary

end ReluFFNN

/-! ### 4. Section 2 Discrepancy Counterexamples -/

section Counterexamples

private lemma twoLayer_secondEffective_eq_zero (N : ReluFFNN 2) (s : N.HiddenNode → Bool)
    (hs0 : ∀ j : Fin (N.hiddenWidth 0), s ⟨0, j⟩ = false)
    (hb1 : N.hiddenBias 1 = 0) :
    N.effectiveHiddenWeight s 1 = 0 ∧ N.effectiveHiddenBias s 1 = 0 := by
  have hd : Matrix.diagonal (fun j : Fin (N.hiddenWidth (0 : Fin 1).castSucc) ↦
      bitToReal (s ⟨(0 : Fin 1).castSucc, j⟩)) = 0 := by
    ext a b; by_cases hab : a = b
    · subst hab; simp [hs0 a]
    · simp [Matrix.diagonal_apply_ne _ hab]
  refine ⟨(ReluFFNN.effectiveHiddenWeight_succ (L' := 1) N s 0).trans
    (by rw [hd, Matrix.mul_zero, Matrix.zero_mul]),
    (ReluFFNN.effectiveHiddenBias_succ (L' := 1) N s 0).trans
      (by rw [hd, Matrix.zero_mulVec, Matrix.mulVec_zero, zero_add]; exact hb1)⟩

/-- **Discrepancy counterexample 1**: 1-hidden-layer ReLU network (`W_1 = [[1]], b_1 = [0]`) whose
strict activation fiber `{x' | N.bitVec x' = N.bitVec x}` is `(0, ∞)`, hence not closed and not a
`TauCeti.IsConvexPolyhedron`. -/
theorem exists_activationFiber_not_isConvexPolyhedron :
    ∃ (N : ReluFFNN 1) (x : Fin N.inputDim → ℝ),
      (∀ j, N.hiddenWeight 0 j ≠ 0) ∧
      ¬ IsClosed {x' : Fin N.inputDim → ℝ | N.bitVec x' = N.bitVec x} ∧
      ¬ TauCeti.IsConvexPolyhedron {x' : Fin N.inputDim → ℝ | N.bitVec x' = N.bitVec x} := by
  let N : ReluFFNN 1 :=
    { width := fun _ ↦ 1, params := fun _ ↦ ((1 : Matrix (Fin 1) (Fin 1) ℝ), 0) }
  let x : Fin N.inputDim → ℝ := fun _ ↦ 1
  have hw : ∀ j, N.hiddenWeight 0 j ≠ 0 := by
    intro j h0; fin_cases j
    · have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 0 := congrFun h0 0; norm_num at h1
  have hpre0 : ∀ z : Fin 1 → ℝ, N.preActivation 0 z 0 = z 0 := fun z ↦ by
    rw [N.preActivation_zero_apply, ReluFFNN.hiddenWeight_def, ReluFFNN.weight_def,
      ReluFFNN.hiddenBias_def, ReluFFNN.bias_def]
    change (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ⬝ᵥ z + 0 = z 0; simp [dotProduct]
  have hfiber : {x' : Fin N.inputDim → ℝ | N.bitVec x' = N.bitVec x} = {x' | 0 < x' 0} := by
    ext x'; simp only [mem_ofPred_eq]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h00 : N.bitVec x' ⟨0, 0⟩ = N.bitVec x ⟨0, 0⟩ := congrFun h ⟨0, 0⟩
      have hx_true : N.bitVec x ⟨0, 0⟩ = true :=
        N.bitVec_mk_eq_true_iff.mpr (by rw [hpre0 x]; norm_num [x])
      exact (hpre0 x') ▸ N.bitVec_mk_eq_true_iff.mp (h00.trans hx_true)
    · ext ⟨i, j⟩
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0
      rw [N.bitVec_mk_eq_true_iff.mpr (by rwa [hpre0 x']),
        N.bitVec_mk_eq_true_iff.mpr (by rw [hpre0 x]; norm_num [x])]
  have hnot_closed : ¬ IsClosed {x' : Fin N.inputDim → ℝ | N.bitVec x' = N.bitVec x} := by
    rw [hfiber]; intro hcl
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl 0 (by simp)
    have hmem : (fun _ : Fin 1 ↦ r / 2) ∈ Metric.ball (0 : Fin 1 → ℝ) r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]; intro _; rw [Pi.zero_apply, Real.dist_eq, sub_zero,
        abs_of_pos (half_pos hr)]; exact half_lt_self hr
    have hnot : ¬ (0 < r / 2) := by simpa using hball hmem
    linarith [half_pos hr]
  exact ⟨N, x, hw, hnot_closed, fun hpoly ↦ hnot_closed hpoly.isClosed⟩

/-- **Discrepancy counterexample 2**: 2-hidden-layer ReLU network (`z_1 = ReLU(x), z_2 = ReLU(z_1)`)
with nonzero hidden weights where `s₁ ≠ s₂` (`(false, false)` vs `(false, true)`) determine the same
full-dimensional polyhedron `N.polyhedron s₁ = N.polyhedron s₂ = (-∞, 0]`. -/
theorem exists_ne_bitVec_eq_fullDim_polyhedron :
    ∃ (N : ReluFFNN 2) (s₁ s₂ : N.HiddenNode → Bool),
      (∀ i j, N.hiddenWeight i j ≠ 0) ∧ s₁ ≠ s₂ ∧ N.polyhedron s₁ = N.polyhedron s₂ ∧
      (interior (N.polyhedron s₁)).Nonempty := by
  let N : ReluFFNN 2 :=
    { width := fun _ ↦ 1, params := fun _ ↦ ((1 : Matrix (Fin 1) (Fin 1) ℝ), 0) }
  let s₁ : N.HiddenNode → Bool := fun _ ↦ false
  let s₂ : N.HiddenNode → Bool := fun p ↦ decide (p.1 = 1)
  have hw : ∀ i j, N.hiddenWeight i j ≠ 0 := by
    intro i j h0; fin_cases i <;> fin_cases j <;>
      { have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 0 := congrFun h0 0; norm_num at h1 }
  have hs_ne : s₁ ≠ s₂ := fun h ↦ by simpa [s₁, s₂] using congrFun h ⟨1, 0⟩
  have hb1 : N.hiddenBias 1 = 0 := by rw [ReluFFNN.hiddenBias_def, ReluFFNN.bias_def]; rfl
  have hpoly_eq_Iic : ∀ s : N.HiddenNode → Bool, s ⟨0, 0⟩ = false →
      N.polyhedron s = {x : Fin 1 → ℝ | x 0 ≤ 0} := by
    intro s hs0
    obtain ⟨hW1, hb1_eff⟩ := twoLayer_secondEffective_eq_zero N s
      (fun j ↦ by obtain rfl : j = 0 := Subsingleton.elim j 0; exact hs0) hb1
    ext x; simp only [ReluFFNN.mem_polyhedron_iff, Sigma.forall]
    have hrow0 : N.constraintRow s ⟨0, 0⟩ ⬝ᵥ x ≤ N.constraintRHS s ⟨0, 0⟩ ↔ x 0 ≤ 0 := by
      rw [ReluFFNN.constraintRow_dotProduct_le_iff, ReluFFNN.effectiveHiddenWeight_zero,
        ReluFFNN.effectiveHiddenBias_zero, hs0, signOfBit_false, one_mul,
        ReluFFNN.hiddenWeight_def, ReluFFNN.weight_def, ReluFFNN.hiddenBias_def,
        ReluFFNN.bias_def]
      change (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ⬝ᵥ x + 0 ≤ 0 ↔ x 0 ≤ 0; simp [dotProduct]
    refine ⟨fun hx ↦ hrow0.mp (hx 0 0), fun hx i j ↦ ?_⟩; fin_cases i <;> fin_cases j
    · exact hrow0.mpr hx
    · change N.constraintRow s ⟨1, 0⟩ ⬝ᵥ x ≤ N.constraintRHS s ⟨1, 0⟩
      have hw1j : N.effectiveHiddenWeight s 1 0 = 0 := by rw [hW1]; rfl
      have hb1j : N.effectiveHiddenBias s 1 0 = 0 := by rw [hb1_eff]; rfl
      rw [ReluFFNN.constraintRow_dotProduct_le_iff, hw1j, hb1j, zero_dotProduct, add_zero, mul_zero]
  have hp₁ := hpoly_eq_Iic s₁ rfl
  have hp₂ := hpoly_eq_Iic s₂ (by simp [s₂])
  have hint : (interior (N.polyhedron s₁)).Nonempty := by
    rw [hp₁]; let U : Set (Fin 1 → ℝ) := {z | z 0 < 0}
    have hsub : U ⊆ {x : Fin 1 → ℝ | x 0 ≤ 0} := fun z (hz : z 0 < 0) ↦ hz.le
    exact ⟨fun _ ↦ -1, interior_maximal hsub
      (isOpen_lt (continuous_apply 0) continuous_const) (by simp [U])⟩
  exact ⟨N, s₁, s₂, hw, hs_ne, hp₁.trans hp₂.symm, hint⟩

/-- **Discrepancy counterexample 3**: 2-hidden-layer ReLU network on `ℝ²` (`W_1 = I_2, b_1 = 0,
W_2 = [[1, -1]], b_2 = 0, W_3 = [[1]], b_3 = 0`) with nonzero hidden weight rows where at
`x = (-1, -1)` the Layer-2 node has zero pre-activation while `x ∈ interior (N.polyhedron
(N.bitVec x))` and `x ∉ frontier (N.polyhedron s)` for all `s`. -/
theorem exists_preActivation_eq_zero_mem_interior_polyhedron :
    ∃ (N : ReluFFNN 2) (x : Fin N.inputDim → ℝ),
      (∀ i j, N.hiddenWeight i j ≠ 0) ∧
      (∃ j : Fin (N.hiddenWidth 1), N.preActivation 1 x j = 0) ∧
      x ∈ interior (N.polyhedron (N.bitVec x)) ∧
      ∀ s : N.HiddenNode → Bool, x ∉ frontier (N.polyhedron s) := by
  let W₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let W₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ k ↦ if k = 0 then 1 else -1
  let N : ReluFFNN 2 :=
    { width := ![2, 2, 1, 1]
      params := fun k ↦ match k with
        | ⟨0, _⟩ => (W₁, 0) | ⟨1, _⟩ => (W₂, 0) | ⟨2, _⟩ => ((1 : Matrix (Fin 1) (Fin 1) ℝ), 0) }
  let j0 : Fin (N.hiddenWidth 0) := ⟨0, by decide⟩
  let j1 : Fin (N.hiddenWidth 0) := ⟨1, by decide⟩
  let k0 : Fin (N.hiddenWidth 1) := ⟨0, by decide⟩
  let r0 : Fin N.inputDim := ⟨0, by decide⟩; let r1 : Fin N.inputDim := ⟨1, by decide⟩
  let x : Fin N.inputDim → ℝ := fun _ ↦ -1
  have hw : ∀ i j, N.hiddenWeight i j ≠ 0 := by
    intro i j h0
    rw [ReluFFNN.hiddenWeight_def, ReluFFNN.weight_def] at h0
    fin_cases i
    · fin_cases j
      · have h1 := congrFun h0 r0; change W₁ 0 0 = 0 at h1; norm_num [W₁] at h1
      · have h1 := congrFun h0 r1; change W₁ 1 1 = 0 at h1; norm_num [W₁] at h1
    · fin_cases j; have h1 := congrFun h0 ⟨0, by decide⟩; change W₂ 0 0 = 0 at h1; simp [W₂] at h1
  have hpre0 : ∀ (z : Fin N.inputDim → ℝ) (j : Fin (N.hiddenWidth 0)),
      N.preActivation 0 z j = z ⟨j.1, j.2⟩ := fun z j ↦ by
    rw [N.preActivation_zero_apply, ReluFFNN.hiddenWeight_def, ReluFFNN.weight_def,
      ReluFFNN.hiddenBias_def, ReluFFNN.bias_def]
    let z' : Fin 2 → ℝ := z
    change (W₁ *ᵥ z' + (0 : Fin 2 → ℝ)) ⟨j.1, j.2⟩ = z' ⟨j.1, j.2⟩
    rw [Matrix.one_mulVec, add_zero]
  have hb1 : N.hiddenBias 1 = 0 := by rw [ReluFFNN.hiddenBias_def, ReluFFNN.bias_def]; rfl
  have hpre1_x : N.preActivation 1 x k0 = 0 := by
    have ho : N.layerOutput (1 : Fin 2).castSucc x = 0 := by
      ext j; change N.layerOutput ((0 : Fin 2).succ) x j = 0
      rw [N.layerOutput_succ_apply_relu, hpre0 x j]; exact Real.relu_of_nonpos (by norm_num [x])
    rw [ReluFFNN.preActivation_def, ho, Matrix.mulVec_zero, zero_add, hb1]; rfl
  let U : Set (Fin N.inputDim → ℝ) := {z | z r0 < 0 ∧ z r1 < 0}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_apply r0) continuous_const).inter
      (isOpen_lt (continuous_apply r1) continuous_const)
  have hxU : x ∈ U := ⟨by norm_num [x], by norm_num [x]⟩
  have hrow0 : ∀ (s : N.HiddenNode → Bool) (j : Fin (N.hiddenWidth 0)) (z : Fin N.inputDim → ℝ),
      (N.constraintRow s ⟨0, j⟩ ⬝ᵥ z ≤ N.constraintRHS s ⟨0, j⟩) ↔
        signOfBit (s ⟨0, j⟩) * z ⟨j.1, j.2⟩ ≤ 0 := fun s j z ↦ by
    rw [ReluFFNN.constraintRow_dotProduct_le_iff, ReluFFNN.effectiveHiddenWeight_zero,
      ReluFFNN.effectiveHiddenBias_zero, ← N.preActivation_zero_apply z j, hpre0 z j]
  have hU_sub : ∀ s : N.HiddenNode → Bool, s ⟨0, j0⟩ = false → s ⟨0, j1⟩ = false →
      U ⊆ N.polyhedron s := by
    intro s hs0 hs1 z ⟨hz0, hz1⟩
    obtain ⟨hW1, hb1_eff⟩ := twoLayer_secondEffective_eq_zero N s
      (fun j ↦ by fin_cases j <;> assumption) hb1
    rw [ReluFFNN.mem_polyhedron_iff]; rintro ⟨i, j⟩; fin_cases i
    · fin_cases j
      · exact (hrow0 s j0 z).mpr (by simpa [hs0, j0, r0] using hz0.le)
      · exact (hrow0 s j1 z).mpr (by simpa [hs1, j1, r1] using hz1.le)
    · change N.constraintRow s ⟨1, j⟩ ⬝ᵥ z ≤ N.constraintRHS s ⟨1, j⟩
      have hw1j : N.effectiveHiddenWeight s 1 j = 0 := by rw [hW1]; rfl
      have hb1j : N.effectiveHiddenBias s 1 j = 0 := by rw [hb1_eff]; rfl
      rw [ReluFFNN.constraintRow_dotProduct_le_iff, hw1j, hb1j, zero_dotProduct, add_zero, mul_zero]
  have hx_int : x ∈ interior (N.polyhedron (N.bitVec x)) :=
    interior_maximal (hU_sub (N.bitVec x)
      (N.bitVec_mk_eq_false_iff.mpr (by rw [hpre0 x j0]; norm_num [x]))
      (N.bitVec_mk_eq_false_iff.mpr (by rw [hpre0 x j1]; norm_num [x]))) hU_open hxU
  have hx_not_front : ∀ s : N.HiddenNode → Bool, x ∉ frontier (N.polyhedron s) := by
    intro s hfr; rw [frontier, (N.isClosed_polyhedron s).closure_eq] at hfr
    obtain ⟨hxP, hxnot⟩ := hfr
    have hs_false : ∀ j : Fin (N.hiddenWidth 0), s ⟨0, j⟩ = false := fun j ↦ by
      have hj := (hrow0 s j x).mp ((N.mem_polyhedron_iff.mp hxP) ⟨0, j⟩)
      cases hs : s ⟨0, j⟩
      · rfl
      · rw [hs] at hj; norm_num [x] at hj
    exact hxnot (interior_maximal (hU_sub s (hs_false j0) (hs_false j1)) hU_open hxU)
  exact ⟨N, x, hw, ⟨k0, hpre1_x⟩, hx_int, hx_not_front⟩
end Counterexamples

end Papers.arxiv_2306_17418
