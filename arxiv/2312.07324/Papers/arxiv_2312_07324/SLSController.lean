module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Sébastien Brouillon, Andrea Martin,
   John Lygeros, Florian Dörfler, Giancarlo Ferrari Trecate, "Distributionally robust
   infinite-horizon control: from a pool of samples to the design of dependable controllers",
   arXiv:2312.07324, https://arxiv.org/abs/2312.07324. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07324.SLS

/-!
# SLS Controller Realization and Stationary Cost (`arXiv:2312.07324`)

This module formalizes the FIR controller state-space realization, Assumption 3 handover analysis,
and stationary Cesàro cost reduction of Brouillon et al. (`arXiv:2312.07324`) inside
`namespace Papers.arxiv_2312_07324`:

* **Proposition 8 (`prop:controller_implementation`, Eq. (24)) and Assumption 3**: controller
  `(controllerAK, controllerBK, controllerCK)` with output law `u_t = C_K *ᵥ x_K(t + 1)`
  (`prop8_closedLoop_eq_fir`, `prop8_handover_eq_fir_of_two_mul_T`), plus counterexamples
  `exists_counterexample_prop8_naive_output` and `exists_counterexample_assump3_handover`.
* **Stationary cost (`eq:quad_expectation_risk_def`, Assumption 1)**:
  `stationary_cesaro_cost_tendsto`.

## Formalization Notes

* `main.tex:1370-1424` (Proposition 8): Reading Eq. (24) with `u_t = C_K x_K(t)` fails Eq. (10)
  at `t = T`; `u_t = C_K x_K(t + 1)` restores Eq. (10) for all `t ≥ T`.
* `main.tex:700-702` (Assumption 3): External handover with `x_K(T) = 0` fails Eq. (10) at
  `t = T` and satisfies Eq. (10) for `t ≥ 2T`.
-/

open scoped Matrix Filter Topology
open MeasureTheory ProbabilityTheory

public section

namespace Papers.arxiv_2312_07324

section ControllerImplementation

/-- Controller state `CtrlState n p T = (Fin T × Fin n) ⊕ (Fin (T + 1) × Fin p)` (Eq. (24)). -/
abbrev CtrlState (n p T : ℕ) := (Fin T × Fin n) ⊕ (Fin (T + 1) × Fin p)

/-- Row-index equivalence aligning the block-partitioned controller realization with
`CtrlState n p T`. -/
@[expose] def ctrlRowEquiv (n p T : ℕ) (hT : 1 ≤ T) :
    (((Fin (T - 1) × Fin n) ⊕ Fin n) ⊕ ((Fin T × Fin p) ⊕ Fin p)) ≃ CtrlState n p T :=
  Equiv.sumCongr
    { toFun := fun | Sum.inl (k, i) => (⟨k.val, by omega⟩, i) | Sum.inr i => (⟨T - 1, by omega⟩, i)
      invFun := fun (s, i) ↦ if h : s.val < T - 1 then Sum.inl (⟨s.val, h⟩, i) else Sum.inr i
      left_inv := fun | Sum.inl (k, i) => by simp [k.isLt] | Sum.inr i => by simp
      right_inv := fun (s, i) ↦ by
        by_cases h : s.val < T - 1
        · simp [h]
        · simp [h, Fin.ext_iff]; omega }
    { toFun := fun | Sum.inl (k, j) => (k.castSucc, j) | Sum.inr j => (Fin.last T, j)
      invFun := fun (s, j) ↦ if h : s.val < T then Sum.inl (⟨s.val, h⟩, j) else Sum.inr j
      left_inv := fun | Sum.inl (k, j) => by simp [k.isLt] | Sum.inr j => by simp
      right_inv := fun (s, j) ↦ by
        by_cases h : s.val < T
        · simp [h]
        · simp [h, Fin.ext_iff]; omega }

/-- Column-index equivalence aligning the block-partitioned controller state matrix with
`CtrlState n p T`. -/
@[expose] def ctrlColEquiv (n p T : ℕ) (hT : 1 ≤ T) :
    ((Fin n ⊕ (Fin (T - 1) × Fin n)) ⊕ (Fin p ⊕ (Fin T × Fin p))) ≃ CtrlState n p T :=
  Equiv.sumCongr
    { toFun := fun | Sum.inl i => (⟨0, hT⟩, i) | Sum.inr (k, i) => (⟨k.val + 1, by omega⟩, i)
      invFun := fun (s, i) ↦
        if h : s.val = 0 then Sum.inl i else Sum.inr (⟨s.val - 1, by omega⟩, i)
      left_inv := fun | Sum.inl i => by simp | Sum.inr (k, i) => by simp
      right_inv := fun (s, i) ↦ by
        by_cases h : s.val = 0
        · simp [h, Fin.ext_iff]
        · simp [h, Fin.ext_iff]; omega }
    { toFun := fun | Sum.inl j => (0, j) | Sum.inr (k, j) => (k.succ, j)
      invFun := fun (s, j) ↦
        if h : s.val = 0 then Sum.inl j else Sum.inr (⟨s.val - 1, by omega⟩, j)
      left_inv := fun | Sum.inl j => by simp | Sum.inr (k, j) => by simp
      right_inv := fun (s, j) ↦ by
        by_cases h : s.val = 0
        · simp [h, Fin.ext_iff]
        · simp [h, Fin.ext_iff]; omega }

/-- Block-partitioned controller state matrix `A_K` (Eq. (24)). -/
@[expose] def controllerAKBlock {n m p T : ℕ} (Φ : FIRSystemResponse n m p T) :
    Matrix (((Fin (T - 1) × Fin n) ⊕ Fin n) ⊕ ((Fin T × Fin p) ⊕ Fin p))
      ((Fin n ⊕ (Fin (T - 1) × Fin n)) ⊕ (Fin p ⊕ (Fin T × Fin p))) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks 0 (1 : Matrix (Fin (T - 1) × Fin n) (Fin (T - 1) × Fin n) ℝ)
      0 (-(Matrix.of fun i (k, j) ↦ Φ.phiXW ⟨T - k.val, by omega⟩ i j)))
    (Matrix.fromBlocks 0 0 0 (-(Matrix.of fun i (k, j) ↦ Φ.phiXV ⟨T - k.val, by omega⟩ i j)))
    0 (Matrix.fromBlocks 0 (1 : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ) 0 0)

/-- Block-partitioned controller input matrix `B_K` (Eq. (24)). -/
@[expose] def controllerBKBlock {n m p T : ℕ} (Φ : FIRSystemResponse n m p T) :
    Matrix (((Fin (T - 1) × Fin n) ⊕ Fin n) ⊕ ((Fin T × Fin p) ⊕ Fin p)) (Fin p) ℝ :=
  blockCol (blockCol 0 (-Φ.phiXV 0)) (blockCol 0 (1 : Matrix (Fin p) (Fin p) ℝ))

/-- Block-partitioned controller output matrix `C_K` (Eq. (24)). -/
@[expose] def controllerCKBlock {n m p T : ℕ} (C : Matrix (Fin p) (Fin n) ℝ)
    (Φ : FIRSystemResponse n m p T) :
    Matrix (Fin m) (((Fin (T - 1) × Fin n) ⊕ Fin n) ⊕ ((Fin T × Fin p) ⊕ Fin p)) ℝ :=
  blockRow
    (blockRow (Matrix.of fun i (k, j) ↦ Φ.phiUW ⟨T - k.val, by omega⟩ i j) (Φ.phiUV 0 * C))
    (blockRow (Matrix.of fun i (k, j) ↦ Φ.phiUV ⟨T - k.val, by omega⟩ i j) (Φ.phiUV 0))

/-- Controller state matrix `A_K` on `CtrlState n p T` for `1 ≤ T` (Eq. (24)). -/
@[expose] def controllerAK {n m p T : ℕ} (hT : 1 ≤ T) (Φ : FIRSystemResponse n m p T) :
    Matrix (CtrlState n p T) (CtrlState n p T) ℝ :=
  (controllerAKBlock Φ).reindex (ctrlRowEquiv n p T hT) (ctrlColEquiv n p T hT)

lemma controllerAK_def {n m p T : ℕ} (hT : 1 ≤ T) (Φ : FIRSystemResponse n m p T) :
    controllerAK hT Φ =
      (controllerAKBlock Φ).reindex (ctrlRowEquiv n p T hT) (ctrlColEquiv n p T hT) := rfl

/-- Controller input matrix `B_K` on `CtrlState n p T` for `1 ≤ T` (Eq. (24)). -/
@[expose] def controllerBK {n m p T : ℕ} (hT : 1 ≤ T) (Φ : FIRSystemResponse n m p T) :
    Matrix (CtrlState n p T) (Fin p) ℝ :=
  (controllerBKBlock Φ).reindex (ctrlRowEquiv n p T hT) (Equiv.refl (Fin p))

lemma controllerBK_def {n m p T : ℕ} (hT : 1 ≤ T) (Φ : FIRSystemResponse n m p T) :
    controllerBK hT Φ =
      (controllerBKBlock Φ).reindex (ctrlRowEquiv n p T hT) (Equiv.refl (Fin p)) := rfl

/-- Controller output matrix `C_K` on `CtrlState n p T` for `1 ≤ T` (Eq. (24)). -/
@[expose] def controllerCK {n m p T : ℕ} (hT : 1 ≤ T) (C : Matrix (Fin p) (Fin n) ℝ)
    (Φ : FIRSystemResponse n m p T) : Matrix (Fin m) (CtrlState n p T) ℝ :=
  (controllerCKBlock C Φ).reindex (Equiv.refl (Fin m)) (ctrlRowEquiv n p T hT)

lemma controllerCK_def {n m p T : ℕ} (hT : 1 ≤ T) (C : Matrix (Fin p) (Fin n) ℝ)
    (Φ : FIRSystemResponse n m p T) :
    controllerCK hT C Φ =
      (controllerCKBlock C Φ).reindex (Equiv.refl (Fin m)) (ctrlRowEquiv n p T hT) := rfl

/-- Internal controller signal `δ_t` extracted from `x_K(t + 1)`. -/
@[expose] def controllerDelta {n p T : ℕ} (hT : 1 ≤ T) (xK : ℕ → CtrlState n p T → ℝ) (t : ℕ) :
    Fin n → ℝ :=
  fun i ↦ xK (t + 1) (Sum.inl (⟨T - 1, by omega⟩, i))

lemma controllerDelta_def {n p T : ℕ} (hT : 1 ≤ T) (xK : ℕ → CtrlState n p T → ℝ) (t : ℕ) :
    controllerDelta hT xK t = fun i ↦ xK (t + 1) (Sum.inl (⟨T - 1, by omega⟩, i)) := rfl

private lemma controllerAK_mulVec_inl_lt {n m p T : ℕ} (hT : 1 ≤ T)
    (Φ : FIRSystemResponse n m p T) (xK : CtrlState n p T → ℝ) {s : Fin T} (hs : s.val < T - 1) :
    (fun i ↦ (controllerAK hT Φ *ᵥ xK) (Sum.inl (s, i))) =
      fun i ↦ xK (Sum.inl (⟨s.val + 1, by omega⟩, i)) := by
  ext i; rw [controllerAK_def, Matrix.mulVec, dotProduct, ← (ctrlColEquiv n p T hT).sum_comp]
  have hrow : (ctrlRowEquiv n p T hT).symm (Sum.inl (s, i)) =
      Sum.inl (Sum.inl (⟨s.val, hs⟩, i)) := by simp [ctrlRowEquiv, hs]
  rw [Finset.sum_eq_single (Sum.inl (Sum.inr (⟨s.val, hs⟩, i)))]
  · simp [hrow, controllerAKBlock, ctrlColEquiv]
  · rintro ((j | ⟨k, j⟩) | (j | ⟨k, j⟩)) _ hne <;> simp [hrow, controllerAKBlock]
    have hne' : (⟨s.val, hs⟩, i) ≠ (k, j) := fun h ↦ hne (congrArg (Sum.inl ∘ Sum.inr) h.symm)
    simp [hne']
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private lemma controllerAK_mulVec_inl_last {n m p T : ℕ} (hT : 1 ≤ T)
    (Φ : FIRSystemResponse n m p T) (xK : CtrlState n p T → ℝ) :
    (fun i ↦ (controllerAK hT Φ *ᵥ xK) (Sum.inl (⟨T - 1, by omega⟩, i))) =
      -(∑ k : Fin (T - 1), Φ.phiXW ⟨T - k.val, by omega⟩ *ᵥ
          (fun j ↦ xK (Sum.inl (⟨k.val + 1, by omega⟩, j)))) -
      (∑ k : Fin T, Φ.phiXV ⟨T - k.val, by omega⟩ *ᵥ (fun j ↦ xK (Sum.inr (k.succ, j)))) := by
  ext i; rw [controllerAK_def, Matrix.mulVec, dotProduct, ← (ctrlColEquiv n p T hT).sum_comp]
  have hrow : (ctrlRowEquiv n p T hT).symm (Sum.inl (⟨T - 1, by omega⟩, i)) =
      Sum.inl (Sum.inr i) := by simp [ctrlRowEquiv]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, hrow]
  simp [controllerAKBlock, ctrlColEquiv, Fintype.sum_prod_type, Matrix.mulVec, dotProduct,
    sub_eq_add_neg]

private lemma controllerAK_mulVec_inr_lt {n m p T : ℕ} (hT : 1 ≤ T)
    (Φ : FIRSystemResponse n m p T) (xK : CtrlState n p T → ℝ) {s : Fin (T + 1)} (hs : s.val < T) :
    (fun j ↦ (controllerAK hT Φ *ᵥ xK) (Sum.inr (s, j))) =
      fun j ↦ xK (Sum.inr (⟨s.val + 1, by omega⟩, j)) := by
  ext j; rw [controllerAK_def, Matrix.mulVec, dotProduct, ← (ctrlColEquiv n p T hT).sum_comp]
  have hrow : (ctrlRowEquiv n p T hT).symm (Sum.inr (s, j)) =
      Sum.inr (Sum.inl (⟨s.val, hs⟩, j)) := by simp [ctrlRowEquiv, hs]
  rw [Finset.sum_eq_single (Sum.inr (Sum.inr (⟨s.val, hs⟩, j)))]
  · simp [hrow, controllerAKBlock, ctrlColEquiv]
  · rintro ((i | ⟨k, i⟩) | (i | ⟨k, i⟩)) _ hne <;> simp [hrow, controllerAKBlock]
    have hne' : (⟨s.val, hs⟩, j) ≠ (k, i) := fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inr) h.symm)
    simp [hne']
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private lemma controllerAK_mulVec_inr_last {n m p T : ℕ} (hT : 1 ≤ T)
    (Φ : FIRSystemResponse n m p T) (xK : CtrlState n p T → ℝ) :
    (fun j ↦ (controllerAK hT Φ *ᵥ xK) (Sum.inr (Fin.last T, j))) = 0 := by
  ext j; rw [controllerAK_def, Matrix.mulVec, dotProduct, ← (ctrlColEquiv n p T hT).sum_comp]
  have hrow : (ctrlRowEquiv n p T hT).symm (Sum.inr (Fin.last T, j)) = Sum.inr (Sum.inr j) := by
    simp [ctrlRowEquiv]
  exact Finset.sum_eq_zero fun q _ ↦ by
    rcases q with ((i | ⟨k, i⟩) | (i | ⟨k, i⟩)) <;> simp [hrow, controllerAKBlock]

private lemma controllerBK_mulVec_inl {n m p T : ℕ} (hT : 1 ≤ T)
    (Φ : FIRSystemResponse n m p T) (y : Fin p → ℝ) (s : Fin T) :
    (fun i ↦ (controllerBK hT Φ *ᵥ y) (Sum.inl (s, i))) =
      if s.val = T - 1 then -(Φ.phiXV 0 *ᵥ y) else 0 := by
  ext i; rw [controllerBK_def, Matrix.mulVec, dotProduct]
  by_cases hs : s.val < T - 1
  · simp [ctrlRowEquiv, hs, hs.ne, controllerBKBlock]
  · simp [ctrlRowEquiv, show s.val = T - 1 by omega, controllerBKBlock, Matrix.mulVec, dotProduct]

private lemma controllerBK_mulVec_inr {n m p T : ℕ} (hT : 1 ≤ T)
    (Φ : FIRSystemResponse n m p T) (y : Fin p → ℝ) (s : Fin (T + 1)) :
    (fun j ↦ (controllerBK hT Φ *ᵥ y) (Sum.inr (s, j))) =
      if s.val = T then y else 0 := by
  ext j; rw [controllerBK_def, Matrix.mulVec, dotProduct]
  by_cases hs : s.val < T
  · simp [ctrlRowEquiv, hs, hs.ne, controllerBKBlock]
  · simp [ctrlRowEquiv, show s.val = T by omega, controllerBKBlock, Matrix.one_apply]

private lemma controllerCK_mulVec_eq {n m p T : ℕ} (hT : 1 ≤ T)
    (C : Matrix (Fin p) (Fin n) ℝ) (Φ : FIRSystemResponse n m p T) (xK : CtrlState n p T → ℝ) :
    controllerCK hT C Φ *ᵥ xK =
      (∑ k : Fin (T - 1), Φ.phiUW ⟨T - k.val, by omega⟩ *ᵥ
          (fun j ↦ xK (Sum.inl (⟨k.val, by omega⟩, j)))) +
      (Φ.phiUV 0 * C) *ᵥ (fun j ↦ xK (Sum.inl (⟨T - 1, by omega⟩, j))) +
      (∑ k : Fin T, Φ.phiUV ⟨T - k.val, by omega⟩ *ᵥ
          (fun j ↦ xK (Sum.inr (k.castSucc, j)))) +
      Φ.phiUV 0 *ᵥ (fun j ↦ xK (Sum.inr (Fin.last T, j))) := by
  ext i; rw [controllerCK_def, Matrix.mulVec, dotProduct, ← (ctrlRowEquiv n p T hT).sum_comp,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.symm_apply_apply]
  simp only [controllerCKBlock, blockRow_apply_inl, blockRow_apply_inr, Matrix.of_apply,
    ctrlRowEquiv, Equiv.coe_fn_mk, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Fintype.sum_prod_type, Pi.add_apply, Finset.sum_apply, Matrix.mulVec, dotProduct]
  ring

private lemma controller_buffer_invariant {n m p T : ℕ} (hT : 1 ≤ T)
    (Φ : FIRSystemResponse n m p T) (xK : ℕ → CtrlState n p T → ℝ) (y : ℕ → Fin p → ℝ)
    (hxK0 : xK 0 = 0)
    (hxKstep : ∀ t, xK (t + 1) = controllerAK hT Φ *ᵥ xK t + controllerBK hT Φ *ᵥ y t) :
    ∀ t : ℕ,
      (∀ s : Fin T, (fun i ↦ xK t (Sum.inl (s, i))) =
        if T ≤ t + s.val then controllerDelta hT xK (t + s.val - T) else 0) ∧
      (∀ s : Fin (T + 1), (fun j ↦ xK t (Sum.inr (s, j))) =
        if T + 1 ≤ t + s.val then y (t + s.val - (T + 1)) else 0) := by
  intro t; induction t with
  | zero =>
    exact ⟨fun s ↦ by ext i; simp [hxK0, show ¬ T ≤ s.val by omega],
      fun s ↦ by ext j; simp [hxK0, show ¬ T < s.val by omega]⟩
  | succ t ih =>
    rcases ih with ⟨ihδ, ihy⟩; refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
    · by_cases hs : s.val < T - 1
      · have hstep : (fun i ↦ xK (t + 1) (Sum.inl (s, i))) =
            fun i ↦ xK t (Sum.inl (⟨s.val + 1, by omega⟩, i)) := by
          ext i; have h := congrFun (hxKstep t) (Sum.inl (s, i))
          have hA := congrFun (controllerAK_mulVec_inl_lt hT Φ (xK t) hs) i
          have hB := congrFun (controllerBK_mulVec_inl hT Φ (y t) s) i
          simp only [Pi.add_apply, hA, hB, hs.ne, ↓reduceIte, Pi.zero_apply, add_zero] at h
          exact h
        rw [hstep, ihδ ⟨s.val + 1, by omega⟩]
        simp only [show t + 1 + s.val = t + (s.val + 1) by omega]
      · have hfin : s = ⟨T - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin]
        simp [show T ≤ t + 1 + (T - 1) by omega, show t + 1 + (T - 1) - T = t by omega,
          controllerDelta_def]
    · by_cases hs : s.val < T
      · have hstep : (fun j ↦ xK (t + 1) (Sum.inr (s, j))) =
            fun j ↦ xK t (Sum.inr (⟨s.val + 1, by omega⟩, j)) := by
          ext j; have h := congrFun (hxKstep t) (Sum.inr (s, j))
          have hA := congrFun (controllerAK_mulVec_inr_lt hT Φ (xK t) hs) j
          have hB := congrFun (controllerBK_mulVec_inr hT Φ (y t) s) j
          simp only [Pi.add_apply, hA, hB, hs.ne, ↓reduceIte, Pi.zero_apply, add_zero] at h
          exact h
        rw [hstep, ihy ⟨s.val + 1, by omega⟩]
        simp only [show t + 1 + s.val = t + (s.val + 1) by omega]
      · have hfin : s = Fin.last T := Fin.ext (by simp; omega)
        rw [hfin]
        simp only [Fin.val_last, show T + 1 ≤ t + 1 + T by omega, ↓reduceIte,
          show t + 1 + T - (T + 1) = t by omega]
        ext j; have h := congrFun (hxKstep t) (Sum.inr (Fin.last T, j))
        have hA := congrFun (controllerAK_mulVec_inr_last hT Φ (xK t)) j
        have hB := congrFun (controllerBK_mulVec_inr hT Φ (y t) (Fin.last T)) j
        simpa [hA, hB] using h

private lemma ite_nat_sub_eq_int {α : Type*} (f : ℕ → α) (z₀ : α) (T t s : ℕ) (hs : s ≤ T) :
    (if T ≤ t + s then f (t + s - T) else z₀) =
      if (0 : ℤ) ≤ (t : ℤ) - (T - s : ℕ) then f ((t : ℤ) - (T - s : ℕ)).toNat else z₀ := by
  by_cases h : T ≤ t + s
  · have hi : (0 : ℤ) ≤ (t : ℤ) - (T - s : ℕ) := by omega
    have hn : ((t : ℤ) - (T - s : ℕ)).toNat = t + s - T := by omega
    simp only [h, hi, hn, ↓reduceIte]
  · have hi : ¬((0 : ℤ) ≤ (t : ℤ) - (T - s : ℕ)) := by omega
    simp only [h, hi, ↓reduceIte]

private lemma sum_fin_T_sub_one_eq {V : Type*} [AddCommMonoid V] {T : ℕ} (g : ℕ → ℕ → V) :
    (∑ k : Fin (T - 1), g (T - k.val) (T - 1 - k.val)) =
      ∑ m ∈ Finset.Icc 1 (T - 1), g (m + 1) m := by
  have heq : Finset.Icc 1 (T - 1) =
      Finset.image (fun k : Fin (T - 1) ↦ T - 1 - k.val) Finset.univ := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨T - 1 - m, by omega⟩, by dsimp; omega⟩, fun ⟨k, hk⟩ ↦ by omega⟩
  rw [heq, Finset.sum_image (fun a _ b _ hab ↦ Fin.ext (by omega))]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [show T - k.val = T - 1 - k.val + 1 by omega]

private lemma sum_fin_T_eq {V : Type*} [AddCommMonoid V] {T : ℕ} (g : ℕ → V) :
    (∑ k : Fin T, g (T - k.val)) = ∑ m ∈ Finset.Icc 1 T, g m := by
  have heq : Finset.Icc 1 T = Finset.image (fun k : Fin T ↦ T - k.val) Finset.univ := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨T - m, by omega⟩, by dsimp; omega⟩, fun ⟨k, hk⟩ ↦ by omega⟩
  rw [heq, Finset.sum_image (fun a _ b _ hab ↦ Fin.ext (by omega))]

private lemma controller_delta_and_u_eq {n m p T : ℕ} (hT : 1 ≤ T)
    (Φ : FIRSystemResponse n m p T) (C : Matrix (Fin p) (Fin n) ℝ)
    (xK : ℕ → CtrlState n p T → ℝ) (y : ℕ → Fin p → ℝ) (u : ℕ → Fin m → ℝ)
    (hxK0 : xK 0 = 0)
    (hxKstep : ∀ t, xK (t + 1) = controllerAK hT Φ *ᵥ xK t + controllerBK hT Φ *ᵥ y t)
    (hu : ∀ t, u t = controllerCK hT C Φ *ᵥ xK (t + 1)) (hxv0 : Φ.phiXV 0 = 0) :
    let δZ : ℤ → Fin n → ℝ := fun s ↦ if 0 ≤ s then controllerDelta hT xK s.toNat else 0
    let yZ : ℤ → Fin p → ℝ := fun s ↦ if 0 ≤ s then y s.toNat else 0
    (∀ t : ℕ, controllerDelta hT xK t =
      -(∑ k ∈ Finset.Icc 1 (T - 1), coeffAt Φ.phiXW (k + 1) *ᵥ δZ ((t : ℤ) - k)) -
      (∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiXV k *ᵥ yZ ((t : ℤ) - k))) ∧
    (∀ t : ℕ, u t =
      (∑ k ∈ Finset.Icc 1 (T - 1), coeffAt Φ.phiUW (k + 1) *ᵥ δZ ((t : ℤ) - k)) +
      (Φ.phiUV 0 * C) *ᵥ controllerDelta hT xK t +
      (∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiUV k *ᵥ yZ ((t : ℤ) - k)) +
      Φ.phiUV 0 *ᵥ y t) := by
  dsimp only
  have hinv := controller_buffer_invariant hT Φ xK y hxK0 hxKstep
  let δZ : ℤ → Fin n → ℝ := fun s ↦ if 0 ≤ s then controllerDelta hT xK s.toNat else 0
  let yZ : ℤ → Fin p → ℝ := fun s ↦ if 0 ≤ s then y s.toNat else 0
  have hδ1 : ∀ t (k : Fin (T - 1)),
      (fun j ↦ xK t (Sum.inl (⟨k.val + 1, by omega⟩, j))) = δZ ((t : ℤ) - (T - 1 - k.val : ℕ)) :=
    fun t k ↦ by
      rw [(hinv t).1 ⟨k.val + 1, by omega⟩, ite_nat_sub_eq_int (controllerDelta hT xK) 0 T t
        (k.val + 1) (by omega), show T - (k.val + 1) = T - 1 - k.val by omega]
  have hy1 : ∀ t (k : Fin T),
      (fun j ↦ xK t (Sum.inr (k.succ, j))) = yZ ((t : ℤ) - (T - k.val : ℕ)) := fun t k ↦ by
    rw [(hinv t).2 k.succ, Fin.val_succ,
      ite_nat_sub_eq_int y 0 (T + 1) t (k.val + 1) (by omega),
      show T + 1 - (k.val + 1) = T - k.val by omega]
  have hδ2 : ∀ t (k : Fin (T - 1)),
      (fun j ↦ xK (t + 1) (Sum.inl (⟨k.val, by omega⟩, j))) = δZ ((t : ℤ) - (T - 1 - k.val : ℕ)) :=
    fun t k ↦ by
      rw [(hinv (t + 1)).1 ⟨k.val, by omega⟩,
        ite_nat_sub_eq_int (controllerDelta hT xK) 0 T (t + 1) k.val (by omega)]
      simp only [Nat.cast_add, Nat.cast_one]
      have hs1 : (t : ℤ) + 1 - (T - k.val : ℕ) = (t : ℤ) - (T - 1 - k.val : ℕ) := by omega
      rw [hs1]
  have hy2 : ∀ t (k : Fin T),
      (fun j ↦ xK (t + 1) (Sum.inr (k.castSucc, j))) = yZ ((t : ℤ) - (T - k.val : ℕ)) :=
    fun t k ↦ by
      rw [(hinv (t + 1)).2 k.castSucc, Fin.val_castSucc,
        ite_nat_sub_eq_int y 0 (T + 1) (t + 1) k.val (by omega)]
      simp only [Nat.cast_add, Nat.cast_one]
      have hs1 : (t : ℤ) + 1 - (T + 1 - k.val : ℕ) = (t : ℤ) - (T - k.val : ℕ) := by omega
      rw [hs1]
  have hca_w : ∀ {r c : ℕ} (M : Fin (T + 1) → Matrix (Fin r) (Fin c) ℝ) (k : Fin (T - 1)),
      M ⟨T - k.val, by omega⟩ = coeffAt M (T - k.val) := fun M k ↦ (coeffAt_of_le _ (by omega)).symm
  have hca_v : ∀ {r c : ℕ} (M : Fin (T + 1) → Matrix (Fin r) (Fin c) ℝ) (k : Fin T),
      M ⟨T - k.val, by omega⟩ = coeffAt M (T - k.val) := fun M k ↦ (coeffAt_of_le _ (by omega)).symm
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hstep : controllerDelta hT xK t =
        -(∑ k : Fin (T - 1), Φ.phiXW ⟨T - k.val, by omega⟩ *ᵥ
            (fun j ↦ xK t (Sum.inl (⟨k.val + 1, by omega⟩, j)))) -
        (∑ k : Fin T, Φ.phiXV ⟨T - k.val, by omega⟩ *ᵥ (fun j ↦ xK t (Sum.inr (k.succ, j)))) := by
      ext i; have h := congrFun (hxKstep t) (Sum.inl (⟨T - 1, by omega⟩, i))
      have hA := congrFun (controllerAK_mulVec_inl_last hT Φ (xK t)) i
      have hB := congrFun (controllerBK_mulVec_inl hT Φ (y t) ⟨T - 1, by omega⟩) i
      simp only [Pi.add_apply, hA, hB, ↓reduceIte, hxv0, Matrix.zero_mulVec, neg_zero,
        Pi.zero_apply, add_zero] at h; exact h
    rw [hstep]
    simp_rw [hδ1, hy1, hca_w, hca_v,
      sum_fin_T_sub_one_eq (fun r s ↦ coeffAt Φ.phiXW r *ᵥ δZ ((t : ℤ) - s)),
      sum_fin_T_eq (fun r ↦ coeffAt Φ.phiXV r *ᵥ yZ ((t : ℤ) - r))]
    rfl
  · rw [hu t, controllerCK_mulVec_eq]
    have hlast_y : (fun j ↦ xK (t + 1) (Sum.inr (Fin.last T, j))) = y t := by
      rw [(hinv (t + 1)).2 (Fin.last T)]
      simp [show t + 1 + T - (T + 1) = t by omega]
    simp_rw [hδ2, hy2, hlast_y, ← controllerDelta_def hT, hca_w, hca_v,
      sum_fin_T_sub_one_eq (fun r s ↦ coeffAt Φ.phiUW r *ᵥ δZ ((t : ℤ) - s)),
      sum_fin_T_eq (fun r ↦ coeffAt Φ.phiUV r *ᵥ yZ ((t : ℤ) - r))]
    rfl

private lemma sum_Icc_1_T_shift {V : Type*} [AddCommMonoid V] {T : ℕ} (hT : 1 ≤ T) (f : ℕ → V) :
    (∑ k ∈ Finset.Icc 1 T, f k) = f 1 + ∑ k ∈ Finset.Icc 1 (T - 1), f (k + 1) := by
  have hsub : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsh : Finset.Icc 2 T = (Finset.Icc 1 (T - 1)).image (· + 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_image]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, ⟨by omega, by omega⟩, by omega⟩, fun ⟨j, hj, hjm⟩ ↦ by omega⟩
  rw [hsub, Finset.sum_insert (by simp), hsh, Finset.sum_image (fun a _ b _ h ↦ by omega)]

private lemma sum_Icc_1_T_drop_top {V : Type*} [AddCommMonoid V] {T : ℕ} (hT : 1 ≤ T)
    (f : ℕ → V) (htop : f T = 0) :
    (∑ k ∈ Finset.Icc 1 T, f k) = ∑ k ∈ Finset.Icc 1 (T - 1), f k := by
  have hsub : Finset.Icc 1 T = insert T (Finset.Icc 1 (T - 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsub, Finset.sum_insert (by simp; omega), htop, zero_add]

private lemma sum_Icc_0_T_eq {V : Type*} [AddCommMonoid V] (T : ℕ) (f : ℕ → V) :
    (∑ k ∈ Finset.Icc 0 T, f k) = f 0 + ∑ k ∈ Finset.Icc 1 T, f k := by
  have hsub : Finset.Icc 0 T = insert 0 (Finset.Icc 1 T) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsub, Finset.sum_insert (by simp)]

private lemma sls_telescope_identity {r n p T : ℕ} (hT : 1 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Mw : Fin (T + 1) → Matrix (Fin r) (Fin n) ℝ)
    (Mv : Fin (T + 1) → Matrix (Fin r) (Fin p) ℝ)
    (hrec : ∀ k ∈ Finset.Icc 1 T, coeffAt Mw (k + 1) = coeffAt Mw k * A + coeffAt Mv k * C)
    (x δ w : ℕ → Fin n → ℝ) (y v : ℕ → Fin p → ℝ)
    (hy : ∀ s, y s = C *ᵥ x s + v s)
    (hδ : ∀ s, δ (s + 1) = A *ᵥ x s - x (s + 1) + w s)
    {t : ℕ} (ht : T ≤ t) :
    (∑ k ∈ Finset.Icc 1 T, coeffAt Mw k *ᵥ δ (t + 1 - k)) +
      (∑ k ∈ Finset.Icc 1 T, coeffAt Mv k *ᵥ y (t - k)) =
    -(coeffAt Mw 1 *ᵥ x t) +
      ∑ k ∈ Finset.Icc 1 T, (coeffAt Mw k *ᵥ w (t - k) + coeffAt Mv k *ᵥ v (t - k)) := by
  have hterm : ∀ k ∈ Finset.Icc 1 T,
      coeffAt Mw k *ᵥ δ (t + 1 - k) + coeffAt Mv k *ᵥ y (t - k) =
        coeffAt Mw (k + 1) *ᵥ x (t - k) - coeffAt Mw k *ᵥ x (t + 1 - k) +
          (coeffAt Mw k *ᵥ w (t - k) + coeffAt Mv k *ᵥ v (t - k)) := fun k hk ↦ by
    have hk' := Finset.mem_Icc.mp hk
    have hsub : t - k + 1 = t + 1 - k := by omega
    have hδk := hδ (t - k); rw [hsub] at hδk
    rw [hδk, hy (t - k), hrec k hk]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.add_mulVec]
    abel
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  simp_rw [sub_eq_add_neg, Finset.sum_add_distrib]
  have h1 : (∑ k ∈ Finset.Icc 1 T, coeffAt Mw (k + 1) *ᵥ x (t - k)) =
      ∑ k ∈ Finset.Icc 1 (T - 1), coeffAt Mw (k + 1) *ᵥ x (t + 1 - (k + 1)) := by
    rw [sum_Icc_1_T_drop_top hT _ (by simp)]
    exact Finset.sum_congr rfl fun k hk ↦ by
      have hk' := Finset.mem_Icc.mp hk
      rw [show t - k = t + 1 - (k + 1) by omega]
  have h2 : (∑ k ∈ Finset.Icc 1 T, -(coeffAt Mw k *ᵥ x (t + 1 - k))) =
      -(coeffAt Mw 1 *ᵥ x t) +
        ∑ k ∈ Finset.Icc 1 (T - 1), -(coeffAt Mw (k + 1) *ᵥ x (t + 1 - (k + 1))) := by
    rw [sum_Icc_1_T_shift hT (fun k ↦ -(coeffAt Mw k *ᵥ x (t + 1 - k)))]
    simp [show t + 1 - 1 = t by omega]
  rw [h1, h2, add_left_comm, ← Finset.sum_add_distrib]; simp

/-- **Proposition 8 (`prop:controller_implementation`, Eq. (24))**: For `1 ≤ T` and achievable `Φ`,
running the plant with `π(Φ)` from `x_K(0) = 0` under `u_t = C_K *ᵥ x_K(t + 1)` yields
`(a)` `δ_0 = 0` and `δ_{t+1} = -B *ᵥ u_t`, and
`(b)` `x_t = Φ_x *ᵥ ξ_{t-T:t}` and `u_t = Φ_u *ᵥ ξ_{t-T:t}` for all `t ≥ T`. -/
theorem prop8_closedLoop_eq_fir {n m p T : ℕ} (hT : 1 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Φ : FIRSystemResponse n m p T) (hΦ : Φ.IsMatrixAchievable A B C)
    (w : ℕ → Fin n → ℝ) (v : ℕ → Fin p → ℝ)
    (x : ℕ → Fin n → ℝ) (y : ℕ → Fin p → ℝ)
    (xK : ℕ → CtrlState n p T → ℝ) (u : ℕ → Fin m → ℝ)
    (hxK0 : xK 0 = 0)
    (hy : ∀ t, y t = C *ᵥ x t + v t)
    (hxKstep : ∀ t, xK (t + 1) = controllerAK hT Φ *ᵥ xK t + controllerBK hT Φ *ᵥ y t)
    (hu : ∀ t, u t = controllerCK hT C Φ *ᵥ xK (t + 1))
    (hxstep : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t + w t) :
    (controllerDelta hT xK 0 = 0 ∧ ∀ t, controllerDelta hT xK (t + 1) = -B *ᵥ u t) ∧
      ∀ t ≥ T, x t = Φ.toXMatrix *ᵥ noiseWindowVec w v T t ∧
        u t = Φ.toUMatrix *ᵥ noiseWindowVec w v T t := by
  have hc := (prop9_matrixAchievable_iff_coeffAchievable A B C Φ).mp hΦ
  rcases hc with ⟨⟨hxw0, hxv0, huw0⟩, ⟨hxw1, hxv1, huw1⟩, hrec⟩
  have hdu := controller_delta_and_u_eq hT Φ C xK y u hxK0 hxKstep hu hxv0
  dsimp only at hdu
  let δZ : ℤ → Fin n → ℝ := fun s ↦ if 0 ≤ s then controllerDelta hT xK s.toNat else 0
  let yZ : ℤ → Fin p → ℝ := fun s ↦ if 0 ≤ s then y s.toNat else 0
  have hδ0 : controllerDelta hT xK 0 = 0 := by
    have h0 : controllerDelta hT xK 0 =
        -(∑ k ∈ Finset.Icc 1 (T - 1), coeffAt Φ.phiXW (k + 1) *ᵥ δZ ((0 : ℕ) - k)) -
        (∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiXV k *ᵥ yZ ((0 : ℕ) - k)) := hdu.1 0
    have hz1 : ∀ k ∈ Finset.Icc 1 (T - 1), ¬((0 : ℤ) ≤ (0 : ℕ) - k) := fun k hk ↦ by
      have := (Finset.mem_Icc.mp hk).1; omega
    have hz2 : ∀ k ∈ Finset.Icc 1 T, ¬((0 : ℤ) ≤ (0 : ℕ) - k) := fun k hk ↦ by
      have := (Finset.mem_Icc.mp hk).1; omega
    have hs1 : (∑ k ∈ Finset.Icc 1 (T - 1), coeffAt Φ.phiXW (k + 1) *ᵥ δZ ((0 : ℕ) - k)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp only [δZ, hz1 k hk, ↓reduceIte, Matrix.mulVec_zero]
    have hs2 : (∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiXV k *ᵥ yZ ((0 : ℕ) - k)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp only [yZ, hz2 k hk, ↓reduceIte, Matrix.mulVec_zero]
    rw [hs1, hs2, neg_zero, sub_zero] at h0
    exact h0
  have hδstep : ∀ t, controllerDelta hT xK (t + 1) = -B *ᵥ u t := fun t ↦ by
    have hδ_next : controllerDelta hT xK (t + 1) =
        -(∑ k ∈ Finset.Icc 1 (T - 1),
            coeffAt Φ.phiXW (k + 1) *ᵥ δZ (((t + 1 : ℕ) : ℤ) - k)) -
        (∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiXV k *ᵥ yZ (((t + 1 : ℕ) : ℤ) - k)) := hdu.1 (t + 1)
    have hδ_curr : controllerDelta hT xK t =
        -(∑ k ∈ Finset.Icc 1 (T - 1), coeffAt Φ.phiXW (k + 1) *ᵥ δZ ((t : ℤ) - k)) -
        (∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiXV k *ᵥ yZ ((t : ℤ) - k)) := hdu.1 t
    have hu_curr : u t =
        (∑ k ∈ Finset.Icc 1 (T - 1), coeffAt Φ.phiUW (k + 1) *ᵥ δZ ((t : ℤ) - k)) +
        (Φ.phiUV 0 * C) *ᵥ controllerDelta hT xK t +
        (∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiUV k *ᵥ yZ ((t : ℤ) - k)) +
        Φ.phiUV 0 *ᵥ y t := hdu.2 t
    have hXW_rec : ∀ k ∈ Finset.Icc 1 T, coeffAt Φ.phiXW (k + 1) =
        A * coeffAt Φ.phiXW k + B * coeffAt Φ.phiUW k := fun k hk ↦ by
      have hk' := Finset.mem_Icc.mp hk; simpa [hk'.2] using (hrec k hk'.1 hk'.2).1
    have hXV_rec : ∀ k ∈ Finset.Icc 0 T, coeffAt Φ.phiXV (k + 1) =
        A * coeffAt Φ.phiXV k + B * coeffAt Φ.phiUV k := fun k hk ↦ by
      rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk).1 with rfl | hk1
      · simp [hxv1, hxv0]
      · have hk' := Finset.mem_Icc.mp hk; simpa [hk'.2] using (hrec k hk1 hk'.2).2.1
    rw [(sum_Icc_1_T_drop_top hT (fun k ↦ coeffAt Φ.phiXW (k + 1) *ᵥ δZ (((t + 1 : ℕ) : ℤ) - k))
      (by simp)).symm] at hδ_next
    have hsum_v : (∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiXV k *ᵥ yZ (((t + 1 : ℕ) : ℤ) - k)) =
        ∑ k ∈ Finset.Icc 0 T, coeffAt Φ.phiXV (k + 1) *ᵥ yZ ((t : ℤ) - k) := by
      have hsh : Finset.Icc 1 T = (Finset.Icc 0 (T - 1)).image (· + 1) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_image]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, ⟨by omega, by omega⟩, by omega⟩, fun ⟨j, hj, hjm⟩ ↦ by omega⟩
      have hsub : Finset.Icc 0 T = insert T (Finset.Icc 0 (T - 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsh, Finset.sum_image (fun a _ b _ h ↦ by omega), hsub,
        Finset.sum_insert (by simp; omega), coeffAt_of_gt _ (Nat.lt_succ_self T),
        Matrix.zero_mulVec, zero_add]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [show (((t + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) = (t : ℤ) - (k : ℤ) by push_cast; ring]
    rw [hsum_v] at hδ_next
    have hshift_w : ∀ {r : ℕ} (M : ℕ → Matrix (Fin r) (Fin n) ℝ),
        (∑ k ∈ Finset.Icc 1 T, M k *ᵥ δZ (((t + 1 : ℕ) : ℤ) - k)) =
          M 1 *ᵥ controllerDelta hT xK t +
            ∑ k ∈ Finset.Icc 1 (T - 1), M (k + 1) *ᵥ δZ ((t : ℤ) - k) := fun M ↦ by
      rw [sum_Icc_1_T_shift hT]; congr 1
      · simp [δZ]
      · exact Finset.sum_congr rfl fun k _ ↦ by
          rw [show (((t + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) = (t : ℤ) - (k : ℤ) by push_cast; ring]
    have hshift_v0 : ∀ {r : ℕ} (M : ℕ → Matrix (Fin r) (Fin p) ℝ),
        (∑ k ∈ Finset.Icc 0 T, M k *ᵥ yZ ((t : ℤ) - k)) =
          M 0 *ᵥ y t + ∑ k ∈ Finset.Icc 1 T, M k *ᵥ yZ ((t : ℤ) - k) := fun M ↦ by
      rw [sum_Icc_0_T_eq]; simp [yZ]
    have hsum_w_exp : (∑ k ∈ Finset.Icc 1 T,
          coeffAt Φ.phiXW (k + 1) *ᵥ δZ (((t + 1 : ℕ) : ℤ) - k)) =
        A *ᵥ (∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiXW k *ᵥ δZ (((t + 1 : ℕ) : ℤ) - k)) +
          B *ᵥ (∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiUW k *ᵥ δZ (((t + 1 : ℕ) : ℤ) - k)) := by
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [hXW_rec k hk]]
      simp only [Matrix.add_mulVec, Finset.sum_add_distrib, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_sum]
    have hsum_v_exp : (∑ k ∈ Finset.Icc 0 T, coeffAt Φ.phiXV (k + 1) *ᵥ yZ ((t : ℤ) - k)) =
        A *ᵥ (∑ k ∈ Finset.Icc 0 T, coeffAt Φ.phiXV k *ᵥ yZ ((t : ℤ) - k)) +
          B *ᵥ (∑ k ∈ Finset.Icc 0 T, coeffAt Φ.phiUV k *ᵥ yZ ((t : ℤ) - k)) := by
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [hXV_rec k hk]]
      simp only [Matrix.add_mulVec, Finset.sum_add_distrib, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_sum]
    rw [hsum_w_exp, hsum_v_exp, hshift_w (coeffAt Φ.phiXW), hshift_w (coeffAt Φ.phiUW),
      hshift_v0 (coeffAt Φ.phiXV), hshift_v0 (coeffAt Φ.phiUV)] at hδ_next
    have hA_zero : (coeffAt Φ.phiXW 1 *ᵥ controllerDelta hT xK t +
          ∑ k ∈ Finset.Icc 1 (T - 1), coeffAt Φ.phiXW (k + 1) *ᵥ δZ ((t : ℤ) - k)) +
        (coeffAt Φ.phiXV 0 *ᵥ y t +
          ∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiXV k *ᵥ yZ ((t : ℤ) - k)) = 0 := by
      rw [hxw1, Matrix.one_mulVec, show coeffAt Φ.phiXV 0 = 0 by simp [hxv0], Matrix.zero_mulVec,
        zero_add, hδ_curr]; abel
    have hB_eq : (coeffAt Φ.phiUW 1 *ᵥ controllerDelta hT xK t +
          ∑ k ∈ Finset.Icc 1 (T - 1), coeffAt Φ.phiUW (k + 1) *ᵥ δZ ((t : ℤ) - k)) +
        (coeffAt Φ.phiUV 0 *ᵥ y t +
          ∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiUV k *ᵥ yZ ((t : ℤ) - k)) = u t := by
      rw [huw1, show coeffAt Φ.phiUV 0 = Φ.phiUV 0 by simp, hu_curr]; abel
    have hcomb : -(A *ᵥ (coeffAt Φ.phiXW 1 *ᵥ controllerDelta hT xK t +
          ∑ k ∈ Finset.Icc 1 (T - 1), coeffAt Φ.phiXW (k + 1) *ᵥ δZ ((t : ℤ) - k)) +
        B *ᵥ (coeffAt Φ.phiUW 1 *ᵥ controllerDelta hT xK t +
          ∑ k ∈ Finset.Icc 1 (T - 1), coeffAt Φ.phiUW (k + 1) *ᵥ δZ ((t : ℤ) - k))) -
        (A *ᵥ (coeffAt Φ.phiXV 0 *ᵥ y t +
          ∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiXV k *ᵥ yZ ((t : ℤ) - k)) +
        B *ᵥ (coeffAt Φ.phiUV 0 *ᵥ y t +
          ∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiUV k *ᵥ yZ ((t : ℤ) - k))) =
      -(A *ᵥ ((coeffAt Φ.phiXW 1 *ᵥ controllerDelta hT xK t +
          ∑ k ∈ Finset.Icc 1 (T - 1), coeffAt Φ.phiXW (k + 1) *ᵥ δZ ((t : ℤ) - k)) +
        (coeffAt Φ.phiXV 0 *ᵥ y t +
          ∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiXV k *ᵥ yZ ((t : ℤ) - k)))) -
      B *ᵥ ((coeffAt Φ.phiUW 1 *ᵥ controllerDelta hT xK t +
          ∑ k ∈ Finset.Icc 1 (T - 1), coeffAt Φ.phiUW (k + 1) *ᵥ δZ ((t : ℤ) - k)) +
        (coeffAt Φ.phiUV 0 *ᵥ y t +
          ∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiUV k *ᵥ yZ ((t : ℤ) - k))) := by
      simp only [Matrix.mulVec_add]; abel
    rw [hδ_next, hcomb, hA_zero, hB_eq, Matrix.mulVec_zero, neg_zero, zero_sub, Matrix.neg_mulVec]
  refine ⟨⟨hδ0, hδstep⟩, fun t ht ↦ ?_⟩
  have hδ_dyn : ∀ s, controllerDelta hT xK (s + 1) = A *ᵥ x s - x (s + 1) + w s := fun s ↦ by
    have hB : B *ᵥ u s = x (s + 1) - A *ᵥ x s - w s := by rw [hxstep s]; abel
    rw [hδstep s, Matrix.neg_mulVec, hB]; abel
  have hsum_win : ∀ {r : ℕ} (M : Fin (T + 1) → Matrix (Fin r) (Fin n) ℝ)
      (N : Fin (T + 1) → Matrix (Fin r) (Fin p) ℝ),
      (∑ k : Fin (T + 1), (M k *ᵥ w (t - k.val) + N k *ᵥ v (t - k.val))) =
        M 0 *ᵥ w t + N 0 *ᵥ v t +
          ∑ k ∈ Finset.Icc 1 T, (coeffAt M k *ᵥ w (t - k) + coeffAt N k *ᵥ v (t - k)) := by
    intro r M N
    rw [← sum_fin_T_eq (fun k ↦ coeffAt M k *ᵥ w (t - k) + coeffAt N k *ᵥ v (t - k))]
    have hsp := Fin.sum_univ_succ (fun k : Fin (T + 1) ↦
      M k *ᵥ w (t - k.val) + N k *ᵥ v (t - k.val))
    rw [hsp]; simp only [Fin.val_zero, tsub_zero, Fin.val_succ]; congr 1
    have hrev := Fintype.sum_equiv Fin.revPerm
      (fun k : Fin T ↦ M (Fin.succ k) *ᵥ w (t - (k.val + 1)) +
        N (Fin.succ k) *ᵥ v (t - (k.val + 1)))
      (fun k : Fin T ↦ coeffAt M (T - k.val) *ᵥ w (t - (T - k.val)) +
        coeffAt N (T - k.val) *ᵥ v (t - (T - k.val)))
      (fun k ↦ by
        have hk : T - k.rev.val = k.val + 1 := by simp [Fin.val_rev]; omega
        simp only [Fin.revPerm_apply]
        rw [hk, coeffAt_of_le _ (by omega), coeffAt_of_le _ (by omega)]; rfl)
    exact hrev
  have htel_x := sls_telescope_identity hT A C Φ.phiXW Φ.phiXV
    (fun k hk ↦ by have hk' := Finset.mem_Icc.mp hk; simpa [hk'.2] using (hrec k hk'.1 hk'.2).2.2.1)
    x (controllerDelta hT xK) w y v hy hδ_dyn ht
  have htel_u := sls_telescope_identity hT A C Φ.phiUW Φ.phiUV
    (fun k hk ↦ by have hk' := Finset.mem_Icc.mp hk; simpa [hk'.2] using (hrec k hk'.1 hk'.2).2.2.2)
    x (controllerDelta hT xK) w y v hy hδ_dyn ht
  have hLHS_x : (∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiXW k *ᵥ controllerDelta hT xK (t + 1 - k)) +
      (∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiXV k *ᵥ y (t - k)) = 0 := by
    have h0 : controllerDelta hT xK t =
        -(∑ k ∈ Finset.Icc 1 (T - 1), coeffAt Φ.phiXW (k + 1) *ᵥ δZ ((t : ℤ) - k)) -
        (∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiXV k *ᵥ yZ ((t : ℤ) - k)) := hdu.1 t
    have hδ_sh : (∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiXW k *ᵥ controllerDelta hT xK (t + 1 - k)) =
        controllerDelta hT xK t +
          ∑ k ∈ Finset.Icc 1 (T - 1), coeffAt Φ.phiXW (k + 1) *ᵥ δZ ((t : ℤ) - k) := by
      rw [sum_Icc_1_T_shift hT]; congr 1
      · simp [hxw1]
      · exact Finset.sum_congr rfl fun k hk ↦ by
          have hk' := Finset.mem_Icc.mp hk
          have ht1 : (0 : ℤ) ≤ (t : ℤ) - k := by omega
          have htn : t + 1 - (k + 1) = ((t : ℤ) - k).toNat := by omega
          simp only [δZ, ht1, ↓reduceIte, htn]
    have hy_sh : (∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiXV k *ᵥ y (t - k)) =
        ∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiXV k *ᵥ yZ ((t : ℤ) - k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk' := Finset.mem_Icc.mp hk
        have ht1 : (0 : ℤ) ≤ (t : ℤ) - k := by omega
        have htn : t - k = ((t : ℤ) - k).toNat := by omega
        simp only [yZ, ht1, ↓reduceIte, htn]
    rw [hδ_sh, hy_sh, h0]; abel
  have hLHS_u : (∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiUW k *ᵥ controllerDelta hT xK (t + 1 - k)) +
      (∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiUV k *ᵥ y (t - k)) + Φ.phiUV 0 *ᵥ y t = u t := by
    have hu0 : u t =
        (∑ k ∈ Finset.Icc 1 (T - 1), coeffAt Φ.phiUW (k + 1) *ᵥ δZ ((t : ℤ) - k)) +
        (Φ.phiUV 0 * C) *ᵥ controllerDelta hT xK t +
        (∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiUV k *ᵥ yZ ((t : ℤ) - k)) +
        Φ.phiUV 0 *ᵥ y t := hdu.2 t
    have hδ_sh : (∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiUW k *ᵥ controllerDelta hT xK (t + 1 - k)) =
        (Φ.phiUV 0 * C) *ᵥ controllerDelta hT xK t +
          ∑ k ∈ Finset.Icc 1 (T - 1), coeffAt Φ.phiUW (k + 1) *ᵥ δZ ((t : ℤ) - k) := by
      rw [sum_Icc_1_T_shift hT]; congr 1
      · simp [huw1]
      · exact Finset.sum_congr rfl fun k hk ↦ by
          have hk' := Finset.mem_Icc.mp hk
          have ht1 : (0 : ℤ) ≤ (t : ℤ) - k := by omega
          have htn : t + 1 - (k + 1) = ((t : ℤ) - k).toNat := by omega
          simp only [δZ, ht1, ↓reduceIte, htn]
    have hy_sh : (∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiUV k *ᵥ y (t - k)) =
        ∑ k ∈ Finset.Icc 1 T, coeffAt Φ.phiUV k *ᵥ yZ ((t : ℤ) - k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk' := Finset.mem_Icc.mp hk
        have ht1 : (0 : ℤ) ≤ (t : ℤ) - k := by omega
        have htn : t - k = ((t : ℤ) - k).toNat := by omega
        simp only [yZ, ht1, ↓reduceIte, htn]
    rw [hδ_sh, hy_sh, hu0]; abel
  refine ⟨?_, ?_⟩
  · rw [FIRSystemResponse.toXMatrix_mulVec_noiseWindowVec ht, hsum_win, hxw0, hxv0,
      Matrix.zero_mulVec, Matrix.zero_mulVec, zero_add, zero_add]
    rw [hLHS_x, hxw1, Matrix.one_mulVec] at htel_x
    have hxe : x t = ∑ k ∈ Finset.Icc 1 T,
        (coeffAt Φ.phiXW k *ᵥ w (t - k) + coeffAt Φ.phiXV k *ᵥ v (t - k)) := by
      rw [← add_zero (x t), htel_x]; abel
    exact hxe
  · rw [FIRSystemResponse.toUMatrix_mulVec_noiseWindowVec ht, hsum_win, huw0, Matrix.zero_mulVec,
      zero_add]
    rw [hLHS_u.symm, htel_u, hy t, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← huw1]
    abel

/-- Handover from an arbitrary external controller on `t < T` to `π(Φ)` with `x_K(T) = 0`
satisfies Eq. (10) for all `t ≥ 2 * T`. -/
theorem prop8_handover_eq_fir_of_two_mul_T {n m p T : ℕ} (hT : 1 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Φ : FIRSystemResponse n m p T) (hΦ : Φ.IsMatrixAchievable A B C)
    (w : ℕ → Fin n → ℝ) (v : ℕ → Fin p → ℝ)
    (x : ℕ → Fin n → ℝ) (y : ℕ → Fin p → ℝ)
    (xK : ℕ → CtrlState n p T → ℝ) (u : ℕ → Fin m → ℝ)
    (hxKT : xK T = 0)
    (hy : ∀ t ≥ T, y t = C *ᵥ x t + v t)
    (hxKstep : ∀ t ≥ T, xK (t + 1) = controllerAK hT Φ *ᵥ xK t + controllerBK hT Φ *ᵥ y t)
    (hu : ∀ t ≥ T, u t = controllerCK hT C Φ *ᵥ xK (t + 1))
    (hxstep : ∀ t ≥ T, x (t + 1) = A *ᵥ x t + B *ᵥ u t + w t) :
    ∀ t ≥ 2 * T, x t = Φ.toXMatrix *ᵥ noiseWindowVec w v T t ∧
      u t = Φ.toUMatrix *ᵥ noiseWindowVec w v T t := by
  intro t ht
  have hshift := (prop8_closedLoop_eq_fir hT A B C Φ hΦ (fun s ↦ w (T + s))
    (fun s ↦ v (T + s)) (fun s ↦ x (T + s)) (fun s ↦ y (T + s)) (fun s ↦ xK (T + s))
    (fun s ↦ u (T + s)) hxKT (fun s ↦ hy (T + s) (by omega))
    (fun s ↦ hxKstep (T + s) (by omega)) (fun s ↦ hu (T + s) (by omega))
    (fun s ↦ hxstep (T + s) (by omega))).2 (t - T) (by omega)
  have hwin : noiseWindowVec (fun s ↦ w (T + s)) (fun s ↦ v (T + s)) T (t - T) =
      noiseWindowVec w v T t := by
    ext q; rcases hq : (noiseWindowEquiv n p T).symm q with (⟨k, i⟩ | ⟨k, j⟩) <;>
      simp [noiseWindowVec_def, hq, show T + (t - T + k.val - T) = t + k.val - T by omega]
  simpa [show T + (t - T) = t by omega, hwin] using hshift

private def cexPhi : FIRSystemResponse 1 1 1 1 where
  phiXW := ![0, 1]
  phiXV := ![0, -1]
  phiUW := ![0, -1]
  phiUV := ![-1, 1]

private lemma cexPhi_achievable : cexPhi.IsMatrixAchievable 1 1 1 := by
  rw [prop9_matrixAchievable_iff_coeffAchievable, FIRSystemResponse.isCoeffAchievable_def]
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨?_, ?_, ?_⟩, fun k hk1 hkT ↦ ?_⟩
  · ext i j; simp [coeffAt_of_le, cexPhi]
  · ext i j; simp [coeffAt_of_le, cexPhi]
  · ext i j; simp [coeffAt_of_le, cexPhi]
  · obtain rfl : k = 1 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> simp [coeffAt_of_gt, cexPhi]

private def naiveTraj (w v : ℕ → Fin 1 → ℝ) : ℕ → (Fin 1 → ℝ) × (CtrlState 1 1 1 → ℝ)
  | 0 => (0, 0)
  | t + 1 =>
    let p := naiveTraj w v t
    (1 *ᵥ p.1 + 1 *ᵥ (controllerCK (le_refl 1) 1 cexPhi *ᵥ p.2) + w t,
      controllerAK (le_refl 1) cexPhi *ᵥ p.2 +
        controllerBK (le_refl 1) cexPhi *ᵥ (1 *ᵥ p.1 + v t))

private def handoverTraj : ℕ → (Fin 1 → ℝ) × (CtrlState 1 1 1 → ℝ)
  | 0 => (1, 0)
  | 1 => (1, 0)
  | t + 2 =>
    let p := handoverTraj (t + 1)
    let xKnext := controllerAK (le_refl 1) cexPhi *ᵥ p.2 +
      controllerBK (le_refl 1) cexPhi *ᵥ (1 *ᵥ p.1)
    (1 *ᵥ p.1 + 1 *ᵥ (controllerCK (le_refl 1) 1 cexPhi *ᵥ xKnext), xKnext)

/-- Counterexample showing the naive output law `u_t = C_K *ᵥ x_K(t)` from Proposition 8 fails
Eq. (10) at `t = T` even for an achievable `n = m = p = 1, T = 1` system. -/
theorem exists_counterexample_prop8_naive_output :
    ∃ (A B C : Matrix (Fin 1) (Fin 1) ℝ) (Φ : FIRSystemResponse 1 1 1 1),
      Φ.IsMatrixAchievable A B C ∧
      ∃ (w v : ℕ → Fin 1 → ℝ) (x y : ℕ → Fin 1 → ℝ)
        (xK : ℕ → CtrlState 1 1 1 → ℝ) (u : ℕ → Fin 1 → ℝ),
        x 0 = 0 ∧ xK 0 = 0 ∧
        (∀ t, y t = C *ᵥ x t + v t) ∧
        (∀ t, xK (t + 1) = controllerAK (le_refl 1) Φ *ᵥ xK t +
          controllerBK (le_refl 1) Φ *ᵥ y t) ∧
        (∀ t, u t = controllerCK (le_refl 1) C Φ *ᵥ xK t) ∧
        (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t + w t) ∧
        u 1 ≠ Φ.toUMatrix *ᵥ noiseWindowVec w v 1 1 := by
  let w : ℕ → Fin 1 → ℝ := 0
  let v : ℕ → Fin 1 → ℝ := fun t _ ↦ if t = 1 then 1 else 0
  let x : ℕ → Fin 1 → ℝ := fun t ↦ (naiveTraj w v t).1
  let xK : ℕ → CtrlState 1 1 1 → ℝ := fun t ↦ (naiveTraj w v t).2
  let y : ℕ → Fin 1 → ℝ := fun t ↦ 1 *ᵥ x t + v t
  let u : ℕ → Fin 1 → ℝ := fun t ↦ controllerCK (le_refl 1) 1 cexPhi *ᵥ xK t
  refine ⟨1, 1, 1, cexPhi, cexPhi_achievable, w, v, x, y, xK, u, rfl, rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun t ↦ by simp [x, u, xK, naiveTraj], fun heq ↦ ?_⟩
  have hv0 : v 0 = 0 := by ext i; simp [v]
  have hx1 : xK 1 = 0 := by simp [xK, naiveTraj, hv0]
  have hu1 : u 1 0 = 0 := by simp [u, hx1, Matrix.mulVec_zero]
  have hrhs : (cexPhi.toUMatrix *ᵥ noiseWindowVec w v 1 1) 0 = -1 := by
    rw [FIRSystemResponse.toUMatrix_mulVec_noiseWindowVec (le_refl 1)]
    simp [Fin.sum_univ_two, cexPhi, w, v, Matrix.mulVec, dotProduct]
  have := congrFun heq 0; linarith

/-- Counterexample showing an externally initialized controller (`u_0 = 0, x_0 = 1`) handing over
to `π(Φ)` at `t = T` with `x_K(T) = 0` violates Assumption 3 (Eq. (10)) at `t = T = 1`. -/
theorem exists_counterexample_assump3_handover :
    ∃ (A B C : Matrix (Fin 1) (Fin 1) ℝ) (Φ : FIRSystemResponse 1 1 1 1),
      Φ.IsMatrixAchievable A B C ∧
      ∃ (w v : ℕ → Fin 1 → ℝ) (x y : ℕ → Fin 1 → ℝ)
        (xK : ℕ → CtrlState 1 1 1 → ℝ) (u : ℕ → Fin 1 → ℝ),
        x 0 = 1 ∧ u 0 = 0 ∧ w = 0 ∧ v = 0 ∧ xK 1 = 0 ∧
        (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t + w t) ∧
        (∀ t ≥ 1, y t = C *ᵥ x t + v t) ∧
        (∀ t ≥ 1, xK (t + 1) = controllerAK (le_refl 1) Φ *ᵥ xK t +
          controllerBK (le_refl 1) Φ *ᵥ y t) ∧
        (∀ t ≥ 1, u t = controllerCK (le_refl 1) C Φ *ᵥ xK (t + 1)) ∧
        x 1 ≠ Φ.toXMatrix *ᵥ noiseWindowVec w v 1 1 ∧
        u 1 ≠ Φ.toUMatrix *ᵥ noiseWindowVec w v 1 1 := by
  let x : ℕ → Fin 1 → ℝ := fun t ↦ (handoverTraj t).1
  let xK : ℕ → CtrlState 1 1 1 → ℝ := fun t ↦ (handoverTraj t).2
  let y : ℕ → Fin 1 → ℝ := fun t ↦ 1 *ᵥ x t
  let u : ℕ → Fin 1 → ℝ := fun
    | 0 => 0
    | t + 1 => controllerCK (le_refl 1) 1 cexPhi *ᵥ xK (t + 2)
  refine ⟨1, 1, 1, cexPhi, cexPhi_achievable, 0, 0, x, y, xK, u, rfl, rfl, rfl, rfl,
    by simp [xK, handoverTraj],
    fun t ↦ by
      cases t with
      | zero => simp [x, u, handoverTraj]
      | succ t => simp [x, xK, u, handoverTraj],
    fun _ _ ↦ by simp [y],
    fun t ht ↦ by rcases Nat.exists_eq_add_of_le' ht with ⟨k, rfl⟩; simp [xK, y, x, handoverTraj],
    fun t ht ↦ by rcases Nat.exists_eq_add_of_le' ht with ⟨k, rfl⟩; simp [u],
    fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hx1 : x 1 0 = 1 := by simp [x, handoverTraj]
    have hrhs : (cexPhi.toXMatrix *ᵥ noiseWindowVec 0 0 1 1) 0 = 0 := by
      rw [FIRSystemResponse.toXMatrix_mulVec_noiseWindowVec (le_refl 1)]; simp
    have := congrFun heq 0; linarith
  · have hu1 : u 1 0 = -1 := by
      have hB0 : (fun j ↦ (controllerBK (le_refl 1) cexPhi *ᵥ (1 : Fin 1 → ℝ))
          (Sum.inl (⟨1 - 1, by omega⟩, j))) = 0 := by rw [controllerBK_mulVec_inl]; simp [cexPhi]
      have hB1 : (fun j ↦ (controllerBK (le_refl 1) cexPhi *ᵥ (1 : Fin 1 → ℝ))
          (Sum.inr (Fin.castSucc 0, j))) = 0 := by rw [controllerBK_mulVec_inr]; simp
      have hB2 : (fun j ↦ (controllerBK (le_refl 1) cexPhi *ᵥ (1 : Fin 1 → ℝ))
          (Sum.inr (Fin.last 1, j))) = (1 : Fin 1 → ℝ) := by
        rw [controllerBK_mulVec_inr]; simp
      simp only [u, xK, handoverTraj, Matrix.mulVec_zero, Matrix.one_mulVec, zero_add,
        controllerCK_mulVec_eq, Fin.sum_univ_one]
      rw [hB0, hB1, hB2]
      simp [cexPhi, Matrix.mulVec, dotProduct]
    have hrhs : (cexPhi.toUMatrix *ᵥ noiseWindowVec 0 0 1 1) 0 = 0 := by
      rw [FIRSystemResponse.toUMatrix_mulVec_noiseWindowVec (le_refl 1)]; simp
    have := congrFun heq 0; linarith

end ControllerImplementation

section StationaryCost

/-- **Stationary infinite-horizon cost (`eq:quad_expectation_risk_def`, Assumption 1)**: if
`ξ_win t` has constant law `Q₀` for all `t ≥ T` with finite second moments, then `Q₀` is a
probability measure, `ξ ↦ ξᵀ (Φᵀ D Φ) ξ` is `Q₀`-integrable, and the Cesàro average expected
quadratic stage cost converges to `∫ ξ, ξᵀ (Φᵀ D Φ) ξ ∂Q₀`. -/
theorem stationary_cesaro_cost_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n m d T : ℕ}
    (Q₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (ξ_win : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hmeas : ∀ t ≥ T, AEMeasurable (ξ_win t) P)
    (hstat : ∀ t ≥ T, Measure.map (ξ_win t) P = Q₀)
    (hL2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ 2) Q₀)
    (Φ : Matrix (Fin (n + m)) (Fin d) ℝ)
    (D : Matrix (Fin (n + m)) (Fin (n + m)) ℝ) :
    IsProbabilityMeasure Q₀ ∧
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ.ofLp ⬝ᵥ (Φᵀ * D * Φ) *ᵥ ξ.ofLp) Q₀ ∧
      Filter.Tendsto
        (fun T' : ℕ ↦ ((T' - T : ℝ))⁻¹ *
          ∑ t ∈ Finset.Icc T T',
            ∫ ω, ((Φ *ᵥ (ξ_win t ω).ofLp) ⬝ᵥ D *ᵥ (Φ *ᵥ (ξ_win t ω).ofLp)) ∂P)
        Filter.atTop
        (𝓝 (∫ ξ, ξ.ofLp ⬝ᵥ (Φᵀ * D * Φ) *ᵥ ξ.ofLp ∂Q₀)) := by
  have hQ₀ : IsProbabilityMeasure Q₀ := by
    rw [← hstat T le_rfl]
    exact ⟨by rw [Measure.map_apply_of_aemeasurable (hmeas T le_rfl) MeasurableSet.univ]; simp⟩
  let M : Matrix (Fin d) (Fin d) ℝ := Φᵀ * D * Φ
  have hInt : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ.ofLp ⬝ᵥ M *ᵥ ξ.ofLp) Q₀ :=
    (hL2.const_mul (∑ i, ∑ j, |M i j|)).mono' (measurable_quadForm M).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ by
        simpa [Real.norm_eq_abs] using quadForm_abs_le_opNorm_norm_sq M ξ)
  refine ⟨hQ₀, hInt, ?_⟩
  let c : ℝ := ∫ ξ, ξ.ofLp ⬝ᵥ M *ᵥ ξ.ofLp ∂Q₀
  have hterm : ∀ t ≥ T,
      (∫ ω, ((Φ *ᵥ (ξ_win t ω).ofLp) ⬝ᵥ D *ᵥ (Φ *ᵥ (ξ_win t ω).ofLp)) ∂P) = c := fun t ht ↦ by
    have heq : ∀ ω, (Φ *ᵥ (ξ_win t ω).ofLp) ⬝ᵥ D *ᵥ (Φ *ᵥ (ξ_win t ω).ofLp) =
        (ξ_win t ω).ofLp ⬝ᵥ M *ᵥ (ξ_win t ω).ofLp := fun ω ↦ by
      simp only [M, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    simp_rw [heq]
    dsimp only [c]
    rw [← hstat t ht, MeasureTheory.integral_map (hmeas t ht)
      (measurable_quadForm M).aestronglyMeasurable]
  have hev : (fun T' : ℕ ↦ (1 + ((T' : ℝ) - T)⁻¹) * c) =ᶠ[Filter.atTop]
      (fun T' : ℕ ↦ ((T' - T : ℝ))⁻¹ * ∑ t ∈ Finset.Icc T T',
        ∫ ω, ((Φ *ᵥ (ξ_win t ω).ofLp) ⬝ᵥ D *ᵥ (Φ *ᵥ (ξ_win t ω).ofLp)) ∂P) := by
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨T + 1, fun T' hT' ↦ ?_⟩
    have hsum : (∑ t ∈ Finset.Icc T T',
        ∫ ω, ((Φ *ᵥ (ξ_win t ω).ofLp) ⬝ᵥ D *ᵥ (Φ *ᵥ (ξ_win t ω).ofLp)) ∂P) =
        (((T' : ℝ) - T) + 1) * c := by
      calc
        (∑ t ∈ Finset.Icc T T',
            ∫ ω, ((Φ *ᵥ (ξ_win t ω).ofLp) ⬝ᵥ D *ᵥ (Φ *ᵥ (ξ_win t ω).ofLp)) ∂P)
          = ∑ _t ∈ Finset.Icc T T', c := Finset.sum_congr rfl fun t ht ↦
              hterm t (Finset.mem_Icc.mp ht).1
        _ = ((T' + 1 - T : ℕ) : ℝ) * c := by simp [Nat.card_Icc]
        _ = (((T' : ℝ) - T) + 1) * c := by
              rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
    have hne : (T' : ℝ) - T ≠ 0 := by
      have hlt : (T : ℝ) < T' := Nat.cast_lt.mpr (by omega); linarith
    rw [hsum]; field_simp [hne]
  refine Filter.Tendsto.congr' hev ?_
  have hinv : Filter.Tendsto (fun T' : ℕ ↦ ((T' : ℝ) - T)⁻¹) Filter.atTop (𝓝 0) :=
    Filter.Tendsto.inv_tendsto_atTop
      ((tendsto_natCast_atTop_atTop).atTop_add (tendsto_const_nhds (x := -(T : ℝ))))
  simpa [c, M] using (tendsto_const_nhds (x := (1 : ℝ)).add hinv).mul_const c

end StationaryCost

end Papers.arxiv_2312_07324
