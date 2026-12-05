module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minki Hhan, Takashi Yamakawa, Aaram Yun,
   "Quantum Complexity for Discrete Logarithms and Related Problems", arXiv:2307.03065,
   https://arxiv.org/abs/2307.03065, DOI: https://doi.org/10.1007/978-3-031-68391-6_1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.Measurement.Readout
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2307_03065.GGM

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantum Generic Group Model (QGGM) and Parallel-Query QGGM

This module formalizes the Quantum Generic Group Model (QGGM), Parallel-Query QGGM, and
Remarks 1–2 from Section 1.1 (`subsec: GGM`, `main.tex:383-461`) of Minki Hhan, Takashi Yamakawa,
and Aaram Yun, "Quantum Complexity for Discrete Logarithms and Related Problems"
(`arXiv:2307.03065`):

- Single-query QGGM state space `QGGMSpace W s N`, group operation unitary `qggmGroupOpUnitary`
  (Eq. (1), `main.tex:396-400`), and equality query unitary `qggmEqUnitary` (`main.tex:401-406`).
- Parallel-query QGGM of query width `K` (`main.tex:430-452`): admissibility predicate
  `ParallelQueryAdmissible`, proof that admissible parallel group operations pairwise commute and
  are order-independent, parallel group operation unitary `parallelGroupOpUnitary`, parallel
  equality unitary `parallelEqUnitary`, local algorithm unitaries `liftLocalUnitary`, group
  operation depth `ParallelQGGMAlg.groupOpDepth`, Born-rule readout via `Cslib.Quantum.measureOut`,
  and QGGM advantages for DL, CDH, DDH, and `m`-MDL.
- Remark 1 (`main.tex:455-457`): splitting mixed parallel group-operation and equality queries.
- Remark 2 (`main.tex:458-460`): exact unitary equivalence between `K = 1` parallel QGGM and
  single-query QGGM, and simulation between measured QGGM and classical GGM.
-/

public section

namespace Papers.arxiv_2307_03065

open Cslib.Quantum

/-! ### Permutation Unitaries and Local Register Unitaries -/

/-- Lift any permutation `σ : Equiv.Perm ι` of a finite basis `ι` to a unitary operator
(`LinearIsometryEquiv`) on `EuclideanSpace ℂ ι` sending `ket x` to `ket (σ x)`. -/
noncomputable def permLinearIsometryEquiv {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toFun ψ := WithLp.toLp 2 (fun z ↦ ψ.ofLp (σ.symm z))
  map_add' _ _ := by ext z; rfl
  map_smul' _ _ := by ext z; rfl
  invFun ψ := WithLp.toLp 2 (fun z ↦ ψ.ofLp (σ z))
  left_inv ψ := by ext z; simp
  right_inv ψ := by ext z; simp
  norm_map' ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv σ.symm _ _ fun z ↦ rfl

/-- Action of `permLinearIsometryEquiv σ` on computational basis states `ket x`. -/
theorem permLinearIsometryEquiv_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (x : ι) :
    permLinearIsometryEquiv σ (ket x) = ket (σ x) := by
  ext z
  change (ket x).ofLp (σ.symm z) = (ket (σ x)).ofLp z
  simp only [ket_apply, Equiv.symm_apply_eq]

/-- Composition of permutation unitaries corresponds to permutation composition. -/
theorem permLinearIsometryEquiv_trans {ι : Type*} [Fintype ι]
    (σ τ : Equiv.Perm ι) (ψ : EuclideanSpace ℂ ι) :
    permLinearIsometryEquiv (σ.trans τ) ψ =
      permLinearIsometryEquiv τ (permLinearIsometryEquiv σ ψ) := by
  ext z
  rfl

/-- Lift an equivalence `e : ι ≃ κ` of finite bases to a `LinearIsometryEquiv` between
`EuclideanSpace ℂ ι` and `EuclideanSpace ℂ κ` sending `ket x` to `ket (e x)`. -/
noncomputable def equivLinearIsometryEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ where
  toFun ψ := WithLp.toLp 2 (fun z ↦ ψ.ofLp (e.symm z))
  map_add' _ _ := by ext z; rfl
  map_smul' _ _ := by ext z; rfl
  invFun ψ := WithLp.toLp 2 (fun z ↦ ψ.ofLp (e z))
  left_inv ψ := by ext z; simp
  right_inv ψ := by ext z; simp
  norm_map' ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv e.symm _ _ fun z ↦ rfl

/-- Action of `equivLinearIsometryEquiv e` on computational basis states `ket x`. -/
theorem equivLinearIsometryEquiv_ket {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (x : ι) :
    equivLinearIsometryEquiv e (ket x) = ket (e x) := by
  ext z
  change (ket x).ofLp (e.symm z) = (ket (e x)).ofLp z
  simp only [ket_apply, Equiv.symm_apply_eq]

/-- Extract the `(W × Q)`-register slice of a state on `(W × Q) × T` at table basis state `t`. -/
private def tableSlice {WQ T : Type*} (Ψ : EuclideanSpace ℂ (WQ × T)) (t : T) :
    EuclideanSpace ℂ WQ :=
  WithLp.toLp 2 (fun p ↦ Ψ.ofLp (p, t))

/-- Lift an arbitrary unitary `U` on the algorithm's `(W × Q)` registers to `U ⊗ I_T` acting
on `(W × Q) × T` without touching the table register `T` (`main.tex:392`). -/
noncomputable def liftLocalUnitary {WQ T : Type*} [Fintype WQ] [Fintype T]
    (U : EuclideanSpace ℂ WQ ≃ₗᵢ[ℂ] EuclideanSpace ℂ WQ) :
    EuclideanSpace ℂ (WQ × T) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (WQ × T) where
  toFun Ψ := WithLp.toLp 2 (fun p ↦ (U (tableSlice Ψ p.2)).ofLp p.1)
  map_add' Ψ Φ := by
    ext ⟨w, t⟩
    have hslice : tableSlice (Ψ + Φ) t = tableSlice Ψ t + tableSlice Φ t := by
      ext p; rfl
    change (U (tableSlice (Ψ + Φ) t)).ofLp w =
      (U (tableSlice Ψ t)).ofLp w + (U (tableSlice Φ t)).ofLp w
    rw [hslice, map_add]
    rfl
  map_smul' c Ψ := by
    ext ⟨w, t⟩
    have hslice : tableSlice (c • Ψ) t = c • tableSlice Ψ t := by
      ext p; rfl
    change (U (tableSlice (c • Ψ) t)).ofLp w = c * (U (tableSlice Ψ t)).ofLp w
    rw [hslice, map_smul]
    rfl
  invFun Ψ := WithLp.toLp 2 (fun p ↦ (U.symm (tableSlice Ψ p.2)).ofLp p.1)
  left_inv Ψ := by
    ext ⟨w, t⟩
    have hslice : tableSlice (WithLp.toLp 2 fun p : WQ × T ↦
        (U (tableSlice Ψ p.2)).ofLp p.1) t = U (tableSlice Ψ t) := by
      ext p; rfl
    change (U.symm (tableSlice _ t)).ofLp w = Ψ.ofLp (w, t)
    rw [hslice, LinearIsometryEquiv.symm_apply_apply]
    rfl
  right_inv Ψ := by
    ext ⟨w, t⟩
    have hslice : tableSlice (WithLp.toLp 2 fun p : WQ × T ↦
        (U.symm (tableSlice Ψ p.2)).ofLp p.1) t = U.symm (tableSlice Ψ t) := by
      ext p; rfl
    change (U (tableSlice _ t)).ofLp w = Ψ.ofLp (w, t)
    rw [hslice, LinearIsometryEquiv.apply_symm_apply]
    rfl
  norm_map' Ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hU : ‖U (tableSlice Ψ t)‖ ^ 2 = ‖tableSlice Ψ t‖ ^ 2 := by
      rw [U.norm_map]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hU
    exact hU

/-- Action of `liftLocalUnitary U` on a product state `prodState φ (ket t)`. -/
theorem liftLocalUnitary_prodState_ket {WQ T : Type*} [Fintype WQ] [Fintype T] [DecidableEq T]
    (U : EuclideanSpace ℂ WQ ≃ₗᵢ[ℂ] EuclideanSpace ℂ WQ) (φ : EuclideanSpace ℂ WQ) (t : T) :
    liftLocalUnitary U (prodState φ (ket t)) = prodState (U φ) (ket t) := by
  ext ⟨w, t'⟩
  change (U (tableSlice (prodState φ (ket t)) t')).ofLp w =
    (prodState (U φ) (ket t)).ofLp (w, t')
  rw [prodState_apply, ket_apply]
  by_cases h : t' = t
  · subst h
    have hslice : tableSlice (prodState φ (ket t')) t' = φ := by
      ext p
      change (prodState φ (ket t')).ofLp (p, t') = φ.ofLp p
      rw [prodState_apply, ket_apply]
      simp
    rw [hslice]
    simp
  · have hslice : tableSlice (prodState φ (ket t)) t' = 0 := by
      ext p
      change (prodState φ (ket t)).ofLp (p, t') = 0
      rw [prodState_apply, ket_apply]
      simp [h]
    rw [hslice, map_zero]
    simp [h]

/-! ### Quantum Generic Group Model (QGGM, `main.tex:383-411`) -/

/-- Basis state of the QGGM table register `T` storing `s` elements of `ZMod N` (`main.tex:388`). -/
abbrev QGGMTableState (s N : ℕ) : Type := Fin s → ZMod N

/-- Basis state of a single QGGM query register `Q` storing `(b, i, j) ∈ {0, 1} × [s]^2`
(`main.tex:397`). -/
abbrev QGGMQueryState (s : ℕ) : Type := Bool × Fin s × Fin s

/-- Hilbert space of a single-query QGGM algorithm with working register `W`, query register `Q`,
and table register `T` of size `s` over `ZMod N` (`main.tex:386-389`). -/
abbrev QGGMSpace (W : Type*) (s N : ℕ) : Type _ :=
  EuclideanSpace ℂ ((W × QGGMQueryState s) × QGGMTableState s N)

/-- Initial table register basis state `|y_1, ..., y_m, 0, ..., 0⟩_T` (`main.tex:389-391`). -/
def qggmInitTable {s N m : ℕ} (y : Fin m → ZMod N) : QGGMTableState s N :=
  fun i ↦ if h : i.1 < m then y ⟨i.1, h⟩ else 0

/-- Pointwise evaluation of `qggmInitTable`. -/
theorem qggmInitTable_apply {s N m : ℕ} (y : Fin m → ZMod N) (i : Fin s) :
    qggmInitTable y i = if h : i.1 < m then y ⟨i.1, h⟩ else 0 := by rfl

/-- Table update of a single QGGM group operation query `(b, i, j)`: if `i ≠ j`, replaces
`x_i` by `x_i + (-1)^b x_j` while leaving all other entries unchanged; if `i = j`, does nothing
(Eq. (1), `main.tex:396-400`). -/
def qggmGroupOpTableStep {s N : ℕ} (q : QGGMQueryState s) (x : QGGMTableState s N) :
    QGGMTableState s N :=
  let (b, i, j) := q
  if i ≠ j then Function.update x i (if b then x i - x j else x i + x j) else x

/-- Evaluation of `qggmGroupOpTableStep (b, i, j) x` at target slot `i` when `i ≠ j`. -/
theorem qggmGroupOpTableStep_apply_same {s N : ℕ} (b : Bool) {i j : Fin s} (hij : i ≠ j)
    (x : QGGMTableState s N) :
    qggmGroupOpTableStep (b, i, j) x i = if b then x i - x j else x i + x j := by
  unfold qggmGroupOpTableStep
  simp [hij]

/-- Evaluation of `qggmGroupOpTableStep (b, i, j) x` at any slot `r ≠ i`. -/
theorem qggmGroupOpTableStep_apply_ne {s N : ℕ} (b : Bool) {i j r : Fin s} (hr : r ≠ i)
    (x : QGGMTableState s N) :
    qggmGroupOpTableStep (b, i, j) x r = x r := by
  unfold qggmGroupOpTableStep
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Function.update_of_ne hr]

/-- Flipping the sign bit `b` inverts `qggmGroupOpTableStep`. -/
theorem qggmGroupOpTableStep_inv {s N : ℕ} (b : Bool) (i j : Fin s) (x : QGGMTableState s N) :
    qggmGroupOpTableStep (!b, i, j) (qggmGroupOpTableStep (b, i, j) x) = x := by
  unfold qggmGroupOpTableStep
  by_cases h : i = j
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]
    ext r
    by_cases hr : r = i
    · subst hr
      have hji : j ≠ r := Ne.symm h
      cases b <;> simp [Function.update_self, Function.update_of_ne hji]
    · simp [Function.update_of_ne hr]

/-- Basis permutation of the QGGM group operation oracle `O_{Q, T}` (Eq. (1),
`main.tex:396-400`). -/
def qggmGroupOpPerm (W : Type*) (s N : ℕ) :
    Equiv.Perm ((W × QGGMQueryState s) × QGGMTableState s N) where
  toFun p := (p.1, qggmGroupOpTableStep p.1.2 p.2)
  invFun p := (p.1, qggmGroupOpTableStep (!p.1.2.1, p.1.2.2.1, p.1.2.2.2) p.2)
  left_inv p := by
    rcases p with ⟨⟨w, b, i, j⟩, x⟩
    simp [qggmGroupOpTableStep_inv]
  right_inv p := by
    rcases p with ⟨⟨w, b, i, j⟩, x⟩
    have h := qggmGroupOpTableStep_inv (!b) i j x
    simpa using congrArg (Prod.mk (w, b, i, j)) h

/-- Unitary group operation oracle `O_{Q, T}` in the QGGM (Eq. (1), `main.tex:394-400`). -/
noncomputable def qggmGroupOpUnitary (W : Type*) [Fintype W] (s N : ℕ) [NeZero N] :
    QGGMSpace W s N ≃ₗᵢ[ℂ] QGGMSpace W s N :=
  permLinearIsometryEquiv (qggmGroupOpPerm W s N)

/-- Exact computational-basis action of `qggmGroupOpUnitary` (Eq. (1), `main.tex:396-400`). -/
theorem qggmGroupOpUnitary_ket {W : Type*} [Fintype W] [DecidableEq W] {s N : ℕ} [NeZero N]
    (w : W) (b : Bool) (i j : Fin s) (x : QGGMTableState s N) :
    qggmGroupOpUnitary W s N (ket ((w, (b, i, j)), x)) =
      ket ((w, (b, i, j)), qggmGroupOpTableStep (b, i, j) x) :=
  permLinearIsometryEquiv_ket (qggmGroupOpPerm W s N) ((w, (b, i, j)), x)

/-- Basis permutation of the QGGM equality oracle (`main.tex:401-405`). -/
def qggmEqPerm (W : Type*) (s N : ℕ) :
    Equiv.Perm ((W × QGGMQueryState s) × QGGMTableState s N) where
  toFun p :=
    let ((w, (b, i, j)), x) := p
    ((w, (xor b (decide (x i = x j)), i, j)), x)
  invFun p :=
    let ((w, (b, i, j)), x) := p
    ((w, (xor b (decide (x i = x j)), i, j)), x)
  left_inv p := by
    rcases p with ⟨⟨w, b, i, j⟩, x⟩
    dsimp only
    cases b <;> cases decide (x i = x j) <;> rfl
  right_inv p := by
    rcases p with ⟨⟨w, b, i, j⟩, x⟩
    dsimp only
    cases b <;> cases decide (x i = x j) <;> rfl

/-- Unitary equality query oracle in the QGGM (`main.tex:401-405`). -/
noncomputable def qggmEqUnitary (W : Type*) [Fintype W] (s N : ℕ) [NeZero N] :
    QGGMSpace W s N ≃ₗᵢ[ℂ] QGGMSpace W s N :=
  permLinearIsometryEquiv (qggmEqPerm W s N)

/-- Exact computational-basis action of `qggmEqUnitary` (`main.tex:402-405`). -/
theorem qggmEqUnitary_ket {W : Type*} [Fintype W] [DecidableEq W] {s N : ℕ} [NeZero N]
    (w : W) (b : Bool) (i j : Fin s) (x : QGGMTableState s N) :
    qggmEqUnitary W s N (ket ((w, (b, i, j)), x)) =
      ket ((w, (xor b (decide (x i = x j)), i, j)), x) :=
  permLinearIsometryEquiv_ket (qggmEqPerm W s N) ((w, (b, i, j)), x)

/-- The QGGM equality oracle is self-inverse (`U (U ψ) = ψ`). -/
theorem qggmEqUnitary_self_inv {W : Type*} [Fintype W] {s N : ℕ} [NeZero N]
    (ψ : QGGMSpace W s N) :
    qggmEqUnitary W s N (qggmEqUnitary W s N ψ) = ψ := by
  unfold qggmEqUnitary
  rw [← permLinearIsometryEquiv_trans]
  have h : (qggmEqPerm W s N).trans (qggmEqPerm W s N) = Equiv.refl _ := by
    refine Equiv.ext fun ⟨⟨w, b, i, j⟩, x⟩ ↦ ?_
    dsimp only [Equiv.trans_apply, Equiv.refl_apply, qggmEqPerm, Equiv.coe_fn_mk]
    cases b <;> cases decide (x i = x j) <;> rfl
  rw [h]
  ext z
  rfl

/-! ### Parallel-Query Generic Algorithms in QGGM (`main.tex:430-452`) -/

/-- Basis state of `K` parallel query registers `Q_1, ..., Q_K` (`main.tex:432`). -/
abbrev ParallelQueryState (K s : ℕ) : Type := Fin K → QGGMQueryState s

/-- Hilbert space of a parallel-query QGGM algorithm of query width `K` (`main.tex:431-438`). -/
abbrev ParallelQGGMSpace (W : Type*) (K s N : ℕ) : Type _ :=
  EuclideanSpace ℂ ((W × ParallelQueryState K s) × QGGMTableState s N)

/-- Admissibility condition for a parallel group operation query (`main.tex:442-444`):
for every `k ∈ [K]`, the target register `i_k` is distinct from every other target register
`i_{k'}` (`k' ≠ k`) and from every control register `j_{k'}` (`k' ∈ [K]`). -/
def ParallelQueryAdmissible {K s : ℕ} (qs : ParallelQueryState K s) : Prop :=
  ∀ k : Fin K,
    (∀ k' : Fin K, k' ≠ k → (qs k).2.1 ≠ (qs k').2.1) ∧
    (∀ k' : Fin K, (qs k).2.1 ≠ (qs k').2.2)

/-- Characterization of `ParallelQueryAdmissible`. -/
theorem parallelQueryAdmissible_iff {K s : ℕ} (qs : ParallelQueryState K s) :
    ParallelQueryAdmissible qs ↔
      ∀ k : Fin K,
        (∀ k' : Fin K, k' ≠ k → (qs k).2.1 ≠ (qs k').2.1) ∧
        (∀ k' : Fin K, (qs k).2.1 ≠ (qs k').2.2) := by
  rfl

instance {K s : ℕ} (qs : ParallelQueryState K s) : Decidable (ParallelQueryAdmissible qs) :=
  decidable_of_iff _ (parallelQueryAdmissible_iff qs).symm

/-- Any two non-conflicting single-query table updates commute. -/
theorem qggmGroupOpTableStep_comm {s N : ℕ} (q₁ q₂ : QGGMQueryState s)
    (h12 : q₁.2.1 ≠ q₂.2.1) (h1c : q₁.2.1 ≠ q₂.2.2) (h2c : q₂.2.1 ≠ q₁.2.2)
    (x : QGGMTableState s N) :
    qggmGroupOpTableStep q₁ (qggmGroupOpTableStep q₂ x) =
      qggmGroupOpTableStep q₂ (qggmGroupOpTableStep q₁ x) := by
  rcases q₁ with ⟨b₁, i₁, j₁⟩
  rcases q₂ with ⟨b₂, i₂, j₂⟩
  dsimp only at h12 h1c h2c
  unfold qggmGroupOpTableStep
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂
  · simp [h1]
  · simp [h1]
  · simp [h2]
  · simp only [ne_eq, h1, h2, not_false_eq_true, ↓reduceIte]
    ext r
    by_cases hr1 : r = i₁
    · subst hr1
      have hr2 : r ≠ i₂ := h12
      have hj1 : j₁ ≠ i₂ := Ne.symm h2c
      cases b₁ <;> simp [Function.update_self, Function.update_of_ne hr2,
        Function.update_of_ne hj1]
    · by_cases hr2 : r = i₂
      · subst hr2
        have hj2 : j₂ ≠ i₁ := Ne.symm h1c
        cases b₂ <;> simp [Function.update_self, Function.update_of_ne hr1,
          Function.update_of_ne hj2]
      · simp [Function.update_of_ne hr1, Function.update_of_ne hr2]

/-- Sequential composition of the `K` single-query group operations along an ordered list `l`. -/
def foldGroupOps {K s N : ℕ} (qs : ParallelQueryState K s) (l : List (Fin K))
    (x : QGGMTableState s N) : QGGMTableState s N :=
  l.foldl (fun acc k ↦ qggmGroupOpTableStep (qs k) acc) x

/-- Folding an empty list of parallel group operations is the identity. -/
@[simp]
theorem foldGroupOps_nil {K s N : ℕ} (qs : ParallelQueryState K s)
    (x : QGGMTableState s N) :
    foldGroupOps qs [] x = x := by rfl

/-- Folding a cons list applies the head single-query group operation first. -/
@[simp]
theorem foldGroupOps_cons {K s N : ℕ} (qs : ParallelQueryState K s)
    (a : Fin K) (t : List (Fin K)) (x : QGGMTableState s N) :
    foldGroupOps qs (a :: t) x = foldGroupOps qs t (qggmGroupOpTableStep (qs a) x) := by rfl

private theorem foldGroupOps_append {K s N : ℕ} (qs : ParallelQueryState K s)
    (l₁ l₂ : List (Fin K)) (x : QGGMTableState s N) :
    foldGroupOps qs (l₁ ++ l₂) x = foldGroupOps qs l₂ (foldGroupOps qs l₁ x) :=
  List.foldl_append

private theorem foldGroupOps_perm {K s N : ℕ} {qs : ParallelQueryState K s}
    (hadm : ParallelQueryAdmissible qs) {l₁ l₂ : List (Fin K)} (hperm : l₁.Perm l₂)
    (hnd : l₁.Nodup) :
    ∀ x : QGGMTableState s N, foldGroupOps qs l₁ x = foldGroupOps qs l₂ x := by
  induction hperm with
  | nil => intro x; rfl
  | cons a _ ih =>
    intro x
    have hnd' : _ := (List.nodup_cons.mp hnd).2
    simpa [foldGroupOps_cons] using ih hnd' (qggmGroupOpTableStep (qs a) x)
  | swap a b l =>
    intro x
    have hab : a ≠ b := by
      have h1 := (List.nodup_cons.mp hnd).1
      intro heq
      subst heq
      exact h1 (by simp)
    have hcomm : qggmGroupOpTableStep (qs a) (qggmGroupOpTableStep (qs b) x) =
        qggmGroupOpTableStep (qs b) (qggmGroupOpTableStep (qs a) x) :=
      qggmGroupOpTableStep_comm (qs a) (qs b)
        ((hadm a).1 b hab.symm) ((hadm a).2 b) ((hadm b).2 a) x
    simp only [foldGroupOps_cons, hcomm]
  | trans h₁ h₂ ih₁ ih₂ =>
    intro x
    rw [ih₁ hnd x, ih₂ (h₁.nodup_iff.mp hnd) x]

/-- Order-independence of admissible parallel group operations (`main.tex:439-444`):
applying `O_{Q_k, T}` in any permutation order `π : Equiv.Perm (Fin K)` gives the exact same
table state. -/
theorem foldGroupOps_order_independent {K s N : ℕ} {qs : ParallelQueryState K s}
    (hadm : ParallelQueryAdmissible qs) (π : Equiv.Perm (Fin K)) (x : QGGMTableState s N) :
    foldGroupOps qs ((List.finRange K).map π) x = foldGroupOps qs (List.finRange K) x := by
  have hnd : ((List.finRange K).map π).Nodup := (List.nodup_finRange K).map π.injective
  have hperm : ((List.finRange K).map π).Perm (List.finRange K) := by
    rw [List.perm_ext_iff_of_nodup hnd (List.nodup_finRange K)]
    intro k
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨π.symm k, by simp⟩
  exact foldGroupOps_perm hadm hperm hnd x

/-- Flip the sign bits `b_k` of every query in a parallel query register. -/
def flipParallelSigns {K s : ℕ} (qs : ParallelQueryState K s) : ParallelQueryState K s :=
  fun k ↦ (!(qs k).1, (qs k).2.1, (qs k).2.2)

private theorem parallelQueryAdmissible_flip {K s : ℕ} {qs : ParallelQueryState K s}
    (hadm : ParallelQueryAdmissible qs) : ParallelQueryAdmissible (flipParallelSigns qs) :=
  hadm

private theorem foldGroupOps_flip_inv {K s N : ℕ} {qs : ParallelQueryState K s}
    (l : List (Fin K)) (hnd : l.Nodup) :
    ∀ x : QGGMTableState s N,
      foldGroupOps (flipParallelSigns qs) l.reverse (foldGroupOps qs l x) = x := by
  induction l with
  | nil => intro x; rfl
  | cons a t ih =>
    intro x
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    rw [foldGroupOps_cons, List.reverse_cons, foldGroupOps_append,
      ih hnd_t (qggmGroupOpTableStep (qs a) x), foldGroupOps_cons, foldGroupOps_nil]
    have hflip : flipParallelSigns qs a = (!(qs a).1, (qs a).2.1, (qs a).2.2) := rfl
    rcases hqa : qs a with ⟨b, i, j⟩
    rw [hflip, hqa]
    exact qggmGroupOpTableStep_inv b i j x

/-- Table update of a parallel group operation query: applies `∏_{k ∈ [K]} O_{Q_k, T}` when
`qs` is admissible, and otherwise leaves the table unchanged (`main.tex:438-444`). -/
def parallelGroupOpTableStep {K s N : ℕ} (qs : ParallelQueryState K s)
    (x : QGGMTableState s N) : QGGMTableState s N :=
  if ParallelQueryAdmissible qs then foldGroupOps qs (List.finRange K) x else x

/-- On an admissible parallel query, `parallelGroupOpTableStep` applies `foldGroupOps`. -/
theorem parallelGroupOpTableStep_of_admissible {K s N : ℕ} {qs : ParallelQueryState K s}
    (hadm : ParallelQueryAdmissible qs) (x : QGGMTableState s N) :
    parallelGroupOpTableStep qs x = foldGroupOps qs (List.finRange K) x := by
  unfold parallelGroupOpTableStep
  simp [hadm]

/-- Flipping all query sign bits inverts `parallelGroupOpTableStep`. -/
theorem parallelGroupOpTableStep_inv {K s N : ℕ} (qs : ParallelQueryState K s)
    (x : QGGMTableState s N) :
    parallelGroupOpTableStep (flipParallelSigns qs) (parallelGroupOpTableStep qs x) = x := by
  unfold parallelGroupOpTableStep
  by_cases hadm : ParallelQueryAdmissible qs
  · have hadm' : ParallelQueryAdmissible (flipParallelSigns qs) :=
      parallelQueryAdmissible_flip hadm
    simp only [hadm, hadm', ↓reduceIte]
    have hrev : foldGroupOps (flipParallelSigns qs) (List.finRange K)
        (foldGroupOps qs (List.finRange K) x) =
        foldGroupOps (flipParallelSigns qs) (List.finRange K).reverse
        (foldGroupOps qs (List.finRange K) x) :=
      foldGroupOps_perm hadm' (List.reverse_perm _).symm (List.nodup_finRange K) _
    rw [hrev]
    exact foldGroupOps_flip_inv (List.finRange K) (List.nodup_finRange K) x
  · have hadm' : ¬ ParallelQueryAdmissible (flipParallelSigns qs) := hadm
    simp [hadm, hadm']

/-- Basis permutation of the parallel group operation oracle (`main.tex:434-444`). -/
def parallelGroupOpPerm (W : Type*) (K s N : ℕ) :
    Equiv.Perm ((W × ParallelQueryState K s) × QGGMTableState s N) where
  toFun p := (p.1, parallelGroupOpTableStep p.1.2 p.2)
  invFun p := (p.1, parallelGroupOpTableStep (flipParallelSigns p.1.2) p.2)
  left_inv p := by
    rcases p with ⟨⟨w, qs⟩, x⟩
    simp [parallelGroupOpTableStep_inv]
  right_inv p := by
    rcases p with ⟨⟨w, qs⟩, x⟩
    have hflip : flipParallelSigns (flipParallelSigns qs) = qs := by
      funext k
      rcases h : qs k with ⟨b, i, j⟩
      simp [flipParallelSigns, h]
    have h := parallelGroupOpTableStep_inv (flipParallelSigns qs) x
    rw [hflip] at h
    exact congrArg (Prod.mk (w, qs)) h

/-- Unitary parallel group operation oracle of width `K` (`main.tex:434-444`). -/
noncomputable def parallelGroupOpUnitary (W : Type*) [Fintype W]
    (K s N : ℕ) [NeZero N] :
    ParallelQGGMSpace W K s N ≃ₗᵢ[ℂ] ParallelQGGMSpace W K s N :=
  permLinearIsometryEquiv (parallelGroupOpPerm W K s N)

/-- Exact computational-basis action of `parallelGroupOpUnitary` (`main.tex:438-444`). -/
theorem parallelGroupOpUnitary_ket {W : Type*} [Fintype W] [DecidableEq W] {K s N : ℕ} [NeZero N]
    (w : W) (qs : ParallelQueryState K s) (x : QGGMTableState s N) :
    parallelGroupOpUnitary W K s N (ket ((w, qs), x)) =
      ket ((w, qs), parallelGroupOpTableStep qs x) :=
  permLinearIsometryEquiv_ket (parallelGroupOpPerm W K s N) ((w, qs), x)

/-- Basis permutation of the parallel equality query oracle (`main.tex:445-449`). -/
def parallelEqPerm (W : Type*) (K s N : ℕ) :
    Equiv.Perm ((W × ParallelQueryState K s) × QGGMTableState s N) where
  toFun p :=
    let ((w, qs), x) := p
    ((w, fun k ↦ (xor (qs k).1 (decide (x (qs k).2.1 = x (qs k).2.2)),
      (qs k).2.1, (qs k).2.2)), x)
  invFun p :=
    let ((w, qs), x) := p
    ((w, fun k ↦ (xor (qs k).1 (decide (x (qs k).2.1 = x (qs k).2.2)),
      (qs k).2.1, (qs k).2.2)), x)
  left_inv p := by
    rcases p with ⟨⟨w, qs⟩, x⟩
    dsimp only
    simp only [Prod.mk.injEq, and_true, true_and]
    funext k
    refine Prod.ext ?_ rfl
    cases (qs k).1 <;> cases decide (x (qs k).2.1 = x (qs k).2.2) <;> rfl
  right_inv p := by
    rcases p with ⟨⟨w, qs⟩, x⟩
    dsimp only
    simp only [Prod.mk.injEq, and_true, true_and]
    funext k
    refine Prod.ext ?_ rfl
    cases (qs k).1 <;> cases decide (x (qs k).2.1 = x (qs k).2.2) <;> rfl

/-- Unitary parallel equality query oracle of width `K` (`main.tex:445-449`). -/
noncomputable def parallelEqUnitary (W : Type*) [Fintype W]
    (K s N : ℕ) [NeZero N] :
    ParallelQGGMSpace W K s N ≃ₗᵢ[ℂ] ParallelQGGMSpace W K s N :=
  permLinearIsometryEquiv (parallelEqPerm W K s N)

/-- Exact computational-basis action of `parallelEqUnitary` (`main.tex:446-449`). -/
theorem parallelEqUnitary_ket {W : Type*} [Fintype W] [DecidableEq W] {K s N : ℕ} [NeZero N]
    (w : W) (qs : ParallelQueryState K s) (x : QGGMTableState s N) :
    parallelEqUnitary W K s N (ket ((w, qs), x)) =
      ket ((w, fun k ↦ (xor (qs k).1 (decide (x (qs k).2.1 = x (qs k).2.2)),
        (qs k).2.1, (qs k).2.2)), x) :=
  permLinearIsometryEquiv_ket (parallelEqPerm W K s N) ((w, qs), x)

/-! ### Parallel-Query QGGM Algorithms and Problem Advantages -/

/-- A single step of a parallel-query QGGM algorithm (`main.tex:392-452`). -/
inductive ParallelQGGMStep (W : Type*) [Fintype W] [DecidableEq W] (K s : ℕ) : Type _
  /-- Arbitrary quantum unitary acting only on working and query registers `W, Q_1, ..., Q_K`. -/
  | localUnitary
      (U : EuclideanSpace ℂ (W × ParallelQueryState K s) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (W × ParallelQueryState K s)) : ParallelQGGMStep W K s
  /-- Parallel group operation query on `Q_1, ..., Q_K` and `T`. -/
  | groupOpQuery : ParallelQGGMStep W K s
  /-- Parallel equality query on `Q_1, ..., Q_K` and `T`. -/
  | eqQuery : ParallelQGGMStep W K s

/-- Output specification of a QGGM algorithm: either a classical value `a : α` or `group i` for a
table slot `i : Fin s` (`main.tex:407-409`). -/
inductive QGGMOutput (α : Type*) (s : ℕ) : Type _
  /-- A classical output value. -/
  | classical (a : α) : QGGMOutput α s
  /-- Output the `i`-th measured element of the table register `T`. -/
  | group (i : Fin s) : QGGMOutput α s

/-- Evaluate a `QGGMOutput α s` against a measured table basis state `x : Fin s → ZMod N`. -/
def QGGMOutput.eval {α : Type*} {s N : ℕ} (out : QGGMOutput α s) (x : QGGMTableState s N) :
    α ⊕ ZMod N :=
  match out with
  | .classical a => Sum.inl a
  | .group i => Sum.inr (x i)

@[simp]
theorem QGGMOutput.eval_classical {α : Type*} {s N : ℕ} (a : α) (x : QGGMTableState s N) :
    (QGGMOutput.classical a).eval x = Sum.inl a := by rfl

@[simp]
theorem QGGMOutput.eval_group {α : Type*} {s N : ℕ} (i : Fin s) (x : QGGMTableState s N) :
    (QGGMOutput.group (α := α) i).eval x = Sum.inr (x i) := by rfl

/-- A parallel-query generic algorithm in the QGGM of query width `K` and table size `s`
(`main.tex:385-411`, `430-452`). -/
structure ParallelQGGMAlg (W : Type*) [Fintype W] [DecidableEq W] (K s : ℕ) (α : Type*) : Type _
    where
  /-- Initial basis state `|0...0⟩_W` of the working register. -/
  initWork : W
  /-- Initial basis state `|0...0⟩_{Q_1 ... Q_K}` of the query registers. -/
  initQuery : ParallelQueryState K s
  /-- Sequence of local unitaries, parallel group operation queries, and equality queries. -/
  steps : List (ParallelQGGMStep W K s)
  /-- Classical readout map determining either a classical output or a table index `i ∈ [s]` from
  the measured `(W, Q)` registers (`main.tex:407-409`). -/
  readout : W × ParallelQueryState K s → QGGMOutput α s

/-- The group operation depth of a parallel-query QGGM algorithm: the number of parallel group
operation queries (`main.tex:451`). Equality queries are free (`main.tex:411`). -/
def ParallelQGGMAlg.groupOpDepth {W : Type*} [Fintype W] [DecidableEq W] {K s : ℕ} {α : Type*}
    (A : ParallelQGGMAlg W K s α) : ℕ :=
  A.steps.countP (fun step ↦ match step with | .groupOpQuery => true | _ => false)

/-- Count characterization of `ParallelQGGMAlg.groupOpDepth`. -/
theorem ParallelQGGMAlg.groupOpDepth_eq_countP {W : Type*} [Fintype W] [DecidableEq W]
    {K s : ℕ} {α : Type*} (A : ParallelQGGMAlg W K s α) :
    A.groupOpDepth =
      A.steps.countP (fun step ↦ match step with | .groupOpQuery => true | _ => false) := by rfl

/-- Unitary operator corresponding to one `ParallelQGGMStep`. -/
noncomputable def ParallelQGGMStep.toUnitary {W : Type*} [Fintype W] [DecidableEq W]
    {K s N : ℕ} [NeZero N] :
    ParallelQGGMStep W K s → (ParallelQGGMSpace W K s N ≃ₗᵢ[ℂ] ParallelQGGMSpace W K s N)
  | .localUnitary U => liftLocalUnitary U
  | .groupOpQuery => parallelGroupOpUnitary W K s N
  | .eqQuery => parallelEqUnitary W K s N

@[simp]
theorem ParallelQGGMStep.toUnitary_localUnitary {W : Type*} [Fintype W] [DecidableEq W]
    {K s N : ℕ} [NeZero N]
    (U : EuclideanSpace ℂ (W × ParallelQueryState K s) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (W × ParallelQueryState K s)) :
    (ParallelQGGMStep.localUnitary U).toUnitary (N := N) = liftLocalUnitary U := by rfl

@[simp]
theorem ParallelQGGMStep.toUnitary_groupOpQuery {W : Type*} [Fintype W] [DecidableEq W]
    {K s N : ℕ} [NeZero N] :
    (ParallelQGGMStep.groupOpQuery (W := W) (K := K) (s := s)).toUnitary (N := N) =
      parallelGroupOpUnitary W K s N := by rfl

@[simp]
theorem ParallelQGGMStep.toUnitary_eqQuery {W : Type*} [Fintype W] [DecidableEq W]
    {K s N : ℕ} [NeZero N] :
    (ParallelQGGMStep.eqQuery (W := W) (K := K) (s := s)).toUnitary (N := N) =
      parallelEqUnitary W K s N := by rfl

/-- Final quantum state of a parallel-query QGGM algorithm executed on initial table state `y`. -/
noncomputable def ParallelQGGMAlg.finalState {W : Type*} [Fintype W] [DecidableEq W]
    {K s N : ℕ} [NeZero N] {α : Type*} (A : ParallelQGGMAlg W K s α)
    (y : QGGMTableState s N) : ParallelQGGMSpace W K s N :=
  A.steps.foldl (fun ψ step ↦ step.toUnitary ψ) (ket ((A.initWork, A.initQuery), y))

/-- Fold characterization of `ParallelQGGMAlg.finalState`. -/
theorem ParallelQGGMAlg.finalState_eq_foldl {W : Type*} [Fintype W] [DecidableEq W]
    {K s N : ℕ} [NeZero N] {α : Type*} (A : ParallelQGGMAlg W K s α)
    (y : QGGMTableState s N) :
    A.finalState y =
      A.steps.foldl (fun ψ step ↦ step.toUnitary ψ) (ket ((A.initWork, A.initQuery), y)) := by rfl

/-- Every parallel-query QGGM execution preserves unit norm (`‖A.finalState y‖ = 1`). -/
theorem ParallelQGGMAlg.norm_finalState {W : Type*} [Fintype W] [DecidableEq W]
    {K s N : ℕ} [NeZero N] {α : Type*} (A : ParallelQGGMAlg W K s α)
    (y : QGGMTableState s N) :
    ‖A.finalState y‖ = 1 := by
  unfold finalState
  suffices h : ∀ (l : List (ParallelQGGMStep W K s)) (ψ : ParallelQGGMSpace W K s N),
      ‖ψ‖ = 1 → ‖l.foldl (fun φ step ↦ step.toUnitary φ) ψ‖ = 1 by
    exact h A.steps (ket ((A.initWork, A.initQuery), y)) (norm_ket _)
  intro l
  induction l with
  | nil => intro ψ hψ; exact hψ
  | cons step rest ih =>
    intro ψ hψ
    exact ih (step.toUnitary ψ) (by rw [step.toUnitary.norm_map, hψ])

/-- Born-rule output distribution of a parallel-query QGGM algorithm on initial table state `y`,
built using `Cslib.Quantum.measureOut` (`main.tex:407-409`). -/
noncomputable def ParallelQGGMAlg.outputPMF {W : Type*} [Fintype W] [DecidableEq W]
    {K s N : ℕ} [NeZero N] {α : Type*} (A : ParallelQGGMAlg W K s α)
    (y : QGGMTableState s N) : PMF (α ⊕ ZMod N) :=
  measureOut (A.finalState y) (A.norm_finalState y) (fun p ↦ (A.readout p.1).eval p.2)

/-- Born-rule probability (in `ℝ`) that a parallel-query QGGM algorithm outputs `r` on table `y`. -/
noncomputable def ParallelQGGMAlg.outputProb {W : Type*} [Fintype W] [DecidableEq W]
    {K s N : ℕ} [NeZero N] {α : Type*} (A : ParallelQGGMAlg W K s α)
    (y : QGGMTableState s N) (r : α ⊕ ZMod N) : ℝ :=
  (A.outputPMF y r).toReal

/-- Born-rule output probabilities of parallel-query QGGM algorithms are nonnegative. -/
theorem ParallelQGGMAlg.outputProb_nonneg {W : Type*} [Fintype W] [DecidableEq W]
    {K s N : ℕ} [NeZero N] {α : Type*} (A : ParallelQGGMAlg W K s α)
    (y : QGGMTableState s N) (r : α ⊕ ZMod N) :
    0 ≤ A.outputProb y r :=
  ENNReal.toReal_nonneg

/-- Express `ParallelQGGMAlg.outputProb` directly via `Cslib.Quantum.measureProb`. -/
theorem ParallelQGGMAlg.outputProb_eq_measureProb {W : Type*} [Fintype W] [DecidableEq W]
    {K s N : ℕ} [NeZero N] {α : Type*} [DecidableEq α] (A : ParallelQGGMAlg W K s α)
    (y : QGGMTableState s N) (r : α ⊕ ZMod N) :
    A.outputProb y r =
      measureProb (A.finalState y)
        (Finset.univ.filter fun p ↦ (A.readout p.1).eval p.2 = r) := by
  unfold outputProb outputPMF
  rw [measureOut_eq_ofReal_measureProb, ENNReal.toReal_ofReal (measureProb_nonneg _ _)]

/-- When `A.finalState y` is a computational basis state `ket p`, `A.outputProb y r` is `1` if the
readout of `p` equals `r` and `0` otherwise. -/
theorem ParallelQGGMAlg.outputProb_of_finalState_eq_ket {W : Type*} [Fintype W] [DecidableEq W]
    {K s N : ℕ} [NeZero N] {α : Type*} [DecidableEq α] (A : ParallelQGGMAlg W K s α)
    (y : QGGMTableState s N) (p : (W × ParallelQueryState K s) × QGGMTableState s N)
    (hState : A.finalState y = ket p) (r : α ⊕ ZMod N) :
    A.outputProb y r = if (A.readout p.1).eval p.2 = r then 1 else 0 := by
  rw [A.outputProb_eq_measureProb, hState, measureProb_ket]
  by_cases h : (A.readout p.1).eval p.2 = r <;> simp [h]

/-- DL advantage of a parallel-query QGGM algorithm (`main.tex:480-483`). -/
noncomputable def qggmDLAdvantage {W : Type*} [Fintype W] [DecidableEq W]
    {K s N : ℕ} [NeZero N] (A : ParallelQGGMAlg W K s (ZMod N)) : ℝ :=
  (∑ x : ZMod N, A.outputProb (qggmInitTable ![1, x]) (Sum.inl x)) / (N : ℝ)

/-- Uniform-average characterization of `qggmDLAdvantage`. -/
theorem qggmDLAdvantage_eq_sum_div {W : Type*} [Fintype W] [DecidableEq W]
    {K s N : ℕ} [NeZero N] (A : ParallelQGGMAlg W K s (ZMod N)) :
    qggmDLAdvantage A =
      (∑ x : ZMod N, A.outputProb (qggmInitTable ![1, x]) (Sum.inl x)) / (N : ℝ) := by rfl

/-- CDH advantage of a parallel-query QGGM algorithm (`main.tex:488-492`). -/
noncomputable def qggmCDHAdvantage {W : Type*} [Fintype W] [DecidableEq W]
    {K s N : ℕ} [NeZero N] {α : Type*} (A : ParallelQGGMAlg W K s α) : ℝ :=
  (∑ p : ZMod N × ZMod N, A.outputProb (qggmInitTable ![1, p.1, p.2]) (Sum.inr (p.1 * p.2))) /
    ((N : ℝ) ^ 2)

/-- DDH advantage of a parallel-query QGGM algorithm (`main.tex:497-501`). -/
noncomputable def qggmDDHAdvantage {W : Type*} [Fintype W] [DecidableEq W]
    {K s N : ℕ} [NeZero N] (A : ParallelQGGMAlg W K s Bool) : ℝ :=
  |(∑ p : ZMod N × ZMod N,
      A.outputProb (qggmInitTable ![1, p.1, p.2, p.1 * p.2]) (Sum.inl true)) / ((N : ℝ) ^ 2) -
   (∑ p : ZMod N × ZMod N × ZMod N,
      A.outputProb (qggmInitTable ![1, p.1, p.2.1, p.2.2]) (Sum.inl true)) / ((N : ℝ) ^ 3)|

/-- `m`-MDL advantage of a parallel-query QGGM algorithm (`main.tex:506-510`). -/
noncomputable def qggmMDLAdvantage {W : Type*} [Fintype W] [DecidableEq W]
    {K s N m : ℕ} [NeZero N] (A : ParallelQGGMAlg W K s (Fin m → ZMod N)) : ℝ :=
  (∑ x : Fin m → ZMod N, A.outputProb (qggmInitTable (Fin.cons 1 x)) (Sum.inl x)) / ((N : ℝ) ^ m)

/-! ### Remark 1: Splitting Mixed Parallel Queries (`main.tex:455-457`) -/

/-- A mixed parallel query on `K₁` group-operation query registers and `K₂` equality query
registers applies the `K₁`-wide parallel group operation oracle on the first block and the
`K₂`-wide parallel equality oracle on the second block (`main.tex:455-457`, Remark 1).
Here we verify that any mixed parallel query where the group-operation block and equality block
do not share write/read conflicts decomposes directly into one parallel group operation query
followed by one parallel equality query (and symmetrically in reverse order). -/
def MixedQueryDisjoint {K₁ K₂ s : ℕ} (qg : ParallelQueryState K₁ s)
    (qe : ParallelQueryState K₂ s) : Prop :=
  ∀ (k₁ : Fin K₁) (k₂ : Fin K₂),
    (qg k₁).2.1 ≠ (qe k₂).2.1 ∧ (qg k₁).2.1 ≠ (qe k₂).2.2

private theorem foldGroupOps_apply_ne {K s N : ℕ} (qs : ParallelQueryState K s) (l : List (Fin K))
    (x : QGGMTableState s N) (r : Fin s) (hr : ∀ k ∈ l, (qs k).2.1 ≠ r) :
    foldGroupOps qs l x r = x r := by
  induction l generalizing x with
  | nil => rfl
  | cons a t ih =>
    rw [foldGroupOps_cons,
      ih (qggmGroupOpTableStep (qs a) x) (fun k hk ↦ hr k (List.mem_cons_of_mem a hk))]
    have ha : (qs a).2.1 ≠ r := hr a (List.mem_cons_self ..)
    rcases h : qs a with ⟨b, i, j⟩
    rw [h] at ha
    unfold qggmGroupOpTableStep
    by_cases hij : i = j
    · simp [hij]
    · simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte]
      exact Function.update_of_ne ha.symm _ x

/-- Under `MixedQueryDisjoint qg qe`, the parallel group operation update on `qg` leaves all
table coordinates read by `qe` unchanged. -/
theorem parallelGroupOpTableStep_preserves_eq {K₁ K₂ s N : ℕ}
    (qg : ParallelQueryState K₁ s) (qe : ParallelQueryState K₂ s)
    (hdisj : MixedQueryDisjoint qg qe) (x : QGGMTableState s N) (k₂ : Fin K₂) :
    (parallelGroupOpTableStep qg x (qe k₂).2.1 = parallelGroupOpTableStep qg x (qe k₂).2.2) ↔
      (x (qe k₂).2.1 = x (qe k₂).2.2) := by
  unfold parallelGroupOpTableStep
  by_cases hadm : ParallelQueryAdmissible qg
  · simp only [hadm, ↓reduceIte]
    rw [foldGroupOps_apply_ne qg (List.finRange K₁) x (qe k₂).2.1 (fun k₁ _ ↦ (hdisj k₁ k₂).1),
      foldGroupOps_apply_ne qg (List.finRange K₁) x (qe k₂).2.2 (fun k₁ _ ↦ (hdisj k₁ k₂).2)]
  · simp [hadm]

/-- Remark 1 (`main.tex:455-457`): on basis states where the group-operation registers `qg` and
equality registers `qe` satisfy `MixedQueryDisjoint qg qe`, applying the parallel group operation
query first and the parallel equality query second yields the exact same state as applying the
parallel equality query first and the parallel group operation query second, showing that a mixed
parallel query splits cleanly into one parallel group operation query and one parallel equality
query. -/
theorem mixed_parallel_query_splits {K₁ K₂ s N : ℕ}
    (qg : ParallelQueryState K₁ s) (qe : ParallelQueryState K₂ s)
    (hdisj : MixedQueryDisjoint qg qe) (x : QGGMTableState s N) :
    let x' := parallelGroupOpTableStep qg x
    let qeAfter : ParallelQueryState K₂ s :=
      fun k ↦ (xor (qe k).1 (decide (x' (qe k).2.1 = x' (qe k).2.2)), (qe k).2.1, (qe k).2.2)
    let qeBefore : ParallelQueryState K₂ s :=
      fun k ↦ (xor (qe k).1 (decide (x (qe k).2.1 = x (qe k).2.2)), (qe k).2.1, (qe k).2.2)
    (qg, qeAfter, x') = (qg, qeBefore, parallelGroupOpTableStep qg x) := by
  dsimp only
  congr 1
  congr 1
  funext k₂
  have hiff := parallelGroupOpTableStep_preserves_eq qg qe hdisj x k₂
  simp only [Prod.mk.injEq, and_true]
  congr 1
  exact decide_eq_decide.mpr hiff

/-! ### Remark 2: `K = 1` Equivalence and Measured QGGM vs. Classical GGM (`main.tex:458-460`) -/

/-- Canonical basis bijection identifying `K = 1` parallel query states with single query states. -/
def parallelOneBasisEquiv (W : Type*) (s N : ℕ) :
    ((W × ParallelQueryState 1 s) × QGGMTableState s N) ≃
      ((W × QGGMQueryState s) × QGGMTableState s N) where
  toFun p := ((p.1.1, p.1.2 0), p.2)
  invFun p := ((p.1.1, fun _ ↦ p.1.2), p.2)
  left_inv p := by
    rcases p with ⟨⟨w, qs⟩, x⟩
    simp only [Prod.mk.injEq, and_true, true_and]
    funext k
    fin_cases k
    rfl
  right_inv p := rfl

/-- Unitary isomorphism identifying the `K = 1` parallel QGGM space with the single-query QGGM
space (`main.tex:458-459`, Remark 2 part 1). -/
noncomputable def parallelOneSpaceEquiv (W : Type*) [Fintype W] (s N : ℕ) [NeZero N] :
    ParallelQGGMSpace W 1 s N ≃ₗᵢ[ℂ] QGGMSpace W s N :=
  equivLinearIsometryEquiv (parallelOneBasisEquiv W s N)

/-- For `K = 1`, `ParallelQueryAdmissible qs` holds iff `(qs 0).2.1 ≠ (qs 0).2.2`. -/
theorem parallelQueryAdmissible_one_iff {s : ℕ} (qs : ParallelQueryState 1 s) :
    ParallelQueryAdmissible qs ↔ (qs 0).2.1 ≠ (qs 0).2.2 := by
  unfold ParallelQueryAdmissible
  constructor
  · intro h
    exact (h 0).2 0
  · intro h k
    fin_cases k
    refine ⟨fun k' hk' ↦ ?_, fun k' ↦ ?_⟩
    · fin_cases k'
      exact absurd rfl hk'
    · fin_cases k'
      exact h

/-- Remark 2, Part 1 (`main.tex:458-459`): when `K = 1`, the parallel group operation oracle
coincides with the single-query QGGM group operation oracle under `parallelOneSpaceEquiv`. -/
theorem parallelGroupOpUnitary_one_eq_single {W : Type*} [Fintype W]
    {s N : ℕ} [NeZero N] (ψ : ParallelQGGMSpace W 1 s N) :
    parallelOneSpaceEquiv W s N (parallelGroupOpUnitary W 1 s N ψ) =
      qggmGroupOpUnitary W s N (parallelOneSpaceEquiv W s N ψ) := by
  classical
  rw [← sum_smul_ket ψ]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun ⟨⟨w, qs⟩, x⟩ _ ↦ ?_
  congr 1
  rw [parallelGroupOpUnitary_ket, parallelOneSpaceEquiv, equivLinearIsometryEquiv_ket,
    equivLinearIsometryEquiv_ket, qggmGroupOpUnitary_ket]
  simp only [parallelOneBasisEquiv, Equiv.coe_fn_mk]
  congr 2
  unfold parallelGroupOpTableStep
  by_cases hadm : ParallelQueryAdmissible qs
  · simp only [hadm, ↓reduceIte]
    unfold foldGroupOps
    simp [List.finRange_succ]
  · have heq : (qs 0).2.1 = (qs 0).2.2 := by
      by_contra hne
      exact hadm ((parallelQueryAdmissible_one_iff qs).mpr hne)
    simp only [hadm, ↓reduceIte]
    unfold qggmGroupOpTableStep
    simp [heq]

/-- Remark 2, Part 1 (`main.tex:458-459`): when `K = 1`, the parallel equality oracle coincides
with the single-query QGGM equality oracle under `parallelOneSpaceEquiv`. -/
theorem parallelEqUnitary_one_eq_single {W : Type*} [Fintype W]
    {s N : ℕ} [NeZero N] (ψ : ParallelQGGMSpace W 1 s N) :
    parallelOneSpaceEquiv W s N (parallelEqUnitary W 1 s N ψ) =
      qggmEqUnitary W s N (parallelOneSpaceEquiv W s N ψ) := by
  ext z
  rfl

/-- A classically controlled (measured-query) QGGM interaction tree on a table of size `s`
(`main.tex:459-460`, Remark 2 part 2): at every query step the query register is in a classical
basis state `(b, i, j)`. -/
inductive MeasuredQGGMAlg (s : ℕ) (α : Type*) : Type _
  /-- Halt with a classical output or a measured table slot `i : Fin s`. -/
  | done (out : QGGMOutput α s) : MeasuredQGGMAlg s α
  /-- Apply classical QGGM group operation `(b, i, j)`: `x_i ← x_i + (-1)^b x_j` if `i ≠ j`. -/
  | groupOp (b : Bool) (i j : Fin s) (next : MeasuredQGGMAlg s α) : MeasuredQGGMAlg s α
  /-- Apply classical QGGM equality query `(i, j)`, branching on `x_i = x_j`. -/
  | eqQuery (i j : Fin s) (next : Bool → MeasuredQGGMAlg s α) : MeasuredQGGMAlg s α

/-- Execute a `MeasuredQGGMAlg` on an initial QGGM table state `x : Fin s → ZMod N`. -/
noncomputable def MeasuredQGGMAlg.run {s N : ℕ} {α : Type*} :
    MeasuredQGGMAlg s α → QGGMTableState s N → α ⊕ ZMod N
  | .done out, x => out.eval x
  | .groupOp b i j next, x => next.run (qggmGroupOpTableStep (b, i, j) x)
  | .eqQuery i j next, x => (next (@decide (x i = x j) (Classical.propDecidable _))).run x

/-- Group operation count of a `MeasuredQGGMAlg`. -/
def MeasuredQGGMAlg.maxGroupOps {s : ℕ} {α : Type*} : MeasuredQGGMAlg s α → ℕ
  | .done _ => 0
  | .groupOp _ _ _ next => next.maxGroupOps + 1
  | .eqQuery _ _ next => max (next false).maxGroupOps (next true).maxGroupOps

/-- Compile a `MeasuredQGGMAlg` on table size `s` into a classical `GGMAlg` with at most the same
number of group operation queries (mapping `Fin s` slot `r` to classical slot `r.1 + 1`). -/
def MeasuredQGGMAlg.toGGMAlg {s : ℕ} {α : Type*} : MeasuredQGGMAlg s α → GGMAlg α
  | .done (.classical a) => GGMAlg.done (.classical a)
  | .done (.group i) => GGMAlg.done (.group (i.1 + 1))
  | .groupOp b i j next =>
      if i ≠ j then GGMAlg.groupOp b (i.1 + 1) (j.1 + 1) (i.1 + 1) next.toGGMAlg
      else next.toGGMAlg
  | .eqQuery i j next =>
      GGMAlg.eqQuery (i.1 + 1) (j.1 + 1) (fun t ↦ (next t).toGGMAlg)

/-- Compiling a `MeasuredQGGMAlg` to a classical `GGMAlg` never increases group-op count. -/
theorem MeasuredQGGMAlg.toGGMAlg_maxGroupOps_le {s : ℕ} {α : Type*} (M : MeasuredQGGMAlg s α) :
    M.toGGMAlg.maxGroupOps ≤ M.maxGroupOps := by
  induction M with
  | done out =>
    cases out <;> simp [toGGMAlg, maxGroupOps]
  | groupOp b i j next ih =>
    simp only [toGGMAlg, maxGroupOps]
    split_ifs
    · rw [GGMAlg.maxGroupOps_groupOp]
      exact Nat.succ_le_succ ih
    · exact Nat.le_succ_of_le ih
  | eqQuery i j next ih =>
    simp only [toGGMAlg, maxGroupOps, GGMAlg.maxGroupOps_eqQuery]
    exact max_le_max (ih false) (ih true)

/-- Remark 2, Part 2 (`main.tex:459-460`, QGGM-measured → classical GGM): any measured QGGM
algorithm agrees identically on all inputs `y : Fin m → ZMod N` (with `m ≤ s`) with its compiled
classical GGM algorithm. -/
theorem MeasuredQGGMAlg.toGGMAlg_run {s N m : ℕ} {α : Type*} (M : MeasuredQGGMAlg s α)
    (y : Fin m → ZMod N) :
    M.toGGMAlg.run (ggmInitTable y) = M.run (qggmInitTable y) := by
  suffices h : ∀ (M : MeasuredQGGMAlg s α) (T : GGMTable N) (x : QGGMTableState s N),
      (∀ r : Fin s, T (r.1 + 1) = x r) → M.toGGMAlg.run T = M.run x by
    refine h M (ggmInitTable y) (qggmInitTable y) fun r ↦ ?_
    rw [ggmInitTable_apply]
    unfold qggmInitTable
    by_cases hr : r.1 < m
    · have h1 : 1 ≤ r.1 + 1 ∧ r.1 + 1 ≤ m := ⟨Nat.succ_le_succ (Nat.zero_le _), hr⟩
      simp [hr, h1]
    · simp [hr]
  intro M
  induction M with
  | done out =>
    intro T x hTx
    cases out with
    | classical a => simp [toGGMAlg, run, GGMAlg.run_done]
    | group i =>
      simp [toGGMAlg, run, GGMAlg.run_done, hTx i]
  | groupOp b i j next ih =>
    intro T x hTx
    simp only [toGGMAlg, run]
    by_cases hij : i = j
    · simp only [ne_eq, hij, not_true_eq_false, ↓reduceIte]
      refine ih T _ fun r ↦ ?_
      unfold qggmGroupOpTableStep
      simp [hTx r]
    · simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte, GGMAlg.run_groupOp]
      refine ih _ _ fun r ↦ ?_
      unfold qggmGroupOpTableStep
      simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte]
      by_cases hri : r = i
      · subst hri
        rw [ggmGroupOpStep_same]
        simp [Function.update_self, hTx r, hTx j]
      · have hne : r.1 + 1 ≠ i.1 + 1 := fun heq ↦ hri (Fin.ext (Nat.succ.inj heq))
        rw [ggmGroupOpStep_ne _ _ _ _ _ _ hne]
        simp [Function.update_of_ne hri, hTx r]
  | eqQuery i j next ih =>
    intro T x hTx
    classical
    simp only [toGGMAlg, run]
    rw [GGMAlg.run_eqQuery]
    have hdec : decide (T (i.1 + 1) = T (j.1 + 1)) =
        @decide (x i = x j) (Classical.propDecidable _) := by
      rw [hTx i, hTx j]
      congr 1
    rw [hdec]
    exact ih _ T x hTx

/-- Helper for Remark 2, Part 2 (classical GGM → measured QGGM): compile a classical `GGMAlg`
with `A.maxGroupOps ≤ Q` into a `MeasuredQGGMAlg` on a table of size `s` with `m + 1 + Q ≤ s`,
tracking a virtual-to-physical index map `vmap : ℕ → Fin s` and a next-free-slot pointer `nextSlot`
whose physical slots `≥ nextSlot` are guaranteed to hold `0`. Each classical overwrite
`T(k) := T(i) + (-1)^b T(j)` is simulated using `2` QGGM group operations on the fresh zeroed slot
`nextSlot` (`main.tex:459-460`). -/
def compileGGMToMeasured {s : ℕ} {α : Type*} (vmap : ℕ → Fin s) (nextSlot : ℕ) :
    (A : GGMAlg α) → (hFit : nextSlot + A.maxGroupOps ≤ s) → MeasuredQGGMAlg s α
  | .done (.classical a), _ => .done (.classical a)
  | .done (.group i), _ => .done (.group (vmap i))
  | .groupOp b i j k next, hFit =>
      have hlt : nextSlot < s := by
        rw [GGMAlg.maxGroupOps_groupOp] at hFit
        omega
      let p : Fin s := ⟨nextSlot, hlt⟩
      let hFit' : (nextSlot + 1) + next.maxGroupOps ≤ s := by
        rw [GGMAlg.maxGroupOps_groupOp] at hFit
        omega
      .groupOp false p (vmap i)
        (.groupOp b p (vmap j)
          (compileGGMToMeasured (Function.update vmap k p) (nextSlot + 1) next hFit'))
  | .eqQuery i j next, hFit =>
      have h0 : nextSlot + (next false).maxGroupOps ≤ s := by
        rw [GGMAlg.maxGroupOps_eqQuery] at hFit
        exact le_trans (Nat.add_le_add_left (le_max_left _ _) _) hFit
      have h1 : nextSlot + (next true).maxGroupOps ≤ s := by
        rw [GGMAlg.maxGroupOps_eqQuery] at hFit
        exact le_trans (Nat.add_le_add_left (le_max_right _ _) _) hFit
      .eqQuery (vmap i) (vmap j) (fun t ↦
        match t with
        | false => compileGGMToMeasured vmap nextSlot (next false) h0
        | true => compileGGMToMeasured vmap nextSlot (next true) h1)

private theorem compileGGMToMeasured_maxGroupOps_le {s : ℕ} {α : Type*} :
    ∀ (A : GGMAlg α) (vmap : ℕ → Fin s) (nextSlot : ℕ) (hFit : nextSlot + A.maxGroupOps ≤ s),
      (compileGGMToMeasured vmap nextSlot A hFit).maxGroupOps ≤ 2 * A.maxGroupOps
  | .done (.classical _), _, _, _ => by simp [compileGGMToMeasured, MeasuredQGGMAlg.maxGroupOps]
  | .done (.group _), _, _, _ => by simp [compileGGMToMeasured, MeasuredQGGMAlg.maxGroupOps]
  | .groupOp b i j k next, vmap, nextSlot, hFit => by
    have hlt : nextSlot < s := by
      rw [GGMAlg.maxGroupOps_groupOp] at hFit
      omega
    have hFit' : (nextSlot + 1) + next.maxGroupOps ≤ s := by
      rw [GGMAlg.maxGroupOps_groupOp] at hFit
      omega
    have ih := compileGGMToMeasured_maxGroupOps_le next
      (Function.update vmap k ⟨nextSlot, hlt⟩) (nextSlot + 1) hFit'
    simp only [compileGGMToMeasured, MeasuredQGGMAlg.maxGroupOps, GGMAlg.maxGroupOps_groupOp]
    omega
  | .eqQuery i j next, vmap, nextSlot, hFit => by
    have h0 : nextSlot + (next false).maxGroupOps ≤ s := by
      rw [GGMAlg.maxGroupOps_eqQuery] at hFit
      exact le_trans (Nat.add_le_add_left (le_max_left _ _) _) hFit
    have h1 : nextSlot + (next true).maxGroupOps ≤ s := by
      rw [GGMAlg.maxGroupOps_eqQuery] at hFit
      exact le_trans (Nat.add_le_add_left (le_max_right _ _) _) hFit
    have ih0 := compileGGMToMeasured_maxGroupOps_le (next false) vmap nextSlot h0
    have ih1 := compileGGMToMeasured_maxGroupOps_le (next true) vmap nextSlot h1
    simp only [compileGGMToMeasured, MeasuredQGGMAlg.maxGroupOps, GGMAlg.maxGroupOps_eqQuery]
    omega

private theorem compileGGMToMeasured_run_aux {s N : ℕ} {α : Type*} :
    ∀ (A : GGMAlg α) (vmap : ℕ → Fin s) (nextSlot : ℕ) (hFit : nextSlot + A.maxGroupOps ≤ s)
      (T : GGMTable N) (x : QGGMTableState s N),
      (∀ r : ℕ, (vmap r).1 < nextSlot) →
      (∀ r : ℕ, x (vmap r) = T r) →
      (∀ u : Fin s, nextSlot ≤ u.1 → x u = 0) →
      (compileGGMToMeasured vmap nextSlot A hFit).run x = A.run T
  | .done (.classical a), _, _, _, _, _, _, _, _ => by
    simp [compileGGMToMeasured, MeasuredQGGMAlg.run, GGMAlg.run_done]
  | .done (.group i), vmap, _, _, T, x, _, hMatch, _ => by
    simp [compileGGMToMeasured, MeasuredQGGMAlg.run, GGMAlg.run_done, hMatch i]
  | .groupOp b i j k next, vmap, nextSlot, hFit, T, x, hLt, hMatch, hZero => by
    simp only [compileGGMToMeasured, MeasuredQGGMAlg.run, GGMAlg.run_groupOp]
    have hlt : nextSlot < s := by
      rw [GGMAlg.maxGroupOps_groupOp] at hFit
      omega
    let p : Fin s := ⟨nextSlot, hlt⟩
    have hpi : p ≠ vmap i := fun h ↦ Nat.ne_of_gt (hLt i) (congrArg Fin.val h)
    have hpj : p ≠ vmap j := fun h ↦ Nat.ne_of_gt (hLt j) (congrArg Fin.val h)
    have hxp : x p = 0 := hZero p le_rfl
    let x₁ := qggmGroupOpTableStep (false, p, vmap i) x
    let x₂ := qggmGroupOpTableStep (b, p, vmap j) x₁
    have hx₁_p : x₁ p = T i := by
      change qggmGroupOpTableStep (false, p, vmap i) x p = T i
      unfold qggmGroupOpTableStep
      simp [hpi, hxp, hMatch i]
    have hx₁_ne : ∀ u : Fin s, u ≠ p → x₁ u = x u := by
      intro u hu
      change qggmGroupOpTableStep (false, p, vmap i) x u = x u
      unfold qggmGroupOpTableStep
      simp [hpi, hu]
    have hx₂_p : x₂ p = if b then T i - T j else T i + T j := by
      change qggmGroupOpTableStep (b, p, vmap j) x₁ p = _
      unfold qggmGroupOpTableStep
      have hj : x₁ (vmap j) = T j := by rw [hx₁_ne (vmap j) hpj.symm, hMatch j]
      simp [hpj, hx₁_p, hj]
    have hx₂_ne : ∀ u : Fin s, u ≠ p → x₂ u = x u := by
      intro u hu
      change qggmGroupOpTableStep (b, p, vmap j) x₁ u = x u
      unfold qggmGroupOpTableStep
      simp [hpj, hu, hx₁_ne u hu]
    refine compileGGMToMeasured_run_aux next (Function.update vmap k p) (nextSlot + 1) _
      (ggmGroupOpStep T b i j k) x₂ ?_ ?_ ?_
    · intro r
      by_cases hr : r = k
      · subst hr; simp [p]
      · rw [Function.update_of_ne hr]
        exact Nat.lt_succ_of_lt (hLt r)
    · intro r
      by_cases hr : r = k
      · subst hr
        rw [ggmGroupOpStep_same, Function.update_self, hx₂_p]
      · rw [ggmGroupOpStep_ne _ _ _ _ _ _ hr, Function.update_of_ne hr]
        have hne : vmap r ≠ p := fun h ↦ Nat.ne_of_lt (hLt r) (congrArg Fin.val h)
        rw [hx₂_ne (vmap r) hne, hMatch r]
    · intro u hu
      have hne : u ≠ p := fun h ↦ by
        have hv : u.1 = nextSlot := congrArg Fin.val h
        omega
      rw [hx₂_ne u hne]
      exact hZero u (Nat.le_of_succ_le hu)
  | .eqQuery i j next, vmap, nextSlot, hFit, T, x, hLt, hMatch, hZero => by
    classical
    simp only [compileGGMToMeasured, MeasuredQGGMAlg.run]
    rw [GGMAlg.run_eqQuery]
    have hdec : @decide (x (vmap i) = x (vmap j)) (Classical.propDecidable _) =
        decide (T i = T j) := by
      rw [hMatch i, hMatch j]
      congr 1
    rw [hdec]
    cases ht : decide (T i = T j)
    · exact compileGGMToMeasured_run_aux (next false) vmap nextSlot _ T x hLt hMatch hZero
    · exact compileGGMToMeasured_run_aux (next true) vmap nextSlot _ T x hLt hMatch hZero

/-- Remark 2, Part 2 (`main.tex:459-460`, classical GGM → measured QGGM): any deterministic
classical GGM algorithm `A` on `m` inputs making at most `Q` group operations can be simulated
faithfully by a `MeasuredQGGMAlg` on a table of size `s ≥ m + 1 + Q` using at most `2 * Q`
QGGM group operations (with slot `0` holding `0`, slots `1..m` holding `y`, and slots
`m+1..m+Q` allocated as fresh zeroed workspace). -/
theorem exists_measuredQGGM_simulating_ggm {N m Q s : ℕ} {α : Type*}
    (A : GGMAlg α) (hQ : A.maxGroupOps ≤ Q) (hs : m + 1 + Q ≤ s) :
    ∃ M : MeasuredQGGMAlg s α,
      M.maxGroupOps ≤ 2 * Q ∧
      ∀ y : Fin m → ZMod N,
        M.run (qggmInitTable (s := s) (Fin.cons (0 : ZMod N) y)) = A.run (ggmInitTable y) := by
  have hm0 : m + 1 ≤ s := by omega
  have hFit : (m + 1) + A.maxGroupOps ≤ s := by omega
  let vmap : ℕ → Fin s := fun r ↦
    if hr : 1 ≤ r ∧ r ≤ m then ⟨r, by omega⟩ else ⟨0, by omega⟩
  refine ⟨compileGGMToMeasured vmap (m + 1) A hFit,
    le_trans (compileGGMToMeasured_maxGroupOps_le A vmap (m + 1) hFit) (Nat.mul_le_mul_left 2 hQ),
    fun y ↦ ?_⟩
  refine compileGGMToMeasured_run_aux A vmap (m + 1) hFit (ggmInitTable y)
    (qggmInitTable (Fin.cons (0 : ZMod N) y)) ?_ ?_ ?_
  · intro r
    dsimp only [vmap]
    by_cases hr : 1 ≤ r ∧ r ≤ m
    · rw [dite_eq_left hr]
      dsimp only
      omega
    · rw [dite_eq_right hr]
      dsimp only
      omega
  · intro r
    dsimp only [vmap]
    rw [ggmInitTable_apply]
    unfold qggmInitTable
    by_cases hr : 1 ≤ r ∧ r ≤ m
    · have hlt : r < m + 1 := by omega
      rw [dite_eq_left hr, dite_eq_left hr]
      simp only [hlt, ↓reduceDIte]
      have hpos : r ≠ 0 := by omega
      have hcons : (Fin.cons (0 : ZMod N) y : Fin (m + 1) → ZMod N) ⟨r, hlt⟩ =
          y ⟨r - 1, by omega⟩ := by
        cases r with
        | zero => exact absurd rfl hpos
        | succ r' => rfl
      exact hcons
    · have h0 : 0 < m + 1 := Nat.succ_pos m
      rw [dite_eq_right hr, dite_eq_right hr]
      simp only [h0, ↓reduceDIte]
      rfl
  · intro u hu
    unfold qggmInitTable
    have hnot : ¬ u.1 < m + 1 := Nat.not_lt.mpr hu
    simp [hnot]

end Papers.arxiv_2307_03065
end
