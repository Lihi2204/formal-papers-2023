module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Yeh, Jing Yu, Yuanyuan Shi,
   Adam Wierman, "Online learning for robust voltage control under uncertain grid topology",
   arXiv:2306.16674 (v4), https://arxiv.org/abs/2306.16674, DOI:
   https://doi.org/10.1109/TSG.2024.3383804. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BranchFlow.TreeNetwork
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Distribution Grid Voltage Control Model, Triangular Norms, and Standing Assumptions

Formalizes Section II (Model) and Section III.B (Assumptions and Norms) of Christopher Yeh,
Jing Yu, Yuanyuan Shi, and Adam Wierman, *Online learning for robust voltage control under
uncertain grid topology* (`arXiv:2306.16674v4`) under standard Lean axioms, reusing
`PaperLib.Optimization.BranchFlow.TreeNetwork`, `TauCeti.upperTriangle`, and
`EuclideanSpace ℝ (Fin n)`.

## Source correspondence

- `\label{eq:nonlinear-distflow}` (`02_model.tex`:4--12): `IsTreeNonlinearDistFlow`,
  `isTreeNonlinearDistFlow_iff_baranWu`.
- `\label{eq:simplified-distflow}`, `\label{eq:diag-largest}`
  (`02_model.tex`:16--34): `simplifiedDistFlow`, `lossless_tree_distFlow_iff_simplifiedDistFlow`,
  `linDistFlowMatrix_nonneg`, `linDistFlowMatrix_le_diag`, `linDistFlowMatrix_posDef`.
- `\label{eq:vol_dyn1}`, `\label{eq:vol_dyn2}` (`02_model.tex`:37--43): `partialVoltage`,
  `voltageNext`, `voltageStep`, `voltageNext_eq_voltageStep`, `quadNormSq`, `voltageStageCost`,
  `IsControllableBusBounds`.
- Definition 1, $\mathcal{X}_\alpha$, and `\label{eq:known-topology-constraint}`
  (`03_main_results_unknowneta.tex`:55--92): `l2Norm`, `triNorm`, `triDeltaNorm`, `triDiam`,
  `triDeltaDiam`, `psdNonnegCone`, `uncertaintySetAlpha`, `isCompact_uncertaintySetAlpha`,
  `convex_uncertaintySetAlpha`, `triDiam_uncertaintySetAlpha_eq`,
  `linDistFlowMatrix_eq_zero_of_disjoint`, `linDistFlowMatrix_eq_diag_of_inter_eq`.
- `\label{as:bounded_w}`, `\label{as:bounded_vpar}`
  (`03_main_results_unknowneta.tex`:27--102): `IsBoundedNoiseDiff`,
  `IsCompactConvexPsdModelSet`, `HasRobustFeasibleControl`.
- `\label{lemma:tri_norm}` (`04_proofs_unknowneta.tex`:245--255): `lemma_tri_norm`.

## Formalization notes

- For `uncertaintySetAlpha Xstar α` (`03_main_results_unknowneta.tex`:83),
  $\mathrm{diam}(\mathcal{X}_\alpha) = 2\alpha \|X^\star\|_\triangle$ holds for
  $0 \le \alpha \le 1$ (`triDiam_uncertaintySetAlpha_eq`) and fails for $\alpha > 1$
  (`not_triDiam_uncertaintySetAlpha_eq_of_gt_one_counterexample`).
-/

public section

namespace Papers.arxiv_2306_16674

open Matrix BigOperators Optimization

/-! ### 1. Nonlinear DistFlow and Lossless Linearization on Rooted Radial Trees -/

section TreeDistFlow
variable {n : ℕ}

/-- Nonlinear Baran--Wu DistFlow equations on a rooted radial tree (`parent : Fin n →
Option (Fin n)`) via `nodalNetBranchFlow`, `IsDistFlowOhm`, `IsBranchACExact`, and `v > 0`. -/
def IsTreeNonlinearDistFlow (parent : Fin n → Option (Fin n)) (v0 : ℝ)
    (r x P Q l : Fin n → ℝ) (p q v : Option (Fin n) → ℝ) : Prop :=
  v none = v0 ∧ (∀ u : Option (Fin n), 0 < v u) ∧
    (∀ j, nodalNetBranchFlow (treeFrom parent) treeTo r P l (some j) = -p (some j)) ∧
    (∀ j, nodalNetBranchFlow (treeFrom parent) treeTo x Q l (some j) = -q (some j)) ∧
    IsDistFlowOhm (treeFrom parent) treeTo r x P Q v l ∧
    IsBranchACExact (treeFrom parent) P Q v l
theorem isTreeNonlinearDistFlow_def (parent : Fin n → Option (Fin n)) (v0 : ℝ)
    (r x P Q l : Fin n → ℝ) (p q v : Option (Fin n) → ℝ) :
    IsTreeNonlinearDistFlow parent v0 r x P Q l p q v =
      (v none = v0 ∧ (∀ u : Option (Fin n), 0 < v u) ∧
        (∀ j, nodalNetBranchFlow (treeFrom parent) treeTo r P l (some j) = -p (some j)) ∧
        (∀ j, nodalNetBranchFlow (treeFrom parent) treeTo x Q l (some j) = -q (some j)) ∧
        IsDistFlowOhm (treeFrom parent) treeTo r x P Q v l ∧
        IsBranchACExact (treeFrom parent) P Q v l) := by rfl
@[simp] theorem isTreeNonlinearDistFlow_iff (parent : Fin n → Option (Fin n)) (v0 : ℝ)
    (r x P Q l : Fin n → ℝ) (p q v : Option (Fin n) → ℝ) :
    IsTreeNonlinearDistFlow parent v0 r x P Q l p q v ↔
      v none = v0 ∧ (∀ u : Option (Fin n), 0 < v u) ∧
        (∀ j, nodalNetBranchFlow (treeFrom parent) treeTo r P l (some j) = -p (some j)) ∧
        (∀ j, nodalNetBranchFlow (treeFrom parent) treeTo x Q l (some j) = -q (some j)) ∧
        IsDistFlowOhm (treeFrom parent) treeTo r x P Q v l ∧
        IsBranchACExact (treeFrom parent) P Q v l := Iff.rfl

private lemma nodalNetBranchFlow_tree_some (parent : Fin n → Option (Fin n))
    (z F l : Fin n → ℝ) (j : Fin n) :
    nodalNetBranchFlow (treeFrom parent) treeTo z F l (some j) =
      F j - z j * l j - ∑ k ∈ Finset.univ.filter (fun k ↦ parent k = some j), F k := by
  rw [nodalNetBranchFlow_apply, Finset.sum_sub_distrib]; congr 1
  · simp [treeTo_apply]
  · rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [treeFrom_apply, eq_comm]

/-- Equivalence between `IsTreeNonlinearDistFlow` and the componentwise Baran--Wu equations. -/
theorem isTreeNonlinearDistFlow_iff_baranWu (parent : Fin n → Option (Fin n)) (v0 : ℝ)
    (r x P Q l : Fin n → ℝ) (p q v : Option (Fin n) → ℝ) :
    IsTreeNonlinearDistFlow parent v0 r x P Q l p q v ↔
      v none = v0 ∧ (∀ u : Option (Fin n), 0 < v u) ∧
        ∀ j : Fin n,
          -p (some j) = P j - r j * l j -
            ∑ k ∈ Finset.univ.filter (fun k ↦ parent k = some j), P k ∧
          -q (some j) = Q j - x j * l j -
            ∑ k ∈ Finset.univ.filter (fun k ↦ parent k = some j), Q k ∧
          v (some j) = v (parent j) - 2 * (r j * P j + x j * Q j) +
            (r j ^ 2 + x j ^ 2) * l j ∧
          l j = (P j ^ 2 + Q j ^ 2) / v (parent j) := by
  rw [isTreeNonlinearDistFlow_iff, isDistFlowOhm_iff, isBranchACExact_iff]
  simp_rw [nodalNetBranchFlow_tree_some, treeFrom_apply, treeTo_apply]
  refine ⟨fun ⟨hv0, hvpos, hp, hq, hohm, ⟨_, hac⟩⟩ ↦ ⟨hv0, hvpos, fun j ↦
      ⟨(hp j).symm, (hq j).symm, hohm j,
        (eq_div_iff (ne_of_gt (hvpos (parent j)))).mpr (by linarith [(hac j).2])⟩⟩,
    fun ⟨hv0, hvpos, h⟩ ↦ ⟨hv0, hvpos, fun j ↦ (h j).1.symm, fun j ↦ (h j).2.1.symm,
      fun j ↦ (h j).2.2.1, fun u ↦ le_of_lt (hvpos u), fun j ↦ ?_⟩⟩
  have hlj := (h j).2.2.2; have hvp := hvpos (parent j)
  exact ⟨hlj ▸ div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (le_of_lt hvp),
    by rw [hlj, mul_div_cancel₀ _ (ne_of_gt hvp)]⟩

/-- Simplified DistFlow squared voltage profile $v = R^\star p + X^\star q + v^0 \mathbf{1}_n$. -/
def simplifiedDistFlow (R X : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n → ℝ) (v0 : ℝ) : Fin n → ℝ :=
  R *ᵥ p + X *ᵥ q + v0 • (1 : Fin n → ℝ)
theorem simplifiedDistFlow_def (R X : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n → ℝ) (v0 : ℝ) :
    simplifiedDistFlow R X p q v0 = R *ᵥ p + X *ᵥ q + v0 • (1 : Fin n → ℝ) := by rfl
@[simp] theorem simplifiedDistFlow_apply (R X : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n → ℝ)
    (v0 : ℝ) (i : Fin n) : simplifiedDistFlow R X p q v0 i = (R *ᵥ p) i + (X *ᵥ q) i + v0 := by
  simp [simplifiedDistFlow_def, add_assoc]

/-- Exact lossless DistFlow linearization on a rooted radial tree. -/
theorem lossless_tree_distFlow_iff_simplifiedDistFlow (parent : Fin n → Option (Fin n))
    (hacc : ∀ j : Fin n, Acc (fun i k ↦ parent k = some i) j)
    (v0 : ℝ) (r x P Q : Fin n → ℝ) (p q v : Option (Fin n) → ℝ) :
    (v none = v0 ∧
      (∀ j, nodalNetBranchFlow (treeFrom parent) treeTo r P 0 (some j) = -p (some j)) ∧
      (∀ j, nodalNetBranchFlow (treeFrom parent) treeTo x Q 0 (some j) = -q (some j)) ∧
      IsDistFlowOhm (treeFrom parent) treeTo r x P Q v 0) ↔
      v none = v0 ∧
        (∀ k : Fin n, P k = ∑ j ∈ treeDescendants parent hacc k, -p (some j)) ∧
        (∀ k : Fin n, Q k = ∑ j ∈ treeDescendants parent hacc k, -q (some j)) ∧
        ∀ i : Fin n,
          v (some i) = simplifiedDistFlow (linDistFlowMatrix parent hacc r)
            (linDistFlowMatrix parent hacc x) (fun j ↦ p (some j)) (fun j ↦ q (some j)) v0 i := by
  simp_rw [nodalNetBranchFlow_zero_loss_apply,
    tree_nonSlack_balance_iff parent hacc P (fun j ↦ -p (some j)),
    tree_nonSlack_balance_iff parent hacc Q (fun j ↦ -q (some j))]
  have hsum : ∀ (hP : ∀ k, P k = ∑ j ∈ treeDescendants parent hacc k, -p (some j))
      (hQ : ∀ k, Q k = ∑ j ∈ treeDescendants parent hacc k, -q (some j)) (i : Fin n),
      v0 - 2 * ∑ k ∈ treeAncestors parent hacc i, (r k * P k + x k * Q k) =
        simplifiedDistFlow (linDistFlowMatrix parent hacc r) (linDistFlowMatrix parent hacc x)
          (fun j ↦ p (some j)) (fun j ↦ q (some j)) v0 i := fun hP hQ i ↦ by
    rw [simplifiedDistFlow_apply, linDistFlowMatrix_mulVec_apply, linDistFlowMatrix_mulVec_apply]
    simp_rw [hP, hQ, Finset.sum_neg_distrib, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]; ring
  refine ⟨fun ⟨hv0, hP, hQ, hohm⟩ ↦ ?_, fun ⟨hv0, hP, hQ, hv⟩ ↦ ⟨hv0, hP, hQ,
    ((tree_ohm_zero_loss_iff parent hacc v0 r x P Q v).mpr
      ⟨hv0, fun i ↦ (hv i).trans (hsum hP hQ i).symm⟩).2⟩⟩
  obtain ⟨_, hv⟩ := (tree_ohm_zero_loss_iff parent hacc v0 r x P Q v).mp ⟨hv0, hohm⟩
  exact ⟨hv0, hP, hQ, fun i ↦ (hv i).trans (hsum hP hQ i)⟩

/-- Entrywise nonnegativity of `Optimization.linDistFlowMatrix` for $w \ge 0$. -/
theorem linDistFlowMatrix_nonneg (parent : Fin n → Option (Fin n))
    (hacc : ∀ j : Fin n, Acc (fun i k ↦ parent k = some i) j)
    {w : Fin n → ℝ} (hw : ∀ k : Fin n, 0 ≤ w k) (i j : Fin n) :
    0 ≤ linDistFlowMatrix parent hacc w i j := by
  rw [linDistFlowMatrix_apply]; exact mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ ↦ hw k)

/-- Diagonal row-maximality $X^\star_{ij} \le X^\star_{ii}$ of `linDistFlowMatrix` for $w \ge 0$. -/
theorem linDistFlowMatrix_le_diag (parent : Fin n → Option (Fin n))
    (hacc : ∀ j : Fin n, Acc (fun i k ↦ parent k = some i) j)
    {w : Fin n → ℝ} (hw : ∀ k : Fin n, 0 ≤ w k) (i j : Fin n) :
    linDistFlowMatrix parent hacc w i j ≤ linDistFlowMatrix parent hacc w i i := by
  simp only [linDistFlowMatrix_apply, Finset.inter_self]
  linarith [Finset.sum_le_sum_of_subset_of_nonneg
    (s := treeAncestors parent hacc i ∩ treeAncestors parent hacc j)
    (t := treeAncestors parent hacc i) Finset.inter_subset_left fun k _ _ ↦ hw k]

/-- Known-topology LCA constraint ($k = 0$): disjoint ancestor paths imply $X^\star_{ij} = 0$. -/
theorem linDistFlowMatrix_eq_zero_of_disjoint (parent : Fin n → Option (Fin n))
    (hacc : ∀ j : Fin n, Acc (fun i k ↦ parent k = some i) j) (w : Fin n → ℝ) {i j : Fin n}
    (h : Disjoint (treeAncestors parent hacc i) (treeAncestors parent hacc j)) :
    linDistFlowMatrix parent hacc w i j = 0 := by
  rw [linDistFlowMatrix_apply, Finset.disjoint_iff_inter_eq_empty.mp h, Finset.sum_empty, mul_zero]

/-- Known-topology LCA constraint ($k \ne 0$): common ancestors equal to bus $k$'s ancestors imply
$X^\star_{ij} = X^\star_{kk}$. -/
theorem linDistFlowMatrix_eq_diag_of_inter_eq (parent : Fin n → Option (Fin n))
    (hacc : ∀ j : Fin n, Acc (fun i k ↦ parent k = some i) j) (w : Fin n → ℝ) {i j k : Fin n}
    (h : treeAncestors parent hacc i ∩ treeAncestors parent hacc j =
      treeAncestors parent hacc k) :
    linDistFlowMatrix parent hacc w i j = linDistFlowMatrix parent hacc w k k := by
  simp only [linDistFlowMatrix_apply, h, Finset.inter_self]

/-- Strict positive definiteness of `Optimization.linDistFlowMatrix` for $w_k > 0$. -/
theorem linDistFlowMatrix_posDef (parent : Fin n → Option (Fin n))
    (hacc : ∀ j : Fin n, Acc (fun i k ↦ parent k = some i) j)
    {w : Fin n → ℝ} (hw : ∀ k : Fin n, 0 < w k) :
    (linDistFlowMatrix parent hacc w).PosDef :=
  posDef_linDistFlowMatrix parent hacc hw
end TreeDistFlow

/-! ### 2. Reactive Power Decomposition and Discrete-Time Linear Voltage Dynamics -/

section LinearVoltageDynamics
variable {n : ℕ}

/-- Exogenous partial voltage $v^{\mathrm{par}} = R^\star p + X^\star q^e + v^0 \mathbf{1}_n$. -/
def partialVoltage (R X : Matrix (Fin n) (Fin n) ℝ) (p qe : Fin n → ℝ) (v0 : ℝ) : Fin n → ℝ :=
  R *ᵥ p + X *ᵥ qe + v0 • (1 : Fin n → ℝ)
theorem partialVoltage_def (R X : Matrix (Fin n) (Fin n) ℝ) (p qe : Fin n → ℝ) (v0 : ℝ) :
    partialVoltage R X p qe v0 = R *ᵥ p + X *ᵥ qe + v0 • (1 : Fin n → ℝ) := by rfl
@[simp] theorem partialVoltage_apply (R X : Matrix (Fin n) (Fin n) ℝ) (p qe : Fin n → ℝ) (v0 : ℝ)
    (i : Fin n) : partialVoltage R X p qe v0 i = (R *ᵥ p) i + (X *ᵥ qe) i + v0 := by
  simp [partialVoltage_def, add_assoc]

/-- One-step absolute voltage equation $v(t+1) = X^\star q^c(t) + v^{\mathrm{par}}(t)$. -/
def voltageNext (X : Matrix (Fin n) (Fin n) ℝ) (qc vpar : Fin n → ℝ) : Fin n → ℝ := X *ᵥ qc + vpar
theorem voltageNext_def (X : Matrix (Fin n) (Fin n) ℝ) (qc vpar : Fin n → ℝ) :
    voltageNext X qc vpar = X *ᵥ qc + vpar := by rfl
@[simp] theorem voltageNext_apply (X : Matrix (Fin n) (Fin n) ℝ) (qc vpar : Fin n → ℝ) (i : Fin n) :
    voltageNext X qc vpar i = (X *ᵥ qc) i + vpar i := by rfl

/-- Decomposing $q = q^c + q^e$ rewrites simplified DistFlow as
$v = X^\star q^c + v^{\mathrm{par}}$. -/
theorem simplifiedDistFlow_eq_voltageNext (R X : Matrix (Fin n) (Fin n) ℝ)
    (p qc qe : Fin n → ℝ) (v0 : ℝ) :
    simplifiedDistFlow R X p (qc + qe) v0 = voltageNext X qc (partialVoltage R X p qe v0) := by
  ext i; simp [mulVec_add]; ring

/-- Incremental discrete-time linear voltage dynamics $v(t+1) = v(t) + X^\star u(t) + w(t)$. -/
def voltageStep (X : Matrix (Fin n) (Fin n) ℝ) (vt ut wt : Fin n → ℝ) : Fin n → ℝ :=
  vt + X *ᵥ ut + wt
theorem voltageStep_def (X : Matrix (Fin n) (Fin n) ℝ) (vt ut wt : Fin n → ℝ) :
    voltageStep X vt ut wt = vt + X *ᵥ ut + wt := by rfl
@[simp] theorem voltageStep_apply (X : Matrix (Fin n) (Fin n) ℝ) (vt ut wt : Fin n → ℝ)
    (i : Fin n) : voltageStep X vt ut wt i = vt i + (X *ᵥ ut) i + wt i := by rfl

/-- Incremental dynamics derived from $v(t+1) = X^\star q^c(t) + v^{\mathrm{par}}(t)$. -/
theorem voltageNext_eq_voltageStep (X : Matrix (Fin n) (Fin n) ℝ)
    (qcPrev qcCurr vparPrev vparCurr : Fin n → ℝ) :
    voltageNext X qcCurr vparCurr =
      voltageStep X (voltageNext X qcPrev vparPrev) (qcCurr - qcPrev) (vparCurr - vparPrev) := by
  ext i; simp [mulVec_sub]; ring

/-- Expansion $v^{\mathrm{par}}(t) - v^{\mathrm{par}}(t-1) = R^\star \Delta p + X^\star \Delta q^e$.
-/
theorem partialVoltage_sub_partialVoltage (R X : Matrix (Fin n) (Fin n) ℝ)
    (pCurr pPrev qeCurr qePrev : Fin n → ℝ) (v0 : ℝ) :
    partialVoltage R X pCurr qeCurr v0 - partialVoltage R X pPrev qePrev v0 =
      R *ᵥ (pCurr - pPrev) + X *ᵥ (qeCurr - qePrev) := by
  ext i; simp [mulVec_sub]; ring

/-- Weighted quadratic form $\|x\|_A^2 := x^\top A x$ used for state and control costs. -/
def quadNormSq (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ (A *ᵥ x)
theorem quadNormSq_def (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadNormSq A x = x ⬝ᵥ (A *ᵥ x) := by rfl
@[simp] theorem quadNormSq_zero (A : Matrix (Fin n) (Fin n) ℝ) : quadNormSq A 0 = 0 := by
  simp [quadNormSq_def]
theorem quadNormSq_nonneg {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (x : Fin n → ℝ) :
    0 ≤ quadNormSq A x := by simpa [quadNormSq_def] using hA.dotProduct_mulVec_nonneg x

/-- Stage cost $\|v - v^{\mathrm{nom}}\|_{P_v}^2 + \|u\|_{P_u}^2$. -/
def voltageStageCost (Pv Pu : Matrix (Fin n) (Fin n) ℝ) (vnom v u : Fin n → ℝ) : ℝ :=
  quadNormSq Pv (v - vnom) + quadNormSq Pu u
theorem voltageStageCost_def (Pv Pu : Matrix (Fin n) (Fin n) ℝ) (vnom v u : Fin n → ℝ) :
    voltageStageCost Pv Pu vnom v u = quadNormSq Pv (v - vnom) + quadNormSq Pu u := by rfl

/-- Reactive power box bounds with uncontrolled buses outside $\mathcal{C}$ fixed at zero. -/
def IsControllableBusBounds (C : Finset (Fin n)) (qMin qMax : Fin n → ℝ) : Prop :=
  (∀ i, qMin i ≤ qMax i) ∧ ∀ i, i ∉ C → qMin i = 0 ∧ qMax i = 0
theorem isControllableBusBounds_def (C : Finset (Fin n)) (qMin qMax : Fin n → ℝ) :
    IsControllableBusBounds C qMin qMax =
      ((∀ i, qMin i ≤ qMax i) ∧ ∀ i, i ∉ C → qMin i = 0 ∧ qMax i = 0) := by rfl
@[simp] theorem isControllableBusBounds_iff (C : Finset (Fin n)) (qMin qMax : Fin n → ℝ) :
    IsControllableBusBounds C qMin qMax ↔
      (∀ i, qMin i ≤ qMax i) ∧ ∀ i, i ∉ C → qMin i = 0 ∧ qMax i = 0 := Iff.rfl

/-- Any $q^c \in [\underline{q}, \overline{q}]$ vanishes outside $\mathcal{C}$. -/
theorem eq_zero_of_mem_Icc_of_not_mem {C : Finset (Fin n)} {qMin qMax qc : Fin n → ℝ}
    (hC : IsControllableBusBounds C qMin qMax) (hqc : qc ∈ Set.Icc qMin qMax)
    {i : Fin n} (hi : i ∉ C) : qc i = 0 := by
  obtain ⟨hMin0, hMax0⟩ := (isControllableBusBounds_iff C qMin qMax).mp hC |>.2 i hi
  linarith [hqc.1 i, hqc.2 i]
end LinearVoltageDynamics

/-! ### 3. Canonical Euclidean $L^2$ Vector Norm and Upper-Triangular Matrix Norms -/

section TriangularNorms
variable {n : ℕ}

/-- Canonical Euclidean $L^2$ norm $\|b\|_2$ via `EuclideanSpace ℝ (Fin n)` (`WithLp.toLp 2`). -/
noncomputable def l2Norm (b : Fin n → ℝ) : ℝ := ‖WithLp.toLp 2 b‖
theorem l2Norm_def (b : Fin n → ℝ) : l2Norm b = ‖WithLp.toLp 2 b‖ := by rfl
theorem l2Norm_eq_sqrt_sum_sq (b : Fin n → ℝ) : l2Norm b = Real.sqrt (∑ i : Fin n, b i ^ 2) := by
  rw [l2Norm_def, EuclideanSpace.norm_eq]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp
theorem sq_l2Norm (b : Fin n → ℝ) : l2Norm b ^ 2 = ∑ i : Fin n, b i ^ 2 := by
  rw [l2Norm_eq_sqrt_sum_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
theorem l2Norm_nonneg (b : Fin n → ℝ) : 0 ≤ l2Norm b := norm_nonneg _
@[simp] theorem l2Norm_zero : l2Norm (0 : Fin n → ℝ) = 0 := by
  rw [l2Norm_def, WithLp.toLp_zero, norm_zero]
@[simp] theorem l2Norm_neg (b : Fin n → ℝ) : l2Norm (-b) = l2Norm b := by
  rw [l2Norm_def, WithLp.toLp_neg, norm_neg, ← l2Norm_def]
theorem l2Norm_add_le (a b : Fin n → ℝ) : l2Norm (a + b) ≤ l2Norm a + l2Norm b := by
  simpa [l2Norm_def] using norm_add_le (WithLp.toLp 2 a) (WithLp.toLp 2 b)
theorem l2Norm_smul (c : ℝ) (b : Fin n → ℝ) : l2Norm (c • b) = |c| * l2Norm b := by
  simpa [l2Norm_def, Real.norm_eq_abs] using norm_smul c (WithLp.toLp 2 b)
theorem continuous_l2Norm : Continuous (l2Norm : (Fin n → ℝ) → ℝ) := by
  rw [show (l2Norm : (Fin n → ℝ) → ℝ) = fun b ↦ ‖WithLp.toLp 2 b‖ from funext l2Norm_def]
  exact continuous_norm.comp (PiLp.continuous_toLp 2 _)

/-- If $q, q' \in [\underline{q}, \overline{q}]$, then
$\|q - q'\|_2 \le \|\overline{q} - \underline{q}\|_2$. -/
theorem l2Norm_sub_le_of_mem_Icc {qMin qMax q q' : Fin n → ℝ}
    (hq : q ∈ Set.Icc qMin qMax) (hq' : q' ∈ Set.Icc qMin qMax) :
    l2Norm (q - q') ≤ l2Norm (qMax - qMin) := by
  rw [l2Norm_eq_sqrt_sum_sq, l2Norm_eq_sqrt_sum_sq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have habs : |q i - q' i| ≤ |qMax i - qMin i| := by
    rw [abs_le]
    constructor <;> linarith [hq.1 i, hq.2 i, hq'.1 i, hq'.2 i, le_abs_self (qMax i - qMin i)]
  simpa [sq_abs] using sq_le_sq.mpr habs

/-- Equivalence between $\|w\|_\infty \le \eta$ and
$-\eta \mathbf{1} \preceq w \preceq \eta \mathbf{1}$ for $\eta \ge 0$. -/
theorem norm_le_iff_neg_smul_one_le_and_le_smul_one {w : Fin n → ℝ} {η : ℝ} (hη : 0 ≤ η) :
    ‖w‖ ≤ η ↔ -η • (1 : Fin n → ℝ) ≤ w ∧ w ≤ η • (1 : Fin n → ℝ) := by
  rw [pi_norm_le_iff_of_nonneg hη]
  exact ⟨fun h ↦ ⟨fun i ↦ by simpa using (abs_le.mp (h i)).1,
      fun i ↦ by simpa using (abs_le.mp (h i)).2⟩,
    fun ⟨h1, h2⟩ i ↦ by rw [Real.norm_eq_abs, abs_le]; exact ⟨by simpa using h1 i,
      by simpa using h2 i⟩⟩

/-- Squared upper-triangular norm $\sum_{1 \le i \le j \le n} X_{ij}^2$ on
`TauCeti.upperTriangle n`. -/
def triNormSq (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ p : TauCeti.upperTriangle n, X p.1.1 p.1.2 ^ 2
theorem triNormSq_def (X : Matrix (Fin n) (Fin n) ℝ) :
    triNormSq X = ∑ p : TauCeti.upperTriangle n, X p.1.1 p.1.2 ^ 2 := by rfl
theorem triNormSq_nonneg (X : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ triNormSq X :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
@[simp] theorem triNormSq_zero : triNormSq (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [triNormSq_def]
@[simp] theorem triNormSq_neg (X : Matrix (Fin n) (Fin n) ℝ) : triNormSq (-X) = triNormSq X := by
  simp [triNormSq_def]
theorem triNormSq_sub_comm (X Y : Matrix (Fin n) (Fin n) ℝ) :
    triNormSq (X - Y) = triNormSq (Y - X) := by rw [← neg_sub, triNormSq_neg]

/-- Upper-triangular matrix norm $\|X\|_\triangle$ over `TauCeti.upperTriangle n` (Def. 1). -/
noncomputable def triNorm (X : Matrix (Fin n) (Fin n) ℝ) : ℝ := Real.sqrt (triNormSq X)
theorem triNorm_def (X : Matrix (Fin n) (Fin n) ℝ) : triNorm X = Real.sqrt (triNormSq X) := by rfl
private theorem triNorm_eq_toLp_norm (X : Matrix (Fin n) (Fin n) ℝ) :
    triNorm X = ‖WithLp.toLp 2 (fun p : TauCeti.upperTriangle n ↦ X p.1.1 p.1.2)‖ := by
  rw [triNorm_def, triNormSq_def, EuclideanSpace.norm_eq]
  congr 1; exact Finset.sum_congr rfl fun p _ ↦ by simp
theorem triNorm_nonneg (X : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ triNorm X := Real.sqrt_nonneg _
@[simp] theorem triNorm_zero : triNorm (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by simp [triNorm_def]
@[simp] theorem triNorm_neg (X : Matrix (Fin n) (Fin n) ℝ) : triNorm (-X) = triNorm X := by
  simp [triNorm_def]
theorem triNorm_sub_comm (X Y : Matrix (Fin n) (Fin n) ℝ) :
    triNorm (X - Y) = triNorm (Y - X) := by rw [← neg_sub, triNorm_neg]
theorem sq_triNorm (X : Matrix (Fin n) (Fin n) ℝ) : triNorm X ^ 2 = triNormSq X :=
  Real.sq_sqrt (triNormSq_nonneg X)
theorem triNorm_smul (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    triNorm (c • X) = |c| * triNorm X := by
  rw [triNorm_eq_toLp_norm, triNorm_eq_toLp_norm, ← Real.norm_eq_abs, ← norm_smul]; congr 1
theorem triNorm_add_le (X Y : Matrix (Fin n) (Fin n) ℝ) :
    triNorm (X + Y) ≤ triNorm X + triNorm Y := by
  rw [triNorm_eq_toLp_norm, triNorm_eq_toLp_norm, triNorm_eq_toLp_norm]
  exact norm_add_le (WithLp.toLp 2 fun p : TauCeti.upperTriangle n ↦ X p.1.1 p.1.2)
    (WithLp.toLp 2 fun p : TauCeti.upperTriangle n ↦ Y p.1.1 p.1.2)
theorem triNorm_sub_le (X Y Z : Matrix (Fin n) (Fin n) ℝ) :
    triNorm (X - Z) ≤ triNorm (X - Y) + triNorm (Y - Z) := by
  rw [show X - Z = (X - Y) + (Y - Z) by abel]; exact triNorm_add_le (X - Y) (Y - Z)
theorem continuous_triNorm : Continuous (triNorm : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  rw [show (triNorm : Matrix (Fin n) (Fin n) ℝ → ℝ) = fun X ↦
    Real.sqrt (∑ p : TauCeti.upperTriangle n, X p.1.1 p.1.2 ^ 2) from
      funext fun X ↦ by rw [triNorm_def, triNormSq_def]]; fun_prop

/-- Squared weighted joint norm $\delta^2 \eta^2 + \sum_{1 \le i \le j \le n} X_{ij}^2$. -/
def triDeltaNormSq (δ : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) : ℝ :=
  δ ^ 2 * η ^ 2 + triNormSq X
theorem triDeltaNormSq_def (δ : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) :
    triDeltaNormSq δ X η = δ ^ 2 * η ^ 2 + triNormSq X := by rfl
theorem triDeltaNormSq_nonneg (δ : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) :
    0 ≤ triDeltaNormSq δ X η :=
  add_nonneg (mul_nonneg (sq_nonneg δ) (sq_nonneg η)) (triNormSq_nonneg X)

/-- Weighted joint norm $\|(X, \eta)\|_{\triangle, \delta}$ (Definition 1). -/
noncomputable def triDeltaNorm (δ : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) : ℝ :=
  Real.sqrt (triDeltaNormSq δ X η)
theorem triDeltaNorm_def (δ : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) :
    triDeltaNorm δ X η = Real.sqrt (triDeltaNormSq δ X η) := by rfl
theorem triDeltaNorm_nonneg (δ : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) :
    0 ≤ triDeltaNorm δ X η := Real.sqrt_nonneg _
theorem sq_triDeltaNorm (δ : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) :
    triDeltaNorm δ X η ^ 2 = δ ^ 2 * η ^ 2 + triNormSq X :=
  Real.sq_sqrt (triDeltaNormSq_nonneg δ X η)
theorem triDeltaNorm_eq_sqrt_triNorm_sq (δ : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) :
    triDeltaNorm δ X η = Real.sqrt (δ ^ 2 * η ^ 2 + triNorm X ^ 2) := by
  rw [triDeltaNorm_def, triDeltaNormSq_def, sq_triNorm]
theorem triNorm_le_triDeltaNorm (δ : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) :
    triNorm X ≤ triDeltaNorm δ X η := by
  rw [triNorm_def, triDeltaNorm_def, triDeltaNormSq_def]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg (sq_nonneg δ) (sq_nonneg η)))
theorem continuous_triDeltaNorm (δ : ℝ) :
    Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × ℝ ↦ triDeltaNorm δ p.1 p.2) := by
  have hsq : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × ℝ ↦
      δ ^ 2 * p.2 ^ 2 + triNorm p.1 ^ 2) :=
    (continuous_const.mul (continuous_snd.pow 2)).add
      ((continuous_triNorm.comp continuous_fst).pow 2)
  simpa [triDeltaNorm_eq_sqrt_triNorm_sq] using hsq.sqrt

/-- Set diameter $\mathrm{diam}(\mathcal{X})$ with respect to $\|\cdot\|_\triangle$. -/
noncomputable def triDiam (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)) : ℝ :=
  sSup ((fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
    triNorm (p.1 - p.2)) '' (𝒳 ×ˢ 𝒳))
theorem triDiam_def (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)) :
    triDiam 𝒳 = sSup ((fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      triNorm (p.1 - p.2)) '' (𝒳 ×ˢ 𝒳)) := by rfl
theorem triDiam_nonneg (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)) : 0 ≤ triDiam 𝒳 := by
  rw [triDiam_def]; exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ triNorm_nonneg _

/-- Set diameter $\mathrm{diam}(P)$ with respect to $\|\cdot\|_{\triangle, \delta}$. -/
noncomputable def triDeltaDiam (δ : ℝ) (P : Set (Matrix (Fin n) (Fin n) ℝ × ℝ)) : ℝ :=
  sSup ((fun p : (Matrix (Fin n) (Fin n) ℝ × ℝ) × (Matrix (Fin n) (Fin n) ℝ × ℝ) ↦
    triDeltaNorm δ (p.1.1 - p.2.1) (p.1.2 - p.2.2)) '' (P ×ˢ P))
theorem triDeltaDiam_def (δ : ℝ) (P : Set (Matrix (Fin n) (Fin n) ℝ × ℝ)) :
    triDeltaDiam δ P =
      sSup ((fun p : (Matrix (Fin n) (Fin n) ℝ × ℝ) × (Matrix (Fin n) (Fin n) ℝ × ℝ) ↦
        triDeltaNorm δ (p.1.1 - p.2.1) (p.1.2 - p.2.2)) '' (P ×ˢ P)) := by rfl
theorem triDeltaDiam_nonneg (δ : ℝ) (P : Set (Matrix (Fin n) (Fin n) ℝ × ℝ)) :
    0 ≤ triDeltaDiam δ P := by
  rw [triDeltaDiam_def]; exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ triDeltaNorm_nonneg _ _ _

/-- For symmetric $A \in \mathbb{S}^n$, each row's squared $L^2$ norm is at most
$\|A\|_\triangle^2$. -/
theorem sum_row_sq_le_triNormSq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (i : Fin n) :
    (∑ j : Fin n, A i j ^ 2) ≤ triNormSq A := by
  let f : Fin n → TauCeti.upperTriangle n := fun j ↦
    if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩
  let g : TauCeti.upperTriangle n → ℝ := fun p ↦ A p.1.1 p.1.2 ^ 2
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
    dsimp [f] at h; split_ifs at h with h1 h2 h2
    · exact (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).2
    · simp only [Subtype.mk.injEq, Prod.mk.injEq] at h; exact h.2.trans h.1
    · simp only [Subtype.mk.injEq, Prod.mk.injEq] at h; exact h.1.trans h.2
    · exact (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).1
  have hval : ∀ j : Fin n, A i j ^ 2 = g (f j) := fun j ↦ by
    dsimp [f, g]; split_ifs with h
    · rfl
    · rw [show A j i = A i j by simpa [transpose_apply] using congr_fun (congr_fun hA i) j]
  calc
    (∑ j : Fin n, A i j ^ 2) = ∑ j : Fin n, g (f j) := Finset.sum_congr rfl fun j _ ↦ hval j
    _ = ∑ p ∈ Finset.univ.image f, g p := (Finset.sum_image fun a _ b _ h ↦ hf_inj h).symm
    _ ≤ ∑ p : TauCeti.upperTriangle n, g p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- **Lemma 3**: For $A \in \mathbb{S}^n$, $b \in \mathbb{R}^n$, and
$\alpha \ge 0$, $\|A\|_\triangle \le \alpha$ implies
$-\alpha \|b\|_2 \mathbf{1} \preceq A b \preceq \alpha \|b\|_2 \mathbf{1}$. -/
theorem lemma_tri_norm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (b : Fin n → ℝ)
    {α : ℝ} (hα : 0 ≤ α) (hnorm : triNorm A ≤ α) :
    -(α * l2Norm b) • (1 : Fin n → ℝ) ≤ A *ᵥ b ∧
      A *ᵥ b ≤ (α * l2Norm b) • (1 : Fin n → ℝ) := by
  have hbound : ∀ i : Fin n, |(A *ᵥ b) i| ≤ α * l2Norm b := fun i ↦ by
    have hcs : ((A *ᵥ b) i) ^ 2 ≤ (∑ j : Fin n, A i j ^ 2) * (∑ j : Fin n, b j ^ 2) := by
      simpa [mulVec, dotProduct] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun j ↦ A i j) b
    have hrow : (∑ j : Fin n, A i j ^ 2) ≤ α ^ 2 :=
      (sum_row_sq_le_triNormSq hA i).trans <| (sq_triNorm A).symm.trans_le <|
        sq_le_sq.mpr (by rwa [abs_of_nonneg (triNorm_nonneg A), abs_of_nonneg hα])
    have hprod : ((A *ᵥ b) i) ^ 2 ≤ (α * l2Norm b) ^ 2 :=
      hcs.trans <| (mul_le_mul_of_nonneg_right hrow
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (by rw [mul_pow, sq_l2Norm])
    have habs := sq_le_sq.mp hprod
    rwa [abs_of_nonneg (mul_nonneg hα (l2Norm_nonneg b))] at habs
  exact ⟨fun i ↦ by simpa using (abs_le.mp (hbound i)).1,
    fun i ↦ by simpa using (abs_le.mp (hbound i)).2⟩

end TriangularNorms

/-! ### 4. PSD Nonnegative Cone, Uncertainty Set $\mathcal{X}_\alpha$, and Assumptions 1--3 -/

section Assumptions
variable {n : ℕ}

/-- The cone $\mathbb{S}_+^n \cap \mathbb{R}_+^{n \times n}$ of PSD nonnegative matrices. -/
def psdNonnegCone (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | X.PosSemidef ∧ ∀ i j, 0 ≤ X i j}
theorem psdNonnegCone_def (n : ℕ) :
    psdNonnegCone n = {X | X.PosSemidef ∧ ∀ i j, 0 ≤ X i j} := by rfl
@[simp] theorem mem_psdNonnegCone {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ psdNonnegCone n ↔ X.PosSemidef ∧ ∀ i j, 0 ≤ X i j := Iff.rfl

private lemma posSemidef_smul_nonneg {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : (c • X).PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg
    (by
      ext i j; change c * X j i = c * X i j
      have hsymm : X j i = X i j := by
        simpa [transpose_apply] using congr_fun (congr_fun hX.isHermitian i) j
      rw [hsymm])
    fun x ↦ by
      simp only [star_trivial, smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg hc (by simpa using hX.dotProduct_mulVec_nonneg x)

private lemma smul_mem_psdNonnegCone {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ psdNonnegCone n)
    {c : ℝ} (hc : 0 ≤ c) : c • X ∈ psdNonnegCone n :=
  ⟨posSemidef_smul_nonneg hX.1 hc, fun i j ↦ mul_nonneg hc (hX.2 i j)⟩

/-- Every rooted-tree `Optimization.linDistFlowMatrix` with $w \ge 0$ lies in `psdNonnegCone n`. -/
theorem linDistFlowMatrix_mem_psdNonnegCone (parent : Fin n → Option (Fin n))
    (hacc : ∀ j : Fin n, Acc (fun i k ↦ parent k = some i) j)
    {w : Fin n → ℝ} (hw : ∀ k : Fin n, 0 ≤ w k) :
    linDistFlowMatrix parent hacc w ∈ psdNonnegCone n :=
  ⟨posSemidef_linDistFlowMatrix parent hacc hw, linDistFlowMatrix_nonneg parent hacc hw⟩

/-- The cone $\mathbb{S}_+^n \cap \mathbb{R}_+^{n \times n}$ is convex. -/
theorem convex_psdNonnegCone (n : ℕ) : Convex ℝ (psdNonnegCone n) :=
  fun _ hX _ hY _ _ ha hb _ ↦
    ⟨(posSemidef_smul_nonneg hX.1 ha).add (posSemidef_smul_nonneg hY.1 hb),
      fun i j ↦ add_nonneg (mul_nonneg ha (hX.2 i j)) (mul_nonneg hb (hY.2 i j))⟩

/-- The cone $\mathbb{S}_+^n \cap \mathbb{R}_+^{n \times n}$ is closed. -/
theorem isClosed_psdNonnegCone (n : ℕ) : IsClosed (psdNonnegCone n) := by
  have heq : psdNonnegCone n =
      (⋂ i : Fin n, ⋂ j : Fin n, {X : Matrix (Fin n) (Fin n) ℝ | X j i = X i j}) ∩
      (⋂ x : Fin n → ℝ, {X : Matrix (Fin n) (Fin n) ℝ | 0 ≤ x ⬝ᵥ (X *ᵥ x)}) ∩
      (⋂ i : Fin n, ⋂ j : Fin n, {X : Matrix (Fin n) (Fin n) ℝ | 0 ≤ X i j}) := by
    ext X; simp only [mem_psdNonnegCone, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hpsd, hnn⟩ ↦ ⟨⟨fun i j ↦ by
        simpa [transpose_apply] using congr_fun (congr_fun hpsd.isHermitian i) j,
        fun x ↦ by simpa using hpsd.dotProduct_mulVec_nonneg x⟩, hnn⟩,
      fun ⟨⟨hsymm, hquad⟩, hnn⟩ ↦ ⟨PosSemidef.of_dotProduct_mulVec_nonneg
        (by ext i j; simpa [transpose_apply] using hsymm i j)
        (fun x ↦ by simpa using hquad x), hnn⟩⟩
  rw [heq]
  refine ((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq ((continuous_apply i).comp (continuous_apply j))
      ((continuous_apply j).comp (continuous_apply i))).inter
    (isClosed_iInter fun x ↦ isClosed_le continuous_const ?_)).inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i)))
  simp only [dotProduct, mulVec]; fun_prop

/-- Model uncertainty set $\mathcal{X}_\alpha$ from Section III.B. -/
def uncertaintySetAlpha (Xstar : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X ∈ psdNonnegCone n |
    triNorm (X - Xstar) ≤ α * triNorm Xstar ∧ ∀ i j : Fin n, X i j ≤ X i i}
theorem uncertaintySetAlpha_def (Xstar : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    uncertaintySetAlpha Xstar α =
      {X ∈ psdNonnegCone n |
        triNorm (X - Xstar) ≤ α * triNorm Xstar ∧ ∀ i j : Fin n, X i j ≤ X i i} := by rfl
@[simp] theorem mem_uncertaintySetAlpha {Xstar X : Matrix (Fin n) (Fin n) ℝ} {α : ℝ} :
    X ∈ uncertaintySetAlpha Xstar α ↔
      X ∈ psdNonnegCone n ∧
        triNorm (X - Xstar) ≤ α * triNorm Xstar ∧ ∀ i j : Fin n, X i j ≤ X i i := Iff.rfl

/-- $X^\star \in \mathcal{X}_\alpha$ for $\alpha \ge 0$ when $X^\star \in \mathrm{psdNonnegCone}$
is row diagonally maximal. -/
theorem self_mem_uncertaintySetAlpha {Xstar : Matrix (Fin n) (Fin n) ℝ}
    (hcone : Xstar ∈ psdNonnegCone n) (hdiag : ∀ i j : Fin n, Xstar i j ≤ Xstar i i)
    {α : ℝ} (hα : 0 ≤ α) : Xstar ∈ uncertaintySetAlpha Xstar α :=
  ⟨hcone, by rw [sub_self, triNorm_zero]; exact mul_nonneg hα (triNorm_nonneg Xstar), hdiag⟩

/-- Every rooted-tree `Optimization.linDistFlowMatrix` with $x \ge 0$ lies in its own
$\mathcal{X}_\alpha$ for $\alpha \ge 0$. -/
theorem linDistFlowMatrix_mem_uncertaintySetAlpha (parent : Fin n → Option (Fin n))
    (hacc : ∀ j : Fin n, Acc (fun i k ↦ parent k = some i) j)
    {x : Fin n → ℝ} (hx : ∀ k : Fin n, 0 ≤ x k) {α : ℝ} (hα : 0 ≤ α) :
    linDistFlowMatrix parent hacc x ∈
      uncertaintySetAlpha (linDistFlowMatrix parent hacc x) α :=
  self_mem_uncertaintySetAlpha (linDistFlowMatrix_mem_psdNonnegCone parent hacc hx)
    (linDistFlowMatrix_le_diag parent hacc hx) hα

private lemma abs_apply_le_triNorm_of_le {A : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n}
    (hij : i ≤ j) : |A i j| ≤ triNorm A := by
  rw [← Real.sqrt_sq_eq_abs, triNorm_def, triNormSq_def]
  exact Real.sqrt_le_sqrt <| Finset.single_le_sum
    (f := fun p : TauCeti.upperTriangle n ↦ A p.1.1 p.1.2 ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ (⟨(i, j), hij⟩ : TauCeti.upperTriangle n))

private lemma triNorm_sub_le_of_mem_uncertaintySetAlpha {Xstar X Y : Matrix (Fin n) (Fin n) ℝ}
    {α : ℝ} (hX : X ∈ uncertaintySetAlpha Xstar α) (hY : Y ∈ uncertaintySetAlpha Xstar α) :
    triNorm (X - Y) ≤ 2 * α * triNorm Xstar :=
  (triNorm_sub_le X Xstar Y).trans <| by
    rw [triNorm_sub_comm Xstar Y]; linarith [hX.2.1, hY.2.1]

/-- For any dimension $n$, `uncertaintySetAlpha Xstar α` is compact. -/
theorem isCompact_uncertaintySetAlpha (Xstar : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    IsCompact (uncertaintySetAlpha Xstar α) := by
  have hclosed : IsClosed (uncertaintySetAlpha Xstar α) := by
    have heq : uncertaintySetAlpha Xstar α =
        psdNonnegCone n ∩
        {X : Matrix (Fin n) (Fin n) ℝ | triNorm (X - Xstar) ≤ α * triNorm Xstar} ∩
        (⋂ i : Fin n, ⋂ j : Fin n, {X : Matrix (Fin n) (Fin n) ℝ | X i j ≤ X i i}) := by
      ext X; simp only [mem_uncertaintySetAlpha, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq]; tauto
    rw [heq]
    exact ((isClosed_psdNonnegCone n).inter
      (isClosed_le (continuous_triNorm.comp (continuous_id.sub continuous_const))
        continuous_const)).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le ((continuous_apply j).comp (continuous_apply i))
          ((continuous_apply i).comp (continuous_apply i)))
  let C : ℝ := max 0 (α * triNorm Xstar) + ∑ i : Fin n, ∑ j : Fin n, |Xstar i j|
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc (a := -C) (b := C))
    hclosed fun X hX i _ j _ ↦ ?_
  have hbound_le : ∀ a b : Fin n, a ≤ b → |X a b| ≤ C := fun a b hab ↦ by
    have hdiff := (abs_apply_le_triNorm_of_le (A := X - Xstar) hab).trans hX.2.1
    rw [Matrix.sub_apply] at hdiff
    have htri : |X a b| ≤ |X a b - Xstar a b| + |Xstar a b| := by
      simpa using abs_add_le (X a b - Xstar a b) (Xstar a b)
    have hentry : |Xstar a b| ≤ ∑ u : Fin n, ∑ v : Fin n, |Xstar u v| :=
      (Finset.single_le_sum (f := fun v : Fin n ↦ |Xstar a v|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ b)).trans (Finset.single_le_sum
        (f := fun u : Fin n ↦ ∑ v : Fin n, |Xstar u v|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a))
    dsimp [C]; linarith [le_max_right (0 : ℝ) (α * triNorm Xstar)]
  refine abs_le.mp ?_
  rcases le_total i j with hij | hji
  · exact hbound_le i j hij
  · have hsymm : X i j = X j i := by
      simpa [transpose_apply] using congr_fun (congr_fun hX.1.1.isHermitian j) i
    rw [hsymm]; exact hbound_le j i hji

/-- For any dimension $n$, `uncertaintySetAlpha Xstar α` is convex. -/
theorem convex_uncertaintySetAlpha (Xstar : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    Convex ℝ (uncertaintySetAlpha Xstar α) := by
  intro X hX Y hY a b ha hb hab
  refine ⟨convex_psdNonnegCone n hX.1 hY.1 ha hb hab, ?_, fun i j ↦ ?_⟩
  · have hsub : a • X + b • Y - Xstar = a • (X - Xstar) + b • (Y - Xstar) := by
      ext i j; change a * X i j + b * Y i j - Xstar i j =
        a * (X i j - Xstar i j) + b * (Y i j - Xstar i j)
      linear_combination Xstar i j * hab
    rw [hsub]
    refine (triNorm_add_le _ _).trans ?_
    rw [triNorm_smul, triNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hle := add_le_add (mul_le_mul_of_nonneg_left hX.2.1 ha)
      (mul_le_mul_of_nonneg_left hY.2.1 hb)
    rwa [← add_mul, hab, one_mul] at hle
  · change a * X i j + b * Y i j ≤ a * X i i + b * Y i i
    exact add_le_add (mul_le_mul_of_nonneg_left (hX.2.2 i j) ha)
      (mul_le_mul_of_nonneg_left (hY.2.2 i j) hb)

/-- Upper bound $\mathrm{diam}(\mathcal{X}_\alpha) \le 2\alpha \|X^\star\|_\triangle$ for
$\alpha \ge 0$. -/
theorem triDiam_uncertaintySetAlpha_le {Xstar : Matrix (Fin n) (Fin n) ℝ} {α : ℝ} (hα : 0 ≤ α) :
    triDiam (uncertaintySetAlpha Xstar α) ≤ 2 * α * triNorm Xstar := by
  rw [triDiam_def]
  by_cases hne : ((fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      triNorm (p.1 - p.2)) ''
        (uncertaintySetAlpha Xstar α ×ˢ uncertaintySetAlpha Xstar α)).Nonempty
  · exact csSup_le hne fun _ ⟨⟨_, _⟩, ⟨hX, hY⟩, h⟩ ↦
      h ▸ triNorm_sub_le_of_mem_uncertaintySetAlpha hX hY
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact mul_nonneg (mul_nonneg zero_le_two hα) (triNorm_nonneg Xstar)

/-- Exact diameter $\mathrm{diam}(\mathcal{X}_\alpha) = 2\alpha \|X^\star\|_\triangle$ for
$0 \le \alpha \le 1$, attained by $(1 \pm \alpha) X^\star \in \mathcal{X}_\alpha$. -/
theorem triDiam_uncertaintySetAlpha_eq {Xstar : Matrix (Fin n) (Fin n) ℝ}
    (hcone : Xstar ∈ psdNonnegCone n) (hdiag : ∀ i j : Fin n, Xstar i j ≤ Xstar i i)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    triDiam (uncertaintySetAlpha Xstar α) = 2 * α * triNorm Xstar := by
  refine le_antisymm (triDiam_uncertaintySetAlpha_le hα0) ?_
  have hscale : ∀ c : ℝ, 0 ≤ c → |c - 1| ≤ α → c • Xstar ∈ uncertaintySetAlpha Xstar α :=
    fun c hc0 hcα ↦ ⟨smul_mem_psdNonnegCone hcone hc0, by
      rw [show c • Xstar - Xstar = (c - 1) • Xstar by rw [sub_smul, one_smul], triNorm_smul]
      exact mul_le_mul_of_nonneg_right hcα (triNorm_nonneg Xstar),
      fun i j ↦ mul_le_mul_of_nonneg_left (hdiag i j) hc0⟩
  have hplus := hscale (1 + α) (by linarith) (by rw [add_sub_cancel_left, abs_of_nonneg hα0])
  have hminus := hscale (1 - α) (by linarith)
    (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hα0])
  have hbdd : BddAbove ((fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      triNorm (p.1 - p.2)) '' (uncertaintySetAlpha Xstar α ×ˢ uncertaintySetAlpha Xstar α)) :=
    ⟨2 * α * triNorm Xstar, fun _ ⟨⟨_, _⟩, ⟨hX, hY⟩, h⟩ ↦
      h ▸ triNorm_sub_le_of_mem_uncertaintySetAlpha hX hY⟩
  rw [triDiam_def]
  have hle := le_csSup hbdd (Set.mem_image_of_mem _ (Set.mk_mem_prod hplus hminus))
  rw [show (1 + α) • Xstar - (1 - α) • Xstar = (2 * α) • Xstar by rw [← sub_smul]; congr 1; ring,
    triNorm_smul, abs_of_nonneg (mul_nonneg zero_le_two hα0)] at hle
  simpa [mul_assoc] using hle

/-- Sharpness counterexample for $\alpha > 1$: on a 1-bus radial tree ($n = 1$) with branch
reactance $1/2$ ($X^\star_{00} = 1$), $\mathrm{diam}(\mathcal{X}_2) = 3 \ne
2 \cdot 2 \cdot \|X^\star\|_\triangle = 4$. -/
theorem not_triDiam_uncertaintySetAlpha_eq_of_gt_one_counterexample :
    let parent : Fin 1 → Option (Fin 1) := fun _ ↦ none
    let hacc : ∀ j : Fin 1, Acc (fun i k ↦ parent k = some i) j :=
      fun j ↦ Acc.intro j fun _ h ↦ absurd h (by simp [parent])
    let Xstar : Matrix (Fin 1) (Fin 1) ℝ := linDistFlowMatrix parent hacc (fun _ ↦ (1 / 2 : ℝ))
    Xstar ∈ psdNonnegCone 1 ∧ Xstar.PosDef ∧ (∀ i j : Fin 1, Xstar i j ≤ Xstar i i) ∧
      triDiam (uncertaintySetAlpha Xstar 2) = 3 ∧
      triDiam (uncertaintySetAlpha Xstar 2) ≠ 2 * 2 * triNorm Xstar := by
  intro parent hacc Xstar
  have hX00 : Xstar 0 0 = 1 := by
    rw [show Xstar 0 0 = 2 * ∑ k ∈ treeAncestors parent hacc 0 ∩ treeAncestors parent hacc 0,
      (1 / 2 : ℝ) from linDistFlowMatrix_apply parent hacc _ 0 0,
      treeAncestors_eq_of_parent_none hacc (i := (0 : Fin 1)) rfl]; norm_num
  have htri_eq : ∀ A : Matrix (Fin 1) (Fin 1) ℝ, triNorm A = |A 0 0| := fun A ↦ by
    rw [triNorm_def, triNormSq_def, Fintype.sum_unique]; exact Real.sqrt_sq_eq_abs (A 0 0)
  have htriXstar : triNorm Xstar = 1 := by rw [htri_eq, hX00, abs_one]
  have hcone := linDistFlowMatrix_mem_psdNonnegCone parent hacc (w := fun _ ↦ (1 / 2 : ℝ))
    (fun _ ↦ by norm_num)
  have hpd := linDistFlowMatrix_posDef parent hacc (w := fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num)
  have hdiag := linDistFlowMatrix_le_diag parent hacc (w := fun _ ↦ (1 / 2 : ℝ))
    (fun _ ↦ by norm_num)
  have hmem_iff : ∀ X ∈ uncertaintySetAlpha Xstar 2, 0 ≤ X 0 0 ∧ X 0 0 ≤ 3 := fun X hX ↦ by
    have hle := hX.2.1; rw [htri_eq, htriXstar, Matrix.sub_apply, hX00] at hle
    exact ⟨hX.1.2 0 0, by linarith [(abs_le.mp hle).2]⟩
  have h0_mem : (0 : Matrix (Fin 1) (Fin 1) ℝ) ∈ uncertaintySetAlpha Xstar 2 :=
    ⟨⟨Matrix.PosSemidef.zero, fun _ _ ↦ le_rfl⟩,
      by rw [zero_sub, triNorm_neg, htriXstar]; norm_num, fun _ _ ↦ le_rfl⟩
  have h3_mem : ((3 : ℝ) • Xstar) ∈ uncertaintySetAlpha Xstar 2 :=
    ⟨smul_mem_psdNonnegCone hcone (by norm_num), by
      have hsub : (3 : ℝ) • Xstar - Xstar = (2 : ℝ) • Xstar := by
        ext i j; change 3 * Xstar i j - Xstar i j = 2 * Xstar i j; ring
      rw [hsub, triNorm_smul, abs_of_nonneg (by norm_num)],
      fun i j ↦ mul_le_mul_of_nonneg_left (hdiag i j) (by norm_num)⟩
  have hupper : ∀ x ∈ (fun p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ↦
      triNorm (p.1 - p.2)) '' (uncertaintySetAlpha Xstar 2 ×ˢ uncertaintySetAlpha Xstar 2),
      x ≤ 3 := by
    rintro _ ⟨⟨X, Y⟩, ⟨hX, hY⟩, rfl⟩
    dsimp only; rw [htri_eq, Matrix.sub_apply, abs_le]
    have hXb := hmem_iff X hX; have hYb := hmem_iff Y hY; constructor <;> linarith
  have hdiam : triDiam (uncertaintySetAlpha Xstar 2) = 3 := by
    rw [triDiam_def]
    refine le_antisymm
      (csSup_le ⟨_, Set.mem_image_of_mem _ (Set.mk_mem_prod h3_mem h0_mem)⟩ hupper) ?_
    have hle := le_csSup ⟨3, hupper⟩ (Set.mem_image_of_mem _ (Set.mk_mem_prod h3_mem h0_mem))
    rw [sub_zero, triNorm_smul, abs_of_nonneg (by norm_num), htriXstar] at hle; linarith
  exact ⟨hcone, hpd, hdiag, hdiam, by rw [hdiam, htriXstar]; norm_num⟩

/-- **Assumption 1**: Uniform bound $\eta^\star \in [0, \bar{\eta}]$ on
exogenous voltage increments $w(t) = v^{\mathrm{par}}(t+1) - v^{\mathrm{par}}(t)$. -/
def IsBoundedNoiseDiff (vpar : ℕ → Fin n → ℝ) (ηstar ηmax : ℝ) : Prop :=
  0 ≤ ηstar ∧ ηstar ≤ ηmax ∧ ∀ t : ℕ, ‖vpar (t + 1) - vpar t‖ ≤ ηstar
theorem isBoundedNoiseDiff_def (vpar : ℕ → Fin n → ℝ) (ηstar ηmax : ℝ) :
    IsBoundedNoiseDiff vpar ηstar ηmax =
      (0 ≤ ηstar ∧ ηstar ≤ ηmax ∧ ∀ t : ℕ, ‖vpar (t + 1) - vpar t‖ ≤ ηstar) := by rfl
@[simp] theorem isBoundedNoiseDiff_iff (vpar : ℕ → Fin n → ℝ) (ηstar ηmax : ℝ) :
    IsBoundedNoiseDiff vpar ηstar ηmax ↔
      0 ≤ ηstar ∧ ηstar ≤ ηmax ∧ ∀ t : ℕ, ‖vpar (t + 1) - vpar t‖ ≤ ηstar := Iff.rfl

/-- **Assumption 2**: Compact convex model set $\mathcal{X} \subseteq
\mathbb{S}_+^n \cap \mathbb{R}_+^{n \times n}$ containing $X^\star$. -/
def IsCompactConvexPsdModelSet (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ))
    (Xstar : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsCompact 𝒳 ∧ Convex ℝ 𝒳 ∧ 𝒳 ⊆ psdNonnegCone n ∧ Xstar ∈ 𝒳
theorem isCompactConvexPsdModelSet_def (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ))
    (Xstar : Matrix (Fin n) (Fin n) ℝ) : IsCompactConvexPsdModelSet 𝒳 Xstar =
      (IsCompact 𝒳 ∧ Convex ℝ 𝒳 ∧ 𝒳 ⊆ psdNonnegCone n ∧ Xstar ∈ 𝒳) := by rfl
@[simp] theorem isCompactConvexPsdModelSet_iff (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ))
    (Xstar : Matrix (Fin n) (Fin n) ℝ) : IsCompactConvexPsdModelSet 𝒳 Xstar ↔
      IsCompact 𝒳 ∧ Convex ℝ 𝒳 ∧ 𝒳 ⊆ psdNonnegCone n ∧ Xstar ∈ 𝒳 := Iff.rfl

/-- Every matrix in an uncertainty set satisfying Assumption 2 is symmetric. -/
theorem isSymm_of_mem_modelSet {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    {Xstar X : Matrix (Fin n) (Fin n) ℝ} (h𝒳 : IsCompactConvexPsdModelSet 𝒳 Xstar) (hX : X ∈ 𝒳) :
    X.IsSymm := ((isCompactConvexPsdModelSet_iff 𝒳 Xstar).mp h𝒳 |>.2.2.1 hX).1.isHermitian

/-- **Assumption 3**: Compact convex $\mathcal{V}^{\mathrm{par}}$
and margin $\epsilon > 0$ admitting feasible $q^c \in [\underline{q}, \overline{q}]$ with
$X q^c + v^{\mathrm{par}} \in [\underline{v} + (\bar{\eta} + \epsilon)\mathbf{1},
\overline{v} - (\bar{\eta} + \epsilon)\mathbf{1}]$. -/
def HasRobustFeasibleControl (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)) (𝒱par : Set (Fin n → ℝ))
    (vpar : ℕ → Fin n → ℝ) (qMin qMax vMin vMax : Fin n → ℝ) (ηmax ε : ℝ) : Prop :=
  IsCompact 𝒱par ∧ Convex ℝ 𝒱par ∧ (∀ t : ℕ, vpar t ∈ 𝒱par) ∧ 0 < ε ∧
    ∀ vp ∈ 𝒱par, ∀ X ∈ 𝒳, ∃ qc ∈ Set.Icc qMin qMax,
      X *ᵥ qc + vp ∈ Set.Icc (vMin + (ηmax + ε) • (1 : Fin n → ℝ))
        (vMax - (ηmax + ε) • (1 : Fin n → ℝ))
theorem hasRobustFeasibleControl_def (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ))
    (𝒱par : Set (Fin n → ℝ)) (vpar : ℕ → Fin n → ℝ) (qMin qMax vMin vMax : Fin n → ℝ)
    (ηmax ε : ℝ) : HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε =
      (IsCompact 𝒱par ∧ Convex ℝ 𝒱par ∧ (∀ t : ℕ, vpar t ∈ 𝒱par) ∧ 0 < ε ∧
        ∀ vp ∈ 𝒱par, ∀ X ∈ 𝒳, ∃ qc ∈ Set.Icc qMin qMax,
          X *ᵥ qc + vp ∈ Set.Icc (vMin + (ηmax + ε) • (1 : Fin n → ℝ))
            (vMax - (ηmax + ε) • (1 : Fin n → ℝ))) := by rfl
@[simp] theorem hasRobustFeasibleControl_iff (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ))
    (𝒱par : Set (Fin n → ℝ)) (vpar : ℕ → Fin n → ℝ) (qMin qMax vMin vMax : Fin n → ℝ)
    (ηmax ε : ℝ) : HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε ↔
      IsCompact 𝒱par ∧ Convex ℝ 𝒱par ∧ (∀ t : ℕ, vpar t ∈ 𝒱par) ∧ 0 < ε ∧
        ∀ vp ∈ 𝒱par, ∀ X ∈ 𝒳, ∃ qc ∈ Set.Icc qMin qMax,
          X *ᵥ qc + vp ∈ Set.Icc (vMin + (ηmax + ε) • (1 : Fin n → ℝ))
            (vMax - (ηmax + ε) • (1 : Fin n → ℝ)) := Iff.rfl
end Assumptions

end Papers.arxiv_2306_16674
