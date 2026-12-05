module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "A Block Coordinate Descent
   Method for Nonsmooth Composite Optimization under Orthogonality Constraints",
   arXiv:2304.03641v4, https://arxiv.org/abs/2304.03641. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.KroneckerGradient
public import PaperLib.Analysis.Matrix.StiefelCanonicalGrad
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Papers.arxiv_2304_03641.BlockUpdate
public import Papers.arxiv_2304_03641.PrincipalBlocks

import Mathlib.Analysis.Matrix.Order

/-!
# Composite Stiefel Optimization Model, Block Majorization, and Stiefel Normal Cones

This module formalizes Problem (1), Assumptions ($\mathbb{A}$sm-i)–($\mathbb{A}$sm-ii), the
application models of Section 1.1 and Appendix G.1, the block majorization inequalities of
Section 2, and the exact Euclidean Fréchet and limiting normal cones of $\mathrm{St}(n, r)$ from
Ganzhao Yuan, *"A Block Coordinate Descent Method for Nonsmooth Composite Optimization under
Orthogonality Constraints"* (`arXiv:2304.03641v4`).

## Main declarations

* `rowSepPenalty`, `complRowPenalty`, `rowSepPenalty_blockUpdate`: row-wise separable penalty
  $h(X) = \sum_i h'(X(i,:))$ (Assumption $\mathbb{A}$sm-ii) and its block-update decomposition
  $h(X^+) = h(V U_{\mathcal{B}}^\top X) + h(U_{\mathcal{B}^c}^\top X)$.
* `l0RowPenalty`, `l1RowPenalty`, `nonnegRowIndicator`: Section 1.1 / Assumption
  ($\mathbb{A}$sm-ii) / Appendix G.1 application penalties ($L_0$-SPCA, $L_1$-SPCA, and
  nonnegative PCA), together with `IsMatrixSemialgebraicEReal` bridges.
* `compositeObj`, `stiefelCompositeObj`: $F(X) = f(X) + h(X)$ and
  $\mathcal{F}(X) = F(X) + \mathcal{I}_{\mathrm{St}(n, r)}(X)$.
* `SmoothBlockMajorization`, `quadTraceSmoothObj`, `quadTraceSmoothObj_eq_taylor`,
  `smoothBlockMajorization_quadTraceSmoothObj_of_posSemidef`,
  `SmoothBlockMajorization.le_block_majorant`,
  `SmoothBlockMajorization.compositeObj_blockUpdate_le`: Assumption ($\mathbb{A}$sm-i) (`eq:ass`),
  quadratic trace instantiation $f(X) = \frac{1}{2}\mathrm{tr}(X^\top C X D)$ (Section 1
  footnote), and Section 2 majorization bounds (`L476–488`, `eq:maj:2`).
* `innerFrechetNormalCone_stiefelMatrixSet`, `innerLimitingNormalCone_stiefelMatrixSet`: exact
  equality of the Euclidean Fréchet and limiting normal cones to $\mathrm{St}(n, r)$ with
  `Matrix.stiefelNormalSubspace X`.

## Source correspondence

Corresponds to `iclr2026_conference.tex` (`arXiv:2304.03641v4`),
Sections 1, 1.1, 2, 4.2, and Appendix A.2–A.3, G.1:
* Section 1 (`\label{eq:main}`, `L261–263`; `\label{eq:ass}`, `L265–267`; footnote, `L268`),
  Section 4.2 (`L902`), and Appendix A.3 (`L1685`) -> `compositeObj`, `stiefelCompositeObj`,
  `SmoothBlockMajorization`, `quadTraceSmoothObj`, `quadTraceSmoothObj_eq_taylor`,
  `smoothBlockMajorization_quadTraceSmoothObj_of_posSemidef`.
* Section 1 (`L268`), Section 1.1 (`L334`, `L337`), and Appendix G.1 (`\label{eq:add:app}`,
  `L4027–4030`) -> `l0RowPenalty`, `l1RowPenalty`, `nonnegRowIndicator`.
* Section 2 (`L476–488`, `\label{eq:maj:2}`) -> `SmoothBlockMajorization.le_block_majorant`,
  `SmoothBlockMajorization.compositeObj_blockUpdate_le`, `rowSepPenalty_blockUpdate`.
* Appendix A.2 (`L1508–1510`) -> `innerFrechetNormalCone_stiefelMatrixSet`,
  `innerLimitingNormalCone_stiefelMatrixSet`.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology Kronecker

namespace Papers.arxiv_2304_03641

attribute [local instance] Matrix.frobeniusInnerProductSpace

/-! ### 1. Row-Wise Separable Penalties and Block-Update Decomposition -/

section RowSeparable

private lemma real_inner_eq_trace_transpose_mul {m p : ℕ}
    (A B : Matrix (Fin m) (Fin p) ℝ) :
    ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma finset_sum_ereal_ne_bot {ι : Type*} (s : Finset ι) {g : ι → EReal}
    (hg : ∀ i ∈ s, g i ≠ ⊥) : (∑ i ∈ s, g i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hg a (Finset.mem_insert_self a s), ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)⟩

private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

/-- Row-wise separable nonsmooth penalty $h(Z) = \sum_{i} h'(Z(i, :))$ (Assumption A-ii) on an
$m \times r$ matrix `Z`. -/
noncomputable def rowSepPenalty {m r : ℕ} (hRow : (Fin r → ℝ) → EReal)
    (Z : Matrix (Fin m) (Fin r) ℝ) : EReal :=
  ∑ i : Fin m, hRow (Z i)

/-- Definitional expansion of `rowSepPenalty`. -/
theorem rowSepPenalty_def {m r : ℕ} (hRow : (Fin r → ℝ) → EReal) (Z : Matrix (Fin m) (Fin r) ℝ) :
    rowSepPenalty hRow Z = ∑ i : Fin m, hRow (Z i) := by
  unfold rowSepPenalty; rfl

/-- If `hRow` never takes the value `⊥`, then `rowSepPenalty hRow Z ≠ ⊥` for every matrix `Z`. -/
theorem rowSepPenalty_ne_bot {m r : ℕ} {hRow : (Fin r → ℝ) → EReal} (hbot : ∀ v, hRow v ≠ ⊥)
    (Z : Matrix (Fin m) (Fin r) ℝ) :
    rowSepPenalty hRow Z ≠ ⊥ :=
  finset_sum_ereal_ne_bot Finset.univ fun i _ ↦ hbot (Z i)

/-- Complementary row penalty $\sum_{a \notin \mathrm{range}(B)} h'(X(a, :))$ on rows outside the
working set `B`. -/
noncomputable def complRowPenalty {n r k : ℕ} (hRow : (Fin r → ℝ) → EReal)
    (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n) : EReal :=
  ∑ a : Fin n with a ∉ Set.range B, hRow (X a)

/-- Definitional expansion of `complRowPenalty`. -/
theorem complRowPenalty_def {n r k : ℕ} (hRow : (Fin r → ℝ) → EReal)
    (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n) :
    complRowPenalty hRow X B = ∑ a : Fin n with a ∉ Set.range B, hRow (X a) := by
  unfold complRowPenalty; rfl

/-- Row-wise separability along a block update (`iclr2026_conference.tex:488`):
$h(X + U_{\mathcal{B}}(V - I_k)U_{\mathcal{B}}^\top X) =
h(V U_{\mathcal{B}}^\top X) + \sum_{a \notin \mathrm{range}(B)} h'(X(a,:))$. -/
theorem rowSepPenalty_blockUpdate {n r k : ℕ} (hRow : (Fin r → ℝ) → EReal)
    (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n) (V : Matrix (Fin k) (Fin k) ℝ) :
    rowSepPenalty hRow (blockUpdate X B V) =
      rowSepPenalty hRow (V * ((blockIndMat B)ᵀ * X)) + complRowPenalty hRow X B := by
  classical
  rw [rowSepPenalty_def, rowSepPenalty_def, complRowPenalty_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin n ↦ a ∈ Set.range B)]
  congr 1
  · have hfilt : Finset.univ.filter (fun a : Fin n ↦ a ∈ Set.range B) = Finset.univ.image B := by
      ext a; simp
    rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ B.injective h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    ext j
    exact blockUpdate_apply_mem X B V i j
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hnot : a ∉ Set.range B := (Finset.mem_filter.mp ha).2
    congr 1
    ext j
    exact blockUpdate_apply_notMem X B V hnot j

/-- Specialization of `rowSepPenalty_blockUpdate` at `V = 1`:
$h(X) = h(U_{\mathcal{B}}^\top X) + \sum_{a \notin \mathrm{range}(B)} h'(X(a,:))$. -/
theorem rowSepPenalty_eq_block_add_compl {n r k : ℕ} (hRow : (Fin r → ℝ) → EReal)
    (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n) :
    rowSepPenalty hRow X =
      rowSepPenalty hRow ((blockIndMat B)ᵀ * X) + complRowPenalty hRow X B := by
  simpa only [blockUpdate_one, Matrix.one_mul] using rowSepPenalty_blockUpdate hRow X B 1

end RowSeparable

/-! ### 2. Application Penalties (Section 1.1, Assumption ($\mathbb{A}$sm-ii), Appendix G.1) -/

section Applications

/-- Row-wise $\ell_0$ penalty $h'(z) = \lambda \|z\|_0$ used in $L_0$-SPCA
(Section 1.1, `iclr2026_conference.tex:334`). -/
noncomputable def l0RowPenalty {r : ℕ} (lam : ℝ) (z : Fin r → ℝ) : EReal :=
  ((lam * ∑ j : Fin r, if z j = 0 then (0 : ℝ) else 1 : ℝ) : EReal)

/-- Definitional expansion of `l0RowPenalty`. -/
theorem l0RowPenalty_def {r : ℕ} (lam : ℝ) (z : Fin r → ℝ) :
    l0RowPenalty lam z = ((lam * ∑ j : Fin r, if z j = 0 then (0 : ℝ) else 1 : ℝ) : EReal) := by
  unfold l0RowPenalty; rfl

@[simp]
theorem l0RowPenalty_ne_bot {r : ℕ} (lam : ℝ) (z : Fin r → ℝ) : l0RowPenalty lam z ≠ ⊥ :=
  EReal.coe_ne_bot _

@[simp]
theorem l0RowPenalty_ne_top {r : ℕ} (lam : ℝ) (z : Fin r → ℝ) : l0RowPenalty lam z ≠ ⊤ :=
  EReal.coe_ne_top _

/-- `rowSepPenalty (l0RowPenalty lam)` matches the entrywise $\ell_0$ norm $\lambda \|X\|_0$. -/
theorem rowSepPenalty_l0RowPenalty_eq {n r : ℕ} (lam : ℝ) (X : Matrix (Fin n) (Fin r) ℝ) :
    rowSepPenalty (l0RowPenalty lam) X =
      ((lam * ∑ i : Fin n, ∑ j : Fin r, if X i j = 0 then (0 : ℝ) else 1 : ℝ) : EReal) := by
  rw [rowSepPenalty_def, Finset.mul_sum, coe_finset_sum_ereal]
  simp only [l0RowPenalty_def]

/-- `rowSepPenalty (l0RowPenalty lam)` is matrix-semialgebraic. -/
theorem isMatrixSemialgebraicEReal_rowSepPenalty_l0 {n r : ℕ} (lam : ℝ) :
    IsMatrixSemialgebraicEReal
      (rowSepPenalty (l0RowPenalty lam) : Matrix (Fin n) (Fin r) ℝ → EReal) := by
  convert isMatrixSemialgebraicEReal_entryL0 (n := n) (r := r) lam using 1
  ext X
  exact rowSepPenalty_l0RowPenalty_eq lam X

/-- Row-wise $\ell_1$ penalty $h'(z) = \lambda \|z\|_1$ used in $L_1$-SPCA
(Section 1.1, `iclr2026_conference.tex:337`). -/
noncomputable def l1RowPenalty {r : ℕ} (lam : ℝ) (z : Fin r → ℝ) : EReal :=
  ((lam * ∑ j : Fin r, |z j| : ℝ) : EReal)

/-- Definitional expansion of `l1RowPenalty`. -/
theorem l1RowPenalty_def {r : ℕ} (lam : ℝ) (z : Fin r → ℝ) :
    l1RowPenalty lam z = ((lam * ∑ j : Fin r, |z j| : ℝ) : EReal) := by
  unfold l1RowPenalty; rfl

@[simp]
theorem l1RowPenalty_ne_bot {r : ℕ} (lam : ℝ) (z : Fin r → ℝ) : l1RowPenalty lam z ≠ ⊥ :=
  EReal.coe_ne_bot _

@[simp]
theorem l1RowPenalty_ne_top {r : ℕ} (lam : ℝ) (z : Fin r → ℝ) : l1RowPenalty lam z ≠ ⊤ :=
  EReal.coe_ne_top _

/-- `rowSepPenalty (l1RowPenalty lam)` matches the entrywise $\ell_1$ norm $\lambda \|X\|_1$. -/
theorem rowSepPenalty_l1RowPenalty_eq {n r : ℕ} (lam : ℝ) (X : Matrix (Fin n) (Fin r) ℝ) :
    rowSepPenalty (l1RowPenalty lam) X =
      ((lam * ∑ i : Fin n, ∑ j : Fin r, |X i j| : ℝ) : EReal) := by
  rw [rowSepPenalty_def, Finset.mul_sum, coe_finset_sum_ereal]
  simp only [l1RowPenalty_def]

/-- `rowSepPenalty (l1RowPenalty lam)` is matrix-semialgebraic. -/
theorem isMatrixSemialgebraicEReal_rowSepPenalty_l1 {n r : ℕ} (lam : ℝ) :
    IsMatrixSemialgebraicEReal
      (rowSepPenalty (l1RowPenalty lam) : Matrix (Fin n) (Fin r) ℝ → EReal) := by
  convert isMatrixSemialgebraicEReal_entryL1 (n := n) (r := r) lam using 1
  ext X
  exact rowSepPenalty_l1RowPenalty_eq lam X

/-- Row-wise nonnegativity indicator $h'(z) = \mathcal{I}_{\ge 0}(z)$ used in Nonnegative PCA
(Assumption ($\mathbb{A}$sm-ii), `iclr2026_conference.tex:268`; Appendix G.1, `L4027–4030`). -/
noncomputable def nonnegRowIndicator {r : ℕ} : (Fin r → ℝ) → EReal :=
  VariationalAnalysis.charIndicator {z : Fin r → ℝ | ∀ j, 0 ≤ z j}

/-- Definitional expansion of `nonnegRowIndicator`. -/
theorem nonnegRowIndicator_def {r : ℕ} :
    nonnegRowIndicator (r := r) =
      VariationalAnalysis.charIndicator {z : Fin r → ℝ | ∀ j, 0 ≤ z j} := by
  unfold nonnegRowIndicator; rfl

@[simp]
theorem nonnegRowIndicator_ne_bot {r : ℕ} (z : Fin r → ℝ) : nonnegRowIndicator z ≠ ⊥ :=
  VariationalAnalysis.charIndicator_ne_bot _ _

/-- `rowSepPenalty nonnegRowIndicator` equals the indicator of entrywise nonnegativity. -/
theorem rowSepPenalty_nonnegRowIndicator_eq {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) :
    rowSepPenalty nonnegRowIndicator X =
      VariationalAnalysis.charIndicator {Y : Matrix (Fin n) (Fin r) ℝ | ∀ i j, 0 ≤ Y i j} X := by
  by_cases hX : ∀ i j, 0 ≤ X i j
  · have hrow : ∀ i : Fin n, nonnegRowIndicator (X i) = 0 := fun i ↦ by
      rw [nonnegRowIndicator_def]
      exact VariationalAnalysis.charIndicator_of_mem (hX i)
    rw [rowSepPenalty_def, VariationalAnalysis.charIndicator_of_mem hX]
    simp [hrow]
  · push Not at hX
    obtain ⟨i₀, j₀, hij⟩ := hX
    have hnot : ¬ ∀ j, 0 ≤ X i₀ j := fun h ↦ not_le.mpr hij (h j₀)
    have hnotX : X ∉ {Y : Matrix (Fin n) (Fin r) ℝ | ∀ i j, 0 ≤ Y i j} :=
      fun h ↦ not_le.mpr hij (h i₀ j₀)
    rw [rowSepPenalty_def, VariationalAnalysis.charIndicator_of_notMem hnotX,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      nonnegRowIndicator_def, VariationalAnalysis.charIndicator_of_notMem hnot,
      EReal.top_add_of_ne_bot]
    exact finset_sum_ereal_ne_bot _ fun i _ ↦ nonnegRowIndicator_ne_bot (X i)

/-- `rowSepPenalty nonnegRowIndicator` is matrix-semialgebraic. -/
theorem isMatrixSemialgebraicEReal_rowSepPenalty_nonneg (n r : ℕ) :
    IsMatrixSemialgebraicEReal
      (rowSepPenalty nonnegRowIndicator : Matrix (Fin n) (Fin r) ℝ → EReal) := by
  convert isMatrixSemialgebraicEReal_nonnegIndicator n r using 1
  ext X
  exact rowSepPenalty_nonnegRowIndicator_eq X

end Applications

/-! ### 3. Composite Objective, Assumption ($\mathbb{A}$sm-i), and Block Majorization -/

section CompositeAndMajorization

/-- Unconstrained composite objective $F(X) = f(X) + h(X)$ (`eq:main`,
`iclr2026_conference.tex:261–263`). -/
noncomputable def compositeObj {n r : ℕ} (f : Matrix (Fin n) (Fin r) ℝ → ℝ)
    (hRow : (Fin r → ℝ) → EReal) (X : Matrix (Fin n) (Fin r) ℝ) : EReal :=
  (f X : EReal) + rowSepPenalty hRow X

/-- Definitional expansion of `compositeObj`. -/
theorem compositeObj_def {n r : ℕ} (f : Matrix (Fin n) (Fin r) ℝ → ℝ)
    (hRow : (Fin r → ℝ) → EReal) (X : Matrix (Fin n) (Fin r) ℝ) :
    compositeObj f hRow X = (f X : EReal) + rowSepPenalty hRow X := by
  unfold compositeObj; rfl

/-- Stiefel-constrained composite objective
$\mathcal{F}(X) = F(X) + \mathcal{I}_{\mathrm{St}(n, r)}(X)$
(`iclr2026_conference.tex:902`, `1685`). -/
noncomputable def stiefelCompositeObj {n r : ℕ} (f : Matrix (Fin n) (Fin r) ℝ → ℝ)
    (hRow : (Fin r → ℝ) → EReal) (X : Matrix (Fin n) (Fin r) ℝ) : EReal :=
  compositeObj f hRow X +
    VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet (Fin n) (Fin r)) X

/-- Definitional expansion of `stiefelCompositeObj`. -/
theorem stiefelCompositeObj_def {n r : ℕ} (f : Matrix (Fin n) (Fin r) ℝ → ℝ)
    (hRow : (Fin r → ℝ) → EReal) (X : Matrix (Fin n) (Fin r) ℝ) :
    stiefelCompositeObj f hRow X =
      compositeObj f hRow X +
        VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet (Fin n) (Fin r)) X := by
  unfold stiefelCompositeObj; rfl

/-- On `Matrix.stiefelMatrixSet (Fin n) (Fin r)`, `stiefelCompositeObj` agrees with
`compositeObj`. -/
@[simp]
theorem stiefelCompositeObj_of_mem {n r : ℕ} (f : Matrix (Fin n) (Fin r) ℝ → ℝ)
    (hRow : (Fin r → ℝ) → EReal) {X : Matrix (Fin n) (Fin r) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) :
    stiefelCompositeObj f hRow X = compositeObj f hRow X := by
  rw [stiefelCompositeObj_def, VariationalAnalysis.charIndicator_of_mem hX, add_zero]

/-- Outside `Matrix.stiefelMatrixSet (Fin n) (Fin r)`, `stiefelCompositeObj` equals `⊤` whenever
`hRow` never takes the value `⊥`. -/
theorem stiefelCompositeObj_of_notMem {n r : ℕ} (f : Matrix (Fin n) (Fin r) ℝ → ℝ)
    {hRow : (Fin r → ℝ) → EReal} (hbot : ∀ v, hRow v ≠ ⊥)
    {X : Matrix (Fin n) (Fin r) ℝ} (hX : X ∉ Matrix.stiefelMatrixSet (Fin n) (Fin r)) :
    stiefelCompositeObj f hRow X = ⊤ := by
  rw [stiefelCompositeObj_def, VariationalAnalysis.charIndicator_of_notMem hX,
    EReal.add_top_of_ne_bot]
  exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, rowSepPenalty_ne_bot hbot X⟩

private lemma continuous_frobeniusInnerCLM {n r : ℕ} :
    Continuous
      (Matrix.frobeniusInnerCLM :
        Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ →L[ℝ] ℝ) := by
  let L : Matrix (Fin n) (Fin r) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin r) ℝ →L[ℝ] ℝ :=
    { toFun := Matrix.frobeniusInnerCLM
      map_add' := fun G₁ G₂ ↦ by ext Δ; simp [inner_add_left]
      map_smul' := fun c G ↦ by
        ext Δ
        simp only [Matrix.frobeniusInnerCLM_apply, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Matrix.frobenius_real_inner_eq_sum_mul,
          Matrix.smul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }
  exact LinearMap.continuous_of_finiteDimensional L

/-- Assumption ($\mathbb{A}$sm-i) (`eq:ass`, `iclr2026_conference.tex:264–268`):
$f \in C^1(\mathbb{R}^{n \times r})$ with continuous gradient `gradf` satisfies the row-$k$ block
quadratic majorization inequality
$f(X^+) \le f(X) + \langle X^+ - X, \nabla f(X) \rangle + \frac{1}{2}\|X^+ - X\|_H^2$ for some
symmetric positive semidefinite matrix $H \in \mathbb{R}^{nr \times nr}$ with $\|H\| \le L_f$
($L_f > 0$). -/
structure SmoothBlockMajorization {n r : ℕ} (f : Matrix (Fin n) (Fin r) ℝ → ℝ)
    (gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ)
    (H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ) (Lf : ℝ) : Prop where
  contDiff : ContDiff ℝ 1 f
  continuous_gradf : Continuous gradf
  hasFDerivAt : ∀ X : Matrix (Fin n) (Fin r) ℝ,
    HasFDerivAt f (Matrix.frobeniusInnerCLM (gradf X)) X
  symm : H.IsSymm
  posSemidef : H.PosSemidef
  Lf_pos : 0 < Lf
  spectralNorm_le : Matrix.spectralNorm H ≤ Lf
  block_majorize : ∀ (k : ℕ) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
      (V : Matrix (Fin k) (Fin k) ℝ),
    let Xplus := blockUpdate X B V
    f Xplus ≤ f X + ⟪Xplus - X, gradf X⟫_ℝ + (1 / 2 : ℝ) * weightedNormSq H (Xplus - X)

/-- Block majorization inequality (Section 2, `iclr2026_conference.tex:476–480`): when
$Q - \underline{Q} \succeq 0$,
$f(X^+) \le f(X) + \langle V - I_k, [\nabla f(X) X^\top]_{\mathcal{B}\mathcal{B}} \rangle +
\frac{1}{2}\|V - I_k\|_Q^2$. -/
theorem SmoothBlockMajorization.le_block_majorant {n r k : ℕ}
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf)
    (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n) (V : Matrix (Fin k) (Fin k) ℝ)
    {Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ}
    (hQ : (Q - reducedHessian H X B).PosSemidef) :
    f (blockUpdate X B V) ≤
      f X + ⟪V - 1, (blockIndMat B)ᵀ * (gradf X * Xᵀ) * blockIndMat B⟫_ℝ +
        (1 / 2 : ℝ) * weightedNormSq Q (V - 1) := by
  have hmaj := hf.block_majorize k X B V
  dsimp only at hmaj
  have hlin : ⟪blockUpdate X B V - X, gradf X⟫_ℝ =
      ⟪V - 1, (blockIndMat B)ᵀ * (gradf X * Xᵀ) * blockIndMat B⟫_ℝ := by
    have hdiff : blockUpdate X B V - X = blockIndMat B * (V - 1) * ((blockIndMat B)ᵀ * X) := by
      rw [blockUpdate_def, add_sub_cancel_left]; simp only [Matrix.mul_assoc]
    rw [hdiff, real_inner_eq_trace_transpose_mul, real_inner_eq_trace_transpose_mul]
    calc ((blockIndMat B * (V - 1) * ((blockIndMat B)ᵀ * X))ᵀ * gradf X).trace
        = ((Xᵀ * blockIndMat B) * ((V - 1)ᵀ * (blockIndMat B)ᵀ * gradf X)).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (((V - 1)ᵀ * (blockIndMat B)ᵀ * gradf X) * (Xᵀ * blockIndMat B)).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((V - 1)ᵀ * ((blockIndMat B)ᵀ * (gradf X * Xᵀ) * blockIndMat B)).trace := by
            simp only [Matrix.mul_assoc]
  have hquad := half_weightedNormSq_blockUpdate_sub_le H X B V hQ
  linarith

/-- Composite block majorization inequality (`eq:maj:2`, `iclr2026_conference.tex:483–486`):
$F(X^+) \le (f(X) + \langle V - I_k, [\nabla f(X) X^\top]_{\mathcal{B}\mathcal{B}}\rangle +
\frac{1}{2}\|V - I_k\|_Q^2 : \mathbb{R}) + h(X^+)$. -/
theorem SmoothBlockMajorization.compositeObj_blockUpdate_le {n r k : ℕ}
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf) (hRow : (Fin r → ℝ) → EReal)
    (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n) (V : Matrix (Fin k) (Fin k) ℝ)
    {Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ}
    (hQ : (Q - reducedHessian H X B).PosSemidef) :
    compositeObj f hRow (blockUpdate X B V) ≤
      ((f X + ⟪V - 1, (blockIndMat B)ᵀ * (gradf X * Xᵀ) * blockIndMat B⟫_ℝ +
          (1 / 2 : ℝ) * weightedNormSq Q (V - 1) : ℝ) : EReal) +
        rowSepPenalty hRow (blockUpdate X B V) := by
  rw [compositeObj_def]
  exact add_le_add_left (EReal.coe_le_coe_iff.mpr (hf.le_block_majorant X B V hQ)) _

/-- Quadratic trace objective $f(X) = \frac{1}{2}\mathrm{tr}(X^\top C X D)$
(Section 1 footnote, `iclr2026_conference.tex:268`). -/
noncomputable def quadTraceSmoothObj {n r : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin r) (Fin r) ℝ) (X : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Xᵀ * C * X * D).trace

/-- Definitional expansion of `quadTraceSmoothObj`. -/
theorem quadTraceSmoothObj_def {n r : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin r) (Fin r) ℝ) (X : Matrix (Fin n) (Fin r) ℝ) :
    quadTraceSmoothObj C D X = (1 / 2 : ℝ) * (Xᵀ * C * X * D).trace := by
  unfold quadTraceSmoothObj; rfl

/-- Exact quadratic expansion (Section 1 footnote, `iclr2026_conference.tex:268`): for symmetric
`C` and `D`, $f(Y) = f(X) + \langle Y - X, C X D \rangle + \frac{1}{2}\|Y - X\|_{D \otimes C}^2$
for all $X, Y \in \mathbb{R}^{n \times r}$. -/
theorem quadTraceSmoothObj_eq_taylor {n r : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {D : Matrix (Fin r) (Fin r) ℝ} (hC : C.IsSymm) (hD : D.IsSymm)
    (X Y : Matrix (Fin n) (Fin r) ℝ) :
    quadTraceSmoothObj C D Y =
      quadTraceSmoothObj C D X + ⟪Y - X, C * X * D⟫_ℝ +
        (1 / 2 : ℝ) * weightedNormSq (D ⊗ₖ C) (Y - X) := by
  have hw : ∀ Z : Matrix (Fin n) (Fin r) ℝ,
      weightedNormSq (D ⊗ₖ C) Z = (Zᵀ * C * Z * D).trace := fun Z ↦ by
    rw [weightedNormSq_def, Matrix.kronecker_mulVec_vec, hD.eq, dotProduct_vec_eq_inner,
      real_inner_eq_trace_transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [quadTraceSmoothObj_def, quadTraceSmoothObj_def, hw]
  set Δ := Y - X
  have hY : Y = X + Δ := (add_sub_cancel X Y).symm
  have hcross : (Δᵀ * C * X * D).trace = (Xᵀ * C * Δ * D).trace := by
    calc (Δᵀ * C * X * D).trace
        = ((Δᵀ * C * X * D)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (D * (Xᵀ * (C * Δ))).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hC.eq, hD.eq,
            Matrix.mul_assoc]
      _ = ((Xᵀ * (C * Δ)) * D).trace := Matrix.trace_mul_comm D _
      _ = (Xᵀ * C * Δ * D).trace := by simp only [Matrix.mul_assoc]
  have hinner : ⟪Δ, C * X * D⟫_ℝ = (Δᵀ * C * X * D).trace := by
    rw [real_inner_eq_trace_transpose_mul]; simp only [Matrix.mul_assoc]
  have hexp : ((X + Δ)ᵀ * C * (X + Δ) * D).trace =
      (Xᵀ * C * X * D).trace + (Xᵀ * C * Δ * D).trace +
        (Δᵀ * C * X * D).trace + (Δᵀ * C * Δ * D).trace := by
    have hmul : (X + Δ)ᵀ * C * (X + Δ) * D =
        Xᵀ * C * X * D + Xᵀ * C * Δ * D + Δᵀ * C * X * D + Δᵀ * C * Δ * D := by
      simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
      abel
    rw [hmul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
  rw [hY, hexp, ← hcross, hinner]
  ring

/-- Fréchet derivative of `quadTraceSmoothObj C D` for symmetric `C` and `D`:
$\nabla f(X) = C X D$. -/
theorem hasFDerivAt_quadTraceSmoothObj {n r : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {D : Matrix (Fin r) (Fin r) ℝ} (hC : C.IsSymm) (hD : D.IsSymm)
    (X : Matrix (Fin n) (Fin r) ℝ) :
    HasFDerivAt (quadTraceSmoothObj C D) (Matrix.frobeniusInnerCLM (C * X * D)) X := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  have hquad_bound : ∀ Δ : Matrix (Fin n) (Fin r) ℝ,
      |quadTraceSmoothObj C D (X + Δ) - quadTraceSmoothObj C D X -
        Matrix.frobeniusInnerCLM (C * X * D) Δ| ≤
      ((1 / 2 : ℝ) * ‖C‖ * ‖D‖) * ‖Δ‖ ^ 2 := fun Δ ↦ by
    have ht := quadTraceSmoothObj_eq_taylor hC hD X (X + Δ)
    rw [add_sub_cancel_left] at ht
    have hw : weightedNormSq (D ⊗ₖ C) Δ = ⟪Δ, C * Δ * D⟫_ℝ := by
      rw [weightedNormSq_def, Matrix.kronecker_mulVec_vec, hD.eq, dotProduct_vec_eq_inner]
    rw [ht, hw, Matrix.frobeniusInnerCLM_apply, real_inner_comm Δ (C * X * D)]
    have hcancel : quadTraceSmoothObj C D X + ⟪Δ, C * X * D⟫_ℝ +
        (1 / 2 : ℝ) * ⟪Δ, C * Δ * D⟫_ℝ - quadTraceSmoothObj C D X - ⟪Δ, C * X * D⟫_ℝ =
        (1 / 2 : ℝ) * ⟪Δ, C * Δ * D⟫_ℝ := by ring
    rw [hcancel, abs_mul, abs_of_nonneg (by positivity)]
    have hcs : |⟪Δ, C * Δ * D⟫_ℝ| ≤ ‖C‖ * ‖D‖ * ‖Δ‖ ^ 2 := by
      calc |⟪Δ, C * Δ * D⟫_ℝ|
          ≤ ‖Δ‖ * ‖C * Δ * D‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖Δ‖ * (‖C * Δ‖ * ‖D‖) :=
            mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ ≤ ‖Δ‖ * ((‖C‖ * ‖Δ‖) * ‖D‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
              (norm_nonneg _)
        _ = ‖C‖ * ‖D‖ * ‖Δ‖ ^ 2 := by ring
    nlinarith
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set K : ℝ := (1 / 2 : ℝ) * ‖C‖ * ‖D‖ + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  filter_upwards [Metric.ball_mem_nhds (0 : Matrix (Fin n) (Fin r) ℝ)
      (show 0 < c / K by positivity)] with Δ hΔ
  rw [Metric.mem_ball, dist_zero_right] at hΔ
  rw [Real.norm_eq_abs]
  have h1 : ‖Δ‖ * K ≤ c := (le_div_iff₀ hK_pos).mp hΔ.le
  have h1' : ‖Δ‖ * ((1 / 2 : ℝ) * ‖C‖ * ‖D‖) + ‖Δ‖ ≤ c := by
    have hexp : ‖Δ‖ * K = ‖Δ‖ * ((1 / 2 : ℝ) * ‖C‖ * ‖D‖) + ‖Δ‖ := by dsimp [K]; ring
    linarith
  have h3 : ((1 / 2 : ℝ) * ‖C‖ * ‖D‖) * ‖Δ‖ ≤ c := by
    have hnn := norm_nonneg Δ
    linarith
  calc |quadTraceSmoothObj C D (X + Δ) - quadTraceSmoothObj C D X -
        Matrix.frobeniusInnerCLM (C * X * D) Δ|
      ≤ ((1 / 2 : ℝ) * ‖C‖ * ‖D‖ * ‖Δ‖) * ‖Δ‖ := by
          linarith [hquad_bound Δ,
            show ((1 / 2 : ℝ) * ‖C‖ * ‖D‖ * ‖Δ‖) * ‖Δ‖ =
              ((1 / 2 : ℝ) * ‖C‖ * ‖D‖) * ‖Δ‖ ^ 2 by ring]
    _ ≤ c * ‖Δ‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg Δ)

/-- When `C` and `D` are symmetric positive semidefinite, `quadTraceSmoothObj C D` satisfies
`SmoothBlockMajorization` with $H = D \otimes C$ and $L_f = \|D \otimes C\| + 1$. -/
theorem smoothBlockMajorization_quadTraceSmoothObj_of_posSemidef {n r : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {D : Matrix (Fin r) (Fin r) ℝ}
    (hC : C.PosSemidef) (hD : D.PosSemidef) :
    SmoothBlockMajorization (quadTraceSmoothObj C D) (fun X ↦ C * X * D) (D ⊗ₖ C)
      (Matrix.spectralNorm (D ⊗ₖ C) + 1) := by
  have hCsym : C.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian.eq
  have hDsym : D.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hD.isHermitian.eq
  have hgrad_cont : Continuous (fun X : Matrix (Fin n) (Fin r) ℝ ↦ C * X * D) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  refine
    { contDiff := ?_
      continuous_gradf := hgrad_cont
      hasFDerivAt := hasFDerivAt_quadTraceSmoothObj hCsym hDsym
      symm := by
        rw [Matrix.IsSymm, ← Matrix.kroneckerMap_transpose, hDsym.eq, hCsym.eq]
      posSemidef := hD.kronecker hC
      Lf_pos := by linarith [Matrix.spectralNorm_nonneg (D ⊗ₖ C)]
      spectralNorm_le := by linarith
      block_majorize := fun k X B V ↦ by
        dsimp only
        rw [quadTraceSmoothObj_eq_taylor hCsym hDsym X (blockUpdate X B V)] }
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun X ↦ (hasFDerivAt_quadTraceSmoothObj hCsym hDsym X).differentiableAt, ?_⟩
  have hfderiv : (fderiv ℝ (quadTraceSmoothObj C D)) =
      fun X : Matrix (Fin n) (Fin r) ℝ ↦ Matrix.frobeniusInnerCLM (C * X * D) :=
    funext fun X ↦ (hasFDerivAt_quadTraceSmoothObj hCsym hDsym X).fderiv
  change Continuous (fderiv ℝ (quadTraceSmoothObj C D))
  rw [hfderiv]
  exact continuous_frobeniusInnerCLM.comp hgrad_cont

end CompositeAndMajorization

/-! ### 4. Exact Frobenius Normal Cones of the Stiefel Manifold -/

section StiefelNormalCones

private lemma transpose_sub_mul_add_sub_transpose_mul {n r : ℕ}
    {X Y : Matrix (Fin n) (Fin r) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hY : Y ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) :
    Xᵀ * (Y - X) + (Y - X)ᵀ * X = -((Y - X)ᵀ * (Y - X)) := by
  have hXtX : Xᵀ * X = 1 := Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hX)
  have hYtY : Yᵀ * Y = 1 := Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hY)
  rw [Matrix.mul_sub, Matrix.transpose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, hXtX, hYtY]
  abel

private lemma inner_stiefelNormal_sub_le {n r : ℕ}
    {X Y : Matrix (Fin n) (Fin r) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hY : Y ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.IsSymm) :
    ⟪X * S, Y - X⟫_ℝ ≤ (1 / 2 : ℝ) * ‖S‖ * ‖Y - X‖ ^ 2 := by
  set Δ := Y - X
  have hid : Xᵀ * Δ + Δᵀ * X = -(Δᵀ * Δ) := transpose_sub_mul_add_sub_transpose_mul hX hY
  have htr1 : ((X * S)ᵀ * Δ).trace = (S * (Xᵀ * Δ)).trace := by
    rw [Matrix.transpose_mul, hS.eq, Matrix.mul_assoc]
  have htr2 : (S * (Xᵀ * Δ)).trace = (S * (Δᵀ * X)).trace := by
    calc (S * (Xᵀ * Δ)).trace
        = ((S * (Xᵀ * Δ))ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = ((Δᵀ * X) * S).trace := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq]
      _ = (S * (Δᵀ * X)).trace := Matrix.trace_mul_comm _ _
  have hinner_eq : ⟪X * S, Δ⟫_ℝ = -(1 / 2 : ℝ) * ⟪S, Δᵀ * Δ⟫_ℝ := by
    rw [real_inner_eq_trace_transpose_mul, htr1]
    have hsum : (S * (Xᵀ * Δ)).trace + (S * (Δᵀ * X)).trace = -(S * (Δᵀ * Δ)).trace := by
      rw [← Matrix.trace_add, ← Matrix.mul_add, hid, Matrix.mul_neg, Matrix.trace_neg]
    rw [real_inner_eq_trace_transpose_mul, hS.eq]
    linarith
  have hcs : |⟪S, Δᵀ * Δ⟫_ℝ| ≤ ‖S‖ * ‖Δ‖ ^ 2 := by
    calc |⟪S, Δᵀ * Δ⟫_ℝ|
        ≤ ‖S‖ * ‖Δᵀ * Δ‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖S‖ * (‖Δᵀ‖ * ‖Δ‖) :=
          mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
      _ = ‖S‖ * ‖Δ‖ ^ 2 := by rw [Matrix.frobenius_norm_transpose]; ring
  rw [hinner_eq]
  have habs := neg_le_abs (⟪S, Δᵀ * Δ⟫_ℝ)
  nlinarith

/-- At every $X \in \mathrm{St}(n, r)$, the Euclidean Fréchet normal cone to
`Matrix.stiefelMatrixSet (Fin n) (Fin r)` equals `Matrix.stiefelNormalSubspace X`. -/
theorem innerFrechetNormalCone_stiefelMatrixSet {n r : ℕ}
    {X : Matrix (Fin n) (Fin r) ℝ} (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) :
    VariationalAnalysis.innerFrechetNormalCone (Matrix.stiefelMatrixSet (Fin n) (Fin r)) X =
      (Matrix.stiefelNormalSubspace X : Set (Matrix (Fin n) (Fin r) ℝ)) := by
  ext V
  rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos, SetLike.mem_coe,
    Matrix.mem_stiefelNormalSubspace_iff]
  refine ⟨fun ⟨_, hcone⟩ ↦ ?_, fun ⟨S, hS, hV⟩ ↦ ?_⟩
  · rw [← Matrix.mem_stiefelNormalSubspace_iff,
      ← Matrix.orthogonal_stiefelTangentSubspace_eq_stiefelNormalSubspace hX,
      Submodule.mem_orthogonal]
    intro Δ hΔ
    have hnonpos : ∀ D ∈ Matrix.stiefelTangentSubspace X, ⟪V, D⟫_ℝ ≤ 0 := by
      intro D hD
      by_cases hD0 : D = 0
      · simp [hD0]
      · by_contra hgt
        push Not at hgt
        set α : ℝ := ⟪V, D⟫_ℝ
        have hα_pos : 0 < α := hgt
        have hD_norm : 0 < ‖D‖ := norm_pos_iff.mpr hD0
        set ε : ℝ := α / (4 * ‖D‖)
        have hε_pos : 0 < ε := by positivity
        obtain ⟨δ, hδ_pos, hδ⟩ := hcone ε hε_pos
        set t : ℝ := min (δ / (2 * ‖D‖ + 1)) (α / (2 * (‖V‖ + 1) * ‖D‖ ^ 2 + 1))
        have ht_pos : 0 < t := by positivity
        have htD_mem : t • D ∈ Matrix.stiefelTangentSubspace X := by
          rw [Matrix.mem_stiefelTangentSubspace_iff] at hD ⊢
          rw [Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul, ← smul_add, hD, smul_zero]
        set Y : Matrix (Fin n) (Fin r) ℝ := Matrix.stiefelPolarFactor (X + t • D)
        have hY_mem : Y ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) :=
          Matrix.stiefelPolarFactor_add_mem_stiefelMatrixSet hX htD_mem
        have herr : ‖Y - (X + t • D)‖ ≤ (1 / 2 : ℝ) * ‖t • D‖ ^ 2 :=
          Matrix.norm_stiefelPolarFactor_add_sub_add_le hX htD_mem
        have htD_norm : ‖t • D‖ = t * ‖D‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        have ht_le1 : t ≤ δ / (2 * ‖D‖ + 1) := min_le_left _ _
        have ht_le2 : t ≤ α / (2 * (‖V‖ + 1) * ‖D‖ ^ 2 + 1) := min_le_right _ _
        have htD_le_one : t * ‖D‖ ≤ 1 := by
          have : t * (2 * (‖V‖ + 1) * ‖D‖ ^ 2 + 1) ≤ α := (le_div_iff₀ (by positivity)).mp ht_le2
          have hα_le : α ≤ (‖V‖ + 1) * ‖D‖ := by
            have := real_inner_le_norm V D
            nlinarith [norm_nonneg D]
          nlinarith [norm_nonneg V, norm_nonneg D]
        have herr_le : ‖Y - (X + t • D)‖ ≤ (1 / 2 : ℝ) * t ^ 2 * ‖D‖ ^ 2 := by
          rw [htD_norm] at herr
          linarith [show (1 / 2 : ℝ) * (t * ‖D‖) ^ 2 = (1 / 2 : ℝ) * t ^ 2 * ‖D‖ ^ 2 by ring]
        have hYX_norm : ‖Y - X‖ ≤ 2 * (t * ‖D‖) := by
          calc ‖Y - X‖ = ‖(Y - (X + t • D)) + t • D‖ := by congr 1; abel
            _ ≤ ‖Y - (X + t • D)‖ + ‖t • D‖ := norm_add_le _ _
            _ ≤ (1 / 2 : ℝ) * (t * ‖D‖) ^ 2 + t * ‖D‖ := by rw [htD_norm] at herr ⊢; linarith
            _ ≤ 2 * (t * ‖D‖) := by nlinarith [mul_nonneg ht_pos.le (norm_nonneg D)]
        have hYX_lt_δ : ‖Y - X‖ < δ := by
          have h1 : t * (2 * ‖D‖ + 1) ≤ δ := (le_div_iff₀ (by positivity)).mp ht_le1
          nlinarith [norm_nonneg D]
        have hstep := hδ Y hY_mem hYX_lt_δ
        have hsplit : ⟪V, Y - X⟫_ℝ = t * α + ⟪V, Y - (X + t • D)⟫_ℝ := by
          have : Y - X = t • D + (Y - (X + t • D)) := by abel
          have hinner_smul : ⟪V, t • D⟫_ℝ = t * α := by
            simp only [α, Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          rw [this, inner_add_right, hinner_smul]
        have hrem : |⟪V, Y - (X + t • D)⟫_ℝ| ≤ ‖V‖ * ((1 / 2 : ℝ) * t ^ 2 * ‖D‖ ^ 2) :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left herr_le (norm_nonneg V))
        have hrhs : ε * ‖Y - X‖ ≤ t * (α / 2) := by
          calc ε * ‖Y - X‖ ≤ ε * (2 * (t * ‖D‖)) :=
                mul_le_mul_of_nonneg_left hYX_norm hε_pos.le
            _ = t * (α / 2) := by dsimp [ε]; field_simp; norm_num
        have hrem_small : (1 / 2 : ℝ) * ‖V‖ * t * ‖D‖ ^ 2 ≤ α / 4 := by
          have h2 : t * (2 * (‖V‖ + 1) * ‖D‖ ^ 2 + 1) ≤ α := (le_div_iff₀ (by positivity)).mp ht_le2
          nlinarith [norm_nonneg V, sq_nonneg ‖D‖]
        have hrem_abs := neg_le_abs (⟪V, Y - (X + t • D)⟫_ℝ)
        nlinarith [sq_nonneg t]
    have h1 := hnonpos Δ hΔ
    have h2 := hnonpos (-Δ) ((Matrix.stiefelTangentSubspace X).neg_mem hΔ)
    rw [inner_neg_right] at h2
    rw [← real_inner_comm V Δ] at h1 h2
    linarith
  · subst hV
    refine ⟨hX, fun ε hε ↦ ⟨ε / (‖S‖ + 1), by positivity, fun Y hY hYX ↦ ?_⟩⟩
    have hbound := inner_stiefelNormal_sub_le hX hY hS
    have h1 : ‖Y - X‖ * (‖S‖ + 1) ≤ ε := (le_div_iff₀ (by positivity)).mp hYX.le
    nlinarith [norm_nonneg S, norm_nonneg (Y - X)]

/-- At every $X \in \mathrm{St}(n, r)$, the Euclidean limiting normal cone to
`Matrix.stiefelMatrixSet (Fin n) (Fin r)` equals `Matrix.stiefelNormalSubspace X`. -/
theorem innerLimitingNormalCone_stiefelMatrixSet {n r : ℕ}
    {X : Matrix (Fin n) (Fin r) ℝ} (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) :
    VariationalAnalysis.innerLimitingNormalCone (Matrix.stiefelMatrixSet (Fin n) (Fin r)) X =
      (Matrix.stiefelNormalSubspace X : Set (Matrix (Fin n) (Fin r) ℝ)) := by
  apply Set.Subset.antisymm
  · intro V hV
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq] at hV
    obtain ⟨U, W, hU, hUtend, hWtend, hWmem⟩ := hV
    have hWform : ∀ m : ℕ, ∃ S : Matrix (Fin r) (Fin r) ℝ, S.IsSymm ∧ W m = U m * S := fun m ↦ by
      have hm := hWmem m
      rw [innerFrechetNormalCone_stiefelMatrixSet (hU m), SetLike.mem_coe,
        Matrix.mem_stiefelNormalSubspace_iff] at hm
      exact hm
    choose S hS hW_eq using hWform
    have hStend : Filter.Tendsto S Filter.atTop (𝓝 (Xᵀ * V)) := by
      have heq : S = fun m ↦ (U m)ᵀ * W m := by
        ext m
        have hUtU : (U m)ᵀ * U m = 1 :=
          Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp (hU m))
        rw [hW_eq m, ← Matrix.mul_assoc, hUtU, Matrix.one_mul]
      rw [heq]
      exact ((continuous_fst.matrix_transpose.matrix_mul continuous_snd).continuousAt.tendsto).comp
        (hUtend.prodMk_nhds hWtend)
    have hsym_lim : (Xᵀ * V).IsSymm := by
      rw [Matrix.IsSymm]
      have heqS : ((fun A : Matrix (Fin r) (Fin r) ℝ ↦ Aᵀ) ∘ S) = S :=
        funext fun m ↦ (hS m).eq
      have ht1 : Filter.Tendsto ((fun A : Matrix (Fin r) (Fin r) ℝ ↦ Aᵀ) ∘ S) Filter.atTop
          (𝓝 (Xᵀ * V)ᵀ) :=
        ((continuous_id.matrix_transpose.continuousAt.tendsto).comp hStend)
      rw [heqS] at ht1
      exact tendsto_nhds_unique ht1 hStend
    have hV_eq : V = X * (Xᵀ * V) := by
      have hprod : Filter.Tendsto (fun m ↦ U m * S m) Filter.atTop (𝓝 (X * (Xᵀ * V))) :=
        ((continuous_fst.matrix_mul continuous_snd).continuousAt.tendsto).comp
          (hUtend.prodMk_nhds hStend)
      have heqW : (fun m ↦ U m * S m) = W := funext fun m ↦ (hW_eq m).symm
      rw [heqW] at hprod
      exact tendsto_nhds_unique hWtend hprod
    rw [SetLike.mem_coe, Matrix.mem_stiefelNormalSubspace_iff]
    exact ⟨Xᵀ * V, hsym_lim, hV_eq⟩
  · rw [← innerFrechetNormalCone_stiefelMatrixSet hX]
    exact VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone _ _

end StiefelNormalCones

end Papers.arxiv_2304_03641
