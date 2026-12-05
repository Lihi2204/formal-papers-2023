module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Einollahzadeh,
   "Minimum trace norm of real symmetric and Hermitian matrices with zero diagonal",
   arXiv:2309.14958 (v1), https://arxiv.org/abs/2309.14958v1. Original paper copyright (c) 2023
   Mostafa Einollahzadeh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.Geometry.Convex.Polar

import PaperLib.Analysis.Matrix.SymmetricNuclearDuality
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Matrix Analysis Preliminaries and One-Sided Convex Polarity

This module formalizes the convex-polarity and matrix-analysis preliminaries of Mostafa
Einollahzadeh, *Minimum trace norm of real symmetric and Hermitian matrices with zero diagonal*
(`arXiv:2309.14958v1`), Sections 2 and 5:

- **One-sided convex polarity supplements**: closure invariance
  $(X^\circ = (\overline{X})^\circ)$, polarity of linear subspaces $(W^\circ = W^\perp)$, the
  polar-of-intersection formula $(X \cap Y)^\circ = \overline{\mathrm{conv}}(X^\circ \cup Y^\circ)$
  for closed convex origin-containing sets in complete real inner product spaces, and the
  Minkowski-sum closed-convex-hull identity $\overline{\mathrm{conv}}(X \cup L) = X + L$ for a
  compact convex origin-containing set $X$ and linear subspace $L$ in finite dimension.
- **Off-diagonal maximum norm and zero-diagonal projection**: the off-diagonal seminorm
  `Papers.arxiv_2309_14958.offDiagMaxNorm` ($\max_{i \neq j} \|A_{ij}\|$) and the
  diagonal-annihilation projection `Papers.arxiv_2309_14958.zeroDiag`, together with diagonal
  splitting $A = \mathrm{zeroDiag}(A) + \mathrm{diag}(A_{11}, \dots, A_{nn})$, vanishing
  characterization, and attainment on nontrivial finite index types.
- **Trace norm, positive and negative parts, and Frobenius pairing**: equivalence between
  `Matrix.schattenNorm 1` and `Matrix.nuclearNorm` on real matrices, the Hermitian spectral
  trace-norm identity $\|A\|_1 = \sum_i |\lambda_i(A)|$, positive semidefiniteness and Jordan
  decomposition $A = A^+ - A^-$ for `PosPart`/`NegPart`, diagonal and trace formulas
  $\|A\|_1 = \mathrm{Re}\,\mathrm{tr}(A^+) + \mathrm{Re}\,\mathrm{tr}(A^-) =
  2 \sum_i \mathrm{Re}(A^+_{ii})$ when $\mathrm{diag}(A) = 0$, unitary conjugation invariance of
  the Frobenius inner product, and nonnegativity of the Frobenius inner product on positive
  semidefinite matrices.

The Schur product theorem is available upstream as `Matrix.PosSemidef.hadamard` in
`Mathlib.Analysis.Matrix.Order`, and parts 1–4 and 6 of the one-sided polarity calculus are
available upstream in `PaperLib.Geometry.Convex.Polar`.

## Main declarations

- `Papers.arxiv_2309_14958.oneSidedPolar_closure`,
  `Papers.arxiv_2309_14958.oneSidedPolar_submodule`,
  `Papers.arxiv_2309_14958.oneSidedPolar_inter_of_isClosed_of_convex`,
  `Papers.arxiv_2309_14958.closure_convexHull_union_submodule`: convex-polarity calculus and
  subspace-hull Minkowski sum identity on real inner product spaces.
- `Papers.arxiv_2309_14958.offDiagMaxNorm`, `Papers.arxiv_2309_14958.offDiagMaxNorm_le_iff`,
  `Papers.arxiv_2309_14958.offDiagMaxNorm_eq_zero_iff_exists_diagonal`,
  `Papers.arxiv_2309_14958.exists_ne_norm_eq_offDiagMaxNorm`,
  `Papers.arxiv_2309_14958.isGreatest_offDiag_norm`,
  `Papers.arxiv_2309_14958.offDiagMaxNorm_eq_sSup`: off-diagonal maximum seminorm.
- `Papers.arxiv_2309_14958.zeroDiag`, `Papers.arxiv_2309_14958.eq_zeroDiag_add_diagonal`,
  `Papers.arxiv_2309_14958.zeroDiag_eq_self_iff`, `Papers.arxiv_2309_14958.IsSymm.zeroDiag`,
  `Papers.arxiv_2309_14958.IsHermitian.zeroDiag`,
  `Papers.arxiv_2309_14958.offDiagMaxNorm_zeroDiag`: zero-diagonal projection.
- `Papers.arxiv_2309_14958.schattenNorm_one_eq_nuclearNorm`,
  `Papers.arxiv_2309_14958.IsHermitian.schattenNorm_one_eq_sum_abs_eigenvalues`,
  `Papers.arxiv_2309_14958.posSemidef_posPart`, `Papers.arxiv_2309_14958.posSemidef_negPart`,
  `Papers.arxiv_2309_14958.IsHermitian.eq_posPart_sub_negPart`,
  `Papers.arxiv_2309_14958.IsHermitian.diag_posPart_eq_diag_negPart_of_diag_eq_zero`,
  `Papers.arxiv_2309_14958.IsHermitian.schattenNorm_one_eq_re_trace_posPart_add_negPart`,
  `Papers.arxiv_2309_14958.IsHermitian.schattenNorm_one_eq_two_mul_sum_re_diag_posPart`:
  trace norm and positive/negative part identities.
- `Papers.arxiv_2309_14958.frobenius_inner_conj_unitary`,
  `Papers.arxiv_2309_14958.PosSemidef.re_trace_conjTranspose_mul_nonneg`: unitary invariance and
  positive-semidefinite nonnegativity of the Frobenius inner product.

## Source correspondence

Source: Mostafa Einollahzadeh, *Minimum trace norm of real symmetric and Hermitian matrices with
zero diagonal*, `arXiv:2309.14958v1`.

- Section 2 (matrix norms, spectral Jordan decomposition, and Frobenius pairing):
  `Papers.arxiv_2309_14958.offDiagMaxNorm`, `Papers.arxiv_2309_14958.zeroDiag`,
  `Papers.arxiv_2309_14958.schattenNorm_one_eq_nuclearNorm`,
  `Papers.arxiv_2309_14958.IsHermitian.schattenNorm_one_eq_sum_abs_eigenvalues`,
  `Papers.arxiv_2309_14958.posSemidef_posPart`, `Papers.arxiv_2309_14958.posSemidef_negPart`,
  `Papers.arxiv_2309_14958.IsHermitian.eq_posPart_sub_negPart`,
  `Papers.arxiv_2309_14958.IsHermitian.diag_posPart_eq_diag_negPart_of_diag_eq_zero`,
  `Papers.arxiv_2309_14958.IsHermitian.schattenNorm_one_eq_re_trace_posPart_add_negPart`,
  `Papers.arxiv_2309_14958.IsHermitian.schattenNorm_one_eq_two_mul_sum_re_diag_posPart`,
  `Papers.arxiv_2309_14958.frobenius_inner_conj_unitary`,
  `Papers.arxiv_2309_14958.PosSemidef.re_trace_conjTranspose_mul_nonneg`.
- `\label{plem}` (Schur product theorem): upstream `Matrix.PosSemidef.hadamard`.
- `\label{plem2}` (one-sided convex polarity):
  `Papers.arxiv_2309_14958.oneSidedPolar_closure` (part 3),
  `Papers.arxiv_2309_14958.oneSidedPolar_submodule` (part 5),
  `Papers.arxiv_2309_14958.oneSidedPolar_inter_of_isClosed_of_convex` (part 7), supplementing
  upstream `InnerProductSpace.zero_mem_oneSidedPolar`, `InnerProductSpace.convex_oneSidedPolar`,
  `InnerProductSpace.isClosed_oneSidedPolar`, `InnerProductSpace.oneSidedPolar_antitone`,
  `InnerProductSpace.oneSidedPolar_convexHull`, `InnerProductSpace.oneSidedPolar_union`, and
  `InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex`.
- Section 5 unnumbered lemma ($\overline{\mathrm{conv}}(X \cup L) = X + L$):
  `Papers.arxiv_2309_14958.closure_convexHull_union_submodule`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_14958

open Filter Set InnerProductSpace Matrix
open scoped Topology NNReal

/-! ### Convex Polarity Supplements -/

/-- Taking the topological closure of a set leaves its one-sided polar unchanged:
$(\overline{X})^\circ = X^\circ$. -/
theorem oneSidedPolar_closure {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    (X : Set V) : oneSidedPolar (closure X) = oneSidedPolar X := by
  refine Subset.antisymm (oneSidedPolar_antitone subset_closure) fun y hy ↦ ?_
  rw [mem_oneSidedPolar]
  have hy' : X ⊆ {x : V | inner ℝ x y ≤ 1} := fun x hx ↦ mem_oneSidedPolar.mp hy x hx
  exact fun x hx ↦
    closure_minimal hy' (isClosed_le (continuous_id.inner continuous_const) continuous_const) hx

/-- The one-sided polar of a real linear subspace $W \subseteq V$ is its orthogonal complement
$W^\perp$. -/
theorem oneSidedPolar_submodule {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (W : Submodule ℝ V) : oneSidedPolar (W : Set V) = (Wᗮ : Set V) := by
  ext y
  rw [mem_oneSidedPolar, SetLike.mem_coe, W.mem_orthogonal]
  refine ⟨fun hy x hx ↦ ?_, fun hy x hx ↦ by rw [hy x hx]; exact zero_le_one⟩
  by_contra hne
  have hmem : (2 * (inner ℝ x y)⁻¹) • x ∈ W := W.smul_mem _ hx
  have hle := hy _ hmem
  rw [real_inner_smul_left, mul_assoc, inv_mul_cancel₀ hne, mul_one] at hle
  linarith

/-- In a complete real inner product space, the one-sided polar of the intersection of two closed
convex sets containing $0$ is the closed convex hull of the union of their one-sided polars:
$(X \cap Y)^\circ = \overline{\mathrm{conv}}(X^\circ \cup Y^\circ)$. -/
theorem oneSidedPolar_inter_of_isClosed_of_convex {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {X Y : Set V}
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) (hX0 : (0 : V) ∈ X)
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y) (hY0 : (0 : V) ∈ Y) :
    oneSidedPolar (X ∩ Y) = closure (convexHull ℝ (oneSidedPolar X ∪ oneSidedPolar Y)) := by
  set Z : Set V := closure (convexHull ℝ (oneSidedPolar X ∪ oneSidedPolar Y))
  have hZ0 : (0 : V) ∈ Z :=
    subset_closure (subset_convexHull ℝ _ (Or.inl (zero_mem_oneSidedPolar X)))
  have hZ_polar : oneSidedPolar Z = X ∩ Y := by
    rw [oneSidedPolar_closure, oneSidedPolar_convexHull, oneSidedPolar_union,
      oneSidedPolar_oneSidedPolar_of_isClosed_of_convex hX_cl hX_conv hX0,
      oneSidedPolar_oneSidedPolar_of_isClosed_of_convex hY_cl hY_conv hY0]
  rw [← hZ_polar]
  exact oneSidedPolar_oneSidedPolar_of_isClosed_of_convex isClosed_closure
    (convex_convexHull ℝ _).closure hZ0

open scoped Pointwise in
/-- In a finite-dimensional real inner product space, for any compact convex subset $X$ containing
$0$ and any linear subspace $L$, the closed convex hull $\overline{\mathrm{conv}}(X \cup L)$ equals
the Minkowski sum $X + L$. -/
theorem closure_convexHull_union_submodule {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {X : Set V}
    (hX_cpt : IsCompact X) (hX_conv : Convex ℝ X) (hX0 : (0 : V) ∈ X) (L : Submodule ℝ V) :
    closure (convexHull ℝ (X ∪ (L : Set V))) = X + (L : Set V) := by
  refine Subset.antisymm ?_ ?_
  · have hXL_cl : IsClosed (X + (L : Set V)) :=
      L.isClosed_of_finiteDimensional.add_left_of_isCompact hX_cpt
    have hXL_conv : Convex ℝ (X + (L : Set V)) := hX_conv.add L.convex
    have hsub : X ∪ (L : Set V) ⊆ X + (L : Set V) := by
      rintro z (hz | hz)
      · exact ⟨z, hz, 0, L.zero_mem, add_zero z⟩
      · exact ⟨0, hX0, z, hz, zero_add z⟩
    exact closure_minimal (convexHull_min hsub hXL_conv) hXL_cl
  · rintro _ ⟨x, hx, v, hv, rfl⟩
    let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    have hmem (k : ℕ) : (1 - δ k) • x + v ∈ convexHull ℝ (X ∪ (L : Set V)) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hδ_nonneg : 0 ≤ δ k := div_nonneg zero_le_one hk_pos.le
      have hδ_le_one : δ k ≤ 1 := by
        rw [div_le_one hk_pos]
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hx_mem : x ∈ convexHull ℝ (X ∪ (L : Set V)) :=
        subset_convexHull ℝ _ (Or.inl hx)
      have hv_mem : ((k : ℝ) + 2) • v ∈ convexHull ℝ (X ∪ (L : Set V)) :=
        subset_convexHull ℝ _ (Or.inr (L.smul_mem ((k : ℝ) + 2) hv))
      have hcomb := (convex_convexHull ℝ (X ∪ (L : Set V))) hx_mem hv_mem
        (sub_nonneg.mpr hδ_le_one) hδ_nonneg (sub_add_cancel 1 (δ k))
      simpa only [δ, smul_smul, one_div_mul_cancel hk_pos.ne', one_smul] using hcomb
    have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (h1.congr fun k ↦ by ring)
      exact h2.congr fun k ↦ (one_div _).symm
    have htendsto : Tendsto (fun k : ℕ ↦ (1 - δ k) • x + v) atTop (𝓝 (x + v)) := by
      have hcoef : Tendsto (fun k : ℕ ↦ 1 - δ k) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hδ_tendsto
      have hsmul : Tendsto (fun k : ℕ ↦ (1 - δ k) • x + v) atTop (𝓝 ((1 - 0 : ℝ) • x + v)) :=
        (hcoef.smul (tendsto_const_nhds (x := x))).add (tendsto_const_nhds (x := v))
      simpa only [sub_zero, one_smul] using hsmul
    exact mem_closure_of_tendsto htendsto (Eventually.of_forall hmem)

/-! ### Matrix Preliminaries: Off-Diagonal Max Norm and Zero-Diagonal Projection -/

section OffDiagMaxNorm

variable {ι α : Type*} [Fintype ι]

section Seminormed

variable [SeminormedAddCommGroup α]

/-- The off-diagonal maximum seminorm $\max_{i \neq j} \|A_{ij}\|$ of a square matrix `A`,
evaluating cleanly to `0` when the index type has at most one element. -/
noncomputable def offDiagMaxNorm (A : Matrix ι ι α) : ℝ :=
  ↑(Finset.univ.offDiag.sup fun p ↦ ‖A p.1 p.2‖₊)

/-- Definitional expansion of `offDiagMaxNorm`. -/
theorem offDiagMaxNorm_def (A : Matrix ι ι α) :
    offDiagMaxNorm A = ↑(Finset.univ.offDiag.sup fun p ↦ ‖A p.1 p.2‖₊) := (rfl)

/-- `offDiagMaxNorm` is nonnegative. -/
theorem offDiagMaxNorm_nonneg (A : Matrix ι ι α) : 0 ≤ offDiagMaxNorm A :=
  NNReal.coe_nonneg _

/-- Every off-diagonal entry of `A` has norm at most `offDiagMaxNorm A`. -/
theorem norm_le_offDiagMaxNorm_of_ne (A : Matrix ι ι α) {i j : ι} (hij : i ≠ j) :
    ‖A i j‖ ≤ offDiagMaxNorm A := by
  have hmem : (i, j) ∈ (Finset.univ : Finset ι).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩
  have hle : ‖A i j‖₊ ≤ Finset.univ.offDiag.sup fun p : ι × ι ↦ ‖A p.1 p.2‖₊ :=
    Finset.le_sup (f := fun p : ι × ι ↦ ‖A p.1 p.2‖₊) hmem
  exact_mod_cast hle

/-- For `0 ≤ c`, `offDiagMaxNorm A ≤ c` holds if and only if `‖A i j‖ ≤ c` for all `i ≠ j`. -/
theorem offDiagMaxNorm_le_iff {A : Matrix ι ι α} {c : ℝ} (hc : 0 ≤ c) :
    offDiagMaxNorm A ≤ c ↔ ∀ i j, i ≠ j → ‖A i j‖ ≤ c := by
  constructor
  · exact fun h i j hij ↦ (norm_le_offDiagMaxNorm_of_ne A hij).trans h
  · intro h
    have hsup : Finset.univ.offDiag.sup (fun p : ι × ι ↦ ‖A p.1 p.2‖₊) ≤ Real.toNNReal c := by
      refine Finset.sup_le fun p hp ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal c hc]
      exact h p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
    simpa only [offDiagMaxNorm, ← NNReal.coe_le_coe, Real.coe_toNNReal c hc] using hsup

@[simp]
theorem offDiagMaxNorm_zero : offDiagMaxNorm (0 : Matrix ι ι α) = 0 :=
  le_antisymm ((offDiagMaxNorm_le_iff le_rfl).mpr fun _ _ _ ↦ by simp) (offDiagMaxNorm_nonneg _)

@[simp]
theorem offDiagMaxNorm_neg (A : Matrix ι ι α) : offDiagMaxNorm (-A) = offDiagMaxNorm A := by
  rw [offDiagMaxNorm_def, offDiagMaxNorm_def]
  congr 1
  refine Finset.sup_congr rfl fun p _ ↦ ?_
  rw [Matrix.neg_apply, nnNorm_neg]

/-- Positive homogeneity of `offDiagMaxNorm` under scalar multiplication. -/
theorem offDiagMaxNorm_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 α] [NormSMulClass 𝕜 α]
    (c : 𝕜) (A : Matrix ι ι α) : offDiagMaxNorm (c • A) = ‖c‖ * offDiagMaxNorm A := by
  rw [offDiagMaxNorm_def, offDiagMaxNorm_def, ← coe_nnNorm, ← NNReal.coe_mul]
  congr 1
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun p hp ↦ ?_
    rw [Matrix.smul_apply, nnNorm_smul]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup (f := fun q : ι × ι ↦ ‖A q.1 q.2‖₊) hp) zero_le
  · rcases eq_or_ne ‖c‖₊ 0 with hc0 | hc0
    · simp [hc0]
    · have hc_pos : 0 < ‖c‖₊ := pos_iff_ne_zero.mpr hc0
      rw [← le_div_iff₀' hc_pos]
      refine Finset.sup_le fun p hp ↦ ?_
      rw [le_div_iff₀' hc_pos, ← nnNorm_smul, ← Matrix.smul_apply]
      exact Finset.le_sup (f := fun q : ι × ι ↦ ‖(c • A) q.1 q.2‖₊) hp

/-- Triangle inequality for `offDiagMaxNorm`. -/
theorem offDiagMaxNorm_add_le (A B : Matrix ι ι α) :
    offDiagMaxNorm (A + B) ≤ offDiagMaxNorm A + offDiagMaxNorm B := by
  rw [offDiagMaxNorm_le_iff (add_nonneg (offDiagMaxNorm_nonneg A) (offDiagMaxNorm_nonneg B))]
  intro i j hij
  exact (norm_add_le (A i j) (B i j)).trans
    (add_le_add (norm_le_offDiagMaxNorm_of_ne A hij) (norm_le_offDiagMaxNorm_of_ne B hij))

@[simp]
theorem offDiagMaxNorm_transpose (A : Matrix ι ι α) :
    offDiagMaxNorm Aᵀ = offDiagMaxNorm A := by
  refine le_antisymm ?_ ?_
  · rw [offDiagMaxNorm_le_iff (offDiagMaxNorm_nonneg A)]
    exact fun i j hij ↦ norm_le_offDiagMaxNorm_of_ne A hij.symm
  · rw [offDiagMaxNorm_le_iff (offDiagMaxNorm_nonneg Aᵀ)]
    exact fun i j hij ↦ norm_le_offDiagMaxNorm_of_ne Aᵀ hij.symm

@[simp]
theorem offDiagMaxNorm_conjTranspose [StarAddMonoid α] [NormedStarGroup α] (A : Matrix ι ι α) :
    offDiagMaxNorm Aᴴ = offDiagMaxNorm A := by
  refine le_antisymm ?_ ?_
  · rw [offDiagMaxNorm_le_iff (offDiagMaxNorm_nonneg A)]
    intro i j hij
    rw [conjTranspose_apply, norm_star]
    exact norm_le_offDiagMaxNorm_of_ne A hij.symm
  · rw [offDiagMaxNorm_le_iff (offDiagMaxNorm_nonneg Aᴴ)]
    intro i j hij
    have h := norm_le_offDiagMaxNorm_of_ne Aᴴ hij.symm
    rwa [conjTranspose_apply, norm_star] at h

@[simp]
theorem offDiagMaxNorm_diagonal [DecidableEq ι] (d : ι → α) :
    offDiagMaxNorm (diagonal d) = 0 := by
  refine le_antisymm ?_ (offDiagMaxNorm_nonneg _)
  rw [offDiagMaxNorm_le_iff le_rfl]
  intro i j hij
  simp [diagonal_apply_ne _ hij]

@[simp]
theorem offDiagMaxNorm_add_diagonal [DecidableEq ι] (A : Matrix ι ι α) (d : ι → α) :
    offDiagMaxNorm (A + diagonal d) = offDiagMaxNorm A := by
  rw [offDiagMaxNorm_def, offDiagMaxNorm_def]
  congr 1
  refine Finset.sup_congr rfl fun p hp ↦ ?_
  rw [Matrix.add_apply, diagonal_apply_ne _ (Finset.mem_offDiag.mp hp).2.2, add_zero]

@[simp]
theorem offDiagMaxNorm_sub_diagonal [DecidableEq ι] (A : Matrix ι ι α) (d : ι → α) :
    offDiagMaxNorm (A - diagonal d) = offDiagMaxNorm A := by
  rw [offDiagMaxNorm_def, offDiagMaxNorm_def]
  congr 1
  refine Finset.sup_congr rfl fun p hp ↦ ?_
  rw [Matrix.sub_apply, diagonal_apply_ne _ (Finset.mem_offDiag.mp hp).2.2, sub_zero]

/-- On a nontrivial finite index type, `offDiagMaxNorm A` is attained at some off-diagonal pair
`(i, j)` with `i ≠ j`. -/
theorem exists_ne_norm_eq_offDiagMaxNorm [Nontrivial ι] (A : Matrix ι ι α) :
    ∃ i j : ι, i ≠ j ∧ ‖A i j‖ = offDiagMaxNorm A := by
  obtain ⟨i₀, j₀, hij₀⟩ := exists_pair_ne ι
  have hne : (Finset.univ : Finset ι).offDiag.Nonempty :=
    ⟨(i₀, j₀), Finset.mem_offDiag.mpr ⟨Finset.mem_univ i₀, Finset.mem_univ j₀, hij₀⟩⟩
  obtain ⟨⟨i, j⟩, hp, hsup⟩ :=
    Finset.exists_mem_eq_sup (Finset.univ : Finset ι).offDiag hne fun p : ι × ι ↦ ‖A p.1 p.2‖₊
  refine ⟨i, j, (Finset.mem_offDiag.mp hp).2.2, ?_⟩
  simpa only [offDiagMaxNorm, coe_nnNorm] using congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hsup.symm

/-- On a nontrivial finite index type, `offDiagMaxNorm A` is the greatest element of the set of
off-diagonal entry norms `{‖A i j‖ | i ≠ j}`. -/
theorem isGreatest_offDiag_norm [Nontrivial ι] (A : Matrix ι ι α) :
    IsGreatest {r : ℝ | ∃ i j : ι, i ≠ j ∧ r = ‖A i j‖} (offDiagMaxNorm A) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨i, j, hij, heq⟩ := exists_ne_norm_eq_offDiagMaxNorm A
    exact ⟨i, j, hij, heq.symm⟩
  · rintro _ ⟨i, j, hij, rfl⟩
    exact norm_le_offDiagMaxNorm_of_ne A hij

/-- On a nontrivial finite index type, `offDiagMaxNorm A` equals the supremum
`sSup {r : ℝ | ∃ i j : ι, i ≠ j ∧ r = ‖A i j‖}`. -/
theorem offDiagMaxNorm_eq_sSup [Nontrivial ι] (A : Matrix ι ι α) :
    offDiagMaxNorm A = sSup {r : ℝ | ∃ i j : ι, i ≠ j ∧ r = ‖A i j‖} :=
  ((isGreatest_offDiag_norm A).csSup_eq).symm

end Seminormed

/-- For entries in a normed group, `offDiagMaxNorm A = 0` holds if and only if `A` is a diagonal
matrix. -/
theorem offDiagMaxNorm_eq_zero_iff_exists_diagonal [DecidableEq ι] [NormedAddCommGroup α]
    {A : Matrix ι ι α} : offDiagMaxNorm A = 0 ↔ ∃ d : ι → α, A = diagonal d := by
  constructor
  · intro h0
    refine ⟨A.diag, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · have hle : ‖A i j‖ ≤ 0 := h0 ▸ norm_le_offDiagMaxNorm_of_ne A hij
      rw [diagonal_apply_ne _ hij]
      exact norm_le_zero_iff.mp hle
  · rintro ⟨d, rfl⟩
    exact offDiagMaxNorm_diagonal d

end OffDiagMaxNorm

section ZeroDiag

variable {ι α : Type*} [DecidableEq ι]

section Zero

variable [Zero α]

/-- The matrix obtained from `A` by replacing all diagonal entries with `0` and preserving all
off-diagonal entries. -/
def zeroDiag (A : Matrix ι ι α) : Matrix ι ι α :=
  Matrix.of fun i j ↦ if i = j then 0 else A i j

/-- Definitional expansion of `zeroDiag`. -/
theorem zeroDiag_def (A : Matrix ι ι α) :
    zeroDiag A = Matrix.of fun i j ↦ if i = j then 0 else A i j := (rfl)

@[simp, grind =]
theorem zeroDiag_apply (A : Matrix ι ι α) (i j : ι) :
    zeroDiag A i j = if i = j then 0 else A i j := (rfl)

@[simp high]
theorem zeroDiag_apply_self (A : Matrix ι ι α) (i : ι) : zeroDiag A i i = 0 := by
  simp [zeroDiag]

/-- Off the main diagonal (`i ≠ j`), `zeroDiag A i j = A i j`. -/
theorem zeroDiag_apply_of_ne (A : Matrix ι ι α) {i j : ι} (hij : i ≠ j) :
    zeroDiag A i j = A i j := by
  simp [zeroDiag, hij]

@[simp]
theorem diag_zeroDiag (A : Matrix ι ι α) : (zeroDiag A).diag = 0 := by
  ext i
  simp

/-- Fixed-point characterization of `zeroDiag`: `zeroDiag A = A` if and only if
`A.diag = 0`. -/
theorem zeroDiag_eq_self_iff {A : Matrix ι ι α} : zeroDiag A = A ↔ A.diag = 0 := by
  refine ⟨fun h ↦ by rw [← h, diag_zeroDiag], fun h ↦ ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    simpa only [zeroDiag_apply, ↓reduceIte, diag_apply, Pi.zero_apply] using
      (congr_fun h i).symm
  · exact zeroDiag_apply_of_ne A hij

@[simp]
theorem zeroDiag_zero : zeroDiag (0 : Matrix ι ι α) = 0 := by
  ext i j
  simp

@[simp]
theorem zeroDiag_zeroDiag (A : Matrix ι ι α) : zeroDiag (zeroDiag A) = zeroDiag A := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

@[simp]
theorem zeroDiag_diagonal (d : ι → α) : zeroDiag (diagonal d) = 0 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

@[simp]
theorem zeroDiag_transpose (A : Matrix ι ι α) : zeroDiag Aᵀ = (zeroDiag A)ᵀ := by
  ext i j
  simp only [zeroDiag_apply, transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]

/-- `zeroDiag` preserves symmetry. -/
theorem IsSymm.zeroDiag {A : Matrix ι ι α} (hA : A.IsSymm) : (zeroDiag A).IsSymm := by
  rw [IsSymm, ← zeroDiag_transpose, hA.eq]

end Zero

@[simp]
theorem zeroDiag_neg [NegZeroClass α] (A : Matrix ι ι α) : zeroDiag (-A) = -zeroDiag A := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

@[simp]
theorem zeroDiag_add [AddZeroClass α] (A B : Matrix ι ι α) :
    zeroDiag (A + B) = zeroDiag A + zeroDiag B := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

@[simp]
theorem zeroDiag_sub [SubNegZeroMonoid α] (A B : Matrix ι ι α) :
    zeroDiag (A - B) = zeroDiag A - zeroDiag B := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

@[simp]
theorem zeroDiag_smul {R : Type*} [Zero α] [SMulZeroClass R α] (c : R) (A : Matrix ι ι α) :
    zeroDiag (c • A) = c • zeroDiag A := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Every square matrix decomposes as `A = zeroDiag A + diagonal A.diag`. -/
theorem eq_zeroDiag_add_diagonal [AddZeroClass α] (A : Matrix ι ι α) :
    A = zeroDiag A + diagonal A.diag := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Subtracting `diagonal A.diag` from `A` yields `zeroDiag A`. -/
theorem zeroDiag_eq_sub_diagonal [AddGroup α] (A : Matrix ι ι α) :
    zeroDiag A = A - diagonal A.diag :=
  eq_sub_of_add_eq (eq_zeroDiag_add_diagonal A).symm

@[simp]
theorem zeroDiag_conjTranspose [AddMonoid α] [StarAddMonoid α] (A : Matrix ι ι α) :
    zeroDiag Aᴴ = (zeroDiag A)ᴴ := by
  ext i j
  simp only [zeroDiag_apply, conjTranspose_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]

/-- `zeroDiag` preserves Hermitianness. -/
theorem IsHermitian.zeroDiag [AddMonoid α] [StarAddMonoid α] {A : Matrix ι ι α}
    (hA : A.IsHermitian) : (zeroDiag A).IsHermitian := by
  rw [IsHermitian, ← zeroDiag_conjTranspose, hA.eq]

@[simp]
theorem offDiagMaxNorm_zeroDiag [Fintype ι] [SeminormedAddCommGroup α] (A : Matrix ι ι α) :
    offDiagMaxNorm (zeroDiag A) = offDiagMaxNorm A := by
  rw [offDiagMaxNorm_def, offDiagMaxNorm_def]
  congr 1
  refine Finset.sup_congr rfl fun p hp ↦ ?_
  rw [zeroDiag_apply_of_ne A (Finset.mem_offDiag.mp hp).2.2]

end ZeroDiag

/-! ### Trace Norm, Positive/Negative Parts, and Frobenius Inner Product -/

/-- On real matrices, `Matrix.schattenNorm 1` coincides with `Matrix.nuclearNorm`. -/
theorem schattenNorm_one_eq_nuclearNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : schattenNorm 1 A = A.nuclearNorm :=
  (schattenNorm_one A).trans (nuclearNorm_eq_sum_singularValues A).symm

section PosNegPartBasic

open scoped MatrixOrder ComplexOrder

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]

attribute [local instance] Classical.decEq

/-- The positive part `A⁺` of any square matrix over `𝕜` is positive semidefinite. -/
theorem posSemidef_posPart (A : Matrix ι ι 𝕜) : (A⁺).PosSemidef :=
  nonneg_iff_posSemidef.mp (CFC.posPart_nonneg A)

/-- The negative part `A⁻` of any square matrix over `𝕜` is positive semidefinite. -/
theorem posSemidef_negPart (A : Matrix ι ι 𝕜) : (A⁻).PosSemidef :=
  nonneg_iff_posSemidef.mp (CFC.negPart_nonneg A)

/-- Jordan decomposition of a Hermitian matrix into its positive and negative parts:
`A = A⁺ - A⁻`. -/
theorem IsHermitian.eq_posPart_sub_negPart {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    A = A⁺ - A⁻ :=
  (CFC.posPart_sub_negPart A hA.isSelfAdjoint).symm

/-- If a Hermitian matrix `A` has zero diagonal (`A.diag = 0`), then its positive and negative
parts have equal diagonals: `(A⁺).diag = (A⁻).diag`. -/
theorem IsHermitian.diag_posPart_eq_diag_negPart_of_diag_eq_zero {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (h0 : A.diag = 0) : (A⁺).diag = (A⁻).diag := by
  have hsub : (A⁺).diag - (A⁻).diag = 0 := by
    rw [← diag_sub, ← IsHermitian.eq_posPart_sub_negPart hA, h0]
  exact sub_eq_zero.mp hsub

/-- The real part of the Frobenius inner product `(Aᴴ * B).trace` of two positive semidefinite
matrices of the same order is nonnegative. -/
theorem PosSemidef.re_trace_conjTranspose_mul_nonneg {A B : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ RCLike.re (Aᴴ * B).trace := by
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hA.isHermitian.eq, hX, star_eq_conjTranspose, Matrix.mul_assoc, trace_mul_comm]
  exact (RCLike.nonneg_iff.mp (hB.mul_mul_conjTranspose_same X).trace_nonneg).1

end PosNegPartBasic

section SpectralAndFrobenius

open scoped MatrixOrder ComplexOrder

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- For a Hermitian matrix `A`, the Schatten `1`-norm (trace norm) equals the sum of the absolute
values of its eigenvalues. -/
theorem IsHermitian.schattenNorm_one_eq_sum_abs_eigenvalues {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) : schattenNorm 1 A = ∑ i : ι, |hA.eigenvalues i| := by
  rw [schattenNorm_eq_re_trace_rpow, div_self one_ne_zero, Real.rpow_one,
    CFC.rpow_one (CFC.abs A), hA.abs_eq_cfc_abs, hA.trace_cfc, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ RCLike.ofReal_re _

/-- For a Hermitian matrix `A`, the trace norm equals `re Tr(A⁺) + re Tr(A⁻)`. -/
theorem IsHermitian.schattenNorm_one_eq_re_trace_posPart_add_negPart {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) :
    schattenNorm 1 A = RCLike.re (A⁺).trace + RCLike.re (A⁻).trace := by
  have habs : CFC.abs A = A⁺ + A⁻ := (CFC.posPart_add_negPart A hA.isSelfAdjoint).symm
  rw [IsHermitian.schattenNorm_one_eq_sum_abs_eigenvalues hA]
  have htr : ∑ i : ι, |hA.eigenvalues i| = RCLike.re (CFC.abs A).trace := by
    rw [hA.abs_eq_cfc_abs, hA.trace_cfc, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (RCLike.ofReal_re _).symm
  rw [htr, habs, trace_add, map_add]

/-- For a Hermitian matrix `A` with zero diagonal (`A.diag = 0`), the trace norm equals
`2 * ∑ i, re (A⁺ i i)`. -/
theorem IsHermitian.schattenNorm_one_eq_two_mul_sum_re_diag_posPart {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (h0 : A.diag = 0) :
    schattenNorm 1 A = 2 * ∑ i : ι, RCLike.re (A⁺ i i) := by
  have htr_eq : (A⁻).trace = (A⁺).trace := by
    simp only [trace, (IsHermitian.diag_posPart_eq_diag_negPart_of_diag_eq_zero hA h0).symm]
  rw [IsHermitian.schattenNorm_one_eq_re_trace_posPart_add_negPart hA, htr_eq, ← two_mul,
    trace, map_sum]
  rfl

open scoped Matrix.Norms.Frobenius InnerProductSpace in
/-- Unitary conjugation preserves the Frobenius inner product:
`⟪U⋆ * A * U, U⋆ * B * U⟫_𝕜 = ⟪A, B⟫_𝕜`. -/
theorem frobenius_inner_conj_unitary (U : unitaryGroup ι 𝕜) (A B : Matrix ι ι 𝕜) :
    ⟪(star U : Matrix ι ι 𝕜) * A * U, (star U : Matrix ι ι 𝕜) * B * U⟫_𝕜 = ⟪A, B⟫_𝕜 := by
  let u : Matrix ι ι 𝕜 := U
  let uStar : Matrix ι ι 𝕜 := star U
  change ⟪uStar * A * u, uStar * B * u⟫_𝕜 = ⟪A, B⟫_𝕜
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul]
  have hU_mul : u * uStar = 1 := Unitary.coe_mul_star_self U
  have huStar : uStar = uᴴ := by
    simp only [uStar, u, star_eq_conjTranspose]
  have hct : (uStar * A * u)ᴴ = uStar * Aᴴ * u := by
    simp only [huStar, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hprod : (uStar * A * u)ᴴ * (uStar * B * u) = uStar * (Aᴴ * B) * u := by
    rw [hct]
    calc uStar * Aᴴ * u * (uStar * B * u)
        = uStar * (Aᴴ * (u * uStar) * B) * u := by simp only [Matrix.mul_assoc]
      _ = uStar * (Aᴴ * B) * u := by rw [hU_mul, Matrix.mul_one]
  rw [hprod, trace_mul_cycle, hU_mul, Matrix.one_mul]

end SpectralAndFrobenius

end Papers.arxiv_2309_14958
