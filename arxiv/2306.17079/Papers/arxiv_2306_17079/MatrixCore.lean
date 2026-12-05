module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Pasini, "Embeddings and hyperplanes
   of the Lie incidence geometry $A_{n,\{1,n\}}(\mathbb{F})$", arXiv:2306.17079 (v1),
   https://arxiv.org/abs/2306.17079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Atoms
public import Papers.arxiv_2306_17079.SemiPolynomials

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.FinCases

/-!
# Saturation Form, Rank-One Pure Tensors, and Twisted Hyperplane Rigidity

This file formalizes Section 3.0 (the matrix and saturation-form core) and Subsection 4.1
(the case $n \ge 3$ of Section 4) of Antonio Pasini, *Embeddings and hyperplanes of the Lie
incidence geometry $A_{n,\{1,n\}}(\mathbb{F})$* (`arXiv:2306.17079v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_17079.vecMap`: coordinatewise action `x^σ` of a ring endomorphism on a
  vector `Fin (n + 1) → F`.
* `Papers.arxiv_2306_17079.rankOneMatrix`: pure-tensor matrix `x ⊗ ξ` with entries `x i * ξ j`.
* `Papers.arxiv_2306_17079.IsPureMatrix`: predicate characterizing rank-one matrices
  (`isPureMatrix_iff_rank_eq_one`).
* `Papers.arxiv_2306_17079.tracelessSubmodule`: hyperplane `M_{n+1}^0(F)` of null-traced
  matrices, of dimension `(n + 1)^2 - 1`, spanned by null-traced pure tensors
  (`span_pure_traceless_eq`), while twisted null-traced pure tensors span the full matrix space
  (`span_twisted_pure_traceless_eq_top`).
* `Papers.arxiv_2306_17079.saturationForm`: the symmetric nondegenerate saturation bilinear form
  `f(X, Y) = trace(X * Y)`, with orthogonal complement `matrixPerp`.
* `Papers.arxiv_2306_17079.matrixPerp_inf_tracelessSubmodule_eq_iff`: exact span equivalence for
  intersections with `tracelessSubmodule`.
* `Papers.arxiv_2306_17079.rankOneMatrix_mem_matrixPerp_iff`: characterization of
  `x ⊗ ξ ∈ M^⊥` as `ξ · (M *ᵥ x) = 0`.
* `Papers.arxiv_2306_17079.rank_eq_one_of_twisted_perp_equiv_ge_three`: if `n ≥ 3`, `ρ ≠ σ` with
  `σ ≠ id`, and matrices `M, N` (`N ≠ 0`) satisfy `ξ · (M *ᵥ x^ρ) = 0 ↔ ξ · (N *ᵥ x^σ) = 0` on all
  null-traced pure tensors `x ⊗ ξ`, then `N.rank = 1`.

## Source correspondence

* Section 1.1.2, line 108 (`\mathbf{x}^\sigma`): `vecMap`.
* Section 2.1, lines 228–234 (`M_{n+1}^0`, `\mathbf{x}\otimes\xi`, `\mathrm{Pure}`):
  `tracelessSubmodule`, `rankOneMatrix`, `IsPureMatrix`, `isPureMatrix_iff_rank_eq_one`.
* Section 3, eqs. (2)–(4) (`\label{f1}`–`\label{f3}`), lines 303–324: `saturationForm`,
  `saturationForm_apply_sum`, `saturationForm_isSymm`, `saturationForm_rankOneMatrix`,
  `saturationForm_nondegenerate`, `span_pure_traceless_eq`, `span_twisted_pure_traceless_eq_top`,
  `matrixPerp`, `matrixPerp_one`, `matrixPerp_eq_iff`, `matrixPerp_eq_tracelessSubmodule_iff`.
* Proposition 3.1 (`\label{prop0}`, lines 328–331): `matrixPerp_inf_tracelessSubmodule_eq_iff`.
* Proposition 3.2 (`\label{prop1}`, lines 335–337): `rankOneMatrix_mem_matrixPerp_iff`.
* Section 4, eqs. (7)–(8):
  `forall_dotProduct_mulVec_iff_span_eq`.
* Subsection 4.1, Lemmas 4.2–4.4 (`\label{nuovo 1}`–`\label{nuovo 3}`) and case `n ≥ 3` of
  Proposition 4.1: `finrank_span_four_eq_and_le_three`, `mulVec_mem_span_two`,
  `rank_eq_one_of_exists_mulVec_not_mem`, `rank_eq_one_of_twisted_perp_equiv_ge_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_17079

open Matrix Submodule

/-! ### Coordinatewise automorphism action and rank-one pure-tensor matrices -/

section PureMatrices

variable {n : ℕ} {F : Type*} [Field F]

/-- Coordinatewise action $\mathbf{x}^\sigma = (\sigma(x_i))_{i=0}^n$ of a ring endomorphism on a
coordinate vector `Fin (n + 1) → F`. -/
def vecMap (σ : F →+* F) (x : Fin (n + 1) → F) : Fin (n + 1) → F :=
  fun i ↦ σ (x i)

lemma vecMap_def (σ : F →+* F) (x : Fin (n + 1) → F) :
    vecMap σ x = fun i ↦ σ (x i) :=
  rfl

@[simp, grind =]
lemma vecMap_apply (σ : F →+* F) (x : Fin (n + 1) → F) (i : Fin (n + 1)) :
    vecMap σ x i = σ (x i) :=
  rfl

@[simp, grind =]
lemma vecMap_zero (σ : F →+* F) : vecMap σ (0 : Fin (n + 1) → F) = 0 := by
  ext i
  simp

@[simp, grind =]
lemma vecMap_add (σ : F →+* F) (x y : Fin (n + 1) → F) :
    vecMap σ (x + y) = vecMap σ x + vecMap σ y := by
  ext i
  simp

@[simp, grind =]
lemma vecMap_neg (σ : F →+* F) (x : Fin (n + 1) → F) :
    vecMap σ (-x) = -vecMap σ x := by
  ext i
  simp

@[simp, grind =]
lemma vecMap_sub (σ : F →+* F) (x y : Fin (n + 1) → F) :
    vecMap σ (x - y) = vecMap σ x - vecMap σ y := by
  ext i
  simp

@[simp, grind =]
lemma vecMap_smul (σ : F →+* F) (c : F) (x : Fin (n + 1) → F) :
    vecMap σ (c • x) = σ c • vecMap σ x := by
  ext i
  simp

@[simp, grind =]
lemma vecMap_id (x : Fin (n + 1) → F) : vecMap (RingHom.id F) x = x :=
  rfl

@[simp, grind =]
lemma vecMap_comp (ρ σ : F →+* F) (x : Fin (n + 1) → F) :
    vecMap (ρ.comp σ) x = vecMap ρ (vecMap σ x) :=
  rfl

@[simp, grind =]
lemma vecMap_eq_zero_iff (σ : F →+* F) {x : Fin (n + 1) → F} :
    vecMap σ x = 0 ↔ x = 0 := by
  simp [funext_iff]

@[simp, grind =]
lemma vecMap_single (σ : F →+* F) (i : Fin (n + 1)) (a : F) :
    vecMap σ (Pi.single i a) = Pi.single i (σ a) := by
  ext j
  by_cases h : j = i <;> simp [h]

@[grind =]
lemma vecMap_single_one (σ : F →+* F) (i : Fin (n + 1)) :
    vecMap σ (Pi.single i (1 : F)) = Pi.single i 1 := by
  simp

/-- Pure-tensor matrix $\mathbf{x} \otimes \xi = \mathbf{x}\xi$ with $(i, j)$-entry
`x i * ξ j`. -/
def rankOneMatrix (x ξ : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j ↦ x i * ξ j

lemma rankOneMatrix_def (x ξ : Fin (n + 1) → F) :
    rankOneMatrix x ξ = Matrix.of fun i j ↦ x i * ξ j :=
  rfl

@[simp, grind =]
lemma rankOneMatrix_apply (x ξ : Fin (n + 1) → F) (i j : Fin (n + 1)) :
    rankOneMatrix x ξ i j = x i * ξ j :=
  rfl

lemma rankOneMatrix_eq_vecMulVec (x ξ : Fin (n + 1) → F) :
    rankOneMatrix x ξ = Matrix.vecMulVec x ξ :=
  rfl

@[simp, grind =]
lemma trace_rankOneMatrix (x ξ : Fin (n + 1) → F) :
    (rankOneMatrix x ξ).trace = dotProduct ξ x := by
  simp only [rankOneMatrix_eq_vecMulVec, trace_vecMulVec, dotProduct_comm]

@[simp, grind =]
lemma rankOneMatrix_mulVec (x ξ y : Fin (n + 1) → F) :
    (rankOneMatrix x ξ).mulVec y = dotProduct ξ y • x := by
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm, mul_left_comm, Finset.mul_sum]

@[simp, grind =]
lemma rankOneMatrix_smul_left (c : F) (x ξ : Fin (n + 1) → F) :
    rankOneMatrix (c • x) ξ = c • rankOneMatrix x ξ := by
  ext i j
  simp [mul_assoc]

@[simp, grind =]
lemma rankOneMatrix_smul_right (x : Fin (n + 1) → F) (c : F) (ξ : Fin (n + 1) → F) :
    rankOneMatrix x (c • ξ) = c • rankOneMatrix x ξ := by
  ext i j
  simp [mul_left_comm]

@[simp, grind =]
lemma rankOneMatrix_add_left (x y ξ : Fin (n + 1) → F) :
    rankOneMatrix (x + y) ξ = rankOneMatrix x ξ + rankOneMatrix y ξ := by
  ext i j
  simp [add_mul]

@[simp, grind =]
lemma rankOneMatrix_add_right (x ξ υ : Fin (n + 1) → F) :
    rankOneMatrix x (ξ + υ) = rankOneMatrix x ξ + rankOneMatrix x υ := by
  ext i j
  simp [mul_add]

@[simp, grind =]
lemma rankOneMatrix_zero_left (ξ : Fin (n + 1) → F) :
    rankOneMatrix (0 : Fin (n + 1) → F) ξ = 0 := by
  ext i j
  simp

@[simp, grind =]
lemma rankOneMatrix_zero_right (x : Fin (n + 1) → F) :
    rankOneMatrix x (0 : Fin (n + 1) → F) = 0 := by
  ext i j
  simp

@[simp, grind =]
lemma rankOneMatrix_eq_zero_iff {x ξ : Fin (n + 1) → F} :
    rankOneMatrix x ξ = 0 ↔ x = 0 ∨ ξ = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    · refine Or.inr ?_
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      ext j
      have hij := congr_fun (congr_fun h i) j
      simp only [rankOneMatrix_apply, Matrix.zero_apply, mul_eq_zero] at hij
      exact hij.resolve_left hi
  · rintro (rfl | rfl) <;> simp

@[simp, grind =]
lemma rankOneMatrix_neg_right (x ξ : Fin (n + 1) → F) :
    rankOneMatrix x (-ξ) = -rankOneMatrix x ξ := by
  ext i j
  simp

@[simp, grind =]
lemma rankOneMatrix_sub_right (x ξ υ : Fin (n + 1) → F) :
    rankOneMatrix x (ξ - υ) = rankOneMatrix x ξ - rankOneMatrix x υ := by
  ext i j
  simp [mul_sub]

@[simp, grind =]
lemma rankOneMatrix_single (i j : Fin (n + 1)) :
    rankOneMatrix (Pi.single i (1 : F)) (Pi.single j (1 : F)) = Matrix.single i j 1 := by
  ext r s
  simp only [rankOneMatrix_apply, Pi.single_apply, Matrix.single_apply]
  split_ifs <;> simp_all

/-- A matrix is pure ($\mathrm{Pure}(M_{n+1}(\mathbb{F}))$) if it is a pure tensor
`rankOneMatrix x ξ` for nonzero vectors `x` and `ξ`. -/
def IsPureMatrix (X : Matrix (Fin (n + 1)) (Fin (n + 1)) F) : Prop :=
  ∃ x ξ : Fin (n + 1) → F, x ≠ 0 ∧ ξ ≠ 0 ∧ X = rankOneMatrix x ξ

lemma isPureMatrix_def (X : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    IsPureMatrix X ↔ ∃ x ξ : Fin (n + 1) → F, x ≠ 0 ∧ ξ ≠ 0 ∧ X = rankOneMatrix x ξ :=
  Iff.rfl

lemma rankOneMatrix_isPureMatrix {x ξ : Fin (n + 1) → F} (hx : x ≠ 0) (hξ : ξ ≠ 0) :
    IsPureMatrix (rankOneMatrix x ξ) :=
  ⟨x, ξ, hx, hξ, rfl⟩

/-- A matrix in $M_{n+1}(\mathbb{F})$ is pure if and only if its rank is `1`. -/
theorem isPureMatrix_iff_rank_eq_one {X : Matrix (Fin (n + 1)) (Fin (n + 1)) F} :
    IsPureMatrix X ↔ X.rank = 1 := by
  constructor
  · rintro ⟨x, ξ, hx, hξ, rfl⟩
    refine le_antisymm ?_ ?_
    · rw [rankOneMatrix_eq_vecMulVec]
      exact Matrix.rank_vecMulVec_le x ξ
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hξ
      have hne : LinearMap.range (rankOneMatrix x ξ).mulVecLin ≠ ⊥ := by
        rw [Submodule.ne_bot_iff]
        refine ⟨(rankOneMatrix x ξ).mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩, ?_⟩
        rw [rankOneMatrix_mulVec, dotProduct_single_one]
        exact smul_ne_zero hj hx
      exact Nat.one_le_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp hne)
  · intro hrank
    have hfin : Module.finrank F (LinearMap.range X.mulVecLin) = 1 := hrank
    rw [finrank_eq_one_iff'] at hfin
    obtain ⟨x, hx, hxspan⟩ := hfin
    have hx0 : (x : Fin (n + 1) → F) ≠ 0 := Subtype.coe_ne_coe.mpr hx
    have hcoeff : ∀ j : Fin (n + 1),
        ∃ c : F, c • (x : Fin (n + 1) → F) = X.mulVec (Pi.single j 1) := by
      intro j
      exact hxspan ⟨X.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ |>.imp fun c hc ↦
        congr_arg Subtype.val hc
    choose ξ hξ using hcoeff
    have hX : X = rankOneMatrix (x : Fin (n + 1) → F) ξ := by
      ext i j
      have hij := congr_fun (hξ j) i
      simpa [Matrix.mulVec_single_one, mul_comm] using hij.symm
    refine ⟨x, ξ, hx0, ?_, hX⟩
    intro hξ0
    have hX0 : X = 0 := by rw [hX, hξ0, rankOneMatrix_zero_right]
    rw [hX0, Matrix.rank_zero] at hrank
    exact one_ne_zero hrank.symm

/-! ### Traceless hyperplane and spanning properties -/

variable (n F)

/-- The hyperplane $M_{n+1}^0(\mathbb{F})$ of null-traced $(n+1) \times (n+1)$ matrices. -/
def tracelessSubmodule : Submodule F (Matrix (Fin (n + 1)) (Fin (n + 1)) F) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin (n + 1)) F F)

variable {n F}

lemma tracelessSubmodule_def :
    tracelessSubmodule n F = LinearMap.ker (Matrix.traceLinearMap (Fin (n + 1)) F F) :=
  rfl

@[simp, grind =]
lemma mem_tracelessSubmodule_iff {X : Matrix (Fin (n + 1)) (Fin (n + 1)) F} :
    X ∈ tracelessSubmodule n F ↔ X.trace = 0 :=
  Iff.rfl

/-- The hyperplane $M_{n+1}^0(\mathbb{F})$ has dimension $(n+1)^2 - 1$. -/
theorem finrank_tracelessSubmodule :
    Module.finrank F (tracelessSubmodule n F) = (n + 1) ^ 2 - 1 := by
  have hsurj : Function.Surjective (Matrix.traceLinearMap (Fin (n + 1)) F F) :=
    Matrix.trace_surjective
  have hrange : LinearMap.range (Matrix.traceLinearMap (Fin (n + 1)) F F) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hrn := (Matrix.traceLinearMap (Fin (n + 1)) F F).finrank_range_add_finrank_ker
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_matrix, Module.finrank_self,
    Fintype.card_fin, mul_one, ← pow_two] at hrn
  change 1 + Module.finrank F (tracelessSubmodule n F) = (n + 1) ^ 2 at hrn
  omega

/-- The traceless hyperplane $M_{n+1}^0(\mathbb{F})$ is a coatom (maximal proper subspace) of
$M_{n+1}(\mathbb{F})$. -/
theorem isCoatom_tracelessSubmodule : IsCoatom (tracelessSubmodule n F) := by
  refine ⟨?_, fun K hK ↦ ?_⟩
  · intro htop
    have hmem : Matrix.single (0 : Fin (n + 1)) 0 (1 : F) ∈ tracelessSubmodule n F := by
      rw [htop]
      exact Submodule.mem_top
    rw [mem_tracelessSubmodule_iff, Matrix.trace_single_eq_same] at hmem
    exact one_ne_zero hmem
  · obtain ⟨Y, hYK, hYn⟩ := IsConcreteLE.exists_of_lt hK
    rw [mem_tracelessSubmodule_iff] at hYn
    rw [eq_top_iff]
    intro Z _
    have htr : (Z - (Z.trace / Y.trace) • Y) ∈ tracelessSubmodule n F := by
      rw [mem_tracelessSubmodule_iff, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
        div_mul_cancel₀ _ hYn, sub_self]
    have hZsub : Z - (Z.trace / Y.trace) • Y ∈ K := hK.le htr
    simpa using K.add_mem hZsub (K.smul_mem (Z.trace / Y.trace) hYK)

private lemma single_ne_zero_mem_twisted {σ : F →+* F} {i j : Fin (n + 1)} (hij : i ≠ j) :
    Matrix.single i j (1 : F) ∈
      Submodule.span F {X : Matrix (Fin (n + 1)) (Fin (n + 1)) F |
        ∃ x ξ : Fin (n + 1) → F, x ≠ 0 ∧ ξ ≠ 0 ∧ dotProduct ξ x = 0 ∧
          X = rankOneMatrix (vecMap σ x) ξ} := by
  refine Submodule.subset_span ⟨Pi.single i 1, Pi.single j 1, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp [hij.symm]
  · simp

private lemma single_diag_sub_mem_twisted {σ : F →+* F} {i j : Fin (n + 1)} (hij : i ≠ j) :
    Matrix.single i i (1 : F) - Matrix.single j j 1 ∈
      Submodule.span F {X : Matrix (Fin (n + 1)) (Fin (n + 1)) F |
        ∃ x ξ : Fin (n + 1) → F, x ≠ 0 ∧ ξ ≠ 0 ∧ dotProduct ξ x = 0 ∧
          X = rankOneMatrix (vecMap σ x) ξ} := by
  let x : Fin (n + 1) → F := Pi.single i 1 + Pi.single j 1
  let ξ : Fin (n + 1) → F := Pi.single i 1 - Pi.single j 1
  have hx : x ≠ 0 := by
    intro h
    have hi := congr_fun h i
    simp [x, hij.symm] at hi
  have hξ : ξ ≠ 0 := by
    intro h
    have hi := congr_fun h i
    simp [ξ, hij.symm] at hi
  have hdot : dotProduct ξ x = 0 := by
    simp [x, ξ, dotProduct_add, hij, hij.symm]
  have hvec : vecMap σ x = x := by
    simp [x]
  have hmem : rankOneMatrix (vecMap σ x) ξ ∈
      Submodule.span F {X : Matrix (Fin (n + 1)) (Fin (n + 1)) F |
        ∃ x ξ : Fin (n + 1) → F, x ≠ 0 ∧ ξ ≠ 0 ∧ dotProduct ξ x = 0 ∧
          X = rankOneMatrix (vecMap σ x) ξ} :=
    Submodule.subset_span ⟨x, ξ, hx, hξ, hdot, rfl⟩
  have hdecomp : rankOneMatrix x ξ =
      (Matrix.single i i (1 : F) - Matrix.single j j 1) +
        (Matrix.single j i 1 - Matrix.single i j 1) := by
    simp only [x, ξ, rankOneMatrix_add_left, rankOneMatrix_sub_right, rankOneMatrix_single]
    abel
  have hoff : Matrix.single j i (1 : F) - Matrix.single i j 1 ∈
      Submodule.span F {X : Matrix (Fin (n + 1)) (Fin (n + 1)) F |
        ∃ x ξ : Fin (n + 1) → F, x ≠ 0 ∧ ξ ≠ 0 ∧ dotProduct ξ x = 0 ∧
          X = rankOneMatrix (vecMap σ x) ξ} :=
    Submodule.sub_mem _ (single_ne_zero_mem_twisted hij.symm)
      (single_ne_zero_mem_twisted hij)
  rw [hvec, hdecomp] at hmem
  simpa using Submodule.sub_mem _ hmem hoff

private lemma traceless_decomp {X : Matrix (Fin (n + 1)) (Fin (n + 1)) F}
    (hX : X.trace = 0) :
    X = (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, X i j • Matrix.single i j 1) +
      ∑ i : Fin (n + 1), X i i • (Matrix.single i i 1 - Matrix.single 0 0 1) := by
  ext r s
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, Matrix.single_apply]
  by_cases hrs : r = s
  · subst hrs
    have h1 : (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i,
        X i j * if i = r ∧ j = r then (1 : F) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      split_ifs with h
      · exact absurd (h.2.trans h.1.symm) hji
      · simp
    rw [show (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i,
        X i j * if i = r ∧ j = r then (1 : F) else 0) = 0 from h1, zero_add]
    by_cases hr0 : r = 0
    · subst hr0
      have htr : ∑ i : Fin (n + 1), X i i = 0 := by simpa [Matrix.trace] using hX
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1)))] at htr ⊢
      simp only [and_self, ↓reduceIte, sub_self, mul_zero, zero_add]
      rw [eq_neg_of_add_eq_zero_left htr, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
      simp [hi0]
    · rw [Finset.sum_eq_single r]
      · simp [Ne.symm hr0]
      · intro i _ hir
        simp [hir, Ne.symm hr0]
      · simp
  · have h2 : (∑ i : Fin (n + 1), X i i * ((if i = r ∧ i = s then (1 : F) else 0) -
        if (0 : Fin (n + 1)) = r ∧ (0 : Fin (n + 1)) = s then (1 : F) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h1 : ¬ (i = r ∧ i = s) := fun ⟨h₁, h₂⟩ ↦ hrs (h₁.symm.trans h₂)
      have h2' : ¬ ((0 : Fin (n + 1)) = r ∧ (0 : Fin (n + 1)) = s) :=
        fun ⟨h₁, h₂⟩ ↦ hrs (h₁.symm.trans h₂)
      simp [h1, h2']
    rw [show (∑ i : Fin (n + 1), X i i * ((if i = r ∧ i = s then (1 : F) else 0) -
        if (0 : Fin (n + 1)) = r ∧ (0 : Fin (n + 1)) = s then (1 : F) else 0)) = 0 from h2,
      add_zero]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp
      · intro j _ hjs
        simp [hjs]
      · intro hs
        exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hrs, Finset.mem_univ s⟩) hs
    · intro i _ hir
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hir]
    · simp

private lemma tracelessSubmodule_le_span_twisted (σ : F →+* F) :
    tracelessSubmodule n F ≤
      Submodule.span F {X : Matrix (Fin (n + 1)) (Fin (n + 1)) F |
        ∃ x ξ : Fin (n + 1) → F, x ≠ 0 ∧ ξ ≠ 0 ∧ dotProduct ξ x = 0 ∧
          X = rankOneMatrix (vecMap σ x) ξ} := by
  intro X hX
  rw [mem_tracelessSubmodule_iff] at hX
  rw [traceless_decomp hX]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j hj ↦ ?_)
    (Submodule.sum_mem _ fun i _ ↦ ?_)
  · exact Submodule.smul_mem _ _
      (single_ne_zero_mem_twisted (σ := σ) (Finset.ne_of_mem_erase hj).symm)
  · by_cases hi0 : i = 0
    · subst hi0
      simp
    · exact Submodule.smul_mem _ _ (single_diag_sub_mem_twisted (σ := σ) hi0)

/-- The null-traced pure tensors $\mathrm{Pure}(M_{n+1}^0(\mathbb{F}))$ span
$M_{n+1}^0(\mathbb{F})$. -/
theorem span_pure_traceless_eq :
    Submodule.span F {X : Matrix (Fin (n + 1)) (Fin (n + 1)) F |
      ∃ x ξ : Fin (n + 1) → F, x ≠ 0 ∧ ξ ≠ 0 ∧ dotProduct ξ x = 0 ∧
        X = rankOneMatrix x ξ} = tracelessSubmodule n F := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro X ⟨x, ξ, _, _, hdot, rfl⟩
    simp [hdot]
  · simpa using tracelessSubmodule_le_span_twisted (n := n) (F := F) (RingHom.id F)

/-- When `1 ≤ n` and `σ ≠ id`, the twisted pure tensors
`{rankOneMatrix (vecMap σ x) ξ | x ≠ 0, ξ ≠ 0, dotProduct ξ x = 0}` span the entire matrix
space $M_{n+1}(\mathbb{F})$. -/
theorem span_twisted_pure_traceless_eq_top (hn : 1 ≤ n) {σ : F ≃+* F}
    (hσ : σ ≠ RingEquiv.refl F) :
    Submodule.span F {X : Matrix (Fin (n + 1)) (Fin (n + 1)) F |
      ∃ x ξ : Fin (n + 1) → F, x ≠ 0 ∧ ξ ≠ 0 ∧ dotProduct ξ x = 0 ∧
        X = rankOneMatrix (vecMap σ.toRingHom x) ξ} = ⊤ := by
  let S : Submodule F (Matrix (Fin (n + 1)) (Fin (n + 1)) F) :=
    Submodule.span F {X : Matrix (Fin (n + 1)) (Fin (n + 1)) F |
      ∃ x ξ : Fin (n + 1) → F, x ≠ 0 ∧ ξ ≠ 0 ∧ dotProduct ξ x = 0 ∧
        X = rankOneMatrix (vecMap σ.toRingHom x) ξ}
  have hle : tracelessSubmodule n F ≤ S :=
    tracelessSubmodule_le_span_twisted (n := n) (F := F) σ.toRingHom
  obtain ⟨t, ht⟩ : ∃ t : F, σ t ≠ t := by
    by_contra! hall
    apply hσ
    ext t
    exact hall t
  let i₀ : Fin (n + 1) := 0
  let i₁ : Fin (n + 1) := ⟨1, Nat.succ_lt_succ hn⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let x : Fin (n + 1) → F := t • Pi.single i₀ 1 + Pi.single i₁ 1
  let ξ : Fin (n + 1) → F := Pi.single i₀ 1 - t • Pi.single i₁ 1
  have hx : x ≠ 0 := by
    intro h
    have hi := congr_fun h i₁
    simp [x, hne.symm] at hi
  have hξ : ξ ≠ 0 := by
    intro h
    have hi := congr_fun h i₀
    simp [ξ, hne] at hi
  have hdot : dotProduct ξ x = 0 := by
    simp [x, ξ, dotProduct_add, dotProduct_smul, hne, hne.symm]
  let X : Matrix (Fin (n + 1)) (Fin (n + 1)) F := rankOneMatrix (vecMap σ.toRingHom x) ξ
  have hXS : X ∈ S := Submodule.subset_span ⟨x, ξ, hx, hξ, hdot, rfl⟩
  have hXnot : X ∉ tracelessSubmodule n F := by
    rw [mem_tracelessSubmodule_iff, trace_rankOneMatrix]
    have htr : dotProduct ξ (vecMap σ.toRingHom x) = σ t - t := by
      simp [x, ξ, vecMap_add, vecMap_smul, dotProduct_add, dotProduct_smul,
        hne, hne.symm, sub_eq_add_neg]
    rw [htr]
    exact sub_ne_zero.mpr ht
  exact isCoatom_tracelessSubmodule.lt_iff.mp (lt_of_le_of_ne hle fun h ↦ hXnot (h ▸ hXS))

end PureMatrices

/-! ### The saturation form and orthogonality -/

section SaturationForm

variable (n : ℕ) (F : Type*) [Field F]

/-- The saturation symmetric bilinear form $f(X, Y) = \mathrm{trace}(XY)$ on
$M_{n+1}(\mathbb{F})$. -/
noncomputable def saturationForm :
    LinearMap.BilinForm F (Matrix (Fin (n + 1)) (Fin (n + 1)) F) :=
  LinearMap.mk₂ F (fun X Y ↦ (X * Y).trace)
    (fun X₁ X₂ Y ↦ by simp [Matrix.add_mul])
    (fun c X Y ↦ by simp)
    (fun X Y₁ Y₂ ↦ by simp [Matrix.mul_add])
    (fun c X Y ↦ by simp)

variable {n F}

@[simp, grind =]
lemma saturationForm_apply (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    saturationForm n F X Y = (X * Y).trace :=
  rfl

/-- Coordinate expansion $f(X, Y) = \sum_{i, j} X_{i, j} Y_{j, i}$ of the saturation form. -/
theorem saturationForm_apply_sum (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    saturationForm n F X Y = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), X i j * Y j i := by
  simp [saturationForm_apply, Matrix.trace, Matrix.mul_apply]

/-- The saturation form is symmetric. -/
theorem saturationForm_isSymm : (saturationForm n F).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]
  intro X Y
  exact Matrix.trace_mul_comm X Y

/-- Formula for the saturation form on pure tensors:
$f(\mathbf{x} \otimes \xi, \mathbf{y} \otimes \upsilon) = \upsilon(\mathbf{x})\,\xi(\mathbf{y})$. -/
@[grind =]
theorem saturationForm_rankOneMatrix (x ξ y υ : Fin (n + 1) → F) :
    saturationForm n F (rankOneMatrix x ξ) (rankOneMatrix y υ) =
      dotProduct υ x * dotProduct ξ y := by
  rw [saturationForm_apply_sum]
  calc
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (x i * ξ j) * (y j * υ i)
        = ∑ i : Fin (n + 1), (υ i * x i) * ∑ j : Fin (n + 1), ξ j * y j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = dotProduct υ x * dotProduct ξ y := by
          rw [← Finset.sum_mul]
          rfl

/-- A pure tensor is isotropic for the saturation form if and only if it is null-traced. -/
theorem saturationForm_rankOneMatrix_self_eq_zero_iff (x ξ : Fin (n + 1) → F) :
    saturationForm n F (rankOneMatrix x ξ) (rankOneMatrix x ξ) = 0 ↔ dotProduct ξ x = 0 := by
  rw [saturationForm_rankOneMatrix, mul_self_eq_zero]

/-- The saturation form on $M_{n+1}(\mathbb{F})$ is nondegenerate. -/
theorem saturationForm_nondegenerate : (saturationForm n F).Nondegenerate := by
  have hleft : ∀ X, (∀ Y, saturationForm n F X Y = 0) → X = 0 := by
    intro X hX
    ext i j
    have hij := hX (Matrix.single j i (1 : F))
    rw [saturationForm_apply, Matrix.trace_mul_single] at hij
    simpa using hij
  refine ⟨hleft, fun Y hY ↦ hleft Y fun X ↦ ?_⟩
  rw [saturationForm_isSymm.eq]
  exact hY X

/-- The orthogonal complement $M^{\perp_f}$ of a matrix `M` with respect to the saturation form. -/
noncomputable def matrixPerp (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    Submodule F (Matrix (Fin (n + 1)) (Fin (n + 1)) F) :=
  LinearMap.ker (saturationForm n F M)

lemma matrixPerp_def (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    matrixPerp M = LinearMap.ker (saturationForm n F M) :=
  rfl

@[simp, grind =]
lemma mem_matrixPerp_iff {M Y : Matrix (Fin (n + 1)) (Fin (n + 1)) F} :
    Y ∈ matrixPerp M ↔ saturationForm n F M Y = 0 :=
  Iff.rfl

lemma matrixPerp_eq_orthogonal (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    matrixPerp M = (saturationForm n F).orthogonal (F ∙ M) := by
  ext Y
  rw [mem_matrixPerp_iff, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h Z hZ
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hZ
    simp [h]
  · intro h
    exact h M (Submodule.mem_span_singleton_self M)

/-- The orthogonal complement of the identity matrix under the saturation form is
$M_{n+1}^0(\mathbb{F})$. -/
@[simp]
theorem matrixPerp_one :
    matrixPerp (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) = tracelessSubmodule n F := by
  ext Y
  simp [mem_matrixPerp_iff, mem_tracelessSubmodule_iff]

/-- A nonzero matrix and any matrix `N` have the same orthogonal complement under the saturation
form if and only if `M = c • N` for a unit `c : Fˣ`. -/
theorem matrixPerp_eq_iff {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) F}
    (hM : M ≠ 0) :
    matrixPerp M = matrixPerp N ↔ ∃ c : Fˣ, M = c • N := by
  rw [matrixPerp_eq_orthogonal, matrixPerp_eq_orthogonal]
  have horth :
      (saturationForm n F).orthogonal (F ∙ M) = (saturationForm n F).orthogonal (F ∙ N) ↔
        F ∙ M = F ∙ N := by
    constructor
    · intro h
      have h1 := congr_arg (saturationForm n F).orthogonal h
      rwa [LinearMap.BilinForm.orthogonal_orthogonal saturationForm_nondegenerate
        saturationForm_isSymm.isRefl,
        LinearMap.BilinForm.orthogonal_orthogonal saturationForm_nondegenerate
        saturationForm_isSymm.isRefl] at h1
    · intro h
      rw [h]
  rw [horth]
  constructor
  · intro hspan
    have hmem : M ∈ F ∙ N := by
      rw [← hspan]
      exact Submodule.mem_span_singleton_self M
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hM (by simpa using hc.symm)
    exact ⟨Units.mk0 c hc0, hc.symm⟩
  · rintro ⟨c, rfl⟩
    ext X
    simp only [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a * (c : F), by change (a * (c : F)) • N = a • ((c : F) • N); rw [smul_smul]⟩
    · rintro ⟨a, rfl⟩
      refine ⟨a * (c⁻¹ : F), ?_⟩
      change (a * (c : F)⁻¹) • ((c : F) • N) = a • N
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ c.ne_zero, mul_one]

/-- A nonzero matrix has $M^{\perp_f} = M_{n+1}^0(\mathbb{F})$ if and only if $M$ is a nonzero
scalar multiple of the identity matrix. -/
theorem matrixPerp_eq_tracelessSubmodule_iff {M : Matrix (Fin (n + 1)) (Fin (n + 1)) F}
    (hM : M ≠ 0) :
    matrixPerp M = tracelessSubmodule n F ↔ ∃ c : Fˣ, M = c • 1 := by
  rw [← matrixPerp_one]
  exact matrixPerp_eq_iff hM

/-- For any matrices $M, N$, $M^{\perp_f} \cap M_{n+1}^0(\mathbb{F}) =
N^{\perp_f} \cap M_{n+1}^0(\mathbb{F})$ if and only if $\langle M, I \rangle =
\langle N, I \rangle$. -/
theorem matrixPerp_inf_tracelessSubmodule_eq_iff
    (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    matrixPerp M ⊓ tracelessSubmodule n F = matrixPerp N ⊓ tracelessSubmodule n F ↔
      Submodule.span F {M, 1} = Submodule.span F {N, 1} := by
  have hperp (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
      matrixPerp A ⊓ tracelessSubmodule n F =
        (saturationForm n F).orthogonal (Submodule.span F {A, 1}) := by
    ext Y
    simp only [Submodule.mem_inf, mem_matrixPerp_iff, mem_tracelessSubmodule_iff,
      LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · rintro ⟨hAY, hY⟩ Z hZ
      rw [Submodule.mem_span_pair] at hZ
      obtain ⟨a, b, rfl⟩ := hZ
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hAY, mul_zero, zero_add]
      have h1Y : saturationForm n F 1 Y = 0 := by simpa using hY
      rw [h1Y, mul_zero]
    · intro h
      refine ⟨h A (Submodule.subset_span (by simp)), ?_⟩
      simpa using h 1 (Submodule.subset_span (by simp))
  rw [hperp M, hperp N]
  constructor
  · intro h
    have h1 := congr_arg (saturationForm n F).orthogonal h
    rwa [LinearMap.BilinForm.orthogonal_orthogonal saturationForm_nondegenerate
      saturationForm_isSymm.isRefl,
      LinearMap.BilinForm.orthogonal_orthogonal saturationForm_nondegenerate
      saturationForm_isSymm.isRefl] at h1
  · intro h
    rw [h]

/-- Saturation pairing of a matrix $M$ with a pure tensor $\mathbf{x} \otimes \xi$ equals
$\xi M \mathbf{x}$. -/
@[grind =]
theorem saturationForm_rankOneMatrix_left (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (x ξ : Fin (n + 1) → F) :
    saturationForm n F M (rankOneMatrix x ξ) = dotProduct ξ (M.mulVec x) := by
  rw [saturationForm_apply_sum]
  simp only [rankOneMatrix_apply, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- A pure tensor $\mathbf{x} \otimes \xi$ lies in $M^{\perp_f}$ if and only if
$\xi M \mathbf{x} = 0$. -/
theorem rankOneMatrix_mem_matrixPerp_iff (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (x ξ : Fin (n + 1) → F) :
    rankOneMatrix x ξ ∈ matrixPerp M ↔ dotProduct ξ (M.mulVec x) = 0 := by
  rw [mem_matrixPerp_iff, saturationForm_rankOneMatrix_left]

end SaturationForm

/-! ### Equivalence of orthogonal vanishing and two-dimensional spans -/

section SpanReformulation

variable {n : ℕ} {F : Type*} [Field F]

private lemma dual_eq_dotProduct (φ : Module.Dual F (Fin (n + 1) → F)) :
    ∃ ξ : Fin (n + 1) → F, ∀ w : Fin (n + 1) → F, dotProduct ξ w = φ w := by
  refine ⟨fun i ↦ φ (Pi.single i 1), fun w ↦ ?_⟩
  have hw : w = ∑ i : Fin (n + 1), w i • Pi.single i (1 : F) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hw]
  simp [map_sum, map_smul, smul_eq_mul, dotProduct, mul_comm]

private lemma span_pair_le_of_forall_dotProduct_imp
    {x u v : Fin (n + 1) → F}
    (himp : ∀ ξ : Fin (n + 1) → F, ξ ≠ 0 → dotProduct ξ x = 0 →
      dotProduct ξ u = 0 → dotProduct ξ v = 0) :
    Submodule.span F {x, v} ≤ Submodule.span F {x, u} := by
  let W : Submodule F (Fin (n + 1) → F) := Submodule.span F {x, u}
  rw [Submodule.span_le, Set.pair_subset_iff]
  refine ⟨Submodule.subset_span (by simp), ?_⟩
  by_contra hvW
  have hvann : ¬ ∀ φ ∈ W.dualAnnihilator, (φ : Module.Dual F (Fin (n + 1) → F)) v = 0 := by
    rwa [Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  push Not at hvann
  obtain ⟨φ, hφW, hφv⟩ := hvann
  obtain ⟨ξ, hξ⟩ := dual_eq_dotProduct φ
  have hξ0 : ξ ≠ 0 := by
    intro h0
    apply hφv
    rw [← hξ v, h0, zero_dotProduct]
  have hξx : dotProduct ξ x = 0 := by
    rw [hξ]
    exact (Submodule.mem_dualAnnihilator φ).mp hφW x (Submodule.subset_span (by simp))
  have hξu : dotProduct ξ u = 0 := by
    rw [hξ]
    exact (Submodule.mem_dualAnnihilator φ).mp hφW u (Submodule.subset_span (by simp))
  have hξv : dotProduct ξ v = 0 := himp ξ hξ0 hξx hξu
  exact hφv ((hξ v).symm.trans hξv)

/-- Condition (7) on null-traced pure tensors is equivalent to the subspace equality (8):
$\langle \mathbf{x}, M \mathbf{x}^\rho \rangle = \langle \mathbf{x}, N \mathbf{x}^\sigma \rangle$
for every $\mathbf{x} \in \mathbb{F}^{n+1}$. -/
theorem forall_dotProduct_mulVec_iff_span_eq (ρ σ : F ≃+* F)
    (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    (∀ x ξ : Fin (n + 1) → F, x ≠ 0 → ξ ≠ 0 → dotProduct ξ x = 0 →
      (dotProduct ξ (M.mulVec (vecMap ρ.toRingHom x)) = 0 ↔
        dotProduct ξ (N.mulVec (vecMap σ.toRingHom x)) = 0)) ↔
      ∀ x : Fin (n + 1) → F,
        Submodule.span F {x, M.mulVec (vecMap ρ.toRingHom x)} =
          Submodule.span F {x, N.mulVec (vecMap σ.toRingHom x)} := by
  constructor
  · intro h x
    by_cases hx : x = 0
    · subst hx
      simp [Matrix.mulVec_zero]
    · refine le_antisymm ?_ ?_
      · exact span_pair_le_of_forall_dotProduct_imp fun ξ hξ hξx hξv ↦
          (h x ξ hx hξ hξx).mpr hξv
      · exact span_pair_le_of_forall_dotProduct_imp fun ξ hξ hξx hξu ↦
          (h x ξ hx hξ hξx).mp hξu
  · intro h x ξ _ _ hξx
    have hmem (u v : Fin (n + 1) → F)
        (hsp : Submodule.span F {x, u} = Submodule.span F {x, v})
        (hξu : dotProduct ξ u = 0) : dotProduct ξ v = 0 := by
      have hv : v ∈ Submodule.span F {x, u} := by
        rw [hsp]
        exact Submodule.subset_span (by simp)
      rw [Submodule.mem_span_pair] at hv
      obtain ⟨a, b, rfl⟩ := hv
      simp [dotProduct_add, dotProduct_smul, hξx, hξu]
    exact ⟨hmem _ _ (h x), hmem _ _ (h x).symm⟩

end SpanReformulation

/-! ### Case $n \ge 3$ of Proposition 4.1 -/

section CaseGeThree

variable {n : ℕ} {F : Type*} [Field F]

private lemma span_four_eq_of_span_eq (ρ σ : F ≃+* F)
    (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (hspan : ∀ x : Fin (n + 1) → F,
      Submodule.span F {x, M.mulVec (vecMap ρ.toRingHom x)} =
        Submodule.span F {x, N.mulVec (vecMap σ.toRingHom x)})
    (x y : Fin (n + 1) → F) :
    Submodule.span F {x, y, M.mulVec (vecMap ρ.toRingHom x),
      M.mulVec (vecMap ρ.toRingHom y)} =
      Submodule.span F {x, y, N.mulVec (vecMap σ.toRingHom x),
        N.mulVec (vecMap σ.toRingHom y)} := by
  have h1 : Submodule.span F {x, y, M.mulVec (vecMap ρ.toRingHom x),
      M.mulVec (vecMap ρ.toRingHom y)} =
      Submodule.span F {x, M.mulVec (vecMap ρ.toRingHom x)} ⊔
        Submodule.span F {y, M.mulVec (vecMap ρ.toRingHom y)} := by
    simp only [Submodule.span_insert]
    ac_rfl
  have h2 : Submodule.span F {x, y, N.mulVec (vecMap σ.toRingHom x),
      N.mulVec (vecMap σ.toRingHom y)} =
      Submodule.span F {x, N.mulVec (vecMap σ.toRingHom x)} ⊔
        Submodule.span F {y, N.mulVec (vecMap σ.toRingHom y)} := by
    simp only [Submodule.span_insert]
    ac_rfl
  rw [h1, h2, hspan x, hspan y]

private lemma exists_coeffs_of_span_eq {ρ σ : F ≃+* F}
    {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) F}
    (hspan : ∀ x : Fin (n + 1) → F,
      Submodule.span F {x, M.mulVec (vecMap ρ.toRingHom x)} =
        Submodule.span F {x, N.mulVec (vecMap σ.toRingHom x)})
    (x : Fin (n + 1) → F) :
    ∃ a b : F, N.mulVec (vecMap σ.toRingHom x) =
      a • x + b • M.mulVec (vecMap ρ.toRingHom x) := by
  have hmem : N.mulVec (vecMap σ.toRingHom x) ∈
      Submodule.span F {x, M.mulVec (vecMap ρ.toRingHom x)} := by
    rw [hspan x]
    exact Submodule.subset_span (by simp)
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
  exact ⟨a, b, hab.symm⟩

/-- Under the hypotheses of Proposition 4.1, for all $\mathbf{x}, \mathbf{y}$
the subspaces $\langle \mathbf{x}, \mathbf{y}, M\mathbf{x}^\rho, M\mathbf{y}^\rho\rangle$ and
$\langle \mathbf{x}, \mathbf{y}, N\mathbf{x}^\sigma, N\mathbf{y}^\sigma\rangle$ have equal
dimension at most `3`. -/
theorem finrank_span_four_eq_and_le_three {ρ σ : F ≃+* F} (hρσ : ρ ≠ σ)
    {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) F}
    (hspan : ∀ x : Fin (n + 1) → F,
      Submodule.span F {x, M.mulVec (vecMap ρ.toRingHom x)} =
        Submodule.span F {x, N.mulVec (vecMap σ.toRingHom x)})
    (x y : Fin (n + 1) → F) :
    Module.finrank F (Submodule.span F {x, y, M.mulVec (vecMap ρ.toRingHom x),
        M.mulVec (vecMap ρ.toRingHom y)}) =
      Module.finrank F (Submodule.span F {x, y, N.mulVec (vecMap σ.toRingHom x),
        N.mulVec (vecMap σ.toRingHom y)}) ∧
      Module.finrank F (Submodule.span F {x, y, M.mulVec (vecMap ρ.toRingHom x),
        M.mulVec (vecMap ρ.toRingHom y)}) ≤ 3 := by
  have heq : Module.finrank F (Submodule.span F {x, y, M.mulVec (vecMap ρ.toRingHom x),
      M.mulVec (vecMap ρ.toRingHom y)}) =
      Module.finrank F (Submodule.span F {x, y, N.mulVec (vecMap σ.toRingHom x),
        N.mulVec (vecMap σ.toRingHom y)}) := by
    rw [span_four_eq_of_span_eq ρ σ M N hspan x y]
  refine ⟨heq, ?_⟩
  let v : Fin 4 → (Fin (n + 1) → F) :=
    ![x, y, M.mulVec (vecMap ρ.toRingHom x), M.mulVec (vecMap ρ.toRingHom y)]
  have hrange : Set.range v =
      {x, y, M.mulVec (vecMap ρ.toRingHom x), M.mulVec (vecMap ρ.toRingHom y)} := by
    ext z
    refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [v] at hi <;> simp [← hi], ?_⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  have hle4 : Module.finrank F (Submodule.span F (Set.range v)) ≤ 4 :=
    (finrank_range_le_card v).trans (by simp)
  rw [hrange] at hle4
  by_contra! hgt
  have hfin4 : Module.finrank F (Submodule.span F (Set.range v)) = 4 := by rw [hrange]; omega
  have hvli : LinearIndependent F v := by
    rw [linearIndependent_iff_card_eq_finrank_span]; simpa [Set.finrank] using hfin4.symm
  have hstep : ∀ (x' y' : Fin (n + 1) → F),
      LinearIndependent F ![x', y', M.mulVec (vecMap ρ.toRingHom x'),
        M.mulVec (vecMap ρ.toRingHom y')] →
      ∀ (lx ly lxy mx my mxy : F),
      N.mulVec (vecMap σ.toRingHom x') = lx • x' + mx • M.mulVec (vecMap ρ.toRingHom x') →
      N.mulVec (vecMap σ.toRingHom y') = ly • y' + my • M.mulVec (vecMap ρ.toRingHom y') →
      N.mulVec (vecMap σ.toRingHom (x' + y')) =
        lxy • (x' + y') + mxy • M.mulVec (vecMap ρ.toRingHom (x' + y')) →
      lx = ly ∧ mx = my := by
    intro x' y' hli' lx ly lxy mx my mxy hx' hy' hxy'
    have hsum : (lxy - lx) • x' + (lxy - ly) • y' +
        (mxy - mx) • M.mulVec (vecMap ρ.toRingHom x') +
        (mxy - my) • M.mulVec (vecMap ρ.toRingHom y') = 0 := by
      have hNadd : N.mulVec (vecMap σ.toRingHom (x' + y')) =
          N.mulVec (vecMap σ.toRingHom x') + N.mulVec (vecMap σ.toRingHom y') := by
        simp [vecMap_add, Matrix.mulVec_add]
      have hMadd : M.mulVec (vecMap ρ.toRingHom (x' + y')) =
          M.mulVec (vecMap ρ.toRingHom x') + M.mulVec (vecMap ρ.toRingHom y') := by
        simp [vecMap_add, Matrix.mulVec_add]
      rw [hNadd, hx', hy', hMadd] at hxy'
      have h0 : (lxy • (x' + y') + mxy • (M.mulVec (vecMap ρ.toRingHom x') +
          M.mulVec (vecMap ρ.toRingHom y'))) -
          ((lx • x' + mx • M.mulVec (vecMap ρ.toRingHom x')) +
            (ly • y' + my • M.mulVec (vecMap ρ.toRingHom y'))) = 0 := sub_eq_zero.mpr hxy'.symm
      rw [← h0]
      module
    have hcomb := Fintype.linearIndependent_iff.mp hli'
      ![lxy - lx, lxy - ly, mxy - mx, mxy - my] (by
        simpa [Fin.sum_univ_four, add_assoc] using hsum)
    exact ⟨(sub_eq_zero.mp (hcomb 0)).symm.trans (sub_eq_zero.mp (hcomb 1)),
      (sub_eq_zero.mp (hcomb 2)).symm.trans (sub_eq_zero.mp (hcomb 3))⟩
  obtain ⟨lx, mx, hx'⟩ := exists_coeffs_of_span_eq hspan x
  obtain ⟨ly, my, hy'⟩ := exists_coeffs_of_span_eq hspan y
  obtain ⟨lxy, mxy, hxy'⟩ := exists_coeffs_of_span_eq hspan (x + y)
  have hxy_eq := hstep x y hvli lx ly lxy mx my mxy hx' hy' hxy'
  have hmu_eq : ∀ t : F, σ t * mx = mx * ρ t := by
    intro t
    by_cases ht : t = 0
    · subst ht; simp
    · let vt : Fin 4 → (Fin (n + 1) → F) :=
        ![t • x, y, M.mulVec (vecMap ρ.toRingHom (t • x)), M.mulVec (vecMap ρ.toRingHom y)]
      have hspan_vt : Submodule.span F (Set.range vt) = Submodule.span F (Set.range v) := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          fin_cases i
          · exact Submodule.smul_mem _ t (Submodule.subset_span ⟨0, rfl⟩)
          · exact Submodule.subset_span ⟨1, rfl⟩
          · change M.mulVec (vecMap ρ.toRingHom (t • x)) ∈ Submodule.span F (Set.range v)
            rw [vecMap_smul, Matrix.mulVec_smul]
            exact Submodule.smul_mem _ (ρ t) (Submodule.subset_span ⟨2, rfl⟩)
          · exact Submodule.subset_span ⟨3, rfl⟩
        · rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          fin_cases i
          · change x ∈ Submodule.span F (Set.range vt)
            rw [show x = t⁻¹ • (t • x) by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]]
            exact Submodule.smul_mem _ t⁻¹ (Submodule.subset_span ⟨0, rfl⟩)
          · exact Submodule.subset_span ⟨1, rfl⟩
          · change M.mulVec (vecMap ρ.toRingHom x) ∈ Submodule.span F (Set.range vt)
            have hρt : ρ t ≠ 0 := (map_ne_zero_iff ρ.toRingHom
              (RingHom.injective ρ.toRingHom)).mpr ht
            have h2 : M.mulVec (vecMap ρ.toRingHom x) =
                (ρ t)⁻¹ • M.mulVec (vecMap ρ.toRingHom (t • x)) := by
              rw [vecMap_smul, Matrix.mulVec_smul, smul_smul]
              change M.mulVec (vecMap ρ.toRingHom x) =
                ((ρ t)⁻¹ * ρ t) • M.mulVec (vecMap ρ.toRingHom x)
              rw [inv_mul_cancel₀ hρt, one_smul]
            rw [h2]
            exact Submodule.smul_mem _ (ρ t)⁻¹ (Submodule.subset_span ⟨2, rfl⟩)
          · exact Submodule.subset_span ⟨3, rfl⟩
      have hvt_fin : Module.finrank F (Submodule.span F (Set.range vt)) = 4 := by
        rw [hspan_vt]; exact hfin4
      have hvtli : LinearIndependent F vt := by
        rw [linearIndependent_iff_card_eq_finrank_span]
        simpa [Set.finrank] using hvt_fin.symm
      obtain ⟨ltx, mtx, htx'⟩ := exists_coeffs_of_span_eq hspan (t • x)
      obtain ⟨ltxy, mtxy, htxy'⟩ := exists_coeffs_of_span_eq hspan (t • x + y)
      have htx_eq := hstep (t • x) y hvtli ltx ly ltxy mtx my mtxy htx' hy' htxy'
      have hmtx : mtx = mx := htx_eq.2.trans hxy_eq.2.symm
      have hNsmul : N.mulVec (vecMap σ.toRingHom (t • x)) = σ t • N.mulVec (vecMap σ.toRingHom x) :=
        by simp [vecMap_smul, Matrix.mulVec_smul]
      rw [hNsmul, hx', smul_add, smul_smul, smul_smul] at htx'
      have hMsmul : M.mulVec (vecMap ρ.toRingHom (t • x)) =
          ρ t • M.mulVec (vecMap ρ.toRingHom x) := by
        simp [vecMap_smul, Matrix.mulVec_smul]
      rw [hMsmul, smul_smul, smul_smul, hmtx] at htx'
      have hzero : (σ t * lx - ltx * t) • v 0 + (σ t * mx - mx * ρ t) • v 2 = 0 := by
        have hsub := sub_eq_zero.mpr htx'
        change (σ t * lx - ltx * t) • x +
          (σ t * mx - mx * ρ t) • M.mulVec (vecMap ρ.toRingHom x) = 0
        rw [← hsub]
        module
      let cvec : Fin 4 → F := fun i ↦
        if i = 0 then σ t * lx - ltx * t else if i = 2 then σ t * mx - mx * ρ t else 0
      have hlin := Fintype.linearIndependent_iff.mp hvli cvec (by
        rw [Fin.sum_univ_four]
        simp only [cvec]
        simp [hzero])
      simpa [cvec] using sub_eq_zero.mp (by simpa [cvec] using hlin 2)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : F, ρ t₀ ≠ σ t₀ := by
    by_contra! hall; exact hρσ (RingEquiv.ext hall)
  have hmx0 : mx = 0 := by
    have hmul : (σ t₀ - ρ t₀) * mx = 0 := by rw [sub_mul, hmu_eq t₀, mul_comm mx (ρ t₀), sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ht₀.symm)
  have hNx_in : N.mulVec (vecMap σ.toRingHom x) = lx • x := by
    rw [hx', hmx0, zero_smul, add_zero]
  have hMx_in : M.mulVec (vecMap ρ.toRingHom x) ∈ F ∙ x := by
    have hmem : M.mulVec (vecMap ρ.toRingHom x) ∈
        Submodule.span F {x, N.mulVec (vecMap σ.toRingHom x)} := by
      rw [← hspan x]; exact Submodule.subset_span (by simp)
    rw [hNx_in, Submodule.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    rw [Submodule.mem_span_singleton]
    exact ⟨a + b * lx, by rw [← hab]; module⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hMx_in
  let cvec0 : Fin 4 → F := fun i ↦ if i = 0 then c else if i = 2 then -1 else 0
  have hzero := Fintype.linearIndependent_iff.mp hvli cvec0 (by
    rw [Fin.sum_univ_four]
    simp [cvec0, v, hc])
  have h2 : (-1 : F) = 0 := by simpa [cvec0] using hzero 2
  exact one_ne_zero (neg_eq_zero.mp h2)

private lemma finrank_span_singleton_le' {V : Type*} [AddCommGroup V] [Module F V] (v : V) :
    Module.finrank F (F ∙ v) ≤ 1 :=
  (finrank_span_le_card ({v} : Set V)).trans (by simp)

private lemma finrank_span_pair_le {V : Type*} [AddCommGroup V] [Module F V] (u v : V) :
    Module.finrank F (Submodule.span F {u, v}) ≤ 2 := by
  have hsp : Submodule.span F {u, v} = (F ∙ u) ⊔ (F ∙ v) := Submodule.span_insert u {v}
  rw [hsp]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ u) (F ∙ v)
  have hu := finrank_span_singleton_le' (F := F) u
  have hv := finrank_span_singleton_le' (F := F) v
  omega

private lemma linearIndependent_pair_of_not_mem {V : Type*} [AddCommGroup V] [Module F V]
    {u v : V} (hu : u ≠ 0) (hv : v ∉ F ∙ u) :
    LinearIndependent F ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc1 : c 1 = 0 := by
    by_contra hc1
    apply hv
    rw [Submodule.mem_span_singleton]
    refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
    have hsum : c 0 • u + c 1 • v = 0 := by simpa [Fin.sum_univ_two] using hc
    have h1 : c 1 • v = -(c 0 • u) := eq_neg_of_add_eq_zero_right hsum
    rw [show (-(c 1)⁻¹ * c 0) • u = (c 1)⁻¹ • (-(c 0 • u)) by module, ← h1, smul_smul,
      inv_mul_cancel₀ hc1, one_smul]
  have hc0 : c 0 = 0 :=
    (smul_eq_zero.mp (by simpa [Fin.sum_univ_two, hc1] using hc)).resolve_right hu
  intro i
  fin_cases i <;> assumption

private lemma finrank_span_pair_eq_two {V : Type*} [AddCommGroup V] [Module F V]
    {u v : V} (hu : u ≠ 0) (hv : v ∉ F ∙ u) :
    Module.finrank F (Submodule.span F {u, v}) = 2 := by
  have hli := linearIndependent_pair_of_not_mem (F := F) hu hv
  have hr : Set.range ![u, v] = {u, v} := by ext z; simp [or_comm]
  have hcard := (linearIndependent_iff_card_eq_finrank_span.mp hli).symm
  dsimp only [Set.finrank] at hcard
  rw [hr] at hcard
  simpa using hcard

private lemma finrank_span_triple_eq_three {V : Type*} [AddCommGroup V] [Module F V]
    {u v w : V} (hu : u ≠ 0) (hv : v ∉ F ∙ u) (hw : w ∉ Submodule.span F {u, v}) :
    Module.finrank F (Submodule.span F {u, v, w}) = 3 := by
  have hli : LinearIndependent F ![u, v, w] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc2 : c 2 = 0 := by
      by_contra hc2
      apply hw
      have hsum : c 0 • u + c 1 • v + c 2 • w = 0 := by simpa [Fin.sum_univ_three] using hc
      have h2 : c 2 • w = -(c 0 • u + c 1 • v) := eq_neg_of_add_eq_zero_right hsum
      have heq : w = (-(c 2)⁻¹ * c 0) • u + (-(c 2)⁻¹ * c 1) • v := by
        rw [show (-(c 2)⁻¹ * c 0) • u + (-(c 2)⁻¹ * c 1) • v =
          (c 2)⁻¹ • (-(c 0 • u + c 1 • v)) by module, ← h2, smul_smul, inv_mul_cancel₀ hc2,
          one_smul]
      rw [heq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hc01 := Fintype.linearIndependent_iff.mp (linearIndependent_pair_of_not_mem (F := F) hu hv)
      ![c 0, c 1] (by simpa [Fin.sum_univ_three, hc2] using hc)
    intro i
    fin_cases i
    · exact hc01 0
    · exact hc01 1
    · exact hc2
  have hr : Set.range ![u, v, w] = {u, v, w} := by
    ext z
    simp [or_left_comm, or_comm]
  have hcard := (linearIndependent_iff_card_eq_finrank_span.mp hli).symm
  dsimp only [Set.finrank] at hcard
  rw [hr] at hcard
  simpa using hcard

private lemma exists_not_mem_of_finrank_lt {S : Submodule F (Fin (n + 1) → F)}
    (hS : Module.finrank F S < n + 1) : ∃ y : Fin (n + 1) → F, y ∉ S := by
  by_contra! hall
  have htop : S = ⊤ := eq_top_iff.mpr fun y _ ↦ hall y
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hS
  omega

/-- Lemma 4.3: when `3 ≤ n`, if $N \mathbf{a}^\sigma \notin \langle
\mathbf{a} \rangle$, then $N \mathbf{x}^\sigma \in \langle \mathbf{a}, N \mathbf{a}^\sigma
\rangle$ for every $\mathbf{x} \in \mathbb{F}^{n+1}$. -/
theorem mulVec_mem_span_two (hn : 3 ≤ n) {ρ σ : F ≃+* F} (hρσ : ρ ≠ σ)
    (hσ : σ ≠ RingEquiv.refl F) {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) F}
    (hspan : ∀ x : Fin (n + 1) → F,
      Submodule.span F {x, M.mulVec (vecMap ρ.toRingHom x)} =
        Submodule.span F {x, N.mulVec (vecMap σ.toRingHom x)})
    {a : Fin (n + 1) → F} (ha : N.mulVec (vecMap σ.toRingHom a) ∉ F ∙ a)
    (x : Fin (n + 1) → F) :
    N.mulVec (vecMap σ.toRingHom x) ∈
      Submodule.span F {a, N.mulVec (vecMap σ.toRingHom a)} := by
  let L : Submodule F (Fin (n + 1) → F) :=
    Submodule.span F {a, N.mulVec (vecMap σ.toRingHom a)}
  have hLfin : Module.finrank F L ≤ 2 := finrank_span_pair_le a _
  have hnot_mem : ∀ z : Fin (n + 1) → F, z ∉ L → N.mulVec (vecMap σ.toRingHom z) ∈ L := by
    intro z hz
    have hcoeff : ∀ w : Fin (n + 1) → F, w ∉ L → ∃ (lam : F) (v : Fin (n + 1) → F),
        v ∈ L ∧ N.mulVec (vecMap σ.toRingHom w) = lam • w + v := by
      intro w hw
      have hle3 : Module.finrank F (Submodule.span F {w, a, N.mulVec (vecMap σ.toRingHom w),
          N.mulVec (vecMap σ.toRingHom a)}) ≤ 3 := by
        have hf := finrank_span_four_eq_and_le_three hρσ hspan w a
        rw [hf.1] at hf
        exact hf.2
      have hW : Submodule.span F {a, N.mulVec (vecMap σ.toRingHom a), w} = L ⊔ F ∙ w := by
        dsimp only [L]
        rw [Submodule.span_insert, Submodule.span_insert, Submodule.span_insert]
        ac_rfl
      have ha0 : a ≠ 0 := by rintro rfl; exact ha (by simp [Matrix.mulVec_zero])
      have hfin3 : Module.finrank F ↥(L ⊔ F ∙ w) = 3 := by
        rw [← hW]
        exact finrank_span_triple_eq_three ha0 ha hw
      have hle_big : L ⊔ F ∙ w ≤
          Submodule.span F {w, a, N.mulVec (vecMap σ.toRingHom w),
            N.mulVec (vecMap σ.toRingHom a)} := by
        rw [← hW]
        refine Submodule.span_mono ?_
        rintro u (rfl | rfl | rfl) <;> simp
      have heq_big : L ⊔ F ∙ w =
          Submodule.span F {w, a, N.mulVec (vecMap σ.toRingHom w),
            N.mulVec (vecMap σ.toRingHom a)} :=
        Submodule.eq_of_le_of_finrank_le hle_big (by omega)
      have hNw : N.mulVec (vecMap σ.toRingHom w) ∈ L ⊔ F ∙ w := by
        rw [heq_big]
        exact Submodule.subset_span (by simp)
      rw [Submodule.mem_sup] at hNw
      obtain ⟨v, hv, u, hu, hvu⟩ := hNw
      obtain ⟨lam, rfl⟩ := Submodule.mem_span_singleton.mp hu
      exact ⟨lam, v, hv, by rw [← hvu, add_comm v]⟩
    have hLspan_lt : Module.finrank F ↥(L ⊔ F ∙ z) < n + 1 := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq L (F ∙ z)
      have hz1 := finrank_span_singleton_le' (F := F) z
      omega
    obtain ⟨y, hy⟩ := exists_not_mem_of_finrank_lt hLspan_lt
    have hyL : y ∉ L := fun h ↦ hy (Submodule.mem_sup_left h)
    have hstep_lam : ∀ (w : Fin (n + 1) → F) (hw : w ∉ L) (hyw : y ∉ L ⊔ F ∙ w)
        (lw ly lwy : F) (vw vy vwy : Fin (n + 1) → F),
        vw ∈ L → vy ∈ L → vwy ∈ L →
        N.mulVec (vecMap σ.toRingHom w) = lw • w + vw →
        N.mulVec (vecMap σ.toRingHom y) = ly • y + vy →
        N.mulVec (vecMap σ.toRingHom (w + y)) = lwy • (w + y) + vwy →
        lw = ly := by
      intro w hw hyw lw ly lwy vw vy vwy hvw hvy hvwy hw_eq hy_eq hwy_eq
      have hNadd : N.mulVec (vecMap σ.toRingHom (w + y)) =
          N.mulVec (vecMap σ.toRingHom w) + N.mulVec (vecMap σ.toRingHom y) := by
        simp [vecMap_add, Matrix.mulVec_add]
      rw [hNadd, hw_eq, hy_eq] at hwy_eq
      have hcomb : (lwy - ly) • y = (lw - lwy) • w + (vw + vy - vwy) := by
        have h1 : (lwy • (w + y) + vwy) - ((lw • w + vw) + (ly • y + vy)) = 0 :=
          sub_eq_zero.mpr hwy_eq.symm
        rw [← sub_eq_zero, ← h1]
        module
      have hly : lwy - ly = 0 := by
        by_contra hne
        apply hyw
        rw [show y = (lwy - ly)⁻¹ • ((lw - lwy) • w + (vw + vy - vwy)) by
          rw [← hcomb, smul_smul, inv_mul_cancel₀ hne, one_smul]]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.mem_sup_right
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)))
          (Submodule.mem_sup_left (L.sub_mem (L.add_mem hvw hvy) hvwy)))
      have hlw : lw - lwy = 0 := by
        by_contra hne
        rw [hly, zero_smul] at hcomb
        apply hw
        have h1 : (lw - lwy) • w = -(vw + vy - vwy) := eq_neg_of_add_eq_zero_left hcomb.symm
        rw [show w = (-(lw - lwy)⁻¹) • (vw + vy - vwy) by
          rw [show (-(lw - lwy)⁻¹) • (vw + vy - vwy) = (lw - lwy)⁻¹ • (-(vw + vy - vwy)) by
            module, ← h1, smul_smul, inv_mul_cancel₀ hne, one_smul]]
        exact L.smul_mem _ (L.sub_mem (L.add_mem hvw hvy) hvwy)
      exact (sub_eq_zero.mp hlw).trans (sub_eq_zero.mp hly)
    obtain ⟨lz, vz, hvz, hz_eq⟩ := hcoeff z hz
    obtain ⟨ly, vy, hvy, hy_eq⟩ := hcoeff y hyL
    have hzyL : z + y ∉ L := fun hmem ↦ hy (by
      rw [show y = (z + y) + (-1 : F) • z by module]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hmem)
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z))))
    obtain ⟨lzy, vzy, hvzy, hzy_eq⟩ := hcoeff (z + y) hzyL
    have hly_lz : lz = ly := hstep_lam z hz hy lz ly lzy vz vy vzy hvz hvy hvzy hz_eq hy_eq hzy_eq
    have hmul_lam : ∀ t : F, σ t * lz = lz * t := by
      intro t
      by_cases ht : t = 0
      · subst ht; simp
      · have htzL : t • z ∉ L := fun h ↦ hz (by
          simpa [smul_smul, inv_mul_cancel₀ ht] using L.smul_mem t⁻¹ h)
        have hytz : y ∉ L ⊔ F ∙ (t • z) := by
          rwa [show L ⊔ F ∙ (t • z) = L ⊔ F ∙ z by
            rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 t ht) z]]
        have htzyL : t • z + y ∉ L := fun h ↦ hytz (by
          rw [show y = (t • z + y) + (-1 : F) • (t • z) by module]
          exact Submodule.add_mem _ (Submodule.mem_sup_left h)
            (Submodule.mem_sup_right (Submodule.smul_mem _ _
              (Submodule.mem_span_singleton_self _))))
        obtain ⟨ltz, vtz, hvtz, htz_eq⟩ := hcoeff (t • z) htzL
        obtain ⟨ltzy, vtzy, hvtzy, htzy_eq⟩ := hcoeff (t • z + y) htzyL
        have hltz_lz : ltz = lz :=
          (hstep_lam (t • z) htzL hytz ltz ly ltzy vtz vy vtzy hvtz hvy hvtzy htz_eq hy_eq
            htzy_eq).trans hly_lz.symm
        have hNsmul : N.mulVec (vecMap σ.toRingHom (t • z)) =
            σ t • N.mulVec (vecMap σ.toRingHom z) := by
          simp [vecMap_smul, Matrix.mulVec_smul]
        rw [hNsmul, hz_eq, smul_add, smul_smul, hltz_lz, smul_smul] at htz_eq
        have hdiff : (σ t * lz - lz * t) • z = vtz - σ t • vz := by
          have h1 : ((σ t * lz) • z + σ t • vz) - ((lz * t) • z + vtz) = 0 :=
            sub_eq_zero.mpr htz_eq
          rw [← sub_eq_zero, ← h1]
          module
        by_contra hne
        apply hz
        rw [show z = (σ t * lz - lz * t)⁻¹ • (vtz - σ t • vz) by
          rw [← hdiff, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]]
        exact L.smul_mem _ (L.sub_mem hvtz (L.smul_mem _ hvz))
    obtain ⟨t₀, ht₀⟩ : ∃ t₀ : F, σ t₀ ≠ t₀ := by
      by_contra! hall; exact hσ (RingEquiv.ext hall)
    have hlz0 : lz = 0 := by
      have hmul : (σ t₀ - t₀) * lz = 0 := by rw [sub_mul, hmul_lam t₀, mul_comm lz t₀, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ht₀)
    rw [hz_eq, hlz0, zero_smul, zero_add]
    exact hvz
  by_cases hxL : x ∈ L
  · obtain ⟨y, hyL⟩ := exists_not_mem_of_finrank_lt (S := L) (by omega)
    have hxyL : x + y ∉ L := fun h ↦ hyL (by simpa using L.sub_mem h hxL)
    have hNadd : N.mulVec (vecMap σ.toRingHom x) =
        N.mulVec (vecMap σ.toRingHom (x + y)) - N.mulVec (vecMap σ.toRingHom y) := by
      simp [vecMap_add, Matrix.mulVec_add]
    rw [hNadd]
    exact L.sub_mem (hnot_mem (x + y) hxyL) (hnot_mem y hyL)
  · exact hnot_mem x hxL

/-- Lemma 4.4: when `3 ≤ n`, if at least one vector `a ≠ 0` satisfies
$N \mathbf{a}^\sigma \notin \langle \mathbf{a} \rangle$, then $\mathrm{rank}(N) = 1$. -/
theorem rank_eq_one_of_exists_mulVec_not_mem (hn : 3 ≤ n) {ρ σ : F ≃+* F} (hρσ : ρ ≠ σ)
    (hσ : σ ≠ RingEquiv.refl F) {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) F}
    (hspan : ∀ x : Fin (n + 1) → F,
      Submodule.span F {x, M.mulVec (vecMap ρ.toRingHom x)} =
        Submodule.span F {x, N.mulVec (vecMap σ.toRingHom x)})
    {a : Fin (n + 1) → F} (ha : N.mulVec (vecMap σ.toRingHom a) ∉ F ∙ a) :
    N.rank = 1 := by
  let L : Submodule F (Fin (n + 1) → F) :=
    Submodule.span F {a, N.mulVec (vecMap σ.toRingHom a)}
  have hrange_le : LinearMap.range N.mulVecLin ≤ L := by
    rintro _ ⟨y, rfl⟩
    let x := vecMap σ.symm.toRingHom y
    have hxy : vecMap σ.toRingHom x = y := by ext i; simp [x]
    have hmem := mulVec_mem_span_two hn hρσ hσ hspan ha x
    rwa [hxy] at hmem
  have hrank_le : N.rank ≤ 2 :=
    (Submodule.finrank_mono hrange_le).trans (finrank_span_pair_le a _)
  have hker_ge : n - 1 ≤ Module.finrank F (LinearMap.ker N.mulVecLin) := by
    have hrn := N.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    change N.rank + Module.finrank F (LinearMap.ker N.mulVecLin) = n + 1 at hrn
    omega
  have hNa0 : N.mulVec (vecMap σ.toRingHom a) ≠ 0 :=
    fun h ↦ ha (h.symm ▸ Submodule.zero_mem _)
  have ha0 : a ≠ 0 := by rintro rfl; exact hNa0 (by simp [Matrix.mulVec_zero])
  have hLfin : Module.finrank F L = 2 := finrank_span_pair_eq_two ha0 ha
  have hk_exists : ∃ k : Fin (n + 1) → F,
      N.mulVec (vecMap σ.toRingHom k) = 0 ∧ k ∉ L := by
    by_contra! h
    have himg : ∀ u ∈ LinearMap.ker N.mulVecLin, vecMap σ.symm.toRingHom u ∈ L := by
      intro u hu
      apply h
      have hxy : vecMap σ.toRingHom (vecMap σ.symm.toRingHom u) = u := by ext i; simp
      rw [hxy]
      exact LinearMap.mem_ker.mp hu
    let d := Module.finrank F (LinearMap.ker N.mulVecLin)
    let vb : Module.Basis (Fin d) F (LinearMap.ker N.mulVecLin) :=
      Module.finBasis F (LinearMap.ker N.mulVecLin)
    have hli_tw : ∀ {m : ℕ} (u : Fin m → LinearMap.ker N.mulVecLin),
        LinearIndependent F u →
        LinearIndependent F (fun i ↦ vecMap σ.symm.toRingHom (u i : Fin (n + 1) → F)) := by
      intro m u hli
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro c hc i
      have hsum : ∑ j : Fin m, σ (c j) • (u j : Fin (n + 1) → F) = 0 := by
        ext r
        have hcr := congr_fun hc r
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecMap_apply,
          Pi.zero_apply] at hcr ⊢
        have happly : σ (∑ x : Fin m, c x * σ.symm ((u x : Fin (n + 1) → F) r)) = 0 := by
          simpa using congr_arg σ hcr
        simpa [map_sum, map_mul] using happly
      have hsub : ∑ j : Fin m, σ (c j) • u j = 0 := Subtype.ext (by simpa using hsum)
      exact (map_eq_zero_iff σ (RingEquiv.injective σ)).mp (hli _ hsub i)
    by_cases hn3 : n = 3
    · have hd2 : 2 ≤ d := by change 2 ≤ Module.finrank F (LinearMap.ker N.mulVecLin); omega
      let idx : Fin 2 → Fin d := fun j ↦ ⟨j.1, by omega⟩
      have hidx : Function.Injective idx :=
        fun a b hab ↦ Fin.ext (by simpa [idx, Fin.ext_iff] using hab)
      let u : Fin 2 → LinearMap.ker N.mulVecLin := vb ∘ idx
      let v : Fin 2 → (Fin (n + 1) → F) := fun j ↦ vecMap σ.symm.toRingHom (u j : Fin (n + 1) → F)
      have hli_v : LinearIndependent F v := hli_tw u (vb.linearIndependent.comp idx hidx)
      have hv_range : Set.range v = {v 0, v 1} := by
        ext z
        refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact Or.inl hi.symm; exact Or.inr hi.symm], ?_⟩
        rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      have hspan_v : Submodule.span F {v 0, v 1} = L := by
        refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.pair_subset_iff.mpr
          ⟨himg (u 0) (u 0).2, himg (u 1) (u 1).2⟩)) ?_
        have hcard := (linearIndependent_iff_card_eq_finrank_span.mp hli_v).symm
        dsimp only [Set.finrank] at hcard
        rw [hv_range] at hcard
        rw [hLfin, hcard]
        simp
      have ha_in : a ∈ Submodule.span F {v 0, v 1} := by
        rw [hspan_v]; exact Submodule.subset_span (by simp)
      rw [Submodule.mem_span_pair] at ha_in
      obtain ⟨c0, c1, hc_eq⟩ := ha_in
      have hv_k (j : Fin 2) : N.mulVec (vecMap σ.toRingHom (v j)) = 0 := by
        have : vecMap σ.toRingHom (v j) = (u j : Fin (n + 1) → F) := by ext i; simp [v]
        rw [this]; exact LinearMap.mem_ker.mp (u j).2
      have hNa : N.mulVec (vecMap σ.toRingHom a) = 0 := by
        rw [← hc_eq, vecMap_add, vecMap_smul, vecMap_smul, Matrix.mulVec_add,
          Matrix.mulVec_smul, Matrix.mulVec_smul, hv_k 0, hv_k 1, smul_zero, smul_zero, add_zero]
      exact hNa0 hNa
    · have hd3 : 3 ≤ d := by change 3 ≤ Module.finrank F (LinearMap.ker N.mulVecLin); omega
      let idx : Fin 3 → Fin d := fun j ↦ ⟨j.1, by omega⟩
      have hidx : Function.Injective idx :=
        fun a b hab ↦ Fin.ext (by simpa [idx, Fin.ext_iff] using hab)
      let u : Fin 3 → LinearMap.ker N.mulVecLin := vb ∘ idx
      let v : Fin 3 → (Fin (n + 1) → F) := fun j ↦ vecMap σ.symm.toRingHom (u j : Fin (n + 1) → F)
      have hli_v : LinearIndependent F v := hli_tw u (vb.linearIndependent.comp idx hidx)
      have hv_le : Submodule.span F (Set.range v) ≤ L := by
        rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact himg (u j) (u j).2
      have hfin3 : Module.finrank F (Submodule.span F (Set.range v)) = 3 := by
        have hcard := (linearIndependent_iff_card_eq_finrank_span.mp hli_v).symm
        dsimp only [Set.finrank] at hcard; simpa using hcard
      have h3 : 3 ≤ Module.finrank F L := hfin3 ▸ Submodule.finrank_mono hv_le
      omega
  obtain ⟨k, hk0, hkL⟩ := hk_exists
  let b := a + k
  have hNb : N.mulVec (vecMap σ.toRingHom b) = N.mulVec (vecMap σ.toRingHom a) := by
    rw [show b = a + k from rfl, vecMap_add, Matrix.mulVec_add, hk0, add_zero]
  have hb_not : N.mulVec (vecMap σ.toRingHom b) ∉ F ∙ b := by
    intro hmem
    rw [hNb, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc0 : c ≠ 0 := by rintro rfl; exact hNa0 (by simpa using hc.symm)
    apply hkL
    rw [show k = c⁻¹ • N.mulVec (vecMap σ.toRingHom a) - a by
      rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]; module]
    exact L.sub_mem (L.smul_mem _ (Submodule.subset_span (by simp)))
      (Submodule.subset_span (by simp))
  have hrange_le2 : LinearMap.range N.mulVecLin ≤
      Submodule.span F {b, N.mulVec (vecMap σ.toRingHom a)} := by
    rintro _ ⟨y, rfl⟩
    let x := vecMap σ.symm.toRingHom y
    have hxy : vecMap σ.toRingHom x = y := by ext i; simp [x]
    have hmem := mulVec_mem_span_two hn hρσ hσ hspan hb_not x
    rwa [hxy, hNb] at hmem
  have hrange_one : LinearMap.range N.mulVecLin ≤ F ∙ N.mulVec (vecMap σ.toRingHom a) := by
    intro w hw
    have hw1 : w ∈ L := hrange_le hw
    have hw2 : w ∈ Submodule.span F {b, N.mulVec (vecMap σ.toRingHom a)} := hrange_le2 hw
    rw [Submodule.mem_span_pair] at hw1 hw2
    obtain ⟨α, β, hαβ⟩ := hw1
    obtain ⟨γ, δ, hγδ⟩ := hw2
    have hγ0 : γ = 0 := by
      by_contra hγ
      apply hkL
      have hcomb : γ • k = (α - γ) • a + (β - δ) • N.mulVec (vecMap σ.toRingHom a) := by
        have h1 : γ • (a + k) + δ • N.mulVec (vecMap σ.toRingHom a) -
            (α • a + β • N.mulVec (vecMap σ.toRingHom a)) = 0 :=
          sub_eq_zero.mpr (hγδ.trans hαβ.symm)
        rw [← sub_eq_zero, ← h1]; module
      rw [show k = γ⁻¹ • ((α - γ) • a + (β - δ) • N.mulVec (vecMap σ.toRingHom a)) by
        rw [← hcomb, smul_smul, inv_mul_cancel₀ hγ, one_smul]]
      exact L.smul_mem _ (L.add_mem (L.smul_mem _ (Submodule.subset_span (by simp)))
        (L.smul_mem _ (Submodule.subset_span (by simp))))
    rw [Submodule.mem_span_singleton]
    exact ⟨δ, by simpa [hγ0] using hγδ⟩
  refine le_antisymm ((Submodule.finrank_mono hrange_one).trans
    (finrank_span_singleton_le' (F := F) _)) ?_
  have hne : LinearMap.range N.mulVecLin ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨N.mulVec (vecMap σ.toRingHom a), ⟨vecMap σ.toRingHom a, rfl⟩, hNa0⟩
  exact Nat.one_le_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp hne)

private lemma eq_zero_of_forall_mulVec_mem_span_singleton (hn : 1 ≤ n) {σ : F ≃+* F}
    (hσ : σ ≠ RingEquiv.refl F) (N : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (hmem : ∀ x : Fin (n + 1) → F, N.mulVec (vecMap σ.toRingHom x) ∈ F ∙ x) :
    N = 0 := by
  have hdiag : ∀ i j : Fin (n + 1), i ≠ j → N j i = 0 := by
    intro i j hij
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hmem (Pi.single i 1))
    have h1 : N.mulVec (vecMap σ.toRingHom (Pi.single i 1)) j = N j i := by simp
    rw [← hc, show (c • Pi.single i (1 : F)) j = 0 by simp [hij.symm]] at h1
    exact h1.symm
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : F, σ t₀ ≠ t₀ := by by_contra! hall; exact hσ (RingEquiv.ext hall)
  have hdiag_zero : ∀ i : Fin (n + 1), N i i = 0 := by
    intro i
    let j : Fin (n + 1) := if i = 0 then ⟨1, Nat.succ_lt_succ hn⟩ else 0
    have hij : i ≠ j := by by_cases hi0 : i = 0 <;> simp [j, hi0, Fin.ext_iff]
    let x : Fin (n + 1) → F := Pi.single i 1 + t₀ • Pi.single j 1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hmem x)
    have hci : c = N i i := by
      have hi := congr_fun hc i
      have hNx : N.mulVec (vecMap σ.toRingHom x) i = N i i := by
        simp [x, vecMap_add, vecMap_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hdiag j i hij.symm]
      rw [show (c • x) i = c by simp [x, hij], hNx] at hi; exact hi
    have hcj : c * t₀ = N j j * σ t₀ := by
      have hj := congr_fun hc j
      have hNx : N.mulVec (vecMap σ.toRingHom x) j = σ t₀ * N j j := by
        simp [x, vecMap_add, vecMap_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hdiag i j hij]
      rw [show (c • x) j = c * t₀ by simp [x, hij.symm], hNx] at hj; simpa [mul_comm] using hj
    let x1 : Fin (n + 1) → F := Pi.single i 1 + Pi.single j 1
    obtain ⟨c1, hc1⟩ := Submodule.mem_span_singleton.mp (hmem x1)
    have heq_diag : N i i = N j j := by
      have hi := congr_fun hc1 i; have hj := congr_fun hc1 j
      have hN1i : N.mulVec (vecMap σ.toRingHom x1) i = N i i := by
        simp [x1, vecMap_add, Matrix.mulVec_add, hdiag j i hij.symm]
      have hN1j : N.mulVec (vecMap σ.toRingHom x1) j = N j j := by
        simp [x1, vecMap_add, Matrix.mulVec_add, hdiag i j hij]
      rw [show (c1 • x1) i = c1 by simp [x1, hij], hN1i] at hi
      rw [show (c1 • x1) j = c1 by simp [x1, hij.symm], hN1j] at hj
      exact hi.symm.trans hj
    rw [hci, ← heq_diag] at hcj
    have hmul : N i i * (σ t₀ - t₀) = 0 := by rw [mul_sub, ← hcj, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr ht₀)
  ext i j
  by_cases hij : i = j
  · subst hij; exact hdiag_zero i
  · exact hdiag j i (Ne.symm hij)

/-- Case `3 ≤ n` of Proposition 4.1. -/
theorem rank_eq_one_of_twisted_perp_equiv_ge_three (hn : 3 ≤ n) {ρ σ : F ≃+* F} (hρσ : ρ ≠ σ)
    (hσ : σ ≠ RingEquiv.refl F) {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) F}
    (hN0 : N ≠ 0)
    (hequiv : ∀ x ξ : Fin (n + 1) → F, x ≠ 0 → ξ ≠ 0 → dotProduct ξ x = 0 →
      (dotProduct ξ (M.mulVec (vecMap ρ.toRingHom x)) = 0 ↔
        dotProduct ξ (N.mulVec (vecMap σ.toRingHom x)) = 0)) :
    N.rank = 1 := by
  have hspan := (forall_dotProduct_mulVec_iff_span_eq ρ σ M N).mp hequiv
  by_cases hex : ∃ a : Fin (n + 1) → F, N.mulVec (vecMap σ.toRingHom a) ∉ F ∙ a
  · obtain ⟨a, ha⟩ := hex
    exact rank_eq_one_of_exists_mulVec_not_mem hn hρσ hσ hspan ha
  · push Not at hex
    exact absurd (eq_zero_of_forall_mulVec_mem_span_singleton (by omega) hσ N hex) hN0

end CaseGeThree

end Papers.arxiv_2306_17079
