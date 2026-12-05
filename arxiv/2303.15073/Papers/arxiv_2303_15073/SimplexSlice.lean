module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhou Qiu, E. Alper Yıldırım, "Polyhedral
   Properties of RLT Relaxations of Nonconvex Quadratic Programs and Their Implications on Exact
   Relaxations", arXiv:2303.15073, https://arxiv.org/abs/2303.15073, DOI:
   https://doi.org/10.1007/s10107-024-02070-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15073.PolyhedralDecomp
public import Papers.arxiv_2303_15073.MatrixAndVertices

/-!
# Complete Vertex Characterization and Closed-Form RLT Bound on Simplex Slices

This module formalizes the simplex-slice subclass of nonconvex quadratic programs
$F = \{x \in \mathbb{R}^n : a^\top x = 1,\; x \ge 0\}$ ($a \in \mathbb{R}^n_+ \setminus \{0\}$)
and its standard quadratic program specialization ($a = e$). We establish the complete vertex
characterization of the RLT feasible polyhedron $\mathcal{F}$ into rank-one lifts $(v, v v^\top)$
and midpoint cross-product lifts $(\frac{1}{2}(v^1 + v^2), \frac{1}{2}(v^1 (v^2)^\top +
v^2 (v^1)^\top))$ (Proposition 3.3), the resulting closed-form expression for $\ell_R^*$
(Corollary 3.2), and the vertex and lower-bound specialization to standard quadratic programs
(Corollary 3.3).

## Main declarations

- `Papers.arxiv_2303_15073.simplexSliceG`, `Papers.arxiv_2303_15073.simplexSliceRhs`,
  `Papers.arxiv_2303_15073.simplexSliceH`, `Papers.arxiv_2303_15073.simplexSliceRhsH`,
  `Papers.arxiv_2303_15073.simplexSlicePosIdx`, `Papers.arxiv_2303_15073.simplexSliceZeroIdx`,
  `Papers.arxiv_2303_15073.simplexSliceVertex`: constraint matrices, right-hand sides, support
  index sets, and scaled coordinate vertices for simplex-slice feasible sets.
- `Papers.arxiv_2303_15073.mem_simplexSliceFeasible_iff`,
  `Papers.arxiv_2303_15073.mem_rltSimplexSliceFeasible_iff`,
  `Papers.arxiv_2303_15073.extremePoints_simplexSliceFeasible`: explicit presentations of $F$,
  $\mathcal{F}$, and $\mathrm{ext}(F)$.
- `Papers.arxiv_2303_15073.mem_extremePoints_rltSimplexSliceFeasible_iff`: complete
  characterization of extreme points of $\mathcal{F}$ on simplex slices (Proposition 3.3).
- `Papers.arxiv_2303_15073.rltOptVal_simplexSlice_eq`: closed-form RLT optimal value on simplex
  slices when $\ell_R^*$ is finite (Corollary 3.2).
- `Papers.arxiv_2303_15073.mem_extremePoints_rltStandardQPFeasible_iff`,
  `Papers.arxiv_2303_15073.rltOptVal_standardQP_eq`: vertex characterization and unconditional
  closed-form RLT bound for standard quadratic programs (Corollary 3.3).

## Source correspondence

Formalizes Section 3.3.1 of `arXiv:2303.15073`:
- `\eqref{specific_QP}`, `\eqref{specific_F}`, `\eqref{def_ind_P}`, `\eqref{def_ind_Z}`,
  `\eqref{def_specific_V}`, `\eqref{def_specific_cF}`: `simplexSliceG`, `simplexSliceRhs`,
  `simplexSliceH`, `simplexSliceRhsH`, `simplexSlicePosIdx`, `simplexSliceZeroIdx`,
  `simplexSliceVertex`, `mem_simplexSliceFeasible_iff`, `mem_rltSimplexSliceFeasible_iff`,
  `extremePoints_simplexSliceFeasible`.
- `\label{complete_vertices}` (Proposition 3.3):
  `mem_extremePoints_rltSimplexSliceFeasible_iff`.
- `\label{RLT_specific_closed_form}`, `\eqref{upper_bound_lR}` (Corollary 3.2):
  `rltOptVal_simplexSlice_eq`.
- `\label{StQP_vertices}`, `\eqref{StQP}`, `\eqref{StQP_F}`, `\eqref{StQP_cF}` (Corollary 3.3):
  `mem_extremePoints_rltStandardQPFeasible_iff`, `rltOptVal_standardQP_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_15073

open Matrix

/-! ### Simplex-slice QP and RLT definitions -/

section SimplexSliceDefs

/-- Inequality constraint matrix `-I : Matrix n n ℝ` encoding `x ≥ 0` in `Gᵀ *ᵥ x ≤ 0`. -/
def simplexSliceG (n : Type*) [DecidableEq n] : Matrix n n ℝ := -1

lemma simplexSliceG_def (n : Type*) [DecidableEq n] : simplexSliceG n = -1 := rfl

@[simp, grind =] lemma simplexSliceG_apply (n : Type*) [DecidableEq n] (i j : n) :
    simplexSliceG n i j = if i = j then -1 else 0 := by
  simp only [simplexSliceG, Matrix.neg_apply, Matrix.one_apply]
  split_ifs <;> ring

@[simp, grind =] lemma simplexSliceG_transpose_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (x : n → ℝ) : (simplexSliceG n)ᵀ *ᵥ x = -x := by
  ext i
  simp [simplexSliceG, Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- Inequality right-hand side `0 : n → ℝ` for simplex slices. -/
def simplexSliceRhs (n : Type*) : n → ℝ := 0

lemma simplexSliceRhs_def (n : Type*) : simplexSliceRhs n = 0 := rfl

@[simp, grind =] lemma simplexSliceRhs_apply (n : Type*) (i : n) : simplexSliceRhs n i = 0 := rfl

/-- Equality constraint matrix `Matrix.replicateCol Unit a` encoding `aᵀ x = 1`. -/
def simplexSliceH {n : Type*} (a : n → ℝ) : Matrix n Unit ℝ := Matrix.replicateCol Unit a

lemma simplexSliceH_def {n : Type*} (a : n → ℝ) :
    simplexSliceH a = Matrix.replicateCol Unit a := rfl

@[simp, grind =] lemma simplexSliceH_apply {n : Type*} (a : n → ℝ) (i : n) (u : Unit) :
    simplexSliceH a i u = a i := rfl

@[simp, grind =] lemma simplexSliceH_transpose_mulVec {n : Type*} [Fintype n] (a x : n → ℝ)
    (u : Unit) : ((simplexSliceH a)ᵀ *ᵥ x) u = a ⬝ᵥ x := rfl

/-- Equality right-hand side `fun _ : Unit ↦ (1 : ℝ)` for simplex slices. -/
def simplexSliceRhsH : Unit → ℝ := fun _ ↦ 1

lemma simplexSliceRhsH_def : simplexSliceRhsH = fun _ : Unit ↦ (1 : ℝ) := rfl

@[simp, grind =] lemma simplexSliceRhsH_apply (u : Unit) : simplexSliceRhsH u = 1 := rfl

/-- Positive support index set $\mathbf{P} = \{j : a_j > 0\}$ of a simplex-slice normal vector. -/
def simplexSlicePosIdx {n : Type*} (a : n → ℝ) : Set n := {j : n | 0 < a j}

lemma simplexSlicePosIdx_def {n : Type*} (a : n → ℝ) :
    simplexSlicePosIdx a = {j : n | 0 < a j} := rfl

@[simp, grind =] lemma mem_simplexSlicePosIdx_iff {n : Type*} {a : n → ℝ} {j : n} :
    j ∈ simplexSlicePosIdx a ↔ 0 < a j := Iff.rfl

/-- Zero-entry index set $\mathbf{Z} = \{j : a_j = 0\}$ of a simplex-slice normal vector. -/
def simplexSliceZeroIdx {n : Type*} (a : n → ℝ) : Set n := {j : n | a j = 0}

lemma simplexSliceZeroIdx_def {n : Type*} (a : n → ℝ) :
    simplexSliceZeroIdx a = {j : n | a j = 0} := rfl

@[simp, grind =] lemma mem_simplexSliceZeroIdx_iff {n : Type*} {a : n → ℝ} {j : n} :
    j ∈ simplexSliceZeroIdx a ↔ a j = 0 := Iff.rfl

/-- Scaled coordinate vertex $(1 / a_j) e^j$ of the simplex slice $\{x \ge 0 : a^\top x = 1\}$. -/
noncomputable def simplexSliceVertex {n : Type*} [DecidableEq n] (a : n → ℝ) (j : n) : n → ℝ :=
  (1 / a j) • Pi.single j 1

lemma simplexSliceVertex_def {n : Type*} [DecidableEq n] (a : n → ℝ) (j : n) :
    simplexSliceVertex a j = (1 / a j) • Pi.single j 1 := rfl

lemma simplexSliceVertex_apply {n : Type*} [DecidableEq n] (a : n → ℝ) (j i : n) :
    simplexSliceVertex a j i = if i = j then 1 / a j else 0 := by
  rcases eq_or_ne i j with rfl | h
  · simp [simplexSliceVertex]
  · simp [simplexSliceVertex, h]

@[simp, grind =] lemma simplexSliceVertex_apply_self {n : Type*} [DecidableEq n] {a : n → ℝ}
    {j : n} (_hj : a j ≠ 0) : simplexSliceVertex a j j = 1 / a j := by
  simp [simplexSliceVertex]

@[simp, grind =] lemma simplexSliceVertex_apply_of_ne {n : Type*} [DecidableEq n] (a : n → ℝ)
    {j i : n} (hij : i ≠ j) : simplexSliceVertex a j i = 0 := by
  simp [simplexSliceVertex, Pi.single_eq_of_ne hij]

/-- Feasible region $F = \{x \in \mathbb{R}^n : a^\top x = 1,\; x \ge 0\}$ of a simplex-slice
QP. -/
theorem mem_simplexSliceFeasible_iff {n : Type*} [Fintype n] [DecidableEq n]
    {a : n → ℝ} {x : n → ℝ} :
    x ∈ qpFeasible (simplexSliceG n) (simplexSliceRhs n) (simplexSliceH a) simplexSliceRhsH ↔
      a ⬝ᵥ x = 1 ∧ 0 ≤ x := by
  rw [mem_qpFeasible_iff, simplexSliceG_transpose_mulVec]
  simp only [simplexSliceRhs_def, Pi.le_def, Pi.zero_apply, neg_nonpos,
    funext_iff, Unique.forall_iff, simplexSliceH_transpose_mulVec, simplexSliceRhsH_apply]
  exact and_comm

/-- Feasible region $\mathcal{F} = \{(x, X) : X a = x,\; a^\top x = 1,\; x \ge 0,\; X \ge 0\}$
of the RLT relaxation of a simplex-slice QP. -/
theorem mem_rltSimplexSliceFeasible_iff {n : Type*} [Fintype n] [DecidableEq n]
    {a : n → ℝ} {z : (n → ℝ) × Matrix.SymmFrobenius n} :
    z ∈ rltFeasible (simplexSliceG n) (simplexSliceRhs n) (simplexSliceH a) simplexSliceRhsH ↔
      z.2.toMatrix *ᵥ a = z.1 ∧ a ⬝ᵥ z.1 = 1 ∧ 0 ≤ z.1 ∧ ∀ i j, 0 ≤ z.2.toMatrix i j := by
  rw [mem_rltFeasible_iff, simplexSliceG_transpose_mulVec]
  have hH : (simplexSliceH a)ᵀ *ᵥ z.1 = simplexSliceRhsH ↔ a ⬝ᵥ z.1 = 1 := by
    simp [funext_iff]
  have hHX : (simplexSliceH a)ᵀ * z.2.toMatrix = Matrix.vecMulVec simplexSliceRhsH z.1 ↔
      z.2.toMatrix *ᵥ a = z.1 := by
    constructor
    · intro h
      ext j
      have h0 := congrFun (congrFun h ()) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, simplexSliceH_apply,
        Matrix.vecMulVec_apply, simplexSliceRhsH_apply, one_mul, Matrix.mulVec, dotProduct] at h0 ⊢
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h0
      rw [z.2.toMatrix_apply_comm j i, mul_comm]
    · intro h
      ext u j
      have hj := congrFun h j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, simplexSliceH_apply,
        Matrix.vecMulVec_apply, simplexSliceRhsH_apply, one_mul, Matrix.mulVec, dotProduct] at hj ⊢
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hj
      rw [z.2.toMatrix_apply_comm i j, mul_comm]
  have hQ : (∀ i j, 0 ≤ rltQuadMat (simplexSliceG n) (simplexSliceRhs n) z.1 z.2 i j) ↔
      ∀ i j, 0 ≤ z.2.toMatrix i j := by
    refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
    have hq : rltQuadMat (simplexSliceG n) (simplexSliceRhs n) z.1 z.2 i j = z.2.toMatrix i j := by
      simp [simplexSliceG, simplexSliceRhs]
    rw [hq]
  rw [hH, hHX, hQ]
  simp only [simplexSliceRhs_def, Pi.le_def, Pi.zero_apply, neg_nonpos]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h3, h2, h1, h4⟩, fun ⟨h3, h2, h1, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- For $a \in \mathbb{R}^n_+ \setminus \{0\}$, the extreme points of the simplex slice
$F = \{x \ge 0 : a^\top x = 1\}$ are precisely $\{(1 / a_j) e^j : j \in \mathbf{P}\}$. -/
theorem extremePoints_simplexSliceFeasible {n : Type*} [Fintype n] [DecidableEq n]
    {a : n → ℝ} (ha0 : 0 ≤ a) (hane : a ≠ 0) :
    Set.extremePoints ℝ
      (qpFeasible (simplexSliceG n) (simplexSliceRhs n) (simplexSliceH a) simplexSliceRhsH) =
      {simplexSliceVertex a j | j ∈ simplexSlicePosIdx a} := by
  have _ := Function.ne_iff.mp hane
  ext x
  rw [mem_extremePoints_qpFeasible_iff, mem_simplexSliceFeasible_iff]
  simp only [simplexSliceG_transpose_mulVec, simplexSliceRhs_apply, Pi.neg_apply, neg_eq_zero,
    Set.mem_ofPred_eq, mem_simplexSlicePosIdx_iff]
  constructor
  · rintro ⟨⟨hax, hx0⟩, hker⟩
    have hzero_of_a0 : ∀ i : n, a i = 0 → x i = 0 := by
      intro i hai
      by_contra hxi
      have h1 : (Pi.single i (1 : ℝ) : n → ℝ) = 0 := by
        refine hker (Pi.single i 1) (fun k hxk ↦ ?_) (funext fun _ ↦ ?_)
        · have hki : k ≠ i := fun h ↦ hxi (h ▸ hxk)
          exact Pi.single_eq_of_ne hki 1
        · rw [simplexSliceH_transpose_mulVec, dotProduct]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rcases eq_or_ne k i with rfl | hki
          · simp [hai]
          · simp [Pi.single_eq_of_ne hki]
      have h1i := congrFun h1 i
      simp at h1i
    have hunique : ∀ i₁ i₂ : n, x i₁ ≠ 0 → x i₂ ≠ 0 → i₁ = i₂ := by
      intro i₁ i₂ hxi₁ hxi₂
      by_contra hne12
      let d : n → ℝ := a i₂ • Pi.single i₁ 1 - a i₁ • Pi.single i₂ 1
      have hd0 : d = 0 := by
        refine hker d (fun k hxk ↦ ?_) (funext fun _ ↦ ?_)
        · have hk1 : k ≠ i₁ := fun h ↦ hxi₁ (h ▸ hxk)
          have hk2 : k ≠ i₂ := fun h ↦ hxi₂ (h ▸ hxk)
          simp [d, Pi.single_eq_of_ne hk1, Pi.single_eq_of_ne hk2]
        · rw [simplexSliceH_transpose_mulVec, dotProduct]
          simp only [d, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_sub,
            Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
          ring
      have hdi₁ := congrFun hd0 i₁
      simp only [d, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hne12, smul_eq_mul, mul_one, mul_zero, sub_zero, Pi.zero_apply] at hdi₁
      exact hxi₂ (hzero_of_a0 i₂ hdi₁)
    have hex_nz : ∃ j : n, x j ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : a ⬝ᵥ x = 0 := by simp [dotProduct, hall]
      linarith
    obtain ⟨j, hxj⟩ := hex_nz
    have haj_ne : a j ≠ 0 := fun haj0 ↦ hxj (hzero_of_a0 j haj0)
    have haj_pos : 0 < a j := lt_of_le_of_ne (ha0 j) haj_ne.symm
    refine ⟨j, haj_pos, funext fun i ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hij
    · have hdot : a ⬝ᵥ x = a j * x j := by
        simp only [dotProduct]
        exact Finset.sum_eq_single j (fun k _ hkj ↦ by
          have hxk : x k = 0 := by by_contra hxk_ne; exact hkj (hunique k j hxk_ne hxj)
          rw [hxk, mul_zero]) (fun hj_not ↦ absurd (Finset.mem_univ j) hj_not)
      rw [hdot] at hax
      rw [simplexSliceVertex_apply_self haj_ne, one_div]
      exact inv_eq_of_mul_eq_one_right hax
    · rw [simplexSliceVertex_apply_of_ne a hij.symm]
      by_contra hxi
      exact hij.symm (hunique i j (Ne.symm hxi) hxj)
  · rintro ⟨j, haj, rfl⟩
    refine ⟨⟨?_, fun i ↦ ?_⟩, fun d hd0 hdH ↦ funext fun i ↦ ?_⟩
    · simp only [simplexSliceVertex, dotProduct, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [one_div, mul_comm, inv_mul_cancel₀ haj.ne']
    · rw [simplexSliceVertex_apply]
      split_ifs
      · exact div_nonneg zero_le_one haj.le
      · exact le_rfl
    · rw [Pi.zero_apply]
      rcases eq_or_ne j i with rfl | hij
      · have hd_other : ∀ k : n, k ≠ j → d k = 0 := fun k hkj ↦
          hd0 k (simplexSliceVertex_apply_of_ne a hkj)
        have hsum : a ⬝ᵥ d = a j * d j := by
          simp only [dotProduct]
          exact Finset.sum_eq_single j (fun k _ hkj ↦ by rw [hd_other k hkj, mul_zero])
            (fun hj_not ↦ absurd (Finset.mem_univ j) hj_not)
        have h0 := congrFun hdH ()
        rw [simplexSliceH_transpose_mulVec, hsum] at h0
        exact (mul_eq_zero.mp h0).resolve_left haj.ne'
      · exact hd0 i (simplexSliceVertex_apply_of_ne a hij.symm)

end SimplexSliceDefs

/-! ### Private convex-combination and minimal-face helpers -/

section PrivateHelpers

private lemma eq_of_mem_extremePoints_of_sum_smul_eq {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] {P : Set E} (hP : Convex ℝ P)
    {z : E} (hz : z ∈ Set.extremePoints ℝ P)
    {s : Finset ι} {c : ι → ℝ} {y : ι → E}
    (hc0 : ∀ i ∈ s, 0 ≤ c i) (hy : ∀ i ∈ s, y i ∈ P)
    (hsum : ∑ i ∈ s, c i = 1) (hz_eq : z = ∑ i ∈ s, c i • y i) :
    ∃ i ∈ s, 0 < c i ∧ z = y i := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty => simp at hsum
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hsum hz_eq
    have ha0 : 0 ≤ c a := hc0 a (Finset.mem_insert_self a s)
    have hya : y a ∈ P := hy a (Finset.mem_insert_self a s)
    rcases eq_or_lt_of_le ha0 with hca0 | hcapos
    · rw [← hca0, zero_add] at hsum
      rw [← hca0, zero_smul, zero_add] at hz_eq
      obtain ⟨i, his, hci, hzi⟩ := ih hz
        (fun i hi ↦ hc0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)) hsum hz_eq
      exact ⟨i, Finset.mem_insert_of_mem his, hci, hzi⟩
    · by_cases hca1 : c a = 1
      · have hs0 : ∑ i ∈ s, c i = 0 := by linarith
        have hall0 : ∀ i ∈ s, c i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg
            fun i hi ↦ hc0 i (Finset.mem_insert_of_mem hi)).mp hs0
        have hrem0 : ∑ i ∈ s, c i • y i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by rw [hall0 i hi, zero_smul]
        refine ⟨a, Finset.mem_insert_self a s, hcapos, ?_⟩
        rw [hz_eq, hca1, one_smul, hrem0, add_zero]
      · have hca_lt1 : c a < 1 := by
          have hs_nn : 0 ≤ ∑ i ∈ s, c i :=
            Finset.sum_nonneg fun i hi ↦ hc0 i (Finset.mem_insert_of_mem hi)
          exact lt_of_le_of_ne (by linarith) hca1
        set b : ℝ := 1 - c a
        have hbpos : 0 < b := sub_pos.mpr hca_lt1
        have hs_eq_b : ∑ i ∈ s, c i = b := by dsimp only [b]; linarith
        let y' : E := ∑ i ∈ s, (c i / b) • y i
        have hy'_mem : y' ∈ P := by
          refine hP.sum_mem
            (fun i hi ↦ div_nonneg (hc0 i (Finset.mem_insert_of_mem hi)) hbpos.le) ?_
            (fun i hi ↦ hy i (Finset.mem_insert_of_mem hi))
          rw [← Finset.sum_div, hs_eq_b, div_self hbpos.ne']
        have hzy'_eq : z = c a • y a + b • y' := by
          rw [hz_eq, Finset.smul_sum]; congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, mul_div_cancel₀ _ hbpos.ne']
        have hy_eq : y a = z := hz.2 hya hy'_mem
          ⟨c a, b, hcapos, hbpos, by dsimp only [b]; ring, hzy'_eq.symm⟩
        exact ⟨a, Finset.mem_insert_self a s, hcapos, hy_eq.symm⟩

private lemma eq_zero_of_rltSimplexSlice_extreme_zero_entry {n : Type*} [Fintype n] [DecidableEq n]
    {a : n → ℝ} (ha0 : 0 ≤ a) {x : n → ℝ} {X : Matrix.SymmFrobenius n}
    (hz_ext : (x, X) ∈ Set.extremePoints ℝ
      (rltFeasible (simplexSliceG n) (simplexSliceRhs n) (simplexSliceH a) simplexSliceRhsH))
    {i j : n} (hai : a i = 0) : X.toMatrix i j = 0 := by
  obtain ⟨hfeas, hker⟩ := mem_extremePoints_rltFeasible_iff.mp hz_ext
  obtain ⟨hXa_eq, _, _, hX_nn⟩ := mem_rltSimplexSliceFeasible_iff.mp hfeas
  by_contra hXij
  have hXij_pos : 0 < X.toMatrix i j := lt_of_le_of_ne (hX_nn i j) (Ne.symm hXij)
  have hXji_pos : 0 < X.toMatrix j i := by rwa [X.toMatrix_apply_comm j i]
  let D : Matrix.SymmFrobenius n := Matrix.SymmFrobenius.symmSingle i j
  have hQ_supp : ∀ r c : n,
      rltQuadMat (simplexSliceG n) (simplexSliceRhs n) x X r c = 0 →
        rltQuadLin (simplexSliceG n) (simplexSliceRhs n) (a j • Pi.single i 1) D r c = 0 := by
    intro r c hXrc
    simp only [rltQuadMat_def, simplexSliceG, simplexSliceRhs, Matrix.transpose_neg,
      Matrix.transpose_one, neg_mul, mul_neg, neg_neg, one_mul, mul_one,
      Matrix.vecMulVec_zero, sub_zero, add_zero] at hXrc
    simp only [rltQuadLin_def, simplexSliceG, simplexSliceRhs, Matrix.transpose_neg,
      Matrix.transpose_one, neg_mul, mul_neg, neg_neg, one_mul, mul_one,
      Matrix.vecMulVec_zero, sub_zero, D]
    by_cases hcond : (r = i ∧ c = j) ∨ (r = j ∧ c = i)
    · rcases hcond with ⟨hri, hcj⟩ | ⟨hrj, hci⟩
      · rw [hri, hcj] at hXrc
        exact absurd (show X.toMatrix i j = 0 by simpa using hXrc) hXij_pos.ne'
      · rw [hrj, hci] at hXrc
        exact absurd (show X.toMatrix j i = 0 by simpa using hXrc) hXji_pos.ne'
    · simp [Matrix.SymmFrobenius.toMatrix_symmSingle_apply, hcond]
  rcases eq_or_lt_of_le (ha0 j) with haj0 | haj_pos
  · have hD0 := (hker 0 D (fun _ _ ↦ by simp) (funext fun _ ↦ by simp)
      (by
        ext _ c
        simp only [Matrix.mul_apply, Matrix.transpose_apply, simplexSliceH_apply, D,
          Matrix.SymmFrobenius.toMatrix_symmSingle_apply, Matrix.vecMulVec_apply,
          simplexSliceRhsH_apply, one_mul, Pi.zero_apply]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        split_ifs with hrc
        · rcases hrc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hai, haj0.symm]
        · simp)
      (fun r c hXrc ↦ by
        have h := hQ_supp r c hXrc
        simpa [rltQuadLin_def, simplexSliceG, simplexSliceRhs] using h)).2
    have hDii := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hD0) i) j
    simp [D] at hDii
  · simp only [Pi.zero_apply] at haj_pos
    have hij_ne : i ≠ j := fun h ↦ by subst h; linarith
    let d : n → ℝ := a j • Pi.single i 1
    have hD0 := (hker d D
      (fun k hxk ↦ by
        simp only [simplexSliceG_transpose_mulVec, simplexSliceRhs_apply, Pi.neg_apply,
          neg_eq_zero] at hxk ⊢
        have hki : k ≠ i := by
          intro hki
          rw [hki] at hxk
          have hXa_i : (X.toMatrix *ᵥ a) i = x i := congrFun hXa_eq i
          have hxi_ge : X.toMatrix i j * a j ≤ x i := by
            rw [← hXa_i, Matrix.mulVec, dotProduct]
            exact Finset.single_le_sum (fun l _ ↦ mul_nonneg (hX_nn i l) (ha0 l))
              (Finset.mem_univ j)
          nlinarith
        simp [d, Pi.single_eq_of_ne hki])
      (funext fun _ ↦ by
        simp only [d, Matrix.mulVec, dotProduct, Pi.smul_apply,
          Pi.single_apply, smul_eq_mul, Pi.zero_apply]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hri : r = i <;> simp [hri, hai])
      (by
        ext _ c
        simp only [Matrix.mul_apply, Matrix.transpose_apply, simplexSliceH_apply, D,
          Matrix.SymmFrobenius.toMatrix_symmSingle_apply, Matrix.vecMulVec_apply,
          simplexSliceRhsH_apply, one_mul, d, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        by_cases hci : c = i
        · subst hci
          rw [Finset.sum_eq_single j]
          · simp [hij_ne.symm]
          · intro r _ hrj
            have hzero : (if (r = c ∧ c = j) ∨ (r = j ∧ c = c) then (1 : ℝ) else 0) = 0 := by
              split_ifs with h
              · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact absurd h2 hij_ne
                · exact absurd h1 hrj
              · rfl
            rw [hzero, mul_zero]
          · intro hj_not; exact absurd (Finset.mem_univ j) hj_not
        · by_cases hcj : c = j
          · subst hcj
            have hsum0 : ∑ r : n,
                a r * (if (r = i ∧ c = c) ∨ (r = c ∧ c = i) then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero fun r _ ↦ by
                split_ifs with hcond
                · rcases hcond with ⟨rfl, _⟩ | ⟨rfl, h2⟩
                  · simp [hai]
                  · exact absurd h2 hci
                · simp
            rw [hsum0]; simp [hci]
          · have hsum0 : ∑ r : n,
                a r * (if (r = i ∧ c = j) ∨ (r = j ∧ c = i) then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero fun r _ ↦ by
                have hcond : ¬ ((r = i ∧ c = j) ∨ (r = j ∧ c = i)) := by
                  rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> [exact hcj h2; exact hci h2]
                simp [hcond]
            rw [hsum0]; simp [hci])
      hQ_supp).2
    have hDii := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hD0) i) j
    simp [D] at hDii

private lemma isMinimalFace_rltFeasible_eq_singleton {n m p : Type*}
    [Fintype n] [Finite m] [Finite p]
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    (hne_ext : (Set.extremePoints ℝ (rltFeasible G g H h)).Nonempty)
    {F₀ : Set ((n → ℝ) × Matrix.SymmFrobenius n)}
    (hF₀ : IsMinimalFace (rltFeasible G g H h) F₀) :
    ∃ e ∈ Set.extremePoints ℝ (rltFeasible G g H h), F₀ = {e} := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite p
  let idxTy := m ⊕ (p ⊕ p) ⊕ ((p × n) ⊕ (p × n)) ⊕ (m × m)
  let _ := Fintype.ofFinite idxTy
  let f := rltConstraintFun G g H h
  let b := rltConstraintBound n g h
  let P := rltFeasible G g H h
  have hP_poly : P = TauCeti.polyhedron f b := rltFeasible_eq_polyhedron G g H h
  have hnoline : ∀ w, w ∈ rltRecession G g H h → -w ∈ rltRecession G g H h → w = 0 := by
    by_contra hline; push Not at hline; obtain ⟨w, hw, hnw, hw0⟩ := hline
    have hemp := (extremePoints_rltFeasible_eq_empty_iff_exists_line_rltRecession
      (hne_ext.mono extremePoints_subset)).mpr ⟨w, hw0, hw, hnw⟩
    rw [hemp] at hne_ext; exact Set.not_nonempty_empty hne_ext
  let actFin : (n → ℝ) × Matrix.SymmFrobenius n → Finset idxTy :=
    fun z ↦ Finset.univ.filter (fun idx ↦ f idx z = b idx)
  let cardSet : Finset ℕ := (Finset.range (Fintype.card idxTy + 1)).filter
    (fun k ↦ ∃ z ∈ F₀, (actFin z).card = k)
  obtain ⟨z_init, hz_init⟩ := hF₀.isFace.nonempty
  have hcard_ne : cardSet.Nonempty := ⟨(actFin z_init).card,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_univ _)), z_init, hz_init, rfl⟩⟩
  obtain ⟨z₀, hz₀F₀, hz₀_card⟩ : ∃ z₀ ∈ F₀, (actFin z₀).card = cardSet.max' hcard_ne := by
    have hmem := Finset.max'_mem cardSet hcard_ne
    exact (Finset.mem_filter.mp hmem).2
  have hz₀_max : ∀ z ∈ F₀, (actFin z).card ≤ (actFin z₀).card := fun z hz ↦ by
    rw [hz₀_card]
    exact Finset.le_max' cardSet _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_univ _)), z, hz, rfl⟩)
  have hz₀P : z₀ ∈ P := hF₀.isFace.subset hz₀F₀
  have hz₀_ext : z₀ ∈ Set.extremePoints ℝ P := by
    rw [hP_poly, TauCeti.mem_extremePoints_polyhedron_iff]
    refine ⟨hP_poly ▸ hz₀P, fun w hw ↦ ?_⟩; by_contra hw0
    have hnot_rec : ¬ (∀ idx, 0 ≤ f idx w) ∨ ¬ (∀ idx, 0 ≤ f idx (-w)) := by
      by_contra hboth; push Not at hboth
      have hrec_eq := recessionCone_rltFeasible_eq (hne_ext.mono extremePoints_subset)
      have hw_rec : w ∈ rltRecession G g H h := by
        rw [← hrec_eq]; change w ∈ (Set.recessionCone ℝ P : Set _)
        rw [hP_poly, SetLike.mem_coe, Set.mem_recessionCone]
        rintro x hx t ht; rw [TauCeti.mem_polyhedron] at hx ⊢
        intro idx; rw [map_add, map_smul, smul_eq_mul]
        nlinarith [hx idx, hboth.1 idx]
      have hnw_rec : -w ∈ rltRecession G g H h := by
        rw [← hrec_eq]; change -w ∈ (Set.recessionCone ℝ P : Set _)
        rw [hP_poly, SetLike.mem_coe, Set.mem_recessionCone]
        rintro x hx t ht; rw [TauCeti.mem_polyhedron] at hx ⊢
        intro idx; rw [map_add, map_smul, smul_eq_mul]
        nlinarith [hx idx, hboth.2 idx]
      exact hw0 (hnoline w hw_rec hnw_rec)
    obtain ⟨u, hu_act, idx_neg, hidx_neg⟩ :
        ∃ u, (∀ idx ∈ TauCeti.activeSet f b z₀, f idx u = 0) ∧ ∃ idx, f idx u < 0 := by
      rcases hnot_rec with h1 | h2
      · push Not at h1; exact ⟨w, hw, h1⟩
      · push Not at h2; exact ⟨-w, fun idx hidx ↦ by rw [map_neg, hw idx hidx, neg_zero], h2⟩
    let negSet := Finset.univ.filter (fun idx ↦ f idx u < 0)
    have hneg_ne : negSet.Nonempty :=
      ⟨idx_neg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_neg⟩⟩
    let ratio := fun idx ↦ (f idx z₀ - b idx) / (-f idx u)
    obtain ⟨idx_min, hidx_min_mem, hidx_min_le⟩ := negSet.exists_min_image ratio hneg_ne
    have hmin_neg : f idx_min u < 0 := (Finset.mem_filter.mp hidx_min_mem).2
    have hmin_not_act : idx_min ∉ TauCeti.activeSet f b z₀ := fun hact ↦ by
      have := hu_act idx_min hact; linarith
    have hmin_slack : 0 < f idx_min z₀ - b idx_min := by
      have hge := (TauCeti.mem_polyhedron.mp (hP_poly ▸ hz₀P)) idx_min
      exact lt_of_le_of_ne (sub_nonneg.mpr hge)
        (fun h0 ↦ hmin_not_act (TauCeti.mem_activeSet.mpr (sub_eq_zero.mp h0.symm)))
    let t : ℝ := ratio idx_min
    have ht_pos : 0 < t := div_pos hmin_slack (neg_pos.mpr hmin_neg)
    have hz₁_mem : z₀ + t • u ∈ P := by
      rw [hP_poly, TauCeti.mem_polyhedron]; intro idx; rw [map_add, map_smul, smul_eq_mul]
      by_cases hidx_u : f idx u < 0
      · have hle_ratio : t ≤ ratio idx :=
          hidx_min_le idx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_u⟩)
        have hpos_den : 0 < -f idx u := neg_pos.mpr hidx_u
        have h1 : t * (-f idx u) ≤ f idx z₀ - b idx := (le_div_iff₀ hpos_den).mp hle_ratio
        linarith
      · push Not at hidx_u; have hge := (TauCeti.mem_polyhedron.mp (hP_poly ▸ hz₀P)) idx; nlinarith
    let posSet : Finset idxTy := Finset.univ.filter (fun idx ↦ 0 < f idx u)
    let eps : ℝ := if hpos : posSet.Nonempty then
      posSet.inf' hpos (fun idx ↦ (f idx z₀ - b idx) / f idx u) else 1
    have heps_pos : 0 < eps := by
      dsimp only [eps]; split_ifs with hpos
      · rw [Finset.lt_inf'_iff]; intro idx hidx
        have hpos_u : 0 < f idx u := (Finset.mem_filter.mp hidx).2
        have hnot_act : idx ∉ TauCeti.activeSet f b z₀ := fun ha ↦ by
          have := hu_act idx ha; linarith
        have hslack : 0 < f idx z₀ - b idx :=
          lt_of_le_of_ne (sub_nonneg.mpr ((TauCeti.mem_polyhedron.mp (hP_poly ▸ hz₀P)) idx))
            (fun h0 ↦ hnot_act (TauCeti.mem_activeSet.mpr (sub_eq_zero.mp h0.symm)))
        exact div_pos hslack hpos_u
      · norm_num
    have hz₂_mem : z₀ - eps • u ∈ P := by
      rw [hP_poly, TauCeti.mem_polyhedron]; intro idx; rw [map_sub, map_smul, smul_eq_mul]
      have hge := (TauCeti.mem_polyhedron.mp (hP_poly ▸ hz₀P)) idx
      by_cases hidx_u : 0 < f idx u
      · have hmem_pos : idx ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_u⟩
        have hpos_ne : posSet.Nonempty := ⟨idx, hmem_pos⟩
        have heps_le : eps ≤ (f idx z₀ - b idx) / f idx u := by
          dsimp only [eps]
          split_ifs
          exact Finset.inf'_le _ hmem_pos
        have h1 : eps * f idx u ≤ f idx z₀ - b idx := (le_div_iff₀ hidx_u).mp heps_le
        linarith
      · push Not at hidx_u; nlinarith
    have hden : 0 < t + eps := add_pos ht_pos heps_pos
    have hz_step_F₀ : z₀ + t • u ∈ F₀ := by
      refine hF₀.isFace.isExtreme.2 hz₁_mem hz₂_mem hz₀F₀
        ⟨eps / (t + eps), t / (t + eps), div_pos heps_pos hden, div_pos ht_pos hden, ?_, ?_⟩
      · rw [← add_div, add_comm eps t, div_self hden.ne']
      · apply Prod.ext
        · ext i; simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_sub, Pi.add_apply,
            Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hden.ne']; ring
        · ext i j; simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_sub, map_add, map_sub,
            map_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          field_simp [hden.ne']; ring
    have hsub_step : actFin z₀ ⊂ actFin (z₀ + t • u) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun idx hidx ↦ ?_, fun heq ↦ ?_⟩
      · have hact : idx ∈ TauCeti.activeSet f b z₀ :=
          TauCeti.mem_activeSet.mpr (Finset.mem_filter.mp hidx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [map_add, map_smul, smul_eq_mul, hu_act idx hact, mul_zero, add_zero]
        exact TauCeti.mem_activeSet.mp hact
      · have hmin_act : idx_min ∈ actFin (z₀ + t • u) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [map_add, map_smul, smul_eq_mul, t, ratio]
          have hdiv : (f idx_min z₀ - b idx_min) / (-f idx_min u) * f idx_min u =
              -(f idx_min z₀ - b idx_min) := by
            have hne : -f idx_min u ≠ 0 := (neg_pos.mpr hmin_neg).ne'
            calc (f idx_min z₀ - b idx_min) / (-f idx_min u) * f idx_min u
              _ = -((f idx_min z₀ - b idx_min) / (-f idx_min u) * (-f idx_min u)) := by ring
              _ = -(f idx_min z₀ - b idx_min) := by rw [div_mul_cancel₀ _ hne]
          linarith
        rw [← heq] at hmin_act
        exact hmin_not_act (TauCeti.mem_activeSet.mpr (Finset.mem_filter.mp hmin_act).2)
    have hcard_lt : (actFin z₀).card < (actFin (z₀ + t • u)).card :=
      Finset.card_lt_card hsub_step
    have hle_max := hz₀_max (z₀ + t • u) hz_step_F₀
    omega
  exact ⟨z₀, hz₀_ext, (hF₀.2 {z₀} (isFace_singleton_iff_mem_extremePoints.mpr hz₀_ext)
    (Set.singleton_subset_iff.mpr hz₀F₀)).symm⟩

end PrivateHelpers

/-! ### Complete RLT vertex characterization and closed-form bound (Prop 3.3, Cors 3.2–3.3) -/

section SimplexSliceResults

/-- Complete characterization of extreme points of the RLT relaxation on a simplex slice
(Proposition 3.3): for $a \in \mathbb{R}^n_+ \setminus \{0\}$, every extreme point of
$\mathcal{F}$ is either a rank-one lift $(v, v v^\top)$ for $v \in V$ or a midpoint cross-product
lift $(\frac{1}{2}(v^1 + v^2), \frac{1}{2}(v^1 (v^2)^\top + v^2 (v^1)^\top))$ for distinct
$v^1, v^2 \in V$. -/
theorem mem_extremePoints_rltSimplexSliceFeasible_iff {n : Type*} [Fintype n] [DecidableEq n]
    {a : n → ℝ} (ha0 : 0 ≤ a) (hane : a ≠ 0)
    (z : (n → ℝ) × Matrix.SymmFrobenius n) :
    z ∈ Set.extremePoints ℝ
      (rltFeasible (simplexSliceG n) (simplexSliceRhs n) (simplexSliceH a) simplexSliceRhsH) ↔
      (∃ v ∈ Set.extremePoints ℝ
          (qpFeasible (simplexSliceG n) (simplexSliceRhs n) (simplexSliceH a) simplexSliceRhsH),
        z = (v, symmOuter v)) ∨
      (∃ v₁ ∈ Set.extremePoints ℝ
          (qpFeasible (simplexSliceG n) (simplexSliceRhs n) (simplexSliceH a) simplexSliceRhsH),
        ∃ v₂ ∈ Set.extremePoints ℝ
          (qpFeasible (simplexSliceG n) (simplexSliceRhs n) (simplexSliceH a) simplexSliceRhsH),
          v₁ ≠ v₂ ∧ z = ((1 / 2 : ℝ) • (v₁ + v₂), symmCross v₁ v₂)) := by
  let F := qpFeasible (simplexSliceG n) (simplexSliceRhs n) (simplexSliceH a) simplexSliceRhsH
  let cF := rltFeasible (simplexSliceG n) (simplexSliceRhs n) (simplexSliceH a) simplexSliceRhsH
  constructor
  · intro hz_ext
    rcases z with ⟨x, X⟩
    obtain ⟨hXa_eq, hax_eq, _, hX_nn⟩ := mem_rltSimplexSliceFeasible_iff.mp hz_ext.1
    have hX_zero_of_a0 : ∀ i j : n, a i = 0 → X.toMatrix i j = 0 :=
      fun _ _ hai ↦ eq_zero_of_rltSimplexSlice_extreme_zero_entry ha0 hz_ext hai
    have hX_zero_of_a0_right : ∀ i j : n, a j = 0 → X.toMatrix i j = 0 := fun i j haj ↦ by
      rw [X.toMatrix_apply_comm i j]; exact hX_zero_of_a0 j i haj
    let P : Finset n := Finset.univ.filter (fun k : n ↦ 0 < a k)
    let w : n → n → ℝ := fun k ↦ simplexSliceVertex a k
    let W : n → Matrix.SymmFrobenius n := fun k ↦ symmOuter (w k)
    let zp : n × n → n → ℝ := fun p ↦ (1 / 2 : ℝ) • (w p.1 + w p.2)
    let Zp : n × n → Matrix.SymmFrobenius n := fun p ↦ symmCross (w p.1) (w p.2)
    let offP : Finset (n × n) := (P ×ˢ P).filter (fun p : n × n ↦ p.1 ≠ p.2)
    let S : Finset (n ⊕ (n × n)) := P.disjSum offP
    let coeff : n ⊕ (n × n) → ℝ
      | Sum.inl k => X.toMatrix k k * a k ^ 2
      | Sum.inr p => X.toMatrix p.1 p.2 * (a p.1 * a p.2)
    let pt : n ⊕ (n × n) → (n → ℝ) × Matrix.SymmFrobenius n
      | Sum.inl k => (w k, W k)
      | Sum.inr p => (zp p, Zp p)
    have hw_mem_V : ∀ k ∈ P, w k ∈ F := fun k hk ↦ by
      have hk_pos : 0 < a k := (Finset.mem_filter.mp hk).2
      have hmem : w k ∈ Set.extremePoints ℝ F := by
        rw [extremePoints_simplexSliceFeasible ha0 hane]; exact ⟨k, hk_pos, rfl⟩
      exact hmem.1
    have hpt_mem : ∀ s ∈ S, pt s ∈ cF := by
      intro s hs
      rcases s with k | p
      · exact symmOuter_mem_rltFeasible (hw_mem_V k (by simpa [S] using hs))
      · have hp : p ∈ offP := by simpa [S] using hs
        have hpP := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        exact symmCross_mem_rltFeasible (hw_mem_V p.1 hpP.1) (hw_mem_V p.2 hpP.2)
    have hcoeff_nn : ∀ s ∈ S, 0 ≤ coeff s := by
      rintro (k | p) _
      · exact mul_nonneg (hX_nn k k) (sq_nonneg _)
      · exact mul_nonneg (hX_nn p.1 p.2) (mul_nonneg (ha0 p.1) (ha0 p.2))
    have hcoeff_sum : ∑ s ∈ S, coeff s = 1 := by
      rw [Finset.sum_disjSum]
      have hdiag : ∑ k ∈ P, X.toMatrix k k * a k ^ 2 =
          ∑ k ∈ P, a k * (X.toMatrix k k * a k) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      have hoff : ∑ p ∈ offP, X.toMatrix p.1 p.2 * (a p.1 * a p.2) =
          ∑ i ∈ P, ∑ j ∈ P.erase i, a i * (X.toMatrix i j * a j) := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← Finset.sum_erase_add P _ hi]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp only [hji, not_false_eq_true, ↓reduceIte]; ring
      have hcombine : (∑ k ∈ P, a k * (X.toMatrix k k * a k)) +
          ∑ i ∈ P, ∑ j ∈ P.erase i, a i * (X.toMatrix i j * a j) =
          ∑ i ∈ P, ∑ j ∈ P, a i * (X.toMatrix i j * a j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [add_comm, Finset.sum_erase_add P (fun j ↦ a i * (X.toMatrix i j * a j)) hi]
      rw [hdiag, hoff, hcombine]
      have hfull : ∑ i ∈ P, ∑ j ∈ P, a i * (X.toMatrix i j * a j) = a ⬝ᵥ x := by
        have hx_i : ∀ i : n, (X.toMatrix *ᵥ a) i = x i := congrFun hXa_eq
        simp only [dotProduct, Matrix.mulVec] at hx_i ⊢
        have hinner_i (i : n) : ∑ j ∈ P, a i * (X.toMatrix i j * a j) = a i * x i := by
          calc ∑ j ∈ P, a i * (X.toMatrix i j * a j)
              = ∑ j : n, a i * (X.toMatrix i j * a j) := by
                  refine Finset.sum_subset (Finset.subset_univ P) fun j _ hjP ↦ ?_
                  have haj0 : a j = 0 :=
                    le_antisymm (le_of_not_gt (by simpa [P] using hjP)) (ha0 j)
                  simp [haj0]
            _ = a i * ∑ j : n, X.toMatrix i j * a j := by rw [Finset.mul_sum]
            _ = a i * x i := by rw [hx_i i]
        simp_rw [hinner_i]
        refine Finset.sum_subset (Finset.subset_univ P) fun i _ hiP ↦ ?_
        have hai0 : a i = 0 := le_antisymm (le_of_not_gt (by simpa [P] using hiP)) (ha0 i)
        simp [hai0]
      rw [hfull]
      exact hax_eq
    have hX_comb : ∑ s ∈ S, coeff s • (pt s).2 = X := by
      ext r c
      rw [map_sum, Matrix.sum_apply, Finset.sum_disjSum]
      by_cases har : 0 < a r
      · by_cases hac : 0 < a c
        · have hrP : r ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ r, har⟩
          have hcP : c ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hac⟩
          rcases eq_or_ne r c with rfl | hrc
          · have h1 : (∑ k ∈ P, (coeff (Sum.inl k) • (W k)).toMatrix r r) = X.toMatrix r r := by
              rw [Finset.sum_eq_single r]
              · simp only [coeff, map_smul, Matrix.smul_apply, W, toMatrix_symmOuter_apply, w,
                  simplexSliceVertex_apply_self har.ne', smul_eq_mul]
                field_simp [har.ne']
              · intro k _ hkr
                simp [coeff, W, w, toMatrix_symmOuter_apply, hkr.symm]
              · intro hr_not; exact absurd hrP hr_not
            have h2 : (∑ p ∈ offP, (coeff (Sum.inr p) • (Zp p)).toMatrix r r) = 0 := by
              refine Finset.sum_eq_zero fun p hp ↦ ?_
              have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
              simp only [map_smul, Matrix.smul_apply, Zp, toMatrix_symmCross_apply, w,
                simplexSliceVertex_apply, smul_eq_mul]
              by_cases hr1 : r = p.1
              · subst hr1; simp [hp_ne]
              · simp [hr1]
            rw [h1, h2, add_zero]
          · have h1 : (∑ k ∈ P, (coeff (Sum.inl k) • (W k)).toMatrix r c) = 0 := by
              refine Finset.sum_eq_zero fun k _ ↦ ?_
              simp only [map_smul, Matrix.smul_apply, W, toMatrix_symmOuter_apply, w,
                simplexSliceVertex_apply, smul_eq_mul]
              by_cases hrk : r = k
              · subst hrk; simp [hrc.symm]
              · simp [hrk]
            have h2 :
                (∑ p ∈ offP, (coeff (Sum.inr p) • (Zp p)).toMatrix r c) = X.toMatrix r c := by
              rw [Finset.sum_filter, Finset.sum_product]
              have hinner (i : n) :
                  (∑ j ∈ P, if i ≠ j then
                    (coeff (Sum.inr (i, j)) • (Zp (i, j))).toMatrix r c else 0) =
                    if i = r then (1 / 2 : ℝ) * X.toMatrix r c
                    else if i = c then (1 / 2 : ℝ) * X.toMatrix c r else 0 := by
                rcases eq_or_ne i r with rfl | hir
                · simp only [↓reduceIte]
                  rw [Finset.sum_eq_single c]
                  · simp only [ne_eq, hrc, not_false_eq_true, ↓reduceIte]
                    dsimp only [coeff, Zp, w]
                    simp only [map_smul, Matrix.smul_apply, toMatrix_symmCross_apply,
                      simplexSliceVertex_apply_self har.ne',
                      simplexSliceVertex_apply_self hac.ne',
                      simplexSliceVertex_apply_of_ne a hrc.symm, smul_eq_mul,
                      mul_zero, add_zero]
                    field_simp [har.ne', hac.ne']
                  · intro j _ hjc
                    rcases eq_or_ne i j with rfl | hrj
                    · simp
                    · simp only [ne_eq, hrj, not_false_eq_true, ↓reduceIte]
                      dsimp only [coeff, Zp, w]
                      simp [simplexSliceVertex_apply_of_ne a hjc.symm,
                        simplexSliceVertex_apply_of_ne a hrc.symm]
                  · intro hc_not; exact absurd hcP hc_not
                · rcases eq_or_ne i c with rfl | hic
                  · simp only [hir, ↓reduceIte]
                    rw [Finset.sum_eq_single r]
                    · simp only [ne_eq, hrc.symm, not_false_eq_true, ↓reduceIte]
                      dsimp only [coeff, Zp, w]
                      simp only [map_smul, Matrix.smul_apply, toMatrix_symmCross_apply,
                        simplexSliceVertex_apply_self har.ne',
                        simplexSliceVertex_apply_self hac.ne',
                        simplexSliceVertex_apply_of_ne a hrc, smul_eq_mul,
                        zero_mul, zero_add]
                      field_simp [har.ne', hac.ne']
                    · intro j _ hjr
                      rcases eq_or_ne i j with rfl | hcj
                      · simp
                      · simp only [ne_eq, hcj, not_false_eq_true, ↓reduceIte]
                        dsimp only [coeff, Zp, w]
                        simp [simplexSliceVertex_apply_of_ne a hjr.symm,
                          simplexSliceVertex_apply_of_ne a hrc]
                    · intro hr_not; exact absurd hrP hr_not
                  · simp only [hir, hic, ↓reduceIte]
                    refine Finset.sum_eq_zero fun j _ ↦ ?_
                    rcases eq_or_ne i j with rfl | hij
                    · simp
                    · simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte]
                      dsimp only [coeff, Zp, w]
                      simp [simplexSliceVertex_apply_of_ne a hir.symm,
                        simplexSliceVertex_apply_of_ne a hic.symm]
              simp_rw [hinner]
              rw [← Finset.sum_erase_add P _ hrP, Finset.sum_eq_single c]
              · simp [hrc.symm, X.toMatrix_apply_comm c r]; ring
              · intro i hi hic
                have hir : i ≠ r := Finset.ne_of_mem_erase hi
                simp [hir, hic]
              · intro hc_not; exact absurd (Finset.mem_erase.mpr ⟨hrc.symm, hcP⟩) hc_not
            rw [h1, h2, zero_add]
        · have hac0 : a c = 0 := le_antisymm (le_of_not_gt hac) (ha0 c)
          rw [hX_zero_of_a0_right r c hac0]
          have h1 : (∑ k ∈ P, (coeff (Sum.inl k) • (W k)).toMatrix r c) = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              have hk_pos : 0 < a k := (Finset.mem_filter.mp hk).2
              have hck : c ≠ k := fun h ↦ by subst h; linarith
              simp [W, w, toMatrix_symmOuter_apply, simplexSliceVertex_apply_of_ne a hck]
          have h2 : (∑ p ∈ offP, (coeff (Sum.inr p) • (Zp p)).toMatrix r c) = 0 :=
            Finset.sum_eq_zero fun p hp ↦ by
              have hpP := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
              have hp1_pos : 0 < a p.1 := (Finset.mem_filter.mp hpP.1).2
              have hp2_pos : 0 < a p.2 := (Finset.mem_filter.mp hpP.2).2
              have hcp1 : c ≠ p.1 := fun h ↦ by subst h; linarith
              have hcp2 : c ≠ p.2 := fun h ↦ by subst h; linarith
              simp [Zp, w, toMatrix_symmCross_apply, simplexSliceVertex_apply_of_ne a hcp1,
                simplexSliceVertex_apply_of_ne a hcp2]
          rw [h1, h2, add_zero]
      · have har0 : a r = 0 := le_antisymm (le_of_not_gt har) (ha0 r)
        rw [hX_zero_of_a0 r c har0]
        have h1 : (∑ k ∈ P, (coeff (Sum.inl k) • (W k)).toMatrix r c) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hk_pos : 0 < a k := (Finset.mem_filter.mp hk).2
            have hrk : r ≠ k := fun h ↦ by subst h; linarith
            simp [W, w, toMatrix_symmOuter_apply, simplexSliceVertex_apply_of_ne a hrk]
        have h2 : (∑ p ∈ offP, (coeff (Sum.inr p) • (Zp p)).toMatrix r c) = 0 :=
          Finset.sum_eq_zero fun p hp ↦ by
            have hpP := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
            have hp1_pos : 0 < a p.1 := (Finset.mem_filter.mp hpP.1).2
            have hp2_pos : 0 < a p.2 := (Finset.mem_filter.mp hpP.2).2
            have hrp1 : r ≠ p.1 := fun h ↦ by subst h; linarith
            have hrp2 : r ≠ p.2 := fun h ↦ by subst h; linarith
            simp [Zp, w, toMatrix_symmCross_apply, simplexSliceVertex_apply_of_ne a hrp1,
              simplexSliceVertex_apply_of_ne a hrp2]
        rw [h1, h2, add_zero]
    have hx_comb : ∑ s ∈ S, coeff s • (pt s).1 = x := by
      have hmul_a : (∑ s ∈ S, coeff s • (pt s).2).toMatrix *ᵥ a = x := by
        rw [hX_comb]; exact hXa_eq
      rw [← hmul_a, map_sum, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [map_smul, Matrix.smul_mulVec]
      congr 1
      exact (mem_rltSimplexSliceFeasible_iff.mp (hpt_mem s hs)).1.symm
    have hz_comb : (x, X) = ∑ s ∈ S, coeff s • pt s :=
      Prod.ext (by simpa [Prod.fst_sum] using hx_comb.symm)
        (by simpa [Prod.snd_sum] using hX_comb.symm)
    obtain ⟨s, hs, _, hz_eq⟩ := eq_of_mem_extremePoints_of_sum_smul_eq
      (convex_rltFeasible _ _ _ _) hz_ext hcoeff_nn hpt_mem hcoeff_sum hz_comb
    rcases s with k | p
    · have hk : k ∈ P := by simpa [S] using hs
      have hk_pos : 0 < a k := (Finset.mem_filter.mp hk).2
      left
      refine ⟨w k, ?_, hz_eq⟩
      rw [extremePoints_simplexSliceFeasible ha0 hane]; exact ⟨k, hk_pos, rfl⟩
    · have hp : p ∈ offP := by simpa [S] using hs
      have hpP := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have hp1_pos : 0 < a p.1 := (Finset.mem_filter.mp hpP.1).2
      have hp2_pos : 0 < a p.2 := (Finset.mem_filter.mp hpP.2).2
      right
      refine ⟨w p.1, ?_, w p.2, ?_, ?_, hz_eq⟩
      · rw [extremePoints_simplexSliceFeasible ha0 hane]; exact ⟨p.1, hp1_pos, rfl⟩
      · rw [extremePoints_simplexSliceFeasible ha0 hane]; exact ⟨p.2, hp2_pos, rfl⟩
      · intro heq
        have h1 : w p.1 p.1 = w p.2 p.1 := congrFun heq p.1
        dsimp only [w] at h1
        rw [simplexSliceVertex_apply_self hp1_pos.ne',
          simplexSliceVertex_apply_of_ne a hp_ne] at h1
        exact one_div_ne_zero hp1_pos.ne' h1
  · rintro (⟨v, hv, rfl⟩ | ⟨v₁, hv₁, v₂, hv₂, _, rfl⟩)
    · exact (symmOuter_mem_extremePoints_rltFeasible_iff hv.1).mpr hv
    · exact symmCross_mem_extremePoints_rltFeasible hv₁ hv₂

/-- Closed-form RLT lower bound on a simplex slice when $\ell_R^*$ is finite
(Corollary 3.2): $\ell_R^*$ equals the minimum of $q(v)$ over $v \in V$ and
$\frac{1}{2}((v^1)^\top Q v^2 + c^\top(v^1 + v^2))$ over distinct pairs $v^1 \neq v^2$ in $V$. -/
theorem rltOptVal_simplexSlice_eq {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix.SymmFrobenius n) (c : n → ℝ) {a : n → ℝ} (ha0 : 0 ≤ a) (hane : a ≠ 0)
    (hfin : rltOptVal Q c (simplexSliceG n) (simplexSliceRhs n)
      (simplexSliceH a) simplexSliceRhsH ≠ ⊤ ∧
      rltOptVal Q c (simplexSliceG n) (simplexSliceRhs n)
        (simplexSliceH a) simplexSliceRhsH ≠ ⊥) :
    let V := Set.extremePoints ℝ
      (qpFeasible (simplexSliceG n) (simplexSliceRhs n) (simplexSliceH a) simplexSliceRhsH)
    rltOptVal Q c (simplexSliceG n) (simplexSliceRhs n) (simplexSliceH a) simplexSliceRhsH =
      sInf ((fun v ↦ (qpObj Q c v : EReal)) '' V) ⊓
        sInf ((fun p : (n → ℝ) × (n → ℝ) ↦
          (((1 / 2 : ℝ) * (p.1 ⬝ᵥ (Q.toMatrix *ᵥ p.2) + c ⬝ᵥ (p.1 + p.2)) : ℝ) : EReal)) ''
            {p | p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 ≠ p.2}) := by
  intro V
  let G := simplexSliceG n
  let g := simplexSliceRhs n
  let H := simplexSliceH a
  let h := simplexSliceRhsH
  let rhs : EReal :=
    sInf ((fun v ↦ (qpObj Q c v : EReal)) '' V) ⊓
      sInf ((fun p : (n → ℝ) × (n → ℝ) ↦
        (((1 / 2 : ℝ) * (p.1 ⬝ᵥ (Q.toMatrix *ᵥ p.2) + c ⬝ᵥ (p.1 + p.2)) : ℝ) : EReal)) ''
          {p | p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 ≠ p.2})
  have hopt_le_rhs : rltOptVal Q c G g H h ≤ rhs := by
    refine le_inf (le_sInf ?_) (le_sInf ?_)
    · rintro _ ⟨v, hv, rfl⟩
      dsimp only
      rw [← rltObj_symmOuter Q c v]
      exact rltOptVal_le_of_mem (symmOuter_mem_rltFeasible hv.1)
    · rintro _ ⟨p, ⟨hv₁, hv₂, _⟩, rfl⟩
      dsimp only
      rw [← rltObj_symmCross Q c p.1 p.2]
      exact rltOptVal_le_of_mem (symmCross_mem_rltFeasible hv₁.1 hv₂.1)
  refine le_antisymm hopt_le_rhs ?_
  obtain ⟨hne_rlt, hbdd⟩ := (rltOptVal_ne_top_and_ne_bot_iff Q c G g H h).mp hfin
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hane
  have hj₀_pos : 0 < a j₀ := lt_of_le_of_ne (ha0 j₀) hj₀.symm
  have hv₀_mem : simplexSliceVertex a j₀ ∈ V := by
    change simplexSliceVertex a j₀ ∈ Set.extremePoints ℝ (qpFeasible G g H h)
    rw [extremePoints_simplexSliceFeasible ha0 hane]
    exact ⟨j₀, hj₀_pos, rfl⟩
  have hne_ext : (Set.extremePoints ℝ (rltFeasible G g H h)).Nonempty :=
    ⟨(simplexSliceVertex a j₀, symmOuter (simplexSliceVertex a j₀)),
      (symmOuter_mem_extremePoints_rltFeasible_iff hv₀_mem.1).mpr hv₀_mem⟩
  obtain ⟨s, F_fam, reps, _, _, hmin, _, hreps, hdecomp⟩ :=
    exists_minimalFace_reps_rltFeasible_decomp hne_rlt
  have hreps_ext : ∀ i : Fin s, reps i ∈ Set.extremePoints ℝ (rltFeasible G g H h) := by
    intro i
    obtain ⟨e, he, hFi⟩ := isMinimalFace_rltFeasible_eq_singleton hne_ext (hmin i)
    have hrep_eq : reps i = e := Set.mem_singleton_iff.mp (hFi ▸ hreps i)
    rwa [hrep_eq]
  have hrec_nonneg : ∀ w ∈ rltRecession G g H h, 0 ≤ rltObj Q c w := by
    intro w hw
    by_contra hlt
    push Not at hlt
    obtain ⟨L, hL⟩ := hbdd
    obtain ⟨z₀, hz₀⟩ := hne_rlt
    let t : ℝ := max 0 ((L - rltObj Q c z₀ - 1) / rltObj Q c w)
    have ht0 : 0 ≤ t := le_max_left 0 _
    have ht_ge : (L - rltObj Q c z₀ - 1) / rltObj Q c w ≤ t := le_max_right 0 _
    have hz_mem : z₀ + t • w ∈ rltFeasible G g H h := add_smul_mem_rltFeasible hz₀ hw ht0
    have hobj_ge : L ≤ rltObj Q c (z₀ + t • w) := hL ⟨z₀ + t • w, hz_mem, rfl⟩
    rw [rltObj_add, rltObj_smul] at hobj_ge
    have hmul : t * rltObj Q c w ≤ L - rltObj Q c z₀ - 1 :=
      (div_le_iff_of_neg hlt).mp ht_ge
    linarith
  have hrhs_ne_bot : rhs ≠ ⊥ := by
    intro hbot
    rw [hbot] at hopt_le_rhs
    exact hfin.2 (le_bot_iff.mp hopt_le_rhs)
  have hreal_bound : ∀ z ∈ rltFeasible G g H h, rhs.toReal ≤ rltObj Q c z := by
    intro z hz
    rw [hdecomp] at hz
    obtain ⟨u, hu, w, hw, rfl⟩ := hz
    have hw_nn : 0 ≤ rltObj Q c w := hrec_nonneg w hw
    obtain ⟨ι, _, lam, z_pt, hlam0, hlam1, hz_mem, rfl⟩ :=
      mem_convexHull_iff_exists_fintype.mp hu
    have hterm : ∀ i : ι, lam i * rhs.toReal ≤ lam i * rltObj Q c (z_pt i) := by
      intro i
      refine mul_le_mul_of_nonneg_left ?_ (hlam0 i)
      obtain ⟨k, hk_eq⟩ := hz_mem i
      rw [← hk_eq]
      have hcases := (mem_extremePoints_rltSimplexSliceFeasible_iff ha0 hane (reps k)).mp
        (hreps_ext k)
      have hle : rhs ≤ (rltObj Q c (reps k) : EReal) := by
        rcases hcases with ⟨v, hv, hrep⟩ | ⟨v₁, hv₁, v₂, hv₂, hvne, hrep⟩
        · rw [hrep, rltObj_symmOuter]
          exact inf_le_of_left_le (sInf_le ⟨v, hv, rfl⟩)
        · rw [hrep, rltObj_symmCross]
          exact inf_le_of_right_le (sInf_le ⟨(v₁, v₂), ⟨hv₁, hv₂, hvne⟩, rfl⟩)
      exact EReal.toReal_le_toReal hle hrhs_ne_bot (EReal.coe_ne_top _)
    have hsum_le : ∑ i : ι, lam i * rhs.toReal ≤
        ∑ i : ι, rltObjLinearMap Q c (lam i • z_pt i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      exact hterm i
    rw [← Finset.sum_mul, hlam1, one_mul, ← map_sum (rltObjLinearMap Q c)] at hsum_le
    rw [rltObj_add]
    exact le_trans hsum_le (le_add_of_nonneg_right hw_nn)
  have hcoe_le : (rhs.toReal : EReal) ≤ rltOptVal Q c G g H h :=
    le_rltOptVal_iff.mpr hreal_bound
  have hrhs_le_v₀ : rhs ≤ (qpObj Q c (simplexSliceVertex a j₀) : EReal) :=
    inf_le_of_left_le (sInf_le ⟨simplexSliceVertex a j₀, hv₀_mem, rfl⟩)
  have hrhs_ne_top : rhs ≠ ⊤ :=
    (lt_of_le_of_lt hrhs_le_v₀ (EReal.coe_lt_top _)).ne
  rwa [EReal.coe_toReal hrhs_ne_top hrhs_ne_bot] at hcoe_le

/-- Complete characterization of extreme points of the RLT relaxation of a standard quadratic
program over the unit simplex $\{x \ge 0 : e^\top x = 1\}$ (Corollary 3.3). -/
theorem mem_extremePoints_rltStandardQPFeasible_iff {n : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n]
    (z : (n → ℝ) × Matrix.SymmFrobenius n) :
    z ∈ Set.extremePoints ℝ
      (rltFeasible (simplexSliceG n) (simplexSliceRhs n)
        (simplexSliceH (fun _ : n ↦ (1 : ℝ))) simplexSliceRhsH) ↔
      (∃ j : n, z = (Pi.single j 1, symmOuter (Pi.single j 1))) ∨
      (∃ i j : n, i ≠ j ∧
        z = ((1 / 2 : ℝ) • (Pi.single i 1 + Pi.single j 1),
          symmCross (Pi.single i 1) (Pi.single j 1))) := by
  let a : n → ℝ := fun _ ↦ 1
  have ha0 : 0 ≤ a := fun _ ↦ zero_le_one
  have hane : a ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    intro h0
    have := congrFun h0 i₀
    norm_num [a] at this
  have hV : Set.extremePoints ℝ
      (qpFeasible (simplexSliceG n) (simplexSliceRhs n) (simplexSliceH a) simplexSliceRhsH) =
      Set.range (fun j : n ↦ (Pi.single j 1 : n → ℝ)) := by
    rw [extremePoints_simplexSliceFeasible ha0 hane]
    ext v
    simp [simplexSliceVertex, a]
  rw [mem_extremePoints_rltSimplexSliceFeasible_iff ha0 hane, hV]
  constructor
  · rintro (⟨_, ⟨j, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hne, rfl⟩)
    · exact Or.inl ⟨j, rfl⟩
    · refine Or.inr ⟨i, j, fun hij ↦ hne (hij ▸ rfl), rfl⟩
  · rintro (⟨j, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · exact Or.inl ⟨Pi.single j 1, ⟨j, rfl⟩, rfl⟩
    · refine Or.inr ⟨Pi.single i 1, ⟨i, rfl⟩, Pi.single j 1, ⟨j, rfl⟩, fun heq ↦ ?_, rfl⟩
      have h1 := congrFun heq i
      simp [Pi.single_eq_of_ne hij] at h1

/-- Closed-form RLT lower bound for a standard quadratic program over the unit simplex
$\{x \ge 0 : e^\top x = 1\}$ (Corollary 3.3). -/
theorem rltOptVal_standardQP_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (Q : Matrix.SymmFrobenius n) (c : n → ℝ) :
    rltOptVal Q c (simplexSliceG n) (simplexSliceRhs n)
      (simplexSliceH (fun _ : n ↦ (1 : ℝ))) simplexSliceRhsH =
      sInf ((fun k : n ↦ (((1 / 2 : ℝ) * Q.toMatrix k k + c k : ℝ) : EReal)) '' Set.univ) ⊓
        sInf ((fun p : n × n ↦
          (((1 / 2 : ℝ) * (Q.toMatrix p.1 p.2 + c p.1 + c p.2) : ℝ) : EReal)) ''
            {p : n × n | p.1 ≠ p.2}) := by
  let a : n → ℝ := fun _ ↦ 1
  let G := simplexSliceG n
  let g := simplexSliceRhs n
  let H := simplexSliceH a
  let h := simplexSliceRhsH
  have ha0 : 0 ≤ a := fun _ ↦ zero_le_one
  have hane : a ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    intro h0
    have := congrFun h0 i₀
    norm_num [a] at this
  have hF_ne : (qpFeasible G g H h).Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    refine ⟨Pi.single i₀ 1, (mem_simplexSliceFeasible_iff).mpr ⟨?_, fun j ↦ ?_⟩⟩
    · simp [a, dotProduct]
    · rcases eq_or_ne j i₀ with rfl | hji
      · simp
      · simp [Pi.single_eq_of_ne hji]
  have hF_bdd : Bornology.IsBounded (qpFeasible G g H h) := by
    rw [isBounded_qpFeasible_iff_qpRecession_eq_singleton_zero hF_ne]
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (zero_mem_qpRecession G H))
    intro d hd
    rw [mem_qpRecession_iff, simplexSliceG_transpose_mulVec] at hd
    have hd_nn : 0 ≤ d := neg_nonpos.mp hd.1
    have hd_sum : ∑ i : n, d i = 0 := by
      have h0 := congrFun hd.2 ()
      simpa [H, a, dotProduct] using h0
    ext i
    rw [Pi.zero_apply]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hd_nn j).mp hd_sum i (Finset.mem_univ i)
  have hrlt_nb := (nonempty_and_isBounded_qpFeasible_iff_rltFeasible G g H h).mp ⟨hF_ne, hF_bdd⟩
  have hrlt_comp : IsCompact (rltFeasible G g H h) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_rltFeasible G g H h) hrlt_nb.2
  have hbdd_below : BddBelow (rltObj Q c '' rltFeasible G g H h) :=
    (hrlt_comp.image (continuous_rltObj Q c)).bddBelow
  have hfin : rltOptVal Q c G g H h ≠ ⊤ ∧ rltOptVal Q c G g H h ≠ ⊥ :=
    (rltOptVal_ne_top_and_ne_bot_iff Q c G g H h).mpr ⟨hrlt_nb.1, hbdd_below⟩
  rw [rltOptVal_simplexSlice_eq Q c ha0 hane hfin]
  have hV : Set.extremePoints ℝ (qpFeasible G g H h) =
      Set.range (fun j : n ↦ (Pi.single j 1 : n → ℝ)) := by
    rw [extremePoints_simplexSliceFeasible ha0 hane]
    ext v; simp [simplexSliceVertex, a]
  rw [hV]
  congr 1
  · congr 1
    ext r
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Set.mem_univ, true_and]
    refine exists_congr fun k ↦ ?_
    have hobj : qpObj Q c (Pi.single k 1) = (1 / 2 : ℝ) * Q.toMatrix k k + c k := by
      simp [qpObj_def, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hobj]
  · congr 1
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Prod.exists]
    constructor
    · rintro ⟨v₁, v₂, ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hvne⟩, rfl⟩
      have hij : i ≠ j := fun h ↦ hvne (h ▸ rfl)
      have hobj : (1 / 2 : ℝ) * ((Pi.single i (1 : ℝ)) ⬝ᵥ (Q.toMatrix *ᵥ Pi.single j 1) +
          c ⬝ᵥ (Pi.single i 1 + Pi.single j 1)) =
          (1 / 2 : ℝ) * (Q.toMatrix i j + c i + c j) := by
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero,
          Pi.add_apply, mul_add, Finset.sum_add_distrib, add_assoc]
      exact ⟨i, j, hij, by rw [hobj]⟩
    · rintro ⟨i, j, hij, rfl⟩
      refine ⟨Pi.single i 1, Pi.single j 1, ⟨⟨i, rfl⟩, ⟨j, rfl⟩, fun heq ↦ ?_⟩, ?_⟩
      · have h1 := congrFun heq i
        simp [Pi.single_eq_of_ne hij] at h1
      · have hobj : (1 / 2 : ℝ) * ((Pi.single i (1 : ℝ)) ⬝ᵥ (Q.toMatrix *ᵥ Pi.single j 1) +
            c ⬝ᵥ (Pi.single i 1 + Pi.single j 1)) =
            (1 / 2 : ℝ) * (Q.toMatrix i j + c i + c j) := by
          simp only [Matrix.mulVec, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero,
            Pi.add_apply, mul_add, Finset.sum_add_distrib, add_assoc]
        rw [hobj]

end SimplexSliceResults

end Papers.arxiv_2303_15073
