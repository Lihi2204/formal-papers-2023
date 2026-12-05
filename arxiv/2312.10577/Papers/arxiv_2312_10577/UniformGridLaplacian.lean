module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijie Kong, Hongfei Fu, "A fast fractional
   block-centered finite difference method for two-sided space-fractional diffusion equations on
   general nonuniform grids", arXiv:2312.10577, https://arxiv.org/abs/2312.10577. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2312_10577.SolverAndErrata

import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Papers.arxiv_2312_10577.UniformAnalyticBounds

/-!
# Uniform-Grid Stiffness Blocks, Graph-Laplacian Identity, and Row-Sum Bounds

Establishes the uniform-grid stiffness-block API, reflection symmetry between left and right
blocks, Toeplitz entry reduction, graph-Laplacian quadratic-form identity, symmetric-part row-sum
bounds, and upper-triangle vanishing needed for general-$M$ Remark 3 positive definiteness in
`Papers.arxiv_2312_10577`:

* `Papers.arxiv_2312_10577.uniformBL`, `Papers.arxiv_2312_10577.uniformBR`,
  `Papers.arxiv_2312_10577.uniformStiffness_eq`: left and right constant-diffusivity blocks and
  factorization of `directStiffnessMatrix`.
* `Papers.arxiv_2312_10577.uniformBL_apply`, `Papers.arxiv_2312_10577.uniformBR_eq_rev_BL`,
  `Papers.arxiv_2312_10577.uniformDiffBlockL_eq_weightQ`: entrywise formulas and Toeplitz weight
  reduction.
* `Papers.arxiv_2312_10577.dotProduct_eq_graphLaplacian`,
  `Papers.arxiv_2312_10577.uniformSL_rowSum_le`,
  `Papers.arxiv_2312_10577.uniformBL_upper_eq_zero`: graph-Laplacian quadratic identity,
  symmetric-part row-sum bounds, and vanishing far upper-diagonal entries.

## Source correspondence

* Structural uniform-grid identities for Section 2, Remark 3 in
  `Fast_BCFD.Revision.tex`.

## Formalization Notes

* Uses the corrected sign from Remark 2 `\eqref{coeff-b}` (`UniformToeplitz.lean`).
-/

public section

noncomputable section

open Matrix

namespace Papers.arxiv_2312_10577

private lemma remark3Model_alpha (a b : ℝ) (hab : a < b) {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (remark3Model a b hab hα1 hα2 hγ0 hγ1).α = α := by
  rw [remark3Model_def]

private lemma remark3Model_gamma (a b : ℝ) (hab : a < b) {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (remark3Model a b hab hα1 hα2 hγ0 hγ1).γ = γ := by
  rw [remark3Model_def]

private lemma remark3Model_K_L (a b : ℝ) (hab : a < b) {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (x t : ℝ) :
    (remark3Model a b hab hα1 hα2 hγ0 hγ1).K_L x t = 1 := by
  rw [remark3Model_def]

private lemma remark3Model_K_R (a b : ℝ) (hab : a < b) {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (x t : ℝ) :
    (remark3Model a b hab hα1 hα2 hγ0 hγ1).K_R x t = 1 := by
  rw [remark3Model_def]

/-- Left-sided uniform-grid stiffness block $\bm{B}^L = \bm{D}^{L,n} \bm{A}^L$ for constant
diffusivity $K^L \equiv 1$. -/
def uniformBL (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    Matrix (Fin M) (Fin M) ℝ :=
  let G := NonuniformGrid.uniform a b hab M hM
  let h := (b - a) / (M : ℝ)
  let P := remark3Model a b hab hα1 hα2 hγ0 hγ1
  uniformDiagDiffL P G h 0 * uniformDiffBlockL G α

/-- Definitional unfolding of `uniformBL`. -/
lemma uniformBL_def (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    uniformBL a b hab hM hα1 hα2 hγ0 hγ1 =
      let G := NonuniformGrid.uniform a b hab M hM
      let h := (b - a) / (M : ℝ)
      let P := remark3Model a b hab hα1 hα2 hγ0 hγ1
      uniformDiagDiffL P G h 0 * uniformDiffBlockL G α := by
  unfold uniformBL
  rfl

/-- Right-sided uniform-grid stiffness block $\bm{B}^R = \bm{D}^{R,n} \bm{A}^R$ for constant
diffusivity $K^R \equiv 1$. -/
def uniformBR (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    Matrix (Fin M) (Fin M) ℝ :=
  let G := NonuniformGrid.uniform a b hab M hM
  let h := (b - a) / (M : ℝ)
  let P := remark3Model a b hab hα1 hα2 hγ0 hγ1
  uniformDiagDiffR P G h 0 * uniformDiffBlockR G α

/-- Definitional unfolding of `uniformBR`. -/
lemma uniformBR_def (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    uniformBR a b hab hM hα1 hα2 hγ0 hγ1 =
      let G := NonuniformGrid.uniform a b hab M hM
      let h := (b - a) / (M : ℝ)
      let P := remark3Model a b hab hα1 hα2 hγ0 hγ1
      uniformDiagDiffR P G h 0 * uniformDiffBlockR G α := by
  unfold uniformBR
  rfl

/-- Convex combination decomposition $\bm{A}^n = \gamma \bm{B}^L + (1 - \gamma) \bm{B}^R$ for
`remark3Model` on uniform meshes. -/
lemma uniformStiffness_eq (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    directStiffnessMatrix (remark3Model a b hab hα1 hα2 hγ0 hγ1)
        (NonuniformGrid.uniform a b hab M hM) 0 =
      γ • uniformBL a b hab hM hα1 hα2 hγ0 hγ1 +
        (1 - γ) • uniformBR a b hab hM hα1 hα2 hγ0 hγ1 := by
  have h := directStiffnessMatrix_uniform_eq (remark3Model a b hab hα1 hα2 hγ0 hγ1) hab hM 0
  rw [remark3Model_gamma, remark3Model_alpha] at h
  rw [uniformBL_def, uniformBR_def]
  exact h

/-- Explicit uniform-grid formula for the staggered node $x_k$. -/
lemma staggeredNode_uniform_eq (a b : ℝ) (hab : a < b) (M : ℕ) (hM : 2 ≤ M) (k : Fin M) :
    (NonuniformGrid.uniform a b hab M hM).staggeredNode k =
      a + ((k.1 : ℝ) + 1 / 2) * ((b - a) / (M : ℝ)) := by
  rw [NonuniformGrid.staggeredNode_apply, NonuniformGrid.uniform_xHalf,
    NonuniformGrid.uniform_xHalf]
  simp only [Fin.val_succ, Fin.val_castSucc]
  push_cast
  ring

/-- Entry formula for `uniformDiffBlockL` in terms of `qL`. -/
lemma uniformDiffBlockL_eq {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (k j : Fin M) :
    uniformDiffBlockL G α k j =
      if _ : 0 < k.1 then qL G α k j - qL G α ⟨k.1 - 1, by omega⟩ j else 0 := by
  rw [uniformDiffBlockL_apply, directDiffMatNegL_apply]

/-- Toeplitz weight formula for `uniformDiffBlockL` on indices `r, c ≥ 2`. -/
lemma uniformDiffBlockL_eq_weightQ (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {α : ℝ}
    (hα : α < 3) (r c : Fin M) (hr : 2 ≤ r.1) (hc : 2 ≤ c.1) :
    let G := NonuniformGrid.uniform a b hab M hM
    let h := (b - a) / (M : ℝ)
    uniformDiffBlockL G α r c =
      if c.1 ≤ r.1 then uniformWeightQ h α (r.1 - c.1) else 0 := by
  intro G h
  have hT := uniformDiffBlockL_submatrix_isToeplitz hab hM hα
  have heq : uniformDiffBlockL G α r c =
      uniformDiffBlockSubL G α ⟨r.1 - 2, by omega⟩ ⟨c.1 - 2, by omega⟩ := by
    rw [uniformDiffBlockSubL_apply]
    have h1 : (⟨r.1 - 2 + 2, by omega⟩ : Fin M) = r := Fin.ext (by simp; omega)
    have h2 : (⟨c.1 - 2 + 2, by omega⟩ : Fin M) = c := Fin.ext (by simp; omega)
    rw [h1, h2]
  rw [heq, hT, Matrix.toeplitz_apply]
  dsimp only [G, h]
  split_ifs with h0 h1 h2
  · congr 1; omega
  · omega
  · omega
  · rfl

/-- Entrywise finite-difference formula for `uniformBL`. -/
lemma uniformBL_apply (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (i j : Fin M) :
    let G := NonuniformGrid.uniform a b hab M hM
    let h := (b - a) / (M : ℝ)
    uniformBL a b hab hM hα1 hα2 hγ0 hγ1 i j =
      ((if hi : i.1 + 1 < M then uniformDiffBlockL G α ⟨i.1 + 1, hi⟩ j else 0) -
        uniformDiffBlockL G α i j) / h ^ 2 := by
  intro G h
  have hdef : uniformBL a b hab hM hα1 hα2 hγ0 hγ1 =
      uniformDiagDiffL (remark3Model a b hab hα1 hα2 hγ0 hγ1) G h 0 *
        uniformDiffBlockL G α := uniformBL_def a b hab hM hα1 hα2 hγ0 hγ1
  rw [hdef, Matrix.mul_apply]
  have h1 : ∀ k : Fin M,
      uniformDiagDiffL (remark3Model a b hab hα1 hα2 hγ0 hγ1) G h 0 i k *
        uniformDiffBlockL G α k j =
      (if _ : 0 < i.1 ∧ i.1 = k.1 then -uniformDiffBlockL G α k j / h ^ 2 else 0) +
      (if _ : i.1 + 1 < M ∧ i.1 + 1 = k.1 then uniformDiffBlockL G α k j / h ^ 2 else 0) := by
    intro k
    have hD : uniformDiagDiffL (remark3Model a b hab hα1 hα2 hγ0 hγ1) G h 0 i k =
        (if _ : 0 < i.1 ∧ i.1 = k.1 then -1 / h ^ 2 else 0) +
        (if _ : i.1 + 1 < M ∧ i.1 + 1 = k.1 then 1 / h ^ 2 else 0) := by
      simp only [uniformDiagDiffL_apply, remark3Model_K_L]
    rw [hD]
    split_ifs <;> ring
  simp_rw [h1, Finset.sum_add_distrib]
  have hdiag : (∑ k : Fin M,
      if _ : 0 < i.1 ∧ i.1 = k.1 then -uniformDiffBlockL G α k j / h ^ 2 else 0) =
      -uniformDiffBlockL G α i j / h ^ 2 := by
    by_cases hi0 : 0 < i.1
    · rw [Finset.sum_eq_single i]
      · simp [hi0]
      · intro k _ hki
        have : ¬ (0 < i.1 ∧ i.1 = k.1) := fun h ↦ hki (Fin.ext h.2.symm)
        simp [this]
      · intro hni; exact absurd (Finset.mem_univ i) hni
    · have hi0' : i.1 = 0 := by omega
      have h0 : uniformDiffBlockL G α i j = 0 := by
        rw [uniformDiffBlockL_eq]; simp [hi0']
      rw [h0, neg_zero, zero_div, Finset.sum_eq_zero]
      intro k _
      have : ¬ (0 < i.1 ∧ i.1 = k.1) := fun h ↦ hi0 h.1
      simp [this]
  have hsup : (∑ k : Fin M,
      if _ : i.1 + 1 < M ∧ i.1 + 1 = k.1 then uniformDiffBlockL G α k j / h ^ 2 else 0) =
      (if hi : i.1 + 1 < M then uniformDiffBlockL G α ⟨i.1 + 1, hi⟩ j else 0) / h ^ 2 := by
    by_cases hiM : i.1 + 1 < M
    · rw [Finset.sum_eq_single ⟨i.1 + 1, hiM⟩]
      · simp [hiM]
      · intro k _ hki
        have : ¬ (i.1 + 1 < M ∧ i.1 + 1 = k.1) := fun h ↦ hki (Fin.ext h.2.symm)
        simp [this]
      · intro hni; exact absurd (Finset.mem_univ _) hni
    · simp only [hiM, ↓reduceDIte, zero_div]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [false_and, ↓reduceDIte]
  rw [hdiag, hsup]
  ring

private lemma uniformBL_colSum_zero (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (j : Fin M) :
    ∑ i : Fin M, uniformBL a b hab hM hα1 hα2 hγ0 hγ1 i j = 0 := by
  let G := NonuniformGrid.uniform a b hab M hM
  simp_rw [uniformBL_apply a b hab hM hα1 hα2 hγ0 hγ1, ← Finset.sum_div, Finset.sum_sub_distrib]
  have hshift :
      (∑ i : Fin M, if hi : i.1 + 1 < M then uniformDiffBlockL G α ⟨i.1 + 1, hi⟩ j else 0) =
      ∑ i : Fin M, uniformDiffBlockL G α i j := by
    obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by omega⟩
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have h0 : uniformDiffBlockL G α 0 j = 0 := by
      rw [uniformDiffBlockL_eq]; simp
    have hlast : ¬ ((Fin.last K : Fin (K + 1)).1 + 1 < K + 1) := by simp
    have hcast : ∀ i : Fin K,
        (if hi : i.castSucc.1 + 1 < K + 1 then
          uniformDiffBlockL G α ⟨i.castSucc.1 + 1, hi⟩ j else 0) =
        uniformDiffBlockL G α i.succ j := fun i ↦ by
      simp [i.isLt]; rfl
    simp only [hcast, hlast, ↓reduceDIte, h0, zero_add, add_zero]
  dsimp only [G] at hshift
  rw [hshift, sub_self, zero_div]

/-- Reflection symmetry between right and left uniform stiffness blocks:
$B^R_{i, j} = B^L_{\mathrm{rev}(i), \mathrm{rev}(j)}$. -/
lemma uniformBR_eq_rev_BL (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (i j : Fin M) :
    uniformBR a b hab hM hα1 hα2 hγ0 hγ1 i j =
      uniformBL a b hab hM hα1 hα2 hγ0 hγ1 i.rev j.rev := by
  let G := NonuniformGrid.uniform a b hab M hM
  let h := (b - a) / (M : ℝ)
  let P := remark3Model a b hab hα1 hα2 hγ0 hγ1
  have hBR_eq : uniformBR a b hab hM hα1 hα2 hγ0 hγ1 =
      uniformDiagDiffR P G h 0 * uniformDiffBlockR G α := uniformBR_def a b hab hM hα1 hα2 hγ0 hγ1
  have hBL_eq : uniformBL a b hab hM hα1 hα2 hγ0 hγ1 =
      uniformDiagDiffL P G h 0 * uniformDiffBlockL G α := uniformBL_def a b hab hM hα1 hα2 hγ0 hγ1
  rw [hBR_eq, hBL_eq, Matrix.mul_apply, Matrix.mul_apply]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mk Fin.rev Fin.rev Fin.rev_rev Fin.rev_rev)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hD : uniformDiagDiffR P G h 0 i k = -uniformDiagDiffL P G h 0 i.rev k.rev := by
    simp only [uniformDiagDiffR_apply, uniformDiagDiffL_apply, P, remark3Model_K_R,
      remark3Model_K_L]
    have hrev1 : (0 < i.rev.1 ∧ i.rev.1 = k.rev.1) ↔ (i.1 + 1 < M ∧ i.1 = k.1) := by
      simp [Fin.val_rev]; omega
    have hrev2 :
        (i.rev.1 + 1 < M ∧ i.rev.1 + 1 = k.rev.1) ↔ (0 < i.1 ∧ k.1 + 1 = i.1) := by
      simp [Fin.val_rev]; omega
    simp only [hrev1, hrev2]
    split_ifs <;> ring
  have hA : uniformDiffBlockR G α k j = -uniformDiffBlockL G α k.rev j.rev := by
    rw [uniformDiffBlockR_apply, directDiffMatPosR_apply, uniformDiffBlockL_apply,
      directDiffMatNegL_apply]
    have hrev : 0 < k.rev.1 ↔ k.1 + 1 < M := by simp [Fin.val_rev]
    by_cases hk : k.1 + 1 < M <;> by_cases hrev' : 0 < k.rev.1
    · simp only [hk, hrev', ↓reduceDIte]
      rw [qR_uniform_symm hab hM α ⟨k.1 + 1, hk⟩ j, qR_uniform_symm hab hM α k j]
      have ha : (⟨M - 1 - (k.1 + 1), by omega⟩ : Fin M) = ⟨k.rev.1 - 1, by omega⟩ := by
        ext; simp [Fin.val_rev]; omega
      have hb : (⟨M - 1 - k.1, by omega⟩ : Fin M) = k.rev := by
        ext; simp [Fin.val_rev]; omega
      have hc : (⟨M - 1 - j.1, by omega⟩ : Fin M) = j.rev := by
        ext; simp [Fin.val_rev]; omega
      rw [ha, hb, hc]
      ring
    · exact absurd (hrev.mpr hk) hrev'
    · exact absurd (hrev.mp hrev') hk
    · simp only [hk, hrev', ↓reduceDIte, neg_zero]
  change uniformDiagDiffR P G h 0 i k * uniformDiffBlockR G α k j =
    uniformDiagDiffL P G h 0 i.rev k.rev * uniformDiffBlockL G α k.rev j.rev
  rw [hD, hA]
  ring

private lemma sum_sum_ite_lt_eq_half_sum {M : ℕ} (T : Fin M → Fin M → ℝ)
    (hdiag : ∀ i, T i i = 0) (hsym : ∀ i j, T j i = T i j) :
    (∑ i : Fin M, ∑ j : Fin M, if i.1 < j.1 then T i j else 0) =
      (1 / 2 : ℝ) * ∑ i : Fin M, ∑ j : Fin M, T i j := by
  have hsplit : ∀ i j : Fin M,
      T i j = (if i.1 < j.1 then T i j else 0) + (if j.1 < i.1 then T i j else 0) := by
    intro i j
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · simp [hlt, not_lt.mpr hlt.le]
    · have hij : i = j := Fin.ext heq
      subst hij
      simp [hdiag]
    · simp [hgt, not_lt.mpr hgt.le]
  have hsum : (∑ i : Fin M, ∑ j : Fin M, T i j) =
      (∑ i : Fin M, ∑ j : Fin M, if i.1 < j.1 then T i j else 0) +
        (∑ i : Fin M, ∑ j : Fin M, if j.1 < i.1 then T i j else 0) := by
    conv_lhs =>
      arg 2; ext i; arg 2; ext j
      rw [hsplit i j]
    simp_rw [Finset.sum_add_distrib]
  have hswap : (∑ i : Fin M, ∑ j : Fin M, if j.1 < i.1 then T i j else 0) =
      ∑ i : Fin M, ∑ j : Fin M, if i.1 < j.1 then T i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsym i j]
  linarith

/-- Graph-Laplacian identity for the quadratic form of any square matrix $B$:
$\bm{v}^\top \bm{B} \bm{v} = \sum_i \bigl(\sum_j S_{i, j}\bigr) v_i^2 -
\sum_{i < j} S_{i, j} (v_i - v_j)^2$, where $S_{i, j} = \frac{1}{2}(B_{i, j} + B_{j, i})$. -/
lemma dotProduct_eq_graphLaplacian {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ)
    (v : Fin M → ℝ) :
    let S := fun i j ↦ (B i j + B j i) / 2
    dotProduct v (B *ᵥ v) =
      ∑ i : Fin M, (∑ j : Fin M, S i j) * v i ^ 2 -
        ∑ i : Fin M, ∑ j : Fin M, if i.1 < j.1 then S i j * (v i - v j) ^ 2 else 0 := by
  intro S
  have hS_sym : ∀ i j, S j i = S i j := fun i j ↦ by dsimp [S]; ring
  have hT_diag : ∀ i, S i i * (v i - v i) ^ 2 = 0 := fun i ↦ by ring
  have hT_sym : ∀ i j, S j i * (v j - v i) ^ 2 = S i j * (v i - v j) ^ 2 := fun i j ↦ by
    rw [hS_sym]; ring
  rw [sum_sum_ite_lt_eq_half_sum (fun i j ↦ S i j * (v i - v j) ^ 2) hT_diag hT_sym]
  have hexpand : ∀ i j : Fin M,
      (1 / 2 : ℝ) * (S i j * (v i - v j) ^ 2) =
        (1 / 2) * S i j * v i ^ 2 + (1 / 2) * S i j * v j ^ 2 - S i j * v i * v j := by
    intro i j; ring
  simp_rw [Finset.mul_sum, hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hcancel : (∑ i : Fin M, ∑ j : Fin M, (1 / 2 : ℝ) * S i j * v j ^ 2) =
      ∑ i : Fin M, ∑ j : Fin M, (1 / 2 : ℝ) * S i j * v i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hS_sym]
  have hrow : (∑ i : Fin M, (∑ j : Fin M, S i j) * v i ^ 2) =
      ∑ i : Fin M, ∑ j : Fin M, S i j * v i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
  have hhalf : ∀ i j : Fin M, S i j * v i ^ 2 -
      ((1 / 2 : ℝ) * S i j * v i ^ 2 + (1 / 2 : ℝ) * S i j * v i ^ 2) = 0 := fun i j ↦ by ring
  have hdot : dotProduct v (B *ᵥ v) = ∑ i : Fin M, ∑ j : Fin M, S i j * v i * v j := by
    have h1 : dotProduct v (B *ᵥ v) = ∑ i : Fin M, ∑ j : Fin M, B i j * v i * v j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : (∑ i : Fin M, ∑ j : Fin M, B j i * v i * v j) =
        ∑ i : Fin M, ∑ j : Fin M, B i j * v i * v j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1]
    conv_rhs =>
      arg 2; ext i; arg 2; ext j
      rw [show S i j * v i * v j =
        (1 / 2 : ℝ) * (B i j * v i * v j) + (1 / 2 : ℝ) * (B j i * v i * v j) by
        dsimp [S]; ring]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, h2]
    ring
  rw [hcancel, hrow, hdot]
  have hcomb : (∑ i : Fin M, ∑ j : Fin M, S i j * v i ^ 2) -
      (∑ i : Fin M, ∑ j : Fin M, (1 / 2 : ℝ) * S i j * v i ^ 2 +
        ∑ i : Fin M, ∑ j : Fin M, (1 / 2 : ℝ) * S i j * v i ^ 2) = 0 := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, hhalf, Finset.sum_const_zero]
  linarith

private lemma uniformQL_rowSum_eq (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {α : ℝ}
    (hα2 : α < 2) (k : Fin M) :
    let G := NonuniformGrid.uniform a b hab M hM
    let h := (b - a) / (M : ℝ)
    ∑ j : Fin M, qL G α k j =
      (((k.1 : ℝ) + 1 / 2) * h) ^ (2 - α) / Real.Gamma (3 - α) := by
  intro G h
  have h1 : (∑ j : Fin M, qL G α k j) = directLeftFracApprox G α (fun _ ↦ 1) k := by
    rw [directLeftFracApprox_def]
    simp_rw [mul_one]
  rw [h1, ← riemannLiouvilleIntegral_piecewiseLinearInterp_eq G hα2 (fun _ ↦ 1) k]
  have hcongr : MeasureTheory.riemannLiouvilleIntegral (2 - α) G.a
      (G.piecewiseLinearInterp (fun _ ↦ 1)) (G.staggeredNode k) =
      MeasureTheory.riemannLiouvilleIntegral (2 - α) G.a (fun _ ↦ 1) (G.staggeredNode k) :=
    MeasureTheory.riemannLiouvilleIntegral_congr fun t _ ↦ G.piecewiseLinearInterp_const 1 t
  rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_const (by linarith)
    (G.staggeredNode_mem_Ioo k).1.le (1 : ℝ), smul_eq_mul, mul_one,
    show G.a = a from rfl, staggeredNode_uniform_eq a b hab M hM k,
    show a + ((k.1 : ℝ) + 1 / 2) * ((b - a) / (M : ℝ)) - a = ((k.1 : ℝ) + 1 / 2) * h by
      dsimp [h]; ring,
    show 2 - α + 1 = 3 - α by ring, div_eq_mul_inv, mul_comm]

/-- Row-sum upper bound for the symmetric part $\bm{S}^L = \frac{1}{2}(\bm{B}^L + (\bm{B}^L)^\top)$:
row $0$ has sum $\le \frac{1}{2} h^{-\alpha}$, while every row $i \ge 1$ has nonpositive sum. -/
lemma uniformSL_rowSum_le (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (i : Fin M) :
    let BL := uniformBL a b hab hM hα1 hα2 hγ0 hγ1
    let h := (b - a) / (M : ℝ)
    ∑ j : Fin M, (BL i j + BL j i) / 2 ≤ if i.1 = 0 then (1 / 2 : ℝ) * h ^ (-α) else 0 := by
  intro BL h
  have hcol : ∑ j : Fin M, BL j i = 0 := uniformBL_colSum_zero a b hab hM hα1 hα2 hγ0 hγ1 i
  have hS : ∑ j : Fin M, (BL i j + BL j i) / 2 = (1 / 2 : ℝ) * ∑ j : Fin M, BL i j := by
    simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, hcol, zero_div, add_zero]
    ring
  rw [hS]
  let G := NonuniformGrid.uniform a b hab M hM
  let x := 2 - α
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (by omega))
  have hh_ne : h ≠ 0 := hh_pos.ne'
  have hx0 : 0 < x := by dsimp [x]; linarith
  have hx1 : x < 1 := by dsimp [x]; linarith
  have hG1 : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hd_rowSum : ∀ k : Fin M,
      ∑ j : Fin M, uniformDiffBlockL G α k j =
        if 0 < k.1 then
          ((((k.1 : ℝ) + 1 / 2) * h) ^ x - (((k.1 : ℝ) - 1 / 2) * h) ^ x) / Real.Gamma (x + 1)
        else 0 := by
    intro k
    simp_rw [uniformDiffBlockL_eq]
    by_cases hk : 0 < k.1
    · simp only [hk, ↓reduceDIte, Finset.sum_sub_distrib]
      rw [uniformQL_rowSum_eq a b hab hM hα2 k,
        uniformQL_rowSum_eq a b hab hM hα2 ⟨k.1 - 1, by omega⟩]
      have hcast :
          ((⟨k.1 - 1, by omega⟩ : Fin M).1 : ℝ) + 1 / 2 = (k.1 : ℝ) - 1 / 2 := by
        dsimp only; rw [Nat.cast_sub (by omega : 1 ≤ k.1)]; push_cast; ring
      rw [hcast, show 3 - α = x + 1 by dsimp [x]; ring, ← sub_div]
      rfl
    · simp [hk]
  have hB_rowSum : ∑ j : Fin M, BL i j =
      ((if hi : i.1 + 1 < M then
          ∑ j : Fin M, uniformDiffBlockL G α ⟨i.1 + 1, hi⟩ j else 0) -
        ∑ j : Fin M, uniformDiffBlockL G α i j) / h ^ 2 := by
    simp_rw [BL, uniformBL_apply, ← Finset.sum_div, Finset.sum_sub_distrib]
    congr 2
    by_cases hi : i.1 + 1 < M
    · simp [hi]; rfl
    · simp [hi]
  rw [hB_rowSum]
  rcases eq_or_lt_of_le (Nat.zero_le i.1) with hi0 | hi_pos
  · obtain hi0' : i.1 = 0 := hi0.symm
    have hiM : i.1 + 1 < M := by omega
    simp only [hiM, ↓reduceDIte]
    rw [hd_rowSum, hd_rowSum]
    simp only [hi0', Nat.zero_add, zero_lt_one, ↓reduceIte, lt_self_iff_false, Nat.cast_one]
    have hdiff : ((1 + 1 / 2 : ℝ) * h) ^ x - ((1 - 1 / 2 : ℝ) * h) ^ x =
        (2 : ℝ) ^ (-x) * h ^ x * ((3 : ℝ) ^ x - 1) := by
      rw [show (1 + 1 / 2 : ℝ) * h = 3 * (2⁻¹ * h) by ring,
        show (1 - 1 / 2 : ℝ) * h = 2⁻¹ * h by ring,
        Real.mul_rpow (by norm_num) (by positivity),
        Real.mul_rpow (by norm_num) hh_pos.le,
        Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
      ring
    have hfac : h ^ x / h ^ 2 = h ^ (-α) := by
      rw [show x = 2 - α by rfl, ← Real.rpow_natCast h 2, ← Real.rpow_sub hh_pos]
      congr 1; ring
    have hgam := rpow_three_sub_two_le_gamma hx0 hx1
    have h2x_pos : 0 < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
    have hratio : (2 : ℝ) ^ (-x) * ((3 : ℝ) ^ x - 1) / Real.Gamma (x + 1) ≤ 1 := by
      rw [div_le_one hG1, Real.rpow_neg (by norm_num)]
      calc ((2 : ℝ) ^ x)⁻¹ * ((3 : ℝ) ^ x - 1)
          ≤ ((2 : ℝ) ^ x)⁻¹ * ((2 : ℝ) ^ x * Real.Gamma (x + 1)) := by gcongr
        _ = Real.Gamma (x + 1) := inv_mul_cancel_left₀ h2x_pos.ne' _
    rw [sub_zero, div_div, hdiff]
    have hrewrite : (2 : ℝ) ^ (-x) * h ^ x * ((3 : ℝ) ^ x - 1) / (Real.Gamma (x + 1) * h ^ 2) =
        ((2 : ℝ) ^ (-x) * ((3 : ℝ) ^ x - 1) / Real.Gamma (x + 1)) * h ^ (-α) := by
      rw [← hfac]; field_simp [hh_ne, hG1.ne']
    rw [hrewrite]
    nlinarith [Real.rpow_pos_of_pos hh_pos (-α)]
  · have hi0' : i.1 ≠ 0 := hi_pos.ne'
    simp only [hi0', ↓reduceIte]
    refine mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
    by_cases hiM : i.1 + 1 < M
    · simp only [hiM, ↓reduceDIte, hd_rowSum, hi_pos, show 0 < (⟨i.1 + 1, hiM⟩ : Fin M).1 by simp,
        ↓reduceIte, sub_nonpos]
      have hcast : ((⟨i.1 + 1, hiM⟩ : Fin M).1 : ℝ) = (i.1 : ℝ) + 1 := by simp
      rw [hcast, show ((i.1 : ℝ) + 1 + 1 / 2) = (i.1 : ℝ) + 3 / 2 by ring,
        show ((i.1 : ℝ) + 1 - 1 / 2) = (i.1 : ℝ) + 1 / 2 by ring]
      refine div_le_div_of_nonneg_right ?_ hG1.le
      set c : ℝ := (i.1 : ℝ) + 1 / 2
      have hc1 : (1 : ℝ) < c := by
        have : (1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hi_pos
        dsimp [c]; linarith
      have hc0 : 0 < c := by linarith
      have h_plus : ((c + 1) * h) ^ x = (c * h) ^ x * (1 + c⁻¹) ^ x := by
        rw [show (c + 1) * h = (c * h) * (1 + c⁻¹) by field_simp [hc0.ne'],
          Real.mul_rpow (by positivity) (by positivity)]
      have h_minus : ((c - 1) * h) ^ x = (c * h) ^ x * (1 + (-c⁻¹)) ^ x := by
        rw [show (c - 1) * h = (c * h) * (1 + (-c⁻¹)) by field_simp [hc0.ne']; ring,
          Real.mul_rpow (by positivity) (by nlinarith [inv_lt_one_of_one_lt₀ hc1])]
      have hb1 := rpow_one_add_le_one_add_mul_self (s := c⁻¹)
        (by linarith [inv_nonneg.mpr hc0.le]) hx0.le hx1.le
      have hb2 := rpow_one_add_le_one_add_mul_self (s := -c⁻¹)
        (by linarith [inv_lt_one_of_one_lt₀ hc1]) hx0.le hx1.le
      have hsum : (1 + c⁻¹) ^ x + (1 + (-c⁻¹)) ^ x ≤ 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsum
        (Real.rpow_nonneg (mul_nonneg hc0.le hh_pos.le) x)
      have hcm : (i.1 : ℝ) + 3 / 2 = c + 1 := by dsimp [c]; ring
      have hcm' : (i.1 : ℝ) - 1 / 2 = c - 1 := by dsimp [c]; ring
      rw [hcm, hcm', h_plus, h_minus]
      linarith
    · simp only [hiM, ↓reduceDIte, zero_sub, neg_nonpos, hd_rowSum, hi_pos, ↓reduceIte]
      refine div_nonneg (sub_nonneg.mpr ?_) hG1.le
      exact Real.rpow_le_rpow
        (mul_nonneg (by linarith [show (1 : ℝ) ≤ i.1 from by exact_mod_cast hi_pos]) hh_pos.le)
        (mul_le_mul_of_nonneg_right (by linarith) hh_pos.le) hx0.le

/-- Vanishing of upper-triangle entries $B^L_{i, j} = 0$ whenever $i + 2 \le j$. -/
lemma uniformBL_upper_eq_zero (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {i j : Fin M}
    (hij : i.1 + 2 ≤ j.1) :
    uniformBL a b hab hM hα1 hα2 hγ0 hγ1 i j = 0 := by
  let G := NonuniformGrid.uniform a b hab M hM
  rw [uniformBL_apply]
  have hd : ∀ k : Fin M, k.1 ≤ i.1 + 1 → uniformDiffBlockL G α k j = 0 := fun k hk ↦ by
    rw [uniformDiffBlockL_eq]
    split_ifs with hk0
    · rw [qL_eq_zero_of_lt G α k j (by simp; omega),
        qL_eq_zero_of_lt G α ⟨k.1 - 1, by omega⟩ j (by simp; omega), sub_self]
    · rfl
  rw [hd i (by omega)]
  split_ifs with hiM
  · rw [hd ⟨i.1 + 1, hiM⟩ (by simp), sub_self, zero_div]
  · simp

end Papers.arxiv_2312_10577
