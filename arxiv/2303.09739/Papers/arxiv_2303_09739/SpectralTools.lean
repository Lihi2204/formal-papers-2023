module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roberto C. Díaz and Ana I. Julio,
"New results about the Inverse Eigenvalue Problem of a Graph", arXiv:2303.09739,
https://arxiv.org/abs/2303.09739 (DOI: 10.1142/s0219498827502483).
Original work dedicated to the public domain under CC0 1.0 Universal
(https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
(see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_09739.Defs
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Preliminary Spectral Lemmas and Minimum Distinct Eigenvalues of $K_n - \{e\}$

This module proves the foundational matrix-spectral tools of Section 2 of `arXiv:2303.09739`:
* minimum number of distinct eigenvalues $q(K_n - \{e\})$ (`\label{prop1}`, Ahmadi et al.);
* Boley–Golub bordered diagonal matrix construction and its star-graph
  $\lambda,\mu$-IEP-G consequence;
* Šmigoc's rank-one block gluing lemma.

## Main declarations

* `Papers.arxiv_2303_09739.minDistinctEigenvalues_deleteSingleEdge`: $q(K_n - \{e\})$ equals $1$
  for $n = 2$, $3$ for $n = 3$, and $2$ for $n \ge 4$.
* `Papers.arxiv_2303_09739.borderedDiagMatrix`: the $(m + 1) \times (m + 1)$ symmetric matrix
  $\begin{bmatrix} \mathrm{diag}(\mu) & \mathbf{b} \\ \mathbf{b}^T & a \end{bmatrix}$.
* `Papers.arxiv_2303_09739.exists_borderedDiagMatrix_of_interlaces`: Boley–Golub bordered matrix
  realization for interlaced lists $\lambda_1 \ge \mu_1 \ge \dots \ge \mu_{n-1} \ge \lambda_n$ with
  distinct $\mu_i$.
* `Papers.arxiv_2303_09739.realizesLambdaMuIEP_starGraph_of_strictInterlaces`: solution of the
  $\lambda,\mu$-IEP-G on the star graph under strict interlacing.
* `Papers.arxiv_2303_09739.smigocBlockMatrix` and
  `Papers.arxiv_2303_09739.symmSpectrum_smigocBlockMatrix`: Šmigoc's eigenvalue gluing theorem.

## Source correspondence

* Proposition 2.1 (`\label{prop1}`, `main.tex:390-399`):
  `minDistinctEigenvalues_deleteSingleEdge`.
* Lemma 2.1 (`\label{L1}`, `main.tex:402-417`): `borderedDiagMatrix`,
  `charpoly_borderedDiagMatrix`, `exists_borderedDiagMatrix_of_interlaces`.
* Remark 2.1 (`\label{Rem1}`, `main.tex:419-421`):
  `realizesLambdaMuIEP_starGraph_of_strictInterlaces`.
* Lemma 2.2 (`\label{smi1}`, `main.tex:423-433`): `smigocBlockMatrix`,
  `charpoly_mul_smigocBlockMatrix`, `symmSpectrum_smigocBlockMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_09739

open Matrix Polynomial SimpleGraph

/-! ### Minimum distinct eigenvalues of $K_n - \{e\}$ -/

private lemma minDistinctEigenvalues_deleteEdge_ge_four {m : ℕ} (hm : 4 ≤ m) :
    ((⊤ : SimpleGraph (Fin m)).deleteEdges
      {s((⟨0, by omega⟩ : Fin m), ⟨1, by omega⟩)}).minDistinctEigenvalues = 2 := by
  set G : SimpleGraph (Fin m) :=
    (⊤ : SimpleGraph (Fin m)).deleteEdges {s((⟨0, by omega⟩ : Fin m), ⟨1, by omega⟩)}
  have hne_bot : G ≠ ⊥ := by
    intro hbot
    have hadj : G.Adj ⟨2, by omega⟩ ⟨3, by omega⟩ := by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      refine ⟨by simp [Fin.ext_iff], ?_⟩
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · simp [Fin.ext_iff] at h1
      · simp [Fin.ext_iff] at h1
    rw [hbot] at hadj
    exact hadj
  have hge2 : 2 ≤ G.minDistinctEigenvalues := by
    have hge1 : 1 ≤ G.minDistinctEigenvalues :=
      @SimpleGraph.one_le_minDistinctEigenvalues (Fin m) G _ ⟨⟨0, by omega⟩⟩
    have hne1 : G.minDistinctEigenvalues ≠ 1 := by
      intro h1
      exact hne_bot
        ((@SimpleGraph.minDistinctEigenvalues_eq_one_iff_eq_bot (Fin m) _ ⟨⟨0, by omega⟩⟩ G).mp h1)
    omega
  let d : ℝ := ((m - 3 : ℕ) : ℝ)
  have hd_pos : 1 ≤ d := by
    have h1 : 1 ≤ m - 3 := by omega
    dsimp [d]
    exact_mod_cast h1
  have hd_ne : d ≠ 0 := by linarith
  let rad : ℝ := 1 + 4 * d - (4 * d)⁻¹
  have hrad_pos : 0 < rad := by
    have hinv : (4 * d)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by linarith)]
      linarith
    dsimp [rad]
    linarith
  let a₂ : ℝ := Real.sqrt rad
  have ha₂_pos : 0 < a₂ := Real.sqrt_pos.mpr hrad_pos
  let uVec0 : Fin m → ℝ := fun i ↦
    if i.1 = 0 then 1 else if i.1 = 1 then 0 else if i.1 = 2 then 1 else 2
  let uVec1 : Fin m → ℝ := fun i ↦
    if i.1 = 0 then 0 else if i.1 = 1 then a₂ else if i.1 = 2 then 1 else -(2 * d)⁻¹
  let U : Matrix (Fin m) (Fin 2) ℝ := Matrix.of fun i k ↦
    if k.1 = 0 then uVec0 i else uVec1 i
  let c : ℝ := 2 + 4 * d
  have hUTU : Uᵀ * U = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hsplit : ∀ f : Fin m → ℝ,
        (∑ i : Fin m, f i) =
          f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
            ∑ j : Fin (m - 3), f ⟨j.1 + 3, by omega⟩ := by
      intro f
      let eqv : Fin 3 ⊕ Fin (m - 3) ≃ Fin m :=
        (finSumFinEquiv (m := 3) (n := m - 3)).trans (Fin.castOrderIso (by omega)).toEquiv
      rw [← eqv.sum_comp]
      simp only [Fintype.sum_sum_type, Fin.sum_univ_three]
      have h0 : eqv (.inl 0) = ⟨0, by omega⟩ := Fin.ext (by simp [eqv])
      have h1 : eqv (.inl 1) = ⟨1, by omega⟩ := Fin.ext (by simp [eqv])
      have h2 : eqv (.inl 2) = ⟨2, by omega⟩ := Fin.ext (by simp [eqv])
      have hr : ∀ j : Fin (m - 3), eqv (.inr j) = ⟨j.1 + 3, by omega⟩ :=
        fun j ↦ Fin.ext (by simp [eqv, add_comm])
      simp only [h0, h1, h2, hr, add_assoc]
    have hu0_tail : ∀ x : Fin (m - 3), uVec0 ⟨x.1 + 3, by omega⟩ = 2 := by
      intro x
      have hx1 : x.1 + 3 ≠ 1 := by omega
      have hx2 : x.1 + 3 ≠ 2 := by omega
      simp [uVec0, hx1, hx2]
    have hu1_tail : ∀ x : Fin (m - 3), uVec1 ⟨x.1 + 3, by omega⟩ = -(2 * d)⁻¹ := by
      intro x
      have hx1 : x.1 + 3 ≠ 1 := by omega
      have hx2 : x.1 + 3 ≠ 2 := by omega
      simp [uVec1, hx1, hx2]
    have hu0_0 : uVec0 ⟨0, by omega⟩ = 1 := by simp [uVec0]
    have hu0_1 : uVec0 ⟨1, by omega⟩ = 0 := by simp [uVec0]
    have hu0_2 : uVec0 ⟨2, by omega⟩ = 1 := by simp [uVec0]
    have hu1_0 : uVec1 ⟨0, by omega⟩ = 0 := by simp [uVec1]
    have hu1_1 : uVec1 ⟨1, by omega⟩ = a₂ := by simp [uVec1]
    have hu1_2 : uVec1 ⟨2, by omega⟩ = 1 := by simp [uVec1]
    ext p q
    rw [Matrix.mul_apply, hsplit]
    fin_cases p
    · fin_cases q
      · dsimp
        have hsum : (∑ x : Fin (m - 3),
            U ⟨x.1 + 3, by omega⟩ 0 * U ⟨x.1 + 3, by omega⟩ 0) = 4 * d := by
          have h1 : (∑ x : Fin (m - 3),
              U ⟨x.1 + 3, by omega⟩ 0 * U ⟨x.1 + 3, by omega⟩ 0) =
              ∑ _x : Fin (m - 3), (4 : ℝ) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp only [U, Matrix.of_apply, Fin.val_zero, ↓reduceIte, hu0_tail]
            norm_num
          rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [d]
          ring
        rw [hsum]
        simp only [U, Matrix.of_apply, Fin.val_zero, ↓reduceIte,
          hu0_0, hu0_1, hu0_2, Matrix.one_apply_eq, c]
        ring
      · dsimp
        have hsum : (∑ x : Fin (m - 3),
            U ⟨x.1 + 3, by omega⟩ 0 * U ⟨x.1 + 3, by omega⟩ 1) = -1 := by
          have h1 : (∑ x : Fin (m - 3),
              U ⟨x.1 + 3, by omega⟩ 0 * U ⟨x.1 + 3, by omega⟩ 1) =
              ∑ _x : Fin (m - 3), (2 : ℝ) * (-(2 * d)⁻¹) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp only [U, Matrix.of_apply, Fin.val_zero, Fin.val_one,
              one_ne_zero, ↓reduceIte, hu0_tail, hu1_tail]
          rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hd_def : ((m - 3 : ℕ) : ℝ) = d := rfl
          rw [hd_def]
          field_simp [hd_ne]
        rw [hsum]
        have hne01 : (0 : Fin 2) ≠ 1 := by decide
        simp only [U, Matrix.of_apply, Fin.val_zero, Fin.val_one,
          one_ne_zero, ↓reduceIte, hu0_0, hu0_1, hu0_2, hu1_0, hu1_1, hu1_2,
          Matrix.one_apply_ne hne01]
        ring
    · fin_cases q
      · dsimp
        have hsum : (∑ x : Fin (m - 3),
            U ⟨x.1 + 3, by omega⟩ 1 * U ⟨x.1 + 3, by omega⟩ 0) = -1 := by
          have h1 : (∑ x : Fin (m - 3),
              U ⟨x.1 + 3, by omega⟩ 1 * U ⟨x.1 + 3, by omega⟩ 0) =
              ∑ _x : Fin (m - 3), (-(2 * d)⁻¹) * (2 : ℝ) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp only [U, Matrix.of_apply, Fin.val_zero, Fin.val_one,
              one_ne_zero, ↓reduceIte, hu0_tail, hu1_tail]
          rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hd_def : ((m - 3 : ℕ) : ℝ) = d := rfl
          rw [hd_def]
          field_simp [hd_ne]
        rw [hsum]
        have hne10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [U, Matrix.of_apply, Fin.val_zero, Fin.val_one,
          one_ne_zero, ↓reduceIte, hu0_0, hu0_1, hu0_2, hu1_0, hu1_1, hu1_2,
          Matrix.one_apply_ne hne10]
        ring
      · dsimp
        have hsum : (∑ x : Fin (m - 3),
            U ⟨x.1 + 3, by omega⟩ 1 * U ⟨x.1 + 3, by omega⟩ 1) = (4 * d)⁻¹ := by
          have h1 : (∑ x : Fin (m - 3),
              U ⟨x.1 + 3, by omega⟩ 1 * U ⟨x.1 + 3, by omega⟩ 1) =
              ∑ _x : Fin (m - 3), (-(2 * d)⁻¹) * (-(2 * d)⁻¹) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp only [U, Matrix.of_apply, Fin.val_one, one_ne_zero,
              ↓reduceIte, hu1_tail]
          rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hd_def : ((m - 3 : ℕ) : ℝ) = d := rfl
          rw [hd_def]
          field_simp [hd_ne]
          ring
        rw [hsum]
        have ha₂_sq : a₂ * a₂ = rad := Real.mul_self_sqrt hrad_pos.le
        simp only [U, Matrix.of_apply, Fin.val_one, one_ne_zero,
          ↓reduceIte, hu1_0, hu1_1, hu1_2, Matrix.one_apply_eq, c, ha₂_sq]
        dsimp [rad]
        ring
  let A : Matrix (Fin m) (Fin m) ℝ := U * Uᵀ
  have hAsymm : A.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hAmem : A ∈ G.symmPattern ℝ := by
    rw [G.mem_symmPattern_iff]
    refine ⟨hAsymm, fun i j hij ↦ ?_⟩
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    have entry_eq : A i j = uVec0 i * uVec0 j + uVec1 i * uVec1 j := by
      simp [A, U, Matrix.mul_apply, Fin.sum_univ_two]
    rw [entry_eq]
    have hsmall : (2 * d)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    have hinv_ne : -(2 * d)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by linarith))
    by_cases hi0 : i.1 = 0
    · have hj0 : j.1 ≠ 0 := fun h ↦ hij (Fin.ext (hi0.trans h.symm))
      have hui : uVec0 i = 1 ∧ uVec1 i = 0 := by simp [uVec0, uVec1, hi0]
      rw [hui.1, hui.2]
      by_cases hj1 : j.1 = 1
      · have hpair : i = ⟨0, by omega⟩ ∧ j = ⟨1, by omega⟩ := ⟨Fin.ext hi0, Fin.ext hj1⟩
        have huj : uVec0 j = 0 := by simp [uVec0, hj1]
        rw [huj]
        simp [hpair]
      · have hnot : ¬ ((i = ⟨0, by omega⟩ ∧ j = ⟨1, by omega⟩) ∨
            (i = ⟨1, by omega⟩ ∧ j = ⟨0, by omega⟩)) := by
          rintro (⟨_, hj_eq⟩ | ⟨hi_eq, _⟩)
          · exact hj1 (congrArg Fin.val hj_eq)
          · have : i.1 = 1 := congrArg Fin.val hi_eq
            omega
        have huj_pos : 0 < uVec0 j := by
          simp only [uVec0, hj0, hj1, ↓reduceIte]
          split_ifs <;> norm_num
        have hlhs : 1 * uVec0 j + 0 * uVec1 j ≠ 0 := by linarith
        exact ⟨fun _ ↦ ⟨hij, hnot⟩, fun _ ↦ hlhs⟩
    · by_cases hi1 : i.1 = 1
      · have hj1 : j.1 ≠ 1 := fun h ↦ hij (Fin.ext (hi1.trans h.symm))
        have hui : uVec0 i = 0 ∧ uVec1 i = a₂ := by simp [uVec0, uVec1, hi1]
        rw [hui.1, hui.2]
        by_cases hj0 : j.1 = 0
        · have hpair : i = ⟨1, by omega⟩ ∧ j = ⟨0, by omega⟩ := ⟨Fin.ext hi1, Fin.ext hj0⟩
          have huj : uVec1 j = 0 := by simp [uVec1, hj0]
          rw [huj]
          simp [hpair]
        · have hnot : ¬ ((i = ⟨0, by omega⟩ ∧ j = ⟨1, by omega⟩) ∨
              (i = ⟨1, by omega⟩ ∧ j = ⟨0, by omega⟩)) := by
            rintro (⟨hi_eq, _⟩ | ⟨_, hj_eq⟩)
            · have : i.1 = 0 := congrArg Fin.val hi_eq
              omega
            · exact hj0 (congrArg Fin.val hj_eq)
          have huj_ne : uVec1 j ≠ 0 := by
            simp only [uVec1, hj0, hj1, ↓reduceIte]
            split_ifs
            · norm_num
            · exact hinv_ne
          have hlhs : 0 * uVec0 j + a₂ * uVec1 j ≠ 0 := by
            rw [zero_mul, zero_add]
            exact mul_ne_zero ha₂_pos.ne' huj_ne
          exact ⟨fun _ ↦ ⟨hij, hnot⟩, fun _ ↦ hlhs⟩
      · have hnot : ¬ ((i = ⟨0, by omega⟩ ∧ j = ⟨1, by omega⟩) ∨
            (i = ⟨1, by omega⟩ ∧ j = ⟨0, by omega⟩)) := by
          rintro (⟨hi_eq, _⟩ | ⟨hi_eq, _⟩)
          · exact hi0 (congrArg Fin.val hi_eq)
          · exact hi1 (congrArg Fin.val hi_eq)
        have hlhs : uVec0 i * uVec0 j + uVec1 i * uVec1 j ≠ 0 := by
          by_cases hj0 : j.1 = 0
          · have huj : uVec0 j = 1 ∧ uVec1 j = 0 := by simp [uVec0, uVec1, hj0]
            rw [huj.1, huj.2, mul_one, mul_zero, add_zero]
            simp only [uVec0, hi0, hi1, ↓reduceIte]
            split_ifs <;> norm_num
          · by_cases hj1 : j.1 = 1
            · have huj : uVec0 j = 0 ∧ uVec1 j = a₂ := by simp [uVec0, uVec1, hj1]
              rw [huj.1, huj.2, mul_zero, zero_add]
              have hui_ne : uVec1 i ≠ 0 := by
                simp only [uVec1, hi0, hi1, ↓reduceIte]
                split_ifs
                · norm_num
                · exact hinv_ne
              exact mul_ne_zero hui_ne ha₂_pos.ne'
            · by_cases hi2 : i.1 = 2
              · by_cases hj2 : j.1 = 2
                · exact (hij (Fin.ext (hi2.trans hj2.symm))).elim
                · have hui : uVec0 i = 1 ∧ uVec1 i = 1 := by simp [uVec0, uVec1, hi2]
                  have huj : uVec0 j = 2 ∧ uVec1 j = -(2 * d)⁻¹ := by
                    simp [uVec0, uVec1, hj0, hj1, hj2]
                  rw [hui.1, hui.2, huj.1, huj.2]
                  linarith
              · by_cases hj2 : j.1 = 2
                · have hui : uVec0 i = 2 ∧ uVec1 i = -(2 * d)⁻¹ := by
                    simp [uVec0, uVec1, hi0, hi1, hi2]
                  have huj : uVec0 j = 1 ∧ uVec1 j = 1 := by simp [uVec0, uVec1, hj2]
                  rw [hui.1, hui.2, huj.1, huj.2]
                  linarith
                · have hui : uVec0 i = 2 ∧ uVec1 i = -(2 * d)⁻¹ := by
                    simp [uVec0, uVec1, hi0, hi1, hi2]
                  have huj : uVec0 j = 2 ∧ uVec1 j = -(2 * d)⁻¹ := by
                    simp [uVec0, uVec1, hj0, hj1, hj2]
                  rw [hui.1, hui.2, huj.1, huj.2]
                  have hsq : 0 ≤ (-(2 * d)⁻¹) * (-(2 * d)⁻¹) := mul_self_nonneg _
                  linarith
        exact ⟨fun _ ↦ ⟨hij, hnot⟩, fun _ ↦ hlhs⟩
  have hA2 : A * A = c • A := by
    calc
      A * A = U * (Uᵀ * U) * Uᵀ := by simp [A, Matrix.mul_assoc]
      _ = U * (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Uᵀ := by rw [hUTU]
      _ = c • A := by simp [A]
  have hspec : spectrum ℝ A ⊆ (({0, c} : Finset ℝ) : Set ℝ) := by
    intro μ hμ
    rw [Matrix.mem_spectrum_iff_mem_roots_charpoly] at hμ
    have hdet : (A - algebraMap ℝ (Matrix (Fin m) (Fin m) ℝ) μ).det = 0 := by
      have hroot : A.charpoly.IsRoot μ :=
        (Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).mp hμ
      rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hroot
      have hneg : A - algebraMap ℝ (Matrix (Fin m) (Fin m) ℝ) μ =
          -(Matrix.scalar (Fin m) μ - A) := by
        ext x y
        simp [Matrix.scalar_apply, Algebra.algebraMap_eq_smul_one, Matrix.one_apply,
          Matrix.diagonal_apply]
      rw [hneg, Matrix.det_neg, hroot, mul_zero]
    rw [Matrix.exists_mulVec_eq_zero_iff.symm] at hdet
    rcases hdet with ⟨v, hv_ne, hv0⟩
    have hAv : A *ᵥ v = μ • v := by
      have hsub : A *ᵥ v - μ • v = 0 := by
        simpa [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
          Matrix.one_mulVec] using hv0
      exact sub_eq_zero.mp hsub
    have hA2v : (A * A) *ᵥ v = (μ * μ) • v := by
      rw [← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul, hAv, smul_smul]
    have hcAv : (c • A) *ᵥ v = (c * μ) • v := by
      rw [Matrix.smul_mulVec, hAv, smul_smul]
    rw [hA2] at hA2v
    have hdiff : (μ * (μ - c)) • v = 0 := by
      have h1 : (μ * μ) • v - (c * μ) • v = 0 := sub_eq_zero.mpr (hA2v.symm.trans hcAv)
      rw [← sub_smul] at h1
      convert h1 using 2
      ring
    rcases smul_eq_zero.mp hdiff with hμ0 | hvc
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases mul_eq_zero.mp hμ0 with rfl | hsub
      · exact Or.inl rfl
      · exact Or.inr (sub_eq_zero.mp hsub)
    · exact (hv_ne hvc).elim
  have hle2 : G.minDistinctEigenvalues ≤ 2 := by
    calc
      G.minDistinctEigenvalues ≤ ({0, c} : Finset ℝ).card :=
        G.minDistinctEigenvalues_le_of_spectrum_subset hAmem hspec
      _ ≤ 2 := Finset.card_insert_le 0 {c}
  omega

/-- **Proposition 2.4**: if $G$ is obtained from the complete graph on $V$
(`Fintype.card V = n`) by deleting a single edge $\{u_0, v_0\}$ (`u₀ ≠ v₀`), then $q(G) = 1$ if
$n = 2$, $3$ if $n = 3$, and $2$ otherwise. -/
theorem minDistinctEigenvalues_deleteSingleEdge {V : Type*} [Fintype V]
    {u₀ v₀ : V} (huv : u₀ ≠ v₀) :
    ((⊤ : SimpleGraph V).deleteEdges {s(u₀, v₀)}).minDistinctEigenvalues =
      if Fintype.card V = 2 then 1 else if Fintype.card V = 3 then 3 else 2 := by
  classical
  set G : SimpleGraph V := (⊤ : SimpleGraph V).deleteEdges {s(u₀, v₀)}
  have hcard_ge2 : 2 ≤ Fintype.card V := by
    have hsub : ({u₀, v₀} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    simpa [Finset.card_pair huv] using hc
  split_ifs with h2 h3
  · have hGbot : G = ⊥ := by
      have huniv : ({u₀, v₀} : Finset V) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by simp [Finset.card_pair huv, h2])
      ext x y
      simp only [G, SimpleGraph.deleteEdges_adj, top_adj, Set.mem_singleton_iff, Sym2.eq_iff,
        bot_adj]
      constructor
      · rintro ⟨hxy, hnot⟩
        have hx : x ∈ ({u₀, v₀} : Finset V) := by rw [huniv]; exact Finset.mem_univ x
        have hy : y ∈ ({u₀, v₀} : Finset V) := by rw [huniv]; exact Finset.mem_univ y
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl
        · rcases hy with rfl | rfl
          · exact hxy rfl
          · exact hnot (Or.inl ⟨rfl, rfl⟩)
        · rcases hy with rfl | rfl
          · exact hnot (Or.inr ⟨rfl, rfl⟩)
          · exact hxy rfl
      · exact False.elim
    rw [hGbot]
    exact @SimpleGraph.minDistinctEigenvalues_bot V _ ⟨u₀⟩
  · have hrem : (Finset.univ \ ({u₀, v₀} : Finset V)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset V) ⊆ {u₀, v₀} := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hc := Finset.card_le_card hsub
      rw [Finset.card_univ, h3, Finset.card_pair huv] at hc
      omega
    rcases hrem with ⟨w₀, hw₀⟩
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw₀
    rcases hw₀ with ⟨_, hw₀_ne⟩
    push Not at hw₀_ne
    rcases hw₀_ne with ⟨hwu, hwv⟩
    let f : Fin 3 → V := ![u₀, w₀, v₀]
    have hfinj : Function.Injective f := by
      intro a b hab
      fin_cases a
      · fin_cases b
        · rfl
        · exact (hwu.symm hab).elim
        · exact (huv hab).elim
      · fin_cases b
        · exact (hwu hab).elim
        · rfl
        · exact (hwv hab).elim
      · fin_cases b
        · exact (huv.symm hab).elim
        · exact (hwv.symm hab).elim
        · rfl
    let eV : Fin 3 ≃ V :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hfinj, by simp [h3]⟩)
    let iso : SimpleGraph.pathGraph 3 ≃g G :=
      { toEquiv := eV
        map_rel_iff' := by
          intro a b
          change G.Adj (f a) (f b) ↔ (SimpleGraph.pathGraph 3).Adj a b
          simp only [G, SimpleGraph.deleteEdges_adj, top_adj, Set.mem_singleton_iff, Sym2.eq_iff,
            SimpleGraph.pathGraph_adj]
          fin_cases a
          · fin_cases b
            · simp [f]
            · simp [f, huv, hwu.symm, hwv]
            · simp [f, huv]
          · fin_cases b
            · simp [f, huv, hwu, hwv]
            · simp [f]
            · simp [f, hwu, hwv]
          · fin_cases b
            · simp [f, huv, huv.symm]
            · simp [f, hwu, hwv, hwv.symm]
            · simp [f] }
    rw [← iso.minDistinctEigenvalues_eq, SimpleGraph.minDistinctEigenvalues_pathGraph]
  · have hm4 : 4 ≤ Fintype.card V := by omega
    set m := Fintype.card V
    let e0 : V ≃ Fin m := Fintype.equivFin V
    let e1 : V ≃ Fin m := e0.trans (Equiv.swap (e0 u₀) ⟨0, by omega⟩)
    have he1_u : e1 u₀ = ⟨0, by omega⟩ := by simp [e1]
    have he1_v_ne0 : e1 v₀ ≠ ⟨0, by omega⟩ := by
      rw [← he1_u]
      exact e1.injective.ne huv.symm
    let e2 : V ≃ Fin m := e1.trans (Equiv.swap (e1 v₀) ⟨1, by omega⟩)
    have he2_u : e2 u₀ = ⟨0, by omega⟩ := by
      simp only [e2, Equiv.trans_apply, he1_u]
      exact Equiv.swap_apply_of_ne_of_ne he1_v_ne0.symm (by simp [Fin.ext_iff])
    have he2_v : e2 v₀ = ⟨1, by omega⟩ := by simp [e2]
    let iso : G ≃g
        (⊤ : SimpleGraph (Fin m)).deleteEdges {s((⟨0, by omega⟩ : Fin m), ⟨1, by omega⟩)} :=
      { toEquiv := e2
        map_rel_iff' := by
          intro x y
          simp only [G, SimpleGraph.deleteEdges_adj, top_adj, Set.mem_singleton_iff, Sym2.eq_iff,
            e2.injective.ne_iff]
          rw [← he2_u, ← he2_v]
          simp [e2.injective.eq_iff] }
    rw [iso.minDistinctEigenvalues_eq]
    exact minDistinctEigenvalues_deleteEdge_ge_four hm4

/-! ### Boley–Golub bordered diagonal matrices and the star $\lambda,\mu$-IEP-G -/

/-- The $(m + 1) \times (m + 1)$ symmetric bordered diagonal matrix
$\begin{bmatrix} \mathrm{diag}(\mu_1,\dots,\mu_m) & \mathbf{b} \\ \mathbf{b}^T & a \end{bmatrix}$
on `Fin m ⊕ Unit`. -/
def borderedDiagMatrix {m : ℕ} (mu b : Fin m → ℝ) (a : ℝ) :
    Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal mu) (Matrix.of fun i _ ↦ b i) (Matrix.of fun _ j ↦ b j)
    (Matrix.of fun _ _ ↦ a)

theorem borderedDiagMatrix_def {m : ℕ} (mu b : Fin m → ℝ) (a : ℝ) :
    borderedDiagMatrix mu b a =
      Matrix.fromBlocks (Matrix.diagonal mu) (Matrix.of fun i _ ↦ b i) (Matrix.of fun _ j ↦ b j)
        (Matrix.of fun _ _ ↦ a) :=
  rfl

theorem isSymm_borderedDiagMatrix {m : ℕ} (mu b : Fin m → ℝ) (a : ℝ) :
    (borderedDiagMatrix mu b a).IsSymm := by
  refine Matrix.IsSymm.fromBlocks (Matrix.isSymm_diagonal mu) ?_ ?_
  · ext u i
    rfl
  · ext u v
    rfl

/-- Explicit characteristic polynomial of `borderedDiagMatrix mu b a`. -/
theorem charpoly_borderedDiagMatrix {m : ℕ} (mu b : Fin m → ℝ) (a : ℝ) :
    (borderedDiagMatrix mu b a).charpoly =
      (X - C a) * (∏ i : Fin m, (X - C (mu i))) -
        ∑ i : Fin m, C (b i ^ 2) * ∏ j ∈ Finset.univ.erase i, (X - C (mu j)) := by
  let K := FractionRing ℝ[X]
  let ι : ℝ[X] →+* K := algebraMap ℝ[X] K
  apply IsFractionRing.injective ℝ[X] K
  have hdet : ι (borderedDiagMatrix mu b a).charpoly =
      ((borderedDiagMatrix mu b a).charmatrix.map ι).det := by
    rw [Matrix.charpoly, RingHom.map_det]
    rfl
  rw [hdet]
  let dK : Fin m → K := fun i ↦ ι (X - C (mu i))
  have hdK_ne : ∀ i : Fin m, dK i ≠ 0 := by
    intro i h0
    have hmon : (X - C (mu i)).Monic := Polynomial.monic_X_sub_C (mu i)
    exact hmon.ne_zero (IsFractionRing.injective ℝ[X] K (h0.trans (map_zero ι).symm))
  let D : Matrix (Fin m) (Fin m) K := Matrix.diagonal dK
  let Dinv : Matrix (Fin m) (Fin m) K := Matrix.diagonal (fun i ↦ (dK i)⁻¹)
  have hDD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    ext i
    exact mul_inv_cancel₀ (hdK_ne i)
  have hDD' : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    ext i
    exact inv_mul_cancel₀ (hdK_ne i)
  let instInv : Invertible D := ⟨Dinv, hDD', hDD⟩
  let Bcol : Matrix (Fin m) Unit K := Matrix.of fun i _ ↦ -ι (C (b i))
  let Crow : Matrix Unit (Fin m) K := Matrix.of fun _ j ↦ -ι (C (b j))
  let Dbot : Matrix Unit Unit K := Matrix.of fun _ _ ↦ ι (X - C a)
  have hmap : (borderedDiagMatrix mu b a).charmatrix.map ι =
      Matrix.fromBlocks D Bcol Crow Dbot := by
    ext x y
    rcases x with i | ⟨⟩
    · rcases y with j | ⟨⟩
      · by_cases hij : i = j
        · subst hij
          simp [borderedDiagMatrix, Matrix.charmatrix, D, dK]
        · simp [borderedDiagMatrix, Matrix.charmatrix, D, hij]
      · simp [borderedDiagMatrix, Matrix.charmatrix, Bcol]
    · rcases y with j | ⟨⟩
      · simp [borderedDiagMatrix, Matrix.charmatrix, Crow]
      · simp [borderedDiagMatrix, Matrix.charmatrix, Dbot]
  rw [hmap, @Matrix.det_fromBlocks₁₁ _ _ _ _ _ _ _ _ D Bcol Crow Dbot instInv]
  have hdetD : D.det = ∏ i : Fin m, dK i := Matrix.det_diagonal
  have hschur : (Dbot - Crow * instInv.invOf * Bcol).det =
      ι (X - C a) - ∑ i : Fin m, ι (C (b i ^ 2)) * (dK i)⁻¹ := by
    rw [Matrix.det_unique]
    change Dbot () () - (Crow * Dinv * Bcol) () () = _
    rw [Matrix.mul_assoc]
    simp only [Dbot, Crow, Dinv, Bcol, Matrix.of_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sq, map_mul, map_mul]
    ring
  rw [hdetD, hschur, mul_sub]
  dsimp only [dK]
  change (∏ i, ι (X - C (mu i))) * ι (X - C a) -
      (∏ i, ι (X - C (mu i))) * ∑ i, ι (C (b i ^ 2)) * (ι (X - C (mu i)))⁻¹ =
    ι ((X - C a) * ∏ i, (X - C (mu i)) -
      ∑ i, C (b i ^ 2) * ∏ j ∈ Finset.univ.erase i, (X - C (mu j)))
  rw [show ι ((X - C a) * ∏ i, (X - C (mu i)) -
      ∑ i, C (b i ^ 2) * ∏ j ∈ Finset.univ.erase i, (X - C (mu j))) =
    ι (X - C a) * (∏ i, ι (X - C (mu i))) -
      ∑ i, ι (C (b i ^ 2)) * ∏ j ∈ Finset.univ.erase i, ι (X - C (mu j)) by
      rw [map_sub, map_mul, map_prod, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_prod]]
  congr 1
  · ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have herase : (∏ j : Fin m, ι (X - C (mu j))) =
        ι (X - C (mu i)) * ∏ j ∈ Finset.univ.erase i, ι (X - C (mu j)) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ ι (X - C (mu j))) (Finset.mem_univ i)).symm
    rw [herase]
    have hne : ι (X - C (mu i)) ≠ 0 := hdK_ne i
    calc
      (ι (X - C (mu i)) * ∏ j ∈ Finset.univ.erase i, ι (X - C (mu j))) *
          (ι (C (b i ^ 2)) * (ι (X - C (mu i)))⁻¹)
          = ι (C (b i ^ 2)) * ((ι (X - C (mu i)) * (ι (X - C (mu i)))⁻¹) *
              ∏ j ∈ Finset.univ.erase i, ι (X - C (mu j))) := by ring
      _ = ι (C (b i ^ 2)) * ∏ j ∈ Finset.univ.erase i, ι (X - C (mu j)) := by
          rw [mul_inv_cancel₀ hne, one_mul]

private lemma antitone_of_interlaces {m : ℕ} {lam : Fin (m + 1) → ℝ} {mu : Fin m → ℝ}
    (hint : Interlaces lam mu) : Antitone lam := by
  intro a b hab
  have hchain : ∀ k : ℕ, (hk : a.1 + k < m + 1) → lam ⟨a.1 + k, hk⟩ ≤ lam a := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ihk =>
      intro hk
      have hk0 : a.1 + k < m := by omega
      have h1 : lam ⟨a.1 + k + 1, hk⟩ ≤ mu ⟨a.1 + k, hk0⟩ := (hint ⟨a.1 + k, hk0⟩).1
      have h2 : mu ⟨a.1 + k, hk0⟩ ≤ lam ⟨a.1 + k, by omega⟩ := (hint ⟨a.1 + k, hk0⟩).2
      exact (h1.trans h2).trans (ihk (by omega))
  have hb_eq : b = ⟨a.1 + (b.1 - a.1), by omega⟩ := Fin.ext (by dsimp; omega)
  exact hb_eq ▸ hchain (b.1 - a.1) (by omega)

theorem roots_prod_X_sub_C_fin {n : ℕ} (f : Fin n → ℝ) :
    (∏ j : Fin n, (X - C (f j))).roots = (List.ofFn f : Multiset ℝ) := by
  have hfn : (∏ j : Fin n, (X - C (f j))) =
      (Multiset.map (fun r ↦ X - C r) (List.ofFn f : Multiset ℝ)).prod := by
    rw [Fin.prod_univ_def, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn]
    simp [List.ofFn_eq_map, Function.comp_def]
  rw [hfn, Polynomial.roots_multiset_prod_X_sub_C]

private lemma boley_golub_ratio_nonneg {m : ℕ} {lam : Fin (m + 1) → ℝ} {mu : Fin m → ℝ}
    (hint : Interlaces lam mu) (hdistinct : Function.Injective mu) (i : Fin m) :
    0 ≤ -(∏ j : Fin (m + 1), (mu i - lam j)) /
        (∏ j ∈ Finset.univ.erase i, (mu i - mu j)) := by
  have hmono_mu : StrictAnti mu := by
    intro a b hab
    have hchain : ∀ k : ℕ, (hk : a.1 + k < m) → mu ⟨a.1 + k, hk⟩ ≤ mu a := by
      intro k
      induction k with
      | zero => intro _; exact le_rfl
      | succ k ihk =>
        intro hk
        have hk0 : a.1 + k < m := by omega
        have hstep1 : mu ⟨a.1 + k + 1, hk⟩ ≤ lam (⟨a.1 + k + 1, hk⟩ : Fin m).castSucc :=
          (hint ⟨a.1 + k + 1, hk⟩).2
        have hcast : (⟨a.1 + k + 1, hk⟩ : Fin m).castSucc = (⟨a.1 + k, hk0⟩ : Fin m).succ :=
          Fin.ext rfl
        rw [hcast] at hstep1
        have hstep2 : lam (⟨a.1 + k, hk0⟩ : Fin m).succ ≤ mu ⟨a.1 + k, hk0⟩ :=
          (hint ⟨a.1 + k, hk0⟩).1
        exact (hstep1.trans hstep2).trans (ihk hk0)
    have hb_eq : b = ⟨a.1 + (b.1 - a.1), by omega⟩ := Fin.ext (by dsimp; omega)
    have hle_mu : mu b ≤ mu a := hb_eq ▸ hchain (b.1 - a.1) (by omega)
    exact lt_of_le_of_ne hle_mu (hdistinct.ne hab.ne')
  have hsplit_lam : (∏ j : Fin (m + 1), (mu i - lam j)) =
      (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 ≤ i.1), (mu i - lam j)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i.1 < j.1), (mu i - lam j)) := by
    rw [← Finset.prod_union]
    · congr 1
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
      exact iff_of_true trivial (le_or_gt j.1 i.1)
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter] at hj1 hj2
      omega
  have hsplit_mu : (∏ j ∈ Finset.univ.erase i, (mu i - mu j)) =
      (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1), (mu i - mu j)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ i.1 < j.1), (mu i - mu j)) := by
    rw [← Finset.prod_union]
    · congr 1
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and]
      constructor
      · intro hne
        exact Nat.lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h))
      · rintro (hlt | hgt) rfl <;> omega
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter] at hj1 hj2
      omega
  have hlam_chain : Antitone lam := antitone_of_interlaces hint
  have hneg_lam : ∀ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 ≤ i.1),
      mu i - lam j ≤ 0 := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have h1 : mu i ≤ lam i.castSucc := (hint i).2
    have h2 : lam i.castSucc ≤ lam j := hlam_chain hj
    linarith
  have hpos_lam : ∀ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i.1 < j.1),
      0 ≤ mu i - lam j := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have h1 : lam i.succ ≤ mu i := (hint i).1
    have h2 : lam j ≤ lam i.succ := hlam_chain (show i.succ.1 ≤ j.1 by exact hj)
    linarith
  have hneg_mu : ∀ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1),
      mu i - mu j < 0 := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have : mu i < mu j := hmono_mu hj
    linarith
  have hpos_mu : ∀ j ∈ Finset.univ.filter (fun j : Fin m ↦ i.1 < j.1),
      0 < mu i - mu j := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have : mu j < mu i := hmono_mu hj
    linarith
  have hcard_lam : (Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 ≤ i.1)).card = i.1 + 1 := by
    have heq : Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 ≤ i.1) =
        Finset.Iic (i.castSucc) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
      rfl
    rw [heq, Fin.card_Iic]
    rfl
  have hcard_mu : (Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1)).card = i.1 := by
    have heq : Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1) = Finset.Iio i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      rfl
    rw [heq, Fin.card_Iio]
  have hprod_lam_rewrite :
      -(∏ j : Fin (m + 1), (mu i - lam j)) =
        (-1 : ℝ) ^ i.1 *
          ((∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 ≤ i.1), (lam j - mu i)) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i.1 < j.1), (mu i - lam j))) := by
    rw [hsplit_lam]
    have hflip : (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 ≤ i.1), (mu i - lam j)) =
        (-1 : ℝ) ^ (i.1 + 1) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 ≤ i.1), (lam j - mu i) := by
      conv_lhs =>
        arg 2
        ext j
        rw [show mu i - lam j = (-1 : ℝ) * (lam j - mu i) by ring]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_lam]
    rw [hflip, pow_succ]
    ring
  have hprod_mu_rewrite :
      (∏ j ∈ Finset.univ.erase i, (mu i - mu j)) =
        (-1 : ℝ) ^ i.1 *
          ((∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1), (mu j - mu i)) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ i.1 < j.1), (mu i - mu j))) := by
    rw [hsplit_mu]
    have hflip : (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1), (mu i - mu j)) =
        (-1 : ℝ) ^ i.1 *
          ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1), (mu j - mu i) := by
      conv_lhs =>
        arg 2
        ext j
        rw [show mu i - mu j = (-1 : ℝ) * (mu j - mu i) by ring]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_mu]
    rw [hflip]
    ring
  rw [hprod_lam_rewrite, hprod_mu_rewrite,
    mul_div_mul_left _ _ (pow_ne_zero i.1 (by norm_num : (-1 : ℝ) ≠ 0))]
  refine div_nonneg (mul_nonneg ?_ ?_) (mul_pos ?_ ?_).le
  · exact Finset.prod_nonneg fun j hj ↦ by linarith [hneg_lam j hj]
  · exact Finset.prod_nonneg hpos_lam
  · exact Finset.prod_pos fun j hj ↦ by linarith [hneg_mu j hj]
  · exact Finset.prod_pos hpos_mu

/-- **Lemma 1 (`\label{L1}`, Boley–Golub Bordered Matrix Lemma)**: given real sequences
$\lambda_1 \ge \mu_1 \ge \lambda_2 \ge \dots \ge \mu_m \ge \lambda_{m+1}$ with pairwise distinct
$\mu_i$, there exist $a \in \mathbb{R}$ (explicitly $\sum \lambda_j - \sum \mu_i$) and
$b : \mathrm{Fin}\;m \to \mathbb{R}$ satisfying the exact squared-entry formula
$b_i^2 = -\frac{\prod_j (\mu_i - \lambda_j)}{\prod_{j \ne i} (\mu_i - \mu_j)}$ such that the
bordered diagonal matrix `borderedDiagMatrix mu b a` has characteristic polynomial
$\prod_j (X - \lambda_j)$ and eigenvalue multiset `(List.ofFn lam : Multiset ℝ)`. -/
theorem exists_borderedDiagMatrix_of_interlaces {m : ℕ} (lam : Fin (m + 1) → ℝ) (mu : Fin m → ℝ)
    (hint : Interlaces lam mu) (hdistinct : Function.Injective mu) :
    ∃ (b : Fin m → ℝ) (a : ℝ),
      a = (∑ j : Fin (m + 1), lam j) - (∑ i : Fin m, mu i) ∧
      (∀ i : Fin m,
        b i ^ 2 = -(∏ j : Fin (m + 1), (mu i - lam j)) /
          (∏ j ∈ Finset.univ.erase i, (mu i - mu j))) ∧
      (borderedDiagMatrix mu b a).charpoly = ∏ j : Fin (m + 1), (X - C (lam j)) ∧
      symmSpectrum (borderedDiagMatrix mu b a) = (List.ofFn lam : Multiset ℝ) := by
  let a : ℝ := (∑ j : Fin (m + 1), lam j) - (∑ i : Fin m, mu i)
  let b : Fin m → ℝ := fun i ↦
    Real.sqrt (-(∏ j : Fin (m + 1), (mu i - lam j)) /
      (∏ j ∈ Finset.univ.erase i, (mu i - mu j)))
  have hb_sq : ∀ i : Fin m,
      b i ^ 2 = -(∏ j : Fin (m + 1), (mu i - lam j)) /
        (∏ j ∈ Finset.univ.erase i, (mu i - mu j)) := fun i ↦
    Real.sq_sqrt (boley_golub_ratio_nonneg hint hdistinct i)
  have hchar : (borderedDiagMatrix mu b a).charpoly = ∏ j : Fin (m + 1), (X - C (lam j)) := by
    let P : ℝ[X] := (borderedDiagMatrix mu b a).charpoly
    let Q : ℝ[X] := ∏ j : Fin (m + 1), (X - C (lam j))
    suffices hPQ : P - Q = 0 by exact sub_eq_zero.mp hPQ
    by_cases hm0 : m = 0
    · subst hm0
      simp [P, Q, charpoly_borderedDiagMatrix, a]
    · have hP_monic : P.Monic := Matrix.charpoly_monic _
      have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ ↦
        Polynomial.monic_X_sub_C (lam j)
      have hP_deg : P.natDegree = m + 1 := by
        rw [Matrix.charpoly_natDegree_eq_dim]
        simp
      have hQ_deg : Q.natDegree = m + 1 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (lam j)]
        simp
      have hP_trace : P.coeff m = -((borderedDiagMatrix mu b a).trace) := by
        have hdim : Fintype.card (Fin m ⊕ Unit) = m + 1 := by simp
        have htr := Matrix.trace_eq_neg_charpoly_coeff (borderedDiagMatrix mu b a)
        have hidx : Fintype.card (Fin m ⊕ Unit) - 1 = m := by omega
        rw [hidx] at htr
        linarith
      have htrace_val : (borderedDiagMatrix mu b a).trace = ∑ j : Fin (m + 1), lam j := by
        simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, borderedDiagMatrix,
          Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq, Fintype.sum_unique,
          Matrix.fromBlocks_apply₂₂, Matrix.of_apply, a]
        ring
      have hQ_coeff : Q.coeff m = -(∑ j : Fin (m + 1), lam j) := by
        have hc1 := Polynomial.prod_X_sub_C_nextCoeff (s := Finset.univ) lam
        change Q.nextCoeff = -(∑ j : Fin (m + 1), lam j) at hc1
        rw [Polynomial.nextCoeff_of_natDegree_pos (hQ_deg ▸ by omega), hQ_deg] at hc1
        simpa using hc1
      have hdeg_lt : (P - Q).degree < (m : WithBot ℕ) := by
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro k hk
        rw [Polynomial.coeff_sub, sub_eq_zero]
        by_cases hkm : k = m
        · subst hkm
          rw [hP_trace, htrace_val, hQ_coeff]
        · by_cases hkm1 : k = m + 1
          · subst hkm1
            rw [← hP_deg, ← Polynomial.leadingCoeff, hP_monic.leadingCoeff,
              hP_deg, ← hQ_deg, ← Polynomial.leadingCoeff, hQ_monic.leadingCoeff]
          · have hkgt : m + 1 < k := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg ▸ hkgt),
              Polynomial.coeff_eq_zero_of_natDegree_lt (hQ_deg ▸ hkgt)]
      let S : Finset ℝ := Finset.univ.image mu
      have hScard : S.card = m := by
        rw [Finset.card_image_of_injective _ hdistinct, Finset.card_univ, Fintype.card_fin]
      have heval : ∀ i : Fin m, (P - Q).eval (mu i) = 0 := by
        have heval_sum : ∀ (s : Finset (Fin m)) (f : Fin m → ℝ[X]) (y : ℝ),
            (∑ x ∈ s, f x).eval y = ∑ x ∈ s, (f x).eval y := by
          classical
          intro s f y
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
              Polynomial.eval_add, ih]
        intro i
        rw [Polynomial.eval_sub, sub_eq_zero]
        dsimp [P, Q]
        rw [charpoly_borderedDiagMatrix, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_prod, heval_sum, Polynomial.eval_prod]
        have hzero_prod : (∏ x : Fin m, (X - C (mu x)).eval (mu i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
        rw [hzero_prod, mul_zero, zero_sub]
        have hsum_single :
            (∑ x : Fin m, (C (b x ^ 2) * ∏ j ∈ Finset.univ.erase x, (X - C (mu j))).eval (mu i)) =
              b i ^ 2 * ∏ j ∈ Finset.univ.erase i, (mu i - mu j) := by
          rw [Finset.sum_eq_single i]
          · simp [Polynomial.eval_prod]
          · intro x _ hxi
            rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
            have hi_mem : i ∈ Finset.univ.erase x :=
              Finset.mem_erase.mpr ⟨hxi.symm, Finset.mem_univ i⟩
            rw [Finset.prod_eq_zero hi_mem (by simp), mul_zero]
          · intro hi
            exact (hi (Finset.mem_univ i)).elim
        rw [hsum_single, hb_sq i]
        have hden_ne : (∏ j ∈ Finset.univ.erase i, (mu i - mu j)) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
          rw [Finset.mem_erase] at hj
          exact sub_ne_zero.mpr (hdistinct.ne hj.1.symm)
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        field_simp [hden_ne]
      by_contra hne0
      have hroots_le : S.val ≤ (P - Q).roots := by
        rw [Multiset.le_iff_subset S.nodup]
        intro x hx
        rcases Finset.mem_image.mp (Finset.mem_val.mp hx) with ⟨i, _, rfl⟩
        exact (Polynomial.mem_roots hne0).mpr (heval i)
      have hcard_roots : m ≤ (P - Q).roots.card := by
        rw [← hScard]
        exact Multiset.card_le_card hroots_le
      have hcard_le_deg : (P - Q).roots.card ≤ (P - Q).natDegree := Polynomial.card_roots' (P - Q)
      have hnat_lt : (P - Q).natDegree < m :=
        (Polynomial.natDegree_lt_iff_degree_lt hne0).mpr hdeg_lt
      omega
  refine ⟨b, a, rfl, hb_sq, hchar, ?_⟩
  rw [symmSpectrum_def, hchar, roots_prod_X_sub_C_fin]

/-- Under strict Cauchy interlacing $\lambda_1 > \mu_1 > \dots > \mu_m > \lambda_{m+1}$, the
bordered diagonal matrix construction solves the $\lambda,\mu$-inverse eigenvalue problem on the
star graph `starGraph (.inr ())` on `Fin m ⊕ Unit`. -/
theorem realizesLambdaMuIEP_starGraph_of_strictInterlaces {m : ℕ}
    (lam : Fin (m + 1) → ℝ) (mu : Fin m → ℝ) (hstrict : StrictInterlaces lam mu) :
    RealizesLambdaMuIEP (SimpleGraph.starGraph (.inr () : Fin m ⊕ Unit)) (.inr ()) lam mu := by
  have hanti : StrictAnti mu := by
    intro a b hab
    have hchain : ∀ k : ℕ, (hk : a.1 + 1 + k < m) → mu ⟨a.1 + 1 + k, hk⟩ < mu a := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h1 : mu ⟨a.1 + 1, hk⟩ < lam (⟨a.1 + 1, hk⟩ : Fin m).castSucc :=
          (hstrict ⟨a.1 + 1, hk⟩).2
        have hcast : (⟨a.1 + 1, hk⟩ : Fin m).castSucc = a.succ := Fin.ext rfl
        rw [hcast] at h1
        exact h1.trans (hstrict a).1
      | succ k ihk =>
        intro hk
        have hk0 : a.1 + 1 + k < m := by omega
        have h1 : mu ⟨a.1 + 1 + k + 1, hk⟩ < lam (⟨a.1 + 1 + k + 1, hk⟩ : Fin m).castSucc :=
          (hstrict ⟨a.1 + 1 + k + 1, hk⟩).2
        have hcast : (⟨a.1 + 1 + k + 1, hk⟩ : Fin m).castSucc = (⟨a.1 + 1 + k, hk0⟩ : Fin m).succ :=
          Fin.ext rfl
        rw [hcast] at h1
        exact (h1.trans (hstrict ⟨a.1 + 1 + k, hk0⟩).1).trans (ihk hk0)
    have hb_eq : b = ⟨a.1 + 1 + (b.1 - a.1 - 1), by omega⟩ := Fin.ext (by dsimp; omega)
    exact hb_eq ▸ hchain (b.1 - a.1 - 1) (by omega)
  rcases exists_borderedDiagMatrix_of_interlaces lam mu hstrict.interlaces hanti.injective with
    ⟨b, a, _, hb_sq, _, hspec⟩
  have hlam_anti : Antitone lam := antitone_of_interlaces hstrict.interlaces
  have hb_ne : ∀ i : Fin m, b i ≠ 0 := by
    intro i hb0
    have hsq0 : b i ^ 2 = 0 := by simp [hb0]
    rw [hb_sq i] at hsq0
    have hnum_ne : (∏ j : Fin (m + 1), (mu i - lam j)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr ?_
      by_cases hij : j.1 ≤ i.1
      · have h1 : mu i < lam i.castSucc := (hstrict i).2
        exact (h1.trans_le (hlam_anti hij)).ne
      · have h1 : lam i.succ < mu i := (hstrict i).1
        have h2 : lam j ≤ lam i.succ := hlam_anti (show i.1 + 1 ≤ j.1 by omega)
        exact (h2.trans_lt h1).ne'
    have hden_ne : (∏ j ∈ Finset.univ.erase i, (mu i - mu j)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      rw [Finset.mem_erase] at hj
      exact sub_ne_zero.mpr (hanti.injective.ne hj.1.symm)
    exact (div_ne_zero (neg_ne_zero.mpr hnum_ne) hden_ne) hsq0
  refine ⟨borderedDiagMatrix mu b a, ?_, hspec, ?_⟩
  · rw [SimpleGraph.mem_symmPattern_iff]
    refine ⟨isSymm_borderedDiagMatrix mu b a, fun x y hxy ↦ ?_⟩
    rcases x with i | ⟨⟩
    · rcases y with j | ⟨⟩
      · have hij : i ≠ j := fun h ↦ hxy (congrArg Sum.inl h)
        simp [borderedDiagMatrix, Matrix.diagonal_apply_ne _ hij, SimpleGraph.starGraph_adj]
      · simp [borderedDiagMatrix, hb_ne i, SimpleGraph.starGraph_adj]
    · rcases y with j | ⟨⟩
      · simp [borderedDiagMatrix, hb_ne j, SimpleGraph.starGraph_adj]
      · exact (hxy rfl).elim
  · let eqv : Fin m ≃ {v : Fin m ⊕ Unit // v ≠ .inr ()} :=
      { toFun := fun i ↦ ⟨.inl i, by simp⟩
        invFun := fun ⟨v, hv⟩ ↦
          match v, hv with
          | .inl i, _ => i
          | .inr (), hv => (hv rfl).elim
        left_inv := fun _ ↦ rfl
        right_inv := by
          rintro ⟨i | ⟨⟩, hv⟩
          · rfl
          · exact (hv rfl).elim }
    have hsub :
        (principalSubmatrix (borderedDiagMatrix mu b a) (.inr ())).reindex eqv.symm eqv.symm =
          Matrix.diagonal mu := by
      ext i j
      simp [borderedDiagMatrix, eqv]
    have hchar_eq : (principalSubmatrix (borderedDiagMatrix mu b a) (.inr ())).charpoly =
        (Matrix.diagonal mu).charpoly := by
      rw [← hsub, Matrix.charpoly_reindex]
    rw [symmSpectrum_def, hchar_eq, Matrix.charpoly_diagonal, roots_prod_X_sub_C_fin]

/-! ### Šmigoc's rank-one eigenvalue gluing lemma -/

/-- The Šmigoc block matrix $\begin{bmatrix} A_1 & \mathbf{b}\mathbf{u}^T \\
\mathbf{u}\mathbf{b}^T & B \end{bmatrix}$ gluing $A = \begin{bmatrix} A_1 & \mathbf{b} \\
\mathbf{b}^T & \mu_1 \end{bmatrix}$ and $B$ along a unit eigenvector $\mathbf{u}$ of $B$. -/
def smigocBlockMatrix {U₀ W : Type*} (A₁ : Matrix U₀ U₀ ℝ) (b : U₀ → ℝ) (u : W → ℝ)
    (B : Matrix W W ℝ) : Matrix (U₀ ⊕ W) (U₀ ⊕ W) ℝ :=
  Matrix.fromBlocks A₁ (Matrix.of fun i j ↦ b i * u j) (Matrix.of fun i j ↦ u i * b j) B

theorem smigocBlockMatrix_def {U₀ W : Type*} (A₁ : Matrix U₀ U₀ ℝ) (b : U₀ → ℝ) (u : W → ℝ)
    (B : Matrix W W ℝ) :
    smigocBlockMatrix A₁ b u B =
      Matrix.fromBlocks A₁ (Matrix.of fun i j ↦ b i * u j) (Matrix.of fun i j ↦ u i * b j) B :=
  rfl

theorem isSymm_smigocBlockMatrix {U₀ W : Type*} {A₁ : Matrix U₀ U₀ ℝ} {B : Matrix W W ℝ}
    (hA₁ : A₁.IsSymm) (hB : B.IsSymm) (b : U₀ → ℝ) (u : W → ℝ) :
    (smigocBlockMatrix A₁ b u B).IsSymm := by
  refine Matrix.IsSymm.fromBlocks hA₁ ?_ hB
  ext j i
  simp [mul_comm]

/-- Polynomial identity underlying Šmigoc's lemma: if $B \mathbf{u} = \mu_1 \mathbf{u}$ with
$\mathbf{u}^T \mathbf{u} = 1$, then $(X - \mu_1) \chi_C(X) = \chi_A(X) \chi_B(X)$. -/
theorem charpoly_mul_smigocBlockMatrix {U₀ W : Type*} [Fintype U₀] [DecidableEq U₀]
    [Fintype W] [DecidableEq W] (A₁ : Matrix U₀ U₀ ℝ) (b : U₀ → ℝ) (μ₁ : ℝ)
    (B : Matrix W W ℝ) (u : W → ℝ) (hu_norm : u ⬝ᵥ u = 1) (hu_eig : B *ᵥ u = μ₁ • u) :
    (X - C μ₁) * (smigocBlockMatrix A₁ b u B).charpoly =
      (Matrix.fromBlocks A₁ (Matrix.of fun i (_ : Unit) ↦ b i) (Matrix.of fun (_ : Unit) j ↦ b j)
        (Matrix.of fun _ _ ↦ μ₁)).charpoly * B.charpoly := by
  let K := FractionRing ℝ[X]
  let ι : ℝ[X] →+* K := algebraMap ℝ[X] K
  apply IsFractionRing.injective ℝ[X] K
  simp only [map_mul]
  let A_mat : Matrix (U₀ ⊕ Unit) (U₀ ⊕ Unit) ℝ :=
    Matrix.fromBlocks A₁ (Matrix.of fun i _ ↦ b i) (Matrix.of fun _ j ↦ b j)
      (Matrix.of fun _ _ ↦ μ₁)
  let C_mat : Matrix (U₀ ⊕ W) (U₀ ⊕ W) ℝ := smigocBlockMatrix A₁ b u B
  have hdetA : ι A_mat.charpoly = (A_mat.charmatrix.map ι).det := by
    rw [Matrix.charpoly, RingHom.map_det]
    rfl
  have hdetB : ι B.charpoly = (B.charmatrix.map ι).det := by
    rw [Matrix.charpoly, RingHom.map_det]
    rfl
  have hdetC : ι C_mat.charpoly = (C_mat.charmatrix.map ι).det := by
    rw [Matrix.charpoly, RingHom.map_det]
    rfl
  rw [hdetA, hdetB, hdetC]
  let P₁ : Matrix U₀ U₀ K := A₁.charmatrix.map ι
  let P_B : Matrix W W K := B.charmatrix.map ι
  have hPB_det_ne : P_B.det ≠ 0 := by
    rw [← hdetB]
    intro h0
    exact (Matrix.charpoly_monic B).ne_zero
      (IsFractionRing.injective ℝ[X] K (h0.trans (map_zero ι).symm))
  have hPB_unit : IsUnit P_B := (Matrix.isUnit_iff_isUnit_det P_B).mpr hPB_det_ne.isUnit
  let instInvB : Invertible P_B := hPB_unit.invertible
  let xμ : K := ι (X - C μ₁)
  have hxμ_ne : xμ ≠ 0 := by
    intro h0
    exact (Polynomial.monic_X_sub_C μ₁).ne_zero
      (IsFractionRing.injective ℝ[X] K (h0.trans (map_zero ι).symm))
  let Dμ : Matrix Unit Unit K := Matrix.of fun _ _ ↦ xμ
  let Dμ_inv : Matrix Unit Unit K := Matrix.of fun _ _ ↦ xμ⁻¹
  let instInvμ : Invertible Dμ :=
    { invOf := Dμ_inv
      invOf_mul_self := by
        ext ⟨⟩ ⟨⟩
        simp only [Dμ, Dμ_inv, Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply,
          Matrix.one_apply_eq]
        exact inv_mul_cancel₀ hxμ_ne
      mul_invOf_self := by
        ext ⟨⟩ ⟨⟩
        simp only [Dμ, Dμ_inv, Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply,
          Matrix.one_apply_eq]
        exact mul_inv_cancel₀ hxμ_ne }
  let uK : W → K := fun w ↦ ι (C (u w))
  have hPB_mul_u : P_B *ᵥ uK = xμ • uK := by
    ext w
    simp only [P_B, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.charmatrix_apply,
      Matrix.diagonal_apply, uK, Pi.smul_apply, smul_eq_mul, xμ]
    have hrow := congr_fun hu_eig w
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
    have hsum : (∑ j : W, ι ((if w = j then X else 0) - C (B w j)) * ι (C (u j))) =
        ι (X * C (u w) - C (∑ j : W, B w j * u j)) := by
      have hprod : ∀ j : W, ι ((if w = j then X else 0) - C (B w j)) * ι (C (u j)) =
          ι (((if w = j then X else 0) - C (B w j)) * C (u j)) := fun j ↦ (map_mul ι _ _).symm
      simp_rw [hprod, ← map_sum ι]
      congr 1
      have h1 : (∑ j : W, ((if w = j then (X : ℝ[X]) else 0) - C (B w j)) * C (u j)) =
          (∑ j : W, if w = j then X * C (u j) else 0) - ∑ j : W, C (B w j * u j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs
        · rw [C_mul]
          ring
        · rw [C_mul]
          ring
      rw [h1, map_sum]
      simp
    rw [hsum, hrow, ← map_mul]
    congr 1
    rw [C_mul]
    ring
  have hinv_u : instInvB.invOf *ᵥ uK = xμ⁻¹ • uK := by
    have h1 : instInvB.invOf *ᵥ (P_B *ᵥ uK) = uK := by
      rw [Matrix.mulVec_mulVec, instInvB.invOf_mul_self, Matrix.one_mulVec]
    rw [hPB_mul_u, Matrix.mulVec_smul] at h1
    calc
      instInvB.invOf *ᵥ uK = (xμ⁻¹ * xμ) • (instInvB.invOf *ᵥ uK) := by
        rw [inv_mul_cancel₀ hxμ_ne, one_smul]
      _ = xμ⁻¹ • (xμ • (instInvB.invOf *ᵥ uK)) := mul_smul _ _ _
      _ = xμ⁻¹ • uK := by rw [h1]
  let B₁₂ : Matrix U₀ W K := Matrix.of fun i j ↦ -ι (C (b i * u j))
  let B₂₁ : Matrix W U₀ K := Matrix.of fun i j ↦ -ι (C (u i * b j))
  let b₁₂ : Matrix U₀ Unit K := Matrix.of fun i _ ↦ -ι (C (b i))
  let b₂₁ : Matrix Unit U₀ K := Matrix.of fun _ j ↦ -ι (C (b j))
  have hC_map : C_mat.charmatrix.map ι = Matrix.fromBlocks P₁ B₁₂ B₂₁ P_B := by
    ext x y
    rcases x with i | w
    · rcases y with j | w'
      · simp [C_mat, smigocBlockMatrix, P₁, Matrix.charmatrix, Matrix.diagonal_apply]
      · simp [C_mat, smigocBlockMatrix, B₁₂, Matrix.charmatrix]
    · rcases y with j | w'
      · simp [C_mat, smigocBlockMatrix, B₂₁, Matrix.charmatrix]
      · simp [C_mat, smigocBlockMatrix, P_B, Matrix.charmatrix, Matrix.diagonal_apply]
  have hA_map : A_mat.charmatrix.map ι = Matrix.fromBlocks P₁ b₁₂ b₂₁ Dμ := by
    ext x y
    rcases x with i | ⟨⟩
    · rcases y with j | ⟨⟩
      · simp [A_mat, P₁, Matrix.charmatrix, Matrix.diagonal_apply]
      · simp [A_mat, b₁₂, Matrix.charmatrix]
    · rcases y with j | ⟨⟩
      · simp [A_mat, b₂₁, Matrix.charmatrix]
      · simp [A_mat, Dμ, xμ, Matrix.charmatrix]
  have htriple : B₁₂ * instInvB.invOf * B₂₁ = b₁₂ * Dμ_inv * b₂₁ := by
    ext i j
    have h_lhs : (B₁₂ * instInvB.invOf * B₂₁) i j =
        ι (C (b i)) * ι (C (b j)) * (uK ⬝ᵥ (instInvB.invOf *ᵥ uK)) := by
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, B₁₂, B₂₁, Matrix.of_apply, map_mul, Matrix.mulVec,
        dotProduct, uK]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← mul_assoc (ι (C (b i)) * ι (C (b j))), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      ring
    rw [h_lhs, hinv_u]
    have hdot_uK : uK ⬝ᵥ (xμ⁻¹ • uK) = xμ⁻¹ := by
      have hpull : uK ⬝ᵥ (xμ⁻¹ • uK) = xμ⁻¹ * (uK ⬝ᵥ uK) := by
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        ring
      have h1 : uK ⬝ᵥ uK = 1 := by
        calc
          uK ⬝ᵥ uK = ∑ w : W, ι (C (u w * u w)) := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            simp [uK]
          _ = ι (C (∑ w : W, u w * u w)) := by rw [← map_sum ι, ← map_sum C]
          _ = 1 := by rw [show (∑ w : W, u w * u w) = 1 from hu_norm, map_one, map_one]
      rw [hpull, h1, mul_one]
    rw [hdot_uK]
    simp only [b₁₂, Dμ_inv, b₂₁, Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply]
    ring
  rw [hC_map, hA_map,
    @Matrix.det_fromBlocks₂₂ _ _ _ _ _ _ _ _ P₁ B₁₂ B₂₁ P_B instInvB,
    @Matrix.det_fromBlocks₂₂ _ _ _ _ _ _ _ _ P₁ b₁₂ b₂₁ Dμ instInvμ]
  have hdetDμ : Dμ.det = xμ := by
    rw [Matrix.det_unique]
    rfl
  change xμ * (P_B.det * (P₁ - B₁₂ * instInvB.invOf * B₂₁).det) =
    (Dμ.det * (P₁ - b₁₂ * Dμ_inv * b₂₁).det) * P_B.det
  rw [htriple, hdetDμ]
  ring

/-- **Lemma 2 (`\label{smi1}`, Šmigoc's Gluing Lemma)**: if $B$ has unit eigenvector $\mathbf{u}$
($\mathbf{u}^T \mathbf{u} = 1$) for eigenvalue $\mu_1$, and
$A = \begin{bmatrix} A_1 & \mathbf{b} \\ \mathbf{b}^T & \mu_1 \end{bmatrix}$, then
$C = \begin{bmatrix} A_1 & \mathbf{b}\mathbf{u}^T \\ \mathbf{u}\mathbf{b}^T & B \end{bmatrix}$
satisfies $\sigma(C) = \sigma(A) + (\sigma(B).\mathrm{erase}\;\mu_1)$. -/
theorem symmSpectrum_smigocBlockMatrix {U₀ W : Type*} [Fintype U₀] [DecidableEq U₀]
    [Fintype W] [DecidableEq W] (A₁ : Matrix U₀ U₀ ℝ) (b : U₀ → ℝ) (μ₁ : ℝ)
    (B : Matrix W W ℝ) (u : W → ℝ) (hu_norm : u ⬝ᵥ u = 1) (hu_eig : B *ᵥ u = μ₁ • u) :
    symmSpectrum (smigocBlockMatrix A₁ b u B) =
      symmSpectrum (Matrix.fromBlocks A₁ (Matrix.of fun i (_ : Unit) ↦ b i)
        (Matrix.of fun (_ : Unit) j ↦ b j) (Matrix.of fun _ _ ↦ μ₁)) +
        (symmSpectrum B).erase μ₁ := by
  let A_mat : Matrix (U₀ ⊕ Unit) (U₀ ⊕ Unit) ℝ :=
    Matrix.fromBlocks A₁ (Matrix.of fun i _ ↦ b i) (Matrix.of fun _ j ↦ b j)
      (Matrix.of fun _ _ ↦ μ₁)
  let C_mat : Matrix (U₀ ⊕ W) (U₀ ⊕ W) ℝ := smigocBlockMatrix A₁ b u B
  have hpoly := charpoly_mul_smigocBlockMatrix A₁ b μ₁ B u hu_norm hu_eig
  have hne_lhs : (X - C μ₁) * C_mat.charpoly ≠ 0 :=
    mul_ne_zero (Polynomial.monic_X_sub_C μ₁).ne_zero (Matrix.charpoly_monic C_mat).ne_zero
  have hne_rhs : A_mat.charpoly * B.charpoly ≠ 0 :=
    mul_ne_zero (Matrix.charpoly_monic A_mat).ne_zero (Matrix.charpoly_monic B).ne_zero
  have hroots : ((X - C μ₁) * C_mat.charpoly).roots = (A_mat.charpoly * B.charpoly).roots :=
    congrArg Polynomial.roots hpoly
  rw [Polynomial.roots_mul hne_lhs, Polynomial.roots_X_sub_C,
    Polynomial.roots_mul hne_rhs] at hroots
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0, zero_dotProduct] at hu_norm
    exact zero_ne_one hu_norm
  have hμ_mem : μ₁ ∈ B.charpoly.roots := by
    rw [Polynomial.mem_roots (Matrix.charpoly_monic B).ne_zero, Polynomial.IsRoot.def,
      Matrix.eval_charpoly]
    have hzero : (Matrix.scalar W μ₁ - B) *ᵥ u = 0 := by
      rw [Matrix.sub_mulVec, hu_eig]
      ext w
      simp [Matrix.scalar_apply]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu_ne, hzero⟩
  have herase : {μ₁} + (B.charpoly.roots.erase μ₁) = B.charpoly.roots := by
    rw [Multiset.singleton_add, Multiset.cons_erase hμ_mem]
  have hsum : {μ₁} + C_mat.charpoly.roots =
      {μ₁} + (A_mat.charpoly.roots + B.charpoly.roots.erase μ₁) := by
    calc
      {μ₁} + C_mat.charpoly.roots = A_mat.charpoly.roots + B.charpoly.roots := hroots
      _ = A_mat.charpoly.roots + ({μ₁} + B.charpoly.roots.erase μ₁) := by rw [herase]
      _ = {μ₁} + (A_mat.charpoly.roots + B.charpoly.roots.erase μ₁) := by ac_rfl
  exact add_left_cancel hsum

end Papers.arxiv_2303_09739

end
