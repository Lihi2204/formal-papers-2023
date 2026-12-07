/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Balla, Eero Räty, Benny Sudakov,
   István Tomon, "Note on the second eigenvalue of regular graphs", arXiv:2311.07629,
   https://arxiv.org/abs/2311.07629v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralSDP
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2311_07629.SpectralMoments

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Schur Product Matrix Inequality and Third-Regime Eigenvalue Bound

This module formalizes the positive-semidefinite matrix construction
`M = (1 - α) I - β A + α J`, its entrywise Hadamard square `M ⊙ M` via the Schur product theorem,
the spectral evaluation of `M ⊙ M` on the least adjacency eigenvector, and the resulting lower bound
`λ_2 ≥ (ε / 4)^{1/3} d^{1/3} - 1` for `1 ≤ d ≤ (1/2 - ε) n` from Section 2 of Balla, Räty,
Sudakov, and Tomon (*Note on the second eigenvalue of regular graphs*, `arXiv:2311.07629v2`).

## Main declarations

- **All-ones matrix & Schur test matrix**:
  `Papers.arxiv_2311_07629.allOnesMatrix`,
  `Papers.arxiv_2311_07629.allOnesMatrix_def`,
  `Papers.arxiv_2311_07629.allOnesMatrix_apply`,
  `Papers.arxiv_2311_07629.schurTestMatrix`,
  `Papers.arxiv_2311_07629.schurTestMatrix_def`,
  `Papers.arxiv_2311_07629.schurTestMatrix_apply`,
  `Papers.arxiv_2311_07629.isSymm_schurTestMatrix`,
  `Papers.arxiv_2311_07629.hadamard_schurTestMatrix_self`.
- **Rayleigh bound on mean-zero vectors & positive semidefiniteness**:
  `Papers.arxiv_2311_07629.dotProduct_adjMatrix_mulVec_le_of_sum_eq_zero`,
  `Papers.arxiv_2311_07629.posSemidef_schurTestMatrix`,
  `Papers.arxiv_2311_07629.posSemidef_hadamard_schurTestMatrix`.
- **Spectral action of `M ⊙ M` and third-regime eigenvalue bound**:
  `Papers.arxiv_2311_07629.hadamard_schurTestMatrix_mulVec_one`,
  `Papers.arxiv_2311_07629.hadamard_schurTestMatrix_mulVec_eigenvector`,
  `Papers.arxiv_2311_07629.two_mul_eps_mul_abs_last_le_sq`,
  `Papers.arxiv_2311_07629.eps_mul_degree_div_two_le_one_add_cube`,
  `Papers.arxiv_2311_07629.second_eigenvalue_ge_of_le_half_sub_eps`.

## Source correspondence

Corresponds to the Schur-product argument at the end of Section 2 (lines 175–190) of
`arXiv:2311.07629v2`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset Matrix

namespace Papers.arxiv_2311_07629

/-! ### 1. All-Ones Matrix and Schur Test Matrix -/

section MatrixDefs

variable {V : Type*}

/-- The all-ones matrix `J` on `V` with every entry equal to `1 : ℝ`. -/
def allOnesMatrix (V : Type*) : Matrix V V ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `allOnesMatrix`. -/
theorem allOnesMatrix_def (V : Type*) :
    allOnesMatrix V = Matrix.of fun _ _ ↦ (1 : ℝ) :=
  rfl

/-- Entrywise evaluation of `allOnesMatrix`. -/
@[simp, grind =]
theorem allOnesMatrix_apply (V : Type*) (u v : V) :
    allOnesMatrix V u v = 1 :=
  rfl

/-- The matrix `M = (1 - α) I - β A(G) + α J` used in the Schur-product argument. -/
noncomputable def schurTestMatrix [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α β : ℝ) : Matrix V V ℝ :=
  (1 - α) • (1 : Matrix V V ℝ) - β • G.adjMatrix ℝ + α • allOnesMatrix V

/-- Definitional unfolding of `schurTestMatrix`. -/
theorem schurTestMatrix_def [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α β : ℝ) :
    schurTestMatrix G α β =
      (1 - α) • (1 : Matrix V V ℝ) - β • G.adjMatrix ℝ + α • allOnesMatrix V :=
  rfl

/-- Entrywise evaluation of `schurTestMatrix`. -/
@[simp, grind =]
theorem schurTestMatrix_apply [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α β : ℝ) (u v : V) :
    schurTestMatrix G α β u v =
      (if u = v then 1 - α else 0) - β * (if G.Adj u v then 1 else 0) + α := by
  by_cases huv : u = v <;>
    simp [schurTestMatrix_def, huv, SimpleGraph.adjMatrix_apply, allOnesMatrix_apply]

/-- `schurTestMatrix G α β` is a real symmetric matrix. -/
theorem isSymm_schurTestMatrix [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α β : ℝ) :
    (schurTestMatrix G α β).IsSymm := by
  ext u v
  simp [schurTestMatrix_apply, eq_comm, G.adj_comm]

/-- Entrywise Hadamard square identity:
`M ⊙ M = (1 - α^2) I + (β^2 - 2 α β) A(G) + α^2 J`. -/
theorem hadamard_schurTestMatrix_self [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α β : ℝ) :
    schurTestMatrix G α β ⊙ schurTestMatrix G α β =
      (1 - α ^ 2) • (1 : Matrix V V ℝ) + (β ^ 2 - 2 * α * β) • G.adjMatrix ℝ +
        α ^ 2 • allOnesMatrix V := by
  ext u v
  simp only [Matrix.hadamard_apply, schurTestMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, SimpleGraph.adjMatrix_apply, allOnesMatrix_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, G.loopless.irrefl]
    ring
  · by_cases hadj : G.Adj u v
    · simp only [huv, ↓reduceIte, hadj]
      ring
    · simp only [huv, ↓reduceIte, hadj]
      ring

end MatrixDefs

/-! ### 2. Rayleigh Bound on Mean-Zero Vectors and Positive Semidefiniteness -/

private lemma adjMatrix_mulVec_one_eq_smul {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) :
    G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (d : ℝ) • (1 : V → ℝ) := by
  ext v
  rw [G.adjMatrix_mulVec_one, SimpleGraph.degreeVec_apply, hd v]
  simp

private lemma adjMatrix_mulVec_const {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) (c : ℝ) :
    G.adjMatrix ℝ *ᵥ (fun _ : V ↦ c) = fun _ : V ↦ c * d := by
  ext v
  have h1 := congrFun (adjMatrix_mulVec_one_eq_smul G hd) v
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul] at h1 ⊢
  rw [← Finset.sum_mul, h1, mul_comm]

private lemma allOnesMatrix_mulVec_apply {V : Type*} [Fintype V] (x : V → ℝ) (u : V) :
    (allOnesMatrix V *ᵥ x) u = ∑ v : V, x v := by
  simp [Matrix.mulVec, dotProduct, allOnesMatrix_apply]

section PosSemidefSection

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a `d`-regular graph `G` on `n ≥ 2` vertices, any vector `y : V → ℝ` orthogonal to `1`
(`∑ v, y v = 0`) satisfies `y ⬝ᵥ (A(G) *ᵥ y) ≤ λ_2 * (y ⬝ᵥ y)`. -/
theorem dotProduct_adjMatrix_mulVec_le_of_sum_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) (hcard : 2 ≤ Fintype.card V)
    {y : V → ℝ} (hy : ∑ v : V, y v = 0) :
    y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ G.adjEigenvalues ⟨1, by omega⟩ * (y ⬝ᵥ y) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set lam2 : ℝ := G.adjEigenvalues ⟨1, by omega⟩
  have hlam2_le_d : lam2 ≤ d := by
    calc lam2 = G.adjEigenvalues ⟨1, by omega⟩ := rfl
      _ ≤ G.adjEigenvalues ⟨0, Fintype.card_pos⟩ :=
          G.adjEigenvalues_antitone (Fin.zero_le _)
      _ = d := adjEigenvalues_zero_eq hd
  rcases hlam2_le_d.eq_or_lt with hEq | hLt
  · have hmax := SimpleGraph.dotProduct_mulVec_le_eigenvalues₀_zero G.isSymm_adjMatrix y
    have h0 : G.isHermitian_adjMatrix_real.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = d := by
      rw [← G.adjEigenvalues_def]
      exact adjEigenvalues_zero_eq hd
    rwa [h0, ← hEq] at hmax
  · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
      G.isHermitian_adjMatrix_real.eigenvectorBasis.reindex e.symm
    let yL : EuclideanSpace ℝ V := WithLp.toLp 2 y
    have hb_eig : ∀ i : Fin (Fintype.card V),
        G.adjMatrix ℝ *ᵥ ⇑(b i) = G.adjEigenvalues i • ⇑(b i) := fun i ↦ by
      have hev := G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e i)
      have hbk : (⇑(b i) : V → ℝ) = ⇑(G.isHermitian_adjMatrix_real.eigenvectorBasis (e i)) :=
        congrArg WithLp.ofLp
          (by simp [b] : b i = G.isHermitian_adjMatrix_real.eigenvectorBasis (e i))
      have heig : G.isHermitian_adjMatrix_real.eigenvalues (e i) = G.adjEigenvalues i := by
        rw [G.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
      rw [hbk, hev, heig]
    have h1_ortho : ∀ i : Fin (Fintype.card V), 0 < i.1 →
        (1 : V → ℝ) ⬝ᵥ ⇑(b i) = 0 := by
      intro i hi
      have hne : (d : ℝ) ≠ G.adjEigenvalues i := by
        have hle : G.adjEigenvalues i ≤ lam2 := G.adjEigenvalues_antitone hi
        linarith
      have hcomm : (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ ⇑(b i)) =
          ⇑(b i) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (1 : V → ℝ)) :=
        G.isSymm_adjMatrix.dotProduct_mulVec_comm
      rw [hb_eig i, adjMatrix_mulVec_one_eq_smul G hd, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, dotProduct_comm ⇑(b i) (1 : V → ℝ)] at hcomm
      have hdiff : ((d : ℝ) - G.adjEigenvalues i) * ((1 : V → ℝ) ⬝ᵥ ⇑(b i)) = 0 := by linarith
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
    let onesL : EuclideanSpace ℝ V := WithLp.toLp 2 (1 : V → ℝ)
    have hones_repr : ∀ i : Fin (Fintype.card V), 0 < i.1 → b.repr onesL i = 0 := by
      intro i hi
      rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simpa [onesL, dotProduct_comm] using h1_ortho i hi
    have hy_repr0 : b.repr yL ⟨0, Fintype.card_pos⟩ = 0 := by
      have hinner0 : inner ℝ onesL yL = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        simpa [onesL, yL, dotProduct] using hy
      have hparseval : inner ℝ onesL yL =
          ∑ i : Fin (Fintype.card V), b.repr onesL i * b.repr yL i := by
        rw [← b.repr.inner_map_map onesL yL, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        simp [dotProduct, mul_comm]
      rw [hparseval] at hinner0
      have hsingle : ∑ i : Fin (Fintype.card V), b.repr onesL i * b.repr yL i =
          b.repr onesL ⟨0, Fintype.card_pos⟩ * b.repr yL ⟨0, Fintype.card_pos⟩ := by
        refine Finset.sum_eq_single (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V))
          (fun i _ hine ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
        have hipos : 0 < i.1 := Nat.pos_of_ne_zero fun h0 ↦ hine (Fin.ext h0)
        rw [hones_repr i hipos, zero_mul]
      rw [hsingle] at hinner0
      have hones_norm : b.repr onesL ⟨0, Fintype.card_pos⟩ ≠ 0 := by
        intro hz
        have hnorm_sq : ‖onesL‖ ^ 2 = ∑ i : Fin (Fintype.card V), ‖b.repr onesL i‖ ^ 2 := by
          rw [← LinearIsometryEquiv.norm_map b.repr onesL, EuclideanSpace.norm_sq_eq]
        have hsum_zero : ∑ i : Fin (Fintype.card V), ‖b.repr onesL i‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
          · have hi0 : i = ⟨0, Fintype.card_pos⟩ := Fin.ext h0
            rw [hi0, hz, norm_zero, zero_pow two_ne_zero]
          · rw [hones_repr i hpos, norm_zero, zero_pow two_ne_zero]
        rw [hsum_zero, sq_eq_zero_iff, norm_eq_zero] at hnorm_sq
        obtain ⟨v₀⟩ := ‹Nonempty V›
        have hv₀ := congrArg (fun z : EuclideanSpace ℝ V ↦ z v₀) hnorm_sq
        simp [onesL] at hv₀
      exact (mul_eq_zero.mp hinner0).resolve_left hones_norm
    have hnorm_y : y ⬝ᵥ y = ∑ i : Fin (Fintype.card V), (b.repr yL i) ^ 2 := by
      calc y ⬝ᵥ y = ‖yL‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              simp [yL, dotProduct, Real.norm_eq_abs, sq]
        _ = ‖b.repr yL‖ ^ 2 := (LinearIsometryEquiv.norm_map b.repr yL).symm ▸ rfl
        _ = ∑ i : Fin (Fintype.card V), (b.repr yL i) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              simp [Real.norm_eq_abs, sq_abs]
    have hrepr_A : ∀ i : Fin (Fintype.card V),
        b.repr (Matrix.toEuclideanLin (G.adjMatrix ℝ) yL) i =
          G.adjEigenvalues i * b.repr yL i := fun i ↦ by
      rw [b.repr_apply_apply, b.repr_apply_apply]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply, yL]
      rw [dotProduct_comm, ← G.isSymm_adjMatrix.dotProduct_mulVec_comm, hb_eig i, dotProduct_smul,
        smul_eq_mul]
    have hquad : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) =
        ∑ i : Fin (Fintype.card V), G.adjEigenvalues i * (b.repr yL i) ^ 2 := by
      calc y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) =
            inner ℝ yL (Matrix.toEuclideanLin (G.adjMatrix ℝ) yL) := by
              rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
              rfl
        _ = inner ℝ (b.repr yL) (b.repr (Matrix.toEuclideanLin (G.adjMatrix ℝ) yL)) :=
              (b.repr.inner_map_map _ _).symm
        _ = ∑ i : Fin (Fintype.card V), G.adjEigenvalues i * (b.repr yL i) ^ 2 := by
              rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
              simp only [dotProduct, hrepr_A]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hquad, hnorm_y, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
    · have hi0 : i = ⟨0, Fintype.card_pos⟩ := Fin.ext h0
      rw [hi0, hy_repr0]
      simp
    · exact mul_le_mul_of_nonneg_right (G.adjEigenvalues_antitone hpos) (sq_nonneg _)

/-- For a `d`-regular graph `G` on `n ≥ 2` vertices with `G ≠ ⊤` and `1 ≤ d`, the matrix
`M = (1 - α) I - β A(G) + α J` is positive semidefinite, where `p = d / n`,
`α = p / (λ_2 + p)`, and `β = 1 / (λ_2 + p)`. -/
theorem posSemidef_schurTestMatrix {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hd1 : 1 ≤ d) (hcard : 2 ≤ Fintype.card V) (hne : G ≠ ⊤) :
    let n : ℝ := Fintype.card V
    let p : ℝ := (d : ℝ) / n
    let lam2 : ℝ := G.adjEigenvalues ⟨1, by omega⟩
    let α : ℝ := p / (lam2 + p)
    let β : ℝ := 1 / (lam2 + p)
    (schurTestMatrix G α β).PosSemidef := by
  intro n p lam2 α β
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isSymm_schurTestMatrix G α β).isHermitian, fun x ↦ ?_⟩
  simp only [star_trivial]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hp_pos : 0 < p := div_pos hd_pos hn_pos
  have hlam2_nn : 0 ≤ lam2 := G.adjEigenvalues_one_nonneg_of_ne_top hcard hne
  have hdenom_pos : 0 < lam2 + p := add_pos_of_nonneg_of_pos hlam2_nn hp_pos
  have h1subα : 1 - α = lam2 / (lam2 + p) := by
    dsimp only [α]
    field_simp [hdenom_pos.ne']
    ring
  have h1subα_nn : 0 ≤ 1 - α := by rw [h1subα]; positivity
  have hβ_pos : 0 < β := one_div_pos.mpr hdenom_pos
  have hnα_eq_dβ : n * α = (d : ℝ) * β := by
    dsimp only [α, β, p]
    field_simp [hn_pos.ne', hdenom_pos.ne']
  let c : ℝ := (∑ v : V, x v) / n
  let y : V → ℝ := fun v ↦ x v - c
  have hy_sum : ∑ v : V, y v = 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcn : (Fintype.card V : ℝ) * c = ∑ v : V, x v := by
      dsimp only [c, n]
      exact mul_div_cancel₀ _ hn_pos.ne'
    linarith
  have hx_eq : x = (fun _ ↦ c) + y := by
    ext v
    simp [y]
  have hJc : allOnesMatrix V *ᵥ (fun _ : V ↦ c) = fun _ : V ↦ n * c := by
    ext u
    rw [allOnesMatrix_mulVec_apply]
    simp [n, Finset.sum_const, nsmul_eq_mul]
  have hJy : allOnesMatrix V *ᵥ y = 0 := by
    ext u
    rw [allOnesMatrix_mulVec_apply, hy_sum, Pi.zero_apply]
  have hMc : schurTestMatrix G α β *ᵥ (fun _ : V ↦ c) = fun _ : V ↦ (1 - α) * c := by
    ext u
    simp only [schurTestMatrix_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, adjMatrix_mulVec_const G hd c, hJc, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    calc (1 - α) * c - β * (c * d) + α * (n * c)
        = (1 - α) * c + (n * α - (d : ℝ) * β) * c := by ring
      _ = (1 - α) * c := by rw [hnα_eq_dβ]; ring
  have hMy : schurTestMatrix G α β *ᵥ y = (1 - α) • y - β • (G.adjMatrix ℝ *ᵥ y) := by
    simp only [schurTestMatrix_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hJy, smul_zero, add_zero]
  have hcy : (fun _ : V ↦ c) ⬝ᵥ y = 0 := by
    simp only [dotProduct, ← Finset.mul_sum, hy_sum, mul_zero]
  have hcAy : (fun _ : V ↦ c) ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = 0 := by
    rw [G.isSymm_adjMatrix.dotProduct_mulVec_comm, adjMatrix_mulVec_const G hd c]
    simp only [dotProduct, ← Finset.sum_mul, hy_sum, zero_mul]
  have hyc : y ⬝ᵥ (fun _ : V ↦ (1 - α) * c) = 0 := by
    simp only [dotProduct, ← Finset.sum_mul, hy_sum, zero_mul]
  have hquad_expand : x ⬝ᵥ (schurTestMatrix G α β *ᵥ x) =
      (1 - α) * c ^ 2 * n + ((1 - α) * (y ⬝ᵥ y) - β * (y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y))) := by
    rw [hx_eq, Matrix.mulVec_add, hMc, hMy]
    simp only [add_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hyc, hcy, hcAy]
    have hcc : (fun _ : V ↦ c) ⬝ᵥ (fun _ : V ↦ (1 - α) * c) = (1 - α) * c ^ 2 * n := by
      simp [dotProduct, n, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hcc]
    ring
  have hterm1 : 0 ≤ (1 - α) * c ^ 2 * n := by positivity
  have hray : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ lam2 * (y ⬝ᵥ y) :=
    dotProduct_adjMatrix_mulVec_le_of_sum_eq_zero hd hcard hy_sum
  have hterm2 : 0 ≤ (1 - α) * (y ⬝ᵥ y) - β * (y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) := by
    have hmul : β * (y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) ≤ β * (lam2 * (y ⬝ᵥ y)) :=
      mul_le_mul_of_nonneg_left hray hβ_pos.le
    have hβlam2 : β * lam2 = 1 - α := by
      rw [h1subα]
      dsimp only [β]
      ring
    have hmul' : β * (y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) ≤ (1 - α) * (y ⬝ᵥ y) := by
      rw [← hβlam2, mul_assoc]
      exact hmul
    linarith
  linarith

/-- By the Schur product theorem (`Matrix.PosSemidef.hadamard`), the entrywise square
`M ⊙ M` is positive semidefinite. -/
theorem posSemidef_hadamard_schurTestMatrix {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hd1 : 1 ≤ d) (hcard : 2 ≤ Fintype.card V) (hne : G ≠ ⊤) :
    let n : ℝ := Fintype.card V
    let p : ℝ := (d : ℝ) / n
    let lam2 : ℝ := G.adjEigenvalues ⟨1, by omega⟩
    let α : ℝ := p / (lam2 + p)
    let β : ℝ := 1 / (lam2 + p)
    (schurTestMatrix G α β ⊙ schurTestMatrix G α β).PosSemidef :=
  (posSemidef_schurTestMatrix hd hd1 hcard hne).hadamard
    (posSemidef_schurTestMatrix hd hd1 hcard hne)

end PosSemidefSection

/-! ### 3. Spectral Action of `M ⊙ M` and Third-Regime Eigenvalue Bound -/

section ThirdRegimeBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Eigenvalue `η_1` of `M ⊙ M` on the all-ones vector `1`:
`(M ⊙ M) *ᵥ 1 = (1 + (p * (1 - p) * n - p^2) / (λ_2 + p)^2) • 1`. -/
theorem hadamard_schurTestMatrix_mulVec_one [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) {lam2 : ℝ}
    (hdenom : lam2 + (d : ℝ) / Fintype.card V ≠ 0) :
    let n : ℝ := Fintype.card V
    let p : ℝ := (d : ℝ) / n
    let α : ℝ := p / (lam2 + p)
    let β : ℝ := 1 / (lam2 + p)
    (schurTestMatrix G α β ⊙ schurTestMatrix G α β) *ᵥ (1 : V → ℝ) =
      (1 + (p * (1 - p) * n - p ^ 2) / (lam2 + p) ^ 2) • (1 : V → ℝ) := by
  intro n p α β
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  rw [hadamard_schurTestMatrix_self]
  ext u
  have hJu : (allOnesMatrix V *ᵥ (1 : V → ℝ)) u = n := by
    rw [allOnesMatrix_mulVec_apply]
    simp [n]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    adjMatrix_mulVec_one_eq_smul G hd, hJu, Pi.add_apply, Pi.smul_apply, Pi.one_apply,
    smul_eq_mul, mul_one]
  have hd_eq : (d : ℝ) = p * n := by
    dsimp only [p]
    exact (div_mul_cancel₀ (d : ℝ) hn_pos.ne').symm
  rw [hd_eq]
  dsimp only [α, β]
  have hp_denom : lam2 + p ≠ 0 := hdenom
  field_simp [hp_denom]
  ring

/-- Eigenvalue `η_i` of `M ⊙ M` on any eigenvector `u` of `A(G)` orthogonal to `1`:
`(M ⊙ M) *ᵥ u = (1 + ((1 - 2 * p) * θ - p^2) / (λ_2 + p)^2) • u`. -/
theorem hadamard_schurTestMatrix_mulVec_eigenvector {G : SimpleGraph V} [DecidableRel G.Adj]
    {p lam2 θ : ℝ} (hdenom : lam2 + p ≠ 0) {u : V → ℝ}
    (hu_eig : G.adjMatrix ℝ *ᵥ u = θ • u) (hu_sum : ∑ v : V, u v = 0) :
    let α : ℝ := p / (lam2 + p)
    let β : ℝ := 1 / (lam2 + p)
    (schurTestMatrix G α β ⊙ schurTestMatrix G α β) *ᵥ u =
      (1 + ((1 - 2 * p) * θ - p ^ 2) / (lam2 + p) ^ 2) • u := by
  intro α β
  rw [hadamard_schurTestMatrix_self]
  ext v
  have hJu : (allOnesMatrix V *ᵥ u) v = 0 := by
    rw [allOnesMatrix_mulVec_apply, hu_sum]
  have hAu : (G.adjMatrix ℝ *ᵥ u) v = θ * u v := by
    simpa using congrFun hu_eig v
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAu, hJu, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_zero, add_zero]
  dsimp only [α, β]
  field_simp [hdenom]
  ring

private lemma exists_unit_last_eigenvector [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) (hd1 : 1 ≤ d) :
    let lamN := G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    ∃ u : V → ℝ, u ⬝ᵥ u = 1 ∧ G.adjMatrix ℝ *ᵥ u = lamN • u ∧ ∑ v : V, u v = 0 := by
  intro lamN
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let u : V → ℝ := ⇑(G.isHermitian_adjMatrix_real.eigenvectorBasis (e last))
  have hu_dot : u ⬝ᵥ u = 1 := by
    have hsq := congrArg (· ^ 2)
      (G.isHermitian_adjMatrix_real.eigenvectorBasis.norm_eq_one (e last))
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      one_pow] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    simpa only [u, dotProduct, sq] using hsq
  have hu_eig : G.adjMatrix ℝ *ᵥ u = lamN • u := by
    have hev := G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e last)
    have heig : G.isHermitian_adjMatrix_real.eigenvalues (e last) = lamN := by
      simp only [lamN, last]
      rw [G.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
    rwa [heig] at hev
  have hu_sum : ∑ v : V, u v = 0 := by
    have hlamN_neg : lamN < 0 := adjEigenvalues_last_neg hd hd1
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hne : (d : ℝ) ≠ lamN := by linarith
    have hcomm : (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) = u ⬝ᵥ (G.adjMatrix ℝ *ᵥ (1 : V → ℝ)) :=
      G.isSymm_adjMatrix.dotProduct_mulVec_comm
    rw [hu_eig, adjMatrix_mulVec_one_eq_smul G hd, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, dotProduct_comm u (1 : V → ℝ)] at hcomm
    have hdiff : ((d : ℝ) - lamN) * ((1 : V → ℝ) ⬝ᵥ u) = 0 := by linarith
    have hdot0 : (1 : V → ℝ) ⬝ᵥ u = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
    simpa [dotProduct] using hdot0
  exact ⟨u, hu_dot, hu_eig, hu_sum⟩

/-- From positive semidefiniteness of `M ⊙ M` and `d ≤ (1/2 - ε) n`, we obtain
`2 * ε * |λ_n| ≤ (λ_2 + p)^2`. -/
theorem two_mul_eps_mul_abs_last_le_sq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hd1 : 1 ≤ d) (hcard : 2 ≤ Fintype.card V)
    {ε : ℝ} (hε : 0 < ε) (hdeps : (d : ℝ) ≤ (1 / 2 - ε) * Fintype.card V) :
    let n : ℝ := Fintype.card V
    let p : ℝ := (d : ℝ) / n
    let lam2 : ℝ := G.adjEigenvalues ⟨1, by omega⟩
    let lamN : ℝ := G.adjEigenvalues ⟨Fintype.card V - 1, by omega⟩
    2 * ε * |lamN| ≤ (lam2 + p) ^ 2 := by
  intro n p lam2 lamN
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hp_pos : 0 < p := div_pos hd_pos hn_pos
  have h2dn_lt : 2 * d < Fintype.card V := by
    have hεn : 0 < ε * n := mul_pos hε hn_pos
    have hcast : ((2 * d : ℕ) : ℝ) < (Fintype.card V : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_lt.mp hcast
  have hne : G ≠ ⊤ := ne_top_of_isRegularOfDegree_lt hd (by omega)
  have hlam2_nn : 0 ≤ lam2 := G.adjEigenvalues_one_nonneg_of_ne_top hcard hne
  have hdenom_pos : 0 < lam2 + p := add_pos_of_nonneg_of_pos hlam2_nn hp_pos
  obtain ⟨u, hu_dot, hu_eig, hu_sum⟩ := exists_unit_last_eigenvector hd hd1
  have hpsd := posSemidef_hadamard_schurTestMatrix hd hd1 hcard hne
  have hray : 0 ≤ u ⬝ᵥ ((schurTestMatrix G (p / (lam2 + p)) (1 / (lam2 + p)) ⊙
      schurTestMatrix G (p / (lam2 + p)) (1 / (lam2 + p))) *ᵥ u) := by
    simpa using hpsd.dotProduct_mulVec_nonneg u
  rw [hadamard_schurTestMatrix_mulVec_eigenvector hdenom_pos.ne' hu_eig hu_sum,
    dotProduct_smul, smul_eq_mul, hu_dot, mul_one] at hray
  have hmul_pos : 0 ≤ (lam2 + p) ^ 2 *
      (1 + ((1 - 2 * p) * lamN - p ^ 2) / (lam2 + p) ^ 2) :=
    mul_nonneg (sq_nonneg _) hray
  have hclear : (lam2 + p) ^ 2 *
      (1 + ((1 - 2 * p) * lamN - p ^ 2) / (lam2 + p) ^ 2) =
      (lam2 + p) ^ 2 + (1 - 2 * p) * lamN - p ^ 2 := by
    field_simp [hdenom_pos.ne']
    ring
  rw [hclear] at hmul_pos
  have hlamN_neg : lamN < 0 := adjEigenvalues_last_neg hd hd1
  have habs_lamN : |lamN| = -lamN := abs_of_neg hlamN_neg
  have hsq_ge : (1 - 2 * p) * |lamN| + p ^ 2 ≤ (lam2 + p) ^ 2 := by
    rw [habs_lamN]
    linarith
  have h1sub2p : 2 * ε ≤ 1 - 2 * p := by
    have hp_le : p ≤ 1 / 2 - ε := by
      dsimp only [p]
      rw [div_le_iff₀ hn_pos]
      exact hdeps
    linarith
  have hmul_eps : 2 * ε * |lamN| ≤ (1 - 2 * p) * |lamN| :=
    mul_le_mul_of_nonneg_right h1sub2p (abs_nonneg _)
  have hp2_nn : 0 ≤ p ^ 2 := sq_nonneg p
  linarith

/-- Combining the Schur-product inequality with `one_add_second_eigenvalue_mul_abs_last_ge`
yields `(ε * d) / 2 ≤ (1 + λ_2)^3`. -/
theorem eps_mul_degree_div_two_le_one_add_cube {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hd1 : 1 ≤ d) (hcard : 2 ≤ Fintype.card V)
    {ε : ℝ} (hε : 0 < ε) (hdeps : (d : ℝ) ≤ (1 / 2 - ε) * Fintype.card V) :
    let lam2 : ℝ := G.adjEigenvalues ⟨1, by omega⟩
    ε * (d : ℝ) / 2 ≤ (1 + lam2) ^ 3 := by
  intro lam2
  let n : ℝ := Fintype.card V
  let p : ℝ := (d : ℝ) / n
  let lamN : ℝ := G.adjEigenvalues ⟨Fintype.card V - 1, by omega⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have h2dn_lt : 2 * d < Fintype.card V := by
    have hεn : 0 < ε * n := mul_pos hε hn_pos
    have hcast : ((2 * d : ℕ) : ℝ) < (Fintype.card V : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_lt.mp hcast
  have hne : G ≠ ⊤ := ne_top_of_isRegularOfDegree_lt hd (by omega)
  have hlam2_nn : 0 ≤ lam2 := G.adjEigenvalues_one_nonneg_of_ne_top hcard hne
  have h1lam2_pos : 0 < 1 + lam2 := by linarith
  have hp_le_one : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one hn_pos]
    have h2dr : 2 * (d : ℝ) < n := by
      have hcast : ((2 * d : ℕ) : ℝ) < n := Nat.cast_lt.mpr h2dn_lt
      push_cast at hcast
      exact hcast
    linarith
  have hlam2p_nn : 0 ≤ lam2 + p := by
    have hp_pos : 0 < p := div_pos hd_pos hn_pos
    linarith
  have hlam2p_le : lam2 + p ≤ 1 + lam2 := by linarith
  have hsq_le : (lam2 + p) ^ 2 ≤ (1 + lam2) ^ 2 :=
    pow_le_pow_left₀ hlam2p_nn hlam2p_le 2
  have hschur := two_mul_eps_mul_abs_last_le_sq hd hd1 hcard hε hdeps
  change 2 * ε * |lamN| ≤ (lam2 + p) ^ 2 at hschur
  have hprod := one_add_second_eigenvalue_mul_abs_last_ge hd hd1 hcard hne h2dn_lt.le
  change (d : ℝ) / 4 ≤ (1 + lam2) * |lamN| at hprod
  calc ε * (d : ℝ) / 2
      = 2 * ε * ((d : ℝ) / 4) := by ring
    _ ≤ 2 * ε * ((1 + lam2) * |lamN|) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (1 + lam2) * (2 * ε * |lamN|) := by ring
    _ ≤ (1 + lam2) * (lam2 + p) ^ 2 :=
        mul_le_mul_of_nonneg_left hschur h1lam2_pos.le
    _ ≤ (1 + lam2) * (1 + lam2) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le h1lam2_pos.le
    _ = (1 + lam2) ^ 3 := by ring

/-- **Third-regime lower bound**: for any `d`-regular graph `G` on `n ≥ 2` vertices with `1 ≤ d`,
`ε > 0`, and `d ≤ (1 / 2 - ε) * n`,
`(ε / 4)^{1/3} * d^{1/3} - 1 ≤ λ_2`. -/
theorem second_eigenvalue_ge_of_le_half_sub_eps {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hd1 : 1 ≤ d) (hcard : 2 ≤ Fintype.card V)
    {ε : ℝ} (hε : 0 < ε) (hdeps : (d : ℝ) ≤ (1 / 2 - ε) * Fintype.card V) :
    (ε / 4) ^ ((1 : ℝ) / 3) * (d : ℝ) ^ ((1 : ℝ) / 3) - 1 ≤
      G.adjEigenvalues ⟨1, by omega⟩ := by
  set lam2 : ℝ := G.adjEigenvalues ⟨1, by omega⟩
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have h2dn_lt : 2 * d < Fintype.card V := by
    have hεn : 0 < ε * (Fintype.card V : ℝ) := mul_pos hε hn_pos
    have hcast : ((2 * d : ℕ) : ℝ) < (Fintype.card V : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_lt.mp hcast
  have hne : G ≠ ⊤ := ne_top_of_isRegularOfDegree_lt hd (by omega)
  have hlam2_nn : 0 ≤ lam2 := G.adjEigenvalues_one_nonneg_of_ne_top hcard hne
  have h1lam2_nn : 0 ≤ 1 + lam2 := by linarith
  have hcube := eps_mul_degree_div_two_le_one_add_cube hd hd1 hcard hε hdeps
  change ε * (d : ℝ) / 2 ≤ (1 + lam2) ^ 3 at hcube
  have hquarter_le : (ε / 4) * (d : ℝ) ≤ (1 + lam2) ^ 3 := by
    have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h1 : (ε / 4) * (d : ℝ) ≤ ε * (d : ℝ) / 2 := by nlinarith
    exact h1.trans hcube
  have hrpow := Real.rpow_le_rpow (by positivity) hquarter_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg d),
    ← Real.rpow_natCast (1 + lam2) 3, ← Real.rpow_mul h1lam2_nn] at hrpow
  norm_num at hrpow
  linarith

end ThirdRegimeBound

end Papers.arxiv_2311_07629
