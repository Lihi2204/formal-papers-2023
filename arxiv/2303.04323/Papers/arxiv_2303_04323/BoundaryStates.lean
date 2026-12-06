module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuaifeng Li, Yasuhiro Miyazawa, Koshiro Yamaguchi, Panayotis G. Kevrekidis, and Jinkyu Yang,
"Geometry-informed dynamic mode decomposition in origami dynamics", arXiv:2303.04323 (v1),
https://arxiv.org/abs/2303.04323v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.KrylovBogoliubov
public import Papers.arxiv_2303_04323.TopologicalChain

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Positivity

/-!
# Finite Truncated Alternating-Chirality Kresling Chain and Boundary-State Foundations

This module formalizes the foundational finite-chain constructions of Section III (,
Fig. 2(c)–(d)) of Li, Miyazawa, Yamaguchi, Kevrekidis, and Yang (`arXiv:2303.04323v1`) for a
finite truncated alternating-chirality Kresling origami chain with `2 L` separators (`4 L` degrees
of freedom) and fixed end walls:

1. **Truncated Chain Dynamical Matrix**: explicit `4 L × 4 L` real symmetric dynamical matrix
   `truncatedChainMat c L` built as the sum of the two `β`-chirality end-wall springs and `2 L - 1`
   alternating `α`/`β` interior cell springs, together with symmetry, exact cell-sum quadratic form,
   and positive semidefiniteness.
2. **Spatial Inversion (Parity) Symmetry & Even/Odd Reduction**: parity involution `parityEquiv L`
   exchanging separator `i` with `2 L - 1 - i`, invariance of `truncatedChainMat c L`, and exact
   isometric block reduction to the `2 L × 2 L` symmetric matrices `evenParityMat c L` and
   `oddParityMat c L` with orthogonal eigenvector lifting.
3. **Single-Cell Stiff/Soft Spectral Decomposition & Concrete `paperChain` Bounds**: exact
   orthonormal stiff/soft eigendecomposition, Parseval identity, spectral action, and overlap
   identities of `cellDynMat c (±1)`, together with certified numerical bounds on `paperChain`
   (`λ_soft < 8600`, `λ_stiff > 833000`, `|e_+ · e_-| < 9 / 100`).

Bulk-band separation (`< 19000` and `> 1515000`), Krylov–Bogoliubov existence of two orthogonal
in-gap boundary modes in `[760000, 925000]`, the complete `64`-mode classification at `L = 16`,
and spatial localization on the end separators `{0, 2 L - 1}` are formalized downstream in
`Papers.arxiv_2303_04323.BoundarySpectrum`.

All results are proved under standard Lean axioms.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2303_04323

/-! ### Section 1: Single-Cell and Finite Truncated Chain Dynamical Matrices -/

section TruncatedChain

/-- Mass-normalized `2 × 2` single-cell dynamical matrix of a Kresling unit cell with chirality
sign `sgn` (`sgn = 1` for `α`-chirality, `sgn = -1` for `β`-chirality). -/
@[expose] noncomputable def cellDynMat (c : AlternatingChainParams) (sgn : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![c.κ₁ / c.m, sgn * c.γ / Real.sqrt (c.m * c.j);
     sgn * c.γ / Real.sqrt (c.m * c.j), c.κ₂ / c.j]

/-- Definitional unfolding of `cellDynMat`. -/
theorem cellDynMat_def (c : AlternatingChainParams) (sgn : ℝ) :
    cellDynMat c sgn =
      !![c.κ₁ / c.m, sgn * c.γ / Real.sqrt (c.m * c.j);
         sgn * c.γ / Real.sqrt (c.m * c.j), c.κ₂ / c.j] := rfl

/-- Chirality sign of interior bond `b` (`+1` for even `b`, `-1` for odd `b`). -/
@[expose] def bondSgn (b : ℕ) : ℝ :=
  if Even b then 1 else -1

/-- Definitional unfolding of `bondSgn`. -/
theorem bondSgn_def (b : ℕ) : bondSgn b = if Even b then 1 else -1 := rfl

/-- The interior bond sign at bond `0` is `+1` (`α`-chirality). -/
@[simp] theorem bondSgn_zero : bondSgn 0 = 1 := by
  rw [bondSgn_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨0, rfl⟩ h

/-- The interior bond sign at bond `1` is `-1` (`β`-chirality). -/
@[simp] theorem bondSgn_one : bondSgn 1 = -1 := by
  rw [bondSgn_def]
  split_ifs with h
  · rcases h with ⟨k, hk⟩
    omega
  · rfl

/-- Every interior bond sign satisfies `bondSgn b ^ 2 = 1`. -/
theorem bondSgn_sq (b : ℕ) : bondSgn b ^ 2 = 1 := by
  rw [bondSgn_def]
  split_ifs <;> norm_num

/-- Single-site `2 × 2` block matrix placed at separator `k`. -/
@[expose] def siteBlockMat {N : ℕ} (k : Fin N) (D : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  fun p q ↦ if p.1 = k ∧ q.1 = k then D p.2 q.2 else 0

/-- Two-site bond stiffness matrix coupling separators `k` and `l` via `D` on `(x_k - x_l)`. -/
@[expose] def bondBlockMat {N : ℕ} (k l : Fin N) (D : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  fun p q ↦
    ((if p.1 = k then (1 : ℝ) else 0) - (if p.1 = l then (1 : ℝ) else 0)) *
      ((if q.1 = k then (1 : ℝ) else 0) - (if q.1 = l then (1 : ℝ) else 0)) * D p.2 q.2

/-- Mass-normalized `4 L × 4 L` real dynamical matrix of the finite truncated alternating-chirality
Kresling chain with `2 L` separators and fixed end walls (`β`-chirality end walls at sites `0` and
`2 L - 1`, and `2 L - 1` alternating `α`/`β` interior bonds). -/
noncomputable def truncatedChainMat (c : AlternatingChainParams) (L : ℕ) :
    Matrix (Fin (2 * L) × Fin 2) (Fin (2 * L) × Fin 2) ℝ :=
  if hL : 0 < L then
    siteBlockMat (⟨0, by omega⟩ : Fin (2 * L)) (cellDynMat c (-1)) +
      (∑ b : Fin (2 * L - 1),
        bondBlockMat (⟨b.1, by omega⟩ : Fin (2 * L)) (⟨b.1 + 1, by omega⟩ : Fin (2 * L))
          (cellDynMat c (bondSgn b.1))) +
      siteBlockMat (⟨2 * L - 1, by omega⟩ : Fin (2 * L)) (cellDynMat c (-1))
  else 0

/-- Definitional unfolding of `truncatedChainMat` for `0 < L`. -/
theorem truncatedChainMat_of_pos (c : AlternatingChainParams) {L : ℕ} (hL : 0 < L) :
    truncatedChainMat c L =
      siteBlockMat (⟨0, by omega⟩ : Fin (2 * L)) (cellDynMat c (-1)) +
        (∑ b : Fin (2 * L - 1),
          bondBlockMat (⟨b.1, by omega⟩ : Fin (2 * L)) (⟨b.1 + 1, by omega⟩ : Fin (2 * L))
            (cellDynMat c (bondSgn b.1))) +
        siteBlockMat (⟨2 * L - 1, by omega⟩ : Fin (2 * L)) (cellDynMat c (-1)) := by
  have _ := c.m
  unfold truncatedChainMat
  split_ifs
  rfl

/-- `cellDynMat c sgn` is real symmetric. -/
theorem cellDynMat_isHermitian (c : AlternatingChainParams) (sgn : ℝ) :
    (cellDynMat c sgn).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cellDynMat]

private lemma siteBlockMat_isHermitian {N : ℕ} (k : Fin N) {D : Matrix (Fin 2) (Fin 2) ℝ}
    (hD : D.IsHermitian) : (siteBlockMat k D).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, star_trivial, siteBlockMat]
  split_ifs with h1 h2 h2
  · exact congrFun (congrFun hD p.2) q.2
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h2.2, h2.1⟩ h1
  · rfl

private lemma bondBlockMat_isHermitian {N : ℕ} (k l : Fin N) {D : Matrix (Fin 2) (Fin 2) ℝ}
    (hD : D.IsHermitian) : (bondBlockMat k l D).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, star_trivial, bondBlockMat]
  have hDq : D q.2 p.2 = D p.2 q.2 := congrFun (congrFun hD p.2) q.2
  rw [hDq]
  ring

/-- The finite truncated chain dynamical matrix `truncatedChainMat c L` is real symmetric. -/
theorem truncatedChainMat_isHermitian (c : AlternatingChainParams) (L : ℕ) :
    (truncatedChainMat c L).IsHermitian := by
  by_cases hL : 0 < L
  · rw [truncatedChainMat_of_pos c hL]
    refine ((siteBlockMat_isHermitian _ (cellDynMat_isHermitian c (-1))).add ?_).add
      (siteBlockMat_isHermitian _ (cellDynMat_isHermitian c (-1)))
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun b _ ↦
      bondBlockMat_isHermitian _ _ (cellDynMat_isHermitian c (bondSgn b.1))
  · have hzero : truncatedChainMat c L = 0 := by
      simp only [truncatedChainMat, dite_eq_right_iff]
      exact fun h ↦ absurd h hL
    rw [hzero]
    exact Matrix.isHermitian_zero

private lemma siteBlockMat_quadForm {N : ℕ} (k : Fin N) (D : Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin N × Fin 2 → ℝ) :
    x ⬝ᵥ (siteBlockMat k D *ᵥ x) = (fun α ↦ x (k, α)) ⬝ᵥ (D *ᵥ fun α ↦ x (k, α)) := by
  simp only [dotProduct, Matrix.mulVec, siteBlockMat, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single k]
    · exact Finset.sum_congr rfl fun β _ ↦ by simp
    · intro j _ hj; exact Finset.sum_eq_zero fun β _ ↦ by simp [hj]
    · intro h; exact absurd (Finset.mem_univ k) h
  · intro i _ hi
    exact Finset.sum_eq_zero fun α _ ↦ by
      have : ∑ j : Fin N, ∑ β : Fin 2, (if i = k ∧ j = k then D α β else 0) * x (j, β) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun β _ ↦ by simp [hi]
      rw [this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ k) h

private lemma bondBlockMat_quadForm {N : ℕ} (k l : Fin N) (D : Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin N × Fin 2 → ℝ) :
    x ⬝ᵥ (bondBlockMat k l D *ᵥ x) =
      (fun α ↦ x (k, α) - x (l, α)) ⬝ᵥ (D *ᵥ fun α ↦ x (k, α) - x (l, α)) := by
  have h1 : ∀ β : Fin 2,
      ∑ j : Fin N, ((if j = k then (1 : ℝ) else 0) - (if j = l then (1 : ℝ) else 0)) * x (j, β) =
        x (k, β) - x (l, β) := fun β ↦ by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [dotProduct, Matrix.mulVec, bondBlockMat, Fintype.sum_prod_type]
  have hinner : ∀ (i : Fin N) (α : Fin 2),
      ∑ j : Fin N, ∑ β : Fin 2,
          ((if i = k then (1 : ℝ) else 0) - (if i = l then (1 : ℝ) else 0)) *
            ((if j = k then (1 : ℝ) else 0) - (if j = l then (1 : ℝ) else 0)) *
            D α β * x (j, β) =
        ((if i = k then (1 : ℝ) else 0) - (if i = l then (1 : ℝ) else 0)) *
          ∑ β : Fin 2, D α β * (x (k, β) - x (l, β)) := fun i α ↦ by
    rw [Finset.sum_comm]
    calc ∑ β : Fin 2, ∑ j : Fin N,
            ((if i = k then (1 : ℝ) else 0) - (if i = l then (1 : ℝ) else 0)) *
              ((if j = k then (1 : ℝ) else 0) - (if j = l then (1 : ℝ) else 0)) *
              D α β * x (j, β)
        = ((if i = k then (1 : ℝ) else 0) - (if i = l then (1 : ℝ) else 0)) *
            ∑ β : Fin 2, D α β *
              ∑ j : Fin N, ((if j = k then (1 : ℝ) else 0) - (if j = l then (1 : ℝ) else 0)) *
                x (j, β) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = _ := by simp only [h1]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  calc ∑ i : Fin N, x (i, α) *
          (((if i = k then (1 : ℝ) else 0) - (if i = l then (1 : ℝ) else 0)) *
            ∑ β : Fin 2, D α β * (x (k, β) - x (l, β)))
      = (∑ i : Fin N, ((if i = k then (1 : ℝ) else 0) - (if i = l then (1 : ℝ) else 0)) *
            x (i, α)) * ∑ β : Fin 2, D α β * (x (k, β) - x (l, β)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (x (k, α) - x (l, α)) * ∑ β : Fin 2, D α β * (x (k, β) - x (l, β)) := by rw [h1 α]

/-- Exact sum-of-cells quadratic form formula for `truncatedChainMat c L` (`0 < L`). -/
theorem truncatedChainMat_quadForm (c : AlternatingChainParams) {L : ℕ} (hL : 0 < L)
    (x : Fin (2 * L) × Fin 2 → ℝ) :
    x ⬝ᵥ (truncatedChainMat c L *ᵥ x) =
      (fun α ↦ x (⟨0, by omega⟩, α)) ⬝ᵥ (cellDynMat c (-1) *ᵥ fun α ↦ x (⟨0, by omega⟩, α)) +
      (∑ b : Fin (2 * L - 1),
        (fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) ⬝ᵥ
          (cellDynMat c (bondSgn b.1) *ᵥ
            fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α))) +
      (fun α ↦ x (⟨2 * L - 1, by omega⟩, α)) ⬝ᵥ
        (cellDynMat c (-1) *ᵥ fun α ↦ x (⟨2 * L - 1, by omega⟩, α)) := by
  rw [truncatedChainMat_of_pos c hL]
  simp only [Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum,
    siteBlockMat_quadForm, bondBlockMat_quadForm]

/-- For positive inertia and positive-definite stiffness parameters and `sgn = ±1`,
`cellDynMat c sgn` has nonnegative quadratic form. -/
theorem cellDynMat_quadForm_nonneg (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hκ₁ : 0 < c.κ₁) (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂) {sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    (v : Fin 2 → ℝ) :
    0 ≤ v ⬝ᵥ (cellDynMat c sgn *ᵥ v) := by
  have hmj : 0 < c.m * c.j := mul_pos hm hj
  have ha : 0 < c.κ₁ / c.m := div_pos hκ₁ hm
  have hsq : Real.sqrt (c.m * c.j) ^ 2 = c.m * c.j := Real.sq_sqrt hmj.le
  have hdisc : (sgn * c.γ / Real.sqrt (c.m * c.j)) ^ 2 < (c.κ₁ / c.m) * (c.κ₂ / c.j) := by
    rw [div_pow, mul_pow, hsgn, one_mul, hsq, div_mul_div_comm]
    exact div_lt_div_of_pos_right hdet hmj
  have hexp : v ⬝ᵥ (cellDynMat c sgn *ᵥ v) =
      (c.κ₁ / c.m) * v 0 ^ 2 + 2 * (sgn * c.γ / Real.sqrt (c.m * c.j)) * v 0 * v 1 +
        (c.κ₂ / c.j) * v 1 ^ 2 := by
    simp [cellDynMat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [hexp]
  have hmul : 0 ≤ (c.κ₁ / c.m) *
      ((c.κ₁ / c.m) * v 0 ^ 2 + 2 * (sgn * c.γ / Real.sqrt (c.m * c.j)) * v 0 * v 1 +
        (c.κ₂ / c.j) * v 1 ^ 2) := by
    have hcomp : (c.κ₁ / c.m) *
        ((c.κ₁ / c.m) * v 0 ^ 2 + 2 * (sgn * c.γ / Real.sqrt (c.m * c.j)) * v 0 * v 1 +
          (c.κ₂ / c.j) * v 1 ^ 2) =
        ((c.κ₁ / c.m) * v 0 + (sgn * c.γ / Real.sqrt (c.m * c.j)) * v 1) ^ 2 +
          ((c.κ₁ / c.m) * (c.κ₂ / c.j) - (sgn * c.γ / Real.sqrt (c.m * c.j)) ^ 2) * v 1 ^ 2 := by
      ring
    rw [hcomp]
    nlinarith [sq_nonneg ((c.κ₁ / c.m) * v 0 + (sgn * c.γ / Real.sqrt (c.m * c.j)) * v 1),
      sq_nonneg (v 1)]
  exact nonneg_of_mul_nonneg_right hmul ha

/-- For every unit cell with positive inertia and positive-definite stiffness matrix,
`truncatedChainMat c L` is positive semidefinite. -/
theorem truncatedChainMat_posSemidef (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hκ₁ : 0 < c.κ₁) (hdet : c.γ ^ 2 < c.κ₁ * c.κ₂) (L : ℕ) :
    (truncatedChainMat c L).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨truncatedChainMat_isHermitian c L, fun x ↦ ?_⟩
  simp only [star_trivial]
  by_cases hL : 0 < L
  · rw [truncatedChainMat_quadForm c hL]
    have h0 := cellDynMat_quadForm_nonneg c hm hj hκ₁ hdet (sgn := -1) (by norm_num)
      (fun α ↦ x (⟨0, by omega⟩, α))
    have h1 := cellDynMat_quadForm_nonneg c hm hj hκ₁ hdet (sgn := -1) (by norm_num)
      (fun α ↦ x (⟨2 * L - 1, by omega⟩, α))
    have hsum : 0 ≤ ∑ b : Fin (2 * L - 1),
        (fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) ⬝ᵥ
          (cellDynMat c (bondSgn b.1) *ᵥ
            fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) := by
      refine Finset.sum_nonneg fun b _ ↦ cellDynMat_quadForm_nonneg c hm hj hκ₁ hdet ?_ _
      dsimp [bondSgn]
      split_ifs <;> norm_num
    linarith
  · have hzero : truncatedChainMat c L = 0 := by
      simp only [truncatedChainMat, dite_eq_right_iff]
      exact fun h ↦ absurd h hL
    simp [hzero]

end TruncatedChain

/-! ### Section 2: Spatial Inversion (Parity) Symmetry & Even/Odd Reduction -/

section ParityReduction

/-- Spatial inversion permutation exchanging separator `i` with `2 L - 1 - i` while fixing the
axial/rotational degree-of-freedom index. -/
@[expose] def parityEquiv (L : ℕ) : (Fin (2 * L) × Fin 2) ≃ (Fin (2 * L) × Fin 2) :=
  Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin 2))

/-- Definitional unfolding of `parityEquiv`. -/
theorem parityEquiv_apply (L : ℕ) (p : Fin (2 * L) × Fin 2) :
    parityEquiv L p = (p.1.rev, p.2) := rfl

@[simp] theorem parityEquiv_involutive (L : ℕ) (p : Fin (2 * L) × Fin 2) :
    parityEquiv L (parityEquiv L p) = p := by
  ext <;> simp [parityEquiv]

private lemma bondSgn_rev {L : ℕ} (hL : 0 < L) (b : Fin (2 * L - 1)) :
    bondSgn b.rev.1 = bondSgn b.1 := by
  have hval : b.rev.1 = 2 * L - 2 - b.1 := by
    simp only [Fin.val_rev]
    omega
  have hev : Even b.rev.1 ↔ Even b.1 := by
    rw [hval]
    have hb : b.1 ≤ 2 * L - 2 := by omega
    have h2 : Even (2 * L - 2) := ⟨L - 1, by omega⟩
    exact Nat.even_sub hb |>.trans (by simp [h2])
  simp only [bondSgn, hev]

private lemma siteBlockMat_parity {L : ℕ} (k : Fin (2 * L)) (D : Matrix (Fin 2) (Fin 2) ℝ)
    (p q : Fin (2 * L) × Fin 2) :
    siteBlockMat k D (parityEquiv L p) (parityEquiv L q) = siteBlockMat k.rev D p q := by
  simp only [siteBlockMat, parityEquiv_apply]
  have hp : (p.1.rev = k) ↔ (p.1 = k.rev) := by
    constructor <;> intro h <;> [rw [← h, Fin.rev_rev]; rw [h, Fin.rev_rev]]
  have hq : (q.1.rev = k) ↔ (q.1 = k.rev) := by
    constructor <;> intro h <;> [rw [← h, Fin.rev_rev]; rw [h, Fin.rev_rev]]
  simp only [hp, hq]

private lemma bondBlockMat_parity {L : ℕ} (k l : Fin (2 * L)) (D : Matrix (Fin 2) (Fin 2) ℝ)
    (p q : Fin (2 * L) × Fin 2) :
    bondBlockMat k l D (parityEquiv L p) (parityEquiv L q) = bondBlockMat l.rev k.rev D p q := by
  simp only [bondBlockMat, parityEquiv_apply]
  have hpk : (p.1.rev = k) ↔ (p.1 = k.rev) :=
    ⟨fun h ↦ by rw [← h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
  have hpl : (p.1.rev = l) ↔ (p.1 = l.rev) :=
    ⟨fun h ↦ by rw [← h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
  have hqk : (q.1.rev = k) ↔ (q.1 = k.rev) :=
    ⟨fun h ↦ by rw [← h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
  have hql : (q.1.rev = l) ↔ (q.1 = l.rev) :=
    ⟨fun h ↦ by rw [← h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
  simp only [hpk, hpl, hqk, hql]
  ring

/-- Spatial inversion symmetry of `truncatedChainMat c L`. -/
theorem truncatedChainMat_parity_symm (c : AlternatingChainParams) (L : ℕ)
    (p q : Fin (2 * L) × Fin 2) :
    truncatedChainMat c L (parityEquiv L p) (parityEquiv L q) = truncatedChainMat c L p q := by
  by_cases hL : 0 < L
  · rw [truncatedChainMat_of_pos c hL]
    simp only [Matrix.add_apply, Matrix.sum_apply, siteBlockMat_parity, bondBlockMat_parity]
    have h0 : (⟨0, by omega⟩ : Fin (2 * L)).rev = ⟨2 * L - 1, by omega⟩ := by
      ext; simp [Fin.val_rev]
    have h1 : (⟨2 * L - 1, by omega⟩ : Fin (2 * L)).rev = ⟨0, by omega⟩ := by
      ext; simp [Fin.val_rev]; omega
    rw [h0, h1]
    have hsum :
        ∑ b : Fin (2 * L - 1),
          bondBlockMat (⟨b.1 + 1, by omega⟩ : Fin (2 * L)).rev
            (⟨b.1, by omega⟩ : Fin (2 * L)).rev (cellDynMat c (bondSgn b.1)) p q =
        ∑ b : Fin (2 * L - 1),
          bondBlockMat (⟨b.1, by omega⟩ : Fin (2 * L))
            (⟨b.1 + 1, by omega⟩ : Fin (2 * L)) (cellDynMat c (bondSgn b.1)) p q := by
      refine Fintype.sum_equiv Fin.revPerm _ _ fun b ↦ ?_
      have hlo : (⟨b.1 + 1, by omega⟩ : Fin (2 * L)).rev = ⟨b.rev.1, by omega⟩ := by
        ext; simp [Fin.val_rev]; omega
      have hhi : (⟨b.1, by omega⟩ : Fin (2 * L)).rev = ⟨b.rev.1 + 1, by omega⟩ := by
        ext; simp [Fin.val_rev]; omega
      rw [hlo, hhi, ← bondSgn_rev hL b]
      rfl
    rw [hsum]
    ring
  · have hzero : truncatedChainMat c L = 0 := by
      simp only [truncatedChainMat, dite_eq_right_iff]
      exact fun h ↦ absurd h hL
    simp [hzero]

/-- Left-half embedding of a half-chain index `p : Fin L × Fin 2` into `Fin (2 * L) × Fin 2`. -/
@[expose] def leftIdx (L : ℕ) (p : Fin L × Fin 2) : Fin (2 * L) × Fin 2 :=
  (⟨p.1.1, by omega⟩, p.2)

/-- Definitional evaluation of `leftIdx`. -/
@[simp] theorem leftIdx_apply (L : ℕ) (p : Fin L × Fin 2) :
    leftIdx L p = (⟨p.1.1, by omega⟩, p.2) := rfl

/-- Right-half (parity-reflected) embedding of `p : Fin L × Fin 2` into `Fin (2 * L) × Fin 2`. -/
@[expose] def rightIdx (L : ℕ) (p : Fin L × Fin 2) : Fin (2 * L) × Fin 2 :=
  parityEquiv L (leftIdx L p)

/-- Definitional evaluation of `rightIdx`. -/
@[simp] theorem rightIdx_apply (L : ℕ) (p : Fin L × Fin 2) :
    rightIdx L p = parityEquiv L (leftIdx L p) := rfl

/-- Isometric even-parity embedding `(Fin L × Fin 2 → ℝ) → (Fin (2 * L) × Fin 2 → ℝ)`. -/
@[expose] noncomputable def evenEmbed (L : ℕ) (x : Fin L × Fin 2 → ℝ) :
    Fin (2 * L) × Fin 2 → ℝ :=
  fun p ↦
    if h : p.1.1 < L then (1 / Real.sqrt 2) * x (⟨p.1.1, h⟩, p.2)
    else (1 / Real.sqrt 2) * x (⟨2 * L - 1 - p.1.1, by omega⟩, p.2)

/-- Coordinate evaluation of `evenEmbed`. -/
@[simp] theorem evenEmbed_apply (L : ℕ) (x : Fin L × Fin 2 → ℝ) (p : Fin (2 * L) × Fin 2) :
    evenEmbed L x p =
      if h : p.1.1 < L then (1 / Real.sqrt 2) * x (⟨p.1.1, h⟩, p.2)
      else (1 / Real.sqrt 2) * x (⟨2 * L - 1 - p.1.1, by omega⟩, p.2) := rfl

/-- Isometric odd-parity embedding `(Fin L × Fin 2 → ℝ) → (Fin (2 * L) × Fin 2 → ℝ)`. -/
@[expose] noncomputable def oddEmbed (L : ℕ) (x : Fin L × Fin 2 → ℝ) :
    Fin (2 * L) × Fin 2 → ℝ :=
  fun p ↦
    if h : p.1.1 < L then (1 / Real.sqrt 2) * x (⟨p.1.1, h⟩, p.2)
    else -(1 / Real.sqrt 2) * x (⟨2 * L - 1 - p.1.1, by omega⟩, p.2)

/-- Coordinate evaluation of `oddEmbed`. -/
@[simp] theorem oddEmbed_apply (L : ℕ) (x : Fin L × Fin 2 → ℝ) (p : Fin (2 * L) × Fin 2) :
    oddEmbed L x p =
      if h : p.1.1 < L then (1 / Real.sqrt 2) * x (⟨p.1.1, h⟩, p.2)
      else -(1 / Real.sqrt 2) * x (⟨2 * L - 1 - p.1.1, by omega⟩, p.2) := rfl

/-- Even-parity reduced `2 L × 2 L` dynamical matrix on the left half-chain `Fin L × Fin 2`. -/
noncomputable def evenParityMat (c : AlternatingChainParams) (L : ℕ) :
    Matrix (Fin L × Fin 2) (Fin L × Fin 2) ℝ :=
  fun p q ↦
    truncatedChainMat c L (leftIdx L p) (leftIdx L q) +
      truncatedChainMat c L (leftIdx L p) (rightIdx L q)

/-- Odd-parity reduced `2 L × 2 L` dynamical matrix on the left half-chain `Fin L × Fin 2`. -/
noncomputable def oddParityMat (c : AlternatingChainParams) (L : ℕ) :
    Matrix (Fin L × Fin 2) (Fin L × Fin 2) ℝ :=
  fun p q ↦
    truncatedChainMat c L (leftIdx L p) (leftIdx L q) -
      truncatedChainMat c L (leftIdx L p) (rightIdx L q)

/-- Definitional entry formula for `evenParityMat`. -/
@[simp] theorem evenParityMat_apply (c : AlternatingChainParams) (L : ℕ)
    (p q : Fin L × Fin 2) :
    evenParityMat c L p q =
      truncatedChainMat c L (leftIdx L p) (leftIdx L q) +
        truncatedChainMat c L (leftIdx L p) (rightIdx L q) := by
  have _ := c.m; rfl

/-- Definitional entry formula for `oddParityMat`. -/
@[simp] theorem oddParityMat_apply (c : AlternatingChainParams) (L : ℕ)
    (p q : Fin L × Fin 2) :
    oddParityMat c L p q =
      truncatedChainMat c L (leftIdx L p) (leftIdx L q) -
        truncatedChainMat c L (leftIdx L p) (rightIdx L q) := by
  have _ := c.m; rfl

private lemma evenEmbed_leftIdx (L : ℕ) (x : Fin L × Fin 2 → ℝ) (p : Fin L × Fin 2) :
    evenEmbed L x (leftIdx L p) = (1 / Real.sqrt 2) * x p := by
  simp [evenEmbed, leftIdx, p.1.2]

private lemma evenEmbed_rightIdx (L : ℕ) (x : Fin L × Fin 2 → ℝ) (p : Fin L × Fin 2) :
    evenEmbed L x (rightIdx L p) = (1 / Real.sqrt 2) * x p := by
  have hge : ¬ (2 * L - (p.1.1 + 1) < L) := by omega
  have hval : 2 * L - 1 - (2 * L - (p.1.1 + 1)) = p.1.1 := by omega
  simp [evenEmbed, rightIdx, leftIdx, parityEquiv_apply, Fin.val_rev, hge, hval]

private lemma oddEmbed_leftIdx (L : ℕ) (x : Fin L × Fin 2 → ℝ) (p : Fin L × Fin 2) :
    oddEmbed L x (leftIdx L p) = (1 / Real.sqrt 2) * x p := by
  simp [oddEmbed, leftIdx, p.1.2]

private lemma oddEmbed_rightIdx (L : ℕ) (x : Fin L × Fin 2 → ℝ) (p : Fin L × Fin 2) :
    oddEmbed L x (rightIdx L p) = -(1 / Real.sqrt 2) * x p := by
  have hge : ¬ (2 * L - (p.1.1 + 1) < L) := by omega
  have hval : 2 * L - 1 - (2 * L - (p.1.1 + 1)) = p.1.1 := by omega
  simp [oddEmbed, rightIdx, leftIdx, parityEquiv_apply, Fin.val_rev, hge, hval]

/-- Every vector in the range of `evenEmbed L` is invariant under `parityEquiv L`. -/
theorem evenEmbed_parity (L : ℕ) (x : Fin L × Fin 2 → ℝ) (p : Fin (2 * L) × Fin 2) :
    evenEmbed L x (parityEquiv L p) = evenEmbed L x p := by
  by_cases hp : p.1.1 < L
  · let r : Fin L × Fin 2 := (⟨p.1.1, hp⟩, p.2)
    have hpr : p = leftIdx L r := rfl
    rw [hpr]
    exact (evenEmbed_rightIdx L x r).trans (evenEmbed_leftIdx L x r).symm
  · let r : Fin L × Fin 2 := (⟨2 * L - 1 - p.1.1, by omega⟩, p.2)
    have hpr : p = rightIdx L r := by
      ext
      · simp [rightIdx, leftIdx, parityEquiv_apply, Fin.val_rev, r]; omega
      · rfl
    rw [hpr, rightIdx, parityEquiv_involutive]
    exact (evenEmbed_leftIdx L x r).trans (evenEmbed_rightIdx L x r).symm

/-- Every vector in the range of `oddEmbed L` changes sign under `parityEquiv L`. -/
theorem oddEmbed_parity (L : ℕ) (x : Fin L × Fin 2 → ℝ) (p : Fin (2 * L) × Fin 2) :
    oddEmbed L x (parityEquiv L p) = -oddEmbed L x p := by
  by_cases hp : p.1.1 < L
  · let r : Fin L × Fin 2 := (⟨p.1.1, hp⟩, p.2)
    have hpr : p = leftIdx L r := rfl
    rw [hpr]
    change oddEmbed L x (rightIdx L r) = -oddEmbed L x (leftIdx L r)
    rw [oddEmbed_rightIdx, oddEmbed_leftIdx]
    ring
  · let r : Fin L × Fin 2 := (⟨2 * L - 1 - p.1.1, by omega⟩, p.2)
    have hpr : p = rightIdx L r := by
      ext
      · simp [rightIdx, leftIdx, parityEquiv_apply, Fin.val_rev, r]; omega
      · rfl
    rw [hpr]
    have hrev : parityEquiv L (rightIdx L r) = leftIdx L r := parityEquiv_involutive L _
    rw [hrev, oddEmbed_leftIdx, oddEmbed_rightIdx]
    ring

private lemma sum_fin_two_mul_prod {α : Type*} [AddCommMonoid α] (L : ℕ)
    (f : Fin (2 * L) × Fin 2 → α) :
    ∑ p : Fin (2 * L) × Fin 2, f p =
      ∑ r : Fin L × Fin 2, (f (leftIdx L r) + f (rightIdx L r)) := by
  let e : (Fin L × Fin 2) ⊕ (Fin L × Fin 2) ≃ Fin (2 * L) × Fin 2 :=
    { toFun := Sum.elim (leftIdx L) (rightIdx L)
      invFun := fun p ↦
        if h : p.1.1 < L then Sum.inl (⟨p.1.1, h⟩, p.2)
        else Sum.inr (⟨2 * L - 1 - p.1.1, by omega⟩, p.2)
      left_inv := fun s ↦ by
        rcases s with ⟨i, α⟩ | ⟨i, α⟩
        · simp [leftIdx, i.2]
        · have hge : ¬ (2 * L - (i.1 + 1) < L) := by omega
          have hval : 2 * L - 1 - (2 * L - (i.1 + 1)) = i.1 := by omega
          simp [rightIdx, leftIdx, parityEquiv_apply, Fin.val_rev, hge, hval]
      right_inv := fun ⟨i, α⟩ ↦ by
        by_cases h : i.1 < L
        · simp [h, leftIdx]
        · simp only [h, ↓reduceDIte, Sum.elim_inr, rightIdx, leftIdx, parityEquiv_apply]
          ext
          · simp [Fin.val_rev]; omega
          · rfl }
  rw [← Fintype.sum_equiv e (fun s ↦ f (e s)) f (fun _ ↦ rfl), Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  rfl

/-- `evenParityMat c L` is real symmetric. -/
theorem evenParityMat_isHermitian (c : AlternatingChainParams) (L : ℕ) :
    (evenParityMat c L).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, star_trivial, evenParityMat_apply]
  have h1 : truncatedChainMat c L (leftIdx L q) (leftIdx L p) =
      truncatedChainMat c L (leftIdx L p) (leftIdx L q) :=
    congrFun (congrFun (truncatedChainMat_isHermitian c L) (leftIdx L p)) (leftIdx L q)
  have h2 : truncatedChainMat c L (rightIdx L q) (leftIdx L p) =
      truncatedChainMat c L (leftIdx L p) (rightIdx L q) :=
    congrFun (congrFun (truncatedChainMat_isHermitian c L) (leftIdx L p)) (rightIdx L q)
  have h3 : truncatedChainMat c L (leftIdx L q) (rightIdx L p) =
      truncatedChainMat c L (rightIdx L q) (leftIdx L p) := by
    have h := truncatedChainMat_parity_symm c L (rightIdx L q) (leftIdx L p)
    simpa only [rightIdx, parityEquiv_involutive] using h
  rw [h1, h3, h2]

/-- `oddParityMat c L` is real symmetric. -/
theorem oddParityMat_isHermitian (c : AlternatingChainParams) (L : ℕ) :
    (oddParityMat c L).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, star_trivial, oddParityMat_apply]
  have h1 : truncatedChainMat c L (leftIdx L q) (leftIdx L p) =
      truncatedChainMat c L (leftIdx L p) (leftIdx L q) :=
    congrFun (congrFun (truncatedChainMat_isHermitian c L) (leftIdx L p)) (leftIdx L q)
  have h2 : truncatedChainMat c L (rightIdx L q) (leftIdx L p) =
      truncatedChainMat c L (leftIdx L p) (rightIdx L q) :=
    congrFun (congrFun (truncatedChainMat_isHermitian c L) (leftIdx L p)) (rightIdx L q)
  have h3 : truncatedChainMat c L (leftIdx L q) (rightIdx L p) =
      truncatedChainMat c L (rightIdx L q) (leftIdx L p) := by
    have h := truncatedChainMat_parity_symm c L (rightIdx L q) (leftIdx L p)
    simpa only [rightIdx, parityEquiv_involutive] using h
  rw [h1, h3, h2]

/-- `evenEmbed L` preserves inner products. -/
theorem evenEmbed_dotProduct (L : ℕ) (x y : Fin L × Fin 2 → ℝ) :
    evenEmbed L x ⬝ᵥ evenEmbed L y = x ⬝ᵥ y := by
  simp only [dotProduct]
  rw [sum_fin_two_mul_prod]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [evenEmbed_leftIdx, evenEmbed_leftIdx, evenEmbed_rightIdx, evenEmbed_rightIdx]
  have h2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) * 2 = 1 := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    linarith
  calc (1 / Real.sqrt 2) * x r * ((1 / Real.sqrt 2) * y r) +
        (1 / Real.sqrt 2) * x r * ((1 / Real.sqrt 2) * y r)
      = ((1 / Real.sqrt 2) * (1 / Real.sqrt 2) * 2) * (x r * y r) := by ring
    _ = x r * y r := by rw [h2, one_mul]

/-- `oddEmbed L` preserves inner products. -/
theorem oddEmbed_dotProduct (L : ℕ) (x y : Fin L × Fin 2 → ℝ) :
    oddEmbed L x ⬝ᵥ oddEmbed L y = x ⬝ᵥ y := by
  simp only [dotProduct]
  rw [sum_fin_two_mul_prod]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [oddEmbed_leftIdx, oddEmbed_leftIdx, oddEmbed_rightIdx, oddEmbed_rightIdx]
  have h2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) * 2 = 1 := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    linarith
  calc (1 / Real.sqrt 2) * x r * ((1 / Real.sqrt 2) * y r) +
        -(1 / Real.sqrt 2) * x r * (-(1 / Real.sqrt 2) * y r)
      = ((1 / Real.sqrt 2) * (1 / Real.sqrt 2) * 2) * (x r * y r) := by ring
    _ = x r * y r := by rw [h2, one_mul]

/-- Every even-parity vector is strictly orthogonal to every odd-parity vector. -/
theorem evenEmbed_dotProduct_oddEmbed (L : ℕ) (x y : Fin L × Fin 2 → ℝ) :
    evenEmbed L x ⬝ᵥ oddEmbed L y = 0 := by
  simp only [dotProduct]
  rw [sum_fin_two_mul_prod]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [evenEmbed_leftIdx, oddEmbed_leftIdx, evenEmbed_rightIdx, oddEmbed_rightIdx]
  ring

/-- Intertwining identity for `evenEmbed`: `K (evenEmbed x) = evenEmbed (K_+ x)`. -/
theorem truncatedChainMat_mulVec_evenEmbed (c : AlternatingChainParams) (L : ℕ)
    (x : Fin L × Fin 2 → ℝ) :
    truncatedChainMat c L *ᵥ evenEmbed L x = evenEmbed L (evenParityMat c L *ᵥ x) := by
  ext p
  have hleft : ∀ r : Fin L × Fin 2,
      (truncatedChainMat c L *ᵥ evenEmbed L x) (leftIdx L r) =
        (1 / Real.sqrt 2) * (evenParityMat c L *ᵥ x) r := fun r ↦ by
    simp only [Matrix.mulVec, dotProduct, evenParityMat_apply]
    rw [sum_fin_two_mul_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [evenEmbed_leftIdx, evenEmbed_rightIdx]
    ring
  by_cases hp : p.1.1 < L
  · let r : Fin L × Fin 2 := (⟨p.1.1, hp⟩, p.2)
    have hpr : p = leftIdx L r := rfl
    rw [hpr, hleft r, evenEmbed_leftIdx]
  · let r : Fin L × Fin 2 := (⟨2 * L - 1 - p.1.1, by omega⟩, p.2)
    have hpr : p = rightIdx L r := by
      ext
      · simp [rightIdx, leftIdx, parityEquiv_apply, Fin.val_rev, r]; omega
      · rfl
    rw [hpr, evenEmbed_rightIdx, ← hleft r]
    simp only [Matrix.mulVec, dotProduct, rightIdx]
    rw [← Fintype.sum_equiv (parityEquiv L) _ _ fun q ↦ by
      rw [truncatedChainMat_parity_symm, evenEmbed_parity]]

/-- Intertwining identity for `oddEmbed`: `K (oddEmbed x) = oddEmbed (K_- x)`. -/
theorem truncatedChainMat_mulVec_oddEmbed (c : AlternatingChainParams) (L : ℕ)
    (x : Fin L × Fin 2 → ℝ) :
    truncatedChainMat c L *ᵥ oddEmbed L x = oddEmbed L (oddParityMat c L *ᵥ x) := by
  ext p
  have hleft : ∀ r : Fin L × Fin 2,
      (truncatedChainMat c L *ᵥ oddEmbed L x) (leftIdx L r) =
        (1 / Real.sqrt 2) * (oddParityMat c L *ᵥ x) r := fun r ↦ by
    simp only [Matrix.mulVec, dotProduct, oddParityMat_apply]
    rw [sum_fin_two_mul_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [oddEmbed_leftIdx, oddEmbed_rightIdx]
    ring
  by_cases hp : p.1.1 < L
  · let r : Fin L × Fin 2 := (⟨p.1.1, hp⟩, p.2)
    have hpr : p = leftIdx L r := rfl
    rw [hpr, hleft r, oddEmbed_leftIdx]
  · let r : Fin L × Fin 2 := (⟨2 * L - 1 - p.1.1, by omega⟩, p.2)
    have hpr : p = rightIdx L r := by
      ext
      · simp [rightIdx, leftIdx, parityEquiv_apply, Fin.val_rev, r]; omega
      · rfl
    rw [hpr, oddEmbed_rightIdx, show -(1 / Real.sqrt 2) * (oddParityMat c L *ᵥ x) r =
      -((1 / Real.sqrt 2) * (oddParityMat c L *ᵥ x) r) by ring, ← hleft r]
    simp only [Matrix.mulVec, dotProduct, rightIdx, ← Finset.sum_neg_distrib]
    refine (Fintype.sum_equiv (parityEquiv L) _ _ fun q ↦ ?_).symm
    rw [truncatedChainMat_parity_symm, oddEmbed_parity]
    ring

/-- Lifting an eigenvector of `evenParityMat c L` via `evenEmbed L`. -/
theorem evenParityMat_lift_eigenvector (c : AlternatingChainParams) (L : ℕ)
    {v : Fin L × Fin 2 → ℝ} {μ : ℝ} (hv : evenParityMat c L *ᵥ v = μ • v) :
    truncatedChainMat c L *ᵥ evenEmbed L v = μ • evenEmbed L v := by
  rw [truncatedChainMat_mulVec_evenEmbed, hv]
  ext p
  simp only [evenEmbed, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Lifting an eigenvector of `oddParityMat c L` via `oddEmbed L`. -/
theorem oddParityMat_lift_eigenvector (c : AlternatingChainParams) (L : ℕ)
    {w : Fin L × Fin 2 → ℝ} {μ : ℝ} (hw : oddParityMat c L *ᵥ w = μ • w) :
    truncatedChainMat c L *ᵥ oddEmbed L w = μ • oddEmbed L w := by
  rw [truncatedChainMat_mulVec_oddEmbed, hw]
  ext p
  simp only [oddEmbed, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

end ParityReduction

/-! ### Section 3: Single-Cell Stiff/Soft Spectral Decomposition & Concrete `paperChain` Bounds -/

section SingleCellSpectrum

/-- Mass-normalized axial diagonal entry `a = κ₁ / m`. -/
@[expose] noncomputable def cellDiagA (c : AlternatingChainParams) : ℝ := c.κ₁ / c.m

/-- Mass-normalized rotational diagonal entry `b = κ₂ / j`. -/
@[expose] noncomputable def cellDiagB (c : AlternatingChainParams) : ℝ := c.κ₂ / c.j

/-- Mass-normalized axial-rotational coupling `g = γ / √(m j)`. -/
@[expose] noncomputable def cellCoupling (c : AlternatingChainParams) : ℝ :=
  c.γ / Real.sqrt (c.m * c.j)

/-- Single-cell spectral discriminant `D = √((a - b)² + 4 g²)`. -/
@[expose] noncomputable def cellDisc (c : AlternatingChainParams) : ℝ :=
  Real.sqrt ((cellDiagA c - cellDiagB c) ^ 2 + 4 * cellCoupling c ^ 2)

/-- Soft (smaller) eigenvalue `λ_soft = (a + b - D) / 2` of `cellDynMat c (±1)`. -/
@[expose] noncomputable def cellSoftEig (c : AlternatingChainParams) : ℝ :=
  (cellDiagA c + cellDiagB c - cellDisc c) / 2

/-- Stiff (larger) eigenvalue `λ_stiff = (a + b + D) / 2` of `cellDynMat c (±1)`. -/
@[expose] noncomputable def cellStiffEig (c : AlternatingChainParams) : ℝ :=
  (cellDiagA c + cellDiagB c + cellDisc c) / 2

/-- Cosine-like mixing amplitude `c₁ = √((1 + (a - b) / D) / 2)` of the stiff eigenvector. -/
noncomputable def cellMixCos (c : AlternatingChainParams) : ℝ :=
  Real.sqrt ((1 + (cellDiagA c - cellDiagB c) / cellDisc c) / 2)

/-- Sine-like mixing amplitude `c₂ = √((1 - (a - b) / D) / 2)` of the stiff eigenvector. -/
noncomputable def cellMixSin (c : AlternatingChainParams) : ℝ :=
  Real.sqrt ((1 - (cellDiagA c - cellDiagB c) / cellDisc c) / 2)

/-- Sign of `cellCoupling c` (`+1` if `g ≥ 0`, `-1` if `g < 0`). -/
noncomputable def cellCouplingSgn (c : AlternatingChainParams) : ℝ :=
  if 0 ≤ cellCoupling c then 1 else -1

/-- Unit stiff eigenvector `e_sgn` of `cellDynMat c sgn` (`sgn = ±1`). -/
noncomputable def cellStiffVec (c : AlternatingChainParams) (sgn : ℝ) : Fin 2 → ℝ :=
  ![cellMixCos c, sgn * cellCouplingSgn c * cellMixSin c]

/-- Unit soft eigenvector `s_sgn` of `cellDynMat c sgn` (`sgn = ±1`). -/
noncomputable def cellSoftVec (c : AlternatingChainParams) (sgn : ℝ) : Fin 2 → ℝ :=
  ![-(sgn * cellCouplingSgn c * cellMixSin c), cellMixCos c]

/-- Stiff-vector overlap `δ = e_+ · e_- = (a - b) / D` between opposite-chirality cells. -/
@[expose] noncomputable def cellStiffOverlap (c : AlternatingChainParams) : ℝ :=
  (cellDiagA c - cellDiagB c) / cellDisc c

private lemma cellDisc_pos (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hγ : c.γ ≠ 0) : 0 < cellDisc c := by
  have hmj : 0 < Real.sqrt (c.m * c.j) := Real.sqrt_pos.mpr (mul_pos hm hj)
  have hg : cellCoupling c ≠ 0 := div_ne_zero hγ hmj.ne'
  exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos (by norm_num) (sq_pos_of_ne_zero hg)))

private lemma cellCouplingSgn_sq (c : AlternatingChainParams) : cellCouplingSgn c ^ 2 = 1 := by
  dsimp [cellCouplingSgn]; split_ifs <;> norm_num

private lemma cellMix_identities (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hγ : c.γ ≠ 0) :
    cellMixCos c ^ 2 = (1 + cellStiffOverlap c) / 2 ∧
      cellMixSin c ^ 2 = (1 - cellStiffOverlap c) / 2 ∧
      cellMixCos c ^ 2 + cellMixSin c ^ 2 = 1 ∧
      cellMixCos c ^ 2 - cellMixSin c ^ 2 = cellStiffOverlap c ∧
      cellCouplingSgn c * (cellMixCos c * cellMixSin c) = cellCoupling c / cellDisc c := by
  have hD_pos : 0 < cellDisc c := cellDisc_pos c hm hj hγ
  have hD_sq : cellDisc c ^ 2 = (cellDiagA c - cellDiagB c) ^ 2 + 4 * cellCoupling c ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hab_le : |cellDiagA c - cellDiagB c| ≤ cellDisc c := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hδ_abs : |cellStiffOverlap c| ≤ 1 := by
    rw [cellStiffOverlap, abs_div, abs_of_pos hD_pos, div_le_one hD_pos]
    exact hab_le
  have hδ_lo : -1 ≤ (cellDiagA c - cellDiagB c) / cellDisc c := (abs_le.mp hδ_abs).1
  have hδ_hi : (cellDiagA c - cellDiagB c) / cellDisc c ≤ 1 := (abs_le.mp hδ_abs).2
  have hc1 : cellMixCos c ^ 2 = (1 + cellStiffOverlap c) / 2 :=
    Real.sq_sqrt (by linarith)
  have hc2 : cellMixSin c ^ 2 = (1 - cellStiffOverlap c) / 2 :=
    Real.sq_sqrt (by linarith)
  have hprod_sq : (cellMixCos c * cellMixSin c) ^ 2 = (|cellCoupling c| / cellDisc c) ^ 2 := by
    rw [mul_pow, hc1, hc2, div_pow, sq_abs]
    have h1 : (1 + cellStiffOverlap c) / 2 * ((1 - cellStiffOverlap c) / 2) =
        (1 - cellStiffOverlap c ^ 2) / 4 := by ring
    rw [h1, cellStiffOverlap, div_pow]
    have hD_ne : cellDisc c ≠ 0 := hD_pos.ne'
    field_simp [hD_ne]
    nlinarith [hD_sq]
  have hprod : cellMixCos c * cellMixSin c = |cellCoupling c| / cellDisc c := by
    have hnn1 : 0 ≤ cellMixCos c * cellMixSin c :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hnn2 : 0 ≤ |cellCoupling c| / cellDisc c := by positivity
    nlinarith [hprod_sq]
  have hsgn_mul : cellCouplingSgn c * |cellCoupling c| = cellCoupling c := by
    dsimp [cellCouplingSgn]
    split_ifs with hg
    · rw [one_mul, abs_of_nonneg hg]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hg), neg_neg]
  refine ⟨hc1, hc2, by linarith, by linarith, ?_⟩
  rw [hprod, ← mul_div_assoc, hsgn_mul]

/-- Expansion of any `v : Fin 2 → ℝ` in the orthonormal single-cell eigenbasis
`(cellStiffVec c sgn, cellSoftVec c sgn)`. -/
theorem cellVec_expand (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hγ : c.γ ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (v : Fin 2 → ℝ) :
    v = (cellStiffVec c sgn ⬝ᵥ v) • cellStiffVec c sgn +
          (cellSoftVec c sgn ⬝ᵥ v) • cellSoftVec c sgn := by
  obtain ⟨_, _, hsum, _, _⟩ := cellMix_identities c hm hj hγ
  have hcs2 := cellCouplingSgn_sq c
  have hunit : cellMixCos c ^ 2 + sgn ^ 2 * cellCouplingSgn c ^ 2 * cellMixSin c ^ 2 = 1 := by
    rw [hsgn, hcs2]; linarith
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
      Fin.sum_univ_two, cellStiffVec, cellSoftVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc v 0 = (cellMixCos c ^ 2 + sgn ^ 2 * cellCouplingSgn c ^ 2 * cellMixSin c ^ 2) * v 0 := by
          rw [hunit, one_mul]
      _ = _ := by ring
  · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
      Fin.sum_univ_two, cellStiffVec, cellSoftVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc v 1 = (cellMixCos c ^ 2 + sgn ^ 2 * cellCouplingSgn c ^ 2 * cellMixSin c ^ 2) * v 1 := by
          rw [hunit, one_mul]
      _ = _ := by ring

/-- Orthonormality of `(cellStiffVec c sgn, cellSoftVec c sgn)` for `sgn = ±1`. -/
theorem cellVec_orthonormal (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hγ : c.γ ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) :
    cellStiffVec c sgn ⬝ᵥ cellStiffVec c sgn = 1 ∧
      cellSoftVec c sgn ⬝ᵥ cellSoftVec c sgn = 1 ∧
      cellStiffVec c sgn ⬝ᵥ cellSoftVec c sgn = 0 := by
  obtain ⟨_, _, hsum, _, _⟩ := cellMix_identities c hm hj hγ
  have hcs2 := cellCouplingSgn_sq c
  refine ⟨?_, ?_, ?_⟩
  · simp only [cellStiffVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    calc cellMixCos c * cellMixCos c +
          sgn * cellCouplingSgn c * cellMixSin c * (sgn * cellCouplingSgn c * cellMixSin c)
        = cellMixCos c ^ 2 + sgn ^ 2 * cellCouplingSgn c ^ 2 * cellMixSin c ^ 2 := by ring
      _ = 1 := by rw [hsgn, hcs2]; linarith
  · simp only [cellSoftVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    calc -(sgn * cellCouplingSgn c * cellMixSin c) * -(sgn * cellCouplingSgn c * cellMixSin c) +
          cellMixCos c * cellMixCos c
        = cellMixCos c ^ 2 + sgn ^ 2 * cellCouplingSgn c ^ 2 * cellMixSin c ^ 2 := by ring
      _ = 1 := by rw [hsgn, hcs2]; linarith
  · simp [cellStiffVec, cellSoftVec, dotProduct, Fin.sum_univ_two]; ring

/-- Parseval identity for the orthonormal single-cell eigenbasis
`(cellStiffVec c sgn, cellSoftVec c sgn)`. -/
theorem cellVec_parseval (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hγ : c.γ ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (v : Fin 2 → ℝ) :
    (cellStiffVec c sgn ⬝ᵥ v) ^ 2 + (cellSoftVec c sgn ⬝ᵥ v) ^ 2 = v ⬝ᵥ v := by
  have horth := cellVec_orthonormal c hm hj hγ hsgn
  conv_rhs => rw [cellVec_expand c hm hj hγ hsgn v]
  rw [add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, horth.1, horth.2.1, horth.2.2,
    dotProduct_comm (cellSoftVec c sgn) (cellStiffVec c sgn)]
  ring

/-- Opposite-chirality stiff overlap identity `e_+ · e_- = (a - b) / D`. -/
theorem cellStiffVec_overlap (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hγ : c.γ ≠ 0) :
    cellStiffVec c 1 ⬝ᵥ cellStiffVec c (-1) = cellStiffOverlap c := by
  obtain ⟨_, _, _, hdiff, _⟩ := cellMix_identities c hm hj hγ
  have hcs2 := cellCouplingSgn_sq c
  simp only [cellStiffVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc cellMixCos c * cellMixCos c +
        1 * cellCouplingSgn c * cellMixSin c * (-1 * cellCouplingSgn c * cellMixSin c)
      = cellMixCos c ^ 2 - cellCouplingSgn c ^ 2 * cellMixSin c ^ 2 := by ring
    _ = cellStiffOverlap c := by rw [hcs2, one_mul, hdiff]

/-- Squared opposite-chirality soft-stiff overlap `(s_+ · e_-)² = 1 - δ²`. -/
theorem cellSoftVec_stiffOverlap_sq (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hγ : c.γ ≠ 0) :
    (cellSoftVec c 1 ⬝ᵥ cellStiffVec c (-1)) ^ 2 = 1 - cellStiffOverlap c ^ 2 := by
  have hp := cellVec_parseval c hm hj hγ (sgn := 1) (by norm_num) (cellStiffVec c (-1))
  have hov := cellStiffVec_overlap c hm hj hγ
  have hnorm := (cellVec_orthonormal c hm hj hγ (sgn := -1) (by norm_num)).1
  rw [hov, hnorm] at hp
  linarith

/-- Symmetric squared opposite-chirality soft-stiff overlap `(s_- · e_+)² = 1 - δ²`. -/
theorem cellSoftVec_neg_stiffOverlap_sq (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hγ : c.γ ≠ 0) :
    (cellSoftVec c (-1) ⬝ᵥ cellStiffVec c 1) ^ 2 = 1 - cellStiffOverlap c ^ 2 := by
  have hp := cellVec_parseval c hm hj hγ (sgn := -1) (by norm_num) (cellStiffVec c 1)
  have hov : cellStiffVec c (-1) ⬝ᵥ cellStiffVec c 1 = cellStiffOverlap c := by
    rw [dotProduct_comm, cellStiffVec_overlap c hm hj hγ]
  have hnorm := (cellVec_orthonormal c hm hj hγ (sgn := 1) (by norm_num)).1
  rw [hov, hnorm] at hp
  linarith

/-- Exact stiff eigenvector identity `cellDynMat c sgn *ᵥ e_sgn = λ_stiff • e_sgn`. -/
theorem cellDynMat_mulVec_stiff (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hγ : c.γ ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) :
    cellDynMat c sgn *ᵥ cellStiffVec c sgn = cellStiffEig c • cellStiffVec c sgn := by
  obtain ⟨hc1, _, _, _, hprod⟩ := cellMix_identities c hm hj hγ
  have hD_pos : 0 < cellDisc c := cellDisc_pos c hm hj hγ
  have hD_ne : cellDisc c ≠ 0 := hD_pos.ne'
  have hD_sq : cellDisc c ^ 2 = (cellDiagA c - cellDiagB c) ^ 2 + 4 * cellCoupling c ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hc1_pos : 0 < cellMixCos c := by
    have hsq : 0 < cellMixCos c ^ 2 := by
      rw [hc1, cellStiffOverlap]
      have h1 : (cellDiagA c - cellDiagB c) ^ 2 < cellDisc c ^ 2 := by
        rw [hD_sq]
        have hg : cellCoupling c ≠ 0 :=
          div_ne_zero hγ (Real.sqrt_pos.mpr (mul_pos hm hj)).ne'
        nlinarith [sq_pos_of_ne_zero hg]
      have hlt : -(cellDiagA c - cellDiagB c) < cellDisc c := by
        nlinarith [sq_nonneg (cellDisc c + (cellDiagA c - cellDiagB c))]
      have : 0 < 1 + (cellDiagA c - cellDiagB c) / cellDisc c := by
        rw [one_add_div hD_ne]; exact div_pos (by linarith) hD_pos
      linarith
    exact lt_of_le_of_ne (Real.sqrt_nonneg _) (fun h ↦ by rw [← h] at hsq; norm_num at hsq)
  have hrel : (cellDisc c - (cellDiagA c - cellDiagB c)) * cellMixCos c =
      2 * cellCoupling c * (cellCouplingSgn c * cellMixSin c) := by
    have hmul : cellMixCos c * ((cellDisc c - (cellDiagA c - cellDiagB c)) * cellMixCos c -
        2 * cellCoupling c * (cellCouplingSgn c * cellMixSin c)) = 0 := by
      have h1 : cellMixCos c * ((cellDisc c - (cellDiagA c - cellDiagB c)) * cellMixCos c -
          2 * cellCoupling c * (cellCouplingSgn c * cellMixSin c)) =
          (cellDisc c - (cellDiagA c - cellDiagB c)) * cellMixCos c ^ 2 -
            2 * cellCoupling c * (cellCouplingSgn c * (cellMixCos c * cellMixSin c)) := by ring
      rw [h1, hc1, hprod, cellStiffOverlap]; field_simp [hD_ne]; linarith [hD_sq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc1_pos.ne')
  have hrel2 : (cellDisc c + (cellDiagA c - cellDiagB c)) * (cellCouplingSgn c * cellMixSin c) =
      2 * cellCoupling c * cellMixCos c := by
    have hmul : cellMixCos c *
        ((cellDisc c + (cellDiagA c - cellDiagB c)) * (cellCouplingSgn c * cellMixSin c) -
          2 * cellCoupling c * cellMixCos c) = 0 := by
      have h1 : cellMixCos c *
          ((cellDisc c + (cellDiagA c - cellDiagB c)) * (cellCouplingSgn c * cellMixSin c) -
            2 * cellCoupling c * cellMixCos c) =
          (cellDisc c + (cellDiagA c - cellDiagB c)) *
              (cellCouplingSgn c * (cellMixCos c * cellMixSin c)) -
            2 * cellCoupling c * cellMixCos c ^ 2 := by ring
      rw [h1, hc1, hprod, cellStiffOverlap]; field_simp [hD_ne]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc1_pos.ne')
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, cellDynMat, cellStiffVec, cellStiffEig, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    have hsg : sgn * (c.γ / Real.sqrt (c.m * c.j)) * (sgn * cellCouplingSgn c * cellMixSin c) =
        sgn ^ 2 * (cellCoupling c * (cellCouplingSgn c * cellMixSin c)) := by
      dsimp [cellCoupling]; ring
    rw [hsg, hsgn, one_mul]
    dsimp only [cellDiagA, cellDiagB, cellCoupling] at hrel ⊢
    linarith [hrel]
  · simp only [Fin.mk_one, Fin.isValue, cellDynMat, cellStiffVec, cellStiffEig, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    have hmul := congrArg (fun t ↦ sgn * t) hrel2
    dsimp only [cellDiagA, cellDiagB, cellCoupling] at hmul ⊢
    linarith [hmul]

/-- Exact soft eigenvector identity `cellDynMat c sgn *ᵥ s_sgn = λ_soft • s_sgn`. -/
theorem cellDynMat_mulVec_soft (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hγ : c.γ ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) :
    cellDynMat c sgn *ᵥ cellSoftVec c sgn = cellSoftEig c • cellSoftVec c sgn := by
  have he := cellDynMat_mulVec_stiff c hm hj hγ hsgn
  have horth := cellVec_orthonormal c hm hj hγ hsgn
  have hsym := cellDynMat_isHermitian c sgn
  have htr_T : (cellDynMat c sgn)ᵀ = cellDynMat c sgn := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hsym.eq
  have he_dot_s : cellStiffVec c sgn ⬝ᵥ (cellDynMat c sgn *ᵥ cellSoftVec c sgn) = 0 := by
    have h1 : cellStiffVec c sgn ⬝ᵥ (cellDynMat c sgn *ᵥ cellSoftVec c sgn) =
        (cellDynMat c sgn *ᵥ cellStiffVec c sgn) ⬝ᵥ cellSoftVec c sgn := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, htr_T]
    rw [h1, he, smul_dotProduct, horth.2.2, smul_eq_mul, mul_zero]
  have htr : cellStiffVec c sgn ⬝ᵥ (cellDynMat c sgn *ᵥ cellStiffVec c sgn) +
      cellSoftVec c sgn ⬝ᵥ (cellDynMat c sgn *ᵥ cellSoftVec c sgn) =
        cellDiagA c + cellDiagB c := by
    obtain ⟨_, _, hsum, _, _⟩ := cellMix_identities c hm hj hγ
    have hcs2 := cellCouplingSgn_sq c
    have hunit : cellMixCos c ^ 2 + sgn ^ 2 * cellCouplingSgn c ^ 2 * cellMixSin c ^ 2 = 1 := by
      rw [hsgn, hcs2]; linarith
    simp only [cellDynMat, cellDiagA, cellDiagB, cellStiffVec, cellSoftVec, dotProduct,
      Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc _ = (c.κ₁ / c.m + c.κ₂ / c.j) *
            (cellMixCos c ^ 2 + sgn ^ 2 * cellCouplingSgn c ^ 2 * cellMixSin c ^ 2) := by ring
      _ = c.κ₁ / c.m + c.κ₂ / c.j := by rw [hunit, mul_one]
  have hs_dot_s : cellSoftVec c sgn ⬝ᵥ (cellDynMat c sgn *ᵥ cellSoftVec c sgn) =
      cellSoftEig c := by
    have h1 : cellStiffVec c sgn ⬝ᵥ (cellDynMat c sgn *ᵥ cellStiffVec c sgn) =
        cellStiffEig c := by
      rw [he, dotProduct_smul, horth.1, smul_eq_mul, mul_one]
    have hsum : cellStiffEig c + cellSoftEig c = cellDiagA c + cellDiagB c := by
      dsimp [cellStiffEig, cellSoftEig]; ring
    linarith
  rw [cellVec_expand c hm hj hγ hsgn (cellDynMat c sgn *ᵥ cellSoftVec c sgn),
    he_dot_s, hs_dot_s, zero_smul, zero_add]

/-- Spectral action of `cellDynMat c sgn` in the orthonormal eigenbasis
`(cellStiffVec c sgn, cellSoftVec c sgn)`. -/
theorem cellDynMat_mulVec_spectral (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hγ : c.γ ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (v : Fin 2 → ℝ) :
    cellDynMat c sgn *ᵥ v =
      (cellStiffEig c * (cellStiffVec c sgn ⬝ᵥ v)) • cellStiffVec c sgn +
        (cellSoftEig c * (cellSoftVec c sgn ⬝ᵥ v)) • cellSoftVec c sgn := by
  conv_lhs => rw [cellVec_expand c hm hj hγ hsgn v]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    cellDynMat_mulVec_stiff c hm hj hγ hsgn, cellDynMat_mulVec_soft c hm hj hγ hsgn,
    smul_smul, smul_smul, mul_comm (cellStiffVec c sgn ⬝ᵥ v) (cellStiffEig c),
    mul_comm (cellSoftVec c sgn ⬝ᵥ v) (cellSoftEig c)]

/-- Spectral decomposition of the single-cell quadratic form in the `(e_sgn, s_sgn)` basis. -/
theorem cellDynMat_quadForm_spectral (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hγ : c.γ ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (cellDynMat c sgn *ᵥ v) =
      cellStiffEig c * (cellStiffVec c sgn ⬝ᵥ v) ^ 2 +
        cellSoftEig c * (cellSoftVec c sgn ⬝ᵥ v) ^ 2 := by
  have horth := cellVec_orthonormal c hm hj hγ hsgn
  conv_lhs => rw [cellVec_expand c hm hj hγ hsgn v]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    cellDynMat_mulVec_stiff c hm hj hγ hsgn, cellDynMat_mulVec_soft c hm hj hγ hsgn,
    add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, horth.1, horth.2.1, horth.2.2,
    dotProduct_comm (cellSoftVec c sgn) (cellStiffVec c sgn)]
  ring

/-- Squared norm of `cellDynMat c sgn *ᵥ v` in the `(e_sgn, s_sgn)` eigenbasis. -/
theorem cellDynMat_mulVec_sq (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hγ : c.γ ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (v : Fin 2 → ℝ) :
    (cellDynMat c sgn *ᵥ v) ⬝ᵥ (cellDynMat c sgn *ᵥ v) =
      cellStiffEig c ^ 2 * (cellStiffVec c sgn ⬝ᵥ v) ^ 2 +
        cellSoftEig c ^ 2 * (cellSoftVec c sgn ⬝ᵥ v) ^ 2 := by
  have horth := cellVec_orthonormal c hm hj hγ hsgn
  conv_lhs => rw [cellVec_expand c hm hj hγ hsgn v]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    cellDynMat_mulVec_stiff c hm hj hγ hsgn, cellDynMat_mulVec_soft c hm hj hγ hsgn,
    add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, horth.1, horth.2.1, horth.2.2,
    dotProduct_comm (cellSoftVec c sgn) (cellStiffVec c sgn)]
  ring

/-- Sum of squared opposite-chirality soft projections bound:
`(s_+ · v)² + (s_- · v)² ≤ (1 + |δ|) (v · v)`. -/
theorem cellSoftVec_sq_sum_le (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hγ : c.γ ≠ 0) (v : Fin 2 → ℝ) :
    (cellSoftVec c 1 ⬝ᵥ v) ^ 2 + (cellSoftVec c (-1) ⬝ᵥ v) ^ 2 ≤
      (1 + |cellStiffOverlap c|) * (v ⬝ᵥ v) := by
  obtain ⟨hc1, hc2, _, _, _⟩ := cellMix_identities c hm hj hγ
  have hcs2 := cellCouplingSgn_sq c
  have hlhs : (cellSoftVec c 1 ⬝ᵥ v) ^ 2 + (cellSoftVec c (-1) ⬝ᵥ v) ^ 2 =
      2 * cellMixSin c ^ 2 * v 0 ^ 2 + 2 * cellMixCos c ^ 2 * v 1 ^ 2 := by
    simp only [cellSoftVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (-(1 * cellCouplingSgn c * cellMixSin c) * v 0 + cellMixCos c * v 1) ^ 2 +
          (-(-1 * cellCouplingSgn c * cellMixSin c) * v 0 + cellMixCos c * v 1) ^ 2
        = 2 * cellCouplingSgn c ^ 2 * cellMixSin c ^ 2 * v 0 ^ 2 +
            2 * cellMixCos c ^ 2 * v 1 ^ 2 := by ring
      _ = _ := by rw [hcs2]; ring
  have hvv : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 := by simp [dotProduct, Fin.sum_univ_two]; ring
  have h1 : 2 * cellMixSin c ^ 2 ≤ 1 + |cellStiffOverlap c| := by
    rw [hc2]; linarith [neg_le_abs (cellStiffOverlap c)]
  have h2 : 2 * cellMixCos c ^ 2 ≤ 1 + |cellStiffOverlap c| := by
    rw [hc1]; linarith [le_abs_self (cellStiffOverlap c)]
  rw [hlhs, hvv]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Tight stiffness intervals for `paperChain`:
`γ ∈ (-820, -819.75)` and `κ₂ ∈ (26.071, 26.077)`. -/
private lemma paperChain_gamma_kappa2_tight :
    paperChain.γ ∈ Set.Ioo (-820 : ℝ) (-(81975 / 100)) ∧
      paperChain.κ₂ ∈ Set.Ioo (26071 / 1000 : ℝ) (26077 / 1000) := by
  have hpi := Real.pi_pos
  have hsqrt3 : Real.sqrt 3 ∈ Set.Ioo (173205 / 100000 : ℝ) (173206 / 100000) :=
    ⟨Real.lt_sqrt_of_sq_lt (by norm_num), by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
  have hcubic : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₂ ≤ 1 / 2 → t₁ < t₂ →
      3 * t₁ - 4 * t₁ ^ 3 < 3 * t₂ - 4 * t₂ ^ 3 := fun {t₁ t₂} _ _ hlt ↦ by
    have hdiff : (3 * t₂ - 4 * t₂ ^ 3) - (3 * t₁ - 4 * t₁ ^ 3) =
        (t₂ - t₁) * (3 - 4 * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2)) := by ring
    have hsq : t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 < 3 / 4 := by nlinarith
    linarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < 3 - 4 * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2))]
  have hsin_pi9 : Real.sin (Real.pi / 9) ∈ Set.Ioo (34202 / 100000 : ℝ) (34203 / 100000) := by
    have hs0 : 0 ≤ Real.sin (Real.pi / 9) :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
    have hs1 : Real.sin (Real.pi / 9) ≤ 1 / 2 := by
      rw [← Real.sin_pi_div_six]
      exact (Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith : Real.pi / 9 < Real.pi / 6)).le
    have htr : 3 * Real.sin (Real.pi / 9) - 4 * Real.sin (Real.pi / 9) ^ 3 = Real.sqrt 3 / 2 := by
      rw [← Real.sin_three_mul, show 3 * (Real.pi / 9) = Real.pi / 3 by ring, Real.sin_pi_div_three]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpos : 0 ≤ Real.sqrt 3 / 2 := by positivity
    refine ⟨by_contra fun hle ↦ ?_, by_contra fun hle ↦ ?_⟩ <;> push Not at hle
    · have hcub :=
        htr ▸ hle.eq_or_lt.elim (fun h ↦ by rw [h]) (fun h ↦ (hcubic hs0 (by norm_num) h).le)
      have : 3 ≤ 4 * (3 * (34202 / 100000 : ℝ) - 4 * (34202 / 100000) ^ 3) ^ 2 := by nlinarith
      norm_num at this
    · have hcub :=
        htr ▸ hle.eq_or_lt.elim (fun h ↦ by rw [h]) (fun h ↦ (hcubic (by norm_num) hs1 h).le)
      have : 4 * (3 * (34203 / 100000 : ℝ) - 4 * (34203 / 100000) ^ 3) ^ 2 ≤ 3 := by nlinarith
      norm_num at this
  have hcos_pi9 : Real.cos (Real.pi / 9) ∈ Set.Ioo (93968 / 100000 : ℝ) (93970 / 100000) := by
    have hc0 : 0 < Real.cos (Real.pi / 9) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hcs : Real.cos (Real.pi / 9) ^ 2 = 1 - Real.sin (Real.pi / 9) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi / 9)]
    exact ⟨by nlinarith only [hc0, hcs, hsin_pi9.1, hsin_pi9.2],
      by nlinarith only [hc0, hcs, hsin_pi9.1, hsin_pi9.2]⟩
  have hc70 : Real.cos (70 * Real.pi / 180) = Real.sin (Real.pi / 9) := by
    rw [show (70 * Real.pi / 180 : ℝ) = Real.pi / 2 - Real.pi / 9 by ring, Real.cos_pi_div_two_sub]
  have hs70 : Real.sin (70 * Real.pi / 180) = Real.cos (Real.pi / 9) := by
    rw [show (70 * Real.pi / 180 : ℝ) = Real.pi / 2 - Real.pi / 9 by ring, Real.sin_pi_div_two_sub]
  obtain ⟨hN, hR, hh0, htw, hka, hkb, hkpsi⟩ :=
    (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :
      paperTrussCell.design.numVertices = 6 ∧ paperTrussCell.design.radius = 36 / 1000 ∧
        paperTrussCell.design.initialHeight = 30 / 1000 ∧
        paperTrussCell.design.initialTwist = 70 * Real.pi / 180 ∧
        paperTrussCell.ka = 6055 ∧ paperTrussCell.kb = 3743 ∧
        paperTrussCell.kpsi = 7277 / 1000000)
  set a₀ := paperTrussCell.design.creaseLengthA 0 0
  set b₀ := paperTrussCell.design.creaseLengthB 0 0
  set P₀ := paperTrussCell.design.inwardProjection 0
  have ha2_pos : 0 < a₀ ^ 2 := sq_pos_of_pos (admissible_chainCellDesign.creaseLengthA_zero_pos 0)
  have hb2_pos : 0 < b₀ ^ 2 := sq_pos_of_pos (admissible_chainCellDesign.creaseLengthB_zero_pos 0)
  have ha2_eq : a₀ ^ 2 =
    (30 / 1000 : ℝ) ^ 2 + 4 * (36 / 1000) ^ 2 * Real.sin (Real.pi / 9) ^ 2 := by
    dsimp [a₀]; rw [KreslingDesign.creaseLengthA_sq, KreslingDesign.height_zero]
    simp only [hN, hR, hh0, htw, Nat.cast_ofNat, zero_div, zero_add]
    rw [show (70 * Real.pi / 180 / 2 - Real.pi / (2 * 6) : ℝ) = Real.pi / 9 by ring]
  have ha2_mem : a₀ ^ 2 ∈ Set.Ioo (150639 / 100000000 : ℝ) (150645 / 100000000) := by
    rw [ha2_eq]; exact ⟨by nlinarith only [hsin_pi9.1, hsin_pi9.2],
      by nlinarith only [hsin_pi9.1, hsin_pi9.2]⟩
  have hcos100 : Real.cos (70 * Real.pi / 180 + Real.pi / 6) =
      Real.sin (Real.pi / 9) * (Real.sqrt 3 / 2) - Real.cos (Real.pi / 9) * (1 / 2) := by
    rw [Real.cos_add, hc70, hs70, Real.cos_pi_div_six, Real.sin_pi_div_six]
  have hb2_eq : b₀ ^ 2 = (30 / 1000 : ℝ) ^ 2 + 4 * (36 / 1000) ^ 2 *
      ((1 - (Real.sin (Real.pi / 9) * (Real.sqrt 3 / 2) -
        Real.cos (Real.pi / 9) * (1 / 2))) / 2) := by
    have hhalf : Real.sin (70 * Real.pi / 180 / 2 + Real.pi / (2 * 6)) ^ 2 =
        (1 - (Real.sin (Real.pi / 9) * (Real.sqrt 3 / 2) -
          Real.cos (Real.pi / 9) * (1 / 2))) / 2 := by
      have h := Real.cos_two_mul (70 * Real.pi / 180 / 2 + Real.pi / (2 * 6))
      rw [show 2 * (70 * Real.pi / 180 / 2 + Real.pi / (2 * 6)) =
          70 * Real.pi / 180 + Real.pi / 6 by ring, hcos100] at h
      linarith [Real.sin_sq_add_cos_sq (70 * Real.pi / 180 / 2 + Real.pi / (2 * 6))]
    dsimp [b₀]; rw [KreslingDesign.creaseLengthB_sq, KreslingDesign.height_zero]
    simp only [hN, hR, hh0, htw, Nat.cast_ofNat, zero_div, zero_add, hhalf]
  have hb2_mem : b₀ ^ 2 ∈ Set.Ioo (394190 / 100000000 : ℝ) (394220 / 100000000) := by
    rw [hb2_eq]
    exact ⟨by nlinarith only [hsin_pi9.1, hsin_pi9.2, hcos_pi9.1, hsqrt3.1, hsqrt3.2],
      by nlinarith only [hsin_pi9.1, hcos_pi9.2, hsqrt3.1]⟩
  have hP_mem : P₀ ∈ Set.Ioo (188638 / 10000000 : ℝ) (188644 / 10000000) := by
    rw [show P₀ = (36 / 1000 : ℝ) * (Real.sqrt 3 / 2 - Real.sin (Real.pi / 9)) from by
      dsimp [P₀]; rw [KreslingDesign.inwardProjection_def]
      simp only [hN, hR, htw, Nat.cast_ofNat, zero_add, Real.cos_pi_div_six, hc70]]
    exact ⟨by linarith [hsqrt3.1, hsin_pi9.2], by linarith [hsqrt3.2, hsin_pi9.1]⟩
  have hs40_mem : Real.sin (70 * Real.pi / 180 - Real.pi / 6) ∈
      Set.Ioo (64277 / 100000 : ℝ) (64282 / 100000) := by
    rw [show 70 * Real.pi / 180 - Real.pi / 6 = 2 * (Real.pi / 9) by ring, Real.sin_two_mul]
    exact ⟨by nlinarith only [hsin_pi9.1, hcos_pi9.1],
      by nlinarith only [hsin_pi9.1, hsin_pi9.2, hcos_pi9.1, hcos_pi9.2]⟩
  have hs100_mem : Real.sin (70 * Real.pi / 180 + Real.pi / 6) ∈
      Set.Ioo (98479 / 100000 : ℝ) (98483 / 100000) := by
    rw [Real.sin_add, hs70, hc70, Real.cos_pi_div_six, Real.sin_pi_div_six]
    exact ⟨by nlinarith only [hcos_pi9.1, hsqrt3.1, hsin_pi9.1],
      by nlinarith only [hcos_pi9.1, hcos_pi9.2, hsqrt3.1, hsqrt3.2, hsin_pi9.2]⟩
  have hden_mem : P₀ ^ 2 + (30 / 1000 : ℝ) ^ 2 ∈
      Set.Ioo (125584 / 100000000 : ℝ) (125588 / 100000000) :=
    ⟨by nlinarith only [hP_mem.1], by nlinarith only [hP_mem.1, hP_mem.2]⟩
  have hden0 : P₀ ^ 2 + (30 / 1000 : ℝ) ^ 2 ≠ 0 := by positivity
  have hdiv : ∀ {x y xl xu yl yu : ℝ}, 0 < yl → 0 < xl → x ∈ Set.Ioo xl xu → y ∈ Set.Ioo yl yu →
      x / y ∈ Set.Ioo (xl / yu) (xu / yl) := fun {x y xl xu yl yu} hyl hxl hx hy ↦ by
    have hypos : 0 < y := lt_trans hyl hy.1
    exact ⟨lt_trans (div_lt_div_of_pos_left hxl hypos hy.2) (div_lt_div_of_pos_right hx.1 hypos),
      lt_trans (div_lt_div_of_pos_right hx.2 hypos)
        (div_lt_div_of_pos_left (lt_trans hxl (lt_trans hx.1 hx.2)) hyl hy.1)⟩
  have hqA := hdiv (by norm_num) (by norm_num) hs40_mem ha2_mem
  have hqB := hdiv (by norm_num) (by norm_num) hs100_mem hb2_mem
  have hden2_mem : (P₀ ^ 2 + (30 / 1000 : ℝ) ^ 2) ^ 2 ∈
      Set.Ioo ((125584 / 100000000 : ℝ) ^ 2) ((125588 / 100000000 : ℝ) ^ 2) :=
    ⟨by nlinarith only [hden_mem.1], by nlinarith only [hden_mem.1, hden_mem.2]⟩
  have hPc_mem : P₀ * Real.cos (Real.pi / 9) ∈
      Set.Ioo ((188638 / 10000000 : ℝ) * (93968 / 100000))
        ((188644 / 10000000 : ℝ) * (93970 / 100000)) :=
    ⟨by nlinarith only [hP_mem.1, hcos_pi9.1], by nlinarith only [hP_mem.1, hP_mem.2, hcos_pi9.1,
      hcos_pi9.2]⟩
  have hqP := hdiv (by norm_num) (by norm_num) hPc_mem hden2_mem
  have hγ_eq : paperChain.γ =
      -6 * 6055 * (30 / 1000) * (36 / 1000) ^ 2 *
          (Real.sin (70 * Real.pi / 180 - Real.pi / 6) / a₀ ^ 2) -
        6 * 3743 * (30 / 1000) * (36 / 1000) ^ 2 *
          (Real.sin (70 * Real.pi / 180 + Real.pi / 6) / b₀ ^ 2) +
        2 * 6 * (7277 / 1000000) * (36 / 1000) * (30 / 1000) *
          (P₀ * Real.cos (Real.pi / 9) / (P₀ ^ 2 + (30 / 1000 : ℝ) ^ 2) ^ 2) := by
    have hdef12 : paperTrussCell.stiffnessCoeff12 =
        paperTrussCell.design.numVertices * paperTrussCell.ka * paperTrussCell.design.gradA₀ 0 *
          paperTrussCell.design.gradA₀ 1 +
        paperTrussCell.design.numVertices * paperTrussCell.kb * paperTrussCell.design.gradB₀ 0 *
          paperTrussCell.design.gradB₀ 1 +
        2 * paperTrussCell.design.numVertices * paperTrussCell.kpsi *
          paperTrussCell.design.gradPsi₀ 0 * paperTrussCell.design.gradPsi₀ 1 := rfl
    change paperTrussCell.stiffnessCoeff12 = _
    rw [hdef12, KreslingDesign.gradA₀_zero, KreslingDesign.gradA₀_one,
      KreslingDesign.gradB₀_zero, KreslingDesign.gradB₀_one,
      KreslingDesign.gradPsi₀_zero, KreslingDesign.gradPsi₀_one]
    simp only [hN, hR, hh0, htw, hka, hkb, hkpsi, Nat.cast_ofNat, hs70]
    field_simp [ha2_pos.ne', hb2_pos.ne', hden0]; ring
  have hγ_mem : paperChain.γ ∈ Set.Ioo (-820 : ℝ) (-(81975 / 100)) := by
    rw [hγ_eq]
    exact ⟨by linarith only [hqA.2, hqB.2, hqP.1], by linarith only [hqA.1, hqB.1, hqP.2]⟩
  have hs40_sq : Real.sin (70 * Real.pi / 180 - Real.pi / 6) ^ 2 ∈
      Set.Ioo ((64277 / 100000 : ℝ) ^ 2) ((64282 / 100000 : ℝ) ^ 2) :=
    ⟨by nlinarith only [hs40_mem.1], by nlinarith only [hs40_mem.1, hs40_mem.2]⟩
  have hs100_sq : Real.sin (70 * Real.pi / 180 + Real.pi / 6) ^ 2 ∈
      Set.Ioo ((98479 / 100000 : ℝ) ^ 2) ((98483 / 100000 : ℝ) ^ 2) :=
    ⟨by nlinarith only [hs100_mem.1], by nlinarith only [hs100_mem.1, hs100_mem.2]⟩
  have hc9_sq : Real.cos (Real.pi / 9) ^ 2 ∈
      Set.Ioo ((93968 / 100000 : ℝ) ^ 2) ((93970 / 100000 : ℝ) ^ 2) :=
    ⟨by nlinarith only [hcos_pi9.1], by nlinarith only [hcos_pi9.1, hcos_pi9.2]⟩
  have hqA2 := hdiv (by norm_num) (by norm_num) hs40_sq ha2_mem
  have hqB2 := hdiv (by norm_num) (by norm_num) hs100_sq hb2_mem
  have hqP2 := hdiv (by norm_num) (by norm_num) hc9_sq hden2_mem
  have hκ₂_eq : paperChain.κ₂ =
      6 * 6055 * (36 / 1000) ^ 4 *
          (Real.sin (70 * Real.pi / 180 - Real.pi / 6) ^ 2 / a₀ ^ 2) +
        6 * 3743 * (36 / 1000) ^ 4 *
          (Real.sin (70 * Real.pi / 180 + Real.pi / 6) ^ 2 / b₀ ^ 2) +
        2 * 6 * (7277 / 1000000) * (36 / 1000) ^ 2 * (30 / 1000) ^ 2 *
          (Real.cos (Real.pi / 9) ^ 2 / (P₀ ^ 2 + (30 / 1000 : ℝ) ^ 2) ^ 2) := by
    have hdef22 : paperTrussCell.stiffnessCoeff22 =
        paperTrussCell.design.numVertices * paperTrussCell.ka *
          paperTrussCell.design.gradA₀ 1 ^ 2 +
        paperTrussCell.design.numVertices * paperTrussCell.kb *
          paperTrussCell.design.gradB₀ 1 ^ 2 +
        2 * paperTrussCell.design.numVertices * paperTrussCell.kpsi *
          paperTrussCell.design.gradPsi₀ 1 ^ 2 := rfl
    change paperTrussCell.stiffnessCoeff22 = _
    rw [hdef22, KreslingDesign.gradA₀_one, KreslingDesign.gradB₀_one,
      KreslingDesign.gradPsi₀_one]
    simp only [hN, hR, hh0, htw, hka, hkb, hkpsi, Nat.cast_ofNat, hs70]
    field_simp [ha2_pos.ne', hb2_pos.ne', hden0]; ring
  have hκ₂_mem : paperChain.κ₂ ∈ Set.Ioo (26071 / 1000 : ℝ) (26077 / 1000) := by
    rw [hκ₂_eq]
    exact ⟨by linarith only [hqA2.1, hqB2.1, hqP2.1], by linarith only [hqA2.2, hqB2.2, hqP2.2]⟩
  exact ⟨hγ_mem, hκ₂_mem⟩

/-- Certified parameter intervals for the mass-normalized `paperChain` single-cell entries. -/
theorem paperChain_cell_entry_bounds :
    cellDiagA paperChain ∈ Set.Ioo (456649 : ℝ) 456701 ∧
      cellDiagB paperChain ∈ Set.Ioo (385090 : ℝ) 385190 ∧
      cellCoupling paperChain ∈ Set.Ioo (-411000 : ℝ) (-410820) := by
  obtain ⟨hγ, hκ₂⟩ := paperChain_gamma_kappa2_tight
  have ha : cellDiagA paperChain ∈ Set.Ioo (456649 : ℝ) 456701 := by
    rw [cellDiagA, paperChain_κ₁, paperChain_m]
    exact ⟨by linarith [stiffnessCoeff11_paperTrussCell_mem.1],
      by linarith [stiffnessCoeff11_paperTrussCell_mem.2]⟩
  have hb : cellDiagB paperChain ∈ Set.Ioo (385090 : ℝ) 385190 := by
    rw [cellDiagB, paperChain_j]
    exact ⟨by linarith [hκ₂.1], by linarith [hκ₂.2]⟩
  have hmj : paperChain.m * paperChain.j = (588 / 10000 : ℝ) * (677 / 10000000) := rfl
  have hsmj : Real.sqrt (paperChain.m * paperChain.j) ∈
      Set.Ioo (199518 / 100000000 : ℝ) (199519 / 100000000) := by
    rw [hmj]
    exact ⟨Real.lt_sqrt_of_sq_lt (by norm_num), by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
  have hsmj_pos : 0 < Real.sqrt (paperChain.m * paperChain.j) := lt_trans (by norm_num) hsmj.1
  have hg : cellCoupling paperChain ∈ Set.Ioo (-411000 : ℝ) (-410820) := by
    rw [cellCoupling]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hsmj_pos]; nlinarith only [hγ.1, hsmj.1]
    · rw [div_lt_iff₀ hsmj_pos]; nlinarith only [hγ.2, hsmj.2]
  exact ⟨ha, hb, hg⟩

/-- Certified single-cell spectral bounds for `paperChain`:
`0 < λ_soft < 8600`, `833000 < λ_stiff < 834000`, and `|e_+ · e_-| < 9 / 100`. -/
theorem paperChain_cell_spectral_bounds :
    0 < cellSoftEig paperChain ∧ cellSoftEig paperChain < 8600 ∧
      833000 < cellStiffEig paperChain ∧ cellStiffEig paperChain < 834000 ∧
      |cellStiffOverlap paperChain| < 9 / 100 := by
  obtain ⟨ha, hb, hg⟩ := paperChain_cell_entry_bounds
  set a := cellDiagA paperChain
  set b := cellDiagB paperChain
  set g := cellCoupling paperChain
  set D := cellDisc paperChain
  have hD_sq : D ^ 2 = (a - b) ^ 2 + 4 * g ^ 2 := Real.sq_sqrt (by positivity)
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  have hD_mem : D ∈ Set.Ioo (824700 : ℝ) 825200 := by
    have hlo : (824700 : ℝ) ^ 2 < D ^ 2 := by
      rw [hD_sq]; nlinarith only [ha.1, ha.2, hb.1, hb.2, hg.1, hg.2]
    have hhi : D ^ 2 < (825200 : ℝ) ^ 2 := by
      rw [hD_sq]; nlinarith only [ha.1, ha.2, hb.1, hb.2, hg.1, hg.2]
    exact ⟨by nlinarith only [hD_nn, hlo], by nlinarith only [hD_nn, hhi]⟩
  have hstiff_lo : 833000 < cellStiffEig paperChain := by
    change 833000 < (a + b + D) / 2; linarith only [ha.1, hb.1, hD_mem.1]
  have hstiff_hi : cellStiffEig paperChain < 834000 := by
    change (a + b + D) / 2 < 834000; linarith only [ha.2, hb.2, hD_mem.2]
  have hprod : cellSoftEig paperChain * cellStiffEig paperChain = a * b - g ^ 2 := by
    change (a + b - D) / 2 * ((a + b + D) / 2) = a * b - g ^ 2
    calc (a + b - D) / 2 * ((a + b + D) / 2) = ((a + b) ^ 2 - D ^ 2) / 4 := by ring
      _ = ((a + b) ^ 2 - ((a - b) ^ 2 + 4 * g ^ 2)) / 4 := by rw [hD_sq]
      _ = a * b - g ^ 2 := by ring
  have hdet_pos : 0 < a * b - g ^ 2 := by
    nlinarith only [ha.1, hb.1, hg.1, hg.2]
  have hdet_hi : a * b - g ^ 2 < 7145000000 := by
    nlinarith only [ha.1, ha.2, hb.1, hb.2, hg.1, hg.2]
  have hsoft_pos : 0 < cellSoftEig paperChain := by
    nlinarith only [hprod, hdet_pos, hstiff_lo]
  have hsoft_hi : cellSoftEig paperChain < 8600 := by
    nlinarith only [hprod, hdet_hi, hstiff_lo]
  have hδ : |cellStiffOverlap paperChain| < 9 / 100 := by
    change |(a - b) / D| < 9 / 100
    rw [abs_div, abs_of_pos (lt_trans (by norm_num) hD_mem.1),
      div_lt_iff₀ (lt_trans (by norm_num) hD_mem.1)]
    have hab : |a - b| < 72000 := by
      rw [abs_lt]; exact ⟨by linarith only [ha.1, hb.2], by linarith only [ha.2, hb.1]⟩
    linarith only [hab, hD_mem.1]
  exact ⟨hsoft_pos, hsoft_hi, hstiff_lo, hstiff_hi, hδ⟩

/-- The truncated chain dynamical matrix for `paperChain` is positive semidefinite for all `L`. -/
theorem truncatedChainMat_posSemidef_paperChain (L : ℕ) :
    (truncatedChainMat paperChain L).PosSemidef := by
  obtain ⟨ha, hb, hg⟩ := paperChain_cell_entry_bounds
  have hm : (0 : ℝ) < paperChain.m := by rw [paperChain_m]; norm_num
  have hj : (0 : ℝ) < paperChain.j := by rw [paperChain_j]; norm_num
  have hκ₁ : (0 : ℝ) < paperChain.κ₁ := by
    rw [paperChain_κ₁]; linarith [stiffnessCoeff11_paperTrussCell_mem.1]
  have hdet : paperChain.γ ^ 2 < paperChain.κ₁ * paperChain.κ₂ := by
    have hmj : 0 < paperChain.m * paperChain.j := mul_pos hm hj
    have hsq : Real.sqrt (paperChain.m * paperChain.j) ^ 2 = paperChain.m * paperChain.j :=
      Real.sq_sqrt hmj.le
    have h1 : cellCoupling paperChain ^ 2 < cellDiagA paperChain * cellDiagB paperChain := by
      nlinarith only [ha.1, hb.1, hg.1, hg.2]
    rw [cellCoupling, cellDiagA, cellDiagB, div_pow, hsq, div_mul_div_comm] at h1
    exact (div_lt_div_iff_of_pos_right hmj).mp h1
  exact truncatedChainMat_posSemidef paperChain hm hj hκ₁ hdet L

end SingleCellSpectrum

end Papers.arxiv_2303_04323

end
