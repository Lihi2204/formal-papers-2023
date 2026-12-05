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
public import Papers.arxiv_2303_04323.BoundaryStates
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Positivity

/-!
# Bulk-Band Subspaces and Two-Sided Bulk Gap in the Finite Kresling Chain

This module develops shared site-slice and single-cell helpers together with the bulk-band
spectral separation analysis of Section III (, Fig. 2(c)) of Li, Miyazawa,
Yamaguchi, Kevrekidis, and Yang (`arXiv:2303.04323v1`) on top of the truncated alternating-chirality
dynamical matrix `truncatedChainMat c L` from `Papers.arxiv_2303_04323.BoundaryStates`:

1. **Shared Site-Slice & Single-Cell Helpers**: positivity of `paperChain.m` and `paperChain.j`,
   Euclidean norm-squared dot-product identity `norm_sq_eucl`, bond-sign and stiff-vector
   orthogonality identities, site-slice dot-product helpers `dotProduct_site_eq` and
   `dotProduct_site_split`, and the site-wise action formulas `truncatedChainMat_mulVec_site`,
   `truncatedChainMat_mulVec_site_zero`, and `truncatedChainMat_mulVec_site_interior`.
2. **Bulk-Band Subspaces & Two-Sided Bulk Gap (`1 ≤ L`)**: construction of the
   `(2 L - 1)`-dimensional soft bulk subspace `lowerBulkSubspace` and stiff dipole subspace
   `upperBulkSubspace`, Rayleigh upper/lower bounds `≤ 19000` and `≥ 1515000` on `paperChain`, and
   the two-sided bulk-band separation theorem `truncatedChainMat_bulk_gap_paperChain` showing at
   most two in-gap modes in `(19000, 1515000)`.

All results are proved under standard Lean axioms.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2303_04323

/-! ### Matrix Polarization, Site-Slice, and Single-Cell Helpers -/

section Helpers

/-- Positivity of the translational mass `paperChain.m`. -/
theorem paperChain_m_pos : (0 : ℝ) < paperChain.m := by rw [paperChain_m]; norm_num

/-- Positivity of the rotational inertia `paperChain.j`. -/
theorem paperChain_j_pos : (0 : ℝ) < paperChain.j := by rw [paperChain_j]; norm_num

/-- Squared Euclidean norm expressed as a dot product on `EuclideanSpace ℝ n`. -/
theorem norm_sq_eucl {n : Type*} [Fintype n] (x : EuclideanSpace ℝ n) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]; simp [dotProduct, sq]

private lemma polarization_dotProduct_mulVec {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (y x : n → ℝ) :
    4 * (y ⬝ᵥ (A *ᵥ x)) = (x + y) ⬝ᵥ (A *ᵥ (x + y)) - (x - y) ⬝ᵥ (A *ᵥ (x - y)) := by
  have hT : Aᵀ = A := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  have hsym : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hT, dotProduct_comm]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, hsym]
  ring

private lemma truncatedChainMat_dotProduct_mulVec (c : AlternatingChainParams) {L : ℕ}
    (hL : 0 < L) (y x : Fin (2 * L) × Fin 2 → ℝ) :
    y ⬝ᵥ (truncatedChainMat c L *ᵥ x) =
      (fun α ↦ y (⟨0, by omega⟩, α)) ⬝ᵥ (cellDynMat c (-1) *ᵥ fun α ↦ x (⟨0, by omega⟩, α)) +
      (∑ b : Fin (2 * L - 1),
        (fun α ↦ y (⟨b.1, by omega⟩, α) - y (⟨b.1 + 1, by omega⟩, α)) ⬝ᵥ
          (cellDynMat c (bondSgn b.1) *ᵥ
            fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α))) +
      (fun α ↦ y (⟨2 * L - 1, by omega⟩, α)) ⬝ᵥ
        (cellDynMat c (-1) *ᵥ fun α ↦ x (⟨2 * L - 1, by omega⟩, α)) := by
  have h4 := polarization_dotProduct_mulVec (truncatedChainMat_isHermitian c L) y x
  rw [truncatedChainMat_quadForm c hL (x + y), truncatedChainMat_quadForm c hL (x - y)] at h4
  have hpol : ∀ (D : Matrix (Fin 2) (Fin 2) ℝ), D.IsHermitian → ∀ (u v : Fin 2 → ℝ),
      (u + v) ⬝ᵥ (D *ᵥ (u + v)) - (u - v) ⬝ᵥ (D *ᵥ (u - v)) = 4 * (v ⬝ᵥ (D *ᵥ u)) :=
    fun D hD u v ↦ (polarization_dotProduct_mulVec hD v u).symm
  have h0 := hpol _ (cellDynMat_isHermitian c (-1))
    (fun α ↦ x (⟨0, by omega⟩, α)) (fun α ↦ y (⟨0, by omega⟩, α))
  have h1 := hpol _ (cellDynMat_isHermitian c (-1))
    (fun α ↦ x (⟨2 * L - 1, by omega⟩, α)) (fun α ↦ y (⟨2 * L - 1, by omega⟩, α))
  have hsum :
      (∑ b : Fin (2 * L - 1),
        (fun α ↦ (x + y) (⟨b.1, by omega⟩, α) - (x + y) (⟨b.1 + 1, by omega⟩, α)) ⬝ᵥ
          (cellDynMat c (bondSgn b.1) *ᵥ
            fun α ↦ (x + y) (⟨b.1, by omega⟩, α) - (x + y) (⟨b.1 + 1, by omega⟩, α))) -
      (∑ b : Fin (2 * L - 1),
        (fun α ↦ (x - y) (⟨b.1, by omega⟩, α) - (x - y) (⟨b.1 + 1, by omega⟩, α)) ⬝ᵥ
          (cellDynMat c (bondSgn b.1) *ᵥ
            fun α ↦ (x - y) (⟨b.1, by omega⟩, α) - (x - y) (⟨b.1 + 1, by omega⟩, α))) =
      4 * ∑ b : Fin (2 * L - 1),
        (fun α ↦ y (⟨b.1, by omega⟩, α) - y (⟨b.1 + 1, by omega⟩, α)) ⬝ᵥ
          (cellDynMat c (bondSgn b.1) *ᵥ
            fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hp : (fun α ↦ (x + y) (⟨b.1, by omega⟩, α) - (x + y) (⟨b.1 + 1, by omega⟩, α)) =
        (fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) +
        (fun α ↦ y (⟨b.1, by omega⟩, α) - y (⟨b.1 + 1, by omega⟩, α)) := by
      ext α; simp only [Pi.add_apply]; ring
    have hm : (fun α ↦ (x - y) (⟨b.1, by omega⟩, α) - (x - y) (⟨b.1 + 1, by omega⟩, α)) =
        (fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) -
        (fun α ↦ y (⟨b.1, by omega⟩, α) - y (⟨b.1 + 1, by omega⟩, α)) := by
      ext α; simp only [Pi.sub_apply]; ring
    rw [hp, hm]
    exact hpol _ (cellDynMat_isHermitian c (bondSgn b.1)) _ _
  have h0' : (fun α ↦ (x + y) (⟨0, by omega⟩, α)) ⬝ᵥ
        (cellDynMat c (-1) *ᵥ fun α ↦ (x + y) (⟨0, by omega⟩, α)) -
      (fun α ↦ (x - y) (⟨0, by omega⟩, α)) ⬝ᵥ
        (cellDynMat c (-1) *ᵥ fun α ↦ (x - y) (⟨0, by omega⟩, α)) =
      4 * ((fun α ↦ y (⟨0, by omega⟩, α)) ⬝ᵥ
        (cellDynMat c (-1) *ᵥ fun α ↦ x (⟨0, by omega⟩, α))) := h0
  have h1' : (fun α ↦ (x + y) (⟨2 * L - 1, by omega⟩, α)) ⬝ᵥ
        (cellDynMat c (-1) *ᵥ fun α ↦ (x + y) (⟨2 * L - 1, by omega⟩, α)) -
      (fun α ↦ (x - y) (⟨2 * L - 1, by omega⟩, α)) ⬝ᵥ
        (cellDynMat c (-1) *ᵥ fun α ↦ (x - y) (⟨2 * L - 1, by omega⟩, α)) =
      4 * ((fun α ↦ y (⟨2 * L - 1, by omega⟩, α)) ⬝ᵥ
        (cellDynMat c (-1) *ᵥ fun α ↦ x (⟨2 * L - 1, by omega⟩, α))) := h1
  linarith

private lemma cellStiffVec_bondSgn_succ (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hγ : c.γ ≠ 0) (k : ℕ) :
    cellStiffVec c (bondSgn k) ⬝ᵥ cellStiffVec c (bondSgn (k + 1)) = cellStiffOverlap c := by
  by_cases hk : Even k
  · have hk1 : ¬Even (k + 1) := by rcases hk with ⟨m, rfl⟩; intro ⟨n, hn⟩; omega
    simp [bondSgn_def, hk, hk1, cellStiffVec_overlap c hm hj hγ]
  · have hk1 : Even (k + 1) := (Nat.not_even_iff_odd.mp hk).add_one
    simp [bondSgn_def, hk, hk1, dotProduct_comm, cellStiffVec_overlap c hm hj hγ]

/-- The final interior bond `2 * L - 2` has positive chirality sign (`1`) for `1 ≤ L`. -/
theorem bondSgn_two_mul_sub_two (L : ℕ) (hL : 1 ≤ L) : bondSgn (2 * L - 2) = 1 := by
  simp [bondSgn_def, show Even (2 * L - 2) from ⟨L - 1, by omega⟩]

/-- Orthogonal component of `cellStiffVec c (-1)` relative to `cellStiffVec c 1` along
`cellSoftVec c 1`. -/
theorem cellStiff_orth_component (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hγ : c.γ ≠ 0) :
    cellStiffVec c (-1) - cellStiffOverlap c • cellStiffVec c 1 =
      (cellSoftVec c 1 ⬝ᵥ cellStiffVec c (-1)) • cellSoftVec c 1 := by
  have hexp := cellVec_expand c hm hj hγ (sgn := 1) (by norm_num) (cellStiffVec c (-1))
  rw [cellStiffVec_overlap c hm hj hγ] at hexp
  ext α
  have h := congrFun hexp α
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  linarith

/-- Dot product of a vector supported at a single site `k : Fin N` with `z : Fin N × Fin 2 → ℝ`. -/
theorem dotProduct_site_eq {N : ℕ} (k : Fin N) (w : Fin 2 → ℝ) (z : Fin N × Fin 2 → ℝ) :
    (fun p : Fin N × Fin 2 ↦ if p.1 = k then w p.2 else 0) ⬝ᵥ z =
      w ⬝ᵥ (fun α ↦ z (k, α)) := by
  simp only [dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · exact Finset.sum_congr rfl fun α _ ↦ by simp
  · intro i _ hi; exact Finset.sum_eq_zero fun α _ ↦ by simp [hi]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- Decomposition of a dot product on `Fin N × Fin 2 → ℝ` as a sum over sites `k : Fin N`. -/
theorem dotProduct_site_split {N : ℕ} (x y : Fin N × Fin 2 → ℝ) :
    x ⬝ᵥ y = ∑ k : Fin N, (fun α ↦ x (k, α)) ⬝ᵥ (fun α ↦ y (k, α)) := by
  simp only [dotProduct, Fintype.sum_prod_type]

private lemma sum_fin_bond_lo {L : ℕ} (hL : 1 ≤ L) (f : Fin (2 * L - 1) → ℝ) :
    (∑ b : Fin (2 * L - 1), f b) =
      ∑ k : Fin (2 * L), if hk : k.1 < 2 * L - 1 then f ⟨k.1, hk⟩ else 0 := by
  symm
  rw [Fintype.sum_equiv (finCongr (show 2 * L = (2 * L - 1) + 1 by omega))
      (fun k : Fin (2 * L) ↦ if hk : k.1 < 2 * L - 1 then f ⟨k.1, hk⟩ else 0)
      (fun m : Fin ((2 * L - 1) + 1) ↦ if hm : m.1 < 2 * L - 1 then f ⟨m.1, hm⟩ else 0)
      (fun _ ↦ rfl),
    Fin.sum_univ_castSucc, dite_eq_right (by simp), add_zero]
  exact Finset.sum_congr rfl fun b _ ↦ by simp

private lemma sum_fin_bond_hi {L : ℕ} (hL : 1 ≤ L) (f : Fin (2 * L - 1) → ℝ) :
    (∑ b : Fin (2 * L - 1), f b) =
      ∑ k : Fin (2 * L), if hk : 0 < k.1 then f ⟨k.1 - 1, by omega⟩ else 0 := by
  symm
  rw [Fintype.sum_equiv (finCongr (show 2 * L = (2 * L - 1) + 1 by omega))
      (fun k : Fin (2 * L) ↦ if hk : 0 < k.1 then f ⟨k.1 - 1, by omega⟩ else 0)
      (fun m : Fin ((2 * L - 1) + 1) ↦ if hm : 0 < m.1 then f ⟨m.1 - 1, by omega⟩ else 0)
      (fun _ ↦ rfl),
    Fin.sum_univ_succ, dite_eq_right (by simp), zero_add]
  exact Finset.sum_congr rfl fun b _ ↦ by simp

/-- Site-wise action of `truncatedChainMat c L` at any site `k : Fin (2 * L)`. -/
theorem truncatedChainMat_mulVec_site (c : AlternatingChainParams) {L : ℕ} (hL : 1 ≤ L)
    (x : Fin (2 * L) × Fin 2 → ℝ) (k : Fin (2 * L)) :
    (fun α ↦ (truncatedChainMat c L *ᵥ x) (k, α)) =
      (if _ : k.1 = 0 then cellDynMat c (-1) *ᵥ (fun α ↦ x (⟨0, by omega⟩, α)) else 0) +
      (if _ : k.1 < 2 * L - 1 then
          cellDynMat c (bondSgn k.1) *ᵥ
            (fun α ↦ x (⟨k.1, by omega⟩, α) - x (⟨k.1 + 1, by omega⟩, α))
        else 0) -
      (if _ : 0 < k.1 then
          cellDynMat c (bondSgn (k.1 - 1)) *ᵥ
            (fun α ↦ x (⟨k.1 - 1, by omega⟩, α) - x (⟨k.1, by omega⟩, α))
        else 0) +
      (if _ : k.1 = 2 * L - 1 then
          cellDynMat c (-1) *ᵥ (fun α ↦ x (⟨2 * L - 1, by omega⟩, α))
        else 0) := by
  ext α
  let w : Fin 2 → ℝ := Pi.single α 1
  let y : Fin (2 * L) × Fin 2 → ℝ := fun p ↦ if p.1 = k then w p.2 else 0
  have hwd : ∀ u : Fin 2 → ℝ, w ⬝ᵥ u = u α := fun u ↦ by
    fin_cases α <;> simp [w, dotProduct, Fin.sum_univ_two]
  have hlhs : y ⬝ᵥ (truncatedChainMat c L *ᵥ x) = (truncatedChainMat c L *ᵥ x) (k, α) := by
    rw [dotProduct_site_eq, hwd]
  have hrhs := truncatedChainMat_dotProduct_mulVec c hL y x
  rw [hlhs] at hrhs
  have hsite_dot : ∀ (i : Fin (2 * L)) (u : Fin 2 → ℝ),
      (fun β ↦ y (i, β)) ⬝ᵥ u = if i.1 = k.1 then u α else 0 := fun i u ↦ by
    by_cases h : i.1 = k.1
    · simp only [y, Fin.ext h, ↓reduceIte, hwd]
    · simp [y, Fin.ne_of_val_ne h, h]
  have hsum : (∑ b : Fin (2 * L - 1),
      (fun β ↦ y (⟨b.1, by omega⟩, β) - y (⟨b.1 + 1, by omega⟩, β)) ⬝ᵥ
        (cellDynMat c (bondSgn b.1) *ᵥ
          fun β ↦ x (⟨b.1, by omega⟩, β) - x (⟨b.1 + 1, by omega⟩, β))) =
      (if _ : k.1 < 2 * L - 1 then
          (cellDynMat c (bondSgn k.1) *ᵥ
            fun β ↦ x (⟨k.1, by omega⟩, β) - x (⟨k.1 + 1, by omega⟩, β)) α
        else 0) -
      (if _ : 0 < k.1 then
          (cellDynMat c (bondSgn (k.1 - 1)) *ᵥ
            fun β ↦ x (⟨k.1 - 1, by omega⟩, β) - x (⟨k.1, by omega⟩, β)) α
        else 0) := by
    have hsplit : ∀ b : Fin (2 * L - 1),
        (fun β ↦ y (⟨b.1, by omega⟩, β) - y (⟨b.1 + 1, by omega⟩, β)) ⬝ᵥ
          (cellDynMat c (bondSgn b.1) *ᵥ
            fun β ↦ x (⟨b.1, by omega⟩, β) - x (⟨b.1 + 1, by omega⟩, β)) =
        (if b.1 = k.1 then
          (cellDynMat c (bondSgn b.1) *ᵥ
            fun β ↦ x (⟨b.1, by omega⟩, β) - x (⟨b.1 + 1, by omega⟩, β)) α else 0) -
        (if b.1 + 1 = k.1 then
          (cellDynMat c (bondSgn b.1) *ᵥ
            fun β ↦ x (⟨b.1, by omega⟩, β) - x (⟨b.1 + 1, by omega⟩, β)) α else 0) := fun b ↦ by
      change ((fun β ↦ y (⟨b.1, by omega⟩, β)) - (fun β ↦ y (⟨b.1 + 1, by omega⟩, β))) ⬝ᵥ _ = _
      rw [sub_dotProduct]
      congr 1 <;> simpa using hsite_dot _ _
    simp_rw [hsplit, Finset.sum_sub_distrib]
    rw [sum_fin_bond_lo hL, sum_fin_bond_hi hL]
    congr 1
    · rw [Finset.sum_eq_single k]
      · by_cases hk : k.1 < 2 * L - 1 <;> simp [hk]
      · intro i _ hi; have : i.1 ≠ k.1 := fun h ↦ hi (Fin.ext h); split_ifs <;> simp
      · intro h; exact absurd (Finset.mem_univ k) h
    · rw [Finset.sum_eq_single k]
      · by_cases hk : 0 < k.1
        · simp [hk, show k.1 - 1 + 1 = k.1 by omega]
        · simp [hk]
      · intro i _ hi
        by_cases hi0 : 0 < i.1
        · simp [hi0, show i.1 - 1 + 1 ≠ k.1 from fun h ↦ hi (Fin.ext (by omega))]
        · simp [hi0]
      · intro h; exact absurd (Finset.mem_univ k) h
  have ht0 : (fun β ↦ y (⟨0, by omega⟩, β)) ⬝ᵥ
        (cellDynMat c (-1) *ᵥ fun β ↦ x (⟨0, by omega⟩, β)) =
      if k.1 = 0 then (cellDynMat c (-1) *ᵥ fun β ↦ x (⟨0, by omega⟩, β)) α else 0 := by
    rw [hsite_dot]; by_cases h : k.1 = 0 <;> simp [h, Ne.symm]
  have ht1 : (fun β ↦ y (⟨2 * L - 1, by omega⟩, β)) ⬝ᵥ
        (cellDynMat c (-1) *ᵥ fun β ↦ x (⟨2 * L - 1, by omega⟩, β)) =
      if k.1 = 2 * L - 1 then
        (cellDynMat c (-1) *ᵥ fun β ↦ x (⟨2 * L - 1, by omega⟩, β)) α
      else 0 := by
    rw [hsite_dot]; by_cases h : k.1 = 2 * L - 1 <;> simp [h, Ne.symm]
  rw [hrhs, ht0, ht1, hsum]
  simp only [Pi.add_apply, Pi.sub_apply, dite_apply, Pi.zero_apply]
  split_ifs <;> simp <;> ring

/-- Action of `truncatedChainMat c L` at the left boundary site `0`. -/
theorem truncatedChainMat_mulVec_site_zero (c : AlternatingChainParams) {L : ℕ} (hL : 1 ≤ L)
    (x : Fin (2 * L) × Fin 2 → ℝ) :
    (fun α ↦ (truncatedChainMat c L *ᵥ x) (⟨0, by omega⟩, α)) =
      cellDynMat c (-1) *ᵥ (fun α ↦ x (⟨0, by omega⟩, α)) +
        cellDynMat c 1 *ᵥ (fun α ↦ x (⟨0, by omega⟩, α) - x (⟨1, by omega⟩, α)) := by
  rw [truncatedChainMat_mulVec_site c hL x ⟨0, by omega⟩]
  dsimp only
  rw [dite_eq_left rfl, dite_eq_left (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), bondSgn_zero]
  ext α; simp

/-- Action of `truncatedChainMat c L` at an interior site `0 < k < 2 * L - 1`. -/
theorem truncatedChainMat_mulVec_site_interior (c : AlternatingChainParams) {L : ℕ}
    (hL : 1 ≤ L) (x : Fin (2 * L) × Fin 2 → ℝ) {k : ℕ} (hk0 : 0 < k) (hk1 : k < 2 * L - 1) :
    (fun α ↦ (truncatedChainMat c L *ᵥ x) (⟨k, by omega⟩, α)) =
      cellDynMat c (bondSgn k) *ᵥ (fun α ↦ x (⟨k, by omega⟩, α) - x (⟨k + 1, by omega⟩, α)) -
        cellDynMat c (bondSgn (k - 1)) *ᵥ
          (fun α ↦ x (⟨k - 1, by omega⟩, α) - x (⟨k, by omega⟩, α)) := by
  rw [truncatedChainMat_mulVec_site c hL x ⟨k, by omega⟩]
  dsimp only
  rw [dite_eq_right (by omega), dite_eq_left hk1, dite_eq_left hk0, dite_eq_right (by omega)]
  ext α; simp

end Helpers

/-! ### Bulk-Band Subspaces & Two-Sided Bulk Gap (`1 ≤ L`) -/

section BulkGap

/-- Linear map collecting the `2 L + 1` stiff bond projections
`x_0 · e_-`, `x_{2 L - 1} · e_-`, and `(x_b - x_{b + 1}) · e_{sgn b}`. -/
noncomputable def stiffBondProjOp (c : AlternatingChainParams) (L : ℕ) :
    (Fin (2 * L) × Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 ⊕ Fin (2 * L - 1) → ℝ) where
  toFun x idx :=
    if hL : 0 < L then
      match idx with
      | Sum.inl 0 => (fun α ↦ x (⟨0, by omega⟩, α)) ⬝ᵥ cellStiffVec c (-1)
      | Sum.inl 1 => (fun α ↦ x (⟨2 * L - 1, by omega⟩, α)) ⬝ᵥ cellStiffVec c (-1)
      | Sum.inr b =>
        (fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) ⬝ᵥ
          cellStiffVec c (bondSgn b.1)
    else 0
  map_add' x y := by
    ext idx
    by_cases hL : 0 < L
    · rcases idx with i | b
      · fin_cases i <;> simp [hL, dotProduct, Fin.sum_univ_two] <;> ring
      · have heq : (fun α ↦ (x + y) (⟨b.1, by omega⟩, α) - (x + y) (⟨b.1 + 1, by omega⟩, α)) =
            (fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) +
            (fun α ↦ y (⟨b.1, by omega⟩, α) - y (⟨b.1 + 1, by omega⟩, α)) := by
          ext α; simp only [Pi.add_apply]; ring
        simp only [hL, ↓reduceDIte]
        change ((fun α ↦ (x + y) (⟨b.1, by omega⟩, α) -
          (x + y) (⟨b.1 + 1, by omega⟩, α)) ⬝ᵥ _) = _
        rw [heq, add_dotProduct]
        rfl
    · simp [hL]
  map_smul' r x := by
    ext idx
    by_cases hL : 0 < L
    · rcases idx with i | b
      · fin_cases i <;> simp [hL, dotProduct, Fin.sum_univ_two] <;> ring
      · have heq :
            (fun α ↦ (r • x) (⟨b.1, by omega⟩, α) - (r • x) (⟨b.1 + 1, by omega⟩, α)) =
            r • (fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) := by
          ext α; simp only [Pi.smul_apply, smul_eq_mul]; ring
        simp only [hL, ↓reduceDIte]
        change ((fun α ↦ (r • x) (⟨b.1, by omega⟩, α) -
          (r • x) (⟨b.1 + 1, by omega⟩, α)) ⬝ᵥ _) = _
        rw [heq, smul_dotProduct]
        rfl
    · simp [hL]

private lemma lowerBulkSubspace_dim_le_ker (c : AlternatingChainParams) (L : ℕ) :
    2 * L - 1 ≤ Module.finrank ℝ (LinearMap.ker (stiffBondProjOp c L)) := by
  by_cases hL : 0 < L
  · have hrn := LinearMap.finrank_range_add_finrank_ker (stiffBondProjOp c L)
    have hdom : Module.finrank ℝ (Fin (2 * L) × Fin 2 → ℝ) = 4 * L := by
      rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
    have hcod : Module.finrank ℝ (Fin 2 ⊕ Fin (2 * L - 1) → ℝ) = 2 * L + 1 := by
      rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
    have hrng : Module.finrank ℝ (LinearMap.range (stiffBondProjOp c L)) ≤ 2 * L + 1 :=
      (Submodule.finrank_le _).trans_eq hcod
    omega
  · calc 2 * L - 1 = 0 := by omega
      _ ≤ Module.finrank ℝ (LinearMap.ker (stiffBondProjOp c L)) := Nat.zero_le _

/-- `(2 L - 1)`-dimensional lower bulk-band subspace contained in the kernel of all `2 L + 1`
stiff bond projections (`stiffBondProjOp c L`). -/
noncomputable def lowerBulkSubspace (c : AlternatingChainParams) (L : ℕ) :
    Submodule ℝ (Fin (2 * L) × Fin 2 → ℝ) :=
  let v := Classical.choose (exists_linearIndependent_of_le_finrank
    (lowerBulkSubspace_dim_le_ker c L))
  Submodule.span ℝ (Set.range ((LinearMap.ker (stiffBondProjOp c L)).subtype ∘ v))

/-- Every vector in `lowerBulkSubspace c L` lies in `LinearMap.ker (stiffBondProjOp c L)`. -/
theorem lowerBulkSubspace_le_ker (c : AlternatingChainParams) (L : ℕ) :
    lowerBulkSubspace c L ≤ LinearMap.ker (stiffBondProjOp c L) := by
  rw [lowerBulkSubspace, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact (Classical.choose (exists_linearIndependent_of_le_finrank
    (lowerBulkSubspace_dim_le_ker c L)) i).2

/-- Dimension `2 L - 1` of `lowerBulkSubspace c L`. -/
theorem lowerBulkSubspace_finrank (c : AlternatingChainParams) (L : ℕ) :
    Module.finrank ℝ (lowerBulkSubspace c L) = 2 * L - 1 := by
  have hv := Classical.choose_spec (exists_linearIndependent_of_le_finrank
    (lowerBulkSubspace_dim_le_ker c L))
  have hv' := hv.map' (LinearMap.ker (stiffBondProjOp c L)).subtype (Submodule.ker_subtype _)
  rw [lowerBulkSubspace, finrank_span_eq_card hv', Fintype.card_fin]

private lemma lowerBulkSubspace_soft_sum_le (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hγ : c.γ ≠ 0) {L : ℕ} (hL : 1 ≤ L) (x : Fin (2 * L) × Fin 2 → ℝ) :
    (cellSoftVec c (-1) ⬝ᵥ fun α ↦ x (⟨0, by omega⟩, α)) ^ 2 +
      (∑ b : Fin (2 * L - 1),
        (cellSoftVec c (bondSgn b.1) ⬝ᵥ
          fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) ^ 2) +
      (cellSoftVec c (-1) ⬝ᵥ fun α ↦ x (⟨2 * L - 1, by omega⟩, α)) ^ 2 ≤
      2 * (1 + |cellStiffOverlap c|) * (x ⬝ᵥ x) := by
  have hsum_le :
      ∑ b : Fin (2 * L - 1),
        (cellSoftVec c (bondSgn b.1) ⬝ᵥ
          fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) ^ 2 ≤
      (∑ b : Fin (2 * L - 1),
        2 * (cellSoftVec c (bondSgn b.1) ⬝ᵥ fun α ↦ x (⟨b.1, by omega⟩, α)) ^ 2) +
      (∑ b : Fin (2 * L - 1),
        2 * (cellSoftVec c (bondSgn b.1) ⬝ᵥ fun α ↦ x (⟨b.1 + 1, by omega⟩, α)) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have hdiff : (fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) =
        (fun α ↦ x (⟨b.1, by omega⟩, α)) - (fun α ↦ x (⟨b.1 + 1, by omega⟩, α)) := rfl
    rw [hdiff, dotProduct_sub]
    nlinarith [sq_nonneg ((cellSoftVec c (bondSgn b.1) ⬝ᵥ fun α ↦ x (⟨b.1, by omega⟩, α)) +
      (cellSoftVec c (bondSgn b.1) ⬝ᵥ fun α ↦ x (⟨b.1 + 1, by omega⟩, α)))]
  have hA := sum_fin_bond_lo hL
    fun b ↦ 2 * (cellSoftVec c (bondSgn b.1) ⬝ᵥ fun α ↦ x (⟨b.1, by omega⟩, α)) ^ 2
  have hB := sum_fin_bond_hi hL
    fun b ↦ 2 * (cellSoftVec c (bondSgn b.1) ⬝ᵥ fun α ↦ x (⟨b.1 + 1, by omega⟩, α)) ^ 2
  have hL0 : (cellSoftVec c (-1) ⬝ᵥ fun α ↦ x (⟨0, by omega⟩, α)) ^ 2 =
      ∑ k : Fin (2 * L), if k.1 = 0 then
        (cellSoftVec c (-1) ⬝ᵥ fun α ↦ x (k, α)) ^ 2 else 0 := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * L))]
    · simp
    · intro k _ hk; have hne : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hL1 : (cellSoftVec c (-1) ⬝ᵥ fun α ↦ x (⟨2 * L - 1, by omega⟩, α)) ^ 2 =
      ∑ k : Fin (2 * L), if k.1 = 2 * L - 1 then
        (cellSoftVec c (-1) ⬝ᵥ fun α ↦ x (k, α)) ^ 2 else 0 := by
    rw [Finset.sum_eq_single (⟨2 * L - 1, by omega⟩ : Fin (2 * L))]
    · simp
    · intro k _ hk; have hne : k.1 ≠ 2 * L - 1 := fun h ↦ hk (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsite_sum :
      (cellSoftVec c (-1) ⬝ᵥ fun α ↦ x (⟨0, by omega⟩, α)) ^ 2 +
        ((∑ b : Fin (2 * L - 1),
          2 * (cellSoftVec c (bondSgn b.1) ⬝ᵥ fun α ↦ x (⟨b.1, by omega⟩, α)) ^ 2) +
        (∑ b : Fin (2 * L - 1),
          2 * (cellSoftVec c (bondSgn b.1) ⬝ᵥ fun α ↦ x (⟨b.1 + 1, by omega⟩, α)) ^ 2)) +
        (cellSoftVec c (-1) ⬝ᵥ fun α ↦ x (⟨2 * L - 1, by omega⟩, α)) ^ 2 ≤
      ∑ k : Fin (2 * L),
        2 * ((cellSoftVec c 1 ⬝ᵥ fun α ↦ x (k, α)) ^ 2 +
          (cellSoftVec c (-1) ⬝ᵥ fun α ↦ x (k, α)) ^ 2) := by
    rw [hA, hB, hL0, hL1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hA_k : (if hk : k.1 < 2 * L - 1 then
          2 * (cellSoftVec c (bondSgn (⟨k.1, hk⟩ : Fin (2 * L - 1)).1) ⬝ᵥ
            fun α ↦ x (⟨(⟨k.1, hk⟩ : Fin (2 * L - 1)).1, by omega⟩, α)) ^ 2 else 0) =
        if k.1 < 2 * L - 1 then
          2 * (cellSoftVec c (bondSgn k.1) ⬝ᵥ fun α ↦ x (k, α)) ^ 2 else 0 := by
      split_ifs <;> rfl
    have hB_k : (if hk : 0 < k.1 then
          2 * (cellSoftVec c (bondSgn (⟨k.1 - 1, by omega⟩ : Fin (2 * L - 1)).1) ⬝ᵥ
            fun α ↦ x (⟨(⟨k.1 - 1, by omega⟩ : Fin (2 * L - 1)).1 + 1, by omega⟩, α)) ^ 2
          else 0) =
        if 0 < k.1 then
          2 * (cellSoftVec c (bondSgn (k.1 - 1)) ⬝ᵥ fun α ↦ x (k, α)) ^ 2 else 0 := by
      split_ifs with hk
      · have heq : (⟨k.1 - 1 + 1, by omega⟩ : Fin (2 * L)) = k :=
          Fin.ext (show k.1 - 1 + 1 = k.1 by omega)
        simp [heq]
      · rfl
    rw [hA_k, hB_k]
    by_cases hk0 : k.1 = 0
    · have hs0 : bondSgn k.1 = 1 := by rw [hk0]; exact bondSgn_zero
      have h_lt : k.1 < 2 * L - 1 := by omega
      have h_npos : ¬0 < k.1 := by omega
      have h_nlast : k.1 ≠ 2 * L - 1 := by omega
      simp only [h_lt, h_npos, h_nlast, hs0, ↓reduceIte]
      simp only [hk0, ↓reduceIte]
      nlinarith [sq_nonneg (cellSoftVec c (-1) ⬝ᵥ fun α ↦ x (k, α))]
    · by_cases hk1 : k.1 = 2 * L - 1
      · have hs1 : bondSgn (k.1 - 1) = 1 := by
          rw [hk1, show 2 * L - 1 - 1 = 2 * L - 2 by omega]
          exact bondSgn_two_mul_sub_two L hL
        have h_nlt : ¬k.1 < 2 * L - 1 := by omega
        have h_pos : 0 < k.1 := by omega
        simp only [hk0, h_nlt, h_pos, hs1, ↓reduceIte]
        simp only [hk1, ↓reduceIte]
        nlinarith [sq_nonneg (cellSoftVec c (-1) ⬝ᵥ fun α ↦ x (k, α))]
      · have h_lt : k.1 < 2 * L - 1 := by omega
        have h_pos : 0 < k.1 := by omega
        simp only [hk0, h_lt, h_pos, hk1, ↓reduceIte]
        by_cases hev : Even k.1
        · have hev1 : ¬Even (k.1 - 1) := by rcases hev with ⟨m, hm⟩; intro ⟨n, hn⟩; omega
          have hs0 : bondSgn k.1 = 1 := by simp [bondSgn_def, hev]
          have hs1 : bondSgn (k.1 - 1) = -1 := by simp [bondSgn_def, hev1]
          rw [hs0, hs1]; ring_nf; rfl
        · have hev1 : Even (k.1 - 1) := by
            rcases Nat.not_even_iff_odd.mp hev with ⟨m, hm⟩; exact ⟨m, by omega⟩
          have hs0 : bondSgn k.1 = -1 := by simp [bondSgn_def, hev]
          have hs1 : bondSgn (k.1 - 1) = 1 := by simp [bondSgn_def, hev1]
          rw [hs0, hs1]; ring_nf; rfl
  calc _ ≤ _ := by linarith
    _ ≤ ∑ k : Fin (2 * L),
          2 * ((cellSoftVec c 1 ⬝ᵥ fun α ↦ x (k, α)) ^ 2 +
            (cellSoftVec c (-1) ⬝ᵥ fun α ↦ x (k, α)) ^ 2) := hsite_sum
    _ ≤ ∑ k : Fin (2 * L), 2 * (1 + |cellStiffOverlap c|) *
          ((fun α ↦ x (k, α)) ⬝ᵥ (fun α ↦ x (k, α))) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        nlinarith [cellSoftVec_sq_sum_le c hm hj hγ (fun α ↦ x (k, α))]
    _ = 2 * (1 + |cellStiffOverlap c|) * (x ⬝ᵥ x) := by
        rw [← Finset.mul_sum, dotProduct_site_split]

/-- Quadratic form upper bound on `lowerBulkSubspace`: for `x ∈ LinearMap.ker (stiffBondProjOp c L)`
(in particular on `lowerBulkSubspace c L`), `x ⬝ᵥ K x ≤ 2 (1 + |δ|) λ_soft (x ⬝ᵥ x)`. -/
theorem ker_stiffBondProjOp_quadForm_le (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hγ : c.γ ≠ 0) (hsoft_nn : 0 ≤ cellSoftEig c) {L : ℕ} (hL : 1 ≤ L)
    {x : Fin (2 * L) × Fin 2 → ℝ} (hx : x ∈ LinearMap.ker (stiffBondProjOp c L)) :
    x ⬝ᵥ (truncatedChainMat c L *ᵥ x) ≤
      2 * (1 + |cellStiffOverlap c|) * cellSoftEig c * (x ⬝ᵥ x) := by
  have hpos : 0 < L := hL
  have hx0 : cellStiffVec c (-1) ⬝ᵥ (fun α ↦ x (⟨0, by omega⟩, α)) = 0 := by
    have h := congrFun (LinearMap.mem_ker.mp hx) (Sum.inl 0)
    simpa [stiffBondProjOp, hpos, dotProduct_comm] using h
  have hx1 : cellStiffVec c (-1) ⬝ᵥ (fun α ↦ x (⟨2 * L - 1, by omega⟩, α)) = 0 := by
    have h := congrFun (LinearMap.mem_ker.mp hx) (Sum.inl 1)
    simpa [stiffBondProjOp, hpos, dotProduct_comm] using h
  have hxb : ∀ b : Fin (2 * L - 1),
      cellStiffVec c (bondSgn b.1) ⬝ᵥ
        (fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) = 0 := fun b ↦ by
    have h := congrFun (LinearMap.mem_ker.mp hx) (Sum.inr b)
    simpa [stiffBondProjOp, hpos, dotProduct_comm] using h
  rw [truncatedChainMat_quadForm c hpos,
    cellDynMat_quadForm_spectral c hm hj hγ (sgn := -1) (by norm_num),
    cellDynMat_quadForm_spectral c hm hj hγ (sgn := -1) (by norm_num), hx0, hx1]
  have hsum : ∑ b : Fin (2 * L - 1),
      (fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) ⬝ᵥ
        (cellDynMat c (bondSgn b.1) *ᵥ
          fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) =
      cellSoftEig c * ∑ b : Fin (2 * L - 1),
        (cellSoftVec c (bondSgn b.1) ⬝ᵥ
          fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [cellDynMat_quadForm_spectral c hm hj hγ (bondSgn_sq b.1), hxb b]
    ring
  rw [hsum]
  have hbound := lowerBulkSubspace_soft_sum_le c hm hj hγ hL x
  nlinarith

/-- Bulk upper bound `x ⬝ᵥ K x ≤ 19000 * (x ⬝ᵥ x)` on `lowerBulkSubspace paperChain L`
(`1 ≤ L`). -/
theorem lowerBulkSubspace_quadForm_le_paperChain {L : ℕ} (hL : 1 ≤ L)
    {x : Fin (2 * L) × Fin 2 → ℝ} (hx : x ∈ lowerBulkSubspace paperChain L) :
    x ⬝ᵥ (truncatedChainMat paperChain L *ᵥ x) ≤ 19000 * (x ⬝ᵥ x) := by
  have hsp := paperChain_cell_spectral_bounds
  have hq := ker_stiffBondProjOp_quadForm_le paperChain paperChain_m_pos paperChain_j_pos
    paperChain_gamma_ne_zero hsp.1.le hL (lowerBulkSubspace_le_ker paperChain L hx)
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hcoef : 2 * (1 + |cellStiffOverlap paperChain|) * cellSoftEig paperChain ≤ 19000 := by
    nlinarith only [hsp.1, hsp.2.1, hsp.2.2.2.2]
  exact hq.trans (mul_le_mul_of_nonneg_right hcoef hxx)

/-- Stiff dipole vector on interior bond `b`, placing `+e_{sgn b}` at site `b` and `-e_{sgn b}`
at site `b + 1`. -/
noncomputable def interiorBondDipole (c : AlternatingChainParams) (L : ℕ)
    (b : Fin (2 * L - 1)) : Fin (2 * L) × Fin 2 → ℝ :=
  fun p ↦
    (if p.1.1 = b.1 then cellStiffVec c (bondSgn b.1) p.2 else 0) -
      (if p.1.1 = b.1 + 1 then cellStiffVec c (bondSgn b.1) p.2 else 0)

/-- Linear map synthesizing displacements from the `2 L - 1` interior bond stiff dipoles. -/
noncomputable def interiorBondStiffOp (c : AlternatingChainParams) (L : ℕ) :
    (Fin (2 * L - 1) → ℝ) →ₗ[ℝ] (Fin (2 * L) × Fin 2 → ℝ) where
  toFun y := ∑ b : Fin (2 * L - 1), y b • interiorBondDipole c L b
  map_add' y₁ y₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r y := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← smul_smul, Finset.smul_sum]

/-- `(2 L - 1)`-dimensional upper bulk-band subspace spanned by the interior bond stiff
dipoles. -/
noncomputable def upperBulkSubspace (c : AlternatingChainParams) (L : ℕ) :
    Submodule ℝ (Fin (2 * L) × Fin 2 → ℝ) :=
  LinearMap.range (interiorBondStiffOp c L)

private lemma interiorBondDipole_dotProduct {c : AlternatingChainParams} {L : ℕ} (hL : 1 ≤ L)
    (b : Fin (2 * L - 1)) (x : Fin (2 * L) × Fin 2 → ℝ) :
    interiorBondDipole c L b ⬝ᵥ x =
      cellStiffVec c (bondSgn b.1) ⬝ᵥ
        (fun α ↦ x (⟨b.1, by omega⟩, α) - x (⟨b.1 + 1, by omega⟩, α)) := by
  have heq : interiorBondDipole c L b =
      (fun p ↦ if p.1 = (⟨b.1, by omega⟩ : Fin (2 * L)) then
        cellStiffVec c (bondSgn b.1) p.2 else 0) -
      (fun p ↦ if p.1 = (⟨b.1 + 1, by omega⟩ : Fin (2 * L)) then
        cellStiffVec c (bondSgn b.1) p.2 else 0) := by
    ext p; simp only [interiorBondDipole, Pi.sub_apply, Fin.ext_iff]
  rw [heq, sub_dotProduct, dotProduct_site_eq, dotProduct_site_eq, ← dotProduct_sub]
  rfl

private lemma interiorBondStiffOp_site (c : AlternatingChainParams) {L : ℕ} (hL : 1 ≤ L)
    (y : Fin (2 * L - 1) → ℝ) (k : Fin (2 * L)) :
    (fun α ↦ interiorBondStiffOp c L y (k, α)) =
      (if hk : k.1 < 2 * L - 1 then
          y ⟨k.1, hk⟩ • cellStiffVec c (bondSgn k.1)
        else 0) -
      (if hk : 0 < k.1 then
          y ⟨k.1 - 1, by omega⟩ • cellStiffVec c (bondSgn (k.1 - 1))
        else 0) := by
  ext α
  simp only [interiorBondStiffOp, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, interiorBondDipole, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [sum_fin_bond_lo hL, sum_fin_bond_hi hL]
  congr 1
  · rw [Finset.sum_eq_single k]
    · by_cases hk : k.1 < 2 * L - 1 <;> simp [hk]
    · intro i _ hi
      have hne : k.1 ≠ i.1 := fun h ↦ hi (Fin.ext h.symm)
      split_ifs <;> simp
    · intro h; exact absurd (Finset.mem_univ k) h
  · rw [Finset.sum_eq_single k]
    · by_cases hk : 0 < k.1
      · have hsucc : k.1 - 1 + 1 = k.1 := by omega
        simp [hk, hsucc]
      · simp [hk]
    · intro i _ hi
      by_cases hi0 : 0 < i.1
      · have hne : k.1 ≠ i.1 - 1 + 1 := fun h ↦ hi (Fin.ext (by omega))
        simp [hi0, hne]
      · simp [hi0]
    · intro h; exact absurd (Finset.mem_univ k) h

/-- Coercive lower bound on `interiorBondStiffOp c L`:
`2 * (1 - |δ|) * (y ⬝ᵥ y) ≤ (interiorBondStiffOp c L y) ⬝ᵥ (interiorBondStiffOp c L y)`. -/
theorem interiorBondStiffOp_norm_sq_ge (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hγ : c.γ ≠ 0) {L : ℕ} (hL : 1 ≤ L) (y : Fin (2 * L - 1) → ℝ) :
    2 * (1 - |cellStiffOverlap c|) * (y ⬝ᵥ y) ≤
      interiorBondStiffOp c L y ⬝ᵥ interiorBondStiffOp c L y := by
  have hsite_ge : ∀ k : Fin (2 * L),
      (if hk : k.1 < 2 * L - 1 then (1 - |cellStiffOverlap c|) * y ⟨k.1, hk⟩ ^ 2 else 0) +
      (if hk : 0 < k.1 then (1 - |cellStiffOverlap c|) * y ⟨k.1 - 1, by omega⟩ ^ 2 else 0) ≤
      (fun α ↦ interiorBondStiffOp c L y (k, α)) ⬝ᵥ
        (fun α ↦ interiorBondStiffOp c L y (k, α)) := by
    intro k
    rw [interiorBondStiffOp_site c hL y k]
    by_cases hk0 : k.1 = 0
    · have hk_lt : k.1 < 2 * L - 1 := by omega
      have hnot_pos : ¬(0 < k.1) := by omega
      simp only [hk_lt, ↓reduceDIte, hnot_pos, sub_zero, add_zero, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, (cellVec_orthonormal c hm hj hγ (bondSgn_sq k.1)).1]
      nlinarith [abs_nonneg (cellStiffOverlap c), sq_nonneg (y ⟨k.1, hk_lt⟩)]
    · by_cases hk1 : k.1 = 2 * L - 1
      · have hnot_lt : ¬(k.1 < 2 * L - 1) := by omega
        have hk_pos : 0 < k.1 := by omega
        simp only [hnot_lt, ↓reduceDIte, hk_pos, zero_sub, zero_add, neg_dotProduct,
          dotProduct_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          (cellVec_orthonormal c hm hj hγ (bondSgn_sq (k.1 - 1))).1]
        nlinarith [abs_nonneg (cellStiffOverlap c), sq_nonneg (y ⟨k.1 - 1, by omega⟩)]
      · have hk_lt : k.1 < 2 * L - 1 := by omega
        have hk_pos : 0 < k.1 := by omega
        simp only [hk_lt, ↓reduceDIte, hk_pos]
        have hsucc : k.1 - 1 + 1 = k.1 := by omega
        have hov : cellStiffVec c (bondSgn k.1) ⬝ᵥ cellStiffVec c (bondSgn (k.1 - 1)) =
            cellStiffOverlap c := by
          rw [dotProduct_comm]
          simpa only [hsucc] using cellStiffVec_bondSgn_succ c hm hj hγ (k.1 - 1)
        have hcross : 2 * cellStiffOverlap c * (y ⟨k.1, hk_lt⟩ * y ⟨k.1 - 1, by omega⟩) ≤
            |cellStiffOverlap c| * (y ⟨k.1, hk_lt⟩ ^ 2 + y ⟨k.1 - 1, by omega⟩ ^ 2) := by
          have habs : -|cellStiffOverlap c| ≤ cellStiffOverlap c ∧
              cellStiffOverlap c ≤ |cellStiffOverlap c| := abs_le.mp le_rfl
          nlinarith [sq_nonneg (y ⟨k.1, hk_lt⟩ - y ⟨k.1 - 1, by omega⟩),
            sq_nonneg (y ⟨k.1, hk_lt⟩ + y ⟨k.1 - 1, by omega⟩),
            abs_nonneg (cellStiffOverlap c)]
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
        simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul,
          (cellVec_orthonormal c hm hj hγ (bondSgn_sq k.1)).1,
          (cellVec_orthonormal c hm hj hγ (bondSgn_sq (k.1 - 1))).1,
          dotProduct_comm (cellStiffVec c (bondSgn (k.1 - 1))) (cellStiffVec c (bondSgn k.1)),
          hov]
        linarith
  have hsumA := sum_fin_bond_lo hL fun b ↦ (1 - |cellStiffOverlap c|) * y b ^ 2
  have hsumB := sum_fin_bond_hi hL fun b ↦ (1 - |cellStiffOverlap c|) * y b ^ 2
  have hyy : ∑ b : Fin (2 * L - 1), (1 - |cellStiffOverlap c|) * y b ^ 2 =
      (1 - |cellStiffOverlap c|) * (y ⬝ᵥ y) := by
    simp [dotProduct, Finset.mul_sum, sq]
  rw [hyy] at hsumA hsumB
  calc 2 * (1 - |cellStiffOverlap c|) * (y ⬝ᵥ y)
      = (1 - |cellStiffOverlap c|) * (y ⬝ᵥ y) + (1 - |cellStiffOverlap c|) * (y ⬝ᵥ y) := by ring
    _ = ∑ k : Fin (2 * L),
          ((if hk : k.1 < 2 * L - 1 then (1 - |cellStiffOverlap c|) * y ⟨k.1, hk⟩ ^ 2 else 0) +
          (if hk : 0 < k.1 then (1 - |cellStiffOverlap c|) * y ⟨k.1 -
            1, by omega⟩ ^ 2 else 0)) := by
        rw [Finset.sum_add_distrib, ← hsumA, ← hsumB]
    _ ≤ ∑ k : Fin (2 * L),
          (fun α ↦ interiorBondStiffOp c L y (k, α)) ⬝ᵥ
            (fun α ↦ interiorBondStiffOp c L y (k, α)) := Finset.sum_le_sum fun k _ ↦ hsite_ge k
    _ = interiorBondStiffOp c L y ⬝ᵥ interiorBondStiffOp c L y := (dotProduct_site_split _ _).symm

/-- Dimension `2 L - 1` of `upperBulkSubspace c L` whenever `|δ| < 1` and `1 ≤ L`. -/
theorem upperBulkSubspace_finrank (c : AlternatingChainParams) (hm : 0 < c.m) (hj : 0 < c.j)
    (hγ : c.γ ≠ 0) (hδ : |cellStiffOverlap c| < 1) {L : ℕ} (hL : 1 ≤ L) :
    Module.finrank ℝ (upperBulkSubspace c L) = 2 * L - 1 := by
  have hinj : Function.Injective (interiorBondStiffOp c L) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hge := interiorBondStiffOp_norm_sq_ge c hm hj hγ hL y
    rw [hy, dotProduct_zero] at hge
    have hyy_nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hyy_le : y ⬝ᵥ y ≤ 0 := by nlinarith
    have hyy : y ⬝ᵥ y = 0 := le_antisymm hyy_le hyy_nn
    ext b
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ ↦ mul_self_nonneg _).mp hyy b (Finset.mem_univ b))
  rw [upperBulkSubspace, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]

private lemma quadForm_ge_of_dipole_coercive (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hγ : c.γ ≠ 0) (hstiff_nn : 0 ≤ cellStiffEig c) (hsoft_nn : 0 ≤ cellSoftEig c)
    {L : ℕ} (hL : 1 ≤ L) (y : Fin (2 * L - 1) → ℝ) (z : Fin (2 * L) × Fin 2 → ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hzz : z ⬝ᵥ z = (interiorBondStiffOp c L y) ⬝ᵥ z)
    (hcoer : α * (y ⬝ᵥ y) ≤ z ⬝ᵥ z) :
    cellStiffEig c * α * (z ⬝ᵥ z) ≤ z ⬝ᵥ (truncatedChainMat c L *ᵥ z) := by
  have hzz_eq : z ⬝ᵥ z = ∑ b : Fin (2 * L - 1), y b * (interiorBondDipole c L b ⬝ᵥ z) := by
    rw [hzz, interiorBondStiffOp]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have hyy_sq : ∑ b : Fin (2 * L - 1), y b ^ 2 = y ⬝ᵥ y := by simp [dotProduct, sq]
  have hcs : (z ⬝ᵥ z) ^ 2 ≤ (y ⬝ᵥ y) * ∑ b : Fin (2 * L - 1),
      (interiorBondDipole c L b ⬝ᵥ z) ^ 2 := by
    rw [hzz_eq, ← hyy_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y (fun b ↦ interiorBondDipole c L b ⬝ᵥ z)
  have hdip_ge : α * (z ⬝ᵥ z) ≤ ∑ b : Fin (2 * L - 1), (interiorBondDipole c L b ⬝ᵥ z) ^ 2 := by
    by_cases hzz0 : z ⬝ᵥ z = 0
    · rw [hzz0, mul_zero]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · have hzz_pos : 0 < z ⬝ᵥ z :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (Ne.symm hzz0)
      have hsum_nn : 0 ≤ ∑ b : Fin (2 * L - 1), (interiorBondDipole c L b ⬝ᵥ z) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hmul : α * (z ⬝ᵥ z) ^ 2 ≤
          (z ⬝ᵥ z) * ∑ b : Fin (2 * L - 1), (interiorBondDipole c L b ⬝ᵥ z) ^ 2 := by
        calc α * (z ⬝ᵥ z) ^ 2 ≤ α * ((y ⬝ᵥ y) * ∑ b, (interiorBondDipole c L b ⬝ᵥ z) ^ 2) :=
              mul_le_mul_of_nonneg_left hcs hα
          _ = (α * (y ⬝ᵥ y)) * ∑ b, (interiorBondDipole c L b ⬝ᵥ z) ^ 2 := by ring
          _ ≤ (z ⬝ᵥ z) * ∑ b, (interiorBondDipole c L b ⬝ᵥ z) ^ 2 :=
              mul_le_mul_of_nonneg_right hcoer hsum_nn
      nlinarith
  have hquad_ge : cellStiffEig c * ∑ b : Fin (2 * L - 1), (interiorBondDipole c L b ⬝ᵥ z) ^ 2 ≤
      z ⬝ᵥ (truncatedChainMat c L *ᵥ z) := by
    rw [truncatedChainMat_quadForm c hL]
    have hwall : ∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ (cellDynMat c (-1) *ᵥ v) := fun v ↦ by
      rw [cellDynMat_quadForm_spectral c hm hj hγ (sgn := -1) (by norm_num)]; positivity
    have h0 := hwall (fun α ↦ z (⟨0, by omega⟩, α))
    have h1 := hwall (fun α ↦ z (⟨2 * L - 1, by omega⟩, α))
    have hsum : cellStiffEig c * ∑ b : Fin (2 * L - 1), (interiorBondDipole c L b ⬝ᵥ z) ^ 2 ≤
        ∑ b : Fin (2 * L - 1),
          (fun α ↦ z (⟨b.1, by omega⟩, α) - z (⟨b.1 + 1, by omega⟩, α)) ⬝ᵥ
            (cellDynMat c (bondSgn b.1) *ᵥ
              fun α ↦ z (⟨b.1, by omega⟩, α) - z (⟨b.1 + 1, by omega⟩, α)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      rw [cellDynMat_quadForm_spectral c hm hj hγ (bondSgn_sq b.1),
        interiorBondDipole_dotProduct hL b z]
      have hsoft_term : 0 ≤ cellSoftEig c * (cellSoftVec c (bondSgn b.1) ⬝ᵥ
          fun α ↦ z (⟨b.1, by omega⟩, α) - z (⟨b.1 + 1, by omega⟩, α)) ^ 2 := by positivity
      linarith
    linarith
  calc cellStiffEig c * α * (z ⬝ᵥ z) = cellStiffEig c * (α * (z ⬝ᵥ z)) := by ring
    _ ≤ cellStiffEig c * ∑ b : Fin (2 * L - 1), (interiorBondDipole c L b ⬝ᵥ z) ^ 2 :=
        mul_le_mul_of_nonneg_left hdip_ge hstiff_nn
    _ ≤ z ⬝ᵥ (truncatedChainMat c L *ᵥ z) := hquad_ge

/-- General quadratic-form lower bound on `upperBulkSubspace c L`:
`2 * λ_stiff * (1 - |δ|) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (truncatedChainMat c L *ᵥ x)`. -/
theorem upperBulkSubspace_quadForm_ge (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hγ : c.γ ≠ 0) (hstiff_nn : 0 ≤ cellStiffEig c)
    (hsoft_nn : 0 ≤ cellSoftEig c) (hδ : |cellStiffOverlap c| ≤ 1) {L : ℕ} (hL : 1 ≤ L)
    {x : Fin (2 * L) × Fin 2 → ℝ} (hx : x ∈ upperBulkSubspace c L) :
    2 * cellStiffEig c * (1 - |cellStiffOverlap c|) * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (truncatedChainMat c L *ᵥ x) := by
  rcases hx with ⟨y, rfl⟩
  have h := quadForm_ge_of_dipole_coercive c hm hj hγ hstiff_nn hsoft_nn hL y
    (interiorBondStiffOp c L y) (by linarith) rfl (interiorBondStiffOp_norm_sq_ge c hm hj hγ hL y)
  linarith

/-- Bulk lower bound `1515000 * (x ⬝ᵥ x) ≤ x ⬝ᵥ K x` on `upperBulkSubspace paperChain L`
(`1 ≤ L`). -/
theorem upperBulkSubspace_quadForm_ge_paperChain {L : ℕ} (hL : 1 ≤ L)
    {x : Fin (2 * L) × Fin 2 → ℝ} (hx : x ∈ upperBulkSubspace paperChain L) :
    1515000 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (truncatedChainMat paperChain L *ᵥ x) := by
  have hsp := paperChain_cell_spectral_bounds
  have hq := upperBulkSubspace_quadForm_ge paperChain paperChain_m_pos paperChain_j_pos
    paperChain_gamma_ne_zero (by linarith [hsp.2.2.1]) hsp.1.le (by linarith [hsp.2.2.2.2]) hL hx
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hcoef : (1515000 : ℝ) ≤
      2 * cellStiffEig paperChain * (1 - |cellStiffOverlap paperChain|) := by
    nlinarith only [hsp.2.2.1, hsp.2.2.2.2]
  exact (mul_le_mul_of_nonneg_right hcoef hxx).trans hq

/-- Two-sided bulk-band separation for `truncatedChainMat paperChain L` (`1 ≤ L`): the lower
`2 L - 1` eigenvalues are `≤ 19000`, the upper `2 L - 1` eigenvalues are `≥ 1515000`, and at most
two eigenvalues lie strictly inside `(19000, 1515000)`. -/
theorem truncatedChainMat_bulk_gap_paperChain {L : ℕ} (hL : 1 ≤ L) :
    let hK := truncatedChainMat_isHermitian paperChain L
    (∀ i : Fin (Fintype.card (Fin (2 * L) × Fin 2)),
        i.1 < 2 * L - 1 → hK.eigenvaluesInc i ≤ 19000) ∧
      (∀ i : Fin (Fintype.card (Fin (2 * L) × Fin 2)),
        2 * L + 1 ≤ i.1 → 1515000 ≤ hK.eigenvaluesInc i) ∧
      (∀ i : Fin (Fintype.card (Fin (2 * L) × Fin 2)),
        19000 < hK.eigenvaluesInc i → hK.eigenvaluesInc i < 1515000 →
          2 * L - 1 ≤ i.1 ∧ i.1 < 2 * L + 1) ∧
      (Finset.univ.filter fun i : Fin (Fintype.card (Fin (2 * L) × Fin 2)) ↦
        19000 < hK.eigenvaluesInc i ∧ hK.eigenvaluesInc i < 1515000).card ≤ 2 := by
  have hsp := paperChain_cell_spectral_bounds
  have hlo_dim : Module.finrank ℝ (lowerBulkSubspace paperChain L) = 2 * L - 1 :=
    lowerBulkSubspace_finrank paperChain L
  have hhi_dim : Module.finrank ℝ (upperBulkSubspace paperChain L) = 2 * L - 1 :=
    upperBulkSubspace_finrank paperChain paperChain_m_pos paperChain_j_pos
      paperChain_gamma_ne_zero (by linarith [hsp.2.2.2.2]) hL
  have hcard : (2 * L - 1) + (2 * L - 1) + 2 = Fintype.card (Fin (2 * L) × Fin 2) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega
  have hres := (truncatedChainMat_isHermitian paperChain L).eigenvaluesInc_in_gap_of_two_subspaces
    (lowerBulkSubspace paperChain L) (upperBulkSubspace paperChain L)
    (by omega) (by omega) hlo_dim hhi_dim hcard
    (fun _ hx ↦ lowerBulkSubspace_quadForm_le_paperChain hL hx)
    (fun _ hx ↦ upperBulkSubspace_quadForm_ge_paperChain hL hx)
  simpa only [show (2 * L - 1) + 2 = 2 * L + 1 by omega] using hres

end BulkGap

end Papers.arxiv_2303_04323
