module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Papazov, "The Role of Dimension in
   the Online Chasing Problem", arXiv:2307.09350, https://arxiv.org/abs/2307.09350. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09350.Chasing
public import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lower Bounds for Nested Convex Body Chasing

This module proves Theorem 1.2 of Hristo Papazov,
*"The Role of Dimension in the Online Chasing Problem"* (`arXiv:2307.09350`).

## Main results

* `Papers.arxiv_2307_09350.weighted_restricted_invertibility`: elementary trace-barrier proof
  that any weighted John decomposition `∑ cᵢ uᵢ uᵢᵀ = I_d` of unit vectors in `ℝ^d` admits
  `k = d / 5` vectors whose Gram matrix satisfies `G ≻ (2 / 21) I_k`.
* `Papers.arxiv_2307_09350.nestedChasingRatio_convexBody_ge_sqrt`: for every `d`-dimensional real
  normed space `E` (`d ≥ 1`), `(1 / 8) √d ≤ R̂(E, convexBodyFamily E)` (by combining John's
  ellipsoid from `TauCeti.Analysis.InnerProductSpace.JohnEllipsoid`, restricted invertibility,
  Lemma 2.1, and the unit-cube bound for `ℓ_∞^k`).
* `Papers.arxiv_2307_09350.nestedChasingRatio_convexBody_ge_sixth`: for every `d`-dimensional
  real normed space `E` (`d ≥ 1`), `(1 / 2) d^(1/6) ≤ R̂(E, convexBodyFamily E)` (matching the
  explicit bound in Section 2).
* `Papers.arxiv_2307_09350.nestedChasingRatio_lp_lower_bound` and
  `Papers.arxiv_2307_09350.lower_bounds` (Theorem 1.2): combined
  `Ω(max(d^(1 - 1/p), √d))` lower bound for `ℓ_p^d` (`p ∈ [1, ∞]`) and `Ω(d^(1/6))` lower bound
  for arbitrary `d`-dimensional normed spaces.
-/

public section

namespace Papers.arxiv_2307_09350

open scoped ENNReal NNReal Matrix InnerProductSpace

/-! ### Matrix Algebra Helpers for Trace-Barrier Restricted Invertibility -/

private theorem posDef_add_smul_one {t : ℕ} {A : Matrix (Fin t) (Fin t) ℝ}
    (hA : A.PosDef) {δ : ℝ} (hδ : 0 < δ) : (A + δ • (1 : Matrix (Fin t) (Fin t) ℝ)).PosDef := by
  have h1 : (δ • (1 : Matrix (Fin t) (Fin t) ℝ)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j
      by_cases h : i = j <;> simp [Matrix.conjTranspose_apply, h, eq_comm]
    · simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have hex : ∃ i, x i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have hxx : 0 < dotProduct x x :=
        lt_of_lt_of_le (mul_self_pos.mpr hi₀)
          (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (x i)) (Finset.mem_univ i₀))
      exact mul_pos hδ hxx
  exact hA.add h1

private theorem posDef_inv_symm {t : ℕ} {A : Matrix (Fin t) (Fin t) ℝ} (hA : A.PosDef) :
    A⁻¹.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [Matrix.transpose_nonsing_inv]
  have hsym : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian
  rw [hsym]

private theorem posSemidef_mul_self_of_herm {t : ℕ} {M : Matrix (Fin t) (Fin t) ℝ}
    (hM : M.IsHermitian) : (M * M).PosSemidef := by
  have hsym : Mᵀ = M := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      hsym]
  · have h1 : star x ⬝ᵥ (M * M) *ᵥ x = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
      calc star x ⬝ᵥ (M * M) *ᵥ x = x ⬝ᵥ (M *ᵥ (M *ᵥ x)) := by
            simp [Matrix.mulVec_mulVec]
        _ = (x ᵥ* M) ⬝ᵥ (M *ᵥ x) := Matrix.dotProduct_mulVec x M _
        _ = (Mᵀ *ᵥ x) ⬝ᵥ (M *ᵥ x) := by rw [← Matrix.mulVec_transpose]
        _ = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by rw [hsym]
    rw [h1]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((M *ᵥ x) i)

private theorem trace_inv_sub_ge {t : ℕ} {A : Matrix (Fin t) (Fin t) ℝ} (hA : A.PosDef)
    {δ : ℝ} (hδ : 0 < δ) :
    δ * ((A + δ • (1 : Matrix (Fin t) (Fin t) ℝ))⁻¹ *
        (A + δ • (1 : Matrix (Fin t) (Fin t) ℝ))⁻¹).trace ≤
      A⁻¹.trace - (A + δ • (1 : Matrix (Fin t) (Fin t) ℝ))⁻¹.trace := by
  set B : Matrix (Fin t) (Fin t) ℝ := A + δ • (1 : Matrix (Fin t) (Fin t) ℝ)
  have hB : B.PosDef := posDef_add_smul_one hA hδ
  have hdetA : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hdetB : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  have hBA : B - A = δ • (1 : Matrix (Fin t) (Fin t) ℝ) := by
    dsimp only [B]; abel
  have hdiff : A⁻¹ - B⁻¹ = δ • (B⁻¹ * A⁻¹) := by
    calc A⁻¹ - B⁻¹ = B⁻¹ * (B * A⁻¹) - B⁻¹ * (A * A⁻¹) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hdetB, Matrix.one_mul,
              Matrix.mul_nonsing_inv A hdetA, Matrix.mul_one]
      _ = B⁻¹ * ((B - A) * A⁻¹) := by rw [← Matrix.mul_sub, ← Matrix.sub_mul]
      _ = B⁻¹ * ((δ • (1 : Matrix (Fin t) (Fin t) ℝ)) * A⁻¹) := by rw [hBA]
      _ = δ • (B⁻¹ * A⁻¹) := by simp
  have hcomm_inv : B⁻¹ * A⁻¹ = A⁻¹ * B⁻¹ := by
    have hcomm : A * B = B * A := by
      dsimp only [B]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]
    calc B⁻¹ * A⁻¹ = (A * B)⁻¹ := (Matrix.mul_inv_rev A B).symm
      _ = (B * A)⁻¹ := by rw [hcomm]
      _ = A⁻¹ * B⁻¹ := Matrix.mul_inv_rev B A
  have hdiff2 : B⁻¹ * A⁻¹ - B⁻¹ * B⁻¹ = δ • (B⁻¹ * A⁻¹ * B⁻¹) := by
    calc B⁻¹ * A⁻¹ - B⁻¹ * B⁻¹ = B⁻¹ * (A⁻¹ - B⁻¹) := (Matrix.mul_sub _ _ _).symm
      _ = B⁻¹ * (δ • (B⁻¹ * A⁻¹)) := by rw [hdiff]
      _ = δ • (B⁻¹ * (B⁻¹ * A⁻¹)) := Matrix.mul_smul _ _ _
      _ = δ • (B⁻¹ * A⁻¹ * B⁻¹) := by
          congr 1
          conv_lhs => rw [hcomm_inv, ← Matrix.mul_assoc]
  have hpsd : (B⁻¹ * A⁻¹ * B⁻¹).PosSemidef := by
    have hBsym : B⁻¹ᴴ = B⁻¹ := posDef_inv_symm hB
    have hAinv_psd : A⁻¹.PosSemidef := hA.inv.posSemidef
    have hmul : (B⁻¹ᴴ * A⁻¹ * B⁻¹).PosSemidef := hAinv_psd.conjTranspose_mul_mul_same B⁻¹
    rwa [hBsym] at hmul
  have htr_nn : 0 ≤ (B⁻¹ * A⁻¹ * B⁻¹).trace := hpsd.trace_nonneg
  have htr_eq : A⁻¹.trace - B⁻¹.trace =
      δ * (B⁻¹ * B⁻¹).trace + δ ^ 2 * (B⁻¹ * A⁻¹ * B⁻¹).trace := by
    have h1 : A⁻¹ - B⁻¹ = δ • (B⁻¹ * B⁻¹) + (δ ^ 2) • (B⁻¹ * A⁻¹ * B⁻¹) := by
      have hBA_eq : B⁻¹ * A⁻¹ = B⁻¹ * B⁻¹ + δ • (B⁻¹ * A⁻¹ * B⁻¹) := by
        rw [← hdiff2]; abel
      calc A⁻¹ - B⁻¹ = δ • (B⁻¹ * A⁻¹) := hdiff
        _ = δ • (B⁻¹ * B⁻¹ + δ • (B⁻¹ * A⁻¹ * B⁻¹)) := congrArg (δ • ·) hBA_eq
        _ = δ • (B⁻¹ * B⁻¹) + (δ ^ 2) • (B⁻¹ * A⁻¹ * B⁻¹) := by
            rw [smul_add, smul_smul, sq]
    rw [← Matrix.trace_sub, h1, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
  rw [htr_eq]
  nlinarith [sq_nonneg δ]

private theorem schur_block_posDef_and_trace {t : ℕ}
    (B : Matrix (Fin t) (Fin t) ℝ) (hB : B.PosDef) (b : Fin t → ℝ) (c : ℝ)
    (hs : 0 < c - dotProduct b (B⁻¹ *ᵥ b)) :
    let M : Matrix (Fin t ⊕ Unit) (Fin t ⊕ Unit) ℝ :=
      Matrix.fromBlocks B (Matrix.of fun i _ ↦ b i) (Matrix.of fun _ j ↦ b j)
        (Matrix.of fun _ _ ↦ c)
    M.PosDef ∧
      M⁻¹.trace = B⁻¹.trace + (1 + dotProduct b ((B⁻¹ * B⁻¹) *ᵥ b)) /
        (c - dotProduct b (B⁻¹ *ᵥ b)) := by
  intro M
  set s := c - dotProduct b (B⁻¹ *ᵥ b)
  have hdetB : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  have hBsym : Bᵀ = B := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian
  have hBinv_sym : B⁻¹ᵀ = B⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      posDef_inv_symm hB
  let colB : Matrix (Fin t) Unit ℝ := Matrix.of fun i _ ↦ b i
  let rowB : Matrix Unit (Fin t) ℝ := Matrix.of fun _ j ↦ b j
  let matC : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ c
  have hM_eq : M = Matrix.fromBlocks B colB rowB matC := rfl
  have hrow_eq : rowB = colBᴴ := by
    ext i j; simp [rowB, colB]
  -- 1. Prove M is PosDef via the quadratic form identity.
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, hM_eq, Matrix.fromBlocks_conjTranspose, hB.isHermitian,
      ← hrow_eq]
    congr 1
  have hM_pd : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hM_herm, fun v hv ↦ ?_⟩
    let x : Fin t → ℝ := v ∘ Sum.inl
    let y : ℝ := v (Sum.inr ())
    have hv_eq : v = Sum.elim x (fun _ ↦ y) := by
      ext z; cases z with
      | inl i => rfl
      | inr u => cases u; rfl
    have hq : star v ⬝ᵥ M *ᵥ v =
        (x + y • (B⁻¹ *ᵥ b)) ⬝ᵥ (B *ᵥ (x + y • (B⁻¹ *ᵥ b))) + s * y ^ 2 := by
      have hquad : star v ⬝ᵥ M *ᵥ v =
          x ⬝ᵥ (B *ᵥ x) + 2 * y * (x ⬝ᵥ b) + c * y ^ 2 := by
        rw [hv_eq, hM_eq]
        simp only [star_trivial, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type,
          Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply,
          Fintype.sum_unique, PUnit.default_eq_unit]
        have h1 : ∑ i : Fin t, x i * (colB *ᵥ fun _ ↦ y) i = y * ∑ i : Fin t, x i * b i := by
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique, colB, Matrix.of_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        have h2 : (rowB *ᵥ x) () = ∑ i : Fin t, x i * b i := by
          simp only [Matrix.mulVec, dotProduct, rowB, Matrix.of_apply]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        have h3 : (matC *ᵥ fun _ ↦ y) () = c * y := by
          simp [Matrix.mulVec, dotProduct, matC]
        have h4 : ∑ i : Fin t, x i * ((B *ᵥ x) i + (colB *ᵥ fun _ ↦ y) i) =
            (∑ i : Fin t, x i * (B *ᵥ x) i) + ∑ i : Fin t, x i * (colB *ᵥ fun _ ↦ y) i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [h4, h1, h2, h3]
        ring
      have hexpand : (x + y • (B⁻¹ *ᵥ b)) ⬝ᵥ (B *ᵥ (x + y • (B⁻¹ *ᵥ b))) =
          x ⬝ᵥ (B *ᵥ x) + 2 * y * (x ⬝ᵥ b) + y ^ 2 * (b ⬝ᵥ (B⁻¹ *ᵥ b)) := by
        have hBb : B *ᵥ (B⁻¹ *ᵥ b) = b := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hdetB, Matrix.one_mulVec]
        have hsym_dot : (B⁻¹ *ᵥ b) ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ b := by
          calc (B⁻¹ *ᵥ b) ⬝ᵥ (B *ᵥ x) = ((B⁻¹ *ᵥ b) ᵥ* B) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
            _ = (Bᵀ *ᵥ (B⁻¹ *ᵥ b)) ⬝ᵥ x := by rw [← Matrix.mulVec_transpose]
            _ = (B *ᵥ (B⁻¹ *ᵥ b)) ⬝ᵥ x := by rw [hBsym]
            _ = b ⬝ᵥ x := by rw [hBb]
            _ = x ⬝ᵥ b := dotProduct_comm _ _
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hBb, add_dotProduct, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym_dot]
        rw [dotProduct_comm (B⁻¹ *ᵥ b) b]
        ring
      rw [hquad, hexpand]
      dsimp only [s]
      ring
    rw [hq]
    by_cases hy : y = 0
    · rw [hy]
      have hx : x ≠ 0 := by
        intro hx0
        apply hv
        rw [hv_eq, hx0, hy]
        ext z; cases z <;> simp
      simp only [zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero]
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hx
      simpa using hpos
    · have hterm1 : 0 ≤ (x + y • (B⁻¹ *ᵥ b)) ⬝ᵥ (B *ᵥ (x + y • (B⁻¹ *ᵥ b))) := by
        simpa using hB.posSemidef.dotProduct_mulVec_nonneg (x + y • (B⁻¹ *ᵥ b))
      have hterm2 : 0 < s * y ^ 2 := mul_pos hs (sq_pos_of_ne_zero hy)
      linarith
  -- 2. Compute explicit inverse and its trace.
  let w : Fin t → ℝ := B⁻¹ *ᵥ b
  let N11 : Matrix (Fin t) (Fin t) ℝ := B⁻¹ + s⁻¹ • Matrix.vecMulVec w w
  let N12 : Matrix (Fin t) Unit ℝ := Matrix.of fun i _ ↦ -s⁻¹ * w i
  let N21 : Matrix Unit (Fin t) ℝ := Matrix.of fun _ j ↦ -s⁻¹ * w j
  let N22 : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ s⁻¹
  let N : Matrix (Fin t ⊕ Unit) (Fin t ⊕ Unit) ℝ := Matrix.fromBlocks N11 N12 N21 N22
  have hMN : M * N = 1 := by
    rw [hM_eq, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · ext i j
      have hBw : (B *ᵥ w) i = b i := by
        have h : B *ᵥ (B⁻¹ *ᵥ b) = b := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hdetB, Matrix.one_mulVec]
        exact congrFun h i
      have hB_N11 : (B * N11) i j = (1 : Matrix (Fin t) (Fin t) ℝ) i j + s⁻¹ * b i * w j := by
        dsimp only [N11]
        rw [Matrix.mul_add, Matrix.mul_nonsing_inv B hdetB, Matrix.mul_smul, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul]
        have hmul : (B * Matrix.vecMulVec w w) i j = b i * w j := by
          simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
          calc ∑ k, B i k * (w k * w j) = (∑ k, B i k * w k) * w j := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
            _ = (B *ᵥ w) i * w j := rfl
            _ = b i * w j := by rw [hBw]
        rw [hmul]; ring
      have hcN21 : (colB * N21) i j = -(s⁻¹ * b i * w j) := by
        simp only [Matrix.mul_apply, Fintype.sum_unique, colB, N21, Matrix.of_apply]
        ring
      simp only [Matrix.add_apply, hB_N11, hcN21]
      ring
    · ext i u
      have hBw : (B *ᵥ w) i = b i := by
        have h : B *ᵥ (B⁻¹ *ᵥ b) = b := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hdetB, Matrix.one_mulVec]
        exact congrFun h i
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, N12, colB, N22,
        Matrix.of_apply, Matrix.zero_apply]
      calc (∑ k, B i k * (-s⁻¹ * w k)) + b i * s⁻¹
          = -s⁻¹ * (∑ k, B i k * w k) + b i * s⁻¹ := by
              rw [Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = -s⁻¹ * (B *ᵥ w) i + b i * s⁻¹ := rfl
        _ = -s⁻¹ * b i + b i * s⁻¹ := by rw [hBw]
        _ = 0 := by ring
    · ext u j
      have hbw : dotProduct b w = c - s := by dsimp only [s, w]; ring
      have hrb : (rowB * B⁻¹) u j = w j := by
        simp only [Matrix.mul_apply, rowB, Matrix.of_apply]
        calc ∑ k, b k * B⁻¹ k j = ∑ k, B⁻¹ j k * b k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hsym := congrFun (congrFun hBinv_sym j) k
              simp only [Matrix.transpose_apply] at hsym
              rw [hsym, mul_comm]
          _ = w j := rfl
      have hrN11 : (rowB * N11) u j = w j + s⁻¹ * (c - s) * w j := by
        dsimp only [N11]
        rw [Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hrb]
        have hmul : (rowB * Matrix.vecMulVec w w) u j = (c - s) * w j := by
          simp only [Matrix.mul_apply, rowB, Matrix.of_apply, Matrix.vecMulVec_apply]
          calc ∑ k, b k * (w k * w j) = (∑ k, b k * w k) * w j := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
            _ = dotProduct b w * w j := rfl
            _ = (c - s) * w j := by rw [hbw]
        rw [hmul]; ring
      have hmN21 : (matC * N21) u j = c * (-s⁻¹ * w j) := by
        simp [Matrix.mul_apply, matC, N21]
      simp only [Matrix.add_apply, hrN11, hmN21, Matrix.zero_apply]
      have hs_ne : s ≠ 0 := hs.ne'
      field_simp [hs_ne]
      ring
    · ext u v
      cases u; cases v
      have hbw : dotProduct b w = c - s := by dsimp only [s, w]; ring
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, rowB, N12, matC, N22,
        Matrix.of_apply, Matrix.one_apply_eq]
      calc (∑ k, b k * (-s⁻¹ * w k)) + c * s⁻¹
          = -s⁻¹ * (∑ k, b k * w k) + c * s⁻¹ := by
              rw [Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = -s⁻¹ * dotProduct b w + c * s⁻¹ := rfl
        _ = -s⁻¹ * (c - s) + c * s⁻¹ := by rw [hbw]
        _ = 1 := by
            have hs_ne : s ≠ 0 := hs.ne'
            field_simp [hs_ne]
            ring
  have hinv_eq : M⁻¹ = N := Matrix.inv_eq_right_inv hMN
  refine ⟨hM_pd, ?_⟩
  rw [hinv_eq]
  have htr : N.trace = N11.trace + N22.trace := by
    simp [N, Matrix.trace, Matrix.diag]
  rw [htr]
  have htr22 : N22.trace = s⁻¹ := by simp [N22, Matrix.trace, Matrix.diag]
  have htr11 : N11.trace = B⁻¹.trace + s⁻¹ * dotProduct w w := by
    dsimp only [N11]
    rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    congr 2
  have hww : dotProduct w w = dotProduct b ((B⁻¹ * B⁻¹) *ᵥ b) := by
    dsimp only [w]
    calc dotProduct (B⁻¹ *ᵥ b) (B⁻¹ *ᵥ b)
        = ((B⁻¹ *ᵥ b) ᵥ* B⁻¹) ⬝ᵥ b := Matrix.dotProduct_mulVec _ _ _
      _ = (B⁻¹ᵀ *ᵥ (B⁻¹ *ᵥ b)) ⬝ᵥ b := by rw [← Matrix.mulVec_transpose]
      _ = (B⁻¹ *ᵥ (B⁻¹ *ᵥ b)) ⬝ᵥ b := by rw [hBinv_sym]
      _ = ((B⁻¹ * B⁻¹) *ᵥ b) ⬝ᵥ b := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct b ((B⁻¹ * B⁻¹) *ᵥ b) := dotProduct_comm _ _
  rw [htr11, htr22, hww]
  ring

private theorem sum_weighted_quadForm_eq_trace {d m : ℕ}
    (u : Fin m → Fin d → ℝ) (c : Fin m → ℝ)
    (hid : ∀ x : Fin d → ℝ, ∑ i : Fin m, c i • (dotProduct (u i) x • u i) = x)
    (P : Matrix (Fin d) (Fin d) ℝ) :
    ∑ i : Fin m, c i * dotProduct (u i) (P *ᵥ u i) = P.trace := by
  have hmat : ∑ i : Fin m, c i • Matrix.vecMulVec (u i) (u i) = 1 := by
    ext j k
    have h := congrFun (hid (Pi.single k 1)) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      Matrix.one_apply, mul_comm (u _ k) (u _ j), mul_left_comm] using h
  calc ∑ i : Fin m, c i * dotProduct (u i) (P *ᵥ u i)
      = ∑ i : Fin m, c i * (P * Matrix.vecMulVec (u i) (u i)).trace := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
          Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (P * ∑ i : Fin m, c i • Matrix.vecMulVec (u i) (u i)).trace := by
        rw [Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    _ = (P * 1).trace := by rw [hmat]
    _ = P.trace := by rw [Matrix.mul_one]

private theorem dotProduct_transpose_mulVec {d t : ℕ}
    (U : Matrix (Fin d) (Fin t) ℝ) (M : Matrix (Fin t) (Fin t) ℝ) (v : Fin d → ℝ) :
    dotProduct (Uᵀ *ᵥ v) (M *ᵥ (Uᵀ *ᵥ v)) = dotProduct v ((U * M * Uᵀ) *ᵥ v) := by
  calc dotProduct (Uᵀ *ᵥ v) (M *ᵥ (Uᵀ *ᵥ v))
      = dotProduct (v ᵥ* U) (M *ᵥ (Uᵀ *ᵥ v)) := by rw [← Matrix.mulVec_transpose]
    _ = dotProduct v (U *ᵥ (M *ᵥ (Uᵀ *ᵥ v))) := (Matrix.dotProduct_mulVec v U _).symm
    _ = dotProduct v ((U * M * Uᵀ) *ᵥ v) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **Weighted Restricted Invertibility** (elementary Schur-complement trace-barrier proof):
given a weighted decomposition of the identity `∑ cᵢ uᵢ uᵢᵀ = I_d` on `ℝ^d` with unit vectors `uᵢ`,
positive weights `cᵢ` summing to `d`, and `k = d / 5`, there exist `k` vectors among `{uᵢ}` whose
Gram matrix `G` satisfies `G - (2 / 21) I_k ≻ 0` (so `‖∑ aⱼ wⱼ‖₂² ≥ (2 / 21) ‖a‖₂²`). -/
theorem weighted_restricted_invertibility {d m : ℕ} (hd : 0 < d)
    (u : Fin m → Fin d → ℝ) (c : Fin m → ℝ)
    (hu : ∀ i, dotProduct (u i) (u i) = 1) (hc : ∀ i, 0 < c i)
    (hcsum : ∑ i, c i = d)
    (hid : ∀ x : Fin d → ℝ, ∑ i : Fin m, c i • (dotProduct (u i) x • u i) = x) :
    ∃ ι : Fin (d / 5) → Fin m,
      ∀ a : Fin (d / 5) → ℝ,
        (2 / 21 : ℝ) * dotProduct a a ≤
          dotProduct (∑ j : Fin (d / 5), a j • u (ι j))
            (∑ j : Fin (d / 5), a j • u (ι j)) := by
  let Δ : ℝ := 5 / (14 * (d : ℝ))
  let ℓ : ℕ → ℝ := fun t ↦ 1 / 6 - (t : ℝ) * Δ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hΔ_pos : 0 < Δ := by positivity
  have hind : ∀ t (ht : t ≤ d / 5),
      ∃ (ι : Fin t → Fin m),
        let U : Matrix (Fin d) (Fin t) ℝ := Matrix.of fun r j ↦ u (ι j) r
        let A : Matrix (Fin t) (Fin t) ℝ := Uᵀ * U - ℓ t • (1 : Matrix (Fin t) (Fin t) ℝ)
        A.PosDef ∧ A⁻¹.trace ≤ 3 * (t : ℝ) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨Fin.elim0, ?_, ?_⟩
      · rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨by ext i; exact i.elim0, fun v hv ↦ absurd (by ext i; exact i.elim0) hv⟩
      · simp [Matrix.trace]
    | succ t ih =>
      intro ht
      obtain ⟨ι, hA_pd, hA_tr⟩ := ih (Nat.le_of_succ_le ht)
      let U : Matrix (Fin d) (Fin t) ℝ := Matrix.of fun r j ↦ u (ι j) r
      let G : Matrix (Fin t) (Fin t) ℝ := Uᵀ * U
      let A : Matrix (Fin t) (Fin t) ℝ := G - ℓ t • (1 : Matrix (Fin t) (Fin t) ℝ)
      let B : Matrix (Fin t) (Fin t) ℝ := G - ℓ (t + 1) • (1 : Matrix (Fin t) (Fin t) ℝ)
      change A.PosDef at hA_pd
      change A⁻¹.trace ≤ 3 * (t : ℝ) at hA_tr
      have hB_eq : B = A + Δ • (1 : Matrix (Fin t) (Fin t) ℝ) := by
        dsimp only [A, B, ℓ]
        push_cast
        ext i j
        by_cases h : i = j
        · simp [h]; ring
        · simp [h]
      have hB_pd : B.PosDef := by
        rw [hB_eq]
        exact posDef_add_smul_one hA_pd hΔ_pos
      have hdetB : IsUnit B.det := isUnit_iff_ne_zero.mpr hB_pd.det_pos.ne'
      have hG_eq : G = B + ℓ (t + 1) • (1 : Matrix (Fin t) (Fin t) ℝ) := by
        dsimp only [B]; abel
      have htr_diff : Δ * (B⁻¹ * B⁻¹).trace ≤ A⁻¹.trace - B⁻¹.trace := by
        have h := trace_inv_sub_ge hA_pd hΔ_pos
        rwa [← hB_eq] at h
      have hBinv_sq_tr_nn : 0 ≤ (B⁻¹ * B⁻¹).trace :=
        (posSemidef_mul_self_of_herm (posDef_inv_symm hB_pd)).trace_nonneg
      have hBinv_tr_le : B⁻¹.trace ≤ 3 * (t : ℝ) := by nlinarith
      have hBinv_tr_nn : 0 ≤ B⁻¹.trace := hB_pd.inv.posSemidef.trace_nonneg
      let γ : ℝ := 3 * ((t + 1 : ℕ) : ℝ) - B⁻¹.trace
      have hγ_ge : 3 + Δ * (B⁻¹ * B⁻¹).trace ≤ γ := by
        dsimp only [γ]; push_cast; linarith
      have hγ_pos : 0 < γ := by nlinarith
      let sFun : Fin m → ℝ := fun i ↦ 1 - ℓ (t + 1) - dotProduct (Uᵀ *ᵥ u i) (B⁻¹ *ᵥ (Uᵀ *ᵥ u i))
      let NFun : Fin m → ℝ := fun i ↦ 1 + dotProduct (Uᵀ *ᵥ u i) ((B⁻¹ * B⁻¹) *ᵥ (Uᵀ *ᵥ u i))
      have hsum_s : ∑ i : Fin m, c i * sFun i =
          (d : ℝ) - (t : ℝ) - ℓ (t + 1) * ((d : ℝ) + B⁻¹.trace) := by
        have hq : ∑ i : Fin m, c i * dotProduct (Uᵀ *ᵥ u i) (B⁻¹ *ᵥ (Uᵀ *ᵥ u i)) =
            (U * B⁻¹ * Uᵀ).trace := by
          simp_rw [dotProduct_transpose_mulVec U B⁻¹]
          exact sum_weighted_quadForm_eq_trace u c hid (U * B⁻¹ * Uᵀ)
        have htr_UBU : (U * B⁻¹ * Uᵀ).trace = (t : ℝ) + ℓ (t + 1) * B⁻¹.trace := by
          calc (U * B⁻¹ * Uᵀ).trace = (B⁻¹ * Uᵀ * U).trace := by
                rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
            _ = (B⁻¹ * G).trace := by rw [Matrix.mul_assoc]
            _ = (B⁻¹ * (B + ℓ (t + 1) • (1 : Matrix (Fin t) (Fin t) ℝ))).trace := by rw [hG_eq]
            _ = (1 + ℓ (t + 1) • B⁻¹).trace := by
                rw [Matrix.mul_add, Matrix.nonsing_inv_mul B hdetB, Matrix.mul_smul, Matrix.mul_one]
            _ = (t : ℝ) + ℓ (t + 1) * B⁻¹.trace := by
                rw [Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul,
                  smul_eq_mul]
        calc ∑ i : Fin m, c i * sFun i
            = (1 - ℓ (t + 1)) * (∑ i, c i) -
                ∑ i : Fin m, c i * dotProduct (Uᵀ *ᵥ u i) (B⁻¹ *ᵥ (Uᵀ *ᵥ u i)) := by
              dsimp only [sFun]
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (1 - ℓ (t + 1)) * (d : ℝ) - ((t : ℝ) + ℓ (t + 1) * B⁻¹.trace) := by
              rw [hcsum, hq, htr_UBU]
          _ = (d : ℝ) - (t : ℝ) - ℓ (t + 1) * ((d : ℝ) + B⁻¹.trace) := by ring
      have hsum_N : ∑ i : Fin m, c i * NFun i =
          (d : ℝ) + B⁻¹.trace + ℓ (t + 1) * (B⁻¹ * B⁻¹).trace := by
        have hq : ∑ i : Fin m, c i * dotProduct (Uᵀ *ᵥ u i) ((B⁻¹ * B⁻¹) *ᵥ (Uᵀ *ᵥ u i)) =
            (U * (B⁻¹ * B⁻¹) * Uᵀ).trace := by
          simp_rw [dotProduct_transpose_mulVec U (B⁻¹ * B⁻¹)]
          exact sum_weighted_quadForm_eq_trace u c hid (U * (B⁻¹ * B⁻¹) * Uᵀ)
        have htr_UB2U : (U * (B⁻¹ * B⁻¹) * Uᵀ).trace =
            B⁻¹.trace + ℓ (t + 1) * (B⁻¹ * B⁻¹).trace := by
          calc (U * (B⁻¹ * B⁻¹) * Uᵀ).trace = ((B⁻¹ * B⁻¹) * Uᵀ * U).trace := by
                rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
            _ = ((B⁻¹ * B⁻¹) * G).trace := by rw [Matrix.mul_assoc]
            _ = ((B⁻¹ * B⁻¹) * (B + ℓ (t + 1) • (1 : Matrix (Fin t) (Fin t) ℝ))).trace := by
                rw [hG_eq]
            _ = (B⁻¹ + ℓ (t + 1) • (B⁻¹ * B⁻¹)).trace := by
                rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.nonsing_inv_mul B hdetB,
                  Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one]
            _ = B⁻¹.trace + ℓ (t + 1) * (B⁻¹ * B⁻¹).trace := by
                rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
        calc ∑ i : Fin m, c i * NFun i
            = (∑ i, c i) +
                ∑ i : Fin m, c i * dotProduct (Uᵀ *ᵥ u i) ((B⁻¹ * B⁻¹) *ᵥ (Uᵀ *ᵥ u i)) := by
              dsimp only [NFun]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (d : ℝ) + (B⁻¹.trace + ℓ (t + 1) * (B⁻¹ * B⁻¹).trace) := by
              rw [hcsum, hq, htr_UB2U]
          _ = (d : ℝ) + B⁻¹.trace + ℓ (t + 1) * (B⁻¹ * B⁻¹).trace := by ring
      have ht_le : ((t + 1 : ℕ) : ℝ) ≤ (d : ℝ) / 5 := by
        have h1 : 5 * (t + 1) ≤ d := by omega
        have h2 : (5 : ℝ) * ((t + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast h1
        linarith
      have ht_real : (t : ℝ) ≤ (d : ℝ) / 5 - 1 := by push_cast at ht_le; linarith
      have hℓ_lt : ℓ (t + 1) < 1 / 6 := by
        dsimp only [ℓ]
        have h1 : 0 < ((t + 1 : ℕ) : ℝ) * Δ := by positivity
        linarith
      have hℓ_pos : 0 < ℓ (t + 1) := by
        dsimp only [ℓ, Δ]
        have hmul : ((t + 1 : ℕ) : ℝ) * (5 / (14 * (d : ℝ))) ≤ 1 / 14 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith
      have hL_gt : (8 / 15 : ℝ) * (d : ℝ) < ∑ i : Fin m, c i * sFun i := by
        rw [hsum_s]
        have h1 : (d : ℝ) + B⁻¹.trace < (8 / 5 : ℝ) * (d : ℝ) := by linarith
        have h2 : ℓ (t + 1) * ((d : ℝ) + B⁻¹.trace) < (1 / 6 : ℝ) * ((8 / 5 : ℝ) * (d : ℝ)) := by
          nlinarith
        linarith
      have hDelta_L : ℓ (t + 1) < Δ * ∑ i : Fin m, c i * sFun i := by
        have h1 : Δ * ((8 / 15 : ℝ) * (d : ℝ)) = 4 / 21 := by
          dsimp only [Δ]
          field_simp [hd_pos.ne']
          ring
        have h2 : Δ * ((8 / 15 : ℝ) * (d : ℝ)) < Δ * ∑ i : Fin m, c i * sFun i :=
          mul_lt_mul_of_pos_left hL_gt hΔ_pos
        linarith
      have havg_pos : 0 < ∑ i : Fin m, c i * (γ * sFun i - NFun i) := by
        have hsplit : ∑ i : Fin m, c i * (γ * sFun i - NFun i) =
            γ * (∑ i, c i * sFun i) - ∑ i, c i * NFun i := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsplit, hsum_N]
        have h1 : (d : ℝ) + B⁻¹.trace < 3 * ∑ i, c i * sFun i := by linarith
        have h2 : ℓ (t + 1) * (B⁻¹ * B⁻¹).trace ≤
            (Δ * (B⁻¹ * B⁻¹).trace) * ∑ i, c i * sFun i := by
          nlinarith
        have h3 : (3 + Δ * (B⁻¹ * B⁻¹).trace) * ∑ i, c i * sFun i ≤
            γ * ∑ i, c i * sFun i := by
          have hL_pos : 0 < ∑ i, c i * sFun i := by linarith
          exact mul_le_mul_of_nonneg_right hγ_ge hL_pos.le
        linarith
      have hex : ∃ i₀ : Fin m, 0 < c i₀ * (γ * sFun i₀ - NFun i₀) := by
        by_contra hall
        push Not at hall
        have hle : ∑ i : Fin m, c i * (γ * sFun i - NFun i) ≤ 0 :=
          Finset.sum_nonpos fun i _ ↦ hall i
        linarith
      obtain ⟨i₀, hi₀⟩ := hex
      have hgap : NFun i₀ < γ * sFun i₀ := by
        have hpos : 0 < γ * sFun i₀ - NFun i₀ := pos_of_mul_pos_right hi₀ (hc i₀).le
        linarith
      have hN_pos : 0 < NFun i₀ := by
        dsimp only [NFun]
        have hpsd : (B⁻¹ * B⁻¹).PosSemidef := posSemidef_mul_self_of_herm (posDef_inv_symm hB_pd)
        have hnn : 0 ≤ dotProduct (Uᵀ *ᵥ u i₀) ((B⁻¹ * B⁻¹) *ᵥ (Uᵀ *ᵥ u i₀)) := by
          simpa using hpsd.dotProduct_mulVec_nonneg (Uᵀ *ᵥ u i₀)
        linarith
      have hs_pos : 0 < sFun i₀ := by
        have : 0 < γ * sFun i₀ := lt_trans hN_pos hgap
        exact pos_of_mul_pos_right this hγ_pos.le
      let ι' : Fin (t + 1) → Fin m := Fin.snoc ι i₀
      refine ⟨ι', ?_⟩
      let U' : Matrix (Fin d) (Fin (t + 1)) ℝ := Matrix.of fun r j ↦ u (ι' j) r
      let A' : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ :=
        U'ᵀ * U' - ℓ (t + 1) • (1 : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ)
      let e₀ : Fin t ⊕ Unit ≃ Fin (t + 1) :=
        { toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last t)
          invFun := Fin.lastCases (Sum.inr ()) Sum.inl
          left_inv := fun z ↦ by
            cases z with
            | inl j => simp
            | inr u => cases u; simp
          right_inv := fun j ↦ by
            refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp }
      have hschur := schur_block_posDef_and_trace B hB_pd (Uᵀ *ᵥ u i₀) (1 - ℓ (t + 1)) hs_pos
      set M : Matrix (Fin t ⊕ Unit) (Fin t ⊕ Unit) ℝ :=
        Matrix.fromBlocks B (Matrix.of fun i _ ↦ (Uᵀ *ᵥ u i₀) i)
          (Matrix.of fun _ j ↦ (Uᵀ *ᵥ u i₀) j) (Matrix.of fun _ _ ↦ 1 - ℓ (t + 1))
      have hsub : A'.submatrix e₀ e₀ = M := by
        ext a b
        cases a with
        | inl i =>
          cases b with
          | inl j =>
            simp only [Matrix.submatrix_apply, e₀, Equiv.coe_fn_mk, Sum.elim_inl, A', B, G, M,
              Matrix.fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
              Matrix.smul_apply, smul_eq_mul, U', U, Matrix.of_apply, ι', Fin.snoc_castSucc]
            congr 1
            by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
          | inr _ =>
            simp only [Matrix.submatrix_apply, e₀, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
              A', M, Matrix.fromBlocks_apply₁₂, Matrix.sub_apply, Matrix.mul_apply,
              Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, U', U, Matrix.of_apply, ι',
              Fin.snoc_castSucc, Fin.snoc_last, Matrix.mulVec, dotProduct]
            have hne : i.castSucc ≠ Fin.last t := Fin.castSucc_ne_last i
            simp [hne]
        | inr _ =>
          cases b with
          | inl j =>
            simp only [Matrix.submatrix_apply, e₀, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
              A', M, Matrix.fromBlocks_apply₂₁, Matrix.sub_apply, Matrix.mul_apply,
              Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, U', U, Matrix.of_apply, ι',
              Fin.snoc_castSucc, Fin.snoc_last, Matrix.mulVec, dotProduct]
            have hne : Fin.last t ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
            simp only [Matrix.one_apply_ne hne, mul_zero, sub_zero]
            refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
          | inr _ =>
            simp only [Matrix.submatrix_apply, e₀, Equiv.coe_fn_mk, Sum.elim_inr, A', M,
              Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
              Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one, U', Matrix.of_apply, ι',
              Fin.snoc_last]
            have h1 : ∑ r : Fin d, u i₀ r * u i₀ r = 1 := hu i₀
            rw [h1]
      have hA'_eq : A' = M.submatrix e₀.symm e₀.symm := by
        rw [← hsub]
        ext i j
        simp
      have hA'_pd : A'.PosDef := by
        rw [hA'_eq]
        exact hschur.1.submatrix e₀.symm.injective
      have hA'_tr_eq : A'⁻¹.trace = M⁻¹.trace := by
        rw [hA'_eq]
        have hinv_sub : (M.submatrix e₀.symm e₀.symm)⁻¹ = M⁻¹.submatrix e₀.symm e₀.symm := by
          have hdetM : IsUnit M.det := isUnit_iff_ne_zero.mpr hschur.1.det_pos.ne'
          apply Matrix.inv_eq_right_inv
          rw [Matrix.submatrix_mul_equiv M M⁻¹ e₀.symm e₀.symm e₀.symm,
            Matrix.mul_nonsing_inv M hdetM]
          ext i j
          by_cases h : i = j <;> simp [Matrix.one_apply, h]
        rw [hinv_sub]
        simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
        exact Equiv.sum_comp e₀.symm fun k ↦ M⁻¹ k k
      refine ⟨hA'_pd, ?_⟩
      rw [hA'_tr_eq, hschur.2]
      have hdiv : NFun i₀ / sFun i₀ ≤ γ := (div_le_iff₀ hs_pos).mpr hgap.le
      dsimp only [γ] at hdiv
      linarith
  obtain ⟨ι, hA_pd, _⟩ := hind (d / 5) le_rfl
  refine ⟨ι, fun a ↦ ?_⟩
  let U : Matrix (Fin d) (Fin (d / 5)) ℝ := Matrix.of fun r j ↦ u (ι j) r
  have hℓ_ge : (2 / 21 : ℝ) ≤ ℓ (d / 5) := by
    dsimp only [ℓ, Δ]
    have h1 : (5 : ℝ) * ((d / 5 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.mul_div_le d 5
    have h2 : ((d / 5 : ℕ) : ℝ) * (5 / (14 * (d : ℝ))) ≤ 1 / 14 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hquad_nn : 0 ≤ dotProduct a ((Uᵀ * U - ℓ (d / 5) • (1 : Matrix _ _ ℝ)) *ᵥ a) := by
    have h := hA_pd.posSemidef.dotProduct_mulVec_nonneg a
    simpa only [star_trivial] using h
  have hquad_eq : dotProduct a ((Uᵀ * U) *ᵥ a) =
      dotProduct (∑ j : Fin (d / 5), a j • u (ι j)) (∑ j : Fin (d / 5), a j • u (ι j)) := by
    have hUa : U *ᵥ a = ∑ j : Fin (d / 5), a j • u (ι j) := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [← hUa]
    calc dotProduct a ((Uᵀ * U) *ᵥ a)
        = dotProduct a (Uᵀ *ᵥ (U *ᵥ a)) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct (a ᵥ* Uᵀ) (U *ᵥ a) := Matrix.dotProduct_mulVec _ _ _
      _ = dotProduct (U *ᵥ a) (U *ᵥ a) := by
          rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  have hsub_eq : dotProduct a ((Uᵀ * U - ℓ (d / 5) • (1 : Matrix _ _ ℝ)) *ᵥ a) =
      dotProduct a ((Uᵀ * U) *ᵥ a) - ℓ (d / 5) * dotProduct a a := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
  rw [hsub_eq, hquad_eq] at hquad_nn
  have haa : 0 ≤ dotProduct a a := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (a j)
  nlinarith

/-! ### Applying John's Ellipsoid + Restricted Invertibility to Arbitrary Normed Spaces -/

private theorem nestedChasingRatio_ge_of_john_ri (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hd : 5 ≤ Module.finrank ℝ E) :
    let d := Module.finrank ℝ E
    let k := d / 5
    ENNReal.ofReal (Real.sqrt ((2 / 21 : ℝ) * (k : ℝ))) ≤
      nestedChasingRatio E (convexBodyFamily E) := by
  intro d k
  have hd_pos : 0 < d := by omega
  have hk_pos : 0 < k := Nat.div_pos hd (by norm_num)
  let H := EuclideanSpace ℝ (Fin d)
  have hfin : Module.finrank ℝ H = Module.finrank ℝ E := by simp [H, d]
  obtain ⟨J, hJ⟩ := TauCeti.exists_isMaxVolumeEllipsoid (𝕜 := ℝ) (E := H) (F := E) hfin
  obtain ⟨m, u, c, hu, hc, hcsum, hid⟩ := hJ.exists_sum_rankOne_eq_id
  let u_vec : Fin m → Fin d → ℝ := fun i ↦ (u i).ofLp
  have hu_dot : ∀ i, dotProduct (u_vec i) (u_vec i) = 1 := fun i ↦ by
    have hnorm : ‖u i‖ = 1 := (hu i).1
    have hsq : ∑ r : Fin d, (u i r) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (u i)
      rw [hnorm, one_pow] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    simpa [dotProduct, u_vec, sq] using hsq
  have hcsum' : ∑ i, c i = (d : ℝ) := by simpa [H, d] using hcsum
  have hid_vec : ∀ x : Fin d → ℝ, ∑ i : Fin m, c i • (dotProduct (u_vec i) x • u_vec i) = x := by
    intro x
    let vx : H := WithLp.toLp 2 x
    have hv := congrArg (fun f : H →L[ℝ] H ↦ f vx) hid
    simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.id_apply] at hv
    ext r
    have hvr := congrArg (fun v : H ↦ v r) hv
    have hinner : ∀ i : Fin m, ⟪u i, vx⟫_ℝ = dotProduct (u_vec i) x := fun i ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, u_vec, vx]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hlhs : (∑ i : Fin m, c i • InnerProductSpace.rankOne ℝ (u i) (u i) vx) r =
        ∑ i : Fin m, c i * (dotProduct (u_vec i) x * u_vec i r) := by
      change (WithLp.ofLp (∑ i : Fin m, c i • InnerProductSpace.rankOne ℝ (u i) (u i) vx)) r = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrk : InnerProductSpace.rankOne ℝ (u i) (u i) vx = ⟪u i, vx⟫_ℝ • u i := by
        simp [InnerProductSpace.rankOne_apply]
      rw [hrk, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, hinner i]
    have hvr' : (∑ i : Fin m, c i • InnerProductSpace.rankOne ℝ (u i) (u i) vx) r = x r := by
      simpa [vx] using hvr
    rw [← hvr', hlhs]
  obtain ⟨ι, hri⟩ := weighted_restricted_invertibility hd_pos u_vec c hu_dot hc hcsum' hid_vec
  let w : Fin k → H := fun j ↦ u (ι j)
  let Wlin : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] H :=
    { toFun := fun a ↦ ∑ j : Fin k, a j • w j
      map_add' := fun a b ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hW_lower : ∀ a : EuclideanSpace ℝ (Fin k),
      (2 / 21 : ℝ) * ‖a‖ ^ 2 ≤ ‖Wlin a‖ ^ 2 := by
    intro a
    have h1 := hri a.ofLp
    have ha_sq : dotProduct a.ofLp a.ofLp = ‖a‖ ^ 2 := by
      have h := EuclideanSpace.norm_sq_eq a
      simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using h.symm
    have hWa_sq : dotProduct (∑ j : Fin k, a j • u_vec (ι j))
        (∑ j : Fin k, a j • u_vec (ι j)) = ‖Wlin a‖ ^ 2 := by
      have h := EuclideanSpace.norm_sq_eq (Wlin a)
      have hcoord : ∀ r : Fin d, (Wlin a) r = (∑ j : Fin k, a j • u_vec (ι j)) r := fun r ↦ by
        change (WithLp.ofLp (∑ j : Fin k, a j • w j)) r = _
        rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [WithLp.ofLp_smul, Pi.smul_apply]
      simp only [dotProduct, sq, Real.norm_eq_abs] at h ⊢
      rw [h]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [hcoord r, abs_mul_abs_self]
    rwa [ha_sq, hWa_sq] at h1
  let S : Submodule ℝ H := LinearMap.range Wlin
  have hW_inj : Function.Injective Wlin := by
    intro a b hab
    have h0 : Wlin (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hle := hW_lower (a - b)
    rw [h0, norm_zero] at hle
    have hnorm0 : ‖a - b‖ = 0 := by nlinarith [sq_nonneg ‖a - b‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  let T_S : S →ₗ[ℝ] PiLp ⊤ (fun _ : Fin k ↦ ℝ) :=
    { toFun := fun y ↦ WithLp.toLp ⊤ (fun j ↦ ⟪w j, y.1⟫_ℝ)
      map_add' := fun y₁ y₂ ↦ by ext j; simp [inner_add_right]
      map_smul' := fun r y ↦ by ext j; simp [inner_smul_right] }
  have hT_S_lower : ∀ y : S, Real.sqrt (2 / 21 : ℝ) * ‖y.1‖ ≤ Real.sqrt (k : ℝ) * ‖T_S y‖ := by
    intro y
    obtain ⟨a, ha⟩ := y.2
    have hy_norm : ‖y.1‖ ^ 2 = ∑ j : Fin k, a j * ⟪w j, y.1⟫_ℝ := by
      have h1 : ⟪Wlin a, y.1⟫_ℝ = ‖y.1‖ ^ 2 := by
        rw [ha, real_inner_self_eq_norm_sq]
      rw [← h1]
      simp [Wlin, sum_inner, real_inner_smul_left]
    have hcs : (∑ j : Fin k, a j * ⟪w j, y.1⟫_ℝ) ^ 2 ≤
        (∑ j : Fin k, (a j) ^ 2) * (∑ j : Fin k, ⟪w j, y.1⟫_ℝ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ a j) (fun j ↦ ⟪w j, y.1⟫_ℝ)
    have ha_sq : ∑ j : Fin k, (a j) ^ 2 = ‖a‖ ^ 2 := by
      have h := EuclideanSpace.norm_sq_eq a
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hinner_sq : ∑ j : Fin k, ⟪w j, y.1⟫_ℝ ^ 2 ≤ (k : ℝ) * ‖T_S y‖ ^ 2 := by
      calc ∑ j : Fin k, ⟪w j, y.1⟫_ℝ ^ 2
          ≤ ∑ _j : Fin k, ‖T_S y‖ ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hle := PiLp.norm_apply_le (T_S y) j
            have hle' : |⟪w j, y.1⟫_ℝ| ≤ ‖T_S y‖ := by simpa [T_S, Real.norm_eq_abs] using hle
            have hsq : |⟪w j, y.1⟫_ℝ| ^ 2 ≤ ‖T_S y‖ ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hle' 2
            rwa [sq_abs] at hsq
        _ = (k : ℝ) * ‖T_S y‖ ^ 2 := by simp
    have ha_bound : (2 / 21 : ℝ) * ‖a‖ ^ 2 ≤ ‖y.1‖ ^ 2 := by
      rw [← ha]; exact hW_lower a
    have hsq_bound : (2 / 21 : ℝ) * ‖y.1‖ ^ 2 ≤ (k : ℝ) * ‖T_S y‖ ^ 2 := by
      by_cases hy0 : ‖y.1‖ = 0
      · rw [hy0]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        positivity
      · have hy_pos : 0 < ‖y.1‖ ^ 2 := sq_pos_of_ne_zero hy0
        have hstep : (2 / 21 : ℝ) * (‖y.1‖ ^ 2) ^ 2 ≤ ‖y.1‖ ^ 2 * ((k : ℝ) * ‖T_S y‖ ^ 2) := by
          calc (2 / 21 : ℝ) * (‖y.1‖ ^ 2) ^ 2
              = (2 / 21 : ℝ) * (∑ j : Fin k, a j * ⟪w j, y.1⟫_ℝ) ^ 2 := by rw [hy_norm]
            _ ≤ (2 / 21 : ℝ) * (‖a‖ ^ 2 * (∑ j : Fin k, ⟪w j, y.1⟫_ℝ ^ 2)) := by
                rw [← ha_sq]; exact mul_le_mul_of_nonneg_left hcs (by norm_num)
            _ = ((2 / 21 : ℝ) * ‖a‖ ^ 2) * (∑ j : Fin k, ⟪w j, y.1⟫_ℝ ^ 2) := by ring
            _ ≤ ‖y.1‖ ^ 2 * ((k : ℝ) * ‖T_S y‖ ^ 2) :=
                mul_le_mul ha_bound hinner_sq
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
        nlinarith
    have h1 := Real.sqrt_le_sqrt hsq_bound
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (Nat.cast_nonneg k),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
    exact h1
  have hT_S_inj : Function.Injective T_S := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hle := hT_S_lower y
    rw [hy, norm_zero, mul_zero] at hle
    have hsqrt_pos : 0 < Real.sqrt (2 / 21 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hy0 : ‖y.1‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right hle hsqrt_pos) (norm_nonneg _)
    exact Subtype.ext (norm_eq_zero.mp hy0)
  have hfin_S : Module.finrank ℝ S = k := by
    have heq := LinearEquiv.finrank_eq (LinearEquiv.ofInjective Wlin hW_inj)
    simpa using heq.symm
  have hfin_inf : Module.finrank ℝ (PiLp ⊤ (fun _ : Fin k ↦ ℝ)) = k := by
    have e := WithLp.linearEquiv ⊤ ℝ (Fin k → ℝ)
    rw [e.finrank_eq]
    simp
  have hT_S_bij : Function.Bijective T_S :=
    ⟨hT_S_inj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hfin_S, hfin_inf])).mp
        hT_S_inj⟩
  let e_S : S ≃ₗ[ℝ] PiLp ⊤ (fun _ : Fin k ↦ ℝ) := LinearEquiv.ofBijective T_S hT_S_bij
  let fLin : PiLp ⊤ (fun _ : Fin k ↦ ℝ) →ₗ[ℝ] E :=
    J.toLinearMap.comp (S.subtype.comp e_S.symm.toLinearMap)
  let fCLM : PiLp ⊤ (fun _ : Fin k ↦ ℝ) →L[ℝ] E := fLin.toContinuousLinearMap
  set L₁_real : ℝ := Real.sqrt (k : ℝ) / Real.sqrt (2 / 21 : ℝ)
  have hL₁_nn : 0 ≤ L₁_real := by positivity
  let L₁ : ℝ≥0 := ⟨L₁_real, hL₁_nn⟩
  have hf_lip : LipschitzWith L₁ fCLM := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    set z := z₁ - z₂
    let y : S := e_S.symm z
    have hTy : T_S y = z := e_S.apply_symm_apply z
    have hJle : ‖J y.1‖ ≤ ‖y.1‖ := by
      simpa using (J : H →L[ℝ] E).le_of_opNorm_le hJ.norm_le_one y.1
    have hlow := hT_S_lower y
    rw [hTy] at hlow
    have hsqrt_pos : 0 < Real.sqrt (2 / 21 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hy_le : ‖y.1‖ ≤ L₁_real * ‖z‖ := by
      dsimp only [L₁_real]
      rw [div_mul_eq_mul_div, le_div_iff₀ hsqrt_pos, mul_comm]
      exact hlow
    exact hJle.trans hy_le
  have hf_anti : AntilipschitzWith (1 : ℝ≥0) fCLM := by
    refine AntilipschitzWith.of_le_mul_dist fun z₁ z₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    set z := z₁ - z₂
    let y : S := e_S.symm z
    have hTy : T_S y = z := e_S.apply_symm_apply z
    conv_lhs => rw [← hTy]
    have : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun j ↦ ?_
    have hcontact := hJ.norm_innerSL_comp_symm_le_one (hu (ι j)).1 (hu (ι j)).2
    have hle := ((innerSL ℝ (w j)).comp (J.symm : E →L[ℝ] H)).le_of_opNorm_le hcontact (J y.1)
    simpa [T_S, w, fCLM, fLin, y] using hle
  have htrans := nestedChasingRatio_le_distortion_mul hf_lip hf_anti
    (fun K hK ↦ image_mem_convexBodyFamily fCLM hK)
    (fun _ hK ↦ nonempty_of_mem_convexBodyFamily hK)
  have hcube := unitCube_nestedChasingRatio_ge k hk_pos ⊤
  simp only [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, Real.rpow_one] at hcube
  have hcombined : ENNReal.ofReal (k : ℝ) ≤
      ((L₁ : ℝ≥0) : ℝ≥0∞) * nestedChasingRatio E (convexBodyFamily E) := by
    simpa only [mul_one] using hcube.trans htrans
  have hL₁_pos : 0 < L₁_real := by
    dsimp only [L₁_real]
    have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    positivity
  have hL₁_ne0 : (L₁ : ℝ≥0∞) ≠ 0 := by
    refine ENNReal.coe_ne_zero.mpr ?_
    exact NNReal.coe_ne_zero.mp hL₁_pos.ne'
  have hdiv : ENNReal.ofReal (k : ℝ) / (L₁ : ℝ≥0∞) ≤ nestedChasingRatio E (convexBodyFamily E) :=
    (ENNReal.div_le_iff_le_mul (Or.inl hL₁_ne0) (Or.inl ENNReal.coe_ne_top)).mpr
      (by rwa [mul_comm])
  have hval : ENNReal.ofReal (k : ℝ) / (L₁ : ℝ≥0∞) =
      ENNReal.ofReal (Real.sqrt ((2 / 21 : ℝ) * (k : ℝ))) := by
    rw [← ENNReal.ofReal_coe_nnreal, show (L₁ : ℝ) = L₁_real from rfl,
      ← ENNReal.ofReal_div_of_pos hL₁_pos]
    congr 1
    dsimp only [L₁_real]
    have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    have hsq_k : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_r).ne'
    have hsq_c : Real.sqrt (2 / 21 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [Real.sqrt_mul (by norm_num)]
    field_simp [hsq_k, hsq_c]
    exact (Real.sq_sqrt hk_r.le).symm
  rwa [← hval]

/-- **Strong dimension lower bound for arbitrary normed spaces**: for every finite-dimensional
real normed space `E` of dimension `d ≥ 1`, `(1 / 8) √d ≤ R̂(E)`. -/
theorem nestedChasingRatio_convexBody_ge_sqrt (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hd : 0 < Module.finrank ℝ E) :
    ENNReal.ofReal ((1 / 8 : ℝ) * Real.sqrt (Module.finrank ℝ E)) ≤
      nestedChasingRatio E (convexBodyFamily E) := by
  set d := Module.finrank ℝ E
  by_cases h64 : d ≤ 64
  · have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
    have h1 := one_le_nestedChasingRatio_convexBody E
    have hle : (1 / 8 : ℝ) * Real.sqrt (d : ℝ) ≤ 1 := by
      have hd_le : (d : ℝ) ≤ 64 := by exact_mod_cast h64
      have hsq : Real.sqrt (d : ℝ) ≤ 8 := by
        calc Real.sqrt (d : ℝ) ≤ Real.sqrt 64 := Real.sqrt_le_sqrt hd_le
          _ = Real.sqrt (8 ^ 2) := by norm_num
          _ = 8 := Real.sqrt_sq (by norm_num)
      linarith
    calc ENNReal.ofReal ((1 / 8 : ℝ) * Real.sqrt (d : ℝ))
        ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hle
      _ = 1 := ENNReal.ofReal_one
      _ ≤ nestedChasingRatio E (convexBodyFamily E) := h1
  · have hd65 : 65 ≤ d := by omega
    have hri := nestedChasingRatio_ge_of_john_ri E (by omega)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hri
    have hk_ge : ((d : ℝ) - 4) / 5 ≤ ((d / 5 : ℕ) : ℝ) := by
      have h1 : d ≤ 5 * (d / 5) + 4 := by omega
      have h2 : (d : ℝ) ≤ 5 * ((d / 5 : ℕ) : ℝ) + 4 := by exact_mod_cast h1
      linarith
    have hinner : (1 / 64 : ℝ) * (d : ℝ) ≤ (2 / 21 : ℝ) * ((d / 5 : ℕ) : ℝ) := by
      have hd_r : (65 : ℝ) ≤ d := by exact_mod_cast hd65
      nlinarith
    have hsqrt := Real.sqrt_le_sqrt hinner
    rw [Real.sqrt_mul (by norm_num)] at hsqrt
    have h64_sq : Real.sqrt (1 / 64 : ℝ) = 1 / 8 := by
      rw [show (1 / 64 : ℝ) = (1 / 8 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h64_sq] at hsqrt

/-- **Explicit `d^(1/6)` lower bound for arbitrary normed spaces (Section 2)**: for every
finite-dimensional real normed space `E` of dimension `d ≥ 1`,
`(1 / 2) d^(1/6) ≤ R̂(E) ≤ R(E)`. -/
theorem nestedChasingRatio_convexBody_ge_sixth (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hd : 0 < Module.finrank ℝ E) :
    ENNReal.ofReal ((1 / 2 : ℝ) * (Module.finrank ℝ E : ℝ) ^ (1 / 6 : ℝ)) ≤
      nestedChasingRatio E (convexBodyFamily E) := by
  set d := Module.finrank ℝ E
  by_cases h64 : d ≤ 64
  · have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
    have h1 := one_le_nestedChasingRatio_convexBody E
    have hle : (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 6 : ℝ) ≤ 1 := by
      have hd_le : (d : ℝ) ≤ 64 := by exact_mod_cast h64
      have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hpow : (d : ℝ) ^ (1 / 6 : ℝ) ≤ 2 := by
        calc (d : ℝ) ^ (1 / 6 : ℝ) ≤ (64 : ℝ) ^ (1 / 6 : ℝ) :=
              Real.rpow_le_rpow hd_nn hd_le (by norm_num)
          _ = ((2 : ℝ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by norm_num
          _ = 2 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    calc ENNReal.ofReal ((1 / 2 : ℝ) * (d : ℝ) ^ (1 / 6 : ℝ))
        ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hle
      _ = 1 := ENNReal.ofReal_one
      _ ≤ nestedChasingRatio E (convexBodyFamily E) := h1
  · have hd65 : 65 ≤ d := by omega
    have hsqrt := nestedChasingRatio_convexBody_ge_sqrt E hd
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hsqrt
    have hd_r : (65 : ℝ) ≤ d := by exact_mod_cast hd65
    have hd_pos : (0 : ℝ) < d := by linarith
    have hpow_ge : (4 : ℝ) ≤ (d : ℝ) ^ (1 / 3 : ℝ) := by
      have h64_lt : (64 : ℝ) ≤ d := by linarith
      calc (4 : ℝ) = ((4 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ = (64 : ℝ) ^ (1 / 3 : ℝ) := by norm_num
        _ ≤ (d : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) h64_lt (by norm_num)
    have hsplit : Real.sqrt (d : ℝ) = (d : ℝ) ^ (1 / 3 : ℝ) * (d : ℝ) ^ (1 / 6 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd_pos]
      norm_num
    rw [hsplit]
    have h6_nn : 0 ≤ (d : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_nonneg hd_pos.le _
    nlinarith

/-- **Theorem 1.2 (`\label{lower_bounds}`, `ℓ_p^d` part)**: for every `d ≥ 1` and `p ∈ [1, ∞]`,
`(1 / 8) max(d^(1 - 1/p), √d) ≤ R̂(ℓ_p^d) ≤ R(ℓ_p^d)`. -/
theorem nestedChasingRatio_lp_lower_bound (d : ℕ) (hd : 0 < d) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ENNReal.ofReal ((1 / 8 : ℝ) * max ((d : ℝ) ^ (1 - p⁻¹.toReal)) (Real.sqrt (d : ℝ))) ≤
      nestedChasingRatio (PiLp p (fun _ : Fin d ↦ ℝ))
        (convexBodyFamily (PiLp p (fun _ : Fin d ↦ ℝ))) := by
  let E := PiLp p (fun _ : Fin d ↦ ℝ)
  have hfin : Module.finrank ℝ E = d := by
    have e := WithLp.linearEquiv p ℝ (Fin d → ℝ)
    rw [e.finrank_eq]
    simp
  have hcube := unitCube_nestedChasingRatio_ge d hd p
  have hsqrt := nestedChasingRatio_convexBody_ge_sqrt E (by rw [hfin]; exact hd)
  rw [hfin] at hsqrt
  rw [mul_max_of_nonneg _ _ (by norm_num)]
  rcases le_total ((1 / 8 : ℝ) * (d : ℝ) ^ (1 - p⁻¹.toReal))
      ((1 / 8 : ℝ) * Real.sqrt (d : ℝ)) with h | h
  · rw [max_eq_right h]; exact hsqrt
  · rw [max_eq_left h]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hcube
    have hnn : 0 ≤ (d : ℝ) ^ (1 - p⁻¹.toReal) := Real.rpow_nonneg (Nat.cast_nonneg d) _
    linarith

universe u

/-- **Theorem 1.2**: combined asymptotic lower bounds for nested convex
body chasing over `ℓ_p^d` (`p ∈ [1, ∞]`) and over arbitrary finite-dimensional real normed
spaces. -/
theorem lower_bounds :
    (∃ c₁ > (0 : ℝ), ∀ (d : ℕ) (_ : 0 < d) (p : ℝ≥0∞) [Fact (1 ≤ p)],
      ENNReal.ofReal (c₁ * max ((d : ℝ) ^ (1 - p⁻¹.toReal)) (Real.sqrt (d : ℝ))) ≤
        nestedChasingRatio (PiLp p (fun _ : Fin d ↦ ℝ))
          (convexBodyFamily (PiLp p (fun _ : Fin d ↦ ℝ)))) ∧
    (∃ c₂ > (0 : ℝ), ∀ (d : ℕ) (_ : 0 < d) (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E], Module.finrank ℝ E = d →
      ENNReal.ofReal (c₂ * (d : ℝ) ^ (1 / 6 : ℝ)) ≤
        nestedChasingRatio E (convexBodyFamily E)) := by
  refine ⟨⟨1 / 8, by norm_num, fun d hd p _ ↦ nestedChasingRatio_lp_lower_bound d hd p⟩,
    ⟨1 / 2, by norm_num, fun d hd E _ _ _ hfin ↦ ?_⟩⟩
  simpa only [hfin] using nestedChasingRatio_convexBody_ge_sixth E (by rw [hfin]; exact hd)

end Papers.arxiv_2307_09350
