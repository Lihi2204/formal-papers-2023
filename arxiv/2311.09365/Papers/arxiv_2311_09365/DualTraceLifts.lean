module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Porumbel, "Semidefinite Programming
   by Projective Cutting Planes", arXiv:2311.09365 (v1), https://arxiv.org/abs/2311.09365.
   Original paper copyright (c) 2023 Daniel Porumbel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2311_09365.Defs

import Mathlib.Algebra.Order.Star.Real

/-!
# `(SDP)`–`(SDP-LP)` Equivalence and Constant/Bounded-Trace Eigenvalue Lifts

This module formalizes coordinatewise nonnegativity cuts, the exact equivalence between `(SDP)`
and `(SDP-LP)` over `Set.univ`, constant-trace eigenvalue reformulations, and zero-bordered
bounded-trace lifts from Daniel Porumbel, *Semidefinite Programming by Projective Cutting Planes*
(`arXiv:2311.09365v1`, Sections 1, 4, and Appendix Remark 3), strictly inside
`namespace Papers.arxiv_2311_09365`.

## Main declarations

* `Papers.arxiv_2311_09365.nonnegLinearCuts`,
  `Papers.arxiv_2311_09365.isLinearCutFeasible_nonnegLinearCuts_iff`,
  `Papers.arxiv_2311_09365.posSemidef_iff_frobInner_vecMulVec_nonneg_of_isSymm`,
  `Papers.arxiv_2311_09365.isSdpProgramFeasible_iff_isSdpLpCutFeasible_univ`,
  `Papers.arxiv_2311_09365.sdpFeasibleSet_eq_sdpLpOuterSet_univ`: nonnegativity cuts and
  `(SDP)`–`(SDP-LP)` equivalence.
* `Papers.arxiv_2311_09365.IsDualSdpFeasible.trace_eq_of_eq_one`,
  `Papers.arxiv_2311_09365.isDualSdpFeasible_sumElim_one_iff`,
  `Papers.arxiv_2311_09365.posSemidef_pcpSlack_sumElim_one_iff`,
  `Papers.arxiv_2311_09365.dotProduct_sumElim_le_inf_eigenvalues_of_posSemidef`,
  `Papers.arxiv_2311_09365.zeroBorderMatrix`, `Papers.arxiv_2311_09365.boundedTraceFamily`,
  `Papers.arxiv_2311_09365.boundedTraceRhs`,
  `Papers.arxiv_2311_09365.IsDualSdpFeasible.toBlocks₁₁_of_boundedTraceFamily`,
  `Papers.arxiv_2311_09365.IsDualSdpFeasible.fromBlocks_boundedTraceFamily`,
  `Papers.arxiv_2311_09365.posSemidef_pcpSlack_boundedTraceFamily_iff`: constant-trace and
  bounded-trace lifts.

## Source correspondence

* Section 1 (`\eqref{sdp1}`, `\eqref{sdp2}`): `nonnegLinearCuts`,
  `isLinearCutFeasible_nonnegLinearCuts_iff`,
  `posSemidef_iff_frobInner_vecMulVec_nonneg_of_isSymm`,
  `isSdpProgramFeasible_iff_isSdpLpCutFeasible_univ`, `sdpFeasibleSet_eq_sdpLpOuterSet_univ`,
  `convex_sdpLpOuterSet`.
* Section 1, Section 4, Remark 3: `IsDualSdpFeasible.trace_eq_of_eq_one`,
  `IsDualSdpFeasible.trace_eq_dotProduct_of_pcpLinearMap_eq_one`,
  `isDualSdpFeasible_sumElim_one_iff`, `pcpSlack_sumElim_one`,
  `posSemidef_pcpSlack_sumElim_one_iff`, `posSemidef_pcpSlack_sumElim_one_inf_eigenvalues`,
  `dotProduct_sumElim_le_inf_eigenvalues_of_posSemidef`,
  `dotProduct_sumElim_eq_inf_eigenvalues_iff`, `zeroBorderMatrix`, `boundedTraceFamily`,
  `boundedTraceRhs`, `IsDualSdpFeasible.toBlocks₁₁_of_boundedTraceFamily`,
  `IsDualSdpFeasible.fromBlocks_boundedTraceFamily`, `pcpSlack_boundedTraceFamily`,
  `posSemidef_pcpSlack_boundedTraceFamily_iff`, `posSemidef_pcpSlack_boundedTraceFamily_zero`,
  `boundedTraceRhs_dotProduct_le_of_posSemidef`, `boundedTraceRhs_dotProduct_eq_iff_of_posSemidef`.

## Formalization Notes

None in the results formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2311_09365

open Matrix

/-! ### Coordinatewise nonnegativity cuts and `(SDP)` vs `(SDP-LP)` equivalence -/

section NonnegCutsAndSdpLpEquiv

/-- Linear inequality family encoding coordinatewise nonnegativity `0 ≤ y i` via `-e_i ⬝ᵥ y ≤ 0`. -/
def nonnegLinearCuts (k : Type*) [DecidableEq k] : Set ((k → ℝ) × ℝ) :=
  Set.range fun i : k ↦ (-Pi.single i (1 : ℝ), (0 : ℝ))

theorem nonnegLinearCuts_def (k : Type*) [DecidableEq k] :
    nonnegLinearCuts k = Set.range fun i : k ↦ (-Pi.single i (1 : ℝ), (0 : ℝ)) := rfl

@[simp, grind =] theorem mem_nonnegLinearCuts_iff {k : Type*} [DecidableEq k] {p : (k → ℝ) × ℝ} :
    p ∈ nonnegLinearCuts k ↔ ∃ i : k, (-Pi.single i (1 : ℝ), (0 : ℝ)) = p := Iff.rfl

/-- Feasibility for `nonnegLinearCuts k` is equivalent to `∀ i : k, 0 ≤ y i`. -/
@[grind =] theorem isLinearCutFeasible_nonnegLinearCuts_iff {k : Type*} [Fintype k]
    [DecidableEq k] {y : k → ℝ} :
    IsLinearCutFeasible (nonnegLinearCuts k) y ↔ ∀ i : k, 0 ≤ y i := by
  simp only [isLinearCutFeasible_iff, mem_nonnegLinearCuts_iff, forall_exists_index,
    forall_apply_eq_imp_iff, neg_dotProduct, single_dotProduct, one_mul, Left.neg_nonpos_iff]

/-- A real symmetric matrix `X` is PSD iff `0 ≤ frobInner X (vecMulVec d d)` for all `d`. -/
theorem posSemidef_iff_frobInner_vecMulVec_nonneg_of_isSymm {n : Type*} [Fintype n]
    {X : Matrix n n ℝ} (hX : X.IsSymm) :
    X.PosSemidef ↔ ∀ d : n → ℝ, 0 ≤ frobInner X (vecMulVec d d) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, h⟩ d ↦ ?_, fun h ↦ ⟨Matrix.isHermitian_iff_isSymm.mpr hX, fun d ↦ ?_⟩⟩
  · rw [frobInner_vecMulVec_self]; simpa only [star_trivial] using h d
  · simpa only [star_trivial, frobInner_vecMulVec_self] using h d

/-- Primal SDP feasibility equals `IsSdpLpCutFeasible` on `Set.univ` for symmetric `A i` and `C`. -/
theorem isSdpProgramFeasible_iff_isSdpLpCutFeasible_univ {k n : Type*} [Fintype k] [Fintype n]
    {A : k → Matrix n n ℝ} {C : Matrix n n ℝ} (hA : ∀ i : k, (A i).IsSymm) (hC : C.IsSymm)
    (L : Set ((k → ℝ) × ℝ)) (y : k → ℝ) :
    IsSdpProgramFeasible A C L y ↔ IsSdpLpCutFeasible A C L Set.univ y := by
  rw [isSdpProgramFeasible_iff, isSdpLpCutFeasible_iff,
    posSemidef_iff_frobInner_vecMulVec_nonneg_of_isSymm (isSymm_pcpSlack hA hC y)]
  simp only [Set.mem_univ, forall_true_left, and_comm]

/-- For symmetric `A i` and `C`, `sdpFeasibleSet A C L = sdpLpOuterSet A C L Set.univ`. -/
theorem sdpFeasibleSet_eq_sdpLpOuterSet_univ {k n : Type*} [Fintype k] [Fintype n]
    {A : k → Matrix n n ℝ} {C : Matrix n n ℝ} (hA : ∀ i : k, (A i).IsSymm) (hC : C.IsSymm)
    (L : Set ((k → ℝ) × ℝ)) : sdpFeasibleSet A C L = sdpLpOuterSet A C L Set.univ := by
  ext y; simp only [mem_sdpFeasibleSet_iff, mem_sdpLpOuterSet_iff,
    isSdpProgramFeasible_iff_isSdpLpCutFeasible_univ hA hC L y]

/-- Every outer cutting-plane approximation region `sdpLpOuterSet A C L Dset` is convex. -/
theorem convex_sdpLpOuterSet {k n : Type*} [Fintype k] [Fintype n]
    (A : k → Matrix n n ℝ) (C : Matrix n n ℝ) (L : Set ((k → ℝ) × ℝ)) (Dset : Set (n → ℝ)) :
    Convex ℝ (sdpLpOuterSet A C L Dset) := by
  intro u hu v hv a b ha hb hab
  rw [mem_sdpLpOuterSet_iff, isSdpLpCutFeasible_iff] at hu hv ⊢
  refine ⟨convex_isLinearCutFeasible L hu.1 hv.1 ha hb hab, fun d hd ↦ ?_⟩
  rw [pcpSlack_affine_combo A C u v hab, frobInner_add_left, frobInner_smul_left,
    frobInner_smul_left]
  exact add_nonneg (mul_nonneg ha (hu.2 d hd)) (mul_nonneg hb (hv.2 d hd))

end NonnegCutsAndSdpLpEquiv

/-! ### Identity-constraint eigenvalue separation and zero-bordered bounded-trace lifts -/

section ConstantAndBoundedTrace

private lemma dotProduct_sumElim_unit {k : Type*} [Fintype k]
    (b : k → ℝ) (bLast : ℝ) (y₀ : k → ℝ) (yLast : ℝ) :
    Sum.elim b (fun _ : Unit ↦ bLast) ⬝ᵥ Sum.elim y₀ (fun _ : Unit ↦ yLast) =
      b ⬝ᵥ y₀ + bLast * yLast := by simp [dotProduct, Fintype.sum_sum_type]

/-- If `A i₀ = 1`, every dual-feasible matrix `Z` satisfies `Z.trace = b i₀`. -/
theorem IsDualSdpFeasible.trace_eq_of_eq_one {k n : Type*} [Fintype n] [DecidableEq n]
    {A : k → Matrix n n ℝ} {b : k → ℝ} {Z : Matrix n n ℝ} (hZ : IsDualSdpFeasible A b Z)
    {i₀ : k} (hi₀ : A i₀ = 1) : Z.trace = b i₀ := by
  have h := hZ.2 i₀; rwa [hi₀, frobInner_one_left] at h

/-- If `pcpLinearMap A c = 1`, every dual-feasible matrix `Z` has trace `Z.trace = c ⬝ᵥ b`. -/
theorem IsDualSdpFeasible.trace_eq_dotProduct_of_pcpLinearMap_eq_one {k n : Type*}
    [Fintype k] [Fintype n] [DecidableEq n] {A : k → Matrix n n ℝ} {b c : k → ℝ}
    {Z : Matrix n n ℝ} (hZ : IsDualSdpFeasible A b Z) (hc : pcpLinearMap A c = 1) :
    Z.trace = c ⬝ᵥ b := by
  rw [← frobInner_one_left Z, ← hc, frobInner_pcpLinearMap_left]; simp only [dotProduct, hZ.2]

/-- Adjoining `1` on `k ⊕ Unit` with RHS `τ` imposes `Z.trace = τ` alongside `IsDualSdpFeasible`. -/
theorem isDualSdpFeasible_sumElim_one_iff {k n : Type*} [Fintype n] [DecidableEq n]
    {A : k → Matrix n n ℝ} {b : k → ℝ} {τ : ℝ} {Z : Matrix n n ℝ} :
    IsDualSdpFeasible (Sum.elim A (fun _ : Unit ↦ (1 : Matrix n n ℝ)))
      (Sum.elim b (fun _ : Unit ↦ τ)) Z ↔ IsDualSdpFeasible A b Z ∧ Z.trace = τ := by
  simp only [isDualSdpFeasible_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Unique.forall_iff,
    frobInner_one_left, and_assoc]

/-- Separating an identity-matrix coordinate on `k ⊕ Unit` yields `pcpSlack A C y₀ - yLast • 1`. -/
theorem pcpSlack_sumElim_one {k n : Type*} [Fintype k] [DecidableEq n]
    (A : k → Matrix n n ℝ) (C : Matrix n n ℝ) (y₀ : k → ℝ) (yLast : ℝ) :
    pcpSlack (Sum.elim A (fun _ : Unit ↦ (1 : Matrix n n ℝ))) C
      (Sum.elim y₀ (fun _ : Unit ↦ yLast)) = pcpSlack A C y₀ - yLast • (1 : Matrix n n ℝ) := by
  rw [pcpSlack_def, pcpSlack_def, pcpLinearMap_def, pcpLinearMap_def, Fintype.sum_sum_type]
  simp [sub_sub]

private lemma posSemidef_sub_smul_one_iff_le_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.IsHermitian) (yLast : ℝ) :
    (S - yLast • (1 : Matrix n n ℝ)).PosSemidef ↔ ∀ j : n, yLast ≤ hS.eigenvalues j := by
  refine ⟨fun hpsd j ↦ ?_, fun hle ↦ ?_⟩
  · let u : EuclideanSpace ℝ n := hS.eigenvectorBasis j
    let v : n → ℝ := u.ofLp
    have hv1 : v ⬝ᵥ v = 1 := by
      have hnorm : ‖u‖ = 1 := hS.eigenvectorBasis.orthonormal.1 j
      have hinner : inner ℝ u u = v ⬝ᵥ v := by
        rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun r _ ↦ by simp [v, sq]
      rw [← hinner, real_inner_self_eq_norm_sq, hnorm, one_pow]
    have hq := hpsd.dotProduct_mulVec_nonneg v
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hS.mulVec_eigenvectorBasis j, dotProduct_sub, dotProduct_smul, dotProduct_smul, hv1,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, sub_nonneg] at hq
    exact hq
  · let U : Matrix n n ℝ := hS.eigenvectorUnitary
    have hshift : S - yLast • (1 : Matrix n n ℝ) =
        U * Matrix.diagonal (fun j ↦ hS.eigenvalues j - yLast) * Uᴴ := by
      have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hS.eigenvectorUnitary
      have hdiag : Matrix.diagonal (fun j : n ↦ hS.eigenvalues j - yLast) =
          Matrix.diagonal hS.eigenvalues - yLast • (1 : Matrix n n ℝ) := by
        ext r s; by_cases hrs : r = s <;> simp [hrs]
      rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hU]
      simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        RCLike.ofReal_real_eq_id, Function.id_comp] using
        congrArg (· - yLast • (1 : Matrix n n ℝ)) hS.spectral_theorem
    rw [hshift]
    have hd : (Matrix.diagonal fun j : n ↦ hS.eigenvalues j - yLast).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun j ↦ sub_nonneg.mpr (hle j)
    exact hd.mul_mul_conjTranspose_same U

/-- For Hermitian `pcpSlack A C y₀`, the identity-augmented slack is PSD iff `yLast` is at most
every eigenvalue of `pcpSlack A C y₀`. -/
theorem posSemidef_pcpSlack_sumElim_one_iff {k n : Type*} [Fintype k] [Fintype n] [DecidableEq n]
    {A : k → Matrix n n ℝ} {C : Matrix n n ℝ} {y₀ : k → ℝ}
    (hS : (pcpSlack A C y₀).IsHermitian) (yLast : ℝ) :
    (pcpSlack (Sum.elim A (fun _ : Unit ↦ (1 : Matrix n n ℝ))) C
      (Sum.elim y₀ (fun _ : Unit ↦ yLast))).PosSemidef ↔ ∀ j : n, yLast ≤ hS.eigenvalues j := by
  rw [pcpSlack_sumElim_one, posSemidef_sub_smul_one_iff_le_eigenvalues hS]

/-- Setting `yLast` to the minimum eigenvalue of `pcpSlack A C y₀` makes the augmented slack PSD. -/
theorem posSemidef_pcpSlack_sumElim_one_inf_eigenvalues {k n : Type*} [Fintype k] [Fintype n]
    [DecidableEq n] [Nonempty n] {A : k → Matrix n n ℝ} {C : Matrix n n ℝ} {y₀ : k → ℝ}
    (hS : (pcpSlack A C y₀).IsHermitian) :
    (pcpSlack (Sum.elim A (fun _ : Unit ↦ (1 : Matrix n n ℝ))) C
      (Sum.elim y₀
        (fun _ : Unit ↦ Finset.univ.inf' Finset.univ_nonempty hS.eigenvalues))).PosSemidef := by
  rw [posSemidef_pcpSlack_sumElim_one_iff hS]
  exact fun j ↦ Finset.inf'_le hS.eigenvalues (Finset.mem_univ j)

/-- Whenever `0 ≤ bLast`, setting `yLast` to the minimum eigenvalue maximizes the augmented
objective over all PSD-feasible `yLast`. -/
theorem dotProduct_sumElim_le_inf_eigenvalues_of_posSemidef {k n : Type*} [Fintype k] [Fintype n]
    [DecidableEq n] [Nonempty n] {A : k → Matrix n n ℝ} {C : Matrix n n ℝ} (b : k → ℝ)
    {bLast : ℝ} (hbLast : 0 ≤ bLast) {y₀ : k → ℝ} (hS : (pcpSlack A C y₀).IsHermitian) {yLast : ℝ}
    (hyLast : (pcpSlack (Sum.elim A (fun _ : Unit ↦ (1 : Matrix n n ℝ))) C
      (Sum.elim y₀ (fun _ : Unit ↦ yLast))).PosSemidef) :
    Sum.elim b (fun _ : Unit ↦ bLast) ⬝ᵥ Sum.elim y₀ (fun _ : Unit ↦ yLast) ≤
      Sum.elim b (fun _ : Unit ↦ bLast) ⬝ᵥ
        Sum.elim y₀ (fun _ : Unit ↦ Finset.univ.inf' Finset.univ_nonempty hS.eigenvalues) := by
  rw [posSemidef_pcpSlack_sumElim_one_iff hS] at hyLast
  have hle : yLast ≤ Finset.univ.inf' Finset.univ_nonempty hS.eigenvalues :=
    (Finset.le_inf'_iff Finset.univ_nonempty hS.eigenvalues).mpr fun j _ ↦ hyLast j
  rw [dotProduct_sumElim_unit, dotProduct_sumElim_unit]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hle hbLast) (b ⬝ᵥ y₀)

/-- Whenever `0 < bLast`, `yLast` is PSD-feasible and attains the maximum augmented objective iff
`yLast` equals the minimum eigenvalue of `pcpSlack A C y₀`. -/
theorem dotProduct_sumElim_eq_inf_eigenvalues_iff {k n : Type*} [Fintype k] [Fintype n]
    [DecidableEq n] [Nonempty n] {A : k → Matrix n n ℝ} {C : Matrix n n ℝ} (b : k → ℝ)
    {bLast : ℝ} (hbLast : 0 < bLast) {y₀ : k → ℝ} (hS : (pcpSlack A C y₀).IsHermitian) {yLast : ℝ} :
    ((pcpSlack (Sum.elim A (fun _ : Unit ↦ (1 : Matrix n n ℝ))) C
        (Sum.elim y₀ (fun _ : Unit ↦ yLast))).PosSemidef ∧
      Sum.elim b (fun _ : Unit ↦ bLast) ⬝ᵥ Sum.elim y₀ (fun _ : Unit ↦ yLast) =
        Sum.elim b (fun _ : Unit ↦ bLast) ⬝ᵥ
          Sum.elim y₀ (fun _ : Unit ↦ Finset.univ.inf' Finset.univ_nonempty hS.eigenvalues)) ↔
      yLast = Finset.univ.inf' Finset.univ_nonempty hS.eigenvalues := by
  refine ⟨fun ⟨_, heq⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · rw [dotProduct_sumElim_unit, dotProduct_sumElim_unit, add_left_cancel_iff,
      mul_eq_mul_left_iff] at heq
    exact heq.resolve_right hbLast.ne'
  · subst h0; exact ⟨posSemidef_pcpSlack_sumElim_one_inf_eigenvalues hS, rfl⟩

/-- Zero-bordered `(n ⊕ Unit) × (n ⊕ Unit)` matrix `Matrix.fromBlocks M 0 0 0`. -/
def zeroBorderMatrix {n : Type*} (M : Matrix n n ℝ) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  Matrix.fromBlocks M 0 0 0

theorem zeroBorderMatrix_def {n : Type*} (M : Matrix n n ℝ) :
    zeroBorderMatrix M = Matrix.fromBlocks M 0 0 0 := rfl
@[simp, grind =] theorem zeroBorderMatrix_inl_inl {n : Type*} (M : Matrix n n ℝ) (r s : n) :
    zeroBorderMatrix M (Sum.inl r) (Sum.inl s) = M r s := rfl
@[simp, grind =] theorem zeroBorderMatrix_inl_inr {n : Type*} (M : Matrix n n ℝ) (r : n)
    (u : Unit) : zeroBorderMatrix M (Sum.inl r) (Sum.inr u) = 0 := rfl
@[simp, grind =] theorem zeroBorderMatrix_inr_inl {n : Type*} (M : Matrix n n ℝ) (u : Unit)
    (s : n) : zeroBorderMatrix M (Sum.inr u) (Sum.inl s) = 0 := rfl
@[simp, grind =] theorem zeroBorderMatrix_inr_inr {n : Type*} (M : Matrix n n ℝ) (u v : Unit) :
    zeroBorderMatrix M (Sum.inr u) (Sum.inr v) = 0 := rfl

/-- Symmetry of `M` is preserved by `zeroBorderMatrix`. -/
theorem isSymm_zeroBorderMatrix {n : Type*} {M : Matrix n n ℝ} (hM : M.IsSymm) :
    (zeroBorderMatrix M).IsSymm := IsSymm.fromBlocks hM transpose_zero isSymm_zero

/-- Pairing `zeroBorderMatrix M` on the left under `Matrix.frobInner` extracts `ZAug.toBlocks₁₁`. -/
@[simp, grind =] theorem frobInner_zeroBorderMatrix_left {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (ZAug : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ) :
    frobInner (zeroBorderMatrix M) ZAug = frobInner M ZAug.toBlocks₁₁ := by
  rw [frobInner_eq_sum, frobInner_eq_sum]; simp [Fintype.sum_sum_type, toBlocks₁₁]

/-- Augmented `(k ⊕ Unit)` constraint family for imposing a bounded dual trace. -/
def boundedTraceFamily {k n : Type*} [DecidableEq n] (A : k → Matrix n n ℝ) :
    k ⊕ Unit → Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  Sum.elim (fun i ↦ zeroBorderMatrix (A i)) (fun _ ↦ 1)

theorem boundedTraceFamily_def {k n : Type*} [DecidableEq n] (A : k → Matrix n n ℝ) :
    boundedTraceFamily A = Sum.elim (fun i ↦ zeroBorderMatrix (A i)) (fun _ ↦ 1) := rfl
@[simp, grind =] theorem boundedTraceFamily_inl {k n : Type*} [DecidableEq n]
    (A : k → Matrix n n ℝ) (i : k) : boundedTraceFamily A (Sum.inl i) = zeroBorderMatrix (A i) :=
  rfl
@[simp, grind =] theorem boundedTraceFamily_inr {k n : Type*} [DecidableEq n]
    (A : k → Matrix n n ℝ) (u : Unit) : boundedTraceFamily A (Sum.inr u) = 1 := rfl

/-- Symmetry of every `A i` implies symmetry of every matrix in `boundedTraceFamily A`. -/
theorem isSymm_boundedTraceFamily {k n : Type*} [DecidableEq n] {A : k → Matrix n n ℝ}
    (hA : ∀ i : k, (A i).IsSymm) : ∀ idx : k ⊕ Unit, (boundedTraceFamily A idx).IsSymm
  | Sum.inl i => isSymm_zeroBorderMatrix (hA i)
  | Sum.inr _ => isSymm_one

/-- Augmented `(k ⊕ Unit)` right-hand side `Sum.elim b (fun _ ↦ Btr)` pairing `b` with `Btr`. -/
def boundedTraceRhs {k : Type*} (b : k → ℝ) (Btr : ℝ) : k ⊕ Unit → ℝ := Sum.elim b (fun _ ↦ Btr)

theorem boundedTraceRhs_def {k : Type*} (b : k → ℝ) (Btr : ℝ) :
    boundedTraceRhs b Btr = Sum.elim b (fun _ ↦ Btr) := rfl
@[simp, grind =] theorem boundedTraceRhs_inl {k : Type*} (b : k → ℝ) (Btr : ℝ) (i : k) :
    boundedTraceRhs b Btr (Sum.inl i) = b i := rfl
@[simp, grind =] theorem boundedTraceRhs_inr {k : Type*} (b : k → ℝ) (Btr : ℝ) (u : Unit) :
    boundedTraceRhs b Btr (Sum.inr u) = Btr := rfl

private lemma posSemidef_fromBlocks_zero_unit_iff {n : Type*} {S : Matrix n n ℝ} {α : ℝ} :
    (Matrix.fromBlocks S (0 : Matrix n Unit ℝ) 0 (Matrix.of fun _ _ : Unit ↦ α)).PosSemidef ↔
      S.PosSemidef ∧ 0 ≤ α := by
  refine ⟨fun hM ↦ ?_, fun ⟨hS, hα⟩ ↦ ?_⟩
  · have hsub : (Matrix.fromBlocks S (0 : Matrix n Unit ℝ) 0
        (Matrix.of fun _ _ : Unit ↦ α)).submatrix Sum.inl Sum.inl = S := by ext; rfl
    exact ⟨hsub ▸ hM.submatrix Sum.inl, hM.diag_nonneg (i := Sum.inr ())⟩
  · refine ⟨Matrix.isHermitian_fromBlocks_iff.mpr ⟨hS.isHermitian, rfl, rfl, ?_⟩, fun x ↦ ?_⟩
    · ext ⟨⟩ ⟨⟩; rfl
    · let x₁ : n →₀ ℝ := x.comapDomain Sum.inl Sum.inl_injective.injOn
      let c : ℝ := x (Sum.inr ())
      let x' : n ⊕ Unit →₀ ℝ := x₁.mapDomain Sum.inl + Finsupp.single (Sum.inr ()) c
      let M : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
        Matrix.fromBlocks S 0 0 (Matrix.of fun _ _ : Unit ↦ α)
      have hx : x = x' := by
        ext (r | ⟨⟩)
        · simp [x', x₁, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
        · simp [x', c, Finsupp.mapDomain_of_notMem_range]
      have hinner (u : n ⊕ Unit) : (x'.sum fun s xs ↦ M u s * xs) =
          (x₁.sum fun s xs ↦ M u (Sum.inl s) * xs) + M u (Sum.inr ()) * c := by
        rw [Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _),
          Finsupp.sum_mapDomain_index (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _),
          Finsupp.sum_single_index (mul_zero _)]
      have hrew (u : n ⊕ Unit) (xu : ℝ) : (x'.sum fun s xs ↦ star xu * M u s * xs) =
          xu * ((x₁.sum fun s xs ↦ M u (Sum.inl s) * xs) + M u (Sum.inr ()) * c) := by
        rw [← hinner u, Finsupp.mul_sum]; exact Finsupp.sum_congr fun _ _ ↦ by simp [mul_assoc]
      have houter : (x'.sum fun r xr ↦ x'.sum fun s xs ↦ star xr * M r s * xs) =
          x'.sum fun r xr ↦ xr * ((x₁.sum fun s xs ↦ M r (Sum.inl s) * xs) +
            M r (Sum.inr ()) * c) := Finsupp.sum_congr fun r _ ↦ hrew r (x' r)
      change 0 ≤ x.sum fun r xr ↦ x.sum fun s xs ↦ star xr * M r s * xs
      rw [hx, houter,
        Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        Finsupp.sum_single_index (zero_mul _)]
      have hleft : (x₁.sum fun r xr ↦ xr * ((x₁.sum fun s xs ↦ M (Sum.inl r) (Sum.inl s) * xs) +
            M (Sum.inl r) (Sum.inr ()) * c)) =
          x₁.sum fun r xr ↦ x₁.sum fun s xs ↦ star xr * S r s * xs := by
        refine Finsupp.sum_congr fun r _ ↦ ?_
        simp only [M, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
          add_zero, Finsupp.mul_sum, star_trivial]
        exact Finsupp.sum_congr fun _ _ ↦ by ring
      have hright : c * ((x₁.sum fun s xs ↦ M (Sum.inr ()) (Sum.inl s) * xs) +
            M (Sum.inr ()) (Sum.inr ()) * c) = α * (c * c) := by
        have hz : (x₁.sum fun s xs ↦ M (Sum.inr ()) (Sum.inl s) * xs) = 0 := by simp [M]
        rw [hz, zero_add]; simp [M, mul_left_comm]
      rw [hleft, hright]
      exact add_nonneg (hS.2 x₁) (mul_nonneg hα (mul_self_nonneg c))

/-- Dual projection from `(boundedTraceFamily A, boundedTraceRhs b Btr)` to `ZAug.toBlocks₁₁`. -/
theorem IsDualSdpFeasible.toBlocks₁₁_of_boundedTraceFamily {k n : Type*} [Fintype n]
    [DecidableEq n] {A : k → Matrix n n ℝ} {b : k → ℝ} {Btr : ℝ}
    {ZAug : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ}
    (hZAug : IsDualSdpFeasible (boundedTraceFamily A) (boundedTraceRhs b Btr) ZAug)
    (C : Matrix n n ℝ) :
    IsDualSdpFeasible A b ZAug.toBlocks₁₁ ∧ ZAug.toBlocks₁₁.trace ≤ Btr ∧
      frobInner (zeroBorderMatrix C) ZAug = frobInner C ZAug.toBlocks₁₁ := by
  rw [isDualSdpFeasible_iff] at hZAug ⊢
  have hsub : ZAug.submatrix Sum.inl Sum.inl = ZAug.toBlocks₁₁ := by ext; rfl
  have hfeq : ∀ i : k, frobInner (A i) ZAug.toBlocks₁₁ = b i := fun i ↦ by
    simpa only [boundedTraceFamily_inl, boundedTraceRhs_inl, frobInner_zeroBorderMatrix_left]
      using hZAug.2 (Sum.inl i)
  have htr_all : ZAug.trace = Btr := by
    simpa only [boundedTraceFamily_inr, boundedTraceRhs_inr, frobInner_one_left]
      using hZAug.2 (Sum.inr ())
  have htr_split : ZAug.trace = ZAug.toBlocks₁₁.trace + ZAug (Sum.inr ()) (Sum.inr ()) := by
    simp [Matrix.trace, Fintype.sum_sum_type, toBlocks₁₁]
  refine ⟨⟨hsub ▸ hZAug.1.submatrix Sum.inl, hfeq⟩, ?_, frobInner_zeroBorderMatrix_left C ZAug⟩
  linarith [hZAug.1.diag_nonneg (i := Sum.inr ())]

/-- Dual lifting of `Z` with `Z.trace ≤ Btr` to `(boundedTraceFamily A, boundedTraceRhs b Btr)`. -/
theorem IsDualSdpFeasible.fromBlocks_boundedTraceFamily {k n : Type*} [Fintype n] [DecidableEq n]
    {A : k → Matrix n n ℝ} {b : k → ℝ} {Z : Matrix n n ℝ} (hZ : IsDualSdpFeasible A b Z)
    {Btr : ℝ} (htr : Z.trace ≤ Btr) (C : Matrix n n ℝ) :
    let ZAug : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
      Matrix.fromBlocks Z 0 0 (Matrix.of fun _ _ : Unit ↦ Btr - Z.trace)
    IsDualSdpFeasible (boundedTraceFamily A) (boundedTraceRhs b Btr) ZAug ∧
      frobInner (zeroBorderMatrix C) ZAug = frobInner C Z := by
  intro ZAug; rw [isDualSdpFeasible_iff] at hZ ⊢
  refine ⟨⟨posSemidef_fromBlocks_zero_unit_iff.mpr ⟨hZ.1, sub_nonneg.mpr htr⟩, ?_⟩, ?_⟩
  · rintro (i | ⟨⟩)
    · rw [boundedTraceFamily_inl, boundedTraceRhs_inl, frobInner_zeroBorderMatrix_left]
      exact hZ.2 i
    · rw [boundedTraceFamily_inr, boundedTraceRhs_inr, frobInner_one_left]
      simp [ZAug, Matrix.trace, Fintype.sum_sum_type]
  · rw [frobInner_zeroBorderMatrix_left]; rfl

/-- Explicit block decomposition of the primal slack matrix for `boundedTraceFamily A`. -/
theorem pcpSlack_boundedTraceFamily {k n : Type*} [Fintype k] [DecidableEq n]
    (A : k → Matrix n n ℝ) (C : Matrix n n ℝ) (y₀ : k → ℝ) (yLast : ℝ) :
    pcpSlack (boundedTraceFamily A) (zeroBorderMatrix C) (Sum.elim y₀ (fun _ : Unit ↦ yLast)) =
      Matrix.fromBlocks (pcpSlack A C y₀ - yLast • (1 : Matrix n n ℝ)) 0 0
        (Matrix.of fun _ _ : Unit ↦ -yLast) := by
  ext (r | ⟨⟩) (s | ⟨⟩) <;> simp [pcpSlack_apply, Fintype.sum_sum_type, Matrix.one_apply, sub_sub]

/-- Primal PSD equivalence for `(boundedTraceFamily A, zeroBorderMatrix C)`. -/
theorem posSemidef_pcpSlack_boundedTraceFamily_iff {k n : Type*} [Fintype k] [DecidableEq n]
    (A : k → Matrix n n ℝ) (C : Matrix n n ℝ) (y₀ : k → ℝ) (yLast : ℝ) :
    (pcpSlack (boundedTraceFamily A) (zeroBorderMatrix C)
      (Sum.elim y₀ (fun _ : Unit ↦ yLast))).PosSemidef ↔
      yLast ≤ 0 ∧ (pcpSlack A C y₀ - yLast • (1 : Matrix n n ℝ)).PosSemidef := by
  rw [pcpSlack_boundedTraceFamily, posSemidef_fromBlocks_zero_unit_iff, Left.nonneg_neg_iff,
    and_comm]

/-- Setting `yLast = 0` preserves PSD slack and objective `b ⬝ᵥ y₀` in `boundedTraceFamily A`. -/
theorem posSemidef_pcpSlack_boundedTraceFamily_zero {k n : Type*} [Fintype k] [DecidableEq n]
    {A : k → Matrix n n ℝ} {C : Matrix n n ℝ} (b : k → ℝ) (Btr : ℝ) {y₀ : k → ℝ}
    (hy₀ : (pcpSlack A C y₀).PosSemidef) :
    (pcpSlack (boundedTraceFamily A) (zeroBorderMatrix C)
      (Sum.elim y₀ (fun _ : Unit ↦ (0 : ℝ)))).PosSemidef ∧
      boundedTraceRhs b Btr ⬝ᵥ Sum.elim y₀ (fun _ : Unit ↦ (0 : ℝ)) = b ⬝ᵥ y₀ := by
  rw [posSemidef_pcpSlack_boundedTraceFamily_iff, boundedTraceRhs_def, dotProduct_sumElim_unit]
  simpa using hy₀

/-- When `0 ≤ Btr`, every `boundedTraceFamily`-feasible `yLast` has objective at most `b ⬝ᵥ y₀`. -/
theorem boundedTraceRhs_dotProduct_le_of_posSemidef {k n : Type*} [Fintype k] [DecidableEq n]
    {A : k → Matrix n n ℝ} {C : Matrix n n ℝ} (b : k → ℝ) {Btr : ℝ} (hBtr : 0 ≤ Btr)
    {y₀ : k → ℝ} {yLast : ℝ} (hy : (pcpSlack (boundedTraceFamily A) (zeroBorderMatrix C)
      (Sum.elim y₀ (fun _ : Unit ↦ yLast))).PosSemidef) :
    boundedTraceRhs b Btr ⬝ᵥ Sum.elim y₀ (fun _ : Unit ↦ yLast) ≤ b ⬝ᵥ y₀ := by
  have hyLast : yLast ≤ 0 := ((posSemidef_pcpSlack_boundedTraceFamily_iff A C y₀ yLast).mp hy).1
  rw [boundedTraceRhs_def, dotProduct_sumElim_unit]
  linarith [mul_nonpos_of_nonneg_of_nonpos hBtr hyLast]

/-- When `0 < Btr`, a `boundedTraceFamily`-feasible `yLast` attains `b ⬝ᵥ y₀` iff `yLast = 0`. -/
theorem boundedTraceRhs_dotProduct_eq_iff_of_posSemidef {k n : Type*} [Fintype k] [DecidableEq n]
    {A : k → Matrix n n ℝ} {C : Matrix n n ℝ} (b : k → ℝ) {Btr : ℝ} (hBtr : 0 < Btr)
    {y₀ : k → ℝ} (hy₀ : (pcpSlack A C y₀).PosSemidef) {yLast : ℝ} :
    ((pcpSlack (boundedTraceFamily A) (zeroBorderMatrix C)
        (Sum.elim y₀ (fun _ : Unit ↦ yLast))).PosSemidef ∧
      boundedTraceRhs b Btr ⬝ᵥ Sum.elim y₀ (fun _ : Unit ↦ yLast) = b ⬝ᵥ y₀) ↔ yLast = 0 := by
  refine ⟨fun ⟨_, heq⟩ ↦ ?_, fun h0 ↦ h0 ▸ posSemidef_pcpSlack_boundedTraceFamily_zero b Btr hy₀⟩
  rw [boundedTraceRhs_def, dotProduct_sumElim_unit] at heq
  exact (mul_eq_zero.mp (by linarith : Btr * yLast = 0)).resolve_left hBtr.ne'

end ConstantAndBoundedTrace

end Papers.arxiv_2311_09365
